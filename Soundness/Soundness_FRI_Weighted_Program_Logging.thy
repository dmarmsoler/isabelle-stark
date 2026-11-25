(*  Title:      Soundness_FRI_Weighted_Program_Logging.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_Weighted_Program_Logging
  imports "Stark.Controlled_RO_State_Relation" "Oracle_Accounting.Stateful_Oracle_Accounting"
begin

setup \<open>Native_Probability_Visibility.restore\<close>

text \<open>Early oracle probes, consistent histories and universal logging potentials.
Concrete transcript costs and weighted security accounting remain downstream.\<close>

setup \<open>Sign.root_path #> Sign.add_path "Soundness_FRI_Weighted_Semantic_Recovery"\<close>

context soundness
begin

lemma weighted_semantic_hash_state:
  fixes s t :: "'f protocol_channel"
  assumes outcome: "Some (raw,t) \<in> set_pmf ((hash k) s)"
  shows "t = s\<lparr>HashMap := fmupd k raw (HashMap s)\<rparr>"
  using outcome
  by (auto simp: hash_apply)

definition pair_probe ::
  "'f protocol_hash_input \<Rightarrow>
    ((('f protocol_hash_input,'f) fmap \<times> 'f protocol_hash_input \<times> 'f),
      'f protocol_channel) state_monad"
where
  "pair_probe k = do {s \<leftarrow> get; raw \<leftarrow> hash k; return (HashMap s,k,raw)}"

lemma pair_probe_apply:
  "pair_probe k s = map_pmf (\<lambda>raw. Some ((HashMap s,k,raw),
      s\<lparr>HashMap:=fmupd k raw (HashMap s)\<rparr>)) (hash_dist k s)"
  by (simp add: pair_probe_def Prob_Monad.sm_bind_def Prob_Monad.get_def
    Prob_Monad.return_def hash_apply map_pmf_def bind_spmf_def bind_assoc_pmf bind_return_pmf bind_return_pmf')

lemma pair_probe_outcome:
  assumes "Some (e,t) \<in> set_pmf ((pair_probe k) s)"
  obtains raw where "e = (HashMap s,k,raw)"
    "t = s\<lparr>HashMap := fmupd k raw (HashMap s)\<rparr>"
    "Some (raw,t) \<in> set_pmf ((hash k) s)"
  using assms weighted_semantic_hash_state
  unfolding pair_probe_def
  by (auto elim!: set_pmf_bindE)

lemma pair_probe_projection:
  "(pair_probe k \<bind> (\<lambda>e. return (snd (snd e)))) = hash k"
  unfolding pair_probe_def
  by (rule ext) (simp add: sm_bind_assoc Prob_Monad.sm_bind_def
    Prob_Monad.get_def Prob_Monad.return_def split_def)

lemma pair_probe_cache_projection:
  "map_spmf (\<lambda>(e,t). (snd (snd e), HashMap t)) (pair_probe key s) =
    cached_oracle (\<lambda>_. spmf_of_set UNIV) (HashMap s) key"
  by (cases "fmlookup (HashMap s) key")
    (simp_all add: pair_probe_apply pmf.map_comp o_def split_def
      hash_dist_def option_default_dist_def hash_default_def cached_oracle_def
      spmf_of_set_def spmf_of_pmf_def cache_update_existing del: spmf_of_pmf_pmf_of_set)

lemma pair_probe_history:
  assumes out: "Some(e,t)\<in>set_pmf (pair_probe k s)"
  shows "fmap_consistent_history (HashMap s) [e] (HashMap t)"
proof -
  obtain raw where e: "e=(HashMap s,k,raw)"
    and t: "t=s\<lparr>HashMap:=fmupd k raw (HashMap s)\<rparr>"
    and h: "Some(raw,t)\<in>set_pmf (hash k s)"
    by (rule pair_probe_outcome[OF out])
  have fresh: "fmlookup (HashMap s) k=None \<or> fmlookup (HashMap s) k=Some raw"
    using hash_outcome(1)[OF h]
    unfolding less_eq_hash_ext_def less_eq_fmap_def
    by (auto simp: t)
  show ?thesis using fresh by (simp add: e t)
qed

end

setup \<open>Sign.root_path #> Sign.add_path "Soundness_FRI_Weighted_Finite_Candidates"\<close>

context soundness
begin

definition ep_raw where
  "ep_raw e = snd (snd e)"

fun fc_history where
  "fc_history (M :: ('f protocol_hash_input,'f) fmap) [] U \<longleftrightarrow> M=U"
| "fc_history M (e#es) U \<longleftrightarrow> (case e of (Me,k,x) \<Rightarrow>
    Me=M \<and> (fmlookup M k=None \<or> fmlookup M k=Some x) \<and>
    fc_history (fmupd k x M) es U)"

lemma fc_history_generic:
  "fc_history M es U \<longleftrightarrow> fmap_consistent_history M es U"
  by (induction es arbitrary: M) (auto split: prod.splits)

lemma fc_history_append:
  "fc_history M (xs@ys) U \<longleftrightarrow> (\<exists>V. fc_history M xs V \<and> fc_history V ys U)"
  unfolding fc_history_generic by (rule fmap_consistent_history_append)

lemma fc_probe_erase_record:
  "pair_probe k \<bind> (\<lambda>e. return (ep_raw e)) = hash k"
  unfolding ep_raw_def by (rule pair_probe_projection)

end

setup \<open>Sign.root_path #> Sign.add_path "Soundness_FRI_Weighted_Program_Logging"\<close>

context soundness
begin

definition lg_lift where
  "lg_lift m = m \<bind> (\<lambda>x. return (x,[]))"

definition lg_hash where
  "lg_hash k = pair_probe k \<bind> (\<lambda>e. return (ep_raw e,[e]))"

definition lg_bind where
  "lg_bind L K = L \<bind> (\<lambda>(x,xs). K x \<bind> (\<lambda>(y,ys). return (y,xs@ys)))"

definition lg_erase where
  "lg_erase L = L \<bind> (\<lambda>(x,xs). return x)"

definition lg_trace where
  "lg_trace n m L \<longleftrightarrow> lg_erase L=m \<and>
    (\<forall>s x es t. Some ((x,es),t)\<in>set_pmf (L s) \<longrightarrow>
      fc_history (HashMap s) es (HashMap t) \<and> length es\<le>n)"

lemma lg_trace_generic:
  "lg_trace q m L \<longleftrightarrow> oracle_trace HashMap q m L"
  unfolding lg_trace_def oracle_trace_def lg_erase_def fc_history_generic
  by (simp add: split_def)

lemma lg_erase_hash[simp]: "lg_erase (lg_hash k)=hash k"
  unfolding lg_erase_def lg_hash_def by (simp add: sm_bind_assoc fc_probe_erase_record)

lemma lg_wp_erase:
  assumes trace: "lg_trace q m L"
  shows "wp m P s = wp L (\<lambda>out. case out of None \<Rightarrow> P None
    | Some ((x,es),t) \<Rightarrow> P (Some (x,t))) s"
  using trace unfolding lg_trace_generic by (rule oracle_trace_wp_erase)

end

context soundness
begin

definition lp_potential where
  "lp_potential P \<longleftrightarrow>
    (\<forall>a b hist M. a\<le>b \<longrightarrow> P a hist M\<le>P b hist M) \<and>
    (\<forall>n hist k s. wp (pair_probe k)
      (\<lambda>out. case out of None \<Rightarrow> 0 | Some (e,t) \<Rightarrow> P n (hist@[e]) (HashMap t)) s
      \<le> P (Suc n) hist (HashMap s))"

lemma lp_potential_generic:
  "lp_potential P \<longleftrightarrow> oracle_potential HashMap pair_probe P"
  unfolding lp_potential_def oracle_potential_def by simp

definition lp_rule where
  "lp_rule q m L \<longleftrightarrow> lg_trace q m L \<and>
    (\<forall>P n hist s. lp_potential P \<longrightarrow>
      wp L (\<lambda>out. case out of None \<Rightarrow> 0 | Some ((x,es),t) \<Rightarrow>
        P n (hist@es) (HashMap t)) s \<le> P (q+n) hist (HashMap s))"

lemma lp_rule_generic:
  "lp_rule q m L \<longleftrightarrow> oracle_rule HashMap HashMap pair_probe q m L"
  unfolding lp_rule_def oracle_rule_def lg_trace_generic lp_potential_generic by simp

lemma lp_rule_hash: "lp_rule 1 (hash k) (lg_hash k)"
  unfolding lp_rule_generic lg_hash_def
  by (rule oracle_rule_query) (rule fc_probe_erase_record, rule pair_probe_history)

lemma lp_ruleD:
  assumes rule: "lp_rule q m L" and potential: "lp_potential P"
  shows "wp L (\<lambda>out. case out of None \<Rightarrow> 0 | Some ((x,es),t) \<Rightarrow>
      P n (hist@es) (HashMap t)) s \<le> P (q+n) hist (HashMap s)"
  using rule potential unfolding lp_rule_generic lp_potential_generic by (rule oracle_ruleD)

lemma lp_additive_potential:
  fixes p :: ennreal
  assumes step: "\<And>key hist s. wp (pair_probe key)
    (\<lambda>out. case out of None \<Rightarrow> 0 | Some(e,t) \<Rightarrow> V (hist@[e]) (HashMap t)) s
    \<le> V hist (HashMap s)+p"
  shows "lp_potential (\<lambda>fuel hist M. V hist M+Nat.of_nat fuel*p)"
  using step unfolding lp_potential_generic by (rule oracle_additive_potential)

lemma lp_rule_score_bound:
  fixes p :: ennreal
  assumes logged: "lp_rule q m L"
    and potential: "lp_potential (\<lambda>fuel hist M. V hist M+Nat.of_nat fuel*p)"
    and initial: "V [] (HashMap s)=0"
  shows "wp L (\<lambda>out. case out of None \<Rightarrow> 0 | Some((x,es),t) \<Rightarrow>
    V es (HashMap t)) s \<le> Nat.of_nat q*p"
  using logged potential initial unfolding lp_rule_generic lp_potential_generic
  by (rule oracle_rule_score_bound)

end

context soundness
begin

definition lc_program :: "nat \<Rightarrow> ('a, 'f protocol_channel) state_monad \<Rightarrow> bool" where
  "lc_program q m \<longleftrightarrow> (\<exists>L. lp_rule q m L)"

lemma lc_program_generic:
  "lc_program q m \<longleftrightarrow> oracle_program HashMap HashMap pair_probe q m"
  unfolding lc_program_def oracle_program_def lp_rule_generic by simp

lemma lc_preserving:
  "hash_map_preserving m \<Longrightarrow> lc_program 0 m"
  unfolding lc_program_generic hash_map_preserving_def
  by (rule oracle_program_preserving) blast

lemma lc_hash: "lc_program 1 (hash k :: ('f, 'f protocol_channel) state_monad)"
  unfolding lc_program_def by (rule exI[of _ "lg_hash k"]) (rule lp_rule_hash)

lemma lc_bind:
  assumes left: "lc_program q m" and right: "\<And>x. lc_program r (k x)"
  shows "lc_program (q+r) (m \<bind> k)"
  using left right unfolding lc_program_generic by (rule oracle_program_bind)

lemma lc_weaken:
  "lc_program q m \<Longrightarrow> q\<le>r \<Longrightarrow> lc_program r m"
  unfolding lc_program_generic by (rule oracle_program_weaken)

lemma lc_controlled:
  assumes controlled: "controlled_ro_program q m"
  shows "lc_program q m"
  using controlled
proof (induction rule: controlled_ro_program.induct)
  case (Return x)
  show ?case by (rule lc_preserving) (rule hash_map_preserving_return)
next
  case Fail
  show ?case by (rule lc_preserving) (rule hash_map_preserving_throw)
next
  case (Sample d)
  show ?case by (rule lc_preserving) (rule hash_map_preserving_state_independent_sample)
next
  case (Query q k x)
  have "lc_program (1+q) (hash x \<bind> k)"
    by (rule lc_bind[OF lc_hash]) (use Query.IH in blast)
  then show ?case by simp
next
  case (Bind q m r k)
  show ?case by (rule lc_bind) (use Bind.IH in blast)+
next
  case (Weaken q m r)
  show ?case by (rule lc_weaken[OF Weaken.IH Weaken.hyps(2)])
qed

end

setup \<open>Sign.root_path #> Sign.add_path "Staged_Security_Experiment_RO_Adaptive_State_Relation"\<close>

context soundness
begin

definition adaptive_hash_query_budget
  :: "nat \<Rightarrow> ('r, 'f protocol_channel) state_monad \<Rightarrow> bool"
where
  "adaptive_hash_query_budget q m \<longleftrightarrow>
    (\<forall>R b.
      (\<forall>M x. fmlookup M x = None \<longrightarrow>
        card {y.
          hash_state_relation_transition R M (fmupd x y M)} \<le> b) \<longrightarrow>
      hash_state_relation_budget R b q m)"

lemma lc_program_adaptive_hash_query_budget:
  assumes logged: "lc_program q m"
  shows "adaptive_hash_query_budget q m"
unfolding adaptive_hash_query_budget_def
proof (intro allI impI)
  fix R b
  assume steps: "\<forall>M x. fmlookup M x = None \<longrightarrow>
    card {y. hash_state_relation_transition R M (fmupd x y M)} \<le> b"
  let ?p="ennreal (real b / real size)"
  have one: "wp (pair_probe key) (\<lambda>out. case out of None \<Rightarrow> 0 | Some(e,t) \<Rightarrow>
      if fmap_relation_transition R (HashMap s) (HashMap t) then 1 else 0) s \<le>?p" for key s
  proof -
    have projection: "wp_event (pair_probe key)
        (hash_state_relation_transition_event R (HashMap s)) s =
      wp_event (hash key) (hash_state_relation_transition_event R (HashMap s)) s"
      unfolding hash_state_relation_transition_event_as_state_event
      by (rule wp_event_state_projection[OF pair_probe_projection, symmetric])
    have hash: "wp_event (hash key) (hash_state_relation_transition_event R (HashMap s)) s
        \<le>real b / real size"
      using hash_state_relation_budget_hash_fresh[of R b key] steps
      unfolding hash_state_relation_budget_def hash_relation_budget_value_def by simp
    have probability: "wp (pair_probe key) (\<lambda>out. case out of None \<Rightarrow> 0 | Some(e,t) \<Rightarrow>
        if fmap_relation_transition R (HashMap s) (HashMap t) then 1 else 0) s =
      ennreal (wp_event (pair_probe key) (hash_state_relation_transition_event R (HashMap s)) s)"
      unfolding wp_event_expectation
      by (rule arg_cong[where f="\<lambda>P. wp (pair_probe key) P s"], rule ext)
        (auto simp: hash_state_relation_transition_event_def hash_relation_transition_fmap
          split: option.splits prod.splits)
    show ?thesis unfolding probability projection by (rule ennreal_leI[OF hash])
  qed
  show "hash_state_relation_budget R b q m"
    unfolding hash_state_relation_budget_def
  proof
    fix initial :: "'f protocol_channel"
    have score: "wp m (\<lambda>out. case out of None \<Rightarrow> 0 | Some(x,t) \<Rightarrow>
        if fmap_relation_transition R (HashMap initial) (HashMap t) then 1 else 0) initial
      \<le>Nat.of_nat q*?p"
      by (rule oracle_program_relation_bound[OF _ one]) (use logged in \<open>simp add: lc_program_generic\<close>)
    have probability: "ennreal (wp_event m
        (hash_state_relation_transition_event R (HashMap initial)) initial) =
      wp m (\<lambda>out. case out of None \<Rightarrow> 0 | Some(x,t) \<Rightarrow>
        if fmap_relation_transition R (HashMap initial) (HashMap t) then 1 else 0) initial"
      unfolding wp_event_expectation
      by (rule arg_cong[where f="\<lambda>P. wp m P initial"], rule ext)
        (auto simp: hash_state_relation_transition_event_def hash_relation_transition_fmap
          split: option.splits prod.splits)
    have scale: "Nat.of_nat q*?p = ennreal (hash_relation_budget_value b q)"
      unfolding hash_relation_budget_value_def
      by (simp add: ennreal_of_nat_eq_real_of_nat ennreal_mult[symmetric])
    show "wp_event m (hash_state_relation_transition_event R (HashMap initial)) initial
        \<le>hash_relation_budget_value b q"
      using score unfolding probability[symmetric] scale by simp
  qed
qed

lemma adaptive_hash_query_budget_relation_bound:
 assumes adaptive: "adaptive_hash_query_budget q m"
   and steps: "\<And>M x. fmlookup M x=None \<Longrightarrow>
     card {y. hash_state_relation_transition R M (fmupd x y M)} \<le> b"
 shows "wp_event m (hash_state_relation_transition_event R (HashMap s)) s \<le> real (q*b) / real size"
 using adaptive steps
 unfolding adaptive_hash_query_budget_def hash_state_relation_budget_def hash_relation_budget_value_def
 by blast

end

setup \<open>Sign.root_path #> Sign.add_path "Soundness_FRI_Weighted_Program_Logging"\<close>


text \<open>A logged certificate supplies deterministic cache bounds and probabilistic
accounting views. Collision accounting keeps the original growing-range charge.\<close>

context soundness
begin

lemma lc_program_extension:
  assumes logged: "lc_program q m"
  shows "hash_extension_preserving m"
  unfolding hash_extension_preserving_def
proof (intro allI impI)
  fix s x t
  assume out: "Some(x,t)\<in>set_pmf (m s)"
  have extension: "HashMap s \<subseteq>\<^sub>f HashMap t"
    by (rule oracle_program_extension) (use logged in \<open>simp add: lc_program_generic\<close>, rule out)
  show "s\<le>t"
    using extension unfolding less_eq_hash_ext_def less_eq_fmap_def fmsubset_alt_def fmpred_iff
    by (metis option.exhaust)
qed

lemma lc_program_range:
  assumes logged: "lc_program q m"
  shows "hash_range_budget q m"
  unfolding hash_range_budget_def hash_map_output_values_fmran
  by (intro allI impI; rule oracle_program_range)
    (use logged in \<open>auto simp: lc_program_generic\<close>)

lemma lc_program_relation:
  assumes logged: "lc_program q m"
    and fibers: "\<And>x. card {y. R x y}\<le>b"
  shows "hash_relation_program R b q m"
proof -
  have steps: "card {v. hash_state_relation_transition (\<lambda>_ k v. R k v) M (fmupd key v M)}\<le>b"
    if fresh: "fmlookup M key=None" for M key
    using fibers[of key] by (simp add: hash_relation_transition_fmap fmap_static_relation_fresh_update[OF fresh])
  have account: "wp_event m
      (hash_state_relation_transition_event (\<lambda>_ k v. R k v) (HashMap s)) s
      \<le>hash_relation_budget_value b q" for s
    using adaptive_hash_query_budget_relation_bound[
      OF lc_program_adaptive_hash_query_budget[OF logged] steps]
    by (simp add: hash_relation_budget_value_def)
  have budget: "hash_relation_budget R b q m"
    unfolding hash_relation_budget_def
  proof
    fix s
    have "wp_event m (hash_relation_hit_event R s) s\<le>
        wp_event m (hash_state_relation_transition_event (\<lambda>_ k v. R k v) (HashMap s)) s"
      by (rule wp_event_mono_on_support)
        (fastforce simp: hash_relation_hit_event_def hash_relation_hit_def
          hash_state_relation_transition_event_def hash_state_relation_transition_def
          hash_state_relation_active_def split: option.splits prod.splits)
    also have "...\<le>hash_relation_budget_value b q" by (rule account)
    finally show "wp_event m (hash_relation_hit_event R s) s\<le>hash_relation_budget_value b q" .
  qed
  show ?thesis unfolding hash_relation_program_def
    using budget lc_program_extension[OF logged] by blast
qed

lemma lc_program_target:
  assumes logged: "lc_program q m"
  shows "hash_target_program B q m"
  using lc_program_relation[OF logged, where R="\<lambda>_ v. v\<in>B" and b="card B"]
  unfolding hash_relation_program_def hash_relation_budget_def hash_target_program_def
    hash_target_budget_def hash_relation_budget_value_def hash_target_budget_value_def
    hash_relation_hit_event_def hash_relation_hit_def hash_new_output_hit_event_def
    hash_map_new_output_hit_def
  by simp

lemma lc_program_collision:
  assumes logged: "lc_program q m"
  shows "hash_collision_budget q m"
  unfolding hash_collision_budget_def
proof (intro allI impI)
  fix initial :: "'f protocol_channel"
  assume clean: "\<not> hash_map_output_collision initial"
  let ?I = "\<lambda>M. if (\<exists>x y z. x \<noteq> y \<and> fmlookup M x = Some z \<and>
    fmlookup M y = Some z) then (1::ennreal) else 0"
  let ?C = "\<lambda>c n. ennreal (hash_collision_budget_value c n)"
  have indicator_step: "wp (pair_probe key)
      (\<lambda>out. case out of None \<Rightarrow> 0 | Some(e,t) \<Rightarrow> ?I (HashMap t)) s
      \<le> ?I (HashMap s) + ?C (card (fmran' (HashMap s))) 1" for key s
  proof (cases "hash_map_output_collision s")
    case True
    have "wp (pair_probe key)
        (\<lambda>out. case out of None \<Rightarrow> 0 | Some(e,t) \<Rightarrow> ?I (HashMap t)) s \<le> 1"
      by (rule wp_le_const_on_support) (auto split: option.splits prod.splits)
    also have "... \<le> ?I (HashMap s) + ?C (card (fmran' (HashMap s))) 1"
      using True by (simp add: hash_map_output_collision_def)
    finally show ?thesis .
  next
    case False
    have current: "?I (HashMap s) = 0"
      using False by (auto simp: hash_map_output_collision_def)
    have event: "hash_new_collision_event s =
        outcome_state_event False (hash_map_new_output_collision s)"
      by (rule ext) (simp add: hash_new_collision_event_def outcome_state_event_def split: option.splits prod.splits)
    have projection: "wp_event (pair_probe key) (hash_new_collision_event s) s =
        wp_event (hash key) (hash_new_collision_event s) s"
      unfolding event by (rule wp_event_state_projection[OF pair_probe_projection, symmetric])
    have native: "wp_event (hash key) (hash_new_collision_event s) s \<le>
        hash_collision_budget_value (card (hash_map_output_values s)) 1"
      using hash_collision_budget_hash[of key]
      unfolding hash_collision_budget_def using False by blast
    have "wp (pair_probe key)
        (\<lambda>out. case out of None \<Rightarrow> 0 | Some(e,t) \<Rightarrow> ?I (HashMap t)) s =
        ennreal (wp_event (pair_probe key) (hash_new_collision_event s) s)"
      unfolding wp_event_expectation
      by (rule arg_cong[where f="\<lambda>P. wp (pair_probe key) P s"], rule ext)
        (use False in \<open>auto simp: hash_new_collision_event_def hash_map_new_output_collision_def
          hash_map_output_collision_def split: option.splits prod.splits\<close>)
    also have "... \<le> ?C (card (fmran' (HashMap s))) 1"
      unfolding projection hash_map_output_values_fmran[symmetric] by (rule ennreal_leI[OF native])
    finally show ?thesis using current by simp
  qed

  have growth: "card (fmran' (HashMap t))\<le>Suc (card (fmran' (HashMap s)))"
    if out: "Some(e,t)\<in>set_pmf (pair_probe key s)" for key s e t
  proof -
    obtain raw where t: "t=s\<lparr>HashMap:=fmupd key raw (HashMap s)\<rparr>"
      by (rule pair_probe_outcome[OF out])
    show ?thesis using fmap_range_update_card_le[of key raw "HashMap s"] by (simp add: t)
  qed
  have left: "?C a n\<le>?C b n" if "a\<le>b" for a b n
    by (rule ennreal_leI, rule hash_collision_budget_value_mono_left[OF that])
  have right: "?C c a\<le>?C c b" if "a\<le>b" for c a b
    by (rule ennreal_leI, rule hash_collision_budget_value_mono_right[OF that])
  have charge: "?C c 1+?C (Suc c) n\<le>?C c (Suc n)" for c n
    using ennreal_leI[OF hash_collision_budget_value_bind_le[of c 1 n]] by simp
  have zero: "?C c 0=0" for c by (simp add: hash_collision_budget_value_def)
  have initial_zero: "?I (HashMap initial)=0"
    using clean by (auto simp: hash_map_output_collision_def)
  have certificate: "oracle_program HashMap HashMap pair_probe q m"
    using logged by (simp add: lc_program_generic)
  have score: "wp m (\<lambda>out. case out of None \<Rightarrow> 0 | Some(x,t) \<Rightarrow>
      ?I (HashMap t)) initial \<le> ?C (card (fmran' (HashMap initial))) q"
    by (rule oracle_program_growing_bound[where rank="\<lambda>M. card (fmran' M)",
      OF certificate indicator_step growth left right charge zero initial_zero])
  have probability: "ennreal (wp_event m (hash_new_collision_event initial) initial) =
      wp m (\<lambda>out. case out of None \<Rightarrow> 0 | Some(x,t) \<Rightarrow> ?I (HashMap t)) initial"
    unfolding wp_event_expectation
    by (rule arg_cong[where f="\<lambda>P. wp m P initial"], rule ext)
      (use clean in \<open>auto simp: hash_new_collision_event_def hash_map_new_output_collision_def
        hash_map_output_collision_def split: option.splits prod.splits\<close>)
  show "wp_event m (hash_new_collision_event initial) initial \<le>
      hash_collision_budget_value (card (hash_map_output_values initial)) q"
    using score unfolding probability[symmetric] hash_map_output_values_fmran by simp
qed

lemma lc_program_range_target_collision:
  assumes logged: "lc_program q m"
  shows "hash_range_budget q m \<and> hash_target_program B q m \<and> hash_collision_budget q m"
  using lc_program_range[OF logged] lc_program_target[OF logged] lc_program_collision[OF logged]
  by blast

end


end
