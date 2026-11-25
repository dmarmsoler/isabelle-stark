(*  Title:      Stateful_Oracle_Accounting.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Stateful_Oracle_Accounting
  imports "Evidence_Probability.State_Probability_Bounds"
    "Evidence_Probability.Guarded_Potential_Accounting"
begin

setup \<open>Native_Probability_Visibility.restore\<close>

text \<open>A certificate records a finite, consistent cache history and an exact
state-preserving erasure. Its universal potential rule is independent of any
protocol, response distribution, or concrete query-cost convention. Execution
and probe states may have different types; their observers expose the same cache.
Failure is
native SPMF missing mass; erasure preserves observations of failure as well.\<close>

definition oracle_trace where
  "oracle_trace cache n m L \<longleftrightarrow> (L \<bind> (\<lambda>p. return (fst p)))=m \<and>
    (\<forall>s x es t. Some ((x,es),t)\<in>set_pmf (L s) \<longrightarrow>
      fmap_consistent_history (cache s) es (cache t) \<and> length es\<le>n)"

definition oracle_potential where
  "oracle_potential cache probe P \<longleftrightarrow>
    (\<forall>a b hist M. a\<le>b \<longrightarrow> P a hist M\<le>P b hist M) \<and>
    (\<forall>n hist k s. wp (probe k)
      (\<lambda>out. case out of None \<Rightarrow> 0 | Some (e,t) \<Rightarrow> P n (hist@[e]) (cache t)) s
      \<le> P (Suc n) hist (cache s))"

definition oracle_rule where
  "oracle_rule cache probe_cache probe q m L \<longleftrightarrow> oracle_trace cache q m L \<and>
    (\<forall>P n hist s. oracle_potential probe_cache probe P \<longrightarrow>
      wp L (\<lambda>out. case out of None \<Rightarrow> 0 | Some ((x,es),t) \<Rightarrow>
        P n (hist@es) (cache t)) s \<le> P (q+n) hist (cache s))"

definition oracle_program where
  "oracle_program cache probe_cache probe q m \<longleftrightarrow> (\<exists>L. oracle_rule cache probe_cache probe q m L)"

lemma oracle_trace_lift:
  assumes preserving: "\<And>s x t. Some(x,t)\<in>set_pmf (m s) \<Longrightarrow> cache t=cache s"
  shows "oracle_trace cache 0 m (m \<bind> (\<lambda>x. return (x,[])))"
  using preserving unfolding oracle_trace_def
  by (auto simp: split_def sm_bind_assoc elim!: set_pmf_bindE)

lemma oracle_trace_bind:
  assumes left: "oracle_trace cache q m L" and right: "\<And>x. oracle_trace cache r (k x) (K x)"
  shows "oracle_trace cache (q+r) (m \<bind> k) (L \<bind> (\<lambda>(x,xs). K x \<bind> (\<lambda>(y,ys). return (y,xs@ys))))"
proof -
  have erase: "(L \<bind> (\<lambda>(x,xs). K x \<bind> (\<lambda>(y,ys). return (y,xs@ys)))) \<bind> (\<lambda>p. return (fst p)) = m \<bind> k"
    using left right logged_bind_erase[of L K] unfolding oracle_trace_def
    by (simp add: split_def)
  have logs: "\<And>s z es t. Some ((z,es),t) \<in> set_pmf ((L \<bind> (\<lambda>(x,xs). K x \<bind> (\<lambda>(y,ys). return (y,xs@ys)))) s) \<Longrightarrow>
      fmap_consistent_history (cache s) es (cache t) \<and> length es \<le> q+r"
    by (rule logged_bind_trace[where R="\<lambda>s es t. fmap_consistent_history (cache s) es (cache t)"])
      (use left right in \<open>auto simp: oracle_trace_def fmap_consistent_history_append\<close>)
  show ?thesis using erase logs unfolding oracle_trace_def by blast
qed

lemma oracle_trace_weaken:
  "oracle_trace cache q m L \<Longrightarrow> q\<le>r \<Longrightarrow> oracle_trace cache r m L"
  unfolding oracle_trace_def
  by force

lemma oracle_trace_wp_erase:
  assumes trace: "oracle_trace cache q m L"
  shows "wp m P s = wp L (\<lambda>out. case out of None \<Rightarrow> P None
    | Some ((x,es),t) \<Rightarrow> P (Some (x,t))) s"
proof -
  have erase: "m=L \<bind> (\<lambda>p. return (fst p))"
    using trace unfolding oracle_trace_def split_def by (simp add: split_def)
  show ?thesis unfolding erase wp_bind_result_map
    by (rule arg_cong[where f="\<lambda>Q. wp L Q s"], rule ext)
      (auto split: option.splits prod.splits)
qed

lemma oracle_rule_lift:
  assumes preserving: "\<And>s x t. Some(x,t)\<in>set_pmf (m s) \<Longrightarrow> cache t=cache s"
  shows "oracle_rule cache probe_cache probe 0 m (m \<bind> (\<lambda>x. return (x,[])))"
proof -
  have bound: "\<And>P n hist s. wp (m \<bind> (\<lambda>x. return (x,[])))
      (\<lambda>out. case out of None \<Rightarrow> 0 | Some ((x,es),t) \<Rightarrow> P n (hist@es) (cache t)) s
      \<le> P n hist (cache s)"
    unfolding wp_bind_result_map
    by (rule wp_le_const_on_support)
      (use preserving in \<open>auto simp: split: option.splits prod.splits\<close>)
  show ?thesis using bound oracle_trace_lift[OF preserving]
    unfolding oracle_rule_def
    by fastforce
qed

lemma oracle_ruleD:
  assumes rule: "oracle_rule cache probe_cache probe q m L" and potential: "oracle_potential probe_cache probe P"
  shows "wp L (\<lambda>out. case out of None \<Rightarrow> 0 | Some ((x,es),t) \<Rightarrow>
      P n (hist@es) (cache t)) s \<le> P (q+n) hist (cache s)"
  using rule potential unfolding oracle_rule_def by blast

lemma oracle_additive_potential:
  fixes p :: ennreal
  assumes step: "\<And>key hist s. wp (probe key)
    (\<lambda>out. case out of None \<Rightarrow> 0 | Some(e,t) \<Rightarrow> V (hist@[e]) (cache t)) s
    \<le> V hist (cache s)+p"
  shows "oracle_potential cache probe (\<lambda>fuel hist M. V hist M+Nat.of_nat fuel*p)"
proof -
  have mono: "\<And>a b hist M. a\<le>b \<Longrightarrow> V hist M+Nat.of_nat a*p\<le>V hist M+Nat.of_nat b*p"
    by (intro add_left_mono mult_right_mono) auto
  have one: "wp (probe key) (\<lambda>out. case out of None \<Rightarrow> 0 | Some(e,t) \<Rightarrow>
      V (hist@[e]) (cache t)+Nat.of_nat fuel*p) s
      \<le>V hist (cache s)+Nat.of_nat (Suc fuel)*p" for key hist s fuel
    unfolding wp_def spmf_success_expectation split_def
    by (rule spmf_potential_credit)
      (use step[of key hist s] in \<open>simp only: wp_def spmf_success_expectation split_def\<close>)
  show ?thesis unfolding oracle_potential_def using mono one by blast
qed

lemma oracle_rule_score_bound:
  fixes p :: ennreal
  assumes logged: "oracle_rule cache probe_cache probe q m L"
    and potential: "oracle_potential probe_cache probe (\<lambda>fuel hist M. V hist M+Nat.of_nat fuel*p)"
    and initial: "V [] (cache s)=0"
  shows "wp L (\<lambda>out. case out of None \<Rightarrow> 0 | Some((x,es),t) \<Rightarrow>
    V es (cache t)) s \<le> Nat.of_nat q*p"
  using oracle_ruleD[OF logged potential, where n=0 and hist="[]" and s=s] initial
  by (simp cong: if_cong option.case_cong prod.case_cong)

lemma oracle_rule_bind:
  assumes left: "oracle_rule cache probe_cache probe q m L" and right: "\<And>x. oracle_rule cache probe_cache probe r (k x) (K x)"
  shows "oracle_rule cache probe_cache probe (q+r) (m \<bind> k) (L \<bind> (\<lambda>(x,xs). K x \<bind> (\<lambda>(y,ys). return (y,xs@ys))))"
proof -
  have trace: "oracle_trace cache (q+r) (m \<bind> k) (L \<bind> (\<lambda>(x,xs). K x \<bind> (\<lambda>(y,ys). return (y,xs@ys))))"
    by (rule oracle_trace_bind) (use left right in \<open>auto simp: oracle_rule_def\<close>)
  have bound: "wp (L \<bind> (\<lambda>(x,xs). K x \<bind> (\<lambda>(y,ys). return (y,xs@ys))))
      (\<lambda>out. case out of None \<Rightarrow> 0 | Some ((x,es),t) \<Rightarrow> P n (hist@es) (cache t)) s
      \<le> P (q+r+n) hist (cache s)"
    if potential: "oracle_potential probe_cache probe P" for P n hist s
    by (rule observed_logged_potential_bind[where observe=cache])
      (use left right potential in \<open>auto simp: oracle_rule_def\<close>)
  show ?thesis using trace bound unfolding oracle_rule_def by blast
qed

lemma oracle_rule_weaken:
  assumes rule: "oracle_rule cache probe_cache probe q m L" and le: "q\<le>r"
  shows "oracle_rule cache probe_cache probe r m L"
proof -
  have trace: "oracle_trace cache r m L"
    using rule le oracle_trace_weaken unfolding oracle_rule_def by blast
  have bound: "wp L
      (\<lambda>out. case out of None \<Rightarrow> 0 | Some ((x,es),t) \<Rightarrow> P n (hist@es) (cache t)) s
      \<le> P (r+n) hist (cache s)"
    if potential: "oracle_potential probe_cache probe P" for P n hist s
  proof -
    have "wp L
        (\<lambda>out. case out of None \<Rightarrow> 0 | Some ((x,es),t) \<Rightarrow> P n (hist@es) (cache t)) s
        \<le> P (q+n) hist (cache s)"
      by (rule oracle_ruleD[OF rule potential])
    also have "... \<le> P (r+n) hist (cache s)"
      using potential le unfolding oracle_potential_def by simp
    finally show ?thesis .
  qed
  show ?thesis using trace bound unfolding oracle_rule_def by blast
qed

lemma oracle_program_bind:
  assumes left: "oracle_program cache probe_cache probe q m" and right: "\<And>x. oracle_program cache probe_cache probe r (k x)"
  shows "oracle_program cache probe_cache probe (q+r) (m \<bind> k)"
proof -
  obtain L where L: "oracle_rule cache probe_cache probe q m L" using left unfolding oracle_program_def by blast
  have "\<forall>x. \<exists>K. oracle_rule cache probe_cache probe r (k x) K" using right unfolding oracle_program_def by blast
  then obtain K where K: "\<And>x. oracle_rule cache probe_cache probe r (k x) (K x)" by metis
  show ?thesis unfolding oracle_program_def
    by (rule exI[of _ "(L \<bind> (\<lambda>(x,xs). K x \<bind> (\<lambda>(y,ys). return (y,xs@ys))))"], rule oracle_rule_bind[OF L]) (rule K)
qed

lemma oracle_program_weaken:
  "oracle_program cache probe_cache probe q m \<Longrightarrow> q\<le>r \<Longrightarrow> oracle_program cache probe_cache probe r m"
  unfolding oracle_program_def using oracle_rule_weaken by blast

lemma oracle_program_outcomeE:
  assumes logged: "oracle_program cache probe_cache probe q m"
    and outcome: "Some(x,t)\<in>set_pmf (m s)"
  obtains es where "fmap_consistent_history (cache s) es (cache t)" "length es\<le>q"
proof -
  obtain L where rule: "oracle_rule cache probe_cache probe q m L" using logged unfolding oracle_program_def by blast
  have projection: "L \<bind> (\<lambda>p. return (fst p)) = m"
    using rule unfolding oracle_rule_def oracle_trace_def split_def by (simp add: split_def)
  obtain es where out: "Some((x,es),t)\<in>set_pmf (L s)"
    using outcome unfolding sm_projection_support[OF projection]
    by (auto split: option.splits prod.splits)
  show thesis using rule out that unfolding oracle_rule_def oracle_trace_def by blast
qed

lemma oracle_trace_query:
  assumes projection: "probe key \<bind> (\<lambda>e. return (value e)) = query"
    and history: "\<And>s e t. Some(e,t)\<in>set_pmf (probe key s) \<Longrightarrow>
      fmap_consistent_history (cache s) [e] (cache t)"
  shows "oracle_trace cache 1 query (probe key \<bind> (\<lambda>e. return (value e,[e])))"
proof -
  have logs: "fmap_consistent_history (cache s) es (cache t) \<and> length es\<le>1"
    if out: "Some((x,es),t)\<in>set_pmf ((probe key \<bind> (\<lambda>e. return (value e,[e]))) s)" for s x es t
  proof -
    obtain e where probe: "Some(e,t)\<in>set_pmf (probe key s)" and es: "es=[e]"
      using out by (auto elim!: set_pmf_bindE)
    show ?thesis using history[OF probe] by (simp add: es)
  qed
  show ?thesis using logs unfolding oracle_trace_def by (simp add: sm_bind_assoc projection)
qed

lemma oracle_rule_query:
  assumes projection: "probe key \<bind> (\<lambda>e. return (value e)) = query"
    and history: "\<And>s e t. Some(e,t)\<in>set_pmf (probe key s) \<Longrightarrow>
      fmap_consistent_history (cache s) [e] (cache t)"
  shows "oracle_rule cache cache probe 1 query (probe key \<bind> (\<lambda>e. return (value e,[e])))"
proof -
  have trace: "oracle_trace cache 1 query (probe key \<bind> (\<lambda>e. return (value e,[e])))"
    by (rule oracle_trace_query) (rule projection, rule history)
  show ?thesis using trace unfolding oracle_rule_def wp_bind_result_map
    by (simp add: oracle_potential_def)
qed

lemma oracle_program_preserving:
  assumes "\<And>s x t. Some(x,t)\<in>set_pmf (m s) \<Longrightarrow> cache t=cache s"
  shows "oracle_program cache probe_cache probe 0 m"
  unfolding oracle_program_def
  by (rule exI[of _ "m \<bind> (\<lambda>x. return (x,[]))"], rule oracle_rule_lift) (rule assms)
text \<open>Only return values reachable from some initial state need continuation
certificates. The other branches use native failure; exact bind congruence
preserves the entire result/final-state distribution, including failure.\<close>

setup \<open>Sign.root_path #> Sign.add_path "Soundness_FRI_Weighted_Staged_Logging"\<close>

lemma lo_bind_cong:
  assumes eq: "\<And>s x t. Some (x,t)\<in>set_pmf (m s) \<Longrightarrow> (k x) t=(l x) t"
  shows "m \<bind> k=m \<bind> l"
  unfolding Prob_Monad.sm_bind_def
  by (rule ext, rule bind_spmf_cong[OF refl])
    (use eq in \<open>auto simp: in_set_spmf split: prod.splits\<close>)

setup \<open>Sign.root_path #> Sign.add_path "Stateful_Oracle_Accounting"\<close>

lemma oracle_program_bind_on_outcomes:
  fixes m :: "('a,'s) state_monad" and k :: "'a \<Rightarrow> ('b,'s) state_monad"
  assumes left: "oracle_program cache probe_cache probe q m"
    and right: "\<And>s x t. Some(x,t)\<in>set_pmf (m s) \<Longrightarrow>
      oracle_program cache probe_cache probe r (k x)"
  shows "oracle_program cache probe_cache probe (q+r) (m \<bind> k)"
proof -
  let ?reach="\<lambda>x. \<exists>s t. Some(x,t)\<in>set_pmf (m s)"
  let ?kont="\<lambda>x. if ?reach x then k x else throw"
  have kont: "oracle_program cache probe_cache probe r (?kont x)" for x
  proof (cases "?reach x")
    case True
    then show ?thesis using right by auto
  next
    case False
    have zero: "oracle_program cache probe_cache probe 0 (throw :: ('b,'s) state_monad)"
      by (rule oracle_program_preserving) simp
    have bounded: "oracle_program cache probe_cache probe r (throw :: ('b,'s) state_monad)"
      by (rule oracle_program_weaken[OF zero]) simp
    show ?thesis using False bounded by simp
  qed
  have eq: "m \<bind> ?kont=m \<bind> k"
    by (rule lo_bind_cong) auto
  have "oracle_program cache probe_cache probe (q+r) (m \<bind> ?kont)"
    by (rule oracle_program_bind[OF left]) (rule kont)
  then show ?thesis by (simp only: eq)
qed

text \<open>Certificate consequences use supported histories for deterministic bounds,
and single-probe laws for probability bounds. They do not assume a whole-program
budget, a syntactic adversary restriction, or losslessness.\<close>

lemma fmap_consistent_history_range:
  assumes history: "fmap_consistent_history M es N"
  shows "card (fmran' N)\<le>card (fmran' M)+length es"
  using history
proof (induction es arbitrary: M)
  case Nil then show ?case by simp
next
  case (Cons e es)
  obtain Me k v where e: "e=(Me,k,v)" by (cases e) auto
  have tail: "fmap_consistent_history (fmupd k v M) es N" using Cons.prems by (simp add: e)
  have ih: "card (fmran' N)\<le>card (fmran' (fmupd k v M))+length es"
    by (rule Cons.IH[OF tail])
  show ?case using ih fmap_range_update_card_le[of k v M] by simp
qed

lemma oracle_program_extension:
  assumes logged: "oracle_program cache probe_cache probe q m" and out: "Some(x,t)\<in>set_pmf (m s)"
  shows "cache s \<subseteq>\<^sub>f cache t"
  by (rule oracle_program_outcomeE[OF logged out])
    (auto intro: fmap_consistent_history_extension)

lemma oracle_program_range:
  assumes logged: "oracle_program cache probe_cache probe q m" and out: "Some(x,t)\<in>set_pmf (m s)"
  shows "card (fmran' (cache t))\<le>card (fmran' (cache s))+q"
  by (rule oracle_program_outcomeE[OF logged out])
    (use fmap_consistent_history_range in fastforce)

lemma oracle_program_additive_bound:
  fixes p :: ennreal
  assumes logged: "oracle_program cache probe_cache probe q m"
    and step: "\<And>key s. wp (probe key)
      (\<lambda>out. case out of None \<Rightarrow> 0 | Some(e,t) \<Rightarrow> V (probe_cache t)) s
      \<le>V (probe_cache s)+p"
    and initial: "V (cache s)=0"
  shows "wp m (\<lambda>out. case out of None \<Rightarrow> 0 | Some(x,t) \<Rightarrow> V (cache t)) s
      \<le>Nat.of_nat q*p"
proof -
  obtain L where rule: "oracle_rule cache probe_cache probe q m L"
    using logged unfolding oracle_program_def by blast
  have potential: "oracle_potential probe_cache probe (\<lambda>fuel hist M. V M+Nat.of_nat fuel*p)"
    by (rule oracle_additive_potential) (rule step)
  have score: "wp L (\<lambda>out. case out of None \<Rightarrow> 0 | Some((x,es),t) \<Rightarrow>
      V (cache t)) s \<le>Nat.of_nat q*p"
    by (rule oracle_rule_score_bound[OF rule potential initial])
  have trace: "oracle_trace cache q m L" using rule unfolding oracle_rule_def by blast
  have erase: "wp m (\<lambda>out. case out of None \<Rightarrow> 0 | Some(x,t) \<Rightarrow> V (cache t)) s =
      wp L (\<lambda>out. case out of None \<Rightarrow> 0 | Some((x,es),t) \<Rightarrow> V (cache t)) s"
    unfolding oracle_trace_wp_erase[OF trace]
    by (rule arg_cong[where f="\<lambda>P. wp L P s"], rule ext)
      (auto split: option.splits prod.splits)
  show ?thesis using score unfolding erase .
qed

lemma oracle_program_relation_bound:
  fixes p :: ennreal
  assumes logged: "oracle_program cache probe_cache probe q m"
    and one: "\<And>key s. wp (probe key) (\<lambda>out. case out of None \<Rightarrow> 0
      | Some(e,t) \<Rightarrow> if fmap_relation_transition R (probe_cache s) (probe_cache t) then 1 else 0) s \<le> p"
  shows "wp m (\<lambda>out. case out of None \<Rightarrow> 0 | Some(x,t) \<Rightarrow>
      if fmap_relation_transition R (cache initial) (cache t) then 1 else 0) initial
    \<le>Nat.of_nat q*p"
proof -
  let ?V="\<lambda>M. if fmap_relation_transition R (cache initial) M then (1::ennreal) else 0"
  have step: "wp (probe key) (\<lambda>out. case out of None \<Rightarrow> 0
      | Some(e,t) \<Rightarrow> ?V (probe_cache t)) s \<le> ?V (probe_cache s)+p" for key s
  proof (cases "fmap_relation_transition R (cache initial) (probe_cache s)")
    case True
    have "wp (probe key) (\<lambda>out. case out of None \<Rightarrow> 0
        | Some(e,t) \<Rightarrow> ?V (probe_cache t)) s \<le>1"
      by (rule wp_le_const_on_support) (auto split: option.splits prod.splits)
    also have "...\<le>?V (probe_cache s)+p" using True by simp
    finally show ?thesis .
  next
    case False
    have "wp (probe key) (\<lambda>out. case out of None \<Rightarrow> 0
        | Some(e,t) \<Rightarrow> ?V (probe_cache t)) s \<le>
      wp (probe key) (\<lambda>out. case out of None \<Rightarrow> 0 | Some(e,t) \<Rightarrow>
        if fmap_relation_transition R (probe_cache s) (probe_cache t) then 1 else 0) s"
      by (rule wp_mono_on_support)
        (use False fmap_relation_transition_split in \<open>auto split: option.splits prod.splits\<close>)
    also have "...\<le>p" by (rule one)
    finally show ?thesis using False by simp
  qed
  show ?thesis by (rule oracle_program_additive_bound[OF logged step]) simp
qed

text \<open>A growing charge depends on a cache rank. The client proves its actual
single-probe score law, rank growth, and scalar recurrence. The certificate lifts
those facts to adaptive sequencing without replacing the scalar expression.\<close>

lemma oracle_program_growing_bound:
  fixes I :: "('k,'v) fmap \<Rightarrow> ennreal" and C :: "nat \<Rightarrow> nat \<Rightarrow> ennreal"
    and rank :: "('k,'v) fmap \<Rightarrow> nat"
  assumes logged: "oracle_program cache probe_cache probe q m"
    and step: "\<And>key s. wp (probe key)
      (\<lambda>out. case out of None \<Rightarrow> 0 | Some(e,t) \<Rightarrow> I (probe_cache t)) s
      \<le>I (probe_cache s)+C (rank (probe_cache s)) 1"
    and growth: "\<And>key s e t. Some(e,t)\<in>set_pmf (probe key s) \<Longrightarrow>
      rank (probe_cache t)\<le>Suc (rank (probe_cache s))"
    and left: "\<And>a b n. a\<le>b \<Longrightarrow> C a n\<le>C b n"
    and right: "\<And>c a b. a\<le>b \<Longrightarrow> C c a\<le>C c b"
    and charge: "\<And>c n. C c 1+C (Suc c) n\<le>C c (Suc n)"
    and zero: "\<And>c. C c 0=0" and initial: "I (cache s)=0"
  shows "wp m (\<lambda>out. case out of None \<Rightarrow> 0 | Some(x,t) \<Rightarrow> I (cache t)) s
    \<le>C (rank (cache s)) q"
proof -
  obtain L where rule: "oracle_rule cache probe_cache probe q m L"
    using logged unfolding oracle_program_def by blast
  have one: "wp (probe key)
      (\<lambda>out. case out of None \<Rightarrow> 0 | Some(e,t) \<Rightarrow>
        I (probe_cache t)+C (rank (probe_cache t)) n) t \<le>
      I (probe_cache t)+C (rank (probe_cache t)) (Suc n)" for key t n
  proof -
    let ?c="rank (probe_cache t)"
    have tail: "C (rank (probe_cache u)) n\<le>C (Suc ?c) n"
      if out: "Some(e,u)\<in>set_pmf (probe key t)" for e u
      by (rule left[OF growth[OF out]])
    have "wp (probe key) (\<lambda>out. case out of None \<Rightarrow> 0 | Some(e,u) \<Rightarrow>
        I (probe_cache u)+C (rank (probe_cache u)) n) t \<le>
      wp (probe key) (\<lambda>out.
        (case out of None \<Rightarrow> 0 | Some(e,u) \<Rightarrow> I (probe_cache u))+C (Suc ?c) n) t"
      by (rule wp_mono_on_support)
        (use tail in \<open>auto intro: add_left_mono split: option.splits prod.splits\<close>)
    also have "...=wp (probe key) (\<lambda>out. case out of None \<Rightarrow> 0
        | Some(e,u) \<Rightarrow> I (probe_cache u)) t+C (Suc ?c) n" by (simp add: wp_add)
    also have "...\<le>(I (probe_cache t)+C ?c 1)+C (Suc ?c) n"
      by (rule add_right_mono[OF step])
    also have "...\<le>I (probe_cache t)+C ?c (Suc n)"
      using charge[of ?c n] by (simp add: add.assoc)
    finally show ?thesis .
  qed
  have mono: "I M+C (rank M) a\<le>I M+C (rank M) b" if "a\<le>b" for a b M
    by (rule add_left_mono[OF right[OF that]])
  have potential: "oracle_potential probe_cache probe (\<lambda>fuel hist M. I M+C (rank M) fuel)"
    unfolding oracle_potential_def using mono one by blast
  have score: "wp L (\<lambda>out. case out of None \<Rightarrow> 0 | Some((x,es),t) \<Rightarrow>
      I (cache t)) s \<le>C (rank (cache s)) q"
    using oracle_ruleD[OF rule potential, where n=0 and s=s]
    unfolding initial by (simp add: zero cong: if_cong option.case_cong prod.case_cong)
  have trace: "oracle_trace cache q m L" using rule unfolding oracle_rule_def by blast
  have erase: "wp m (\<lambda>out. case out of None \<Rightarrow> 0 | Some(x,t) \<Rightarrow> I (cache t)) s =
      wp L (\<lambda>out. case out of None \<Rightarrow> 0 | Some((x,es),t) \<Rightarrow> I (cache t)) s"
    unfolding oracle_trace_wp_erase[OF trace]
    by (rule arg_cong[where f="\<lambda>P. wp L P s"], rule ext)
      (auto split: option.splits prod.splits)
  show ?thesis using score unfolding erase .
qed

end
