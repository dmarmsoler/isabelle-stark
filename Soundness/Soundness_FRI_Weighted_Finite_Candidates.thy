(*  Title:      Soundness_FRI_Weighted_Finite_Candidates.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_Weighted_Finite_Candidates
  imports
  "Stark.Soundness_FRI_Weighted_Query_Routing"
begin

context soundness
begin

abbreviation ro_mca_weighted_semantic_base where
  "ro_mca_weighted_semantic_base rT rC \<equiv> real (query_raw_preimage_card_envelope
    (mca_decoded_semantic_query_index_bound rT rC)) / real size"

definition ep_mass :: "'f set \<Rightarrow> real" where
  "ep_mass A = real (card A) / real size"

end

datatype 'a fc_account =
  FC_Pre "'a set" "'a set" | FC_Live 'a | FC_Won | FC_Lost

context soundness
begin

definition fc_valid where
  "fc_valid S acc \<longleftrightarrow> (case acc of FC_Pre W B \<Rightarrow> W\<subseteq>B \<and> B\<subseteq>S
    | FC_Live z \<Rightarrow> z\<in>S | FC_Won \<Rightarrow> True | FC_Lost \<Rightarrow> True)"

end

context soundness
begin

lemma channel_for_hash_map_fmsubset:
  "channel_for_hash_map M \<le> channel_for_hash_map U \<longleftrightarrow> M \<subseteq>\<^sub>f U"
proof -
  have lookup: "(fmlookup M k=None \<or> fmlookup M k=fmlookup U k) \<longleftrightarrow>
      (\<forall>v. fmlookup M k=Some v \<longrightarrow> fmlookup U k=Some v)" for k
    by (cases "fmlookup M k") auto
  show ?thesis unfolding channel_for_hash_map_def less_eq_hash_ext_def less_eq_fmap_def
    fmsubset_alt_def fmpred_iff by (simp add: lookup)
qed

lemma fc_history_extension:
  assumes "fc_history M es U"
  shows "channel_for_hash_map M \<le> channel_for_hash_map U"
  unfolding channel_for_hash_map_fmsubset
  by (rule fmap_consistent_history_extension) (use assms in \<open>simp add: fc_history_generic\<close>)

lemma fc_history_member:
  assumes history: "fc_history M es U" and member: "e\<in>set es"
  obtains Me k x where "e=(Me,k,x)"
    "channel_for_hash_map M \<le> channel_for_hash_map Me"
    "channel_for_hash_map Me \<le> channel_for_hash_map U"
    "channel_for_hash_map (fmupd k x Me) \<le> channel_for_hash_map U"
    "fmlookup U k=Some x"
  using history member that
  unfolding fc_history_generic channel_for_hash_map_fmsubset
  by (blast elim: fmap_consistent_history_member)

end

context soundness
begin

definition fc_target where
  "fc_target R M = weighted_semantic_interval_targets M \<union> R"

definition fc_bad_record where
  "fc_bad_record R e \<longleftrightarrow> (case e of (M,k,x) \<Rightarrow>
    fmlookup M k=None \<and> x\<in>fc_target R M)"

definition fc_no_bad where
  "fc_no_bad R es \<longleftrightarrow> (\<forall>e\<in>set es. \<not> fc_bad_record R e)"

lemma fc_target_mono:
  assumes ext: "channel_for_hash_map M \<le> channel_for_hash_map U"
  shows "fc_target R M \<subseteq> fc_target R U"
proof -
  have keep: "\<And>k x. fmlookup M k=Some x \<Longrightarrow> fmlookup U k=Some x"
  proof -
    fix k x
    assume old: "fmlookup M k=Some x"
    have lookup: "fmlookup (HashMap (channel_for_hash_map M)) k=Some x"
      using old by (simp add: channel_for_hash_map_def)
    show "fmlookup U k=Some x" using hash_extension_lookup[OF lookup ext]
      by (simp add: channel_for_hash_map_def)
  qed
  have ai: "transcript_absorb_input_values M \<subseteq> transcript_absorb_input_values U"
    unfolding transcript_absorb_input_values_def using keep by blast
  have am: "transcript_absorb_message_values M \<subseteq> transcript_absorb_message_values U"
    unfolding transcript_absorb_message_values_def using keep by blast
  have qi: "query_index_state_values M \<subseteq> query_index_state_values U"
    unfolding query_index_state_values_def using keep by blast
  have mc: "hash_map_merkle_child_values (channel_for_hash_map M) \<subseteq>
    hash_map_merkle_child_values (channel_for_hash_map U)"
    unfolding hash_map_merkle_child_values_def merkle_node_child_output_relation_def
      channel_for_hash_map_def
    using keep by (auto; blast)
  show ?thesis using ai am qi mc
    unfolding fc_target_def weighted_semantic_interval_targets_def by blast
qed

lemma fc_target_card:
  "card (fc_target R M) \<le> 5*card (fmdom' M)+card R"
  using card_Un_le[of "weighted_semantic_interval_targets M" R] weighted_semantic_interval_targets_card[of M]
  unfolding fc_target_def by linarith

lemma fc_history_no_target_hit:
  assumes history: "fc_history M es U" and no_bad: "fc_no_bad R es"
  shows "\<not> hash_map_new_output_hit (fc_target R M)
    (channel_for_hash_map M) (channel_for_hash_map U)"
proof -
  have mono: "\<And>M U. M \<subseteq>\<^sub>f U \<Longrightarrow> fc_target R M \<subseteq> fc_target R U"
    by (rule fc_target_mono) (simp only: channel_for_hash_map_fmsubset)
  have no_hit: "\<not> fmap_new_output (fc_target R M) M U"
    by (rule fmap_consistent_history_no_new_target[where T="fc_target R", OF _ mono])
      (use history no_bad in \<open>auto simp: fc_history_generic fc_no_bad_def fc_bad_record_def\<close>)
  show ?thesis using no_hit
    unfolding hash_map_new_output_hit_shared_def by (simp add: channel_for_hash_map_def)
qed

fun fc_charge where
  "fc_charge R 0 hcap = (0::real)"
| "fc_charge R (Suc n) hcap =
    real (5*hcap+card R) / real size + fc_charge R n (Suc hcap)"

lemma fc_charge_nonneg [simp]: "0 \<le> fc_charge R n hcap"
  by (induction n arbitrary: hcap) auto

lemma fc_bad_probe_bound:
  "wp_event (pair_probe k)
    (\<lambda>out. case out of None \<Rightarrow> False | Some (e,t) \<Rightarrow> fc_bad_record R e) s \<le>
    real (5*card (fmdom' (HashMap s))+card R) / real size"
proof (cases "fmlookup (HashMap s) k=None")
  case True
  have exact: "wp_event (pair_probe k)
      (\<lambda>out. case out of None \<Rightarrow> False | Some (e,t) \<Rightarrow> fc_bad_record R e) s =
    ep_mass (fc_target R (HashMap s))"
    unfolding fc_bad_record_def ep_mass_def
    by (simp add: wp_event_def pair_probe_apply vimage_def hash_dist_fresh_event[OF True] True)
  show ?thesis unfolding exact ep_mass_def by (rule real_nat_divide_right_mono[OF fc_target_card])
next
  case False
  have zero: "wp_event (pair_probe k)
      (\<lambda>out. case out of None \<Rightarrow> False | Some (e,t) \<Rightarrow> fc_bad_record R e) s = 0"
    using False unfolding fc_bad_record_def
    by (simp add: wp_event_def pair_probe_apply vimage_def False)
  show ?thesis by (simp add: zero)
qed

definition fc_bad_count :: "'f set \<Rightarrow> (('f protocol_hash_input,'f) fmap \<times> 'f protocol_hash_input \<times> 'f) list \<Rightarrow> ennreal" where
  "fc_bad_count R hist = sum_list (map (\<lambda>e. if fc_bad_record R e then 1 else 0) hist)"

lemma fc_bad_count_append:
  "fc_bad_count R (hist@[e]) = fc_bad_count R hist + (if fc_bad_record R e then 1 else 0)"
  by (simp add: fc_bad_count_def)

lemma fc_probe_card:
  assumes out: "Some (e,t)\<in>set_pmf ((pair_probe k) s)"
    and cap: "card (fmdom' (HashMap s))\<le>hcap"
  shows "card (fmdom' (HashMap t))\<le>Suc hcap"
proof -
  obtain raw where t: "t=s\<lparr>HashMap:=fmupd k raw (HashMap s)\<rparr>"
    by (rule pair_probe_outcome[OF out])
  have "card (fmdom' (HashMap t))\<le>Suc (card (fmdom' (HashMap s)))"
    by (simp add: t card_insert_if)
  also have "...\<le>Suc hcap" using cap by simp
  finally show ?thesis .
qed

lemma fc_bad_count_detects:
  "\<not>fc_no_bad R hist \<Longrightarrow> 1\<le>fc_bad_count R hist"
  by (induction hist) (auto simp: fc_no_bad_def fc_bad_count_def)

end

setup \<open>Sign.root_path #> Sign.add_path "Soundness_FRI_Weighted_Program_Logging"\<close>

context soundness
begin

lemma ll_charge_add:
  "fc_charge R (q+r) hcap = fc_charge R q hcap+fc_charge R r (hcap+q)"
  by (induction q arbitrary: hcap) (simp_all add: add.assoc)

lemma ll_charge_mono_h:
  assumes le: "hcap\<le>hcap'"
  shows "fc_charge R n hcap\<le>fc_charge R n hcap'"
  using le
proof (induction n arbitrary: hcap hcap')
  case 0
  show ?case by simp
next
  case (Suc n)
  show ?case unfolding fc_charge.simps
    by (rule add_mono)
      (rule real_nat_divide_right_mono, use Suc.prems in linarith,
       rule Suc.IH, use Suc.prems in simp)
qed

lemma ll_charge_mono_n:
  assumes le: "q\<le>r"
  shows "fc_charge R q hcap\<le>fc_charge R r hcap"
proof -
  obtain d where r: "r=q+d" using le by (auto simp: le_iff_add)
  show ?thesis by (simp add: r ll_charge_add)
qed

lemma ll_ledger_potential:
  fixes R :: "'f set"
  shows "lp_potential (\<lambda>n hist M. fc_bad_count R hist+ennreal (fc_charge R n (card (fmdom' M))))"
proof -
  have mono: "fc_bad_count R hist+ennreal (fc_charge R a (card (fmdom' M))) \<le>
      fc_bad_count R hist+ennreal (fc_charge R b (card (fmdom' M)))"
    if "a\<le>b" for a b hist and M :: "('f protocol_hash_input,'f) fmap"
    by (intro add_left_mono ennreal_leI ll_charge_mono_n[OF that])
  have one: "wp (pair_probe k) (\<lambda>out. case out of None \<Rightarrow> 0 | Some (e,t) \<Rightarrow>
        fc_bad_count R (hist@[e])+ennreal (fc_charge R n (card (fmdom' (HashMap t))))) s
      \<le> fc_bad_count R hist+ennreal (fc_charge R (Suc n) (card (fmdom' (HashMap s))))" for k hist n s
  proof -
    let ?h="card (fmdom' (HashMap s))"
    let ?tail="ennreal (fc_charge R n (Suc ?h))"
    let ?I="\<lambda>out. case out of None \<Rightarrow> 0 | Some (e,t) \<Rightarrow> if fc_bad_record R e then 1 else 0"
    have point: "ennreal (fc_charge R n (card (fmdom' (HashMap t))))\<le>?tail"
      if out: "Some (e,t)\<in>set_pmf ((pair_probe k) s)" for e t
      by (intro ennreal_leI ll_charge_mono_h[OF fc_probe_card[OF out order_refl]])
    have "wp (pair_probe k) (\<lambda>out. case out of None \<Rightarrow> 0 | Some (e,t) \<Rightarrow>
        fc_bad_count R (hist@[e])+ennreal (fc_charge R n (card (fmdom' (HashMap t))))) s
        \<le> wp (pair_probe k) (\<lambda>out. ?I out+(fc_bad_count R hist+?tail)) s"
      by (rule wp_mono_on_support)
        (use point in \<open>auto simp: fc_bad_count_append add.commute add.left_commute
          intro: add_left_mono split: option.splits prod.splits\<close>)
    also have "... = ennreal (wp_event (pair_probe k)
        (\<lambda>out. case out of None \<Rightarrow> False | Some (e,t) \<Rightarrow> fc_bad_record R e) s)
        +(fc_bad_count R hist+?tail)"
      unfolding causal_wp_add causal_wp_const wp_event_expectation
      by (rule arg_cong[where f="\<lambda>P. wp (pair_probe k) P s+(fc_bad_count R hist+?tail)"], rule ext)
        (auto split: option.splits prod.splits)
    also have "... \<le> ennreal (real (5*?h+card R)/real size)+(fc_bad_count R hist+?tail)"
      by (intro add_right_mono ennreal_leI fc_bad_probe_bound)
    finally show ?thesis by (simp add: ennreal_plus add.assoc add.commute add.left_commute)
  qed
  show ?thesis using mono one unfolding lp_potential_def by blast
qed

lemma ll_logged_bad_count:
  fixes R :: "'f set"
  assumes logged: "lp_rule q m L"
    and cap: "card (fmdom' (HashMap s))\<le>hcap"
  shows "wp L (\<lambda>out. case out of None \<Rightarrow> 0 | Some ((x,es),t) \<Rightarrow> fc_bad_count R es) s
    \<le> ennreal (fc_charge R q hcap)"
proof -
  have "wp L (\<lambda>out. case out of None \<Rightarrow> 0 | Some ((x,es),t) \<Rightarrow> fc_bad_count R es) s \<le>
    wp L (\<lambda>out. case out of None \<Rightarrow> 0 | Some ((x,es),t) \<Rightarrow>
      fc_bad_count R ([]@es)+ennreal (fc_charge R 0 (card (fmdom' (HashMap t))))) s"
    by (rule wp_mono_on_support) (auto split: option.splits prod.splits)
  also have "... \<le> ennreal (fc_charge R q (card (fmdom' (HashMap s))))"
    using lp_ruleD[OF logged ll_ledger_potential[where R=R], where n=0 and hist="[]" and s=s]
    by (simp add: fc_bad_count_def)
  also have "... \<le> ennreal (fc_charge R q hcap)" by (intro ennreal_leI ll_charge_mono_h[OF cap])
  finally show ?thesis .
qed

end

setup \<open>Sign.root_path #> Sign.add_path "Soundness_FRI_Weighted_Finite_Candidates"\<close>


end
