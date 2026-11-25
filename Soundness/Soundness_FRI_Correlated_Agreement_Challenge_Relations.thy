(*  Title:      Soundness_FRI_Correlated_Agreement_Challenge_Relations.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_Correlated_Agreement_Challenge_Relations
  imports
  "Stark.FRI_Challenge_Prefix_Facts" "Stark.Soundness_FRI_Correlated_Agreement_Parameter_Gate"
  "Stark.Controlled_RO_State_Relation"
begin

context soundness
begin

lemma fri_mca_online_trace_challenge_update[simp]:
 "fri_mca_online_bad_challenges d t i
    (channel_for_hash_map (fmupd (TraceFriChallenge c ast) y M)) rt =
  fri_mca_online_bad_challenges d t i (channel_for_hash_map M) rt"
 unfolding fri_mca_online_bad_challenges_def by simp

lemma fri_mca_online_composition_challenge_update[simp]:
 "fri_mca_online_bad_challenges d t i
    (channel_for_hash_map (fmupd (CompositionFriChallenge c ast) y M)) rt =
  fri_mca_online_bad_challenges d t i (channel_for_hash_map M) rt"
 unfolding fri_mca_online_bad_challenges_def by simp

lemma fri_mca_quarter_radii_le_initial:
 "fri_mca_quarter_radii i \<le> fri_mca_quarter_radii 0"
 unfolding fri_mca_quarter_radii_def fri_canonical_domain_at_length
 apply (simp only: power_Suc power_0 mult_1_right div_mult2_eq)
 by (rule div_le_mono) simp

definition fri_mca_direct_cap :: nat
where "fri_mca_direct_cap = max 1 (2*fri_mca_quarter_radii 0)"

lemma fri_mca_online_uniform_card:
 assumes ep: "clength*scale=2^N" and count: "m=ceil_log (Suc d)"
   and fit: "Suc m\<le>N" and rate: "4*fri_padded_degree_bound d\<le>clength*scale"
   and active: "i<m"
 shows "card (fri_mca_online_bad_challenges d (fri_mca_quarter_radii i) i state rt)
     \<le> fri_mca_direct_cap"
proof -
 have local: "card (fri_mca_online_bad_challenges d (fri_mca_quarter_radii i) i state rt)
     \<le> max 1 (2*fri_mca_quarter_radii i)"
   by (rule fri_mca_quarter_layer_card[OF ep _ _ rate]) (use active fit count in auto)
 also have "... \<le> fri_mca_direct_cap"
   using fri_mca_quarter_radii_le_initial[of i] unfolding fri_mca_direct_cap_def by simp
 finally show ?thesis .
qed

definition mca_conditioned_trace_fri_bad_challenge_relation
  :: "(('f protocol_hash_input, 'f) fmap) \<Rightarrow>
    'f protocol_hash_input \<Rightarrow> 'f \<Rightarrow> bool"
where
  "mca_conditioned_trace_fri_bad_challenge_relation M x y \<longleftrightarrow>
    (let s = channel_for_hash_map M in
      \<not> hash_map_output_collision s \<and>
      PState adversary_initial_state \<notin> hash_map_output_values s \<and>
      (\<exists>fr roots final j.
        length roots = ceil_log clength \<and>
        j < length roots \<and>
        ro_absorb_lookup_chain s (PState adversary_initial_state)
          (fr # take (Suc j) roots) final \<and>
        x = TraceFriChallenge j final \<and>
        y \<in> fri_mca_online_bad_challenges (clength - 1) (fri_mca_quarter_radii j) j s (roots ! j)))"

lemma mca_conditioned_trace_fri_bad_challenge_relationD:
  assumes rel:
    "mca_conditioned_trace_fri_bad_challenge_relation M x y"
  obtains fr roots final j where
    "\<not> hash_map_output_collision (channel_for_hash_map M)"
    "PState adversary_initial_state \<notin>
      hash_map_output_values (channel_for_hash_map M)"
    "length roots = ceil_log clength"
    "j < length roots"
    "ro_absorb_lookup_chain (channel_for_hash_map M)
      (PState adversary_initial_state)
      (fr # take (Suc j) roots) final"
    "x = TraceFriChallenge j final"
    "y \<in> fri_mca_online_bad_challenges (clength - 1) (fri_mca_quarter_radii j) j
      (channel_for_hash_map M) (roots ! j)"
  using rel
  unfolding mca_conditioned_trace_fri_bad_challenge_relation_def Let_def
  by blast

lemma mca_conditioned_trace_fri_bad_challenge_relation_fresh_update_pullback:
  assumes fresh: "fmlookup M x = None"
    and key_neq: "k \<noteq> x"
    and active_lookup: "fmlookup (fmupd x y M) k = Some z"
    and rel:
      "mca_conditioned_trace_fri_bad_challenge_relation
        (fmupd x y M) k z"
    and no_target: "y \<notin> conditioned_fri_relation_drift_targets M x"
  shows "mca_conditioned_trace_fri_bad_challenge_relation M k z"
proof -
  from mca_conditioned_trace_fri_bad_challenge_relationD[OF rel]
  obtain fr roots final j where
    clean_new:
      "\<not> hash_map_output_collision
        (channel_for_hash_map (fmupd x y M))"
    and no_initial_new:
      "PState adversary_initial_state \<notin>
        hash_map_output_values (channel_for_hash_map (fmupd x y M))"
    and roots_len: "length roots = ceil_log clength"
    and j_bound: "j < length roots"
    and chain_new:
      "ro_absorb_lookup_chain (channel_for_hash_map (fmupd x y M))
        (PState adversary_initial_state)
        (fr # take (Suc j) roots) final"
    and k_eq: "k = TraceFriChallenge j final"
    and z_bad_new:
      "z \<in> fri_mca_online_bad_challenges (clength - 1) (fri_mca_quarter_radii j) j
        (channel_for_hash_map (fmupd x y M)) (roots ! j)"
    .
  have old_lookup: "fmlookup M k = Some z"
    using active_lookup key_neq by simp
  have final_target: "final \<in> trace_fri_challenge_state_values M"
  proof -
    have "fmlookup M (TraceFriChallenge j final) = Some z"
      using old_lookup k_eq by simp
    then show ?thesis
      by (rule trace_fri_challenge_lookup_state_value)
  qed
  have root_in_messages: "roots ! j \<in> set (fr # take (Suc j) roots)"
    using nth_mem[of j "take (Suc j) roots"] j_bound
    by simp
  have final_in_union: "final\<in>trace_fri_challenge_state_values M \<union>
    composition_fri_challenge_state_values M" using final_target by simp
  note prefix = conditioned_fri_certificate_prefix_transport[
    OF fresh clean_new no_initial_new chain_new final_in_union root_in_messages no_target]
  note clean_old = prefix(1) and no_initial_old = prefix(2) and chain_old = prefix(3)
    and table_eq = prefix(4)[where len="length(fri_canonical_domain_at j)"]
  have z_bad_old:
      "z \<in> fri_mca_online_bad_challenges (clength - 1) (fri_mca_quarter_radii j) j
        (channel_for_hash_map M) (roots ! j)"
    using z_bad_new table_eq unfolding fri_mca_online_bad_challenges_def by simp
  show ?thesis
    unfolding mca_conditioned_trace_fri_bad_challenge_relation_def Let_def
    using clean_old no_initial_old roots_len j_bound chain_old
      k_eq z_bad_old
    by blast
qed

lemma mca_conditioned_trace_fri_bad_challenge_relation_drift_activation_imp_target:
  assumes fresh: "fmlookup M x = None"
    and drift:
      "hash_state_relation_drift_activation
        (mca_conditioned_trace_fri_bad_challenge_relation) M x y"
  shows "y \<in> conditioned_fri_relation_drift_targets M x"
  unfolding hash_relation_drift_fmap
  by (rule fmap_drift_target_from_pullback[OF _ drift[unfolded hash_relation_drift_fmap]])
    (rule mca_conditioned_trace_fri_bad_challenge_relation_fresh_update_pullback[OF fresh]; assumption)

definition mca_conditioned_composition_fri_bad_challenge_relation
  :: "(('f protocol_hash_input, 'f) fmap) \<Rightarrow>
      'f protocol_hash_input \<Rightarrow> 'f \<Rightarrow> bool"
where
  "mca_conditioned_composition_fri_bad_challenge_relation M x y \<longleftrightarrow>
    (let s = channel_for_hash_map M in
      \<not> hash_map_output_collision s \<and>
      PState adversary_initial_state \<notin> hash_map_output_values s \<and>
      (\<exists>fr trace_roots trace_final as dg roots final j.
        length trace_roots = ceil_log clength \<and>
        length as = length spec \<and>
        to_nat dg \<le> maxDegree \<and>
        length roots = ceil_log (Suc (to_nat dg)) \<and>
        j < length roots \<and>
        ro_absorb_lookup_chain s (PState adversary_initial_state)
          (composition_fri_challenge_prefix_messages
            fr trace_roots trace_final as dg roots j) final \<and>
        x = CompositionFriChallenge j final \<and>
        y \<in> fri_mca_online_bad_challenges (to_nat dg) (fri_mca_quarter_radii j) j s (roots ! j)))"

lemma mca_conditioned_composition_fri_bad_challenge_relationD:
  assumes rel:
    "mca_conditioned_composition_fri_bad_challenge_relation M x y"
  obtains fr trace_roots trace_final as dg roots final j where
    "\<not> hash_map_output_collision (channel_for_hash_map M)"
    "PState adversary_initial_state \<notin>
      hash_map_output_values (channel_for_hash_map M)"
    "length trace_roots = ceil_log clength"
    "length as = length spec"
    "to_nat dg \<le> maxDegree"
    "length roots = ceil_log (Suc (to_nat dg))"
    "j < length roots"
    "ro_absorb_lookup_chain (channel_for_hash_map M)
      (PState adversary_initial_state)
      (composition_fri_challenge_prefix_messages
        fr trace_roots trace_final as dg roots j) final"
    "x = CompositionFriChallenge j final"
    "y \<in> fri_mca_online_bad_challenges (to_nat dg) (fri_mca_quarter_radii j) j
      (channel_for_hash_map M) (roots ! j)"
  using rel
  unfolding mca_conditioned_composition_fri_bad_challenge_relation_def
    Let_def
  by blast

lemma
  mca_conditioned_composition_fri_bad_challenge_relation_fresh_update_pullback:
  assumes fresh: "fmlookup M x = None"
    and key_neq: "k \<noteq> x"
    and active_lookup: "fmlookup (fmupd x y M) k = Some z"
    and rel:
      "mca_conditioned_composition_fri_bad_challenge_relation
        (fmupd x y M) k z"
    and no_target: "y \<notin> conditioned_fri_relation_drift_targets M x"
  shows "mca_conditioned_composition_fri_bad_challenge_relation M k z"
proof -
  from mca_conditioned_composition_fri_bad_challenge_relationD[OF rel]
  obtain fr trace_roots trace_final as dg roots final j where
    clean_new:
      "\<not> hash_map_output_collision
        (channel_for_hash_map (fmupd x y M))"
    and no_initial_new:
      "PState adversary_initial_state \<notin>
        hash_map_output_values (channel_for_hash_map (fmupd x y M))"
    and trace_len: "length trace_roots = ceil_log clength"
    and alpha_len: "length as = length spec"
    and degree_bound: "to_nat dg \<le> maxDegree"
    and roots_len: "length roots = ceil_log (Suc (to_nat dg))"
    and j_bound: "j < length roots"
    and chain_new:
      "ro_absorb_lookup_chain (channel_for_hash_map (fmupd x y M))
        (PState adversary_initial_state)
        (composition_fri_challenge_prefix_messages
          fr trace_roots trace_final as dg roots j) final"
    and k_eq: "k = CompositionFriChallenge j final"
    and z_bad_new:
      "z \<in> fri_mca_online_bad_challenges (to_nat dg) (fri_mca_quarter_radii j) j
        (channel_for_hash_map (fmupd x y M)) (roots ! j)"
    .
  have old_lookup: "fmlookup M k = Some z"
    using active_lookup key_neq by simp
  have final_target:
      "final \<in> composition_fri_challenge_state_values M"
  proof -
    have "fmlookup M (CompositionFriChallenge j final) = Some z"
      using old_lookup k_eq by simp
    then show ?thesis
      by (rule composition_fri_challenge_lookup_state_value)
  qed
  have root_in_messages: "roots ! j \<in> set (composition_fri_challenge_prefix_messages fr trace_roots trace_final as dg roots j)"
    using nth_mem[of j "take (Suc j) roots"] j_bound
    unfolding composition_fri_challenge_prefix_messages_def by simp
  have final_in_union: "final\<in>trace_fri_challenge_state_values M \<union>
    composition_fri_challenge_state_values M" using final_target by simp
  note prefix = conditioned_fri_certificate_prefix_transport[
    OF fresh clean_new no_initial_new chain_new final_in_union root_in_messages no_target]
  note clean_old = prefix(1) and no_initial_old = prefix(2) and chain_old = prefix(3)
    and table_eq = prefix(4)[where len="length(fri_canonical_domain_at j)"]
  have z_bad_old:
      "z \<in> fri_mca_online_bad_challenges (to_nat dg) (fri_mca_quarter_radii j) j
        (channel_for_hash_map M) (roots ! j)"
    using z_bad_new table_eq unfolding fri_mca_online_bad_challenges_def by simp
  show ?thesis
    unfolding
      mca_conditioned_composition_fri_bad_challenge_relation_def Let_def
    using clean_old no_initial_old trace_len alpha_len degree_bound
      roots_len j_bound chain_old k_eq z_bad_old
    by blast
qed

lemma
  mca_conditioned_composition_fri_bad_challenge_relation_drift_activation_imp_target:
  assumes fresh: "fmlookup M x = None"
    and drift:
      "hash_state_relation_drift_activation
        (mca_conditioned_composition_fri_bad_challenge_relation)
        M x y"
  shows "y \<in> conditioned_fri_relation_drift_targets M x"
  unfolding hash_relation_drift_fmap
  by (rule fmap_drift_target_from_pullback[OF _ drift[unfolded hash_relation_drift_fmap]])
    (rule mca_conditioned_composition_fri_bad_challenge_relation_fresh_update_pullback[OF fresh]; assumption)

end

end
