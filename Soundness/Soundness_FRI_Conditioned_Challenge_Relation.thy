(*  Title:      Soundness_FRI_Conditioned_Challenge_Relation.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_Conditioned_Challenge_Relation
  imports
  "Stark.Soundness_FRI_First_Root_RO_Adaptive_Query_Budget" "Stark.FRI_Challenge_Certificate_Fibers"
begin

context soundness
begin

definition conditioned_trace_fri_bad_challenge_relation
  :: "(('f protocol_hash_input, 'f) fmap) \<Rightarrow>
      'f protocol_hash_input \<Rightarrow> 'f \<Rightarrow> bool"
where
  "conditioned_trace_fri_bad_challenge_relation M x y \<longleftrightarrow>
    (let s = channel_for_hash_map M in
      \<not> hash_map_output_collision s \<and>
      PState adversary_initial_state \<notin> hash_map_output_values s \<and>
      (\<exists>fr roots final j.
        length roots = ceil_log clength \<and>
        j < length roots \<and>
        ro_absorb_lookup_chain s (PState adversary_initial_state)
          (fr # take (Suc j) roots) final \<and>
        x = TraceFriChallenge j final \<and>
        y \<in> fri_online_bad_challenges (clength - 1) j s (roots ! j)))"

lemma conditioned_trace_fri_bad_challenge_relationD:
  assumes rel: "conditioned_trace_fri_bad_challenge_relation M x y"
  obtains fr roots final j where
    "\<not> hash_map_output_collision (channel_for_hash_map M)"
    "PState adversary_initial_state \<notin>
      hash_map_output_values (channel_for_hash_map M)"
    "length roots = ceil_log clength"
    "j < length roots"
    "ro_absorb_lookup_chain (channel_for_hash_map M)
      (PState adversary_initial_state) (fr # take (Suc j) roots) final"
    "x = TraceFriChallenge j final"
    "y \<in> fri_online_bad_challenges (clength - 1) j
      (channel_for_hash_map M) (roots ! j)"
  using rel
  unfolding conditioned_trace_fri_bad_challenge_relation_def Let_def
  by blast

lemma conditioned_trace_fri_bad_challenge_relation_direct_fiber_card_bound:
  "card {y.
      hash_state_relation_direct_activation
        conditioned_trace_fri_bad_challenge_relation M x y} \<le> 1"
apply (rule trace_fri_certificate_fiber_card_bound[
      where M=M and x=x and bad="\<lambda>s j rt. fri_online_bad_challenges (clength-1) j s rt" and m="ceil_log clength"])
  subgoal
    unfolding hash_state_relation_direct_activation_def hash_state_relation_active_def
      conditioned_trace_fri_bad_challenge_relation_def Let_def
    by blast
  subgoal by simp
  subgoal by (rule card_fri_online_bad_challenges_le_one)
  done

lemma conditioned_trace_fri_bad_challenge_relation_fresh_update_pullback:
  assumes fresh: "fmlookup M x = None"
    and key_neq: "k \<noteq> x"
    and active_lookup: "fmlookup (fmupd x y M) k = Some z"
    and rel:
      "conditioned_trace_fri_bad_challenge_relation (fmupd x y M) k z"
    and no_target: "y \<notin> conditioned_fri_relation_drift_targets M x"
  shows "conditioned_trace_fri_bad_challenge_relation M k z"
proof -
  from conditioned_trace_fri_bad_challenge_relationD[OF rel]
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
      "z \<in> fri_online_bad_challenges (clength - 1) j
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
  have root_in_take:
      "take (Suc j) roots ! j \<in> set (take (Suc j) roots)"
    by (rule nth_mem) (use j_bound in simp)
  have root_in_messages:
      "roots ! j \<in> set (fr # take (Suc j) roots)"
    using root_in_take j_bound by simp
  note prefix = conditioned_fri_certificate_prefix_transport[
    OF fresh clean_new no_initial_new chain_new _ root_in_messages no_target]
  have final_in_union: "final\<in>trace_fri_challenge_state_values M \<union>
      composition_fri_challenge_state_values M"
    using final_target by simp
  note clean_old = prefix(1)[OF final_in_union]
    and no_initial_old = prefix(2)[OF final_in_union]
    and chain_old = prefix(3)[OF final_in_union]
    and table_eq = prefix(4)[OF final_in_union, where len="length(fri_canonical_domain_at j)"]
  have z_bad_old:
      "z \<in> fri_online_bad_challenges (clength - 1) j
        (channel_for_hash_map M) (roots ! j)"
    using z_bad_new table_eq
    unfolding fri_online_bad_challenges_def
      fri_online_conceptual_layer_def
    by simp
  show ?thesis
    unfolding conditioned_trace_fri_bad_challenge_relation_def Let_def
    using clean_old no_initial_old roots_len j_bound chain_old
      k_eq z_bad_old
    by blast
qed

lemma conditioned_trace_fri_bad_challenge_relation_drift_fiber_card_bound:
  assumes fresh: "fmlookup M x = None"
  shows
    "card {y.
      hash_state_relation_drift_activation
        conditioned_trace_fri_bad_challenge_relation M x y}
      \<le> 7 * card (fmdom' M) + 2"
  unfolding hash_relation_drift_fmap
  by (rule fmap_drift_card_from_pullback[
      where T="conditioned_fri_relation_drift_targets M x",
      OF finite_conditioned_fri_relation_drift_targets card_conditioned_fri_relation_drift_targets_le])
    (rule conditioned_trace_fri_bad_challenge_relation_fresh_update_pullback[OF fresh]; assumption)

definition conditioned_fri_relation_bounded
  :: "nat \<Rightarrow>
      ((('f protocol_hash_input, 'f) fmap) \<Rightarrow>
        'f protocol_hash_input \<Rightarrow> 'f \<Rightarrow> bool) \<Rightarrow>
      (('f protocol_hash_input, 'f) fmap) \<Rightarrow>
      'f protocol_hash_input \<Rightarrow> 'f \<Rightarrow> bool"
where
  "conditioned_fri_relation_bounded L R M x y \<longleftrightarrow>
    card (fmdom' M) \<le> L \<and> R M x y"

lemma conditioned_fri_relation_bounded_fmap:
  "conditioned_fri_relation_bounded L R =
    fmap_guarded_relation (\<lambda>M. card (fmdom' M) \<le> L) R"
  by (intro ext) (simp add: conditioned_fri_relation_bounded_def fmap_guarded_relation_def)

lemma conditioned_fri_bounded_transition_fiber_card_bound:
  assumes fresh: "fmlookup M x = None"
    and direct:
      "card (fmdom' M) \<le> L \<Longrightarrow>
        card {y. hash_state_relation_direct_activation R M x y} \<le> b"
    and drift:
      "card (fmdom' M) \<le> L \<Longrightarrow>
        card {y. hash_state_relation_drift_activation R M x y} \<le> d"
  shows
    "card {y.
      hash_state_relation_transition
        (conditioned_fri_relation_bounded L R)
        M (fmupd x y M)}
      \<le> b + d"
  unfolding hash_relation_transition_fmap conditioned_fri_relation_bounded_fmap
  by (rule fmap_guarded_update_card[where U=UNIV, simplified])
    (use direct drift in \<open>auto simp: hash_relation_direct_fmap hash_relation_drift_fmap
      intro: fmap_domain_cap_update\<close>)

lemma conditioned_trace_fri_bounded_transition_fiber_card_bound:
  assumes fresh: "fmlookup M x = None"
  shows
    "card {y.
      hash_state_relation_transition
        (conditioned_fri_relation_bounded L
          conditioned_trace_fri_bad_challenge_relation)
        M (fmupd x y M)}
      \<le> 1 + (7 * L + 2)"
apply (rule conditioned_fri_bounded_transition_fiber_card_bound[OF fresh])
  subgoal by (rule conditioned_trace_fri_bad_challenge_relation_direct_fiber_card_bound)
  subgoal premises domain
    by (rule order_trans[OF conditioned_trace_fri_bad_challenge_relation_drift_fiber_card_bound[OF fresh]])
      (use domain in linarith)
  done

lemma
  wp_ro_checked_staged_transcript_with_query_witnesses_conditioned_trace_fri_relation:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
  defines "q \<equiv> ro_checked_staged_transcript_hash_query_budget_for budgets"
  shows
    "wp_event
      (ro_checked_staged_transcript_program_with_first_root_and_query_witnesses
        A)
      (hash_state_relation_transition_event
        (conditioned_fri_relation_bounded q
          conditioned_trace_fri_bad_challenge_relation)
        (HashMap adversary_initial_state))
      adversary_initial_state
      \<le> real (q * (1 + (7 * q + 2))) / real size"
unfolding q_def
  by (rule wp_ro_checked_staged_transcript_program_with_first_root_and_query_witnesses_adaptive_relation_bound_all_rounds[
        OF wf controlled])
    (rule conditioned_trace_fri_bounded_transition_fiber_card_bound)

definition conditioned_composition_fri_bad_challenge_relation
  :: "(('f protocol_hash_input, 'f) fmap) \<Rightarrow>
      'f protocol_hash_input \<Rightarrow> 'f \<Rightarrow> bool"
where
  "conditioned_composition_fri_bad_challenge_relation M x y \<longleftrightarrow>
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
        y \<in> fri_online_bad_challenges (to_nat dg) j s (roots ! j)))"

lemma conditioned_composition_fri_bad_challenge_relationD:
  assumes rel: "conditioned_composition_fri_bad_challenge_relation M x y"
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
    "y \<in> fri_online_bad_challenges (to_nat dg) j
      (channel_for_hash_map M) (roots ! j)"
  using rel
  unfolding conditioned_composition_fri_bad_challenge_relation_def Let_def
  by blast

lemma conditioned_composition_fri_bad_challenge_relation_direct_fiber_card_bound:
  "card {y.
      hash_state_relation_direct_activation
        conditioned_composition_fri_bad_challenge_relation M x y} \<le> 1"
apply (rule composition_fri_certificate_fiber_card_bound[
      where M=M and x=x and bad="\<lambda>s dg j rt. fri_online_bad_challenges (to_nat dg) j s rt"])
  subgoal
    unfolding hash_state_relation_direct_activation_def hash_state_relation_active_def
      conditioned_composition_fri_bad_challenge_relation_def Let_def
    by blast
  subgoal by simp
  subgoal by (rule card_fri_online_bad_challenges_le_one)
  done

lemma
  conditioned_composition_fri_bad_challenge_relation_fresh_update_pullback:
  assumes fresh: "fmlookup M x = None"
    and key_neq: "k \<noteq> x"
    and active_lookup: "fmlookup (fmupd x y M) k = Some z"
    and rel:
      "conditioned_composition_fri_bad_challenge_relation
        (fmupd x y M) k z"
    and no_target: "y \<notin> conditioned_fri_relation_drift_targets M x"
  shows "conditioned_composition_fri_bad_challenge_relation M k z"
proof -
  from conditioned_composition_fri_bad_challenge_relationD[OF rel]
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
      "z \<in> fri_online_bad_challenges (to_nat dg) j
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
  have root_in_take:
      "take (Suc j) roots ! j \<in> set (take (Suc j) roots)"
    by (rule nth_mem) (use j_bound in simp)
  have root_in_messages:
      "roots ! j \<in> set (composition_fri_challenge_prefix_messages
        fr trace_roots trace_final as dg roots j)"
    using root_in_take j_bound
    unfolding composition_fri_challenge_prefix_messages_def by simp
  note prefix = conditioned_fri_certificate_prefix_transport[
    OF fresh clean_new no_initial_new chain_new _ root_in_messages no_target]
  have final_in_union: "final\<in>trace_fri_challenge_state_values M \<union>
      composition_fri_challenge_state_values M"
    using final_target by simp
  note clean_old = prefix(1)[OF final_in_union]
    and no_initial_old = prefix(2)[OF final_in_union]
    and chain_old = prefix(3)[OF final_in_union]
    and table_eq = prefix(4)[OF final_in_union, where len="length(fri_canonical_domain_at j)"]
  have z_bad_old:
      "z \<in> fri_online_bad_challenges (to_nat dg) j
        (channel_for_hash_map M) (roots ! j)"
    using z_bad_new table_eq
    unfolding fri_online_bad_challenges_def
      fri_online_conceptual_layer_def
    by simp
  show ?thesis
    unfolding
      conditioned_composition_fri_bad_challenge_relation_def Let_def
    using clean_old no_initial_old trace_len alpha_len degree_bound
      roots_len j_bound chain_old k_eq z_bad_old
    by blast
qed

lemma conditioned_composition_fri_bad_challenge_relation_drift_fiber_card_bound:
  assumes fresh: "fmlookup M x = None"
  shows
    "card {y.
      hash_state_relation_drift_activation
        conditioned_composition_fri_bad_challenge_relation M x y}
      \<le> 7 * card (fmdom' M) + 2"
  unfolding hash_relation_drift_fmap
  by (rule fmap_drift_card_from_pullback[
      where T="conditioned_fri_relation_drift_targets M x",
      OF finite_conditioned_fri_relation_drift_targets card_conditioned_fri_relation_drift_targets_le])
    (rule conditioned_composition_fri_bad_challenge_relation_fresh_update_pullback[OF fresh]; assumption)

lemma conditioned_composition_fri_bounded_transition_fiber_card_bound:
  assumes fresh: "fmlookup M x = None"
  shows
    "card {y.
      hash_state_relation_transition
        (conditioned_fri_relation_bounded L
          conditioned_composition_fri_bad_challenge_relation)
        M (fmupd x y M)}
      \<le> 1 + (7 * L + 2)"
apply (rule conditioned_fri_bounded_transition_fiber_card_bound[OF fresh])
  subgoal by (rule conditioned_composition_fri_bad_challenge_relation_direct_fiber_card_bound)
  subgoal premises domain
    by (rule order_trans[OF conditioned_composition_fri_bad_challenge_relation_drift_fiber_card_bound[OF fresh]])
      (use domain in linarith)
  done

lemma
  wp_ro_checked_staged_transcript_with_query_witnesses_conditioned_composition_fri_relation:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
  defines "q \<equiv> ro_checked_staged_transcript_hash_query_budget_for budgets"
  shows
    "wp_event
      (ro_checked_staged_transcript_program_with_first_root_and_query_witnesses
        A)
      (hash_state_relation_transition_event
        (conditioned_fri_relation_bounded q
          conditioned_composition_fri_bad_challenge_relation)
        (HashMap adversary_initial_state))
      adversary_initial_state
      \<le> real (q * (1 + (7 * q + 2))) / real size"
unfolding q_def
  by (rule wp_ro_checked_staged_transcript_program_with_first_root_and_query_witnesses_adaptive_relation_bound_all_rounds[
        OF wf controlled])
    (rule conditioned_composition_fri_bounded_transition_fiber_card_bound)

end

end
