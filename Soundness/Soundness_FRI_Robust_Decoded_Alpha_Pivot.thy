(*  Title:      Soundness_FRI_Robust_Decoded_Alpha_Pivot.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_Robust_Decoded_Alpha_Pivot
  imports
  "Stark.Soundness_FRI_RO_Actual_Query_Trace_Composition_Alpha_Pivot_Outcome_Bridge" "Stark.Probability_WP_Bounds" "Stark.Soundness_Conceptual_Query_Current" "Stark.Soundness_FRI_Robust_Decoded_Semantics"
begin

context soundness
begin

definition robust_alpha_pivot_trace_table
  :: "(('f protocol_hash_input, 'f) fmap) \<Rightarrow> 'f \<Rightarrow> 'f list \<Rightarrow> 'f list"
where
  "robust_alpha_pivot_trace_table M fr trace_roots =
    fri_canonical_decoded_table (clength - 1)
      (alpha_pivot_trace_table M fr trace_roots)"

definition robust_alpha_pivot_absorbed_query_relation
  :: "(('f protocol_hash_input, 'f) fmap \<Rightarrow>
      'f protocol_hash_input \<Rightarrow> 'f \<Rightarrow> bool)"
where
  "robust_alpha_pivot_absorbed_query_relation M x y \<longleftrightarrow>
    (let s = channel_for_hash_map M in
      \<not> hash_map_output_collision s \<and>
      PState adversary_initial_state \<notin> hash_map_output_values s \<and>
      (\<exists>fr trace_roots trace_final alpha_start alpha_prefix pivot_state.
        length trace_roots = ceil_log clength \<and>
        ro_absorb_lookup_chain s (PState adversary_initial_state)
          ([fr] @ trace_roots @ [trace_final]) alpha_start \<and>
        ro_alpha_lookup_prefix M
          (PAlphaCounter adversary_initial_state)
          alpha_start alpha_prefix pivot_state \<and>
        length alpha_prefix =
          composition_alpha_pivot
            (low_degree_trace_witness
              (robust_alpha_pivot_trace_table M fr trace_roots)) \<and>
        x = AlphaChallenge
          (PAlphaCounter adversary_initial_state + length alpha_prefix)
          pivot_state \<and>
        y \<in> composition_trace_bad_alpha_pivot_values
          (robust_alpha_pivot_trace_table M fr trace_roots)
          alpha_prefix))"

lemma robust_alpha_pivot_absorbed_query_relationD:
  assumes rel: "robust_alpha_pivot_absorbed_query_relation M x y"
  obtains fr trace_roots trace_final alpha_start alpha_prefix pivot_state
  where
    "\<not> hash_map_output_collision (channel_for_hash_map M)"
    "PState adversary_initial_state \<notin>
      hash_map_output_values (channel_for_hash_map M)"
    "length trace_roots = ceil_log clength"
    "ro_absorb_lookup_chain (channel_for_hash_map M)
      (PState adversary_initial_state)
      ([fr] @ trace_roots @ [trace_final]) alpha_start"
    "ro_alpha_lookup_prefix M
      (PAlphaCounter adversary_initial_state)
      alpha_start alpha_prefix pivot_state"
    "length alpha_prefix =
      composition_alpha_pivot
        (low_degree_trace_witness
          (robust_alpha_pivot_trace_table M fr trace_roots))"
    "x = AlphaChallenge
      (PAlphaCounter adversary_initial_state + length alpha_prefix)
      pivot_state"
    "y \<in> composition_trace_bad_alpha_pivot_values
      (robust_alpha_pivot_trace_table M fr trace_roots)
      alpha_prefix"
  using rel
  unfolding robust_alpha_pivot_absorbed_query_relation_def Let_def
  by blast

lemma robust_alpha_pivot_absorbed_query_relation_direct_fiber_card_bound:
  "card {y.
      hash_state_relation_direct_activation
        robust_alpha_pivot_absorbed_query_relation M x y} \<le> 1"
  by (rule alpha_pivot_view_fiber_card_bound[where M=M and x=x
      and V="fri_canonical_decoded_table (clength - 1)"])
    (unfold hash_state_relation_direct_activation_def hash_state_relation_active_def
      robust_alpha_pivot_absorbed_query_relation_def robust_alpha_pivot_trace_table_def Let_def; blast)


lemma robust_alpha_pivot_absorbed_query_relation_fresh_update_pullback:
  assumes fresh: "fmlookup M x = None"
    and key_neq: "k \<noteq> x"
    and active_lookup: "fmlookup (fmupd x y M) k = Some z"
    and rel:
      "robust_alpha_pivot_absorbed_query_relation (fmupd x y M) k z"
    and no_target: "y \<notin> alpha_pivot_relation_drift_targets M x"
  shows "robust_alpha_pivot_absorbed_query_relation M k z"
proof -
  from robust_alpha_pivot_absorbed_query_relationD[OF rel]
  obtain fr trace_roots trace_final alpha_start alpha_prefix pivot_state where
    clean_new:
      "\<not> hash_map_output_collision
        (channel_for_hash_map (fmupd x y M))"
    and no_initial_new:
      "PState adversary_initial_state \<notin>
        hash_map_output_values (channel_for_hash_map (fmupd x y M))"
    and trace_len: "length trace_roots = ceil_log clength"
    and header_chain_new:
      "ro_absorb_lookup_chain
        (channel_for_hash_map (fmupd x y M))
        (PState adversary_initial_state)
        ([fr] @ trace_roots @ [trace_final]) alpha_start"
    and alpha_chain_new:
      "ro_alpha_lookup_prefix (fmupd x y M)
        (PAlphaCounter adversary_initial_state)
        alpha_start alpha_prefix pivot_state"
    and pivot_len_new:
      "length alpha_prefix =
        composition_alpha_pivot
          (low_degree_trace_witness
            (robust_alpha_pivot_trace_table (fmupd x y M) fr trace_roots))"
    and k_eq:
      "k = AlphaChallenge
        (PAlphaCounter adversary_initial_state + length alpha_prefix)
        pivot_state"
    and z_mem_new:
      "z \<in> composition_trace_bad_alpha_pivot_values
        (robust_alpha_pivot_trace_table (fmupd x y M) fr trace_roots)
        alpha_prefix"
    .
  have old_lookup: "fmlookup M k = Some z"
    using active_lookup key_neq by simp
  have pivot_target: "pivot_state \<in> alpha_challenge_state_values M"
  proof -
    have
      "fmlookup M
        (AlphaChallenge
          (PAlphaCounter adversary_initial_state + length alpha_prefix)
          pivot_state) = Some z"
      using old_lookup k_eq by simp
    then show ?thesis by (rule alpha_challenge_lookup_state_value)
  qed
  note prefix = alpha_pivot_certificate_prefix_transport[
    OF fresh clean_new no_initial_new header_chain_new alpha_chain_new pivot_target no_target]
  note clean_old = prefix(1) and no_initial_old = prefix(2)
    and header_chain_old = prefix(3) and alpha_chain_old = prefix(4)
  have trace_table_eq:
      "robust_alpha_pivot_trace_table (fmupd x y M) fr trace_roots =
       robust_alpha_pivot_trace_table M fr trace_roots"
    using prefix(5) unfolding robust_alpha_pivot_trace_table_def by simp
  have pivot_len_old:
      "length alpha_prefix =
        composition_alpha_pivot
          (low_degree_trace_witness
            (robust_alpha_pivot_trace_table M fr trace_roots))"
    using pivot_len_new trace_table_eq by simp
  have z_mem_old:
      "z \<in> composition_trace_bad_alpha_pivot_values
        (robust_alpha_pivot_trace_table M fr trace_roots)
        alpha_prefix"
    using z_mem_new trace_table_eq by simp
  show ?thesis
    unfolding robust_alpha_pivot_absorbed_query_relation_def Let_def
    using clean_old no_initial_old trace_len
      header_chain_old alpha_chain_old pivot_len_old k_eq z_mem_old
    by blast
qed

lemma robust_alpha_pivot_absorbed_query_relation_drift_activation_imp_target:
  assumes fresh: "fmlookup M x = None"
    and drift:
      "hash_state_relation_drift_activation
        robust_alpha_pivot_absorbed_query_relation M x y"
  shows "y \<in> alpha_pivot_relation_drift_targets M x"
  unfolding hash_relation_drift_fmap
  by (rule fmap_drift_target_from_pullback[OF _ drift[unfolded hash_relation_drift_fmap]])
    (rule robust_alpha_pivot_absorbed_query_relation_fresh_update_pullback[OF fresh]; assumption)


lemma robust_alpha_pivot_absorbed_query_relation_drift_fiber_card_bound:
  assumes fresh: "fmlookup M x = None"
  shows
    "card {y.
      hash_state_relation_drift_activation
        robust_alpha_pivot_absorbed_query_relation M x y}
      \<le> 6 * card (fmdom' M) + 2"
  unfolding hash_relation_drift_fmap
  by (rule fmap_drift_card_from_pullback[where T="alpha_pivot_relation_drift_targets M x",
      OF finite_alpha_pivot_relation_drift_targets card_alpha_pivot_relation_drift_targets_le])
    (rule robust_alpha_pivot_absorbed_query_relation_fresh_update_pullback[OF fresh]; assumption)


lemma robust_alpha_pivot_bounded_transition_fiber_card_bound:
  assumes fresh: "fmlookup M x = None"
  shows
    "card {y.
      hash_state_relation_transition
        (conditioned_fri_relation_bounded L
          robust_alpha_pivot_absorbed_query_relation)
        M (fmupd x y M)}
      \<le> 1 + (6 * L + 2)"
  apply (rule conditioned_fri_bounded_transition_fiber_card_bound[OF fresh])
    subgoal by (rule robust_alpha_pivot_absorbed_query_relation_direct_fiber_card_bound)
    subgoal premises domain
      by (rule order_trans[OF
        robust_alpha_pivot_absorbed_query_relation_drift_fiber_card_bound[OF fresh]])
        (use domain in linarith)
    done

lemma
  wp_ro_checked_staged_transcript_with_query_witnesses_robust_alpha_pivot_relation:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
  defines "q \<equiv> ro_checked_staged_transcript_hash_query_budget_for budgets"
  shows
    "wp_event
      (ro_checked_staged_transcript_program_with_first_root_and_query_witnesses
        A)
      (hash_state_relation_transition_event
        (conditioned_fri_relation_bounded q
          robust_alpha_pivot_absorbed_query_relation)
        (HashMap adversary_initial_state))
      adversary_initial_state
      \<le> real (q * (1 + (6 * q + 2))) / real size"
  unfolding q_def
  by (rule wp_ro_checked_staged_transcript_program_with_first_root_and_query_witnesses_adaptive_relation_bound_all_rounds[
        OF wf controlled])
    (rule robust_alpha_pivot_bounded_transition_fiber_card_bound)

definition robust_first_trace_fri_root_prefix_first_table
where
  "robust_first_trace_fri_root_prefix_first_table prefix prefix_state =
    fri_canonical_decoded_table (clength - 1)
      (first_trace_fri_root_prefix_first_table prefix prefix_state)"

definition robust_alpha_pivot_absorbed_query_relation_bounded
  :: "nat \<Rightarrow> (('f protocol_hash_input, 'f) fmap) \<Rightarrow>
      'f protocol_hash_input \<Rightarrow> 'f \<Rightarrow> bool"
where
  "robust_alpha_pivot_absorbed_query_relation_bounded L M x y \<longleftrightarrow>
    card (fmdom' M) \<le> L \<and>
    robust_alpha_pivot_absorbed_query_relation M x y"

lemma robust_alpha_pivot_absorbed_query_relation_bounded_eq:
  "robust_alpha_pivot_absorbed_query_relation_bounded L =
    conditioned_fri_relation_bounded L
      robust_alpha_pivot_absorbed_query_relation"
  by (rule ext)+
    (simp add: robust_alpha_pivot_absorbed_query_relation_bounded_def
      conditioned_fri_relation_bounded_def)

lemma robust_trace_composition_bad_alpha_imp_alpha_pivot_relation_transition:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
    and nonempty: "0 < ceil_log clength"
    and outcome:
      "Some ((((prefix, prefix_state), data, query_start, raws, query_states),
          attacker_state)) \<in>
        set_pmf
          ((ro_checked_staged_transcript_program_with_first_root_and_query_witnesses
              A)
            adversary_initial_state)"
    and clean: "\<not> hash_map_output_collision attacker_state"
    and no_initial:
      "PState adversary_initial_state \<notin>
        hash_map_output_values attacker_state"
    and no_trace_merkle:
      "\<not> hash_map_new_output_hit
        (first_trace_fri_root_prefix_merkle_targets prefix prefix_state)
        prefix_state attacker_state"
    and as_bad:
      "staged_alphas data \<in>
        composition_trace_bad_alpha_space
          (robust_first_trace_fri_root_prefix_first_table prefix prefix_state)"
  shows
    "hash_state_relation_transition
      (robust_alpha_pivot_absorbed_query_relation_bounded
        (ro_checked_staged_transcript_hash_query_budget_for budgets))
      (HashMap adversary_initial_state)
      (HashMap attacker_state)"
proof -
  let ?table = "robust_alpha_pivot_trace_table (HashMap attacker_state)
    (staged_trace_root data) (staged_trace_fri_roots data)"
  have stable: "?table = robust_first_trace_fri_root_prefix_first_table prefix prefix_state"
    using ro_checked_staged_first_root_alpha_table_stable[
      OF wf controlled nonempty outcome clean no_trace_merkle]
    unfolding robust_alpha_pivot_trace_table_def robust_first_trace_fri_root_prefix_first_table_def by simp
  have bad: "staged_alphas data \<in> composition_trace_bad_alpha_space ?table"
    using as_bad stable by simp
  have original_out: "Some (data, attacker_state) \<in>
      set_pmf ((ro_checked_staged_transcript_program A) adversary_initial_state)"
    by (rule ro_checked_staged_transcript_program_with_first_root_projection_outcome_all_rounds[OF outcome])
  from ro_checked_staged_bad_alpha_pivot_certificate[OF wf controlled original_out bad]
  obtain alpha_start alpha_prefix pivot_state z where cert:
    "length (staged_trace_fri_roots data) = ceil_log clength"
    "ro_absorb_lookup_chain (channel_for_hash_map (HashMap attacker_state))
      (PState adversary_initial_state)
      ([staged_trace_root data] @ staged_trace_fri_roots data @ [staged_trace_final data]) alpha_start"
    "ro_alpha_lookup_prefix (HashMap attacker_state) (PAlphaCounter adversary_initial_state)
      alpha_start alpha_prefix pivot_state"
    "length alpha_prefix = composition_alpha_pivot (low_degree_trace_witness ?table)"
    "fmlookup (HashMap attacker_state)
      (AlphaChallenge (PAlphaCounter adversary_initial_state + length alpha_prefix) pivot_state) = Some z"
    "z \<in> composition_trace_bad_alpha_pivot_values ?table alpha_prefix" .
  have final_map: "HashMap (channel_for_hash_map (HashMap attacker_state)) = HashMap attacker_state"
    by (simp add: channel_for_hash_map_def)
  have clean_final: "\<not> hash_map_output_collision (channel_for_hash_map (HashMap attacker_state))"
    using clean final_map unfolding hash_map_output_collision_def by simp
  have no_initial_final: "PState adversary_initial_state \<notin>
      hash_map_output_values (channel_for_hash_map (HashMap attacker_state))"
    using no_initial final_map unfolding hash_map_output_values_def by simp
  have relation: "robust_alpha_pivot_absorbed_query_relation (HashMap attacker_state)
      (AlphaChallenge (PAlphaCounter adversary_initial_state + length alpha_prefix) pivot_state) z"
    unfolding robust_alpha_pivot_absorbed_query_relation_def Let_def
    by (rule conjI[OF clean_final], rule conjI[OF no_initial_final],
        rule exI[of _ "staged_trace_root data"], rule exI[of _ "staged_trace_fri_roots data"],
        rule exI[of _ "staged_trace_final data"], rule exI[of _ alpha_start],
        rule exI[of _ alpha_prefix], rule exI[of _ pivot_state])
      (use cert in simp_all)
  have map_bound: "card (fmdom' (HashMap attacker_state)) \<le>
      ro_checked_staged_transcript_hash_query_budget_for budgets"
    by (rule ro_checked_staged_transcript_program_with_first_root_map_domain_bound_all_rounds[
      OF wf controlled outcome clean])
  have bounded: "robust_alpha_pivot_absorbed_query_relation_bounded
      (ro_checked_staged_transcript_hash_query_budget_for budgets) (HashMap attacker_state)
      (AlphaChallenge (PAlphaCounter adversary_initial_state + length alpha_prefix) pivot_state) z"
    using relation map_bound unfolding robust_alpha_pivot_absorbed_query_relation_bounded_def by simp
  have initial: "HashMap adversary_initial_state = fmempty" by (simp add: adversary_initial_state_def)
  show ?thesis
    unfolding hash_relation_transition_fmap initial fmap_relation_transition_empty fmap_relation_active_def
    using cert(5) bounded by blast
qed

definition
  ro_checked_staged_first_root_robust_decoded_all_queries_consistent
where
  "ro_checked_staged_first_root_robust_decoded_all_queries_consistent out \<longleftrightarrow>
    (case out of
      None \<Rightarrow> False
    | Some
        ((((prefix, prefix_state), data, query_start, raws, query_states),
          attacker_state)) \<Rightarrow>
        (let decoded_trace =
          robust_first_trace_fri_root_prefix_first_table prefix prefix_state;
             decoded_composition =
          fri_canonical_decoded_table (to_nat (staged_degree data))
            (ro_actual_query_composition_candidate data query_start)
         in composition_table_low_degree maxDegree decoded_composition \<and>
            all_queries_consistent decoded_trace decoded_composition
              (staged_alphas data)))"

definition
  ro_checked_staged_first_root_robust_alpha_pivot_side_event
where
  "ro_checked_staged_first_root_robust_alpha_pivot_side_event budgets out \<longleftrightarrow>
    final_hash_collision_event out \<or>
    hash_new_output_hit_event {PState adversary_initial_state}
      adversary_initial_state out \<or>
    ro_checked_staged_first_root_prefix_merkle_target_hit out \<or>
    hash_state_relation_transition_event
      (robust_alpha_pivot_absorbed_query_relation_bounded
        (ro_checked_staged_transcript_hash_query_budget_for budgets))
      (HashMap adversary_initial_state) out"

definition ro_checked_staged_first_root_robust_alpha_pivot_error
where
  "ro_checked_staged_first_root_robust_alpha_pivot_error budgets =
    (let q = ro_checked_staged_transcript_hash_query_budget_for budgets
     in hash_collision_budget_value 0 q +
       real q / real size +
       ro_checked_staged_first_root_prefix_merkle_target_error budgets +
       real (q * (1 + (6 * q + 2))) / real size)"

lemma
  ro_checked_staged_first_root_robust_decoded_all_queries_consistent_some_imp_alpha_pivot_side_event:
  assumes false_statement: "\<not> exists_valid_trace"
    and wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
    and nonempty: "0 < ceil_log clength"
    and outcome:
      "Some ((((prefix, prefix_state), data, query_start, raws, query_states),
          attacker_state)) \<in>
        set_pmf
          ((ro_checked_staged_transcript_program_with_first_root_and_query_witnesses
              A)
            adversary_initial_state)"
    and all_consistent:
      "ro_checked_staged_first_root_robust_decoded_all_queries_consistent
        (Some ((((prefix, prefix_state), data, query_start, raws, query_states),
          attacker_state)))"
  shows
    "ro_checked_staged_first_root_robust_alpha_pivot_side_event budgets
      (Some ((((prefix, prefix_state), data, query_start, raws, query_states),
        attacker_state)))"
proof -
  let ?trace =
    "robust_first_trace_fri_root_prefix_first_table prefix prefix_state"
  let ?composition =
    "fri_canonical_decoded_table (to_nat (staged_degree data))
      (ro_actual_query_composition_candidate data query_start)"
  have low_and_consistent:
      "composition_table_low_degree maxDegree ?composition \<and>
       all_queries_consistent ?trace ?composition (staged_alphas data)"
    using all_consistent
    unfolding
      ro_checked_staged_first_root_robust_decoded_all_queries_consistent_def
      Let_def
    by simp
  have trace_low: "trace_table_low_degree ?trace"
    unfolding robust_first_trace_fri_root_prefix_first_table_def
    by (rule fri_canonical_decoded_trace_table_low_degree)
  have original_out:
      "Some (data, attacker_state) \<in>
        set_pmf
          ((ro_checked_staged_transcript_program A)
            adversary_initial_state)"
    by (rule
      ro_checked_staged_transcript_program_with_first_root_projection_outcome_all_rounds[
        OF outcome])
  have alpha_len: "length (staged_alphas data) = length spec"
    using ro_checked_staged_transcript_program_outcome_shape[
      OF original_out]
    by blast
  have as_bad:
      "staged_alphas data \<in>
        composition_trace_bad_alpha_space ?trace"
    by (rule
      low_degree_all_queries_consistent_imp_composition_trace_bad_alpha_space[
        OF false_statement alpha_len trace_low])
      (use low_and_consistent in blast)+

  have initial_hit:
      "PState adversary_initial_state \<in> hash_map_output_values attacker_state \<Longrightarrow>
       hash_map_new_output_hit {PState adversary_initial_state}
         adversary_initial_state attacker_state"
    unfolding hash_map_output_values_def hash_map_new_output_hit_def
    by auto
  have relation:
      "hash_state_relation_transition
        (robust_alpha_pivot_absorbed_query_relation_bounded
          (ro_checked_staged_transcript_hash_query_budget_for budgets))
        (HashMap adversary_initial_state)
        (HashMap attacker_state)"
    if clean: "\<not> hash_map_output_collision attacker_state"
      and no_initial:
        "PState adversary_initial_state \<notin> hash_map_output_values attacker_state"
      and no_merkle:
        "\<not> hash_map_new_output_hit
          (first_trace_fri_root_prefix_merkle_targets prefix prefix_state) prefix_state attacker_state"
    by (rule robust_trace_composition_bad_alpha_imp_alpha_pivot_relation_transition[
      OF wf controlled nonempty outcome clean no_initial no_merkle as_bad])
  show ?thesis
    using initial_hit relation
    unfolding
      ro_checked_staged_first_root_robust_alpha_pivot_side_event_def
      final_hash_collision_event_def
      hash_new_output_hit_event_def
      ro_checked_staged_first_root_prefix_merkle_target_hit_def
      hash_state_relation_transition_event_def
    by auto
qed

lemma
  ro_checked_staged_first_root_robust_decoded_all_queries_consistent_imp_alpha_pivot_side_event:
  assumes false_statement: "\<not> exists_valid_trace"
    and wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
    and nonempty: "0 < ceil_log clength"
    and support:
      "out \<in>
        set_pmf
          ((ro_checked_staged_transcript_program_with_first_root_and_query_witnesses
              A)
            adversary_initial_state)"
    and all_consistent:
      "ro_checked_staged_first_root_robust_decoded_all_queries_consistent out"
  shows
    "ro_checked_staged_first_root_robust_alpha_pivot_side_event budgets out"
proof (cases out)
  case None
  then show ?thesis using all_consistent
    unfolding ro_checked_staged_first_root_robust_decoded_all_queries_consistent_def by simp
next
  case (Some packed)
  obtain prefix prefix_state data query_start raws query_states attacker_state where
    packed: "packed = (((prefix, prefix_state), data, query_start, raws, query_states), attacker_state)"
    by (cases packed) (auto split: prod.splits)
  show ?thesis
    unfolding Some packed
    by (rule ro_checked_staged_first_root_robust_decoded_all_queries_consistent_some_imp_alpha_pivot_side_event[
          OF false_statement wf controlled nonempty])
      (use support all_consistent in \<open>simp only: Some packed\<close>)+
qed

lemma wp_ro_checked_staged_first_root_robust_decoded_all_queries_consistent_bound:
  assumes false_statement: "\<not> exists_valid_trace"
    and wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
    and nonempty: "0 < ceil_log clength"
  shows
    "wp_event
      (ro_checked_staged_transcript_program_with_first_root_and_query_witnesses
        A)
      ro_checked_staged_first_root_robust_decoded_all_queries_consistent
      adversary_initial_state
    \<le> ro_checked_staged_first_root_robust_alpha_pivot_error budgets"
proof -
  let ?M =
    "ro_checked_staged_transcript_program_with_first_root_and_query_witnesses A"
  let ?All =
    "ro_checked_staged_first_root_robust_decoded_all_queries_consistent"
  let ?Collision = "final_hash_collision_event"
  let ?Initial =
    "hash_new_output_hit_event {PState adversary_initial_state}
      adversary_initial_state"
  let ?Merkle = "ro_checked_staged_first_root_prefix_merkle_target_hit"
  let ?q = "ro_checked_staged_transcript_hash_query_budget_for budgets"
  let ?Relation =
    "hash_state_relation_transition_event
      (robust_alpha_pivot_absorbed_query_relation_bounded ?q)
      (HashMap adversary_initial_state)"
  let ?ledger = "[(?Collision,hash_collision_budget_value 0 ?q),
    (?Initial,real ?q/real size),
    (?Merkle,ro_checked_staged_first_root_prefix_merkle_target_error budgets),
    (?Relation,real (?q*(1+(6*?q+2)))/real size)]"
  have cover: "\<exists>(B,c)\<in>set ?ledger. B out"
    if support: "out\<in>set_pmf (?M adversary_initial_state)"
      and all: "?All out" for out
    using ro_checked_staged_first_root_robust_decoded_all_queries_consistent_imp_alpha_pivot_side_event
      [OF false_statement wf controlled nonempty support all]
    by (simp add: ro_checked_staged_first_root_robust_alpha_pivot_side_event_def)
  have collision:
    "wp_event ?M ?Collision adversary_initial_state \<le>
      hash_collision_budget_value 0 ?q"
    by (rule
      wp_ro_checked_staged_transcript_program_with_first_root_collision_bound[
        OF wf controlled nonempty])
  have initial:
    "wp_event ?M ?Initial adversary_initial_state \<le>
      real ?q / real size"
    by (rule
      wp_ro_checked_staged_transcript_program_with_first_root_initial_target_bound[
        OF wf controlled nonempty])
  have merkle:
    "wp_event ?M ?Merkle adversary_initial_state \<le>
      ro_checked_staged_first_root_prefix_merkle_target_error budgets"
    by (rule
      wp_ro_checked_staged_first_root_prefix_merkle_target_hit_bound[
        OF nonempty wf controlled])
  have relation:
    "wp_event ?M ?Relation adversary_initial_state \<le>
      real (?q * (1 + (6 * ?q + 2))) / real size"
    unfolding robust_alpha_pivot_absorbed_query_relation_bounded_eq
    by (rule
      wp_ro_checked_staged_transcript_with_query_witnesses_robust_alpha_pivot_relation[
        OF wf controlled])
  have bounds: "wp_event ?M B adversary_initial_state\<le>c"
    if "(B,c)\<in>set ?ledger" for B c
    using that collision initial merkle relation by auto
  show ?thesis using native_event_ledger_bound[OF cover bounds]
    by (simp add: ro_checked_staged_first_root_robust_alpha_pivot_error_def Let_def add.assoc)
qed

end

end
