(*  Title:      Soundness_FRI_RO_Actual_Query_Zero_Round_Composition_Query_Bound.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_RO_Actual_Query_Zero_Round_Composition_Query_Bound
  imports
  "Stark.Soundness_FRI_All_Rounds_Query_Head_Facts"
  "Stark.Soundness_FRI_RO_Actual_Query_Trace_Composition_Security_Query_Bound" "Stark.Soundness_FRI_RO_Actual_Query_Zero_Round_Prequery_Bound" "Stark.Soundness_FRI_RO_Actual_Query_Zero_Round_Composition_Classification"
begin

context soundness
begin

lemma ro_actual_query_trace_composition_good_query_lists_zero_round:
  assumes zero: "ceil_log clength = 0"
    and prefix: "prefix = (fr, [], fr)"
    and trace_root: "staged_trace_root data = fr"
  shows
    "ro_actual_query_trace_composition_good_query_lists
        prefix prefix_state data query_start =
      ro_actual_query_zero_round_trace_composition_good_query_lists
        data prefix_state query_start"
  unfolding
    ro_actual_query_zero_round_trace_composition_good_query_lists_def
    ro_actual_query_trace_composition_good_query_lists_def
    ro_actual_query_zero_round_trace_composition_accepted_query_lists_def
    ro_actual_query_trace_composition_accepted_query_lists_def
    ro_actual_query_zero_round_trace_composition_accepted_indices_def
    ro_actual_query_trace_composition_accepted_indices_def
    ro_actual_query_zero_round_trace_table_def
    first_trace_fri_root_prefix_first_table_def
    trace_composition_accepted_indices_def
    query_agreement_indices_def
    trace_table_base_agreement_indices_def
  using zero prefix trace_root
  by auto

lemma zero_round_trace_composition_good_prequery_imp_budgeted_relation_transition:
  assumes zero: "ceil_log clength = 0"
    and wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
    and outcome:
      "Some ((((prefix, prefix_state), data, query_start, raws, query_states),
          attacker_state)) \<in>
        set_pmf
          ((ro_checked_staged_transcript_program_with_first_root_and_query_witnesses
              A)
            adversary_initial_state)"
    and prequery:
      "ro_query_head_dependent_query_start_prequery_hit
        ro_actual_query_zero_round_trace_composition_good_query_lists_for
        (Some ((((prefix, prefix_state), data, query_start, raws, query_states),
          attacker_state)))"
    and clean: "\<not> hash_map_output_collision attacker_state"
    and no_initial:
      "PState adversary_initial_state \<notin> hash_map_output_values attacker_state"
    and no_trace_merkle:
      "\<not> hash_map_new_output_hit
        (ro_zero_round_first_root_prefix_merkle_targets prefix prefix_state)
        prefix_state attacker_state"
    and no_composition_merkle:
      "\<not> hash_map_new_output_hit
        (ro_actual_query_composition_prefix_targets
          (ro_query_head_data data) query_start)
        query_start attacker_state"
  shows
    "hash_state_relation_transition
      (trace_composition_absorbed_query_relation_bounded
        (ro_checked_staged_transcript_hash_query_budget_for budgets))
      (HashMap adversary_initial_state)
      (HashMap attacker_state)"
proof -
  from ro_checked_staged_transcript_program_with_first_root_zero_fields[
      OF zero wf controlled outcome]
  obtain fr where zero_fields:
      "prefix = (fr, [], fr) \<and>
       staged_trace_root data = fr \<and>
       staged_trace_fri_roots data = [] \<and>
       staged_trace_fri_challenges data = [] \<and>
       prefix_state \<le> query_start \<and>
       query_start \<le> attacker_state \<and>
       PQueryCounter query_start = 0"
    by blast
  have query_counter: "PQueryCounter query_start=0" using zero_fields by blast
  obtain j where j_bound: "j<rounds"
    and raws_in: "map (\<lambda>raw. index (to_nat raw)) raws\<in>ro_actual_query_zero_round_trace_composition_good_query_lists_for prefix prefix_state (ro_query_head_data data) query_start"
    and query_ext: "query_start\<le>attacker_state"
    and raw_len: "length raws=rounds"
    and trace_len: "length (staged_trace_fri_roots data)=ceil_log clength"
    and alpha_len: "length (staged_alphas data)=length spec"
    and composition_len: "length (staged_composition_fri_roots data)=ceil_log (to_nat (staged_degree data)+1)"
    and map_bound: "card (fmdom' (HashMap attacker_state))\<le>ro_checked_staged_transcript_hash_query_budget_for budgets"
    and lookup_final: "fmlookup (HashMap attacker_state)
      (QueryIndexChallenge j (PState (query_states!j)))=Some(raws!j)"
    and inactive: "\<And>R. \<not>hash_state_relation_active R (HashMap adversary_initial_state)
      (QueryIndexChallenge j (PState (query_states!j))) (raws!j)"
    by (rule ro_checked_staged_prequery_executionE[OF wf controlled outcome prequery clean query_counter]) blast
  have prefix_query: "prefix_state \<le> query_start"
    using zero_fields by blast
  have prefix_attacker: "prefix_state \<le> attacker_state"
    by (rule hash_ext_trans[OF prefix_query query_ext])
  have prefix_clean: "\<not> hash_map_output_collision prefix_state"
  proof
    assume collision: "hash_map_output_collision prefix_state"
    have "hash_map_output_collision attacker_state"
      by (rule hash_map_output_collision_mono[OF collision prefix_attacker])
    with clean show False by contradiction
  qed
  have no_first_trace_merkle:
      "\<not> hash_map_new_output_hit
        (first_trace_fri_root_prefix_merkle_targets prefix prefix_state)
        prefix_state attacker_state"
    using no_trace_merkle prefix_clean zero_fields
    unfolding ro_zero_round_first_root_prefix_merkle_targets_def
      first_trace_fri_root_prefix_merkle_targets_def
    by simp
  from ro_checked_staged_transcript_zero_round_header_query_prefix_chain[
      OF zero wf controlled outcome clean j_bound]
  obtain header_fr where header_props:
      "prefix = (header_fr, [], header_fr) \<and>
       staged_trace_root data = header_fr \<and>
       staged_trace_fri_roots data = [] \<and>
       ro_absorb_lookup_chain attacker_state
         (PState adversary_initial_state)
         (verifier_header_messages
           (staged_trace_root data)
           (staged_trace_fri_roots data)
           (staged_trace_final data)
           (staged_alphas data)
           (staged_degree data)
           (staged_composition_fri_roots data)
           (staged_composition_final data))
         (PState query_start) \<and>
       ro_absorb_lookup_chain attacker_state
         (PState query_start)
         (List.concat (take j (staged_query_chunks data)))
         (PState (query_states ! j))"
    by blast
  have raws_in_zero: "map (\<lambda>raw. index (to_nat raw)) raws\<in>
      ro_actual_query_zero_round_trace_composition_good_query_lists (ro_query_head_data data) prefix_state query_start"
    using raws_in unfolding ro_actual_query_zero_round_trace_composition_good_query_lists_for_def by simp
  have raws_in_generic:
      "map (\<lambda>raw. index (to_nat raw)) raws \<in>
        ro_actual_query_trace_composition_good_query_lists
          prefix prefix_state (ro_query_head_data data) query_start"
  proof -
    have family_eq:
        "ro_actual_query_trace_composition_good_query_lists
            prefix prefix_state (ro_query_head_data data) query_start =
          ro_actual_query_zero_round_trace_composition_good_query_lists
            (ro_query_head_data data) prefix_state query_start"
      apply (rule
        ro_actual_query_trace_composition_good_query_lists_zero_round[
          OF zero])
       apply (use zero_fields in simp)
      using zero_fields
      unfolding ro_query_head_data_def
      by simp
    show ?thesis using raws_in_zero family_eq by simp
  qed
  have prefix_selector:
      "prefix =
        (staged_trace_root data, [],
          trace_composition_header_trace_root
            (staged_trace_root data) (staged_trace_fri_roots data))"
    using zero_fields
    by (simp add: trace_composition_header_trace_root_empty)
  have active:
      "hash_state_relation_active
        (trace_composition_absorbed_query_relation_bounded
          (ro_checked_staged_transcript_hash_query_budget_for budgets))
        (HashMap attacker_state)
        (QueryIndexChallenge j (PState (query_states ! j)))
        (raws ! j)"
    by (rule trace_composition_absorbed_query_relation_bounded_activeI[
      OF map_bound clean no_initial prefix_attacker query_ext
        prefix_selector no_first_trace_merkle no_composition_merkle])
      (use trace_len alpha_len composition_len raw_len header_props raws_in_generic j_bound lookup_final
        in auto)
  show ?thesis unfolding hash_state_relation_transition_def
    using active inactive by blast
qed

lemma ro_checked_staged_trace_composition_prefix_target_error_nonneg [simp]:
  "0 \<le> ro_checked_staged_trace_composition_prefix_target_error budgets"
  by (simp add: ro_checked_staged_trace_composition_prefix_target_error_def Let_def)

lemma wp_ro_checked_staged_trace_composition_prefix_target_hit_bound_zero_round:
  assumes zero: "ceil_log clength = 0"
    and wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
  shows
    "wp_event
      (ro_checked_staged_transcript_program_with_first_root_and_query_witnesses
        A)
      ro_checked_staged_trace_composition_clean_composition_prefix_target_hit
      adversary_initial_state
    \<le> ro_checked_staged_trace_composition_prefix_target_error budgets"
  by (rule wp_ro_checked_staged_trace_composition_prefix_target_hit_bound_from_head[OF wf controlled])
    (erule ro_checked_staged_query_headE_all_rounds[OF wf controlled]; blast)

definition ro_checked_staged_zero_round_trace_composition_good_prequery_side_event
where
  "ro_checked_staged_zero_round_trace_composition_good_prequery_side_event
      budgets out \<longleftrightarrow>
    final_hash_collision_event out \<or>
    hash_new_output_hit_event {PState adversary_initial_state}
      adversary_initial_state out \<or>
    ro_checked_staged_zero_round_prefix_merkle_target_hit out \<or>
    ro_checked_staged_trace_composition_clean_composition_prefix_target_hit out \<or>
    hash_state_relation_transition_event
      (trace_composition_absorbed_query_relation_bounded
        (ro_checked_staged_transcript_hash_query_budget_for budgets))
      (HashMap adversary_initial_state) out"

lemma ro_checked_staged_zero_round_trace_composition_good_prequery_some_imp_side_event:
  assumes zero: "ceil_log clength = 0"
    and wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
    and outcome:
      "Some ((((prefix, prefix_state), data, query_start, raws, query_states),
          attacker_state)) \<in>
        set_pmf
          ((ro_checked_staged_transcript_program_with_first_root_and_query_witnesses
              A)
            adversary_initial_state)"
    and prequery:
      "ro_query_head_dependent_query_start_prequery_hit
        ro_actual_query_zero_round_trace_composition_good_query_lists_for
        (Some ((((prefix, prefix_state), data, query_start, raws, query_states),
          attacker_state)))"
  shows
    "ro_checked_staged_zero_round_trace_composition_good_prequery_side_event
      budgets
      (Some ((((prefix, prefix_state), data, query_start, raws, query_states),
        attacker_state)))"
proof -
  have initial_hit:
      "PState adversary_initial_state \<in> hash_map_output_values attacker_state \<Longrightarrow>
       hash_map_new_output_hit {PState adversary_initial_state}
         adversary_initial_state attacker_state"
    unfolding hash_map_output_values_def hash_map_new_output_hit_def
    by auto
  have relation:
      "hash_state_relation_transition
          (trace_composition_absorbed_query_relation_bounded
                  (ro_checked_staged_transcript_hash_query_budget_for budgets))
          (HashMap adversary_initial_state)
          (HashMap attacker_state)"
    if clean: "\<not> hash_map_output_collision attacker_state"
      and no_initial:
        "PState adversary_initial_state \<notin> hash_map_output_values attacker_state"
      and no_trace_merkle:
        "\<not> hash_map_new_output_hit
          (ro_zero_round_first_root_prefix_merkle_targets prefix prefix_state) prefix_state attacker_state"
      and no_composition_merkle:
        "\<not> hash_map_new_output_hit
          (ro_actual_query_composition_prefix_targets (ro_query_head_data data) query_start) query_start attacker_state"
    by (rule zero_round_trace_composition_good_prequery_imp_budgeted_relation_transition[
      OF zero wf controlled outcome prequery clean no_initial no_trace_merkle no_composition_merkle])
  show ?thesis
    using initial_hit relation
    unfolding
      ro_checked_staged_zero_round_trace_composition_good_prequery_side_event_def
      final_hash_collision_event_def
      hash_new_output_hit_event_def
      ro_checked_staged_zero_round_prefix_merkle_target_hit_def
      hash_state_relation_transition_event_def
      ro_checked_staged_trace_composition_clean_composition_prefix_target_hit_def
    by auto
qed

lemma ro_checked_staged_zero_round_trace_composition_good_prequery_imp_side_event:
  assumes zero: "ceil_log clength = 0"
    and wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
    and support:
      "out \<in>
        set_pmf
          ((ro_checked_staged_transcript_program_with_first_root_and_query_witnesses
              A)
            adversary_initial_state)"
    and prequery:
      "ro_query_head_dependent_query_start_prequery_hit
        ro_actual_query_zero_round_trace_composition_good_query_lists_for out"
  shows
    "ro_checked_staged_zero_round_trace_composition_good_prequery_side_event
      budgets out"
proof (cases out)
  case None
  then show ?thesis using prequery
    unfolding ro_query_head_dependent_query_start_prequery_hit_def by simp
next
  case (Some packed)
  obtain prefix prefix_state data query_start raws query_states attacker_state where
    packed: "packed = (((prefix, prefix_state), data, query_start, raws, query_states), attacker_state)"
    by (cases packed) (auto split: prod.splits)
  show ?thesis
    unfolding Some packed
    by (rule ro_checked_staged_zero_round_trace_composition_good_prequery_some_imp_side_event[
          OF zero wf controlled])
      (use support prequery in \<open>simp only: Some packed\<close>)+
qed

definition ro_checked_staged_zero_round_trace_composition_good_prequery_error
  :: "staged_budgets \<Rightarrow> real"
where
  "ro_checked_staged_zero_round_trace_composition_good_prequery_error budgets =
    (let q = ro_checked_staged_transcript_hash_query_budget_for budgets
     in hash_collision_budget_value 0 q +
       real q / real size +
       ro_checked_staged_zero_round_prefix_merkle_target_error budgets +
       ro_checked_staged_trace_composition_prefix_target_error budgets +
       real
         (q *
           (query_raw_preimage_card_envelope query_agreement_bound +
             (5 * q + 2))) /
         real size)"

lemma wp_ro_checked_staged_zero_round_trace_composition_good_prequery_bound:
  assumes zero: "ceil_log clength = 0"
    and wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
  shows
    "wp_event
      (ro_checked_staged_transcript_program_with_first_root_and_query_witnesses
        A)
      (ro_query_head_dependent_query_start_prequery_hit
        ro_actual_query_zero_round_trace_composition_good_query_lists_for)
      adversary_initial_state
    \<le> ro_checked_staged_zero_round_trace_composition_good_prequery_error
        budgets"
proof -
  let ?M =
    "ro_checked_staged_transcript_program_with_first_root_and_query_witnesses A"
  let ?q = "ro_checked_staged_transcript_hash_query_budget_for budgets"
  let ?ledger =
    "[(final_hash_collision_event, hash_collision_budget_value 0 ?q),
      (hash_new_output_hit_event
        {PState adversary_initial_state} adversary_initial_state,
        real ?q / real size),
      (ro_checked_staged_zero_round_prefix_merkle_target_hit,
        ro_checked_staged_zero_round_prefix_merkle_target_error budgets),
      (ro_checked_staged_trace_composition_clean_composition_prefix_target_hit,
        ro_checked_staged_trace_composition_prefix_target_error budgets),
      (hash_state_relation_transition_event
        (trace_composition_absorbed_query_relation_bounded ?q)
        (HashMap adversary_initial_state),
        real (?q * (query_raw_preimage_card_envelope query_agreement_bound +
          (5 * ?q + 2))) / real size)]"
  have relation:
    "wp_event ?M
      (hash_state_relation_transition_event
        (trace_composition_absorbed_query_relation_bounded ?q)
        (HashMap adversary_initial_state))
      adversary_initial_state \<le>
      real (?q * (query_raw_preimage_card_envelope query_agreement_bound +
        (5 * ?q + 2))) / real size"
    using
      wp_ro_checked_staged_transcript_program_with_first_root_and_query_witnesses_trace_composition_bounded_relation_all_rounds[
        OF wf controlled] ceil_log_clength_zero_imp_powers_one[OF zero]
    unfolding trace_composition_query_index_bound_def by simp
  have cover:
    "\<And>out. out \<in> set_pmf (?M adversary_initial_state) \<Longrightarrow>
      ro_query_head_dependent_query_start_prequery_hit
        ro_actual_query_zero_round_trace_composition_good_query_lists_for out \<Longrightarrow>
      \<exists>(E,c)\<in>set ?ledger. E out"
  proof -
    fix out
    assume support: "out \<in> set_pmf (?M adversary_initial_state)"
      and prequery:
        "ro_query_head_dependent_query_start_prequery_hit
          ro_actual_query_zero_round_trace_composition_good_query_lists_for out"
    have side:
      "ro_checked_staged_zero_round_trace_composition_good_prequery_side_event budgets out"
      by (rule ro_checked_staged_zero_round_trace_composition_good_prequery_imp_side_event[
            OF zero wf controlled support prequery])
    show "\<exists>(E,c)\<in>set ?ledger. E out"
      using side
      unfolding ro_checked_staged_zero_round_trace_composition_good_prequery_side_event_def
      by auto
  qed
  have bounds:
    "\<And>E c. (E,c) \<in> set ?ledger \<Longrightarrow>
      wp_event ?M E adversary_initial_state \<le> c"
    using
      wp_ro_checked_staged_transcript_program_with_first_root_collision_bound_all_rounds[
        OF wf controlled]
      wp_ro_checked_staged_transcript_program_with_first_root_initial_target_bound_all_rounds[
        OF wf controlled]
      wp_ro_checked_staged_zero_round_prefix_merkle_target_hit_bound[
        OF zero wf controlled]
      wp_ro_checked_staged_trace_composition_prefix_target_hit_bound_zero_round[
        OF zero wf controlled]
      relation
    by auto
  show ?thesis
    using native_event_ledger_bound[OF cover bounds]
    unfolding ro_checked_staged_zero_round_trace_composition_good_prequery_error_def Let_def
    by (simp add: add.assoc)
qed

lemma wp_ro_checked_staged_transcript_program_zero_round_trace_composition_good_query_fresh_bound:
  "wp_event
    (ro_checked_staged_transcript_program_with_first_root_and_query_witnesses
      A)
    (ro_query_head_dependent_query_index_list_fresh_hit
      ro_actual_query_zero_round_trace_composition_good_query_lists_for)
    s
  \<le> real (query_agreement_bound ^ rounds) *
    (real (query_raw_preimage_card_envelope 1) / real size) ^ rounds"
proof (rule
    wp_ro_checked_staged_transcript_query_head_dependent_fresh_bound)
  fix prefix prefix_state data query_start t
  assume
    "Some (((prefix, prefix_state), data, query_start), t) \<in>
      set_pmf
        ((ro_checked_staged_first_root_query_head_program A) s)"
  show
    "ro_actual_query_zero_round_trace_composition_good_query_lists_for
        prefix prefix_state data query_start
      \<subseteq> fri_query_index_list_space"
    by (rule
      ro_actual_query_zero_round_trace_composition_good_query_lists_for_subset)
next
  fix prefix prefix_state data query_start t
  assume
    "Some (((prefix, prefix_state), data, query_start), t) \<in>
      set_pmf
        ((ro_checked_staged_first_root_query_head_program A) s)"
  show
    "card
        (ro_actual_query_zero_round_trace_composition_good_query_lists_for
          prefix prefix_state data query_start)
      \<le> query_agreement_bound ^ rounds"
    by (rule
      ro_actual_query_zero_round_trace_composition_good_query_lists_for_card_bound)
qed

lemma wp_ro_checked_staged_zero_round_trace_composition_good_query_phase_relation_bound:
  assumes zero: "ceil_log clength = 0"
    and wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
  shows
    "wp_event
      (ro_checked_staged_transcript_program_with_first_root_and_query_witnesses
        A)
      (ro_query_head_dependent_query_phase_relation_hit A
        ro_actual_query_zero_round_trace_composition_good_query_lists_for)
      adversary_initial_state
    \<le> hash_relation_budget_value
      (rounds *
        (query_raw_preimage_card_envelope query_agreement_bound))
      (sum_list (query_opening_budgets budgets) + rounds +
        rounds * ro_checked_query_round_transcript_bound)"
proof (rule wp_ro_query_head_dependent_query_phase_relation_hit_bound[
    OF wf controlled])
  fix prefix prefix_state data query_start t
  assume
    "Some (((prefix, prefix_state), data, query_start), t) \<in>
      set_pmf
        ((ro_checked_staged_first_root_query_head_program A)
          adversary_initial_state)"
  show
    "query_index_raw_list_relation_fiber_bound
        (ro_actual_query_zero_round_trace_composition_good_query_lists_for
          prefix prefix_state data query_start)
      \<le> rounds *
        (query_raw_preimage_card_envelope query_agreement_bound)"
    by (rule
      ro_actual_query_zero_round_trace_composition_good_query_lists_for_relation_fiber_bound)
next
  fix prefix prefix_state data query_start t
  assume head:
    "Some (((prefix, prefix_state), data, query_start), t) \<in>
      set_pmf
        ((ro_checked_staged_first_root_query_head_program A)
          adversary_initial_state)"
  show "length (staged_trace_fri_roots data) = ceil_log clength"
    using
      ro_checked_staged_first_root_query_head_program_zero_output_lengths[
        OF zero head]
    by blast
next
  fix prefix prefix_state data query_start t
  assume head:
    "Some (((prefix, prefix_state), data, query_start), t) \<in>
      set_pmf
        ((ro_checked_staged_first_root_query_head_program A)
          adversary_initial_state)"
  show
    "length (staged_composition_fri_roots data) \<le>
      ceil_log (maxDegree + 1)"
    using
      ro_checked_staged_first_root_query_head_program_zero_output_lengths[
        OF zero head]
    by blast
qed

definition ro_checked_staged_zero_round_trace_composition_good_actual_query_error
where
  "ro_checked_staged_zero_round_trace_composition_good_actual_query_error
      budgets =
    real (query_agreement_bound ^ rounds) *
      (real (query_raw_preimage_card_envelope 1) / real size) ^ rounds +
    ro_checked_staged_zero_round_trace_composition_good_prequery_error budgets +
    hash_relation_budget_value
      (rounds *
        (query_raw_preimage_card_envelope query_agreement_bound))
      (sum_list (query_opening_budgets budgets) + rounds +
        rounds * ro_checked_query_round_transcript_bound)"

lemma wp_ro_checked_staged_zero_round_trace_composition_good_actual_query_bound:
  assumes zero: "ceil_log clength = 0"
    and wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
  shows
    "wp_event
      (ro_checked_staged_transcript_program_with_first_root_and_query_witnesses
        A)
      (ro_query_head_dependent_actual_query_index_list_hit
        ro_actual_query_zero_round_trace_composition_good_query_lists_for)
      adversary_initial_state
    \<le> ro_checked_staged_zero_round_trace_composition_good_actual_query_error
        budgets"
  unfolding ro_checked_staged_zero_round_trace_composition_good_actual_query_error_def
  by (rule order_trans[OF
      wp_ro_query_head_dependent_actual_query_index_list_hit_split[OF wf controlled]],
      rule add_mono, rule add_mono,
      rule wp_ro_checked_staged_transcript_program_zero_round_trace_composition_good_query_fresh_bound,
      rule wp_ro_checked_staged_zero_round_trace_composition_good_prequery_bound[
        OF zero wf controlled],
      rule wp_ro_checked_staged_zero_round_trace_composition_good_query_phase_relation_bound[
        OF zero wf controlled])

lemma wp_ro_absorb_checked_staged_security_zero_round_trace_composition_good_actual_query_bound:
  assumes zero: "ceil_log clength = 0"
    and wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
  shows
    "wp_event
      (ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses
        A)
      (ro_absorb_checked_staged_security_query_head_dependent_actual_query_index_list_hit
        ro_actual_query_zero_round_trace_composition_good_query_lists_for)
      adversary_initial_state
    \<le> ro_checked_staged_zero_round_trace_composition_good_actual_query_error
        budgets"
  by (rule order_trans[
    OF
      wp_ro_absorb_checked_staged_security_query_head_dependent_actual_query_index_list_hit_le
      wp_ro_checked_staged_zero_round_trace_composition_good_actual_query_bound[
        OF zero wf controlled]])

end

end
