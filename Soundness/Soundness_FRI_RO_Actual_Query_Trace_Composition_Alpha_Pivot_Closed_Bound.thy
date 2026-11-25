(*  Title:      Soundness_FRI_RO_Actual_Query_Trace_Composition_Alpha_Pivot_Closed_Bound.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_RO_Actual_Query_Trace_Composition_Alpha_Pivot_Closed_Bound
  imports
  "Stark.Soundness_FRI_RO_Actual_Query_Composition_Candidate" "Stark.Soundness_Conceptual_Query_Current" "Stark.Soundness_FRI_First_Root_RO_Prefix_Target_Bound" "Stark.Soundness_FRI_RO_Actual_Query_Trace_Composition_Alpha_Pivot_Outcome_Bridge"
begin

context soundness
begin

definition
  ro_checked_staged_first_root_trace_composition_all_queries_consistent
where
  "ro_checked_staged_first_root_trace_composition_all_queries_consistent
      out \<longleftrightarrow>
    (case out of
      None \<Rightarrow> False
    | Some
        ((((prefix, prefix_state), data, query_start, raws, query_states),
          attacker_state)) \<Rightarrow>
        trace_table_low_degree
          (first_trace_fri_root_prefix_first_table prefix prefix_state) \<and>
        composition_table_low_degree maxDegree
          (ro_actual_query_composition_candidate data query_start) \<and>
        all_queries_consistent
          (first_trace_fri_root_prefix_first_table prefix prefix_state)
          (ro_actual_query_composition_candidate data query_start)
          (staged_alphas data))"

definition
  ro_checked_staged_first_root_alpha_pivot_side_event
where
  "ro_checked_staged_first_root_alpha_pivot_side_event budgets out \<longleftrightarrow>
    final_hash_collision_event out \<or>
    hash_new_output_hit_event {PState adversary_initial_state}
      adversary_initial_state out \<or>
    ro_checked_staged_first_root_prefix_merkle_target_hit out \<or>
    hash_state_relation_transition_event
      (alpha_pivot_absorbed_query_relation_bounded
        (ro_checked_staged_transcript_hash_query_budget_for budgets))
      (HashMap adversary_initial_state) out"

definition ro_checked_staged_first_root_alpha_pivot_error
where
  "ro_checked_staged_first_root_alpha_pivot_error budgets =
    (let q = ro_checked_staged_transcript_hash_query_budget_for budgets
     in hash_collision_budget_value 0 q +
       real q / real size +
       ro_checked_staged_first_root_prefix_merkle_target_error budgets +
       real (q * (1 + (6 * q + 2))) / real size)"

lemma
  ro_checked_staged_first_root_all_queries_consistent_some_imp_alpha_pivot_side_event:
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
      "ro_checked_staged_first_root_trace_composition_all_queries_consistent
        (Some ((((prefix, prefix_state), data, query_start, raws, query_states),
          attacker_state)))"
  shows
    "ro_checked_staged_first_root_alpha_pivot_side_event budgets
      (Some ((((prefix, prefix_state), data, query_start, raws, query_states),
        attacker_state)))"
proof -
  note original = ro_checked_staged_transcript_program_with_first_root_projection_outcome_all_rounds[OF outcome]
  have bad: "staged_alphas data \<in> composition_trace_bad_alpha_space (first_trace_fri_root_prefix_first_table prefix prefix_state)"
    by (rule low_degree_all_queries_consistent_imp_composition_trace_bad_alpha_space[OF false_statement])
      (use ro_checked_staged_transcript_program_outcome_shape[OF original] all_consistent
        in \<open>auto simp: ro_checked_staged_first_root_trace_composition_all_queries_consistent_def\<close>)
  have initial_hit:
      "PState adversary_initial_state \<in> hash_map_output_values attacker_state \<Longrightarrow>
       hash_map_new_output_hit {PState adversary_initial_state} adversary_initial_state attacker_state"
    unfolding hash_map_output_values_def hash_map_new_output_hit_def by auto
  note activate = trace_composition_bad_alpha_imp_alpha_pivot_relation_transition[OF wf controlled nonempty outcome _ _ _ bad]
  show ?thesis using initial_hit activate
    unfolding ro_checked_staged_first_root_alpha_pivot_side_event_def final_hash_collision_event_def
      hash_new_output_hit_event_def ro_checked_staged_first_root_prefix_merkle_target_hit_def hash_state_relation_transition_event_def
    by auto
qed

lemma
  ro_checked_staged_first_root_all_queries_consistent_imp_alpha_pivot_side_event:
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
      "ro_checked_staged_first_root_trace_composition_all_queries_consistent out"
  shows
    "ro_checked_staged_first_root_alpha_pivot_side_event budgets out"
proof (cases out)
  case None
  then show ?thesis using all_consistent
    unfolding ro_checked_staged_first_root_trace_composition_all_queries_consistent_def by simp
next
  case (Some packed)
  obtain prefix prefix_state data query_start raws query_states attacker_state where
    packed: "packed = (((prefix, prefix_state), data, query_start, raws, query_states), attacker_state)"
    by (cases packed) (auto split: prod.splits)
  show ?thesis
    unfolding Some packed
    by (rule ro_checked_staged_first_root_all_queries_consistent_some_imp_alpha_pivot_side_event[
          OF false_statement wf controlled nonempty])
      (use support all_consistent in \<open>simp only: Some packed\<close>)+
qed

lemma wp_ro_checked_staged_first_root_all_queries_consistent_bound:
  assumes false_statement: "\<not> exists_valid_trace"
    and wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
    and nonempty: "0 < ceil_log clength"
  shows
    "wp_event
      (ro_checked_staged_transcript_program_with_first_root_and_query_witnesses
        A)
      ro_checked_staged_first_root_trace_composition_all_queries_consistent
      adversary_initial_state
    \<le> ro_checked_staged_first_root_alpha_pivot_error budgets"
proof -
  let ?M = "ro_checked_staged_transcript_program_with_first_root_and_query_witnesses A"
  let ?q = "ro_checked_staged_transcript_hash_query_budget_for budgets"
  let ?ledger =
    "[(final_hash_collision_event, hash_collision_budget_value 0 ?q),
      (hash_new_output_hit_event {PState adversary_initial_state} adversary_initial_state,
        real ?q / real size),
      (ro_checked_staged_first_root_prefix_merkle_target_hit, ro_checked_staged_first_root_prefix_merkle_target_error budgets),
      (hash_state_relation_transition_event (alpha_pivot_absorbed_query_relation_bounded ?q)
        (HashMap adversary_initial_state), real (?q * (1 + (6 * ?q + 2))) / real size)]"
  have cover: "\<And>out. out \<in> set_pmf (?M adversary_initial_state) \<Longrightarrow>
      ro_checked_staged_first_root_trace_composition_all_queries_consistent out \<Longrightarrow> \<exists>(E,c) \<in> set ?ledger. E out"
    using ro_checked_staged_first_root_all_queries_consistent_imp_alpha_pivot_side_event[OF false_statement wf controlled nonempty]
    unfolding ro_checked_staged_first_root_alpha_pivot_side_event_def by auto
  have bounds: "\<And>E c. (E,c) \<in> set ?ledger \<Longrightarrow>
      wp_event ?M E adversary_initial_state \<le> c"
    using wp_ro_checked_staged_transcript_program_with_first_root_collision_bound[OF wf controlled nonempty]
      wp_ro_checked_staged_transcript_program_with_first_root_initial_target_bound[OF wf controlled nonempty]
      wp_ro_checked_staged_first_root_prefix_merkle_target_hit_bound[OF nonempty wf controlled]
      wp_ro_checked_staged_transcript_program_with_first_root_and_query_witnesses_alpha_pivot_bounded_relation[OF wf controlled nonempty]
    by auto
  show ?thesis using native_event_ledger_bound[OF cover bounds]
    by (simp add: ro_checked_staged_first_root_alpha_pivot_error_def Let_def add.assoc)
qed

end

end
