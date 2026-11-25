(*  Title:      Soundness_FRI_RO_Actual_Query_Zero_Round_Parameter_Bound.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_RO_Actual_Query_Zero_Round_Parameter_Bound
  imports
  "Stark.Soundness_FRI_RO_Actual_Query_Trace_Composition_Target_Bound" "Stark.Soundness_FRI_All_Rounds_Query_Head_Facts"
begin

context soundness
begin


lemma
  wp_ro_absorb_checked_staged_security_with_first_root_final_hash_collision_eq_all_rounds:
  "wp_event
      (ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses
        A)
      final_hash_collision_event s =
    wp_event
      (ro_absorb_checked_staged_security_experiment A)
      final_hash_collision_event s"
proof -
  have event: "final_hash_collision_event = outcome_state_event False hash_map_output_collision"
    by (rule ext) (simp add: final_hash_collision_event_def outcome_state_event_def
      split: option.splits prod.splits)
  show ?thesis by (simp only: event wp_ro_security_with_first_root_state_event)
qed

lemma
  wp_ro_absorb_checked_staged_security_with_first_root_final_hash_collision_bound_all_rounds:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
  shows
    "wp_event
        (ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses
          A)
        final_hash_collision_event adversary_initial_state
      \<le> hash_collision_budget_value 0
          (ro_absorb_checked_staged_security_hash_query_budget_for budgets)"
proof -
  have event_eq:
      "(final_hash_collision_event ::
        (unit list \<times> 'f protocol_channel) option \<Rightarrow> bool) =
      hash_map_output_collision_bad adversary_initial_state"
    unfolding final_hash_collision_event_def
      hash_map_output_collision_bad_def accepted_def
    by (rule ext) (auto split: option.splits prod.splits)
  have
      "wp_event
        (ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses
          A)
        final_hash_collision_event adversary_initial_state =
      wp_event
        (ro_absorb_checked_staged_security_experiment A)
        final_hash_collision_event adversary_initial_state"
    by (rule
      wp_ro_absorb_checked_staged_security_with_first_root_final_hash_collision_eq_all_rounds)
  also have "... =
      wp_event
        (ro_absorb_checked_staged_security_experiment A)
        (hash_map_output_collision_bad adversary_initial_state)
        adversary_initial_state"
    by (simp only: event_eq)
  also have "... \<le>
      hash_collision_budget_value 0
        (ro_absorb_checked_staged_security_hash_query_budget_for budgets)"
    by (rule
      ro_absorb_checked_staged_security_experiment_hash_map_output_collision_bad_bound_controlled[
        OF wf controlled])
  finally show ?thesis .
qed

lemma
  wp_ro_absorb_checked_staged_security_with_first_root_acceptance_eq_all_rounds:
  "wp_event
      (ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses
        A)
      accepted adversary_initial_state
    =
    wp_event
      (ro_absorb_checked_staged_security_experiment A)
      accepted adversary_initial_state"
  by (simp only: accepted_as_state_event wp_ro_security_with_first_root_state_event)

end

end
