(*  Title:      Soundness_FRI_RO_Actual_Query_Trace_Composition_Alpha_Pivot_Security_Bound.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_RO_Actual_Query_Trace_Composition_Alpha_Pivot_Security_Bound
  imports
  "Stark.Soundness_FRI_First_Root_RO_Security_Query_Bound" "Stark.Soundness_FRI_RO_Actual_Query_Trace_Composition_Obstruction_Classification" "Stark.Soundness_FRI_RO_Actual_Query_Trace_Composition_Alpha_Pivot_Closed_Bound"
begin

context soundness
begin

lemma
  wp_ro_absorb_checked_staged_security_with_first_root_trace_composition_all_queries_consistent_le:
  "wp_event
      (ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses
        A)
      ro_absorb_checked_staged_security_with_first_root_trace_composition_all_queries_consistent
      s
    \<le>
    wp_event
      (ro_checked_staged_transcript_program_with_first_root_and_query_witnesses
        A)
      ro_checked_staged_first_root_trace_composition_all_queries_consistent
      s"
  unfolding
    ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses_def
  by (rule wp_event_bind_bound_by_head_event[where P="ro_checked_staged_first_root_trace_composition_all_queries_consistent"])
    (auto simp: wpsimps
      ro_absorb_checked_staged_security_with_first_root_trace_composition_all_queries_consistent_def
      ro_checked_staged_first_root_trace_composition_all_queries_consistent_def
      elim!: set_pmf_bindE split: option.splits prod.splits)

lemma
  wp_ro_absorb_checked_staged_security_with_first_root_trace_composition_all_queries_consistent_bound:
  assumes false_statement: "\<not> exists_valid_trace"
    and wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
    and nonempty: "0 < ceil_log clength"
  shows
    "wp_event
      (ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses
        A)
      ro_absorb_checked_staged_security_with_first_root_trace_composition_all_queries_consistent
      adversary_initial_state
    \<le> ro_checked_staged_first_root_alpha_pivot_error budgets"
  by (rule order_trans[
      OF
        wp_ro_absorb_checked_staged_security_with_first_root_trace_composition_all_queries_consistent_le
        wp_ro_checked_staged_first_root_all_queries_consistent_bound[
          OF false_statement wf controlled nonempty]])

end

end
