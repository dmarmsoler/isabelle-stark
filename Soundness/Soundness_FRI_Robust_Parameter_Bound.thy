(*  Title:      Soundness_FRI_Robust_Parameter_Bound.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_Robust_Parameter_Bound
  imports
  "Stark.Soundness_FRI_Robust_Security_Classification"
begin

context soundness
begin

lemma
  wp_ro_absorb_checked_staged_security_robust_decoded_all_queries_consistent_bound:
  assumes false_statement: "\<not> exists_valid_trace"
    and wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
    and nonempty: "0 < ceil_log clength"
  shows
    "wp_event
      (ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses
        A)
      ro_absorb_checked_staged_security_robust_decoded_all_queries_consistent
      adversary_initial_state
    \<le> ro_checked_staged_first_root_robust_alpha_pivot_error budgets"
  unfolding
    ro_absorb_checked_staged_security_robust_decoded_all_queries_consistent_def
  by (rule order_trans[
      OF
        wp_ro_absorb_checked_staged_security_builder_head_event_le
        wp_ro_checked_staged_first_root_robust_decoded_all_queries_consistent_bound[
          OF false_statement wf controlled nonempty]])

end

end
