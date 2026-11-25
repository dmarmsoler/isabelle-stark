(*  Title:      Soundness_FRI_RO_Actual_Query_Trace_Composition_Alpha_Pivot_Parameter_Bound.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_RO_Actual_Query_Trace_Composition_Alpha_Pivot_Parameter_Bound
  imports
  "Stark.Soundness_FRI_First_Root_RO_Security_Query_Bound"
begin

context soundness
begin

lemma
  wp_ro_absorb_checked_staged_security_with_first_root_acceptance_eq:
  assumes nonempty: "0 < ceil_log clength"
  shows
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
