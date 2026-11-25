(*  Title:      Soundness_FRI_RO_Actual_Query_Trace_Composition_Security_Query_Bound.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_RO_Actual_Query_Trace_Composition_Security_Query_Bound
  imports
  "Stark.Soundness_FRI_First_Root_RO_Security_Query_Bound" "Stark.Soundness_FRI_RO_Actual_Query_Trace_Composition_Prequery_Closed_Bound"
begin

context soundness
begin

definition
  ro_absorb_checked_staged_security_query_head_dependent_actual_query_index_list_hit
where
  "ro_absorb_checked_staged_security_query_head_dependent_actual_query_index_list_hit
      Q out \<longleftrightarrow>
    (case out of
      None \<Rightarrow> False
    | Some
        ((((prefix_with_state, data, query_start, raws, query_states),
            attacker_state), result), final_state) \<Rightarrow>
        ro_query_head_dependent_actual_query_index_list_hit Q
          (Some
            ((prefix_with_state, data, query_start, raws, query_states),
              attacker_state)))"

lemma
  wp_ro_absorb_checked_staged_security_query_head_dependent_actual_query_index_list_hit_le:
  "wp_event
      (ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses A)
      (ro_absorb_checked_staged_security_query_head_dependent_actual_query_index_list_hit
        Q)
      s
    \<le>
    wp_event
      (ro_checked_staged_transcript_program_with_first_root_and_query_witnesses A)
      (ro_query_head_dependent_actual_query_index_list_hit Q)
      s"
  unfolding
    ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses_def
  by (rule wp_event_bind_bound_by_head_event[where P="ro_query_head_dependent_actual_query_index_list_hit Q"])
    (auto simp: wpsimps
      ro_absorb_checked_staged_security_query_head_dependent_actual_query_index_list_hit_def
      elim!: set_pmf_bindE split: option.splits prod.splits)

definition
  active_route_ro_absorb_trace_composition_good_actual_query_error_for
  :: "'f staged_adversary \<Rightarrow> real"
where
  "active_route_ro_absorb_trace_composition_good_actual_query_error_for A =
    wp_event
      (ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses A)
      (ro_absorb_checked_staged_security_query_head_dependent_actual_query_index_list_hit
        ro_actual_query_trace_composition_good_query_lists)
      adversary_initial_state"

lemma active_route_ro_absorb_trace_composition_good_actual_query_bound:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
    and nonempty: "0 < ceil_log clength"
  shows
    "active_route_ro_absorb_trace_composition_good_actual_query_error_for A
      \<le> ro_checked_staged_trace_composition_good_actual_query_error budgets"
  unfolding
    active_route_ro_absorb_trace_composition_good_actual_query_error_for_def
  by (rule order_trans[
        OF
          wp_ro_absorb_checked_staged_security_query_head_dependent_actual_query_index_list_hit_le
          wp_ro_checked_staged_trace_composition_good_actual_query_bound[
            OF wf controlled nonempty]])

end

end
