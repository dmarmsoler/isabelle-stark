(*  Title:      Soundness_FRI_RO_Actual_Query_Trace_Composition_Adaptive_Query_Budget.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_RO_Actual_Query_Trace_Composition_Adaptive_Query_Budget
  imports
  "Stark.Soundness_FRI_First_Root_RO_Adaptive_Query_Budget" "Stark.Soundness_FRI_RO_Actual_Query_Trace_Composition_State_Relation"
begin

context soundness
begin

definition trace_composition_absorbed_query_relation_bounded
  :: "nat \<Rightarrow>
      (('f protocol_hash_input, 'f) fmap \<Rightarrow>
        'f protocol_hash_input \<Rightarrow> 'f \<Rightarrow> bool)"
where
  "trace_composition_absorbed_query_relation_bounded L M x y \<longleftrightarrow>
    card (fmdom' M) \<le> L \<and>
    trace_composition_absorbed_query_relation M x y"

lemma trace_composition_bounded_transition_fiber_card_bound:
  assumes fresh: "fmlookup M x = None"
  shows
    "card {y.
      hash_state_relation_transition
        (trace_composition_absorbed_query_relation_bounded L)
        M (fmupd x y M)}
      \<le>
      query_raw_preimage_card_envelope
        trace_composition_query_index_bound +
      (5 * L + 2)"

  unfolding hash_relation_transition_fmap
    trace_composition_absorbed_query_relation_bounded_def[abs_def]
  apply (rule fmap_guarded_update_card[where U="(UNIV::'f set)",
      unfolded fmap_guarded_relation_def[abs_def], simplified])
    subgoal by (rule fmap_domain_cap_update)
    subgoal using trace_composition_absorbed_query_relation_direct_fiber_card_bound[of M x]
      by (simp add: hash_relation_direct_fmap)
    subgoal premises cap
      using trace_composition_absorbed_query_relation_drift_fiber_card_bound[OF fresh] cap
      by (simp add: hash_relation_drift_fmap; linarith)
    done

lemma wp_ro_checked_staged_transcript_program_with_first_root_and_query_witnesses_trace_composition_bounded_relation_all_rounds:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
  defines
    "q \<equiv> ro_checked_staged_transcript_hash_query_budget_for budgets"
  shows
    "wp_event
        (ro_checked_staged_transcript_program_with_first_root_and_query_witnesses
          A)
        (hash_state_relation_transition_event
          (trace_composition_absorbed_query_relation_bounded q)
          (HashMap adversary_initial_state))
        adversary_initial_state
      \<le>
      real
        (q *
          (query_raw_preimage_card_envelope
              trace_composition_query_index_bound +
            (5 * q + 2))) /
        real size"
  unfolding q_def
  by (rule wp_ro_checked_staged_transcript_program_with_first_root_and_query_witnesses_adaptive_relation_bound_all_rounds[
        OF wf controlled])
    (rule trace_composition_bounded_transition_fiber_card_bound)

lemma wp_ro_checked_staged_transcript_program_with_first_root_and_query_witnesses_trace_composition_bounded_relation:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
    and nonempty: "0 < ceil_log clength"
  defines
    "q \<equiv> ro_checked_staged_transcript_hash_query_budget_for budgets"
  shows
    "wp_event
        (ro_checked_staged_transcript_program_with_first_root_and_query_witnesses
          A)
        (hash_state_relation_transition_event
          (trace_composition_absorbed_query_relation_bounded q)
          (HashMap adversary_initial_state))
        adversary_initial_state
      \<le>
      real
        (q *
          (query_raw_preimage_card_envelope
              trace_composition_query_index_bound +
            (5 * q + 2))) /
        real size"
  unfolding q_def
  by (rule wp_ro_checked_staged_transcript_program_with_first_root_and_query_witnesses_trace_composition_bounded_relation_all_rounds[OF wf controlled])

end

end
