(*  Title:      Soundness_FRI_Conditioned_Prequery_Transition_Bound.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_Conditioned_Prequery_Transition_Bound
  imports
  "Stark.Soundness_FRI_Conditioned_Challenge_Relation" "Stark.Soundness_FRI_Conditioned_Prequery_Drift_Bound"
begin

context soundness
begin

lemma ro_conditioned_augmented_bounded_transition_fiber_card_bound:
  assumes fresh: "fmlookup M x = None"
  shows
    "card {y.
      hash_state_relation_transition
        (conditioned_fri_relation_bounded L
          ro_conditioned_augmented_absorbed_query_relation)
        M (fmupd x y M)}
      \<le> ro_conditioned_augmented_query_raw_relation_fiber_bound +
        (L * L + 7 * L + 2)"
apply (rule conditioned_fri_bounded_transition_fiber_card_bound[OF fresh])
  subgoal by (rule ro_conditioned_augmented_absorbed_query_relation_direct_fiber_card_bound)
  subgoal premises domain
  proof -
    have square: "card (fmdom' M) * card (fmdom' M) \<le> L * L"
      by (rule mult_le_mono[OF domain domain])
    show ?thesis
      by (rule order_trans[OF ro_conditioned_augmented_absorbed_query_relation_drift_fiber_card_bound[OF fresh]])
        (use domain square in linarith)
  qed
  done

lemma
  wp_ro_checked_staged_transcript_with_query_witnesses_conditioned_augmented_query_relation:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
  defines "q \<equiv> ro_checked_staged_transcript_hash_query_budget_for budgets"
  shows
    "wp_event
      (ro_checked_staged_transcript_program_with_first_root_and_query_witnesses
        A)
      (hash_state_relation_transition_event
        (conditioned_fri_relation_bounded q
          ro_conditioned_augmented_absorbed_query_relation)
        (HashMap adversary_initial_state))
      adversary_initial_state
      \<le> real
        (q *
          (ro_conditioned_augmented_query_raw_relation_fiber_bound +
            (q * q + 7 * q + 2))) /
        real size"
unfolding q_def
  by (rule wp_ro_checked_staged_transcript_program_with_first_root_and_query_witnesses_adaptive_relation_bound_all_rounds[
        OF wf controlled])
    (rule ro_conditioned_augmented_bounded_transition_fiber_card_bound)

end

end
