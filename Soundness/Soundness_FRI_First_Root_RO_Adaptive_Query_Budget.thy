(*  Title:      Soundness_FRI_First_Root_RO_Adaptive_Query_Budget.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_First_Root_RO_Adaptive_Query_Budget
  imports
  "Stark.Soundness_FRI_First_Root_RO_Actual_Query_Product" "Stark.Staged_Security_Experiment_RO_Transcript_Adaptive_State_Relation"
begin

context soundness
begin



lemma adaptive_hash_query_budget_ro_checked_staged_transcript_program_with_first_root_and_query_witnesses_all_rounds:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
  shows
    "adaptive_hash_query_budget
      (ro_checked_staged_transcript_hash_query_budget_for budgets)
      (ro_checked_staged_transcript_program_with_first_root_and_query_witnesses
        A)"
  by (rule adaptive_hash_query_budget_of_projection[OF
    first_root_transcript_projection[unfolded split_def]
    adaptive_hash_query_budget_ro_checked_staged_transcript_program[OF wf controlled]])



lemma wp_ro_checked_staged_transcript_program_with_first_root_and_query_witnesses_adaptive_relation_bound_all_rounds:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
    and steps:
      "\<And>M x. fmlookup M x = None \<Longrightarrow>
        card {y.
          hash_state_relation_transition R M (fmupd x y M)} \<le> b"
  shows
    "wp_event
        (ro_checked_staged_transcript_program_with_first_root_and_query_witnesses
          A)
        (hash_state_relation_transition_event R
          (HashMap adversary_initial_state))
        adversary_initial_state
      \<le>
      real
        (ro_checked_staged_transcript_hash_query_budget_for budgets * b) /
        real size"
by (rule adaptive_hash_query_budget_relation_bound[OF
   adaptive_hash_query_budget_ro_checked_staged_transcript_program_with_first_root_and_query_witnesses_all_rounds[
     OF wf controlled] steps])



end

end
