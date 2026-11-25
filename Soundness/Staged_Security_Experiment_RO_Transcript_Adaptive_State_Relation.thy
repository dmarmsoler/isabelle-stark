(*  Title:      Staged_Security_Experiment_RO_Transcript_Adaptive_State_Relation.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Staged_Security_Experiment_RO_Transcript_Adaptive_State_Relation
  imports
  "Stark.Staged_Security_Experiment_RO_Transcript_Budgets" "Stark.Staged_Security_Experiment_RO_Adaptive_State_Relation"
begin

context soundness
begin

lemma adaptive_hash_query_budget_ro_checked_staged_transcript_program:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
  shows
    "adaptive_hash_query_budget
      (ro_checked_staged_transcript_hash_query_budget_for budgets)
      (ro_checked_staged_transcript_program A)"
  by (rule lc_program_adaptive_hash_query_budget)
    (rule lc_program_ro_checked_staged_transcript_program[OF wf controlled])

end

end
