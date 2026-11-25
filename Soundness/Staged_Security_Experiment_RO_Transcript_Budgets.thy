(*  Title:      Staged_Security_Experiment_RO_Transcript_Budgets.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Staged_Security_Experiment_RO_Transcript_Budgets
  imports
  "Stark.Staged_Security_Experiment_RO_Budgets"
begin

context soundness
begin


text \<open>Transcript cost assembly depends on typed continuation laws for its
phases. The final-result predicate is abstract: adaptive transition budgets and
logged-execution certificates instantiate it with their own closure rules.
Supported FRI outcomes supply the length conditions needed by the query phase.\<close>


lemma hash_range_target_collision_ro_checked_staged_transcript_program:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
  shows "hash_range_budget
      (ro_checked_staged_transcript_hash_query_budget_for budgets)
      (ro_checked_staged_transcript_program A) \<and>
    hash_target_program B
      (ro_checked_staged_transcript_hash_query_budget_for budgets)
      (ro_checked_staged_transcript_program A) \<and>
    hash_collision_budget
      (ro_checked_staged_transcript_hash_query_budget_for budgets)
      (ro_checked_staged_transcript_program A)"
  by (rule lc_program_range_target_collision[OF lc_program_ro_checked_staged_transcript_program[OF wf controlled]])

lemma hash_range_target_ro_checked_staged_transcript_program:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
  shows "hash_range_budget
      (ro_checked_staged_transcript_hash_query_budget_for budgets)
      (ro_checked_staged_transcript_program A) \<and>
    hash_target_program B
      (ro_checked_staged_transcript_hash_query_budget_for budgets)
      (ro_checked_staged_transcript_program A)"
  using hash_range_target_collision_ro_checked_staged_transcript_program[OF wf controlled]
  by blast

lemma hash_range_budget_ro_checked_staged_transcript_program:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
  shows
    "hash_range_budget
      (ro_checked_staged_transcript_hash_query_budget_for budgets)
      (ro_checked_staged_transcript_program A)"
  using hash_range_target_ro_checked_staged_transcript_program[OF wf controlled, where B="{}"] by blast

lemma hash_target_program_ro_checked_staged_transcript_program:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
  shows
    "hash_target_program B
      (ro_checked_staged_transcript_hash_query_budget_for budgets)
      (ro_checked_staged_transcript_program A)"
  using hash_range_target_ro_checked_staged_transcript_program[OF wf controlled] by blast

end

end
