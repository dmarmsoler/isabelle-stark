(*  Title:      Staged_Security_Experiment_RO_Transcript_Collision_Budgets.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Staged_Security_Experiment_RO_Transcript_Collision_Budgets
  imports
  "Stark.Staged_Security_Experiment_RO_Transcript_Budgets"
begin

context soundness
begin

definition hash_range_collision_budget ::
  "nat \<Rightarrow> ('x, 'f protocol_channel) state_monad \<Rightarrow> bool" where
  "hash_range_collision_budget q m \<longleftrightarrow>
    hash_range_budget q m \<and> hash_collision_budget q m"

lemma hash_range_collision_budget_collision:
  assumes "hash_range_collision_budget q m"
  shows "hash_collision_budget q m"
  using assms unfolding hash_range_collision_budget_def by simp

lemma hash_range_collision_budget_ro_checked_staged_transcript_program:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
  shows
    "hash_range_collision_budget
      (ro_checked_staged_transcript_hash_query_budget_for budgets)
      (ro_checked_staged_transcript_program A)"
  using hash_range_target_collision_ro_checked_staged_transcript_program[OF wf controlled, where B="{}"]
  unfolding hash_range_collision_budget_def by blast

lemma hash_collision_budget_ro_checked_staged_transcript_program:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
  shows
    "hash_collision_budget
      (ro_checked_staged_transcript_hash_query_budget_for budgets)
      (ro_checked_staged_transcript_program A)"
  by (rule hash_range_collision_budget_collision
      [OF hash_range_collision_budget_ro_checked_staged_transcript_program
        [OF wf controlled]])

end

end
