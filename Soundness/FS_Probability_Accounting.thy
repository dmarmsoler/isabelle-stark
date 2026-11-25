(*  Title:      FS_Probability_Accounting.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory FS_Probability_Accounting
  imports
  "Stark.FS_Adversary_Model" "Stark.Staged_Security_Experiment_RO_Verifier_Budgets"
begin

context soundness
begin

text \<open>The direct experiment runs the producer once, then the verifier.
Its cost is the original syntactic producer cap plus the proved verifier budget.
This collapsed cost is used by the transported collision, fixed-target and
residual accounting contracts.\<close>

definition fs_direct_hash_budget :: "nat \<Rightarrow> nat" where
  "fs_direct_hash_budget Q = Q + ro_verifier_hash_query_budget"

lemma fs_direct_range_target_collision_budget:
  assumes bound: "fs_query_bound Q P"
  shows "hash_range_budget (fs_direct_hash_budget Q) (fs_security_experiment P) \<and>
    hash_target_program B (fs_direct_hash_budget Q) (fs_security_experiment P) \<and>
    hash_collision_budget (fs_direct_hash_budget Q) (fs_security_experiment P)"
  unfolding fs_direct_hash_budget_def fs_security_experiment_def
  by (rule hash_range_target_collision_budget_bind)
    (blast intro: controlled_ro_program_range controlled_ro_program_target
      controlled_ro_program_collision fs_run_controlled[OF bound],
     rule hash_range_target_collision_ro_verifier_after_adversary)

lemma fs_direct_new_collision:
  assumes "fs_query_bound Q P"
  shows "wp_event (fs_security_experiment P)
    (hash_new_collision_event adversary_initial_state) adversary_initial_state \<le>
      hash_collision_budget_value 0 (fs_direct_hash_budget Q)"
  using fs_direct_range_target_collision_budget[OF assms, where B="{}"]
    adversary_initial_state_no_output_collision
  unfolding hash_collision_budget_def by fastforce

lemma fs_direct_fixed_target:
  assumes "fs_query_bound Q P"
  shows "wp_event (fs_security_experiment P)
    (hash_new_output_hit_event B adversary_initial_state) adversary_initial_state \<le>
      hash_target_budget_value B (fs_direct_hash_budget Q)"
  using fs_direct_range_target_collision_budget[OF assms]
  unfolding hash_target_program_def hash_target_budget_def by blast

end

end
