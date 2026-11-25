(*  Title:      FS_Square_Budgets.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory FS_Square_Budgets
  imports Soundness_Square_Weighted_Ledger
begin

context soundness
begin

lemma square_fs_replay_allocation:
  assumes schema: "spec=square_workload_spec clength a z"
    and geometry: "clength=1024" "scale=64" "powers=2"
  shows "square_early_budget (fs_replay_budgets Q) = 2*Q"
    "square_middle_budget (fs_replay_budgets Q) = 22*Q"
    "square_opening_budget (fs_replay_budgets Q) = rounds*Q"
    "staged_attacker_query_budget (fs_replay_budgets Q) = (rounds+24)*Q"
  using square_budget_metadata[OF schema geometry]
  by (simp_all add: square_early_budget_def square_middle_budget_def
    square_opening_budget_def fs_replay_budgets_def staged_attacker_query_budget_def
    sum_list_replicate algebra_simps)

lemma square_fs_replay_experiment_envelopes:
  assumes schema: "spec=square_workload_spec clength a z"
    and geometry: "clength=1024" "scale=64" "powers=2"
  shows "ro_checked_staged_transcript_hash_query_budget_for (fs_replay_budgets Q) =
      (rounds+24)*Q+50+535*rounds"
    "ro_absorb_checked_staged_security_hash_query_budget_for (fs_replay_budgets Q) =
      (rounds+24)*Q+100+1964*rounds"
  using square_total_budget[OF schema geometry, of "fs_replay_budgets Q"]
  by (simp_all only: square_fs_replay_allocation(4)[OF schema geometry])

lemma fs_square_builder_budgets:
 assumes schema: "spec=square_workload_spec clength a z"
   and geometry: "clength=1024" "scale=64" "powers=2"
   and reps: "rounds=640"
 shows "fs_builder_fresh_budget Q=Q+342450"
   "ro_checked_staged_transcript_hash_query_budget_for (fs_replay_budgets Q)=664*Q+342450"
 using square_fs_replay_experiment_envelopes(1)[OF schema geometry, where Q=0]
   square_fs_replay_experiment_envelopes(1)[OF schema geometry, where Q=Q]
   reps unfolding fs_builder_fresh_budget_def by simp_all

end

end
