(*  Title:      FS_Replay_Allowance.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory FS_Replay_Allowance
  imports
  "Stark.FS_Adaptive_Staged_Embedding"
begin

context soundness
begin

text \<open>Each replayed stage callback receives the original Q-query allowance.
The staged budget vector and the direct producer-plus-verifier budget describe
different executions; the compiler correspondence justifies transporting the
direct budget to the events for which it is proved.\<close>

definition fs_replay_budgets :: "nat \<Rightarrow> staged_budgets" where
  "fs_replay_budgets Q = \<lparr>trace_root_budget=Q,
    trace_fri_budgets=replicate (ceil_log clength) Q,
    trace_final_budget=Q, degree_budget=Q,
    composition_fri_budgets=replicate (ceil_log (maxDegree+1)) Q,
    composition_final_budget=Q, query_opening_budgets=replicate rounds Q\<rparr>"

lemma fs_replay_budgets_wellformed:
  "staged_budget_wellformed (fs_replay_budgets Q)"
  by (simp add: staged_budget_wellformed_def fs_replay_budgets_def)

lemma fs_compile_replay_controlled:
  assumes bound: "fs_query_bound Q P" and fixed: "fs_fixed P"
  shows "staged_adversary_controlled (fs_replay_budgets Q) (fs_compile_replay A P)"
  unfolding staged_adversary_controlled_def fs_replay_budgets_def
  by (auto intro: fs_compile_replay_callbacks_controlled[OF bound fixed])

end

end
