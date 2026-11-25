(*  Title:      FS_Cached_Execution.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory FS_Cached_Execution
  imports
  "Stark.FS_Adversary_Model" "Stark.RO_Honest_Replay_Primitives"
begin

context soundness
begin

lemma native_fs_gpv:
  "exec_gpv (\<lambda>s key. (hash key) s) (fs_gpv P) s =
    (fs_run P) s"
  by (simp add: fs_run_def fs_native_oracle_eq_hash[abs_def])

lemma native_gpv_replayable:
  fixes m :: "('a, 'f protocol_channel) state_monad"
  assumes fixed: "fixed_oracle_gpv program"
    and exact: "\<And>s. exec_gpv (\<lambda>s key. (hash key) s) program s = m s"
  shows "replayable_ro m"
  unfolding replayable_ro_def
proof (intro allI impI)
  fix s x t u F
  assume out: "Some (x,t) \<in> set_pmf (m s)" and extension: "t \<le> u"
  have replay: "exec_gpv fs_native_oracle program u = return_spmf (x,u)"
    by (rule fs_native_gpv_replay[OF fixed _ extension])
       (use out in \<open>simp add: fs_native_oracle_eq_hash[abs_def] exact in_set_spmf\<close>)
  show "wp m F u = F (Some (x,u))"
    by (rule wp_of_return_spmf)
       (use replay in \<open>simp add: fs_native_oracle_eq_hash[abs_def] exact in_set_spmf\<close>)
qed

end

end
