(*  Title:      FS_Fixed_Randomness_Replay.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory FS_Fixed_Randomness_Replay
  imports
  "Stark.Staged_Security_Experiment_RO_Checked_Replay" "Stark.FS_Cached_Execution"
  "Oracle_Accounting.Adaptive_Replay_Reduction"
begin

setup \<open>Native_Probability_Visibility.restore\<close>
hide_type (open) Monomorphic_Monad.prob
hide_const (open) result results Resumption.result Monomorphic_Monad.result prefix

inductive fs_fixed :: "('f,'a) fs_program \<Rightarrow> bool"
where
  Return: "fs_fixed (FS_Return x)"
| Fail: "fs_fixed FS_Fail"
| Query: "(\<And>y. fs_fixed (k y)) \<Longrightarrow> fs_fixed (FS_Query key k)"

lemma fs_fixed_count_gpv:
  "fs_fixed P \<Longrightarrow> fixed_oracle_gpv (fs_count_gpv P)"
  by (induction rule: fs_fixed.induct)
     (auto intro: fixed_oracle_gpv.intros fixed_oracle_gpv_map)

lemma fs_fixed_gpv:
  "fs_fixed P \<Longrightarrow> fixed_oracle_gpv (fs_gpv P)"
  unfolding fs_gpv_def by (intro fixed_oracle_gpv_map fs_fixed_count_gpv)

context soundness
begin

lemma fs_fixed_replayable:
  assumes "fs_fixed P"
  shows "replayable_ro (fs_run P)"
  by (rule native_gpv_replayable[OF fs_fixed_gpv[OF assms] native_fs_gpv])

lemma fs_wp_cong_on_support:
  assumes "\<And>out. out \<in> set_pmf (m s) \<Longrightarrow> F out = F' out"
  shows "wp m F s = wp m F' s"
  by (intro antisym; rule wp_mono_on_support) (use assms in auto)

lemma fs_throw_bind:
  "(throw \<bind> k) = throw"
  by (rule sm_bind_throw_left)

lemma fs_fixed_controlled_cont:
  assumes bound: "fs_query_bound q P"
    and fixed: "fs_fixed P"
    and cont: "\<And>x. controlled_ro_program r (tail x)"
  shows "controlled_ro_program (q+r) (fs_run P \<bind> tail)"
  using bound fixed cont
  apply (induction arbitrary: r tail rule: fs_query_bound.induct)
  apply (auto simp: sm_bind_assoc elim!: fs_fixed.cases
    intro: controlled_ro_program.Weaken)
  subgoal by (meson controlled_ro_program.Weaken le_add2)
  done


lemma fs_record_extends:
  "hash_extension_preserving (ro_record_staged_message a)"
  unfolding hash_extension_preserving_def
  using ro_record_staged_message_hash_extends_query_counter by auto

end

end
