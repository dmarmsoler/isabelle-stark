(*  Title:      FS_Builder_Accounting.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory FS_Builder_Accounting
 imports
  "Stark.Staged_Security_Experiment_RO_Transcript_Collision_Budgets" "Stark.FS_Replay_Allowance" "Stark.Staged_Security_Experiment_RO_Transcript_Adaptive_State_Relation"
begin

context soundness
begin

lemma fs_fixed_selectors_zero:
 "staged_adversary_controlled (fs_replay_budgets 0)
   (fs_fixed_transcript_staged_adversary A source)"
 unfolding staged_adversary_controlled_def fs_replay_budgets_def
 by (auto intro: fs_fixed_transcript_callbacks_controlled)

lemma fs_replay_builder_first:
 "ro_checked_staged_transcript_program (fs_replay_staged P family) =
   (fs_run P \<bind> (\<lambda>x. ro_checked_staged_transcript_program
     ((fs_replay_staged P family)\<lparr>trace_root_stage:=trace_root_stage(family x)\<rparr>)))"
proof -
 have root: "trace_root_stage(fs_replay_staged P family) =
   (fs_run P \<bind> (\<lambda>x. trace_root_stage(family x)))"
   by (simp add: fs_replay_staged_def)
 show ?thesis
   by (simp add: ro_checked_staged_transcript_program_def root sm_bind_assoc
     fs_trace_loop_root_update fs_composition_loop_root_update fs_queries_root_update)
qed


lemma fs_replay_builder_elimination_native:
 assumes fixed: "fs_fixed P" and callbacks: "\<And>x. fs_callbacks_extend(family x)"
 shows "ro_checked_staged_transcript_program(fs_replay_staged P family) =
   (fs_run P \<bind> (\<lambda>x. ro_checked_staged_transcript_program(family x)))"
proof (rule ext)
 fix s
 have point: "ro_checked_staged_transcript_program
     ((fs_replay_staged P family)\<lparr>trace_root_stage:=trace_root_stage(family x)\<rparr>) t =
   ro_checked_staged_transcript_program(family x) t"
   if out: "(x,t)\<in>set_spmf ((fs_run P)s)" for x t
 proof -
  have supported: "Some (x,t)\<in>set_pmf ((fs_run P)s)" using out by (simp add: in_set_spmf)
  have above: "fs_above_eq t
     (ro_checked_staged_transcript_program
       ((fs_replay_staged P family)\<lparr>trace_root_stage:=trace_root_stage(family x)\<rparr>))
     (ro_checked_staged_transcript_program(family x))"
    by (rule fs_builder_above_eq[OF _ callbacks])
       (rule fs_callbacks_above_eq_root[OF fs_replay_staged_above_eq[OF fixed supported]])
  show ?thesis using above by (simp add: fs_above_eq_native hash_ext_refl)
 qed
 show "ro_checked_staged_transcript_program(fs_replay_staged P family) s =
   (fs_run P \<bind> (\<lambda>x. ro_checked_staged_transcript_program(family x))) s"
   unfolding fs_replay_builder_first Prob_Monad.sm_bind_def
   by (rule bind_spmf_cong[OF refl]) (use point in \<open>auto split: prod.splits\<close>)
qed


lemma fs_compiled_builder_elimination:
 assumes "fs_fixed P"
 shows "ro_checked_staged_transcript_program(fs_compile_replay A P) =
   (fs_run P \<bind> (\<lambda>source. ro_checked_staged_transcript_program
     (fs_fixed_transcript_staged_adversary A source)))"
 unfolding fs_compile_replay_def
 by (rule fs_replay_builder_elimination_native[OF assms])
   (rule fs_fixed_callbacks_extend)

definition fs_builder_fresh_budget where
 "fs_builder_fresh_budget Q =
   Q+ro_checked_staged_transcript_hash_query_budget_for (fs_replay_budgets 0)"

lemma fs_compiled_builder_adaptive:
 assumes fixed: "fs_fixed P" and bound: "fs_query_bound Q P"
 shows "adaptive_hash_query_budget (fs_builder_fresh_budget Q)
   (ro_checked_staged_transcript_program(fs_compile_replay A P))"
 unfolding fs_compiled_builder_elimination[OF fixed] fs_builder_fresh_budget_def
 by (rule adaptive_hash_query_budget_bind)
   (rule fs_run_adaptive_hash_query_budget[OF bound],
    rule adaptive_hash_query_budget_ro_checked_staged_transcript_program
      [OF fs_replay_budgets_wellformed fs_fixed_selectors_zero])

lemma fs_compiled_builder_range_target_collision_budget:
  assumes fixed: "fs_fixed P" and bound: "fs_query_bound Q P"
  shows "hash_range_budget (fs_builder_fresh_budget Q)
      (ro_checked_staged_transcript_program(fs_compile_replay A P)) \<and>
    hash_target_program B (fs_builder_fresh_budget Q)
      (ro_checked_staged_transcript_program(fs_compile_replay A P)) \<and>
    hash_collision_budget (fs_builder_fresh_budget Q)
      (ro_checked_staged_transcript_program(fs_compile_replay A P))"
  unfolding fs_compiled_builder_elimination[OF fixed] fs_builder_fresh_budget_def
  by (rule hash_range_target_collision_budget_bind)
    (blast intro: controlled_ro_program_range controlled_ro_program_target
      controlled_ro_program_collision fs_run_controlled[OF bound],
     rule hash_range_target_collision_ro_checked_staged_transcript_program[
       OF fs_replay_budgets_wellformed fs_fixed_selectors_zero])

end

end
