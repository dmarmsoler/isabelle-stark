(*  Title:      FS_First_Root_Alpha.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory FS_First_Root_Alpha
 imports
  "Stark.FS_First_Root_Accounting" "Stark.FS_Alpha_Accounting" "Stark.Soundness_FRI_Robust_Security_Classification"
begin

context soundness
begin

definition fs_first_root_alpha_error where
 "fs_first_root_alpha_error Q =
   hash_collision_budget_value 0 (fs_builder_fresh_budget Q) +
   real(fs_builder_fresh_budget Q)/real size +
   fs_first_root_builder_error Q +
   real(fs_builder_fresh_budget Q*(1+(2*fs_builder_fresh_budget Q+2)))/real size"

lemma fs_compiled_first_root_alpha_bound:
 assumes false_statement: "\<not>exists_valid_trace"
   and fixed: "fs_fixed P" and bound: "fs_query_bound Q P"
   and nonempty: "0<ceil_log clength"
 shows "wp_event
   (ro_checked_staged_transcript_program_with_first_root_and_query_witnesses
     (fs_compile_replay A P))
   ro_checked_staged_first_root_robust_decoded_all_queries_consistent
   adversary_initial_state \<le> fs_first_root_alpha_error Q"
unfolding fs_first_root_alpha_error_def
 by (rule fs_compiled_alpha_bound_with_prefix_error[OF false_statement fixed bound nonempty],
   unfold fs_first_root_builder_error_def,
   rule fs_first_root_builder_bound[OF fixed bound nonempty])

lemma fs_compiled_first_root_alpha_security:
 assumes false_statement: "\<not>exists_valid_trace"
   and fixed: "fs_fixed P" and bound: "fs_query_bound Q P"
   and nonempty: "0<ceil_log clength"
 shows "wp_event
   (ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses(fs_compile_replay A P))
   ro_absorb_checked_staged_security_robust_decoded_all_queries_consistent
   adversary_initial_state \<le> fs_first_root_alpha_error Q"
 unfolding ro_absorb_checked_staged_security_robust_decoded_all_queries_consistent_def
 by (rule order_trans[OF wp_ro_absorb_checked_staged_security_builder_head_event_le
   fs_compiled_first_root_alpha_bound[OF false_statement fixed bound nonempty]])

end

end
