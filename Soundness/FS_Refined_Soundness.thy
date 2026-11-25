(*  Title:      FS_Refined_Soundness.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory FS_Refined_Soundness
 imports
  "Stark.FS_Alpha_Accounting" "Stark.FS_Accounted_Soundness"
begin

context soundness
begin

definition fs_mca_error where
 "fs_mca_error Q = real(fs_builder_fresh_budget Q*
   (fri_mca_direct_cap+(2*fs_builder_fresh_budget Q+2)))/real size"

lemma fs_compiled_trace_security_bad:
 assumes fixed: "fs_fixed P" and bound: "fs_query_bound Q P"
   and ep: "clength*scale=2^N" and fit: "Suc(ceil_log clength)\<le>N"
   and rate: "4*fri_padded_degree_bound(clength-1)\<le>clength*scale"
 shows "wp_event
   (ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses(fs_compile_replay A P))
   (ro_mca_security_bad True) adversary_initial_state \<le> fs_mca_error Q"
 unfolding ro_mca_security_bad_def
proof (rule order_trans[OF wp_ro_absorb_checked_staged_security_builder_head_event_le])
 show "wp_event (ro_checked_staged_transcript_program_with_first_root_and_query_witnesses(fs_compile_replay A P))
   (ro_mca_builder_bad True) adversary_initial_state \<le> fs_mca_error Q"
   using fs_compiled_trace_mca_bad[OF fixed bound ep fit rate, where A=A]
   unfolding ro_mca_builder_bad_def fs_mca_error_def by simp
qed

lemma fs_compiled_composition_security_bad:
 assumes fixed: "fs_fixed P" and bound: "fs_query_bound Q P"
   and ep: "clength*scale=2^N" and fit: "Suc(ceil_log(Suc maxDegree))\<le>N"
   and rate: "4*fri_padded_degree_bound maxDegree\<le>clength*scale"
 shows "wp_event
   (ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses(fs_compile_replay A P))
   (ro_mca_security_bad False) adversary_initial_state \<le> fs_mca_error Q"
 unfolding ro_mca_security_bad_def
proof (rule order_trans[OF wp_ro_absorb_checked_staged_security_builder_head_event_le])
 show "wp_event (ro_checked_staged_transcript_program_with_first_root_and_query_witnesses(fs_compile_replay A P))
   (ro_mca_builder_bad False) adversary_initial_state \<le> fs_mca_error Q"
   using fs_compiled_composition_mca_bad[OF fixed bound ep fit rate, where A=A]
   unfolding ro_mca_builder_bad_def fs_mca_error_def by simp
qed

lemma fs_compiled_alpha_security:
 assumes false_statement: "\<not>exists_valid_trace"
   and fixed: "fs_fixed P" and bound: "fs_query_bound Q P"
   and nonempty: "0<ceil_log clength"
 shows "wp_event
   (ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses(fs_compile_replay A P))
   ro_absorb_checked_staged_security_robust_decoded_all_queries_consistent
   adversary_initial_state \<le> fs_alpha_error Q"
 unfolding ro_absorb_checked_staged_security_robust_decoded_all_queries_consistent_def
 by (rule order_trans[OF wp_ro_absorb_checked_staged_security_builder_head_event_le
   fs_compiled_alpha_bound[OF false_statement fixed bound nonempty]])

definition fs_refined_common_error where
  "fs_refined_common_error Q =
    hash_collision_budget_value 0 (fs_direct_hash_budget Q) +
    ro_absorb_checked_staged_first_root_prefix_merkle_target_error (fs_replay_budgets Q) +
    ro_absorb_checked_staged_local_composition_prefix_target_error (fs_replay_budgets Q) +
    ro_absorb_checked_staged_fri_builder_merkle_target_error (fs_replay_budgets Q) +
    fs_mca_error Q +
    fs_mca_error Q +
    ro_checked_staged_local_query_phase_target_error (fs_replay_budgets Q) +
    fs_alpha_error Q"

definition fs_refined_nonempty_error where
  "fs_refined_nonempty_error rT rC Q = fs_refined_common_error Q +
    real (fs_direct_hash_budget Q)/real size +
    fs_accounted_sampling_error rT rC Q"

lemma fs_compiled_refined_nonempty_bound:
 assumes false_statement: "\<not>exists_valid_trace"
   and fixed: "fs_fixed P" and bound: "fs_query_bound Q P"
   and nonempty: "0<ceil_log clength" and positive: "0<rounds"
   and eval_power: "clength*scale=2^N"
   and trace_rounds_fit: "Suc(ceil_log clength)\<le>N"
   and composition_rounds_fit: "Suc(ceil_log(Suc maxDegree))\<le>N"
   and trace_rate: "4*fri_padded_degree_bound (clength-1)\<le>clength*scale"
   and composition_rate: "4*fri_padded_degree_bound maxDegree\<le>clength*scale"
 shows "wp_event
   (ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses (fs_compile_replay A P))
     accepted adversary_initial_state \<le> fs_refined_nonempty_error rT rC Q"
proof -
  have wf: "staged_budget_wellformed (fs_replay_budgets Q)" by (rule fs_replay_budgets_wellformed)
  have controlled: "staged_adversary_controlled (fs_replay_budgets Q) (fs_compile_replay A P)"
    by (rule fs_compile_replay_controlled[OF bound fixed])
  note collision_bound = fs_compiled_final_collision[OF fixed bound, where A=A]
  note trace_target_bound = wp_ro_absorb_checked_staged_security_with_first_root_prefix_merkle_target_hit_bound[OF nonempty wf controlled]
  note composition_target_bound = wp_ro_absorb_checked_staged_clean_composition_prefix_target_hit_local_bound[OF nonempty wf controlled]
  note trace_challenge_bound = fs_compiled_trace_security_bad[OF fixed bound eval_power trace_rounds_fit trace_rate, where A=A]
  note composition_challenge_bound = fs_compiled_composition_security_bad[OF fixed bound eval_power composition_rounds_fit composition_rate, where A=A]
  note alpha_bound = fs_compiled_alpha_security[OF false_statement fixed bound nonempty, where A=A]
  have query_phase_bound: "fs_compiled_event_probability A P
      ro_absorb_checked_staged_security_query_phase_builder_merkle_target_hit \<le>
      ro_checked_staged_local_query_phase_target_error (fs_replay_budgets Q)"
    unfolding ro_absorb_checked_staged_security_query_phase_builder_merkle_target_hit_def
    by (rule order_trans[OF wp_ro_absorb_checked_staged_security_builder_head_event_le
      wp_ro_checked_staged_query_phase_builder_merkle_target_hit_local_bound[OF nonempty wf controlled]])
  show ?thesis
    unfolding fs_refined_nonempty_error_def fs_refined_common_error_def fs_accounted_sampling_error_def
    by (rule fs_composed_security_bound[OF fixed bound nonempty positive eval_power
      trace_rounds_fit composition_rounds_fit collision_bound trace_target_bound
      composition_target_bound trace_challenge_bound composition_challenge_bound
      query_phase_bound alpha_bound])
qed

lemma fs_refined_nonempty_soundness:
  assumes bound: "fs_query_bound Q P" and false_statement: "\<not>exists_valid_trace"
    and nonempty: "0<ceil_log clength" and positive: "0<rounds"
    and eval_power: "clength*scale=2^N"
    and trace_rounds_fit: "Suc(ceil_log clength)\<le>N"
    and composition_rounds_fit: "Suc(ceil_log(Suc maxDegree))\<le>N"
    and trace_rate: "4*fri_padded_degree_bound (clength-1)\<le>clength*scale"
    and composition_rate: "4*fri_padded_degree_bound maxDegree\<le>clength*scale"
  shows "fs_acceptance_probability P \<le> fs_refined_nonempty_error rT rC Q"
  by (rule fs_compiled_witnessed_bound_suffices[OF bound, where A=A])
    (rule fs_compiled_refined_nonempty_bound[OF false_statement _ _ nonempty positive
      eval_power trace_rounds_fit composition_rounds_fit trace_rate composition_rate])

definition fs_refined_parameter_error where
  "fs_refined_parameter_error N rT rC Q =
    (if ro_mca_weighted_parameter_regime N then
      min (fs_accounted_parameter_error N rT rC Q)
        (fs_refined_nonempty_error rT rC Q)
    else fs_accounted_parameter_error N rT rC Q)"

theorem fs_refined_soundness:
  assumes bound: "fs_query_bound Q P" and false_statement: "\<not>exists_valid_trace"
  shows "fs_acceptance_probability P \<le> fs_refined_parameter_error N rT rC Q"
  unfolding fs_refined_parameter_error_def
  by (rule ro_mca_weighted_parameter_bound[OF fs_accounted_soundness[OF bound false_statement]])
    (rule fs_refined_nonempty_soundness[OF bound false_statement])

end

end
