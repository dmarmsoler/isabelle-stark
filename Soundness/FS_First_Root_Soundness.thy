(*  Title:      FS_First_Root_Soundness.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory FS_First_Root_Soundness
 imports
  "Stark.FS_First_Root_Alpha" "Stark.FS_Prefix_Soundness"
begin

context soundness
begin

definition fs_first_root_common_error where
  "fs_first_root_common_error Q =
    hash_collision_budget_value 0 (fs_direct_hash_budget Q) +
    fs_first_root_security_error Q +
    fs_composition_prefix_error Q +
    ro_absorb_checked_staged_fri_builder_merkle_target_error (fs_replay_budgets Q) +
    fs_mca_error Q +
    fs_mca_error Q +
    fs_query_phase_error Q +
    fs_first_root_alpha_error Q"

definition fs_first_root_nonempty_error where
  "fs_first_root_nonempty_error rT rC Q = fs_first_root_common_error Q +
    real (fs_direct_hash_budget Q)/real size +
    fs_accounted_sampling_error rT rC Q"

lemma fs_compiled_first_root_nonempty_bound:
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
     accepted adversary_initial_state \<le> fs_first_root_nonempty_error rT rC Q"
proof -
  note collision_bound = fs_compiled_final_collision[OF fixed bound, where A=A]
  note trace_target_bound = fs_first_root_security_bound[OF fixed bound nonempty, where A=A, folded fs_first_root_security_error_def]
  note composition_target_bound = fs_compiled_composition_prefix_bound[OF fixed bound nonempty, where A=A]
  note trace_challenge_bound = fs_compiled_trace_security_bad[OF fixed bound eval_power trace_rounds_fit trace_rate, where A=A]
  note composition_challenge_bound = fs_compiled_composition_security_bad[OF fixed bound eval_power composition_rounds_fit composition_rate, where A=A]
  note alpha_bound = fs_compiled_first_root_alpha_security[OF false_statement fixed bound nonempty, where A=A]
  have query_phase_bound: "fs_compiled_event_probability A P
      ro_absorb_checked_staged_security_query_phase_builder_merkle_target_hit \<le>
      fs_query_phase_error Q"
    unfolding ro_absorb_checked_staged_security_query_phase_builder_merkle_target_hit_def
    by (rule order_trans[OF wp_ro_absorb_checked_staged_security_builder_head_event_le
      fs_compiled_query_phase_bound[OF fixed bound nonempty]])
  show ?thesis
    unfolding fs_first_root_nonempty_error_def fs_first_root_common_error_def fs_accounted_sampling_error_def
    by (rule fs_composed_security_bound[OF fixed bound nonempty positive eval_power
      trace_rounds_fit composition_rounds_fit collision_bound trace_target_bound
      composition_target_bound trace_challenge_bound composition_challenge_bound
      query_phase_bound alpha_bound])
qed

lemma fs_first_root_nonempty_soundness:
  assumes bound: "fs_query_bound Q P" and false_statement: "\<not>exists_valid_trace"
    and nonempty: "0<ceil_log clength" and positive: "0<rounds"
    and eval_power: "clength*scale=2^N"
    and trace_rounds_fit: "Suc(ceil_log clength)\<le>N"
    and composition_rounds_fit: "Suc(ceil_log(Suc maxDegree))\<le>N"
    and trace_rate: "4*fri_padded_degree_bound (clength-1)\<le>clength*scale"
    and composition_rate: "4*fri_padded_degree_bound maxDegree\<le>clength*scale"
  shows "fs_acceptance_probability P \<le> fs_first_root_nonempty_error rT rC Q"
proof (rule fs_compiled_witnessed_bound_suffices[OF bound, where A=A])
  fix T :: "('f,'f list) fs_program"
  assume fixed: "fs_fixed T" and capped: "fs_query_bound Q T"
  show "fs_compiled_event_probability A T accepted \<le> fs_first_root_nonempty_error rT rC Q"
    by (rule fs_compiled_first_root_nonempty_bound[OF false_statement fixed capped
      nonempty positive eval_power trace_rounds_fit composition_rounds_fit
      trace_rate composition_rate])
qed

definition fs_first_root_parameter_error where
  "fs_first_root_parameter_error N rT rC Q =
    (if ro_mca_weighted_parameter_regime N then
      min (fs_prefix_parameter_error N rT rC Q)
        (fs_first_root_nonempty_error rT rC Q)
    else fs_prefix_parameter_error N rT rC Q)"

theorem fs_first_root_soundness:
  assumes bound: "fs_query_bound Q P" and false_statement: "\<not>exists_valid_trace"
  shows "fs_acceptance_probability P \<le> fs_first_root_parameter_error N rT rC Q"
proof -
  have fallback: "fs_acceptance_probability P \<le> fs_prefix_parameter_error N rT rC Q"
    by (rule fs_prefix_soundness[OF bound false_statement])
  show ?thesis unfolding fs_first_root_parameter_error_def
  proof (rule ro_mca_weighted_parameter_bound[OF fallback])
    assume nonempty: "0<ceil_log clength" and positive: "0<rounds"
      and eval_power: "clength*scale=2^N"
      and trace_fit: "Suc(ceil_log clength)\<le>N"
      and composition_fit: "Suc(ceil_log(Suc maxDegree))\<le>N"
      and trace_rate: "4*fri_padded_degree_bound (clength-1)\<le>clength*scale"
      and composition_rate: "4*fri_padded_degree_bound maxDegree\<le>clength*scale"
    show "fs_acceptance_probability P \<le> fs_first_root_nonempty_error rT rC Q"
      by (rule fs_first_root_nonempty_soundness[OF bound false_statement nonempty positive
        eval_power trace_fit composition_fit trace_rate composition_rate])
  qed
qed

end

end
