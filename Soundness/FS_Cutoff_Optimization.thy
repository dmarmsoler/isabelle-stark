(*  Title:      FS_Cutoff_Optimization.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory FS_Cutoff_Optimization
  imports FS_First_Root_Soundness
begin

section \<open>Complete finite optimization of soundness cutoffs\<close>

context soundness
begin

lemma fs_cutoff_semantic_mono:
  assumes "a \<le> rT" "b \<le> rC"
  shows "mca_decoded_semantic_query_index_bound a b \<le>
    mca_decoded_semantic_query_index_bound rT rC"
  using assms unfolding mca_decoded_semantic_query_index_bound_def by arith

lemma fs_cutoff_fri_clip:
  "fri_mca_residual_branch_bound (min r (clength * scale)) is_trace =
    fri_mca_residual_branch_bound r is_trace"
  unfolding fri_mca_residual_branch_bound_def fri_mca_residual_index_bound_def
  by (simp add: fri_canonical_domain_at_length)

lemma fs_cutoff_semantic_base_mono:
  assumes "a \<le> rT" "b \<le> rC"
  shows "ro_mca_weighted_semantic_base a b \<le>
    ro_mca_weighted_semantic_base rT rC"
  by (rule real_nat_divide_right_mono,
      rule query_raw_preimage_card_envelope_mono,
      rule fs_cutoff_semantic_mono[OF assms])

lemma fs_cutoff_power_zero:
  "ro_mca_weighted_residual_power_sum rT rC 0=3"
  by (simp add: ro_mca_weighted_residual_power_sum_def cap_cost_def)

lemma fs_cutoff_power_clip:
  "ro_mca_weighted_residual_power_sum (min rT (clength*scale))
      (min rC (clength*scale)) n \<le> ro_mca_weighted_residual_power_sum rT rC n"
  unfolding ro_mca_weighted_residual_power_sum_def cap_cost_def
    ro_mca_weighted_fri_base_def
  by (simp only: fs_cutoff_fri_clip add_le_cancel_right,
      rule power_mono, rule fs_cutoff_semantic_base_mono) auto

lemma fs_cutoff_mca_compare:
  assumes powers: "\<And>n. ro_mca_weighted_residual_power_sum a b n \<le>
      ro_mca_weighted_residual_power_sum rT rC n"
  shows "ro_mca_nonempty_parameter_error a b budgets \<le>
    ro_mca_nonempty_parameter_error rT rC budgets"
proof -
  let ?n = "rounds - staged_attacker_query_budget budgets"
  have balance: "ro_mca_nonempty_parameter_error a b budgets +
      ro_mca_weighted_residual_power_sum rT rC ?n =
    ro_mca_nonempty_parameter_error rT rC budgets +
      ro_mca_weighted_residual_power_sum a b ?n"
    by (simp add: ro_mca_nonempty_parameter_error_def
      ro_mca_combined_rectangle_error_def ro_mca_rectangle_error_def
      ro_mca_weighted_residual_power_sum_def cap_cost_def
      ro_mca_weighted_fri_base_def algebra_simps)
  have "ro_mca_nonempty_parameter_error a b budgets +
      ro_mca_weighted_residual_power_sum rT rC ?n \<le>
    ro_mca_nonempty_parameter_error rT rC budgets +
      ro_mca_weighted_residual_power_sum rT rC ?n"
    unfolding balance by (rule add_left_mono[OF powers])
  then show ?thesis by simp
qed

lemma fs_cutoff_exhausted_mca:
  assumes "rounds\<le>staged_attacker_query_budget budgets"
  shows "ro_mca_nonempty_parameter_error rT rC budgets =
    ro_mca_nonempty_parameter_error 0 0 budgets"
proof -
  have exponent: "rounds-staged_attacker_query_budget budgets=0" using assms by simp
  show ?thesis
    by (simp add: ro_mca_nonempty_parameter_error_def
      ro_mca_combined_rectangle_error_def ro_mca_rectangle_error_def exponent)
qed

lemma fs_cutoff_zero_query_exponent:
  "rounds-staged_attacker_query_budget(fs_replay_budgets 0)=rounds"
  by (simp add: fs_replay_budgets_def staged_attacker_query_budget_def sum_list_replicate)

lemma fs_cutoff_weighted_compare:
  assumes "ro_mca_weighted_residual_power_sum a b rounds \<le>
    ro_mca_weighted_residual_power_sum rT rC rounds"
  shows "ro_mca_weighted_nonempty_parameter_error a b budgets \<le>
    ro_mca_weighted_nonempty_parameter_error rT rC budgets"
  unfolding ro_mca_weighted_nonempty_parameter_error_def ro_mca_weighted_sampling_error_def
  by (intro add_mono order_refl mult_left_mono assms) simp

lemma fs_cutoff_sampling_compare:
  assumes "ro_mca_weighted_residual_power_sum a b rounds \<le>
    ro_mca_weighted_residual_power_sum rT rC rounds"
  shows "fs_accounted_sampling_error a b Q \<le> fs_accounted_sampling_error rT rC Q"
  unfolding fs_accounted_sampling_error_def
  by (intro add_mono order_refl mult_left_mono assms) simp

lemma fs_cutoff_nonempty_compare:
  assumes powers: "\<And>n. ro_mca_weighted_residual_power_sum a b n \<le>
      ro_mca_weighted_residual_power_sum rT rC n"
  shows "fs_accounted_nonempty_error a b Q \<le> fs_accounted_nonempty_error rT rC Q"
    and "fs_refined_nonempty_error a b Q \<le> fs_refined_nonempty_error rT rC Q"
    and "fs_prefix_nonempty_error a b Q \<le> fs_prefix_nonempty_error rT rC Q"
    and "fs_first_root_nonempty_error a b Q \<le> fs_first_root_nonempty_error rT rC Q"
  unfolding fs_accounted_nonempty_error_def fs_refined_nonempty_error_def
    fs_prefix_nonempty_error_def fs_first_root_nonempty_error_def
  by (all \<open>rule add_left_mono, rule fs_cutoff_sampling_compare[OF powers]\<close>)

lemma fs_cutoff_error_compare:
  assumes powers: "\<And>n. ro_mca_weighted_residual_power_sum a b n \<le>
      ro_mca_weighted_residual_power_sum rT rC n"
  shows "fs_first_root_parameter_error N a b Q \<le>
    fs_first_root_parameter_error N rT rC Q"
  using fs_cutoff_nonempty_compare[OF powers, of Q]
    fs_cutoff_weighted_compare[OF powers, of "fs_replay_budgets Q"]
    fs_cutoff_mca_compare[OF powers, of "fs_replay_budgets Q"]
  unfolding fs_first_root_parameter_error_def fs_prefix_parameter_error_def
    fs_refined_parameter_error_def fs_accounted_parameter_error_def
    ro_mca_weighted_parameter_error_def ro_mca_parameter_error_def
  by (cases "ro_mca_weighted_parameter_regime N"; cases "ro_mca_parameter_regime N";
    simp only: if_True if_False;
    intro min.mono order_refl fs_cutoff_nonempty_compare[OF powers]
      fs_cutoff_weighted_compare[OF powers] fs_cutoff_mca_compare[OF powers])

lemma fs_first_root_parameter_error_clip:
  "fs_first_root_parameter_error N (min rT (clength*scale))
      (min rC (clength*scale)) Q \<le> fs_first_root_parameter_error N rT rC Q"
  by (rule fs_cutoff_error_compare, rule fs_cutoff_power_clip)

lemma fs_first_root_parameter_error_fallback:
  assumes "\<not>ro_mca_parameter_regime N"
  shows "fs_first_root_parameter_error N rT rC Q =
    ro_absorb_checked_staged_conditioned_explicit_parameter_error (fs_replay_budgets Q)"
  using assms
  by (simp add: fs_first_root_parameter_error_def fs_prefix_parameter_error_def
    fs_refined_parameter_error_def fs_accounted_parameter_error_def
    ro_mca_weighted_parameter_error_def ro_mca_weighted_parameter_regime_def
    ro_mca_parameter_error_def)

end

end
