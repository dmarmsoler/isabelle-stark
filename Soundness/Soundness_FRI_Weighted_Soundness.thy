(*  Title:      Soundness_FRI_Weighted_Soundness.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_Weighted_Soundness
  imports
  "Stark.Stark_Soundness_Composition"
begin

context soundness
begin

definition jgc_union where
 "jgc_union N rT rC out \<longleftrightarrow>
  final_hash_collision_event out \<or>
  jre_event N rT rC out \<or>
  ro_absorb_checked_staged_security_with_first_root_prefix_merkle_target_hit out \<or>
  ro_absorb_checked_staged_security_with_first_root_clean_composition_prefix_target_hit out \<or>
  ro_absorb_checked_staged_security_clean_builder_merkle_target_hit out \<or>
  hash_new_output_hit_event {PState adversary_initial_state} adversary_initial_state out \<or>
  ro_mca_security_bad True out \<or> ro_mca_security_bad False out \<or>
  ro_absorb_checked_staged_security_query_phase_builder_merkle_target_hit out \<or>
  ro_absorb_checked_staged_security_robust_decoded_all_queries_consistent out"

end

context soundness
begin

definition ro_mca_weighted_sampling_error where
 "ro_mca_weighted_sampling_error rT rC budgets =
  real (ro_absorb_checked_staged_security_hash_query_budget_for budgets)*
    ro_mca_weighted_residual_power_sum rT rC rounds+
  fc_charge ({}::'f set) (ro_absorb_checked_staged_security_hash_query_budget_for budgets) 0"

definition ro_mca_weighted_common_error where
 "ro_mca_weighted_common_error budgets =
   hash_collision_budget_value 0 (ro_absorb_checked_staged_security_hash_query_budget_for budgets) +
   ro_absorb_checked_staged_first_root_prefix_merkle_target_error budgets +
   ro_absorb_checked_staged_local_composition_prefix_target_error budgets +
   ro_absorb_checked_staged_fri_builder_merkle_target_error budgets +
   ro_mca_challenge_error budgets +
   ro_mca_challenge_error budgets +
   ro_checked_staged_local_query_phase_target_error budgets +
   ro_checked_staged_first_root_robust_alpha_pivot_error budgets"

definition ro_mca_weighted_nonempty_parameter_error where
 "ro_mca_weighted_nonempty_parameter_error rT rC budgets = ro_mca_weighted_common_error budgets +
   real (ro_absorb_checked_staged_security_hash_query_budget_for budgets)/real size +
   ro_mca_weighted_sampling_error rT rC budgets"

lemma wp_ro_mca_weighted_nonempty_parameter_bound:
 assumes false_statement: "\<not>exists_valid_trace"
   and wf: "staged_budget_wellformed budgets"
   and controlled: "staged_adversary_controlled budgets A"
   and nonempty: "0<ceil_log clength" and positive: "0<rounds"
   and eval_power: "clength*scale=2^N"
   and trace_rounds_fit: "Suc(ceil_log clength)\<le>N"
   and composition_rounds_fit: "Suc(ceil_log(Suc maxDegree))\<le>N"
   and trace_rate: "4*fri_padded_degree_bound (clength-1)\<le>clength*scale"
   and composition_rate: "4*fri_padded_degree_bound maxDegree\<le>clength*scale"
 shows "wp_event
   (ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses A)
     accepted adversary_initial_state \<le> ro_mca_weighted_nonempty_parameter_error rT rC budgets"
proof -
 have lenf: "ceil_log clength\<le>N" using trace_rounds_fit by simp
 have lenc: "ceil_log(maxDegree+1)\<le>N" using composition_rounds_fit by simp
 show ?thesis
   unfolding ro_mca_weighted_nonempty_parameter_error_def ro_mca_weighted_common_error_def
   by (rule stark_component_bound[where rT=rT and rC=rC,
       OF wf controlled nonempty eval_power trace_rounds_fit composition_rounds_fit])
      (rule wp_ro_absorb_checked_staged_security_with_first_root_final_hash_collision_bound[OF wf controlled nonempty],
       rule wp_ro_absorb_checked_staged_security_with_first_root_prefix_merkle_target_hit_bound[OF nonempty wf controlled],
       rule wp_ro_absorb_checked_staged_clean_composition_prefix_target_hit_local_bound[OF nonempty wf controlled],
       rule wp_ro_absorb_checked_staged_security_clean_builder_merkle_target_hit_bound[OF wf controlled],
       rule wp_ro_mca_trace_security_bad[OF wf controlled eval_power trace_rounds_fit trace_rate],
       rule wp_ro_mca_composition_security_bad[OF wf controlled eval_power composition_rounds_fit composition_rate],
       unfold ro_absorb_checked_staged_security_query_phase_builder_merkle_target_hit_def,
       rule order_trans[OF wp_ro_absorb_checked_staged_security_builder_head_event_le
         wp_ro_checked_staged_query_phase_builder_merkle_target_hit_local_bound[OF nonempty wf controlled]],
       rule wp_ro_absorb_checked_staged_security_robust_decoded_all_queries_consistent_bound[OF false_statement wf controlled nonempty],
       rule cita_final_initial_bound[OF wf controlled],
       unfold ro_mca_weighted_sampling_error_def,
       rule jre_original_bound[OF wf controlled nonempty positive lenf lenc eval_power])
qed

lemma ro_absorb_stark_soundness_mca_weighted_nonempty:
 assumes false_statement: "\<not>exists_valid_trace"
   and wf: "staged_budget_wellformed budgets"
   and controlled: "staged_adversary_controlled budgets A"
   and nonempty: "0<ceil_log clength" and positive: "0<rounds"
   and eval_power: "clength*scale=2^N"
   and trace_rounds_fit: "Suc(ceil_log clength)\<le>N"
   and composition_rounds_fit: "Suc(ceil_log(Suc maxDegree))\<le>N"
   and trace_rate: "4*fri_padded_degree_bound (clength-1)\<le>clength*scale"
   and composition_rate: "4*fri_padded_degree_bound maxDegree\<le>clength*scale"
 shows "ro_absorb_checked_staged_adversary_acceptance_probability A\<le>ro_mca_weighted_nonempty_parameter_error rT rC budgets"
proof -
 have bound: "wp_event
   (ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses A)
     accepted adversary_initial_state \<le> ro_mca_weighted_nonempty_parameter_error rT rC budgets"
   by (rule wp_ro_mca_weighted_nonempty_parameter_bound[OF false_statement wf controlled nonempty positive eval_power
     trace_rounds_fit composition_rounds_fit trace_rate composition_rate])
 show ?thesis using bound wp_ro_absorb_checked_staged_security_with_first_root_acceptance_eq[OF nonempty, of A]
   unfolding ro_absorb_checked_staged_adversary_acceptance_probability_def accepted_def by simp
qed

end

context soundness
begin

definition ro_mca_weighted_parameter_regime where
 "ro_mca_weighted_parameter_regime N \<longleftrightarrow> ro_mca_parameter_regime N \<and> 0<rounds"

lemma ro_mca_weighted_parameter_regime_conditions:
  assumes regime: "ro_mca_weighted_parameter_regime N"
  shows "0<ceil_log clength" "0<rounds" "clength*scale=2^N"
    "Suc(ceil_log clength)\<le>N" "Suc(ceil_log(Suc maxDegree))\<le>N"
    "4*fri_padded_degree_bound (clength-1)\<le>clength*scale"
    "4*fri_padded_degree_bound maxDegree\<le>clength*scale"
  using regime
  unfolding ro_mca_weighted_parameter_regime_def ro_mca_parameter_regime_def by blast+

lemma ro_mca_weighted_parameter_bound:
  fixes p current refined :: "'a::linorder"
  assumes fallback: "p \<le> current"
    and improved: "0<ceil_log clength \<Longrightarrow> 0<rounds \<Longrightarrow> clength*scale=2^N \<Longrightarrow>
      Suc(ceil_log clength)\<le>N \<Longrightarrow> Suc(ceil_log(Suc maxDegree))\<le>N \<Longrightarrow>
      4*fri_padded_degree_bound (clength-1)\<le>clength*scale \<Longrightarrow>
      4*fri_padded_degree_bound maxDegree\<le>clength*scale \<Longrightarrow> p \<le> refined"
  shows "p \<le> (if ro_mca_weighted_parameter_regime N then min current refined else current)"
proof (cases "ro_mca_weighted_parameter_regime N")
  case True
  have "p \<le> refined"
    by (rule improved[OF ro_mca_weighted_parameter_regime_conditions[OF True]])
  then show ?thesis using fallback True by simp
next
  case False
  then show ?thesis using fallback by simp
qed

definition ro_mca_weighted_parameter_error where
 "ro_mca_weighted_parameter_error N rT rC budgets =
   (if ro_mca_weighted_parameter_regime N
    then min (ro_mca_parameter_error N rT rC budgets) (ro_mca_weighted_nonempty_parameter_error rT rC budgets)
    else ro_mca_parameter_error N rT rC budgets)"

theorem ro_absorb_stark_soundness_mca_weighted:
 assumes false_statement: "\<not>exists_valid_trace"
   and wf: "staged_budget_wellformed budgets"
   and controlled: "staged_adversary_controlled budgets A"
 shows "ro_absorb_checked_staged_adversary_acceptance_probability A\<le>
   ro_mca_weighted_parameter_error N rT rC budgets"
proof -
 have current: "ro_absorb_checked_staged_adversary_acceptance_probability A\<le>
     ro_mca_parameter_error N rT rC budgets"
   by (rule ro_absorb_stark_soundness_mca[OF false_statement wf controlled])
 show ?thesis
 proof (cases "ro_mca_weighted_parameter_regime N")
   case True
   then have conditions: "0<ceil_log clength" "0<rounds" "clength*scale=2^N"
     "Suc(ceil_log clength)\<le>N" "Suc(ceil_log(Suc maxDegree))\<le>N"
     "4*fri_padded_degree_bound (clength-1)\<le>clength*scale"
     "4*fri_padded_degree_bound maxDegree\<le>clength*scale"
     unfolding ro_mca_weighted_parameter_regime_def ro_mca_parameter_regime_def by blast+
   have refined: "ro_absorb_checked_staged_adversary_acceptance_probability A\<le>
       ro_mca_weighted_nonempty_parameter_error rT rC budgets"
     by (rule ro_absorb_stark_soundness_mca_weighted_nonempty[OF false_statement wf controlled conditions])
   show ?thesis using current refined True unfolding ro_mca_weighted_parameter_error_def by simp
 next
   case False
   show ?thesis using current False unfolding ro_mca_weighted_parameter_error_def by simp
 qed
qed

end

end
