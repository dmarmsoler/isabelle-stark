(*  Title:      FS_Soundness_Assembly.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory FS_Soundness_Assembly
  imports "Stark.FS_Replay_Soundness" "Stark.FS_Compiled_Event_Accounting" "Stark.FS_Residual_Accounting"
begin

text \<open>Acceptance correspondence removes the added witnesses before applying
the private-strategy reduction. The component assembler then proves three common
charges and combines the seven supplied charges through stark_component_bound.
That concrete contract proves coverage from supported accepting executions.\<close>

context soundness
begin

abbreviation fs_compiled_event_probability where
  "fs_compiled_event_probability A P E \<equiv> wp_event
    (ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses
      (fs_compile_replay A P)) E adversary_initial_state"

lemma fs_compiled_witnessed_bound_suffices:
  assumes bound: "fs_query_bound Q P"
    and witnessed: "\<And>T. fs_fixed T \<Longrightarrow> fs_query_bound Q T \<Longrightarrow>
      fs_compiled_event_probability A T accepted \<le> epsilon"
  shows "fs_acceptance_probability P \<le> epsilon"
proof (rule fs_compiled_staged_bound_suffices[OF bound, where A=A])
  fix T :: "('f,'f list) fs_program"
  assume fixed: "fs_fixed T" and capped: "fs_query_bound Q T"
  have acceptance_correspondence: "fs_compiled_event_probability A T accepted =
      wp_event (ro_absorb_checked_staged_security_experiment (fs_compile_replay A T))
        accepted adversary_initial_state"
    by (rule wp_ro_absorb_checked_staged_security_with_first_root_acceptance_eq_all_rounds)
  show "wp_event (ro_absorb_checked_staged_security_experiment (fs_compile_replay A T))
      accepted adversary_initial_state \<le> epsilon"
    using witnessed[OF fixed capped] by (simp only: acceptance_correspondence)
qed

lemma fs_composed_security_bound:
  assumes fixed: "fs_fixed P" and bound: "fs_query_bound Q P"
    and nonempty: "0<ceil_log clength" and positive: "0<rounds"
    and eval_power: "clength*scale=2^N"
    and trace_fit: "Suc(ceil_log clength)\<le>N"
    and composition_fit: "Suc(ceil_log(Suc maxDegree))\<le>N"
    and collision: "fs_compiled_event_probability A P final_hash_collision_event \<le> c_collision"
    and trace_target: "fs_compiled_event_probability A P
      ro_absorb_checked_staged_security_with_first_root_prefix_merkle_target_hit \<le> c_trace"
    and composition_target: "fs_compiled_event_probability A P
      ro_absorb_checked_staged_security_with_first_root_clean_composition_prefix_target_hit \<le> c_composition"
    and trace_challenge: "fs_compiled_event_probability A P (ro_mca_security_bad True) \<le> c_trace_challenge"
    and composition_challenge: "fs_compiled_event_probability A P (ro_mca_security_bad False) \<le> c_composition_challenge"
    and query_phase: "fs_compiled_event_probability A P
      ro_absorb_checked_staged_security_query_phase_builder_merkle_target_hit \<le> c_query"
    and alpha: "fs_compiled_event_probability A P
      ro_absorb_checked_staged_security_robust_decoded_all_queries_consistent \<le> c_alpha"
  shows "fs_compiled_event_probability A P accepted \<le>
    c_collision+c_trace+c_composition+ro_absorb_checked_staged_fri_builder_merkle_target_error (fs_replay_budgets Q)+c_trace_challenge+
    c_composition_challenge+c_query+c_alpha+real (fs_direct_hash_budget Q)/real size+(real (fs_direct_hash_budget Q)*ro_mca_weighted_residual_power_sum rT rC rounds +
      fc_charge ({}::'f set) (fs_direct_hash_budget Q) 0)"
proof -
  have wf: "staged_budget_wellformed (fs_replay_budgets Q)" by (rule fs_replay_budgets_wellformed)
  have controlled: "staged_adversary_controlled (fs_replay_budgets Q) (fs_compile_replay A P)"
    by (rule fs_compile_replay_controlled[OF bound fixed])
  have builder_bound: "fs_compiled_event_probability A P
      ro_absorb_checked_staged_security_clean_builder_merkle_target_hit \<le>
      ro_absorb_checked_staged_fri_builder_merkle_target_error (fs_replay_budgets Q)"
    by (rule wp_ro_absorb_checked_staged_security_clean_builder_merkle_target_hit_bound[OF wf controlled])
  have initial_bound: "fs_compiled_event_probability A P
      (hash_new_output_hit_event {PState adversary_initial_state} adversary_initial_state) \<le>
      real (fs_direct_hash_budget Q) / real size"
    using fs_compiled_initial_target[OF fixed bound, where A=A and B="{PState adversary_initial_state}"]
    by (simp add: hash_target_budget_value_def)
  have trace_depth: "ceil_log clength\<le>N" using trace_fit by simp
  have composition_depth: "ceil_log (maxDegree+1)\<le>N" using composition_fit by simp
  have residual_bound: "fs_compiled_event_probability A P (jre_event N rT rC) \<le>
      real (fs_direct_hash_budget Q) * ro_mca_weighted_residual_power_sum rT rC rounds +
        fc_charge ({}::'f set) (fs_direct_hash_budget Q) 0"
    by (rule fs_accounting_compiled_clean_residual[OF fixed bound nonempty positive
      eval_power trace_depth composition_depth])
  show ?thesis
    by (rule stark_component_bound[where rT=rT and rC=rC,
      OF wf controlled nonempty eval_power trace_fit composition_fit
        collision trace_target composition_target builder_bound trace_challenge
        composition_challenge query_phase alpha initial_bound residual_bound])
qed

end

end
