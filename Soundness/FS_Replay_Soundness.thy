(*  Title:      FS_Replay_Soundness.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory FS_Replay_Soundness
  imports
  "Stark.FS_Replay_Allowance" "Stark.Soundness_FRI_Weighted_Soundness"
begin

context soundness
begin

theorem fs_replay_soundness:
  assumes bound: "fs_query_bound Q P" and false_statement: "\<not>exists_valid_trace"
  shows "fs_acceptance_probability P \<le>
    ro_mca_weighted_parameter_error N rT rC (fs_replay_budgets Q)"
proof (rule fs_compiled_staged_bound_suffices[OF bound, where A=A])
  fix T :: "('f,'f list) fs_program"
  assume fixed: "fs_fixed T" and capped: "fs_query_bound Q T"
  have compiled_cost: "staged_adversary_controlled (fs_replay_budgets Q) (fs_compile_replay A T)"
    by (rule fs_compile_replay_controlled[OF capped fixed])
  have staged_bound: "ro_absorb_checked_staged_adversary_acceptance_probability
      (fs_compile_replay A T) \<le>
      ro_mca_weighted_parameter_error N rT rC (fs_replay_budgets Q)"
    by (rule ro_absorb_stark_soundness_mca_weighted[OF false_statement
      fs_replay_budgets_wellformed compiled_cost])
  show "wp_event (ro_absorb_checked_staged_security_experiment (fs_compile_replay A T))
      accepted adversary_initial_state \<le>
      ro_mca_weighted_parameter_error N rT rC (fs_replay_budgets Q)"
    using staged_bound unfolding ro_absorb_checked_staged_adversary_acceptance_probability_def
    by (simp add: wp_event_def accepted_def)
qed

end

end
