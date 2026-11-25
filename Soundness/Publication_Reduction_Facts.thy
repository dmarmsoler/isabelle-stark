(*  Title:      Publication_Reduction_Facts.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Publication_Reduction_Facts
imports "Stark.FS_Optimized_Soundness"
begin

text \<open>Publication-facing consequences of the current native reduction contracts. The shared verifier is expanded directly; no retired execution wrapper is reinstated.\<close>

setup \<open>Sign.root_path #> Sign.add_path "FS_Adversary_Model"\<close>
context soundness
begin
lemma staged_fs_verifier_factorization:
  "ro_absorb_checked_staged_security_experiment A =
    (ro_checked_staged_transcript_program A \<bind> (\<lambda>data.
      verifier_state_transfer (staged_proof_transcript data) \<bind> (\<lambda>_. ro_verify_monad)))"
  by (simp add: ro_absorb_checked_staged_security_experiment_def
    verifier_state_transfer_def sm_bind_assoc)
end

setup \<open>Sign.root_path #> Sign.add_path "FS_Adaptive_Staged_Embedding"\<close>
context soundness
begin
corollary fs_compile_replay_acceptance:
  assumes "fs_fixed P" "fs_query_bound q P"
  shows "wp_event (ro_absorb_checked_staged_security_experiment (fs_compile_replay A P))
    accepted adversary_initial_state = fs_acceptance_probability P"
  using fs_compile_replay_event[OF assms, where E=accepted and A=A and base=adversary_initial_state]
  by (simp add: accepted_def[abs_def] fs_acceptance_probability_def
    verifier_state_from_adversary_def adversary_initial_state_def)
end

setup \<open>Sign.root_path #> Sign.add_path "FS_Replay_Allowance"\<close>
context soundness
begin
lemma fs_replay_total_allowance:
  "staged_attacker_query_budget (fs_replay_budgets Q) =
    (ceil_log clength + ceil_log (maxDegree+1) + rounds + 4)*Q"
  by (simp add: staged_attacker_query_budget_def fs_replay_budgets_def
    sum_list_replicate algebra_simps)
end
end
