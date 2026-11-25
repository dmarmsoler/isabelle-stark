(*  Title:      Staged_Security_Experiment_RO_Verifier_Budgets.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Staged_Security_Experiment_RO_Verifier_Budgets
  imports
  "Stark.Staged_Security_Experiment_RO_Transcript_Collision_Budgets" "Stark.Staged_Security_Experiment_RO_Checked"
begin

context soundness
begin

lemma hash_range_target_collision_ro_verify_monad:
  "hash_range_budget ro_verifier_hash_query_budget ro_verify_monad \<and>
   hash_target_program B ro_verifier_hash_query_budget ro_verify_monad \<and>
   hash_collision_budget ro_verifier_hash_query_budget ro_verify_monad"
  by (rule lc_program_range_target_collision)
    (rule lc_program_ro_verify_monad)

lemma hash_target_program_ro_verify_monad:
  "hash_target_program B ro_verifier_hash_query_budget ro_verify_monad"
  using hash_range_target_collision_ro_verify_monad by blast

definition ro_absorb_checked_staged_security_hash_query_budget_for ::
  "staged_budgets \<Rightarrow> nat" where
  "ro_absorb_checked_staged_security_hash_query_budget_for budgets =
    ro_checked_staged_transcript_hash_query_budget_for budgets +
    ro_verifier_hash_query_budget"

end

setup \<open>Sign.root_path #> Sign.add_path "Soundness_FRI_Weighted_Verifier_Logging"\<close>

context soundness
begin

text \<open>Security-experiment composition uses the verifier certificates proved beside the checked programs.\<close>

lemma lc_program_verifier_state_transfer:
 "lc_program 0 (verifier_state_transfer tr)"
 by (rule lc_preserving) (rule hash_map_preserving_verifier_state_transfer)

lemma lc_program_ro_checked_verifier_state_transfer_with_saved:
 "lc_program 0 (ro_checked_verifier_state_transfer_with_saved tr)"
 by (rule lc_preserving) (rule hash_map_preserving_ro_checked_verifier_state_transfer_with_saved)

lemma lc_program_ro_verifier_after_adversary:
  "lc_program ro_verifier_hash_query_budget
    (verifier_state_transfer tr \<bind> (\<lambda>_. ro_verify_monad))"
proof -
  have "lc_program (0 + ro_verifier_hash_query_budget)
    (verifier_state_transfer tr \<bind> (\<lambda>_. ro_verify_monad))"
    by (rule lc_program_bind)
      (rule lc_program_verifier_state_transfer,
       rule lc_program_ro_verify_monad)
  then show ?thesis by simp
qed

lemma lc_program_ro_absorb_checked_staged_security_experiment_with_data_state:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
  shows
    "lc_program
      (ro_absorb_checked_staged_security_hash_query_budget_for budgets)
      (ro_absorb_checked_staged_security_experiment_with_data_state A)"
proof -
  have whole: "lc_program
      (ro_checked_staged_transcript_hash_query_budget_for budgets +
        (0 + (ro_verifier_hash_query_budget + 0)))
      (ro_checked_staged_transcript_program A \<bind> (\<lambda>data.
        ro_checked_verifier_state_transfer_with_saved (staged_proof_transcript data) \<bind>
          (\<lambda>saved. ro_verify_monad \<bind> (\<lambda>result. return ((data, saved), result)))))"
    by (rule lc_program_bind[
          OF lc_program_ro_checked_staged_transcript_program[OF wf controlled]],
        rule lc_program_bind[OF lc_program_ro_checked_verifier_state_transfer_with_saved],
        rule lc_program_bind[OF lc_program_ro_verify_monad lc_program_return])
  show ?thesis
    using whole unfolding ro_absorb_checked_staged_security_experiment_with_data_state_def
      ro_checked_verifier_state_transfer_with_saved_def
      ro_absorb_checked_staged_security_hash_query_budget_for_def
    by (simp add: sm_bind_assoc add.assoc)
qed

end

setup \<open>Sign.root_path #> Sign.add_path "Staged_Security_Experiment_RO_Verifier_Budgets"\<close>

context soundness
begin

lemma hash_range_target_collision_ro_verifier_after_adversary:
  "hash_range_budget ro_verifier_hash_query_budget
    (verifier_state_transfer tr \<bind> (\<lambda>_. ro_verify_monad)) \<and>
    hash_target_program B ro_verifier_hash_query_budget
    (verifier_state_transfer tr \<bind> (\<lambda>_. ro_verify_monad)) \<and>
    hash_collision_budget ro_verifier_hash_query_budget
    (verifier_state_transfer tr \<bind> (\<lambda>_. ro_verify_monad))"
  by (rule lc_program_range_target_collision)
    (rule lc_program_ro_verifier_after_adversary)

lemma hash_range_target_collision_ro_checked_verifier_state_transfer_with_saved:
  "hash_range_budget 0 (ro_checked_verifier_state_transfer_with_saved tr) \<and>
   hash_target_program B 0 (ro_checked_verifier_state_transfer_with_saved tr) \<and>
   hash_collision_budget 0 (ro_checked_verifier_state_transfer_with_saved tr)"
  by (rule lc_program_range_target_collision)
    (rule lc_program_ro_checked_verifier_state_transfer_with_saved)

lemma hash_range_target_collision_ro_absorb_checked_staged_security_experiment_with_data_state:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
  shows
    "hash_range_budget
      (ro_absorb_checked_staged_security_hash_query_budget_for budgets)
      (ro_absorb_checked_staged_security_experiment_with_data_state A) \<and>
    hash_target_program B
      (ro_absorb_checked_staged_security_hash_query_budget_for budgets)
      (ro_absorb_checked_staged_security_experiment_with_data_state A) \<and>
    hash_collision_budget
      (ro_absorb_checked_staged_security_hash_query_budget_for budgets)
      (ro_absorb_checked_staged_security_experiment_with_data_state A)"
  by (rule lc_program_range_target_collision)
    (rule lc_program_ro_absorb_checked_staged_security_experiment_with_data_state[OF wf controlled])

lemma hash_range_target_collision_ro_absorb_checked_staged_security_experiment:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
  shows
    "hash_range_budget
      (ro_absorb_checked_staged_security_hash_query_budget_for budgets)
      (ro_absorb_checked_staged_security_experiment A) \<and>
    hash_target_program B
      (ro_absorb_checked_staged_security_hash_query_budget_for budgets)
      (ro_absorb_checked_staged_security_experiment A) \<and>
    hash_collision_budget
      (ro_absorb_checked_staged_security_hash_query_budget_for budgets)
      (ro_absorb_checked_staged_security_experiment A)"
  by (rule hash_range_target_collision_budget_project[OF
    ro_absorb_checked_staged_security_experiment_with_data_state_projection
    hash_range_target_collision_ro_absorb_checked_staged_security_experiment_with_data_state[OF wf controlled]])

lemma hash_collision_budget_ro_absorb_checked_staged_security_experiment:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
  shows
    "hash_collision_budget
      (ro_absorb_checked_staged_security_hash_query_budget_for budgets)
      (ro_absorb_checked_staged_security_experiment A)"
  using hash_range_target_collision_ro_absorb_checked_staged_security_experiment[where B="{}"] assms by blast

lemma hash_target_program_ro_absorb_checked_staged_security_experiment_with_data_state:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
  shows
    "hash_target_program B
      (ro_absorb_checked_staged_security_hash_query_budget_for budgets)
      (ro_absorb_checked_staged_security_experiment_with_data_state A)"
  using hash_range_target_collision_ro_absorb_checked_staged_security_experiment_with_data_state assms by blast

lemma ro_absorb_checked_staged_security_experiment_hash_new_collision_bound_controlled:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
  shows
    "wp_event (ro_absorb_checked_staged_security_experiment A)
      (hash_new_collision_event adversary_initial_state)
      adversary_initial_state \<le>
      hash_collision_budget_value 0
        (ro_absorb_checked_staged_security_hash_query_budget_for budgets)"
proof -
  let ?q = "ro_absorb_checked_staged_security_hash_query_budget_for budgets"
  have collision_budget:
    "hash_collision_budget ?q (ro_absorb_checked_staged_security_experiment A)"
    by (rule hash_collision_budget_ro_absorb_checked_staged_security_experiment
        [OF wf controlled])
  have "wp_event (ro_absorb_checked_staged_security_experiment A)
      (hash_new_collision_event adversary_initial_state)
      adversary_initial_state \<le>
      hash_collision_budget_value
        (card (hash_map_output_values adversary_initial_state)) ?q"
    using collision_budget adversary_initial_state_no_output_collision
    unfolding hash_collision_budget_def by blast
  then show ?thesis by simp
qed

lemma ro_absorb_checked_staged_security_experiment_hash_map_output_collision_bad_bound_controlled:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
  shows
    "wp_event (ro_absorb_checked_staged_security_experiment A)
      (hash_map_output_collision_bad adversary_initial_state)
      adversary_initial_state \<le>
      hash_collision_budget_value 0
        (ro_absorb_checked_staged_security_hash_query_budget_for budgets)"
proof -
  have "wp_event (ro_absorb_checked_staged_security_experiment A)
      (hash_map_output_collision_bad adversary_initial_state)
      adversary_initial_state \<le>
      wp_event (ro_absorb_checked_staged_security_experiment A)
        (hash_new_collision_event adversary_initial_state)
        adversary_initial_state"
    by (rule wp_event_mono)
      (rule hash_map_output_collision_bad_imp_security_new_collision)
  also have "... \<le>
      hash_collision_budget_value 0
        (ro_absorb_checked_staged_security_hash_query_budget_for budgets)"
    by (rule ro_absorb_checked_staged_security_experiment_hash_new_collision_bound_controlled
        [OF wf controlled])
  finally show ?thesis .
qed

end

end
