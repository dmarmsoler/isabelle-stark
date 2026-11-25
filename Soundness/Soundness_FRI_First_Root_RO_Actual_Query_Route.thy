(*  Title:      Soundness_FRI_First_Root_RO_Actual_Query_Route.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_First_Root_RO_Actual_Query_Route
  imports
  "Stark.Soundness_FRI_First_Root_RO_Prefix_Target_Bound" "Stark.Soundness_FRI_First_Root_RO_Security_Query_Bound" "Stark.Staged_Security_Experiment_RO_Verifier_Budgets"
begin

context soundness
begin

definition
  ro_absorb_checked_staged_security_with_first_root_prefix_merkle_target_hit
where
  "ro_absorb_checked_staged_security_with_first_root_prefix_merkle_target_hit
      out \<longleftrightarrow>
    (case out of
      None \<Rightarrow> False
    | Some
        (((((prefix, prefix_state), data, query_start, raws, query_states),
            attacker_state), result), final_state) \<Rightarrow>
        hash_map_new_output_hit
          (first_trace_fri_root_prefix_merkle_targets prefix prefix_state)
          prefix_state final_state)"

lemma
  ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses_outcomeE:
  assumes outcome:
    "Some
        (((((prefix, prefix_state), data, query_start, raws, query_states),
            attacker_state), result), final_state) \<in>
      set_pmf
        ((ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses
            A)
          initial_state)"
  obtains
    "Some ((((prefix, prefix_state), data, query_start, raws, query_states),
        attacker_state)) \<in>
      set_pmf
        ((ro_checked_staged_transcript_program_with_first_root_and_query_witnesses
            A)
          initial_state)"
    "Some (result, final_state) \<in>
      set_pmf
        (ro_verify_monad
          (verifier_state_from_adversary attacker_state
            (staged_proof_transcript data)))"
  using outcome
  unfolding
    ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses_def
  by (auto elim!: set_pmf_bindE intro: that)

definition
  ro_absorb_checked_staged_after_first_root_with_query_witnesses_security_program
where
  "ro_absorb_checked_staged_after_first_root_with_query_witnesses_security_program
      A prefix_with_state =
    do {
      (prefix_with_state, data, query_start, raws, query_states) \<leftarrow>
        ro_checked_staged_after_first_root_with_query_witnesses_program
          A prefix_with_state;
      attacker_state \<leftarrow>
        ro_checked_verifier_state_transfer_with_saved
          (staged_proof_transcript data);
      result \<leftarrow> ro_verify_monad;
      return
        (((prefix_with_state, data, query_start, raws, query_states),
            attacker_state), result)
    }"

lemma
  ro_absorb_checked_staged_security_with_first_root_prefix_decomposition:
  "ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses
      A =
    ro_staged_first_trace_fri_root_prefix_program A \<bind>
      ro_absorb_checked_staged_after_first_root_with_query_witnesses_security_program
        A"
  unfolding
    ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses_def
    ro_checked_staged_transcript_program_with_first_root_prefix_decomposition
    ro_absorb_checked_staged_after_first_root_with_query_witnesses_security_program_def
    ro_checked_verifier_state_transfer_with_saved_def
  by (simp add: sm_bind_assoc split_def)

lemma
  hash_target_program_ro_absorb_checked_staged_after_first_root_with_query_witnesses_security:
  assumes nonempty: "0 < ceil_log clength"
    and wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
  shows
    "hash_target_program B
      (ro_checked_staged_after_first_root_with_query_hash_query_budget_for
          budgets +
        ro_verifier_hash_query_budget)
      (ro_absorb_checked_staged_after_first_root_with_query_witnesses_security_program
        A prefix_with_state)"
proof -
  let ?builder =
    "ro_checked_staged_after_first_root_with_query_hash_query_budget_for
      budgets"
  have builder:
      "hash_target_program B ?builder
        (ro_checked_staged_after_first_root_with_query_witnesses_program
          A prefix_with_state)"
    by (rule
        hash_target_program_ro_checked_staged_after_first_root_with_query_witnesses[
          OF nonempty wf controlled])
  have continuation:
      "\<And>saved_prefix data query_start raws query_states.
        hash_target_program B (0 + (ro_verifier_hash_query_budget + 0))
          (ro_checked_verifier_state_transfer_with_saved
              (staged_proof_transcript data) \<bind>
            (\<lambda>attacker_state.
              ro_verify_monad \<bind>
                (\<lambda>result.
                  return
                    (((saved_prefix, data, query_start, raws, query_states),
                        attacker_state), result))))"
    by (rule hash_target_program_bind)
      (rule hash_target_program_ro_checked_verifier_state_transfer_with_saved,
       rule hash_target_program_bind,
       rule hash_target_program_ro_verify_monad,
       rule hash_target_program_return)

  have whole:
      "hash_target_program B
        (?builder + (0 + (ro_verifier_hash_query_budget + 0)))
        (ro_absorb_checked_staged_after_first_root_with_query_witnesses_security_program
          A prefix_with_state)"
    unfolding
      ro_absorb_checked_staged_after_first_root_with_query_witnesses_security_program_def
    apply (rule hash_target_program_bind[OF builder])
    apply (auto split: prod.splits)
    apply (rule continuation[simplified])
    done
  show ?thesis
    using whole by simp
qed

definition
  ro_absorb_checked_staged_first_root_prefix_merkle_target_error
    :: "staged_budgets \<Rightarrow> real"
where
  "ro_absorb_checked_staged_first_root_prefix_merkle_target_error budgets =
    real
      ((ro_checked_staged_after_first_root_with_query_hash_query_budget_for
          budgets +
        ro_verifier_hash_query_budget) *
        (2 + 2 * (staged_trace_fri_search_queries budgets 0 + 2))) /
      real size"

lemma
  wp_ro_absorb_checked_staged_security_with_first_root_prefix_merkle_target_hit_bound:
  assumes nonempty: "0 < ceil_log clength"
    and wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
  shows
    "wp_event
      (ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses
        A)
      ro_absorb_checked_staged_security_with_first_root_prefix_merkle_target_hit
      adversary_initial_state
    \<le> ro_absorb_checked_staged_first_root_prefix_merkle_target_error budgets"
proof -
  obtain n where rounds_eq: "ceil_log clength = Suc n"
    using nonempty by (cases "ceil_log clength") auto
  let ?M = "ro_staged_first_trace_fri_root_prefix_program A"
  let ?K = "ro_absorb_checked_staged_after_first_root_with_query_witnesses_security_program A"
  let ?E = "ro_absorb_checked_staged_security_with_first_root_prefix_merkle_target_hit"
  let ?B = "\<lambda>p t. first_trace_fri_root_prefix_merkle_targets (fst p) (snd p)"
  let ?n = "ro_checked_staged_after_first_root_with_query_hash_query_budget_for budgets +
    ro_verifier_hash_query_budget"
  let ?cap = "2 + 2 * (staged_trace_fri_search_queries budgets 0 + 2)"
  have event_imp: "hash_new_output_hit_event (?B p t) t out"
    if head: "Some (p,t) \<in> set_pmf (?M adversary_initial_state)"
      and tail: "out \<in> set_pmf ((?K p) t)" and event: "?E out" for p t out
  proof -
    obtain fr trace_bs first_root prefix_state where p:
      "p = ((fr,trace_bs,first_root),prefix_state)" by (metis prod.exhaust)
    have frame: "t = prefix_state"
      using head unfolding p ro_staged_first_trace_fri_root_prefix_program_def
      by (auto simp: rounds_eq elim!: set_pmf_bindE)
    show ?thesis using tail event frame
      unfolding p ro_absorb_checked_staged_security_with_first_root_prefix_merkle_target_hit_def
        hash_new_output_hit_event_def
        ro_absorb_checked_staged_after_first_root_with_query_witnesses_security_program_def
        ro_checked_staged_after_first_root_with_query_witnesses_program_def
      by (cases out) (auto elim!: set_pmf_bindE split: prod.splits)
  qed
  show ?thesis
    unfolding ro_absorb_checked_staged_security_with_first_root_prefix_decomposition
      ro_absorb_checked_staged_first_root_prefix_merkle_target_error_def
    apply (rule wp_event_bind_target_card_bound_if_event[where B="?B" and n="?n" and c="?cap"])
    subgoal by (simp add: ro_absorb_checked_staged_security_with_first_root_prefix_merkle_target_hit_def)
    subgoal by (rule event_imp)
    subgoal by (rule hash_target_program_budget,
        rule hash_target_program_ro_absorb_checked_staged_after_first_root_with_query_witnesses_security[
          OF nonempty wf controlled])
    subgoal for p t
      by (cases p) (auto simp only: fst_conv snd_conv intro!: ro_staged_first_trace_fri_root_prefix_target_card_bound[
        OF nonempty wf controlled])
    done
qed

lemma final_hash_collision_as_state_event:
  "final_hash_collision_event = outcome_state_event False hash_map_output_collision"
  by (rule ext) (simp add: final_hash_collision_event_def outcome_state_event_def
    split: option.splits prod.splits)

lemma
  wp_ro_absorb_checked_staged_security_with_first_root_final_hash_collision_eq:
  assumes nonempty: "0 < ceil_log clength"
  shows
    "wp_event
        (ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses
          A)
        final_hash_collision_event s =
      wp_event
        (ro_absorb_checked_staged_security_experiment A)
        final_hash_collision_event s"
  by (simp only: final_hash_collision_as_state_event wp_ro_security_with_first_root_state_event)

lemma
  wp_ro_absorb_checked_staged_security_with_first_root_final_hash_collision_bound:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
    and nonempty: "0 < ceil_log clength"
  shows
    "wp_event
        (ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses
          A)
        final_hash_collision_event adversary_initial_state
      \<le> hash_collision_budget_value 0
          (ro_absorb_checked_staged_security_hash_query_budget_for budgets)"
proof -
  have event_eq:
    "(final_hash_collision_event ::
        (unit list \<times> 'f protocol_channel) option \<Rightarrow> bool) =
      hash_map_output_collision_bad adversary_initial_state"
    unfolding final_hash_collision_event_def
      hash_map_output_collision_bad_def accepted_def
    by (rule ext) (auto split: option.splits prod.splits)
  have
    "wp_event
        (ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses
          A)
        final_hash_collision_event adversary_initial_state =
      wp_event
        (ro_absorb_checked_staged_security_experiment A)
        final_hash_collision_event adversary_initial_state"
    by (rule
      wp_ro_absorb_checked_staged_security_with_first_root_final_hash_collision_eq[
        OF nonempty])
  also have "... =
      wp_event
        (ro_absorb_checked_staged_security_experiment A)
        (hash_map_output_collision_bad adversary_initial_state)
        adversary_initial_state"
    by (simp only: event_eq)
  also have "... \<le>
      hash_collision_budget_value 0
        (ro_absorb_checked_staged_security_hash_query_budget_for budgets)"
    by (rule
      ro_absorb_checked_staged_security_experiment_hash_map_output_collision_bad_bound_controlled[
        OF wf controlled])
  finally show ?thesis .
qed

end

end
