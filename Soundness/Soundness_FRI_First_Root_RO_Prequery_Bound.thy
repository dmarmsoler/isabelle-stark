(*  Title:      Soundness_FRI_First_Root_RO_Prequery_Bound.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_First_Root_RO_Prequery_Bound
  imports
  "Stark.Soundness_Merkle_Prefix_Target_Staged" "Stark.Soundness_FRI_First_Root_Augmented_Experiment" "Stark.Staged_Security_Experiment_RO_Transcript_Collision_Budgets" "Stark.Soundness_FRI_First_Root_RO_Actual_Query_Product"
begin

context soundness
begin

definition ro_checked_staged_first_root_prefix_merkle_target_hit
where
  "ro_checked_staged_first_root_prefix_merkle_target_hit out \<longleftrightarrow>
    (case out of
      None \<Rightarrow> False
    | Some
        ((((prefix, prefix_state), data, query_start, raws, query_states),
          attacker_state)) \<Rightarrow>
        hash_map_new_output_hit
          (first_trace_fri_root_prefix_merkle_targets prefix prefix_state)
          prefix_state attacker_state)"





lemma wp_ro_checked_staged_transcript_program_with_first_root_collision_bound_all_rounds:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
  defines "q \<equiv> ro_checked_staged_transcript_hash_query_budget_for budgets"
  shows
    "wp_event
        (ro_checked_staged_transcript_program_with_first_root_and_query_witnesses
          A)
        final_hash_collision_event
        adversary_initial_state
      \<le> hash_collision_budget_value 0 q"
proof -
  have projection:
    "wp_event
        (ro_checked_staged_transcript_program_with_first_root_and_query_witnesses
          A)
        final_hash_collision_event
        adversary_initial_state =
      wp_event
        (ro_checked_staged_transcript_program A)
        final_hash_collision_event
        adversary_initial_state"
    using
      ro_checked_staged_transcript_program_with_first_root_final_state_event_all_rounds[
        where P=hash_map_output_collision]
    unfolding final_hash_collision_event_def
    by simp
  have budget:
    "hash_collision_budget q
      (ro_checked_staged_transcript_program A)"
    unfolding q_def
    by (rule hash_collision_budget_ro_checked_staged_transcript_program[
      OF wf controlled])
  have base:
    "wp_event
        (ro_checked_staged_transcript_program A)
        (hash_new_collision_event adversary_initial_state)
        adversary_initial_state
      \<le> hash_collision_budget_value
          (card (hash_map_output_values adversary_initial_state)) q"
    using budget adversary_initial_state_no_output_collision
    unfolding hash_collision_budget_def
    by blast
  have original:
    "wp_event
        (ro_checked_staged_transcript_program A)
        final_hash_collision_event
        adversary_initial_state
      \<le> hash_collision_budget_value 0 q"
    using base
    unfolding final_hash_collision_event_def hash_new_collision_event_def
      hash_map_new_output_collision_def
    by simp
  show ?thesis
    using projection original by simp
qed

lemma wp_ro_checked_staged_transcript_program_with_first_root_collision_bound:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
    and nonempty: "0 < ceil_log clength"
  defines "q \<equiv> ro_checked_staged_transcript_hash_query_budget_for budgets"
  shows
    "wp_event
        (ro_checked_staged_transcript_program_with_first_root_and_query_witnesses
          A)
        final_hash_collision_event
        adversary_initial_state
      \<le> hash_collision_budget_value 0 q"
  unfolding q_def
  by (rule wp_ro_checked_staged_transcript_program_with_first_root_collision_bound_all_rounds[OF wf controlled])

lemma wp_ro_checked_staged_transcript_program_with_first_root_initial_target_bound_all_rounds:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
  defines "q \<equiv> ro_checked_staged_transcript_hash_query_budget_for budgets"
  shows
    "wp_event
        (ro_checked_staged_transcript_program_with_first_root_and_query_witnesses
          A)
        (hash_new_output_hit_event {PState adversary_initial_state}
          adversary_initial_state)
        adversary_initial_state
      \<le> real q / real size"
proof -
  have state_projection:
    "wp_event
        (ro_checked_staged_transcript_program_with_first_root_and_query_witnesses
          A)
        (\<lambda>out. case out of None \<Rightarrow> False | Some (_, t) \<Rightarrow>
          hash_map_new_output_hit {PState adversary_initial_state}
            adversary_initial_state t)
        adversary_initial_state =
      wp_event
        (ro_checked_staged_transcript_program A)
        (\<lambda>out. case out of None \<Rightarrow> False | Some (_, t) \<Rightarrow>
          hash_map_new_output_hit {PState adversary_initial_state}
            adversary_initial_state t)
        adversary_initial_state"
    by (rule
      ro_checked_staged_transcript_program_with_first_root_final_state_event_all_rounds)
  have projection:
    "wp_event
        (ro_checked_staged_transcript_program_with_first_root_and_query_witnesses
          A)
        (hash_new_output_hit_event {PState adversary_initial_state}
          adversary_initial_state)
        adversary_initial_state =
      wp_event
        (ro_checked_staged_transcript_program A)
        (hash_new_output_hit_event {PState adversary_initial_state}
          adversary_initial_state)
        adversary_initial_state"
    using state_projection
    unfolding hash_new_output_hit_event_def .
  have program:
    "hash_target_program {PState adversary_initial_state} q
      (ro_checked_staged_transcript_program A)"
    unfolding q_def
    by (rule hash_target_program_ro_checked_staged_transcript_program[
      OF wf controlled])
  have original:
    "wp_event
        (ro_checked_staged_transcript_program A)
        (hash_new_output_hit_event {PState adversary_initial_state}
          adversary_initial_state)
        adversary_initial_state
      \<le> hash_target_budget_value {PState adversary_initial_state} q"
    using program
    unfolding hash_target_program_def hash_target_budget_def
    by blast
  show ?thesis
    using projection original
    unfolding hash_target_budget_value_def
    by simp
qed

lemma wp_ro_checked_staged_transcript_program_with_first_root_initial_target_bound:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
    and nonempty: "0 < ceil_log clength"
  defines "q \<equiv> ro_checked_staged_transcript_hash_query_budget_for budgets"
  shows
    "wp_event
        (ro_checked_staged_transcript_program_with_first_root_and_query_witnesses
          A)
        (hash_new_output_hit_event {PState adversary_initial_state}
          adversary_initial_state)
        adversary_initial_state
      \<le> real q / real size"
  unfolding q_def
  by (rule wp_ro_checked_staged_transcript_program_with_first_root_initial_target_bound_all_rounds[OF wf controlled])

end

end
