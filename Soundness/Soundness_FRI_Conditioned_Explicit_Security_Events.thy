(*  Title:      Soundness_FRI_Conditioned_Explicit_Security_Events.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_Conditioned_Explicit_Security_Events
  imports
  "Stark.Soundness_FRI_Conditioned_Trace_Composition_Padding_Relation" "Stark.Soundness_FRI_Conditioned_Prequery_Transition_Bound" "Stark.Soundness_FRI_First_Root_RO_Security_Query_Bound"
begin

context soundness
begin

definition ro_absorb_checked_staged_security_builder_head_event
where
  "ro_absorb_checked_staged_security_builder_head_event P out \<longleftrightarrow>
    (case out of
      None \<Rightarrow> False
    | Some
        (((((prefix, prefix_state), data, query_start, raws, query_states),
            attacker_state), result), final_state) \<Rightarrow>
        P (Some
          ((((prefix, prefix_state), data, query_start, raws, query_states),
            attacker_state))))"

definition ro_absorb_checked_staged_security_builder_initial_target_hit
where
  "ro_absorb_checked_staged_security_builder_initial_target_hit out \<longleftrightarrow>
    ro_absorb_checked_staged_security_builder_head_event
      (hash_new_output_hit_event {PState adversary_initial_state}
        adversary_initial_state)
      out"

definition ro_absorb_checked_staged_security_builder_relation_transition
where
  "ro_absorb_checked_staged_security_builder_relation_transition R out \<longleftrightarrow>
    ro_absorb_checked_staged_security_builder_head_event
      (hash_state_relation_transition_event R
        (HashMap adversary_initial_state))
      out"

lemma wp_ro_absorb_checked_staged_security_builder_head_event_le:
  "wp_event
      (ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses
        A)
      (ro_absorb_checked_staged_security_builder_head_event P)
      s
    \<le>
    wp_event
      (ro_checked_staged_transcript_program_with_first_root_and_query_witnesses
        A)
      P s"
  unfolding
    ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses_def
  by (rule wp_event_bind_bound_by_head_event[where P="P"])
    (auto simp: wpsimps
      ro_absorb_checked_staged_security_builder_head_event_def
      elim!: set_pmf_bindE split: option.splits prod.splits)

lemma wp_ro_absorb_checked_staged_security_builder_initial_target_hit_bound:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
  defines "q \<equiv> ro_checked_staged_transcript_hash_query_budget_for budgets"
  shows
    "wp_event
      (ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses
        A)
      ro_absorb_checked_staged_security_builder_initial_target_hit
      adversary_initial_state
    \<le> real q / real size"
  unfolding ro_absorb_checked_staged_security_builder_initial_target_hit_def q_def
  by (rule order_trans[OF
      wp_ro_absorb_checked_staged_security_builder_head_event_le
      wp_ro_checked_staged_transcript_program_with_first_root_initial_target_bound_all_rounds[OF wf controlled]])

lemma wp_ro_absorb_checked_staged_security_builder_relation_transition_le:
  "wp_event
      (ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses
        A)
      (ro_absorb_checked_staged_security_builder_relation_transition R)
      s
    \<le>
    wp_event
      (ro_checked_staged_transcript_program_with_first_root_and_query_witnesses
        A)
      (hash_state_relation_transition_event R
        (HashMap adversary_initial_state))
      s"
  unfolding
    ro_absorb_checked_staged_security_builder_relation_transition_def
  by (rule wp_ro_absorb_checked_staged_security_builder_head_event_le)

definition ro_checked_staged_conditioned_trace_challenge_error
  :: "staged_budgets \<Rightarrow> real"
where
  "ro_checked_staged_conditioned_trace_challenge_error budgets =
    (let q = ro_checked_staged_transcript_hash_query_budget_for budgets
     in real (q * (1 + (7 * q + 2))) / real size)"

definition ro_checked_staged_conditioned_composition_challenge_error
  :: "staged_budgets \<Rightarrow> real"
where
  "ro_checked_staged_conditioned_composition_challenge_error budgets =
    (let q = ro_checked_staged_transcript_hash_query_budget_for budgets
     in real (q * (1 + (7 * q + 2))) / real size)"

definition ro_checked_staged_conditioned_residual_query_error
  :: "staged_budgets \<Rightarrow> real"
where
  "ro_checked_staged_conditioned_residual_query_error budgets =
    (let q = ro_checked_staged_transcript_hash_query_budget_for budgets
     in real
       (q * (ro_conditioned_augmented_query_raw_relation_fiber_bound +
         (q * q + 7 * q + 2))) / real size)"

definition ro_checked_staged_conditioned_composition_padding_error
  :: "staged_budgets \<Rightarrow> real"
where
  "ro_checked_staged_conditioned_composition_padding_error budgets =
    (let q = ro_checked_staged_transcript_hash_query_budget_for budgets
     in real
       (q * (trace_composition_padding_query_raw_fiber_bound +
         (5 * q + 2))) / real size)"

definition ro_checked_staged_conditioned_joint_sampled_error
  :: "staged_budgets \<Rightarrow> real"
where
  "ro_checked_staged_conditioned_joint_sampled_error budgets =
    ro_checked_staged_conditioned_trace_challenge_error budgets +
    ro_checked_staged_conditioned_composition_challenge_error budgets +
    ro_checked_staged_conditioned_residual_query_error budgets +
    ro_checked_staged_conditioned_composition_padding_error budgets"

lemma
  wp_ro_absorb_checked_staged_security_builder_trace_challenge_transition_bound:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
  shows
    "wp_event
      (ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses
        A)
      (ro_absorb_checked_staged_security_builder_relation_transition
        (conditioned_fri_relation_bounded
          (ro_checked_staged_transcript_hash_query_budget_for budgets)
          conditioned_trace_fri_bad_challenge_relation))
      adversary_initial_state
    \<le> ro_checked_staged_conditioned_trace_challenge_error budgets"
  unfolding ro_checked_staged_conditioned_trace_challenge_error_def Let_def
  by (rule order_trans[OF
      wp_ro_absorb_checked_staged_security_builder_relation_transition_le
      wp_ro_checked_staged_transcript_with_query_witnesses_conditioned_trace_fri_relation[OF wf controlled]])

lemma
  wp_ro_absorb_checked_staged_security_builder_composition_challenge_transition_bound:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
  shows
    "wp_event
      (ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses
        A)
      (ro_absorb_checked_staged_security_builder_relation_transition
        (conditioned_fri_relation_bounded
          (ro_checked_staged_transcript_hash_query_budget_for budgets)
          conditioned_composition_fri_bad_challenge_relation))
      adversary_initial_state
    \<le> ro_checked_staged_conditioned_composition_challenge_error budgets"
  unfolding ro_checked_staged_conditioned_composition_challenge_error_def Let_def
  by (rule order_trans[OF
      wp_ro_absorb_checked_staged_security_builder_relation_transition_le
      wp_ro_checked_staged_transcript_with_query_witnesses_conditioned_composition_fri_relation[OF wf controlled]])

lemma
  wp_ro_absorb_checked_staged_security_builder_residual_query_transition_bound:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
  shows
    "wp_event
      (ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses
        A)
      (ro_absorb_checked_staged_security_builder_relation_transition
        (conditioned_fri_relation_bounded
          (ro_checked_staged_transcript_hash_query_budget_for budgets)
          ro_conditioned_augmented_absorbed_query_relation))
      adversary_initial_state
    \<le> ro_checked_staged_conditioned_residual_query_error budgets"
  unfolding ro_checked_staged_conditioned_residual_query_error_def Let_def
  by (rule order_trans[OF
      wp_ro_absorb_checked_staged_security_builder_relation_transition_le
      wp_ro_checked_staged_transcript_with_query_witnesses_conditioned_augmented_query_relation[OF wf controlled]])

lemma
  wp_ro_absorb_checked_staged_security_builder_composition_padding_transition_bound:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
  shows
    "wp_event
      (ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses
        A)
      (ro_absorb_checked_staged_security_builder_relation_transition
        (conditioned_fri_relation_bounded
          (ro_checked_staged_transcript_hash_query_budget_for budgets)
          trace_composition_padding_absorbed_query_relation))
      adversary_initial_state
    \<le> ro_checked_staged_conditioned_composition_padding_error budgets"
  unfolding ro_checked_staged_conditioned_composition_padding_error_def Let_def
  by (rule order_trans[OF
      wp_ro_absorb_checked_staged_security_builder_relation_transition_le
      wp_ro_checked_staged_transcript_with_query_witnesses_trace_composition_padding_relation[OF wf controlled]])

end

end
