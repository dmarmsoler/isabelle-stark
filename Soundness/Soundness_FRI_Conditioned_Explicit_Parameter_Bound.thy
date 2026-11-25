(*  Title:      Soundness_FRI_Conditioned_Explicit_Parameter_Bound.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_Conditioned_Explicit_Parameter_Bound
  imports
  "Stark.Soundness_FRI_RO_Actual_Query_Trace_Composition_Alpha_Pivot_Security_Bound" "Stark.Soundness_FRI_RO_Actual_Query_Trace_Composition_Alpha_Pivot_Parameter_Bound" "Stark.Soundness_FRI_Conditioned_Explicit_Security_Classification"
begin

context soundness
begin

definition ro_checked_staged_conditioned_initial_target_error
  :: "staged_budgets \<Rightarrow> real"
where
  "ro_checked_staged_conditioned_initial_target_error budgets =
    real (ro_checked_staged_transcript_hash_query_budget_for budgets) /
      real size"

definition ro_absorb_checked_staged_conditioned_explicit_nonempty_parameter_error
  :: "staged_budgets \<Rightarrow> real"
where
  "ro_absorb_checked_staged_conditioned_explicit_nonempty_parameter_error
      budgets =
    hash_collision_budget_value 0
      (ro_absorb_checked_staged_security_hash_query_budget_for budgets) +
    ro_checked_staged_trace_composition_good_actual_query_error budgets +
    ro_absorb_checked_staged_first_root_prefix_merkle_target_error budgets +
    ro_absorb_checked_staged_trace_composition_prefix_target_error budgets +
    ro_absorb_checked_staged_fri_builder_merkle_target_error budgets +
    ro_checked_staged_conditioned_initial_target_error budgets +
    ro_checked_staged_conditioned_joint_sampled_error budgets +
    ro_checked_staged_first_root_alpha_pivot_error budgets"

lemma
  wp_ro_absorb_checked_staged_security_acceptance_conditioned_explicit_nonempty_parameter_bound:
  assumes false_statement: "\<not> exists_valid_trace"
    and wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
    and nonempty: "0 < ceil_log clength"
  shows
    "wp_event
        (ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses
          A)
        accepted adversary_initial_state
      \<le> ro_absorb_checked_staged_conditioned_explicit_nonempty_parameter_error
          budgets"
proof -
  let ?M =
    "ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses
      A"
  let ?Collision = "final_hash_collision_event"
  let ?Query =
    "ro_absorb_checked_staged_security_query_head_dependent_actual_query_index_list_hit
      ro_actual_query_trace_composition_good_query_lists"
  let ?TraceTarget =
    "ro_absorb_checked_staged_security_with_first_root_prefix_merkle_target_hit"
  let ?CompositionTarget =
    "ro_absorb_checked_staged_security_with_first_root_clean_composition_prefix_target_hit"
  let ?BuilderTarget =
    "ro_absorb_checked_staged_security_clean_builder_merkle_target_hit"
  let ?Initial =
    "ro_absorb_checked_staged_security_builder_initial_target_hit"
  let ?TraceChallenge =
    "ro_absorb_checked_staged_security_builder_relation_transition
      (conditioned_fri_relation_bounded
        (ro_checked_staged_transcript_hash_query_budget_for budgets)
        conditioned_trace_fri_bad_challenge_relation)"
  let ?CompositionChallenge =
    "ro_absorb_checked_staged_security_builder_relation_transition
      (conditioned_fri_relation_bounded
        (ro_checked_staged_transcript_hash_query_budget_for budgets)
        conditioned_composition_fri_bad_challenge_relation)"
  let ?Residual =
    "ro_absorb_checked_staged_security_builder_relation_transition
      (conditioned_fri_relation_bounded
        (ro_checked_staged_transcript_hash_query_budget_for budgets)
        ro_conditioned_augmented_absorbed_query_relation)"
  let ?Padding =
    "ro_absorb_checked_staged_security_builder_relation_transition
      (conditioned_fri_relation_bounded
        (ro_checked_staged_transcript_hash_query_budget_for budgets)
        trace_composition_padding_absorbed_query_relation)"
  let ?Alpha =
    "ro_absorb_checked_staged_security_with_first_root_trace_composition_all_queries_consistent"

  have classified:
      "wp_event ?M accepted adversary_initial_state \<le>
        wp_event ?M
          (ro_absorb_checked_staged_conditioned_explicit_obstruction_union
            budgets)
          adversary_initial_state"
    by (rule
      wp_ro_absorb_checked_staged_security_acceptance_le_conditioned_explicit_obstruction_union[
        OF wf controlled nonempty])

  have collision:
      "wp_event ?M ?Collision adversary_initial_state \<le>
        hash_collision_budget_value 0
          (ro_absorb_checked_staged_security_hash_query_budget_for budgets)"
    by (rule
      wp_ro_absorb_checked_staged_security_with_first_root_final_hash_collision_bound[
        OF wf controlled nonempty])
  have query:
      "wp_event ?M ?Query adversary_initial_state \<le>
        ro_checked_staged_trace_composition_good_actual_query_error budgets"
    using active_route_ro_absorb_trace_composition_good_actual_query_bound[
      OF wf controlled nonempty]
    unfolding
      active_route_ro_absorb_trace_composition_good_actual_query_error_for_def
    .
  have trace_target:
      "wp_event ?M ?TraceTarget adversary_initial_state \<le>
        ro_absorb_checked_staged_first_root_prefix_merkle_target_error budgets"
    by (rule
      wp_ro_absorb_checked_staged_security_with_first_root_prefix_merkle_target_hit_bound[
        OF nonempty wf controlled])
  have composition_target:
      "wp_event ?M ?CompositionTarget adversary_initial_state \<le>
        ro_absorb_checked_staged_trace_composition_prefix_target_error budgets"
    by (rule
      wp_ro_absorb_checked_staged_security_with_first_root_clean_composition_prefix_target_hit_bound[
        OF nonempty wf controlled])
  have builder_target:
      "wp_event ?M ?BuilderTarget adversary_initial_state \<le>
        ro_absorb_checked_staged_fri_builder_merkle_target_error budgets"
    by (rule
      wp_ro_absorb_checked_staged_security_clean_builder_merkle_target_hit_bound[
        OF wf controlled])
  have initial:
      "wp_event ?M ?Initial adversary_initial_state \<le>
        ro_checked_staged_conditioned_initial_target_error budgets"
    unfolding ro_checked_staged_conditioned_initial_target_error_def
    by (rule
      wp_ro_absorb_checked_staged_security_builder_initial_target_hit_bound[
        OF wf controlled])
  have trace_challenge:
      "wp_event ?M ?TraceChallenge adversary_initial_state \<le>
        ro_checked_staged_conditioned_trace_challenge_error budgets"
    by (rule
      wp_ro_absorb_checked_staged_security_builder_trace_challenge_transition_bound[
        OF wf controlled])
  have composition_challenge:
      "wp_event ?M ?CompositionChallenge adversary_initial_state \<le>
        ro_checked_staged_conditioned_composition_challenge_error budgets"
    by (rule
      wp_ro_absorb_checked_staged_security_builder_composition_challenge_transition_bound[
        OF wf controlled])
  have residual:
      "wp_event ?M ?Residual adversary_initial_state \<le>
        ro_checked_staged_conditioned_residual_query_error budgets"
    by (rule
      wp_ro_absorb_checked_staged_security_builder_residual_query_transition_bound[
        OF wf controlled])
  have padding:
      "wp_event ?M ?Padding adversary_initial_state \<le>
        ro_checked_staged_conditioned_composition_padding_error budgets"
    by (rule
      wp_ro_absorb_checked_staged_security_builder_composition_padding_transition_bound[
        OF wf controlled])
  have alpha:
      "wp_event ?M ?Alpha adversary_initial_state \<le>
        ro_checked_staged_first_root_alpha_pivot_error budgets"
    by (rule
      wp_ro_absorb_checked_staged_security_with_first_root_trace_composition_all_queries_consistent_bound[
        OF false_statement wf controlled nonempty])

  let ?ledger =
    "[(?Collision, hash_collision_budget_value 0
        (ro_absorb_checked_staged_security_hash_query_budget_for budgets)),
      (?Query, ro_checked_staged_trace_composition_good_actual_query_error budgets),
      (?TraceTarget, ro_absorb_checked_staged_first_root_prefix_merkle_target_error budgets),
      (?CompositionTarget, ro_absorb_checked_staged_trace_composition_prefix_target_error budgets),
      (?BuilderTarget, ro_absorb_checked_staged_fri_builder_merkle_target_error budgets),
      (?Initial, ro_checked_staged_conditioned_initial_target_error budgets),
      (?TraceChallenge, ro_checked_staged_conditioned_trace_challenge_error budgets),
      (?CompositionChallenge, ro_checked_staged_conditioned_composition_challenge_error budgets),
      (?Residual, ro_checked_staged_conditioned_residual_query_error budgets),
      (?Padding, ro_checked_staged_conditioned_composition_padding_error budgets),
      (?Alpha, ro_checked_staged_first_root_alpha_pivot_error budgets)]"

  have cover: "\<And>out. out \<in> set_pmf (?M adversary_initial_state) \<Longrightarrow>
      ro_absorb_checked_staged_conditioned_explicit_obstruction_union budgets out
      \<Longrightarrow>
      \<exists>(E,c) \<in> set ?ledger. E out"
    unfolding ro_absorb_checked_staged_conditioned_explicit_obstruction_union_def by auto
  have bounds: "\<And>E c. (E,c) \<in> set ?ledger \<Longrightarrow>
      wp_event ?M E adversary_initial_state \<le> c"
    using collision query trace_target composition_target builder_target initial trace_challenge composition_challenge residual padding alpha
    by auto
  have ledger:
      "wp_event ?M (ro_absorb_checked_staged_conditioned_explicit_obstruction_union budgets)
        adversary_initial_state \<le> ro_absorb_checked_staged_conditioned_explicit_nonempty_parameter_error budgets"
    using native_event_ledger_bound[OF cover bounds]
    by (simp add: ro_absorb_checked_staged_conditioned_explicit_nonempty_parameter_error_def
      ro_checked_staged_conditioned_joint_sampled_error_def add.assoc)
  show ?thesis
    by (rule order_trans[OF classified ledger])
qed

lemma ro_absorb_stark_soundness_conditioned_explicit_nonempty:
  assumes false_statement: "\<not> exists_valid_trace"
    and wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
    and nonempty: "0 < ceil_log clength"
  shows
    "ro_absorb_checked_staged_adversary_acceptance_probability A
      \<le> ro_absorb_checked_staged_conditioned_explicit_nonempty_parameter_error
          budgets"
proof -
  have bound:
      "wp_event
          (ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses
            A)
          accepted adversary_initial_state
        \<le> ro_absorb_checked_staged_conditioned_explicit_nonempty_parameter_error
            budgets"
    by (rule
      wp_ro_absorb_checked_staged_security_acceptance_conditioned_explicit_nonempty_parameter_bound[
        OF false_statement wf controlled nonempty])
  have projection:
      "wp_event
          (ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses
            A)
          accepted adversary_initial_state
        =
        wp_event
          (ro_absorb_checked_staged_security_experiment A)
          accepted adversary_initial_state"
    by (rule
      wp_ro_absorb_checked_staged_security_with_first_root_acceptance_eq[
        OF nonempty])
  show ?thesis
    using bound projection
    unfolding ro_absorb_checked_staged_adversary_acceptance_probability_def
      accepted_def
    by simp
qed

end

end
