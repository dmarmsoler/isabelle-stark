(*  Title:      Soundness_FRI_Conditioned_Explicit_Security_Classification.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_Conditioned_Explicit_Security_Classification
  imports
  "Stark.Soundness_FRI_Conditioned_Composition_Classification"
  "Stark.Soundness_FRI_Conditioned_Security_Target_Bound" "Stark.Soundness_FRI_RO_Actual_Query_Trace_Composition_Security_Query_Bound" "Stark.Soundness_FRI_RO_Actual_Query_Trace_Composition_Obstruction_Classification" "Stark.Soundness_FRI_RO_Actual_Query_Trace_Composition_Target_Bound" "Stark.Soundness_FRI_First_Root_RO_Actual_Query_Route" "Stark.Soundness_FRI_Conditioned_Trace_Composition_Padding_Outcome_Bridge" "Stark.Soundness_FRI_Conditioned_Explicit_Security_Events"
begin

context soundness
begin

lemma
  ro_absorb_checked_staged_security_clean_conditioned_explicit_classification:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
    and nonempty: "0 < ceil_log clength"
    and accepted_out: "accepted out"
    and support:
      "out \<in>
        set_pmf
          ((ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses
              A)
            adversary_initial_state)"
    and clean: "\<not> final_hash_collision_event out"
  shows
    "ro_absorb_checked_staged_security_query_head_dependent_actual_query_index_list_hit
        ro_actual_query_trace_composition_good_query_lists out \<or>
     ro_absorb_checked_staged_security_with_first_root_prefix_merkle_target_hit
        out \<or>
     ro_absorb_checked_staged_security_with_first_root_clean_composition_prefix_target_hit
        out \<or>
     ro_absorb_checked_staged_security_clean_builder_merkle_target_hit out \<or>
     ro_absorb_checked_staged_security_builder_initial_target_hit out \<or>
     ro_absorb_checked_staged_security_builder_relation_transition
       (conditioned_fri_relation_bounded
         (ro_checked_staged_transcript_hash_query_budget_for budgets)
         conditioned_trace_fri_bad_challenge_relation) out \<or>
     ro_absorb_checked_staged_security_builder_relation_transition
       (conditioned_fri_relation_bounded
         (ro_checked_staged_transcript_hash_query_budget_for budgets)
         conditioned_composition_fri_bad_challenge_relation) out \<or>
     ro_absorb_checked_staged_security_builder_relation_transition
       (conditioned_fri_relation_bounded
         (ro_checked_staged_transcript_hash_query_budget_for budgets)
         ro_conditioned_augmented_absorbed_query_relation) out \<or>
     ro_absorb_checked_staged_security_builder_relation_transition
       (conditioned_fri_relation_bounded
         (ro_checked_staged_transcript_hash_query_budget_for budgets)
         trace_composition_padding_absorbed_query_relation) out \<or>
     ro_absorb_checked_staged_security_with_first_root_trace_composition_all_queries_consistent
       out"
proof -
  from ro_absorb_checked_staged_security_accepted_clean_outcomeE[
      OF accepted_out support clean]
  obtain prefix prefix_state data query_start raws query_states
      attacker_state result final_state where
    out_eq: "out = Some (((((prefix, prefix_state), data, query_start, raws, query_states),
        attacker_state), result), final_state)"
    and builder_out: "Some ((((prefix, prefix_state), data, query_start, raws, query_states),
        attacker_state)) \<in> set_pmf
      ((ro_checked_staged_transcript_program_with_first_root_and_query_witnesses A)
        adversary_initial_state)"
    and verifier_out: "Some (result, final_state) \<in> set_pmf
      (ro_verify_monad (verifier_state_from_adversary attacker_state
        (staged_proof_transcript data)))"
    and final_clean: "\<not> hash_map_output_collision final_state"
    by blast
  show ?thesis
  proof (cases "PState adversary_initial_state \<in> hash_map_output_values attacker_state")
    case True
    have "ro_absorb_checked_staged_security_builder_initial_target_hit out"
      by (rule ro_absorb_checked_staged_security_builder_initial_target_hitI[OF out_eq True])
    then show ?thesis by blast
  next
    case no_initial: False
    show ?thesis
    proof (cases "trace_table_low_degree
        (first_trace_fri_root_prefix_first_table prefix prefix_state)")
      case trace_low: True
      have composition_class:
        "ro_absorb_checked_staged_security_query_head_dependent_actual_query_index_list_hit
        ro_actual_query_trace_composition_good_query_lists out \<or>
     ro_absorb_checked_staged_security_with_first_root_prefix_merkle_target_hit out \<or>
     ro_absorb_checked_staged_security_with_first_root_clean_composition_prefix_target_hit out \<or>
     ro_absorb_checked_staged_security_clean_builder_merkle_target_hit out \<or>
     ro_absorb_checked_staged_security_builder_relation_transition
       (conditioned_fri_relation_bounded
         (ro_checked_staged_transcript_hash_query_budget_for budgets)
         conditioned_composition_fri_bad_challenge_relation) out \<or>
     ro_absorb_checked_staged_security_builder_relation_transition
       (conditioned_fri_relation_bounded
         (ro_checked_staged_transcript_hash_query_budget_for budgets)
         ro_conditioned_augmented_absorbed_query_relation) out \<or>
     ro_absorb_checked_staged_security_builder_relation_transition
       (conditioned_fri_relation_bounded
         (ro_checked_staged_transcript_hash_query_budget_for budgets) trace_composition_padding_absorbed_query_relation) out \<or>
     ro_absorb_checked_staged_security_with_first_root_trace_composition_all_queries_consistent out"
      proof (rule checked_builder_trace_low_composition_event_classification[
          where trace_table="first_trace_fri_root_prefix_first_table prefix prefix_state"
            and trace_targets="first_trace_fri_root_prefix_merkle_targets prefix prefix_state"
            and accepted_lists="ro_actual_query_trace_composition_accepted_query_lists prefix prefix_state data query_start",
          OF out_eq clean trace_low])
        show "hash_map_new_output_hit (first_trace_fri_root_prefix_merkle_targets prefix prefix_state) prefix_state final_state \<Longrightarrow>
          ro_absorb_checked_staged_security_with_first_root_prefix_merkle_target_hit out"
          by (simp add: out_eq ro_absorb_checked_staged_security_with_first_root_prefix_merkle_target_hit_def)
      next
        assume composition_low: "composition_table_low_degree maxDegree
          (ro_actual_query_composition_candidate data query_start)"
        show "map (\<lambda>raw. index (to_nat raw)) raws \<in> ro_actual_query_trace_composition_accepted_query_lists prefix prefix_state data query_start \<or>
          hash_map_new_output_hit (first_trace_fri_root_prefix_merkle_targets prefix prefix_state) prefix_state final_state \<or>
          hash_map_new_output_hit (ro_actual_query_composition_prefix_targets data query_start)
            query_start final_state"
          by (rule ro_absorb_checked_staged_first_root_actual_query_trace_composition_indices_or_targets[
            OF wf controlled nonempty builder_out verifier_out final_clean])
      next
        assume composition_low: "composition_table_low_degree maxDegree
          (ro_actual_query_composition_candidate data query_start)"
          and not_consistent: "\<not> all_queries_consistent (first_trace_fri_root_prefix_first_table prefix prefix_state)
            (ro_actual_query_composition_candidate data query_start) (staged_alphas data)"
          and accepted_queries: "map (\<lambda>raw. index (to_nat raw)) raws \<in> ro_actual_query_trace_composition_accepted_query_lists prefix prefix_state data query_start"
        have candidate_eq:
            "ro_actual_query_composition_candidate
                (ro_query_head_data data) query_start =
              ro_actual_query_composition_candidate data query_start"
          unfolding ro_query_head_data_def
            ro_actual_query_composition_candidate_def
          by simp
        have accepted_eq:
            "ro_actual_query_trace_composition_accepted_query_lists
                prefix prefix_state (ro_query_head_data data) query_start =
              ro_actual_query_trace_composition_accepted_query_lists
                prefix prefix_state data query_start"
          unfolding ro_query_head_data_def
            ro_actual_query_trace_composition_accepted_query_lists_def
            ro_actual_query_trace_composition_accepted_indices_def
            ro_actual_query_composition_candidate_def
          by simp
        have alphas_eq:
            "staged_alphas (ro_query_head_data data) = staged_alphas data"
          unfolding ro_query_head_data_def by simp
        have good_member:
            "map (\<lambda>raw. index (to_nat raw)) raws \<in>
              ro_actual_query_trace_composition_good_query_lists
                prefix prefix_state (ro_query_head_data data) query_start"
          using trace_low composition_low not_consistent accepted_queries
          unfolding ro_actual_query_trace_composition_good_query_lists_def
          by (simp add: candidate_eq accepted_eq alphas_eq)
        show "map (\<lambda>raw. index (to_nat raw)) raws \<in> ro_actual_query_trace_composition_good_query_lists
          prefix prefix_state (ro_query_head_data data) query_start"
          by (rule good_member)
      next
        assume composition_low: "composition_table_low_degree maxDegree
          (ro_actual_query_composition_candidate data query_start)"
          and all_consistent: "all_queries_consistent (first_trace_fri_root_prefix_first_table prefix prefix_state)
            (ro_actual_query_composition_candidate data query_start) (staged_alphas data)"
        show "ro_absorb_checked_staged_security_with_first_root_trace_composition_all_queries_consistent out"
          using trace_low composition_low all_consistent
          by (simp add: out_eq ro_absorb_checked_staged_security_with_first_root_trace_composition_all_queries_consistent_def)
      next
        assume padded_low: "composition_table_low_degree
          (fri_padded_degree_bound (to_nat (staged_degree data)))
          (ro_actual_query_composition_candidate data query_start)"
          and composition_bad: "\<not> composition_table_low_degree maxDegree
            (ro_actual_query_composition_candidate data query_start)"
        show
            "hash_map_new_output_hit
                (first_trace_fri_root_prefix_merkle_targets
                  prefix prefix_state)
                prefix_state final_state \<or>
             hash_map_new_output_hit
                (ro_actual_query_composition_prefix_targets data query_start)
                query_start final_state \<or>
             hash_state_relation_transition
                (conditioned_fri_relation_bounded
                  (ro_checked_staged_transcript_hash_query_budget_for budgets)
                  trace_composition_padding_absorbed_query_relation)
                (HashMap adversary_initial_state) (HashMap attacker_state)"
          by (rule
            checked_builder_trace_composition_padding_bad_imp_transition_or_targets[
              OF wf controlled nonempty builder_out verifier_out final_clean
                no_initial trace_low padded_low composition_bad])
      next
        assume padded_bad: "\<not> composition_table_low_degree
          (fri_padded_degree_bound (to_nat (staged_degree data)))
          (ro_actual_query_composition_candidate data query_start)"
        show
            "hash_map_new_output_hit
                (ro_actual_query_composition_prefix_targets data query_start)
                query_start final_state \<or>
             fri_checked_builder_merkle_target_hit
                data attacker_state final_state \<or>
             hash_state_relation_transition
                (conditioned_fri_relation_bounded
                  (ro_checked_staged_transcript_hash_query_budget_for budgets)
                  conditioned_composition_fri_bad_challenge_relation)
                (HashMap adversary_initial_state) (HashMap attacker_state) \<or>
             hash_state_relation_transition
                (conditioned_fri_relation_bounded
                  (ro_checked_staged_transcript_hash_query_budget_for budgets)
                  ro_conditioned_augmented_absorbed_query_relation)
                (HashMap adversary_initial_state) (HashMap attacker_state)"
          by (rule
            checked_builder_composition_padded_candidate_bad_imp_conditioned_transitions_or_targets[
              OF wf controlled nonempty builder_out verifier_out final_clean
                no_initial padded_bad])
      qed
      then show ?thesis by blast
    next
      case trace_bad: False
      have split:
          "hash_map_new_output_hit
              (first_trace_fri_root_prefix_merkle_targets prefix prefix_state)
              prefix_state final_state \<or>
           fri_checked_builder_merkle_target_hit
              data attacker_state final_state \<or>
           hash_state_relation_transition
              (conditioned_fri_relation_bounded
                (ro_checked_staged_transcript_hash_query_budget_for budgets)
                conditioned_trace_fri_bad_challenge_relation)
              (HashMap adversary_initial_state) (HashMap attacker_state) \<or>
           hash_state_relation_transition
              (conditioned_fri_relation_bounded
                (ro_checked_staged_transcript_hash_query_budget_for budgets)
                ro_conditioned_augmented_absorbed_query_relation)
              (HashMap adversary_initial_state) (HashMap attacker_state)"
        by (rule
          checked_builder_trace_candidate_bad_imp_conditioned_transitions_or_targets[
            OF wf controlled nonempty builder_out verifier_out final_clean
              no_initial trace_bad])
      then show ?thesis
        using clean
        by (auto simp: out_eq final_hash_collision_event_def
          ro_absorb_checked_staged_security_with_first_root_prefix_merkle_target_hit_def
          ro_absorb_checked_staged_security_clean_builder_merkle_target_hit_def
          ro_absorb_checked_staged_security_builder_relation_transition_def
          ro_absorb_checked_staged_security_builder_head_event_def
          hash_state_relation_transition_event_def)
    qed
  qed
qed

definition
  ro_absorb_checked_staged_conditioned_explicit_obstruction_union
where
  "ro_absorb_checked_staged_conditioned_explicit_obstruction_union budgets out \<longleftrightarrow>
    final_hash_collision_event out \<or>
    ro_absorb_checked_staged_security_query_head_dependent_actual_query_index_list_hit
      ro_actual_query_trace_composition_good_query_lists out \<or>
    ro_absorb_checked_staged_security_with_first_root_prefix_merkle_target_hit
      out \<or>
    ro_absorb_checked_staged_security_with_first_root_clean_composition_prefix_target_hit
      out \<or>
    ro_absorb_checked_staged_security_clean_builder_merkle_target_hit out \<or>
    ro_absorb_checked_staged_security_builder_initial_target_hit out \<or>
    ro_absorb_checked_staged_security_builder_relation_transition
      (conditioned_fri_relation_bounded
        (ro_checked_staged_transcript_hash_query_budget_for budgets)
        conditioned_trace_fri_bad_challenge_relation) out \<or>
    ro_absorb_checked_staged_security_builder_relation_transition
      (conditioned_fri_relation_bounded
        (ro_checked_staged_transcript_hash_query_budget_for budgets)
        conditioned_composition_fri_bad_challenge_relation) out \<or>
    ro_absorb_checked_staged_security_builder_relation_transition
      (conditioned_fri_relation_bounded
        (ro_checked_staged_transcript_hash_query_budget_for budgets)
        ro_conditioned_augmented_absorbed_query_relation) out \<or>
    ro_absorb_checked_staged_security_builder_relation_transition
      (conditioned_fri_relation_bounded
        (ro_checked_staged_transcript_hash_query_budget_for budgets)
        trace_composition_padding_absorbed_query_relation) out \<or>
    ro_absorb_checked_staged_security_with_first_root_trace_composition_all_queries_consistent
      out"

lemma
  wp_ro_absorb_checked_staged_security_acceptance_le_conditioned_explicit_obstruction_union:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
    and nonempty: "0 < ceil_log clength"
  shows
    "wp_event
        (ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses
          A)
        accepted adversary_initial_state
      \<le>
      wp_event
        (ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses
          A)
        (ro_absorb_checked_staged_conditioned_explicit_obstruction_union budgets)
        adversary_initial_state"
proof (rule wp_event_mono_on_support)
  fix out
  assume support:
      "out \<in>
        set_pmf
          ((ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses
              A)
            adversary_initial_state)"
    and accepted_out: "accepted out"
  show
      "ro_absorb_checked_staged_conditioned_explicit_obstruction_union
        budgets out"
  proof (cases "final_hash_collision_event out")
    case True
    then show ?thesis
      unfolding
        ro_absorb_checked_staged_conditioned_explicit_obstruction_union_def
      by simp
  next
    case False
    from
      ro_absorb_checked_staged_security_clean_conditioned_explicit_classification[
        OF wf controlled nonempty accepted_out support False]
    show ?thesis
      unfolding
        ro_absorb_checked_staged_conditioned_explicit_obstruction_union_def
      by blast
  qed
qed

end

end
