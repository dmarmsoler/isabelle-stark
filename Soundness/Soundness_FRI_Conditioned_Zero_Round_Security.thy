(*  Title:      Soundness_FRI_Conditioned_Zero_Round_Security.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_Conditioned_Zero_Round_Security
  imports
  "Stark.Soundness_FRI_Conditioned_Composition_Classification"
  "Stark.Soundness_FRI_Conditioned_Zero_Round_Outcome_Bridge" "Stark.Soundness_FRI_Conditioned_Security_Target_Bound" "Stark.Soundness_FRI_RO_Actual_Query_Zero_Round_Security_Classification" "Stark.Soundness_FRI_RO_Actual_Query_Trace_Composition_Target_Bound" "Stark.Soundness_FRI_Conditioned_Explicit_Security_Events"
begin

context soundness
begin

definition ro_checked_staged_conditioned_zero_round_composition_padding_error
  :: "staged_budgets \<Rightarrow> real"
where
  "ro_checked_staged_conditioned_zero_round_composition_padding_error budgets =
    (let q = ro_checked_staged_transcript_hash_query_budget_for budgets
     in real
       (q * (composition_padding_query_raw_fiber_bound + (5 * q + 2))) /
       real size)"

lemma
  wp_ro_absorb_checked_staged_security_builder_zero_round_composition_padding_transition_bound:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
  shows
    "wp_event
      (ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses
        A)
      (ro_absorb_checked_staged_security_builder_relation_transition
        (conditioned_fri_relation_bounded
          (ro_checked_staged_transcript_hash_query_budget_for budgets)
          composition_padding_absorbed_query_relation))
      adversary_initial_state
    \<le> ro_checked_staged_conditioned_zero_round_composition_padding_error budgets"
proof -
  have lift:
      "wp_event
        (ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses
          A)
        (ro_absorb_checked_staged_security_builder_relation_transition
          (conditioned_fri_relation_bounded
            (ro_checked_staged_transcript_hash_query_budget_for budgets)
            composition_padding_absorbed_query_relation))
        adversary_initial_state
      \<le>
      wp_event
        (ro_checked_staged_transcript_program_with_first_root_and_query_witnesses
          A)
        (hash_state_relation_transition_event
          (conditioned_fri_relation_bounded
            (ro_checked_staged_transcript_hash_query_budget_for budgets)
            composition_padding_absorbed_query_relation)
          (HashMap adversary_initial_state))
        adversary_initial_state"
    by (rule
      wp_ro_absorb_checked_staged_security_builder_relation_transition_le)
  have head:
      "wp_event
        (ro_checked_staged_transcript_program_with_first_root_and_query_witnesses
          A)
        (hash_state_relation_transition_event
          (conditioned_fri_relation_bounded
            (ro_checked_staged_transcript_hash_query_budget_for budgets)
            composition_padding_absorbed_query_relation)
          (HashMap adversary_initial_state))
        adversary_initial_state
      \<le> ro_checked_staged_conditioned_zero_round_composition_padding_error budgets"
    unfolding
      ro_checked_staged_conditioned_zero_round_composition_padding_error_def
      Let_def
    by (rule
      wp_ro_checked_staged_transcript_with_query_witnesses_composition_padding_relation[
        OF wf controlled])
  show ?thesis by (rule order_trans[OF lift head])
qed

lemma
  ro_absorb_checked_staged_security_clean_conditioned_explicit_zero_round_classification:
  assumes zero: "ceil_log clength = 0"
    and wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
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
        ro_actual_query_zero_round_bad_query_lists out \<or>
     ro_absorb_checked_staged_security_zero_round_prefix_merkle_target_hit out \<or>
     ro_absorb_checked_staged_security_query_head_dependent_actual_query_index_list_hit
        ro_actual_query_zero_round_trace_composition_good_query_lists_for out \<or>
     ro_absorb_checked_staged_security_with_first_root_clean_composition_prefix_target_hit
        out \<or>
     ro_absorb_checked_staged_security_clean_builder_merkle_target_hit out \<or>
     ro_absorb_checked_staged_security_builder_initial_target_hit out \<or>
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
         composition_padding_absorbed_query_relation) out \<or>
     ro_absorb_checked_staged_security_zero_round_trace_composition_all_queries_consistent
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
    have trace_class:
        "ro_absorb_checked_staged_security_query_head_dependent_actual_query_index_list_hit
            ro_actual_query_zero_round_bad_query_lists out \<or>
         ro_absorb_checked_staged_security_zero_round_prefix_merkle_target_hit out \<or>
         ro_absorb_checked_staged_security_zero_round_trace_low_degree out"
      by (rule
        ro_absorb_checked_staged_security_clean_zero_round_trace_classification[
          OF zero wf controlled accepted_out support clean])
    then consider
        (trace_bad)
          "ro_absorb_checked_staged_security_query_head_dependent_actual_query_index_list_hit
            ro_actual_query_zero_round_bad_query_lists out"
      | (trace_target)
          "ro_absorb_checked_staged_security_zero_round_prefix_merkle_target_hit out"
      | (trace_low)
          "ro_absorb_checked_staged_security_zero_round_trace_low_degree out"
      by blast
    then show ?thesis
    proof cases
      case trace_bad
      then show ?thesis by blast
    next
      case trace_target
      then show ?thesis by blast
    next
      case trace_low
      have trace_low:
          "trace_table_low_degree
            (ro_actual_query_zero_round_trace_table data prefix_state)"
        using trace_low
        unfolding out_eq
          ro_absorb_checked_staged_security_zero_round_trace_low_degree_def
        by simp
      have composition_class:
        "ro_absorb_checked_staged_security_query_head_dependent_actual_query_index_list_hit
        ro_actual_query_zero_round_trace_composition_good_query_lists_for out \<or>
     ro_absorb_checked_staged_security_zero_round_prefix_merkle_target_hit out \<or>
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
         (ro_checked_staged_transcript_hash_query_budget_for budgets) composition_padding_absorbed_query_relation) out \<or>
     ro_absorb_checked_staged_security_zero_round_trace_composition_all_queries_consistent out"
      proof (rule checked_builder_trace_low_composition_event_classification[
          where trace_table="ro_actual_query_zero_round_trace_table data prefix_state"
            and trace_targets="ro_zero_round_first_root_prefix_merkle_targets prefix prefix_state"
            and accepted_lists="ro_actual_query_zero_round_trace_composition_accepted_query_lists data prefix_state query_start",
          OF out_eq clean trace_low])
        show "hash_map_new_output_hit (ro_zero_round_first_root_prefix_merkle_targets prefix prefix_state) prefix_state final_state \<Longrightarrow>
          ro_absorb_checked_staged_security_zero_round_prefix_merkle_target_hit out"
          by (simp add: out_eq ro_absorb_checked_staged_security_zero_round_prefix_merkle_target_hit_def)
      next
        assume composition_low: "composition_table_low_degree maxDegree
          (ro_actual_query_composition_candidate data query_start)"
        have consistent_or_targets:
          "(\<forall>j < length raws. query_consistent_at
             (ro_actual_query_zero_round_trace_table data prefix_state)
             (ro_actual_query_composition_candidate data query_start)
             (staged_alphas data) (index (to_nat (raws ! j)))) \<or>
           hash_map_new_output_hit (ro_zero_round_first_root_prefix_merkle_targets prefix prefix_state) prefix_state final_state \<or>
           hash_map_new_output_hit (ro_actual_query_composition_prefix_targets data query_start)
             query_start final_state"
          by (rule ro_absorb_checked_staged_zero_round_actual_query_conceptual_consistency_or_targets[
            OF zero wf controlled builder_out verifier_out final_clean])
        from consistent_or_targets show "map (\<lambda>raw. index (to_nat raw)) raws \<in> ro_actual_query_zero_round_trace_composition_accepted_query_lists data prefix_state query_start \<or>
          hash_map_new_output_hit (ro_zero_round_first_root_prefix_merkle_targets prefix prefix_state) prefix_state final_state \<or>
          hash_map_new_output_hit (ro_actual_query_composition_prefix_targets data query_start)
            query_start final_state"
        proof
          assume sampled_consistent: "\<forall>j < length raws. query_consistent_at
            (ro_actual_query_zero_round_trace_table data prefix_state)
            (ro_actual_query_composition_candidate data query_start)
            (staged_alphas data) (index (to_nat (raws ! j)))"
          have raws_rounds: "length raws = rounds"
          proof -
            from
              ro_absorb_checked_staged_zero_round_actual_query_boundary_syncE[
                OF zero wf controlled builder_out verifier_out final_clean]
            show ?thesis by blast
          qed
          have mapped_subset:
              "set (map (\<lambda>raw. index (to_nat raw)) raws) \<subseteq>
                ro_actual_query_zero_round_trace_composition_accepted_indices
                  data prefix_state query_start"
            using sampled_consistent
            unfolding ro_actual_query_zero_round_trace_composition_accepted_indices_def
              query_agreement_indices_def
            by (auto simp: in_set_conv_nth query_sample_space_def
                intro: index_less_query_sample_space)
          have sampled_member:
              "map (\<lambda>raw. index (to_nat raw)) raws \<in>
                ro_actual_query_zero_round_trace_composition_accepted_query_lists
                  data prefix_state query_start"
            using raws_rounds mapped_subset
            unfolding
              ro_actual_query_zero_round_trace_composition_accepted_query_lists_def
              query_index_lists_over_def
            by simp
          then show ?thesis by blast
        next
          assume "hash_map_new_output_hit (ro_zero_round_first_root_prefix_merkle_targets prefix prefix_state) prefix_state final_state \<or>
            hash_map_new_output_hit (ro_actual_query_composition_prefix_targets data query_start)
              query_start final_state"
          then show ?thesis by blast
        qed
      next
        assume composition_low: "composition_table_low_degree maxDegree
          (ro_actual_query_composition_candidate data query_start)"
          and not_consistent: "\<not> all_queries_consistent (ro_actual_query_zero_round_trace_table data prefix_state)
            (ro_actual_query_composition_candidate data query_start) (staged_alphas data)"
          and accepted_queries: "map (\<lambda>raw. index (to_nat raw)) raws \<in> ro_actual_query_zero_round_trace_composition_accepted_query_lists data prefix_state query_start"
        have good_member: "map (\<lambda>raw. index (to_nat raw)) raws \<in>
          ro_actual_query_zero_round_trace_composition_good_query_lists data prefix_state query_start"
          using trace_low composition_low not_consistent accepted_queries
          unfolding ro_actual_query_zero_round_trace_composition_good_query_lists_def by simp
        have good_eq:
            "ro_actual_query_zero_round_trace_composition_good_query_lists_for
                prefix prefix_state (ro_query_head_data data) query_start =
              ro_actual_query_zero_round_trace_composition_good_query_lists
                data prefix_state query_start"
          unfolding
            ro_actual_query_zero_round_trace_composition_good_query_lists_for_def
            ro_actual_query_zero_round_trace_composition_good_query_lists_def
            ro_actual_query_zero_round_trace_composition_accepted_query_lists_def
            ro_actual_query_zero_round_trace_composition_accepted_indices_def
            ro_actual_query_zero_round_trace_table_def ro_actual_query_composition_candidate_def
            ro_query_head_data_def
          by auto
        show "map (\<lambda>raw. index (to_nat raw)) raws \<in> ro_actual_query_zero_round_trace_composition_good_query_lists_for
          prefix prefix_state (ro_query_head_data data) query_start"
          using good_member good_eq by simp
      next
        assume composition_low: "composition_table_low_degree maxDegree
          (ro_actual_query_composition_candidate data query_start)"
          and all_consistent: "all_queries_consistent (ro_actual_query_zero_round_trace_table data prefix_state)
            (ro_actual_query_composition_candidate data query_start) (staged_alphas data)"
        show "ro_absorb_checked_staged_security_zero_round_trace_composition_all_queries_consistent out"
          using trace_low composition_low all_consistent
          by (simp add: out_eq ro_absorb_checked_staged_security_zero_round_trace_composition_all_queries_consistent_def)
      next
        assume padded_low: "composition_table_low_degree
          (fri_padded_degree_bound (to_nat (staged_degree data)))
          (ro_actual_query_composition_candidate data query_start)"
          and composition_bad: "\<not> composition_table_low_degree maxDegree
            (ro_actual_query_composition_candidate data query_start)"
        have trace_low_conceptual: "trace_table_low_degree (conceptual_table prefix_state
          (staged_trace_root data) (scale * clength))"
          using trace_low unfolding ro_actual_query_zero_round_trace_table_def .
        show
            "hash_map_new_output_hit
                (ro_zero_round_first_root_prefix_merkle_targets
                  prefix prefix_state)
                prefix_state final_state \<or>
             hash_map_new_output_hit
                (ro_actual_query_composition_prefix_targets data query_start)
                query_start final_state \<or>
             hash_state_relation_transition
                (conditioned_fri_relation_bounded
                  (ro_checked_staged_transcript_hash_query_budget_for budgets)
                  composition_padding_absorbed_query_relation)
                (HashMap adversary_initial_state) (HashMap attacker_state)"
          by (rule
            checked_builder_zero_round_composition_padding_bad_imp_transition_or_targets[
              OF wf controlled zero builder_out verifier_out final_clean
                no_initial trace_low_conceptual padded_low composition_bad])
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
            checked_builder_zero_round_composition_padded_candidate_bad_imp_conditioned_transitions_or_targets[
              OF wf controlled zero builder_out verifier_out final_clean
                no_initial padded_bad])
      qed
      then show ?thesis by blast
    qed
  qed
qed

end

end
