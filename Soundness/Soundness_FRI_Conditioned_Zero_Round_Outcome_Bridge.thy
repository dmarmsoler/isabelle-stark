(*  Title:      Soundness_FRI_Conditioned_Zero_Round_Outcome_Bridge.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_Conditioned_Zero_Round_Outcome_Bridge
  imports
  "Stark.Soundness_FRI_RO_Actual_Query_Zero_Round_Composition_Classification" "Stark.Soundness_FRI_RO_Actual_Query_Zero_Round_State_Relation" "Stark.Soundness_FRI_Conditioned_Composition_Outcome_Bridge"
begin

context soundness
begin



lemma checked_builder_zero_round_composition_padded_candidate_bad_imp_conditioned_transitions_or_targets:
  fixes final_state :: "'f protocol_channel"
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
    and zero: "ceil_log clength = 0"
    and builder_out:
      "Some ((((prefix, prefix_state), data, query_start, raws, query_states),
          attacker_state)) \<in> set_pmf
        ((ro_checked_staged_transcript_program_with_first_root_and_query_witnesses A)
          adversary_initial_state)"
    and verifier_out:
      "Some (results, final_state) \<in> set_pmf
        (ro_verify_monad
          (verifier_state_from_adversary attacker_state
            (staged_proof_transcript data)))"
    and final_clean: "\<not> hash_map_output_collision final_state"
    and no_initial:
      "PState adversary_initial_state \<notin> hash_map_output_values attacker_state"
    and candidate_bad:
      "\<not> composition_table_low_degree
        (fri_padded_degree_bound (to_nat (staged_degree data)))
        (ro_actual_query_composition_candidate data query_start)"
  shows
    "hash_map_new_output_hit
        (ro_actual_query_composition_prefix_targets data query_start)
        query_start final_state \<or>
     fri_checked_builder_merkle_target_hit data attacker_state final_state \<or>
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
  by (rule checked_builder_composition_padded_candidate_bad_imp_conditioned_transitions_or_targets_all_rounds[
    OF wf controlled builder_out verifier_out final_clean no_initial candidate_bad])

lemma checked_builder_zero_round_composition_padding_bad_imp_transition_or_targets:
  fixes final_state :: "'f protocol_channel"
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
    and zero: "ceil_log clength = 0"
    and builder_out:
      "Some ((((prefix, prefix_state), data, query_start, raws, query_states),
          attacker_state)) \<in> set_pmf
        ((ro_checked_staged_transcript_program_with_first_root_and_query_witnesses A)
          adversary_initial_state)"
    and verifier_out:
      "Some (results, final_state) \<in> set_pmf
        (ro_verify_monad
          (verifier_state_from_adversary attacker_state
            (staged_proof_transcript data)))"
    and final_clean: "\<not> hash_map_output_collision final_state"
    and no_initial:
      "PState adversary_initial_state \<notin> hash_map_output_values attacker_state"
    and trace_low:
      "trace_table_low_degree
        (conceptual_table prefix_state (staged_trace_root data)
          (scale * clength))"
    and composition_padded_low:
      "composition_table_low_degree
        (fri_padded_degree_bound (to_nat (staged_degree data)))
        (ro_actual_query_composition_candidate data query_start)"
    and composition_bad:
      "\<not> composition_table_low_degree maxDegree
        (ro_actual_query_composition_candidate data query_start)"
  shows
    "hash_map_new_output_hit
        (ro_zero_round_first_root_prefix_merkle_targets prefix prefix_state)
        prefix_state final_state \<or>
     hash_map_new_output_hit
        (ro_actual_query_composition_prefix_targets data query_start)
        query_start final_state \<or>
     hash_state_relation_transition
        (conditioned_fri_relation_bounded
          (ro_checked_staged_transcript_hash_query_budget_for budgets)
          composition_padding_absorbed_query_relation)
        (HashMap adversary_initial_state) (HashMap attacker_state)"
proof -
  from ro_absorb_checked_staged_zero_round_actual_query_conceptual_consistency_or_targets[
      OF zero wf controlled builder_out verifier_out final_clean]
  have consistency_or_targets:
      "(\<forall>j < length raws.
        query_consistent_at
          (conceptual_table prefix_state (staged_trace_root data)
            (scale * clength))
          (ro_actual_query_composition_candidate data query_start)
          (staged_alphas data) (index (to_nat (raws ! j)))) \<or>
       hash_map_new_output_hit
        (ro_zero_round_first_root_prefix_merkle_targets prefix prefix_state)
        prefix_state final_state \<or>
       hash_map_new_output_hit
        (ro_actual_query_composition_prefix_targets data query_start)
        query_start final_state"
    unfolding ro_actual_query_zero_round_trace_table_def
    by blast
  then show ?thesis
  proof
    assume consistent:
      "\<forall>j < length raws.
        query_consistent_at
          (conceptual_table prefix_state (staged_trace_root data)
            (scale * clength))
          (ro_actual_query_composition_candidate data query_start)
          (staged_alphas data) (index (to_nat (raws ! j)))"
    have attacker_final_ext: "attacker_state \<le> final_state"
      and attacker_clean: "\<not> hash_map_output_collision attacker_state"
      and shape:
        "length (staged_trace_fri_roots data) = ceil_log clength \<and>
         length (staged_alphas data) = length spec \<and>
         length (staged_composition_fri_roots data) =
           ceil_log (to_nat (staged_degree data) + 1) \<and>
         length (staged_query_chunks data) = rounds"
      and degree_bound: "to_nat (staged_degree data) \<le> maxDegree"
      using ro_absorb_checked_staged_actual_query_execution_evidenceE[
        OF wf controlled builder_out verifier_out final_clean]
      by blast+
    have outcome_props:
        "length raws = rounds \<and> query_start \<le> attacker_state \<and>
         (\<forall>j < rounds.
           fmlookup (HashMap attacker_state)
             (QueryIndexChallenge (PQueryCounter (query_states ! j))
               (PState (query_states ! j))) = Some (raws ! j))"
      using ro_checked_staged_transcript_program_with_first_root_and_query_witnesses_outcome[
        OF wf controlled builder_out] by blast
    have witness_props:
        "length raws = rounds \<and>
         PQueryCounter attacker_state = PQueryCounter query_start + rounds \<and>
         (\<forall>j < rounds.
           PQueryCounter (query_states ! j) =
             PQueryCounter query_start + j \<and>
           fmlookup (HashMap attacker_state)
             (QueryIndexChallenge (PQueryCounter (query_states ! j))
               (PState (query_states ! j))) = Some (raws ! j))"
      using ro_checked_staged_transcript_program_with_query_witnesses_outcome[
        OF wf controlled
          ro_checked_staged_transcript_program_with_first_root_witnesses_projection_outcome_all_rounds[
            OF builder_out]]
      by blast
    have good_fields:
        "prefix_state \<le> attacker_state \<and> PQueryCounter query_start = 0"
      using ro_checked_staged_transcript_program_with_first_root_zero_fields[
        OF zero wf controlled builder_out]
      by (meson hash_ext_trans)
    have rounds_pos: "0 < rounds" by (rule rounds_positive)
    have chains:
        "prefix =
          (staged_trace_root data, [], staged_trace_root data) \<and>
         ro_absorb_lookup_chain attacker_state (PState adversary_initial_state)
           (verifier_header_messages (staged_trace_root data)
             (staged_trace_fri_roots data) (staged_trace_final data)
             (staged_alphas data) (staged_degree data)
             (staged_composition_fri_roots data)
             (staged_composition_final data))
           (PState query_start) \<and>
         ro_absorb_lookup_chain attacker_state (PState query_start)
           (List.concat (take 0 (staged_query_chunks data)))
           (PState (query_states ! 0))"
      using ro_checked_staged_transcript_zero_round_header_query_prefix_chain[
        OF zero wf controlled builder_out attacker_clean rounds_pos]
      by blast
    show ?thesis
    proof (cases
        "hash_map_new_output_hit
          (ro_zero_round_first_root_prefix_merkle_targets prefix prefix_state)
          prefix_state final_state")
      case True
      then show ?thesis by simp
    next
      case no_trace: False
      show ?thesis
      proof (cases
          "hash_map_new_output_hit
            (ro_actual_query_composition_prefix_targets data query_start)
            query_start final_state")
        case True
        then show ?thesis by simp
      next
        case no_composition: False
        have prefix_clean: "\<not> hash_map_output_collision prefix_state"
          using hash_map_output_collision_mono[
            OF _ good_fields[THEN conjunct1]] attacker_clean by blast
        have no_original_final:
            "\<not> hash_map_new_output_hit
              (merkle_prefix_path_targets {staged_trace_root data} prefix_state)
              prefix_state final_state"
          using no_trace chains prefix_clean
          unfolding ro_zero_round_first_root_prefix_merkle_targets_def by simp
        have no_original_attacker:
            "\<not> hash_map_new_output_hit
              (merkle_prefix_path_targets {staged_trace_root data} prefix_state)
              prefix_state attacker_state"
          using no_original_final
            hash_map_new_output_hit_extend_final[OF attacker_final_ext]
          by blast
        have no_composition_attacker:
            "\<not> hash_map_new_output_hit
              (ro_actual_query_composition_prefix_targets data query_start)
              query_start attacker_state"
          using no_composition
            hash_map_new_output_hit_extend_final[OF attacker_final_ext]
          by blast
        have agreement_subset:
            "set (map (\<lambda>raw. index (to_nat raw)) raws) \<subseteq>
              query_agreement_indices
                (conceptual_table prefix_state (staged_trace_root data)
                  (scale * clength))
                (ro_actual_query_composition_candidate data query_start)
                (staged_alphas data)"
          using consistent
          unfolding query_agreement_indices_def
          by (auto simp: in_set_conv_nth query_sample_space_def
              intro: index_less_query_sample_space)
        have raws_in:
            "map (\<lambda>raw. index (to_nat raw)) raws \<in>
              composition_padding_query_lists
                (conceptual_table prefix_state (staged_trace_root data)
                  (scale * clength))
                (ro_actual_query_composition_candidate data query_start)
                (staged_alphas data)
                (fri_padded_degree_bound (to_nat (staged_degree data)))"
          unfolding composition_padding_query_lists_def
            if_P[OF conjI[OF trace_low
              conjI[OF composition_padded_low composition_bad]]]
            query_index_lists_over_def
          using outcome_props agreement_subset by simp
        have witness0:
            "PQueryCounter (query_states ! 0) =
               PQueryCounter query_start + 0 \<and>
             fmlookup (HashMap attacker_state)
               (QueryIndexChallenge (PQueryCounter (query_states ! 0))
                 (PState (query_states ! 0))) = Some (raws ! 0)"
          using witness_props rounds_pos by blast
        have counter0: "PQueryCounter (query_states ! 0) = 0"
          using witness0 good_fields by simp
        have lookup0:
            "fmlookup (HashMap attacker_state)
              (QueryIndexChallenge 0 (PState (query_states ! 0))) =
              Some (raws ! 0)"
          using witness0 counter0 by simp        have active:
            "hash_state_relation_active
              composition_padding_absorbed_query_relation
              (HashMap attacker_state)
              (QueryIndexChallenge 0 (PState (query_states ! 0)))
              (raws ! 0)"
          by (rule composition_padding_absorbed_query_relation_prefix_activeI[
            OF attacker_clean no_initial good_fields[THEN conjunct1]
              outcome_props[THEN conjunct2, THEN conjunct1] no_original_attacker
              no_composition_attacker])
            (use chains shape degree_bound outcome_props raws_in rounds_pos
              lookup0 in simp_all)
        have domain:
            "card (fmdom' (HashMap attacker_state)) \<le>
              ro_checked_staged_transcript_hash_query_budget_for budgets"
          by (rule
            ro_checked_staged_transcript_program_with_first_root_map_domain_bound_all_rounds[
              OF wf controlled builder_out attacker_clean])
        have transition:
            "hash_state_relation_transition
              (conditioned_fri_relation_bounded
                (ro_checked_staged_transcript_hash_query_budget_for budgets)
                composition_padding_absorbed_query_relation)
              (HashMap adversary_initial_state) (HashMap attacker_state)"
          by (rule conditioned_relation_active_imp_bounded_initial_transition[
            OF _ domain])
            (use active in blast)
        then show ?thesis by simp
      qed
    qed
  next
    assume targets:
      "hash_map_new_output_hit
        (ro_zero_round_first_root_prefix_merkle_targets prefix prefix_state)
        prefix_state final_state \<or>
       hash_map_new_output_hit
        (ro_actual_query_composition_prefix_targets data query_start)
        query_start final_state"
    then show ?thesis by blast
  qed
qed

end

end
