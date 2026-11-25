(*  Title:      Soundness_FRI_Conditioned_Composition_Outcome_Bridge.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_Conditioned_Composition_Outcome_Bridge
  imports
  "Stark.Soundness_FRI_Conditioned_Execution_Evidence" "Stark.Soundness_FRI_Conditioned_Composition_Padding_Relation"
  "Stark.Soundness_FRI_Initial_Table_Transport"
begin

context soundness
begin

lemma composition_padding_absorbed_query_relation_prefix_activeI:
  assumes clean: "\<not> hash_map_output_collision attacker_state"
    and no_initial: "PState adversary_initial_state \<notin> hash_map_output_values attacker_state"
    and prefix_ext: "prefix_state \<le> attacker_state"
    and query_start_ext: "query_start \<le> attacker_state"
    and no_original_merkle:
      "\<not> hash_map_new_output_hit
        (merkle_prefix_path_targets {staged_trace_root data} prefix_state)
        prefix_state attacker_state"
    and no_composition_merkle:
      "\<not> hash_map_new_output_hit
        (ro_actual_query_composition_prefix_targets data query_start)
        query_start attacker_state"
    and header_chain:
      "ro_absorb_lookup_chain attacker_state (PState adversary_initial_state)
        (verifier_header_messages (staged_trace_root data)
          (staged_trace_fri_roots data) (staged_trace_final data)
          (staged_alphas data) (staged_degree data)
          (staged_composition_fri_roots data)
          (staged_composition_final data)) (PState query_start)"
    and query_chain:
      "ro_absorb_lookup_chain attacker_state (PState query_start)
        (List.concat (take j (staged_query_chunks data)))
        (PState (query_states ! j))"
    and trace_len: "length (staged_trace_fri_roots data) = ceil_log clength"
    and alpha_len: "length (staged_alphas data) = length spec"
    and composition_len:
      "length (staged_composition_fri_roots data) =
        ceil_log (to_nat (staged_degree data) + 1)"
    and degree_bound: "to_nat (staged_degree data) \<le> maxDegree"
    and raws_len: "length raws = rounds"
    and raws_in:
      "map (\<lambda>raw. index (to_nat raw)) raws \<in>
        composition_padding_query_lists
          (conceptual_table prefix_state (staged_trace_root data)
            (scale * clength))
          (ro_actual_query_composition_candidate data query_start)
          (staged_alphas data)
          (fri_padded_degree_bound (to_nat (staged_degree data)))"
    and j_bound: "j < rounds"
    and lookup:
      "fmlookup (HashMap attacker_state)
        (QueryIndexChallenge j (PState (query_states ! j))) =
        Some (raws ! j)"
  shows
    "hash_state_relation_active composition_padding_absorbed_query_relation
      (HashMap attacker_state)
      (QueryIndexChallenge j (PState (query_states ! j))) (raws ! j)"
proof -
  let ?final = "channel_for_hash_map (HashMap attacker_state)"
  have final_map: "HashMap ?final = HashMap attacker_state"
    unfolding channel_for_hash_map_def adversary_initial_state_def by simp
  have clean_final: "\<not> hash_map_output_collision ?final"
    using clean final_map unfolding hash_map_output_collision_def by simp
  have no_initial_final:
      "PState adversary_initial_state \<notin> hash_map_output_values ?final"
    using no_initial final_map unfolding hash_map_output_values_def by simp
  have original_final:
      "conceptual_table ?final (staged_trace_root data) (scale * clength) =
       conceptual_table prefix_state (staged_trace_root data) (scale * clength)"
    by (rule conceptual_table_cong_extension_no_target[
      OF final_map prefix_ext no_original_merkle])
  have composition_final:
      "ro_actual_query_composition_candidate
          (ro_trace_composition_header_data (staged_trace_root data)
            (staged_trace_fri_roots data) (staged_trace_final data)
            (staged_alphas data) (staged_degree data)
            (staged_composition_fri_roots data)
            (staged_composition_final data)) ?final =
       ro_actual_query_composition_candidate data query_start"
    by (rule trans[OF _
          ro_actual_query_composition_candidate_stable_if_no_target[
            OF query_start_ext no_composition_merkle]])
      (rule ro_actual_query_composition_candidate_cong_tables;
        simp add: conceptual_table_cong_hash_map[OF final_map])
  have query_lists_final:
      "map (\<lambda>raw. index (to_nat raw)) raws \<in>
        ro_composition_padding_header_query_lists (HashMap attacker_state)
          (staged_trace_root data) (staged_trace_fri_roots data)
          (staged_trace_final data) (staged_alphas data)
          (staged_degree data) (staged_composition_fri_roots data)
          (staged_composition_final data)"
    unfolding ro_composition_padding_header_query_lists_def if_P[OF degree_bound]
    using raws_in original_final composition_final by simp
  have header_chain_final:
      "ro_absorb_lookup_chain ?final (PState adversary_initial_state)
        (verifier_header_messages (staged_trace_root data)
          (staged_trace_fri_roots data) (staged_trace_final data)
          (staged_alphas data) (staged_degree data)
          (staged_composition_fri_roots data)
          (staged_composition_final data)) (PState query_start)"
    by (subst ro_absorb_lookup_chain_cong_hash_map[OF final_map])
      (rule header_chain)
  have query_chain_final:
      "ro_absorb_lookup_chain ?final (PState query_start)
        (List.concat (take j (staged_query_chunks data)))
        (PState (query_states ! j))"
    by (subst ro_absorb_lookup_chain_cong_hash_map[OF final_map])
      (rule query_chain)
  show ?thesis
    by (rule composition_padding_absorbed_query_relation_activeI[
      OF clean_final no_initial_final trace_len alpha_len composition_len
        header_chain_final query_chain_final raws_len query_lists_final
        j_bound lookup])
qed

lemma hash_map_new_output_hit_extend_final:
  assumes ext: "t \<le> u"
    and hit: "hash_map_new_output_hit B s t"
  shows "hash_map_new_output_hit B s u"
proof -
  from hit obtain x y where
    none: "fmlookup (HashMap s) x = None"
    and lookup: "fmlookup (HashMap t) x = Some y"
    and y_in: "y \<in> B"
    unfolding hash_map_new_output_hit_def by blast
  have lookup_u: "fmlookup (HashMap u) x = Some y"
    by (rule hash_extension_lookup[OF lookup ext])
  show ?thesis
    unfolding hash_map_new_output_hit_def
    using none lookup_u y_in by blast
qed

lemma ro_actual_query_composition_candidate_zero_round_low_degree_any:
  assumes empty: "staged_composition_fri_roots data = []"
  shows "composition_table_low_degree d
    (ro_actual_query_composition_candidate data query_start)"
proof -
  have table:
      "replicate (scale * clength) (staged_composition_final data) =
        map (poly [:staged_composition_final data:]) eval_domain"
  proof (rule nth_equalityI)
    show "length (replicate (scale * clength)
        (staged_composition_final data)) =
      length (map (poly [:staged_composition_final data:]) eval_domain)"
      using eval_domain_length by (simp add: mult.commute)
  next
    fix i
    assume "i < length (replicate (scale * clength)
      (staged_composition_final data))"
    then show "replicate (scale * clength)
        (staged_composition_final data) ! i =
      map (poly [:staged_composition_final data:]) eval_domain ! i"
      using eval_domain_length by (simp add: mult.commute)
  qed
  show ?thesis
    unfolding ro_actual_query_composition_candidate_def empty
      composition_table_low_degree_def
    by (intro exI[of _ "[:staged_composition_final data:]"])
      (use table in simp)
qed

text \<open>One composition-FRI failure proof applies to every trace-round count.\<close>

lemma checked_builder_composition_padded_candidate_bad_imp_conditioned_transitions_or_targets_all_rounds:
  fixes final_state :: "'f protocol_channel"
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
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
proof -
  let ?roots = "staged_composition_fri_roots data"
  let ?bs = "staged_composition_fri_challenges data"
  let ?final = "staged_composition_final data"
  obtain composition_round_layers where
    degree_bound:
      "to_nat (staged_degree data) \<le> maxDegree"
    and composition_chain:
      "generic_fri_recorded_value_chain_evidence
        ?roots ?bs ?final
        (map (\<lambda>raw. index (to_nat raw)) raws)
        composition_round_layers"
    and composition_authenticated:
      "generic_fri_recorded_chunks_authenticated
        ?roots (map (\<lambda>raw. index (to_nat raw)) raws)
        composition_round_layers final_state"
    and original_out:
      "Some (data, attacker_state) \<in>
        set_pmf
          ((ro_checked_staged_transcript_program A)
            adversary_initial_state)"
    and shape:
      "length (staged_trace_fri_roots data) = ceil_log clength \<and>
       length (staged_trace_fri_challenges data) = ceil_log clength \<and>
       length (staged_alphas data) = length spec \<and>
       length (staged_composition_fri_roots data) =
         ceil_log (to_nat (staged_degree data) + 1) \<and>
       length (staged_composition_fri_challenges data) =
         ceil_log (to_nat (staged_degree data) + 1) \<and>
       ceil_log (to_nat (staged_degree data) + 1) \<le>
         ceil_log (maxDegree + 1) \<and>
       length (staged_query_chunks data) = rounds"
    and attacker_final_ext:
      "attacker_state \<le> final_state"
    and attacker_clean:
      "\<not> hash_map_output_collision attacker_state"
    and query_start_final:
      "query_start \<le> final_state"
    by (rule ro_absorb_checked_staged_actual_query_execution_evidenceE[
      OF wf controlled builder_out verifier_out final_clean])
      (rule that; simp_all)
  let ?query_idxs = "map (\<lambda>raw. index (to_nat raw)) raws"
  have roots_nonempty: "?roots \<noteq> []"
  proof
    assume empty: "?roots = []"
    have low:
        "composition_table_low_degree
          (fri_padded_degree_bound (to_nat (staged_degree data)))
          (ro_actual_query_composition_candidate data query_start)"
      by (rule ro_actual_query_composition_candidate_zero_round_low_degree_any[
        OF empty])
    show False using candidate_bad low by contradiction
  qed
  have candidate_len:
      "length (ro_actual_query_composition_candidate data query_start) =
        clength * scale"
    unfolding ro_actual_query_composition_candidate_def
      conceptual_table_def
    by (simp add: mult.commute)
  show ?thesis
  proof (cases
      "hash_map_new_output_hit
        (ro_actual_query_composition_prefix_targets data query_start)
        query_start final_state")
    case True
    then show ?thesis by simp
  next
    case no_prefix: False
    show ?thesis
    proof (cases
        "fri_checked_builder_merkle_target_hit data attacker_state final_state")
      case True
      then show ?thesis by simp
    next
      case no_builder: False
      have no_builder_target:
          "\<not> hash_map_new_output_hit
            (merkle_prefix_path_targets (set ?roots) attacker_state)
            attacker_state final_state"
        by (rule fri_mca_builder_no_family_target[OF _ no_builder])
          auto
      have query_attacker_ext: "query_start \<le> attacker_state"
        using ro_checked_staged_transcript_program_with_first_root_and_query_witnesses_outcome[
          OF wf controlled builder_out] by blast
      have actual_at_attacker:
          "ro_actual_query_composition_candidate data query_start =
            conceptual_table attacker_state (?roots ! 0)
              (length (fri_canonical_domain_at 0))"
        using fri_mca_composition_initial_table_transport[
          OF roots_nonempty query_attacker_ext attacker_final_ext
            no_prefix no_builder] by simp
      have layer0_eq:
          "fri_builder_conceptual_layers ?roots attacker_state ?final ! 0 =
            ro_actual_query_composition_candidate data query_start"
        using fri_builder_conceptual_layers_at[
          of 0 "?roots" attacker_state ?final]
          roots_nonempty actual_at_attacker
        by simp
      have conditioned_layer0:
          "fri_conditioned_layer_table 0
              (fri_builder_conceptual_layers ?roots attacker_state ?final ! 0) =
            ro_actual_query_composition_candidate data query_start"
        using layer0_eq candidate_len
        unfolding fri_conditioned_layer_table_def
          fri_canonical_domain_at_length
        by simp
      have start_not_low:
          "\<not> fri_table_low_degree_on
            (fri_padded_degree_bound (to_nat (staged_degree data)))
            (fri_canonical_domain_at 0)
            (fri_conditioned_layer_table 0
              (fri_builder_conceptual_layers ?roots attacker_state
                ?final ! 0))"
        using candidate_bad conditioned_layer0
        unfolding fri_canonical_domain_at_0
          composition_table_low_degree_iff_fri_table_low_degree_on_eval_domain
        by simp
      obtain N where eval_power: "clength * scale = 2 ^ N"
        using eval_domain_length_power by blast
      have round_count:
          "length ?bs =
            ceil_log (Suc (to_nat (staged_degree data)))"
        using shape by simp
      have rounds_le:
          "ceil_log (Suc (to_nat (staged_degree data))) \<le> N"
      proof -
        have d_suc_le: "Suc (to_nat (staged_degree data)) \<le> clength * scale"
          using degree_bound maxDegree_less_eval_domain by linarith
        show ?thesis
          by (rule ceil_log_le_power) (use d_suc_le eval_power in simp)
      qed
      have raws_len: "length raws = rounds"
        using ro_checked_staged_transcript_program_with_first_root_and_query_witnesses_outcome[
          OF wf controlled builder_out] by blast
      have query_space: "?query_idxs \<in> fri_query_index_list_space"
        unfolding fri_query_index_list_space_def query_sample_space_def
        using raws_len index_less_query_sample_space by auto
      have split:
          "(\<exists>j < length ?bs.
              ?bs ! j \<in> fri_online_bad_challenges (to_nat (staged_degree data)) j
                attacker_state (?roots ! j)) \<or>
           (\<exists>i < length ?bs.
              ?query_idxs \<in> fri_conditioned_quantitative_residual_query_lists_at
                (to_nat (staged_degree data)) ?roots ?bs ?final attacker_state i)"
        by (rule fri_builder_authenticated_chain_online_or_quantitative_query[
          OF composition_chain eval_power round_count rounds_le attacker_final_ext
            attacker_clean no_builder_target composition_authenticated start_not_low query_space])
      from split show ?thesis
      proof
        assume online:
            "\<exists>j < length ?bs.
              ?bs ! j \<in>
                fri_online_bad_challenges (to_nat (staged_degree data)) j
                  attacker_state (?roots ! j)"
        have staged_online:
            "\<exists>j < length (staged_composition_fri_roots data).
              staged_composition_fri_challenges data ! j \<in>
                fri_online_bad_challenges (to_nat (staged_degree data)) j
                  attacker_state (staged_composition_fri_roots data ! j)"
          using online composition_chain
          unfolding generic_fri_recorded_value_chain_evidence_def
          by simp
        have transition:
            "hash_state_relation_transition
              (conditioned_fri_relation_bounded
                (ro_checked_staged_transcript_hash_query_budget_for budgets)
                conditioned_composition_fri_bad_challenge_relation)
              (HashMap adversary_initial_state) (HashMap attacker_state)"
          by (rule
            checked_builder_composition_online_bad_imp_bounded_relation_transition[
              OF wf controlled builder_out attacker_clean no_initial
                degree_bound staged_online])
        then show ?thesis by simp
      next
        assume residual:
            "\<exists>i < length ?bs.
              ?query_idxs \<in> fri_conditioned_quantitative_residual_query_lists_at
                (to_nat (staged_degree data)) ?roots ?bs ?final attacker_state i"
        then obtain i where i_bound: "i < length ?bs"
          and quantitative: "?query_idxs \<in>
            fri_conditioned_quantitative_residual_query_lists_at
              (to_nat (staged_degree data)) ?roots ?bs ?final attacker_state i"
          by blast
        have canonical: "HashMap (channel_for_hash_map (HashMap attacker_state)) =
            HashMap attacker_state"
          by (simp add: channel_for_hash_map_def adversary_initial_state_def)
        have quantitative_staged:
            "?query_idxs \<in>
              fri_conditioned_quantitative_residual_query_lists_at_value
                (to_nat (staged_degree data)) ?roots (?bs ! i) ?final
                (channel_for_hash_map (HashMap attacker_state)) i"
          by (subst fri_conditioned_quantitative_residual_query_lists_at_value_cong_hash_map[OF canonical])
            (subst fri_conditioned_quantitative_residual_query_lists_at_value_eq[OF i_bound];
              rule quantitative)
        have i_bound_staged:
            "i < length (staged_composition_fri_roots data)"
          using i_bound composition_chain
          unfolding generic_fri_recorded_value_chain_evidence_def
          by simp
        have composition_challenge_evidence:
            "ro_conditioned_composition_challenge_evidence (HashMap attacker_state)
              (staged_trace_root data) (staged_trace_fri_roots data)
              (staged_trace_final data) (staged_alphas data) (staged_degree data)
              (staged_composition_fri_roots data) (staged_composition_fri_challenges data)"
          by (rule ro_checked_staged_transcript_composition_challenge_evidence[
            OF wf controlled original_out])
        have combined:
            "?query_idxs \<in>
              ro_conditioned_combined_residual_query_lists
                (HashMap attacker_state)
                (staged_trace_root data)
                (staged_trace_fri_roots data)
                (staged_trace_final data)
                (staged_alphas data)
                (staged_degree data)
                (staged_composition_fri_roots data)
                (staged_composition_final data)"
          by (rule fri_conditioned_composition_quantitative_residual_imp_combined[
            OF composition_challenge_evidence degree_bound i_bound_staged
              quantitative_staged])
        have transition:
            "hash_state_relation_transition
              (conditioned_fri_relation_bounded
                (ro_checked_staged_transcript_hash_query_budget_for budgets)
                ro_conditioned_augmented_absorbed_query_relation)
              (HashMap adversary_initial_state) (HashMap attacker_state)"
          by (rule
            checked_builder_conditioned_residual_imp_bounded_relation_transition_all_rounds[
              OF wf controlled builder_out attacker_clean no_initial
                degree_bound combined])
        then show ?thesis by simp
      qed    qed
  qed
qed

lemma checked_builder_composition_padded_candidate_bad_imp_conditioned_transitions_or_targets:
  fixes final_state :: "'f protocol_channel"
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
    and nonempty: "0 < ceil_log clength"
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

end

end
