(*  Title:      Soundness_FRI_Conditioned_Prequery_Outcome_Bridge.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_Conditioned_Prequery_Outcome_Bridge
  imports
  "Stark.Soundness_FRI_Conditioned_Challenge_Outcome_Bridge" "Stark.Soundness_FRI_Conditioned_Security_Bridge" "Stark.Soundness_FRI_Conditioned_Quantitative_Split" "Stark.Soundness_Staged_Query_Prefix" "Stark.Soundness_FRI_RO_Actual_Query_Trace_Composition_Prequery_Closed_Bound" "Stark.Soundness_FRI_Conditioned_Prequery_Dual_Relation"
  "Stark.Soundness_FRI_RO_Actual_Query_Zero_Round_Composition_Classification"
  "Stark.Soundness_FRI_Initial_Table_Transport"
begin

context soundness
begin

lemma ro_conditioned_residual_absorbed_query_relation_activeI:
  assumes clean:
      "\<not> hash_map_output_collision (channel_for_hash_map M)"
    and no_initial:
      "PState adversary_initial_state \<notin>
        hash_map_output_values (channel_for_hash_map M)"
    and trace_len: "length trace_roots = ceil_log clength"
    and alpha_len: "length as = length spec"
    and composition_len:
      "length composition_roots = ceil_log (Suc (to_nat dg))"
    and degree_bound: "to_nat dg \<le> maxDegree"
    and header_chain:
      "ro_absorb_lookup_chain (channel_for_hash_map M)
        (PState adversary_initial_state)
        (verifier_header_messages fr trace_roots trace_final as dg
          composition_roots composition_final)
        query_start"
    and query_chain:
      "ro_absorb_lookup_chain (channel_for_hash_map M) query_start
        (List.concat (take j query_chunks)) final"
    and raws_len: "length raws = rounds"
    and raws_in:
      "map (\<lambda>raw. index (to_nat raw)) raws \<in>
        ro_conditioned_combined_residual_query_lists M
          fr trace_roots trace_final as dg composition_roots
          composition_final"
    and j_bound: "j < rounds"
    and lookup:
      "fmlookup M (QueryIndexChallenge j final) = Some (raws ! j)"
  shows
    "hash_state_relation_active
      ro_conditioned_augmented_absorbed_query_relation M
      (QueryIndexChallenge j final) (raws ! j)"
proof -
  have rel:
      "ro_conditioned_residual_absorbed_query_relation M
        (QueryIndexChallenge j final) (raws ! j)"
    unfolding ro_conditioned_residual_absorbed_query_relation_def Let_def
    using clean no_initial trace_len alpha_len composition_len degree_bound
      header_chain query_chain raws_len raws_in j_bound
    by blast
  show ?thesis
    unfolding hash_state_relation_active_def
      ro_conditioned_augmented_absorbed_query_relation_def
    using lookup rel by blast
qed

lemma fri_conditioned_trace_quantitative_residual_imp_combined:
  assumes evidence:
      "ro_conditioned_trace_challenge_evidence M fr trace_roots trace_bs"
    and i_bound: "i < length trace_roots"
    and residual:
      "query_idxs \<in>
        fri_conditioned_quantitative_residual_query_lists_at_value
          (clength - 1) trace_roots (trace_bs ! i) trace_final
          (channel_for_hash_map M) i"
  shows
    "query_idxs \<in>
      ro_conditioned_combined_residual_query_lists M
        fr trace_roots trace_final as dg composition_roots
        composition_final"
proof -
  have challenge:
      "trace_bs ! i \<in>
        ro_conditioned_trace_challenge_values_at M fr trace_roots i"
    unfolding ro_conditioned_trace_challenge_values_at_def
    using ro_conditioned_trace_challenge_evidence_imp_at[
      OF evidence i_bound] by simp
  have local:
      "query_idxs \<in>
        ro_conditioned_trace_residual_query_lists_at M fr trace_roots
          trace_final i"
    unfolding ro_conditioned_trace_residual_query_lists_at_def
      ro_conditioned_trace_residual_query_lists_at_value_def
    using challenge residual by blast
  have trace:
      "query_idxs \<in>
        ro_conditioned_trace_residual_query_lists M fr trace_roots
          trace_final"
    unfolding ro_conditioned_trace_residual_query_lists_def
    using i_bound local by blast
  show ?thesis
    unfolding ro_conditioned_combined_residual_query_lists_def
    using trace by blast
qed

lemma fri_conditioned_composition_quantitative_residual_imp_combined:
  assumes evidence:
      "ro_conditioned_composition_challenge_evidence M
        fr trace_roots trace_final as dg composition_roots composition_bs"
    and degree_bound: "to_nat dg \<le> maxDegree"
    and i_bound: "i < length composition_roots"
    and residual:
      "query_idxs \<in>
        fri_conditioned_quantitative_residual_query_lists_at_value
          (to_nat dg) composition_roots (composition_bs ! i)
          composition_final (channel_for_hash_map M) i"
  shows
    "query_idxs \<in>
      ro_conditioned_combined_residual_query_lists M
        fr trace_roots trace_final as dg composition_roots
        composition_final"
proof -
  have challenge:
      "composition_bs ! i \<in>
        ro_conditioned_composition_challenge_values_at M
          fr trace_roots trace_final as dg composition_roots i"
    unfolding ro_conditioned_composition_challenge_values_at_def
    using ro_conditioned_composition_challenge_evidence_imp_at[
      OF evidence i_bound] by simp
  have local:
      "query_idxs \<in>
        ro_conditioned_composition_residual_query_lists_at M
          fr trace_roots trace_final as dg composition_roots
          composition_final i"
    unfolding ro_conditioned_composition_residual_query_lists_at_def
      ro_conditioned_composition_residual_query_lists_at_value_def
      if_P[OF degree_bound]
    using challenge residual by blast
  have composition:
      "query_idxs \<in>
        ro_conditioned_composition_residual_query_lists M
          fr trace_roots trace_final as dg composition_roots
          composition_final"
    unfolding ro_conditioned_composition_residual_query_lists_def
    using i_bound local by blast
  show ?thesis
    unfolding ro_conditioned_combined_residual_query_lists_def
    using composition by blast
qed

lemma checked_builder_conditioned_residual_chains_imp_bounded_relation_transition:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
    and outcome:
      "Some ((((prefix, prefix_state), data, query_start, raws, query_states),
          attacker_state)) \<in>
        set_pmf
          ((ro_checked_staged_transcript_program_with_first_root_and_query_witnesses
              A)
            adversary_initial_state)"
    and clean: "\<not> hash_map_output_collision attacker_state"
    and no_initial:
      "PState adversary_initial_state \<notin>
        hash_map_output_values attacker_state"
    and degree_bound: "to_nat (staged_degree data) \<le> maxDegree"
    and residual:
      "map (\<lambda>raw. index (to_nat raw)) raws \<in>
        ro_conditioned_combined_residual_query_lists
          (HashMap attacker_state)
          (staged_trace_root data)
          (staged_trace_fri_roots data)
          (staged_trace_final data)
          (staged_alphas data)
          (staged_degree data)
          (staged_composition_fri_roots data)
          (staged_composition_final data)"
    and counter_start: "PQueryCounter query_start = 0"
    and header_chain:
      "ro_absorb_lookup_chain attacker_state
        (PState adversary_initial_state)
        (verifier_header_messages
          (staged_trace_root data) (staged_trace_fri_roots data)
          (staged_trace_final data) (staged_alphas data)
          (staged_degree data) (staged_composition_fri_roots data)
          (staged_composition_final data))
        (PState query_start)"
    and query_chain:
      "ro_absorb_lookup_chain attacker_state
        (PState query_start)
        (List.concat (take 0 (staged_query_chunks data)))
        (PState (query_states ! 0))"
  shows
    "hash_state_relation_transition
      (conditioned_fri_relation_bounded
        (ro_checked_staged_transcript_hash_query_budget_for budgets)
        ro_conditioned_augmented_absorbed_query_relation)
      (HashMap adversary_initial_state)
      (HashMap attacker_state)"
proof -
  note witnesses =
    ro_checked_staged_transcript_program_with_query_witnesses_outcome[
      OF wf controlled
        ro_checked_staged_transcript_program_with_first_root_witnesses_projection_outcome_all_rounds[
          OF outcome]]
  note shape =
    ro_checked_staged_transcript_program_outcome_shape[
      OF ro_checked_staged_transcript_program_with_first_root_projection_outcome_all_rounds[
        OF outcome]]
  have raw_len: "length raws = rounds"
    using witnesses by blast
  have lookup:
      "fmlookup (HashMap attacker_state)
        (QueryIndexChallenge 0 (PState (query_states ! 0))) =
        Some (raws ! 0)"
    using witnesses counter_start rounds_positive by auto
  have final_map:
      "HashMap (channel_for_hash_map (HashMap attacker_state)) =
        HashMap attacker_state"
    unfolding channel_for_hash_map_def adversary_initial_state_def by simp
  have clean_map:
      "\<not> hash_map_output_collision
        (channel_for_hash_map (HashMap attacker_state))"
    using clean final_map unfolding hash_map_output_collision_def by simp
  have no_initial_map:
      "PState adversary_initial_state \<notin>
        hash_map_output_values
          (channel_for_hash_map (HashMap attacker_state))"
    using no_initial final_map unfolding hash_map_output_values_def by simp
  have header_map:
      "ro_absorb_lookup_chain
        (channel_for_hash_map (HashMap attacker_state))
        (PState adversary_initial_state)
        (verifier_header_messages
          (staged_trace_root data) (staged_trace_fri_roots data)
          (staged_trace_final data) (staged_alphas data)
          (staged_degree data) (staged_composition_fri_roots data)
          (staged_composition_final data))
        (PState query_start)"
    by (subst ro_absorb_lookup_chain_cong_hash_map[OF final_map])
      (rule header_chain)
  have query_map:
      "ro_absorb_lookup_chain
        (channel_for_hash_map (HashMap attacker_state))
        (PState query_start)
        (List.concat (take 0 (staged_query_chunks data)))
        (PState (query_states ! 0))"
    by (subst ro_absorb_lookup_chain_cong_hash_map[OF final_map])
      (rule query_chain)
  have active:
      "hash_state_relation_active
        ro_conditioned_augmented_absorbed_query_relation
        (HashMap attacker_state)
        (QueryIndexChallenge 0 (PState (query_states ! 0)))
        (raws ! 0)"
    by (rule ro_conditioned_residual_absorbed_query_relation_activeI[
      OF clean_map no_initial_map])
      (use shape degree_bound header_map query_map raw_len residual
        rounds_positive lookup in simp_all)
  have domain:
      "card (fmdom' (HashMap attacker_state)) \<le>
        ro_checked_staged_transcript_hash_query_budget_for budgets"
    by (rule
      ro_checked_staged_transcript_program_with_first_root_map_domain_bound_all_rounds[
        OF wf controlled outcome clean])
  show ?thesis
    by (rule conditioned_relation_active_imp_bounded_initial_transition[
      OF _ domain])
      (use active in blast)
qed

lemma checked_builder_conditioned_residual_imp_bounded_relation_transition:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
    and nonempty: "0 < ceil_log clength"
    and outcome:
      "Some ((((prefix, prefix_state), data, query_start, raws, query_states),
          attacker_state)) \<in>
        set_pmf
          ((ro_checked_staged_transcript_program_with_first_root_and_query_witnesses
              A)
            adversary_initial_state)"
    and clean: "\<not> hash_map_output_collision attacker_state"
    and no_initial:
      "PState adversary_initial_state \<notin>
        hash_map_output_values attacker_state"
    and degree_bound: "to_nat (staged_degree data) \<le> maxDegree"
    and residual:
      "map (\<lambda>raw. index (to_nat raw)) raws \<in>
        ro_conditioned_combined_residual_query_lists
          (HashMap attacker_state)
          (staged_trace_root data)
          (staged_trace_fri_roots data)
          (staged_trace_final data)
          (staged_alphas data)
          (staged_degree data)
          (staged_composition_fri_roots data)
          (staged_composition_final data)"
  shows
    "hash_state_relation_transition
      (conditioned_fri_relation_bounded
        (ro_checked_staged_transcript_hash_query_budget_for budgets)
        ro_conditioned_augmented_absorbed_query_relation)
      (HashMap adversary_initial_state)
      (HashMap attacker_state)"
proof -
  have counter_start: "PQueryCounter query_start = 0"
    using ro_checked_staged_transcript_program_with_first_root_good_fields[
      OF wf controlled nonempty outcome] by simp
  note chains =
    ro_checked_staged_transcript_program_with_first_root_header_query_prefix_chain[
      OF wf controlled nonempty outcome clean rounds_positive]
  show ?thesis
    by (rule checked_builder_conditioned_residual_chains_imp_bounded_relation_transition[
        OF wf controlled outcome clean no_initial degree_bound residual
          counter_start];
      use chains in blast)
qed

lemma ceil_log_clength_exact:
  "ceil_log clength = k"
  if clength_eq: "clength = 2 ^ k"
proof -
  have upper: "ceil_log clength \<le> k"
    by (rule ceil_log_le_power) (simp add: clength_eq)
  have lower_power: "clength \<le> 2 ^ ceil_log clength"
    using ceil_log_Suc_power_gt_soundness[of "clength - 1"] clength_pos
    by simp
  have lower: "k \<le> ceil_log clength"
    using lower_power unfolding clength_eq by simp
  show ?thesis
    using upper lower by simp
qed

lemma fri_padded_degree_bound_clength_pred:
  "fri_padded_degree_bound (clength - 1) = clength - 1"
proof -
  obtain k where clength_eq: "clength = 2 ^ k"
    using clength_pow by blast
  have log_eq: "ceil_log clength = k"
    by (rule ceil_log_clength_exact[OF clength_eq])
  show ?thesis
    unfolding fri_padded_degree_bound_def
    using clength_pos clength_eq log_eq
    by simp
qed

lemma
  checked_builder_trace_candidate_bad_imp_conditioned_transitions_or_targets:
  fixes final_state :: "'f protocol_channel"
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
    and nonempty: "0 < ceil_log clength"
    and builder_out:
      "Some ((((prefix, prefix_state), data, query_start, raws, query_states),
          attacker_state)) \<in>
        set_pmf
          ((ro_checked_staged_transcript_program_with_first_root_and_query_witnesses
              A)
            adversary_initial_state)"
    and verifier_out:
      "Some (results, final_state) \<in>
        set_pmf
          (ro_verify_monad
            (verifier_state_from_adversary attacker_state
              (staged_proof_transcript data)))"
    and final_clean: "\<not> hash_map_output_collision final_state"
    and no_initial:
      "PState adversary_initial_state \<notin>
        hash_map_output_values attacker_state"
    and candidate_bad:
      "\<not> trace_table_low_degree
        (first_trace_fri_root_prefix_first_table prefix prefix_state)"
  shows
    "hash_map_new_output_hit
        (first_trace_fri_root_prefix_merkle_targets prefix prefix_state)
        prefix_state final_state \<or>
      fri_checked_builder_merkle_target_hit data attacker_state final_state \<or>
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
proof -
  let ?roots = "staged_trace_fri_roots data"
  let ?bs = "staged_trace_fri_challenges data"
  let ?final = "staged_trace_final data"
  obtain trace_round_layers where
    degree_bound:
      "to_nat (staged_degree data) \<le> maxDegree"
    and trace_chain:
      "generic_fri_recorded_value_chain_evidence
        (?roots) (?bs) ?final
        (map (\<lambda>raw. index (to_nat raw)) raws)
        trace_round_layers"
    and trace_authenticated:
      "generic_fri_recorded_chunks_authenticated
        (?roots) (map (\<lambda>raw. index (to_nat raw)) raws)
        trace_round_layers final_state"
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
    and prefix_final_ext:
      "prefix_state \<le> final_state"
    by (rule ro_absorb_checked_staged_actual_query_execution_evidenceE[
      OF wf controlled builder_out verifier_out final_clean])
      (rule that; simp_all)
  let ?query_idxs = "map (\<lambda>raw. index (to_nat raw)) raws"
  have roots_nonempty: "?roots \<noteq> []"
    using shape nonempty by auto
  have challenge_len:
      "length (?bs) = ceil_log clength"
    using trace_chain shape
    unfolding generic_fri_recorded_value_chain_evidence_def
    by simp
  obtain N where eval_power: "clength * scale = 2 ^ N"
    using eval_domain_length_power by blast
  have rounds_le: "ceil_log clength \<le> N"
  proof -
    have clength_le: "clength \<le> clength * scale"
      using scale_pos by simp
    show ?thesis
      by (rule ceil_log_le_power) (use clength_le eval_power in simp)
  qed

  have prefix_eq:
      "prefix =
        (staged_trace_root data, [], hd (staged_trace_fri_roots data))"
    using ro_checked_staged_transcript_program_with_first_root_header_query_prefix_chain[
      OF wf controlled nonempty builder_out attacker_clean rounds_positive]
    by blast
  have query_idxs_space:
      "map (\<lambda>raw. index (to_nat raw)) raws \<in> fri_query_index_list_space"
  proof -
    have raws_len: "length raws = rounds"
      using
        ro_checked_staged_transcript_program_with_first_root_and_query_witnesses_outcome[
          OF wf controlled builder_out]
      by blast
    show ?thesis
      unfolding fri_query_index_list_space_def query_sample_space_def
      using raws_len index_less_query_sample_space by auto
  qed

  show ?thesis
  proof (cases
      "hash_map_new_output_hit
        (first_trace_fri_root_prefix_merkle_targets prefix prefix_state)
        prefix_state final_state")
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
      have no_builder_trace_target:
          "\<not> hash_map_new_output_hit
            (merkle_prefix_path_targets (set (?roots)) attacker_state)
            attacker_state final_state"
        by (rule fri_mca_builder_no_family_target[OF _ no_builder])
          auto
      have prefix_attacker: "prefix_state \<le> attacker_state"
        using ro_checked_staged_transcript_program_with_first_root_good_fields[
          OF wf controlled nonempty builder_out] by blast
      have first_table_attacker:
          "first_trace_fri_root_prefix_first_table prefix prefix_state =
            conceptual_table attacker_state (?roots ! 0)
              (length (fri_canonical_domain_at 0))"
        using fri_mca_trace_initial_table_transport[
          OF prefix_eq roots_nonempty prefix_attacker attacker_final_ext
            attacker_clean no_prefix no_builder]  by simp
      have layer0_eq:
          "fri_builder_conceptual_layers (?roots) attacker_state ?final ! 0 =
            first_trace_fri_root_prefix_first_table prefix prefix_state"
        using fri_builder_conceptual_layers_at[
            of 0 "?roots" attacker_state ?final]
          roots_nonempty first_table_attacker
        by simp
      have candidate_len:
          "length
            (first_trace_fri_root_prefix_first_table prefix prefix_state) =
              clength * scale"
        unfolding prefix_eq first_trace_fri_root_prefix_first_table_def
          conceptual_table_def
        by (simp add: mult.commute)
      have conditioned_layer0:
          "fri_conditioned_layer_table 0
              (fri_builder_conceptual_layers (?roots) attacker_state
                ?final ! 0) =
            first_trace_fri_root_prefix_first_table prefix prefix_state"
        using layer0_eq candidate_len
        unfolding fri_conditioned_layer_table_def
          fri_canonical_domain_at_length
        by simp
      have start_not_low:
          "\<not> fri_table_low_degree_on
            (fri_padded_degree_bound (clength - 1))
            (fri_canonical_domain_at 0)
            (fri_conditioned_layer_table 0
              (fri_builder_conceptual_layers (?roots) attacker_state
                ?final ! 0))"
        using candidate_bad conditioned_layer0
        unfolding fri_padded_degree_bound_clength_pred
          fri_canonical_domain_at_0
          trace_table_low_degree_iff_fri_table_low_degree_on_eval_domain
        by simp

      have round_count:
          "length (?bs) = ceil_log (Suc (clength - 1))"
        using challenge_len clength_pos by simp
      have padded_rounds_le:
          "ceil_log (Suc (clength - 1)) \<le> N"
        using rounds_le clength_pos by simp
      have split:
          "(\<exists>j < length (?bs).
              ?bs ! j \<in> fri_online_bad_challenges (clength - 1) j
                attacker_state (?roots ! j)) \<or>
           (\<exists>i < length (?bs).
              ?query_idxs \<in> fri_conditioned_quantitative_residual_query_lists_at
                (clength - 1) (?roots) (?bs) ?final attacker_state i)"
        by (rule fri_builder_authenticated_chain_online_or_quantitative_query[
          OF trace_chain eval_power round_count padded_rounds_le
            attacker_final_ext attacker_clean no_builder_trace_target
            trace_authenticated start_not_low query_idxs_space])

      have trace_challenge_evidence:
          "ro_conditioned_trace_challenge_evidence (HashMap attacker_state)
            (staged_trace_root data) (staged_trace_fri_roots data)
            (staged_trace_fri_challenges data)"
        by (rule ro_checked_staged_transcript_trace_challenge_evidence[
          OF wf controlled original_out])

      from split show ?thesis
      proof
        assume online:
            "\<exists>j < length (?bs).
              ?bs ! j \<in>
                fri_online_bad_challenges (clength - 1) j attacker_state
                  (?roots ! j)"
        have staged_online:
            "\<exists>j < length (staged_trace_fri_roots data).
              staged_trace_fri_challenges data ! j \<in>
                fri_online_bad_challenges (clength - 1) j attacker_state
                  (staged_trace_fri_roots data ! j)"
          using online trace_chain
          unfolding generic_fri_recorded_value_chain_evidence_def
          by simp
        have transition:
            "hash_state_relation_transition
              (conditioned_fri_relation_bounded
                (ro_checked_staged_transcript_hash_query_budget_for budgets)
                conditioned_trace_fri_bad_challenge_relation)
              (HashMap adversary_initial_state) (HashMap attacker_state)"
          by (rule
            checked_builder_trace_online_bad_imp_bounded_relation_transition[
              OF wf controlled builder_out attacker_clean no_initial
                staged_online])
        then show ?thesis by simp
      next
        assume residual:
            "\<exists>i < length (?bs).
              ?query_idxs \<in> fri_conditioned_quantitative_residual_query_lists_at
                (clength - 1) (?roots) (?bs) ?final attacker_state i"
        then obtain i where i_bound: "i < length (?bs)"
          and quantitative: "?query_idxs \<in>
            fri_conditioned_quantitative_residual_query_lists_at
              (clength - 1) (?roots) (?bs) ?final attacker_state i"
          by blast
        have i_bound_staged:
            "i < length (staged_trace_fri_roots data)"
          using i_bound trace_chain
          unfolding generic_fri_recorded_value_chain_evidence_def
          by simp
        have canonical: "HashMap (channel_for_hash_map (HashMap attacker_state)) =
            HashMap attacker_state"
          by (simp add: channel_for_hash_map_def adversary_initial_state_def)
        have quantitative_staged:
            "map (\<lambda>raw. index (to_nat raw)) raws \<in>
              fri_conditioned_quantitative_residual_query_lists_at_value
                (clength - 1) (staged_trace_fri_roots data)
                (staged_trace_fri_challenges data ! i)
                (staged_trace_final data)
                (channel_for_hash_map (HashMap attacker_state)) i"
          by (subst fri_conditioned_quantitative_residual_query_lists_at_value_cong_hash_map[OF canonical])
            (subst fri_conditioned_quantitative_residual_query_lists_at_value_eq[OF i_bound];
              rule quantitative)
        have combined:
            "map (\<lambda>raw. index (to_nat raw)) raws \<in>
              ro_conditioned_combined_residual_query_lists
                (HashMap attacker_state)
                (staged_trace_root data)
                (staged_trace_fri_roots data)
                (staged_trace_final data)
                (staged_alphas data)
                (staged_degree data)
                (staged_composition_fri_roots data)
                (staged_composition_final data)"
          by (rule fri_conditioned_trace_quantitative_residual_imp_combined[
              where i = i, OF trace_challenge_evidence i_bound_staged
                quantitative_staged])
        have transition:
            "hash_state_relation_transition
              (conditioned_fri_relation_bounded
                (ro_checked_staged_transcript_hash_query_budget_for budgets)
                ro_conditioned_augmented_absorbed_query_relation)
              (HashMap adversary_initial_state) (HashMap attacker_state)"
          by (rule
            checked_builder_conditioned_residual_imp_bounded_relation_transition[
              OF wf controlled nonempty builder_out attacker_clean no_initial
                degree_bound combined])
        then show ?thesis by simp
      qed
    qed
  qed
qed

end

end
