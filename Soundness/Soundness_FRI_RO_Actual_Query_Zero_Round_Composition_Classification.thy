(*  Title:      Soundness_FRI_RO_Actual_Query_Zero_Round_Composition_Classification.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_RO_Actual_Query_Zero_Round_Composition_Classification
  imports
  "Stark.Soundness_FRI_RO_Actual_Query_Zero_Round_Query_Classification" "Stark.Soundness_FRI_RO_Actual_Query_Zero_Round_Prefix_Target_Bound"
  "Stark.Soundness_FRI_RO_Actual_Query_Chain_Conflict_Collapse"
  "Stark.Soundness_Staged_Query_Prefix"
begin

context soundness
begin

lemma ro_absorb_checked_staged_zero_round_actual_query_accepted_evidence:
  fixes final_state :: "'f protocol_channel"
  assumes zero: "ceil_log clength = 0"
    and wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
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
    and clean: "\<not> hash_map_output_collision final_state"
  obtains f_fl fl fr f_final as final trace_round_layers
      composition_round_layers where
    "fr = staged_trace_root data"
    "query_start \<le> final_state"
    "prefix_state \<le> final_state"
    "map fst f_fl = staged_trace_fri_challenges data"
    "map snd f_fl = staged_trace_fri_roots data"
    "f_final = staged_trace_final data"
    "as = staged_alphas data"
    "map fst fl = staged_composition_fri_challenges data"
    "map snd fl = staged_composition_fri_roots data"
    "final = staged_composition_final data"
    "f_fl = []"
    "to_nat (staged_degree data) \<le> maxDegree"
    "length trace_round_layers = length raws"
    "length composition_round_layers = length raws"
    "\<forall>j < length raws.
      query_round_fri_layer_transcripts
        (map (\<lambda>raw. index (to_nat raw)) raws ! j)
        (staged_trace_fri_roots data)
        (staged_composition_fri_roots data)
        (staged_query_chunks data ! j)
        (trace_round_layers ! j) (composition_round_layers ! j)"
    "\<forall>raw \<in> set raws. index (to_nat raw) < clength * scale"
    "\<forall>round_idx < length raws.
      ro_recorded_query_fri_accepted_evidence
        fr f_fl f_final as fl final (raws ! round_idx)
        (trace_round_layers ! round_idx)
        (composition_round_layers ! round_idx) final_state"
proof -
  have fields:
      "PQueryCounter query_start = 0 \<and> prefix_state \<le> attacker_state"
    using ro_checked_staged_transcript_program_with_first_root_zero_fields[
      OF zero wf controlled builder_out]
    by (meson hash_ext_trans)
  have zero_length:
      "\<And>xs :: ('f \<times> 'f) list.
        length xs = ceil_log clength \<Longrightarrow> xs = []"
    using zero by auto
  show thesis
    by (rule ro_absorb_checked_staged_actual_query_counter_zero_accepted_evidence_all_rounds[
        OF wf controlled builder_out verifier_out clean])
      (use fields that zero_length in blast)+
qed

lemma
  ro_absorb_checked_staged_zero_round_actual_query_composition_query_round_evidence:
  fixes final_state :: "'f protocol_channel"
  assumes zero: "ceil_log clength = 0"
    and wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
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
    and clean: "\<not> hash_map_output_collision final_state"
  obtains f_fl fl fr f_final as final trace_openings_at
      composition_openings_at where
    "fr = staged_trace_root data"
    "query_start \<le> final_state"
    "prefix_state \<le> final_state"
    "map fst f_fl = staged_trace_fri_challenges data"
    "map snd f_fl = staged_trace_fri_roots data"
    "f_final = staged_trace_final data"
    "as = staged_alphas data"
    "map fst fl = staged_composition_fri_challenges data"
    "map snd fl = staged_composition_fri_roots data"
    "final = staged_composition_final data"
    "f_fl = []"
    "to_nat (staged_degree data) \<le> maxDegree"
    "\<forall>j < length raws.
      ro_composition_query_round_evidence fr as fl final
        (index (to_nat (raws ! j))) (trace_openings_at j)
        (composition_openings_at j) final_state"
proof -
  from ro_absorb_checked_staged_zero_round_actual_query_accepted_evidence[
      OF zero wf controlled builder_out verifier_out clean]
  obtain f_fl fl fr f_final as final trace_round_layers
      composition_round_layers where
    fr_eq: "fr = staged_trace_root data"
    and query_start_final: "query_start \<le> final_state"
    and prefix_state_final: "prefix_state \<le> final_state"
    and trace_challenges_eq:
      "map fst f_fl = staged_trace_fri_challenges data"
    and trace_roots_eq:
      "map snd f_fl = staged_trace_fri_roots data"
    and trace_final_eq: "f_final = staged_trace_final data"
    and alphas_eq: "as = staged_alphas data"
    and composition_challenges_eq:
      "map fst fl = staged_composition_fri_challenges data"
    and composition_roots_eq:
      "map snd fl = staged_composition_fri_roots data"
    and composition_final_eq: "final = staged_composition_final data"
    and f_fl_empty: "f_fl = []"
    and degree_bound: "to_nat (staged_degree data) \<le> maxDegree"
    and accepted:
      "\<forall>j < length raws.
        ro_recorded_query_fri_accepted_evidence
          fr f_fl f_final as fl final (raws ! j)
          (trace_round_layers ! j) (composition_round_layers ! j)
          final_state"
    .
  have each:
      "\<forall>j < length raws. \<exists>p.
        ro_composition_query_round_evidence fr as fl final
          (index (to_nat (raws ! j))) (fst p) (snd p) final_state"
  proof (intro allI impI)
    fix j
    assume j_bound: "j < length raws"
    show "\<exists>p. ro_composition_query_round_evidence fr as fl final
        (index (to_nat (raws ! j))) (fst p) (snd p) final_state"
      by (rule ro_recorded_query_fri_accepted_evidence_composition_query_round_evidence[
        OF accepted[rule_format, OF j_bound]]) (metis fst_conv snd_conv)
  qed
  from each[unfolded choice_iff']
  obtain pair_at where pair_at:
      "\<forall>j. j < length raws \<longrightarrow>
        ro_composition_query_round_evidence fr as fl final
          (index (to_nat (raws ! j))) (fst (pair_at j))
          (snd (pair_at j)) final_state"
    by blast
  show ?thesis
    by (rule that[
          OF fr_eq query_start_final prefix_state_final
            trace_challenges_eq trace_roots_eq trace_final_eq alphas_eq
            composition_challenges_eq composition_roots_eq
            composition_final_eq f_fl_empty degree_bound])
      (use pair_at in simp)
qed

lemma
  ro_absorb_checked_staged_zero_round_actual_query_conceptual_consistency_or_targets:
  fixes final_state :: "'f protocol_channel"
  assumes zero: "ceil_log clength = 0"
    and wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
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
    and clean: "\<not> hash_map_output_collision final_state"
  shows
    "(\<forall>j < length raws.
        query_consistent_at
          (ro_actual_query_zero_round_trace_table data prefix_state)
          (ro_actual_query_composition_candidate data query_start)
          (staged_alphas data) (index (to_nat (raws ! j)))) \<or>
     hash_map_new_output_hit
       (ro_zero_round_first_root_prefix_merkle_targets prefix prefix_state)
       prefix_state final_state \<or>
     hash_map_new_output_hit
       (ro_actual_query_composition_prefix_targets data query_start)
       query_start final_state"
proof -
  from
    ro_absorb_checked_staged_zero_round_actual_query_composition_query_round_evidence[
      OF zero wf controlled builder_out verifier_out clean]
  obtain f_fl fl fr f_final as final trace_openings_at
      composition_openings_at where
    fr_eq: "fr = staged_trace_root data"
    and query_ext: "query_start \<le> final_state"
    and prefix_ext: "prefix_state \<le> final_state"
    and trace_challenges_eq:
      "map fst f_fl = staged_trace_fri_challenges data"
    and trace_roots_eq:
      "map snd f_fl = staged_trace_fri_roots data"
    and trace_final_eq: "f_final = staged_trace_final data"
    and alphas_eq: "as = staged_alphas data"
    and composition_challenges_eq:
      "map fst fl = staged_composition_fri_challenges data"
    and composition_roots_eq:
      "map snd fl = staged_composition_fri_roots data"
    and composition_final_eq: "final = staged_composition_final data"
    and f_fl_empty: "f_fl = []"
    and degree_bound: "to_nat (staged_degree data) \<le> maxDegree"
    and evidence:
      "\<forall>j < length raws.
        ro_composition_query_round_evidence fr as fl final
          (index (to_nat (raws ! j))) (trace_openings_at j)
          (composition_openings_at j) final_state"
    .

  from ro_checked_staged_transcript_program_with_first_root_zero_fields[
      OF zero wf controlled builder_out]
  obtain prefix_fr where
    prefix_eq: "prefix = (prefix_fr, [], prefix_fr)"
    and trace_root_eq: "staged_trace_root data = prefix_fr"
    by blast
  have fr_prefix: "fr = prefix_fr"
    using fr_eq trace_root_eq by simp
  have prefix_clean: "\<not> hash_map_output_collision prefix_state"
  proof
    assume collision: "hash_map_output_collision prefix_state"
    have "hash_map_output_collision final_state"
      by (rule hash_map_output_collision_mono[OF collision prefix_ext])
    then show False using clean by contradiction
  qed
  have trace_singleton_imp_target:
      "hash_map_new_output_hit
          (merkle_prefix_path_targets {fr} prefix_state)
          prefix_state final_state \<Longrightarrow>
       hash_map_new_output_hit
          (ro_zero_round_first_root_prefix_merkle_targets prefix prefix_state)
          prefix_state final_state"
    using prefix_eq fr_prefix prefix_clean
    unfolding ro_zero_round_first_root_prefix_merkle_targets_def
    by simp
  have evidence':
      "\<forall>j < length raws.
        ro_composition_query_round_evidence
          (staged_trace_root data) (staged_alphas data) fl
          (staged_composition_final data) (index (to_nat (raws ! j)))
          (trace_openings_at j) (composition_openings_at j) final_state"
    using evidence fr_eq alphas_eq composition_final_eq by simp
  show ?thesis
    unfolding ro_actual_query_zero_round_trace_table_def
    by (rule
        ro_actual_query_composition_evidence_conceptual_consistency_or_targets[
          OF prefix_ext query_ext clean composition_roots_eq evidence'])
      (use trace_singleton_imp_target fr_eq in simp)
qed

definition
  ro_actual_query_zero_round_trace_composition_accepted_indices
where
  "ro_actual_query_zero_round_trace_composition_accepted_indices
      data prefix_state query_start =
    query_agreement_indices
      (ro_actual_query_zero_round_trace_table data prefix_state)
      (ro_actual_query_composition_candidate data query_start)
      (staged_alphas data)"

definition
  ro_actual_query_zero_round_trace_composition_accepted_query_lists
where
  "ro_actual_query_zero_round_trace_composition_accepted_query_lists
      data prefix_state query_start =
    query_index_lists_over
      (ro_actual_query_zero_round_trace_composition_accepted_indices
        data prefix_state query_start)"

definition
  ro_actual_query_zero_round_trace_composition_good_query_lists
where
  "ro_actual_query_zero_round_trace_composition_good_query_lists
      data prefix_state query_start =
    (if
      trace_table_low_degree
        (ro_actual_query_zero_round_trace_table data prefix_state) \<and>
      composition_table_low_degree maxDegree
        (ro_actual_query_composition_candidate data query_start) \<and>
      \<not> all_queries_consistent
        (ro_actual_query_zero_round_trace_table data prefix_state)
        (ro_actual_query_composition_candidate data query_start)
        (staged_alphas data)
     then
       ro_actual_query_zero_round_trace_composition_accepted_query_lists
         data prefix_state query_start
     else {})"

lemma
  ro_actual_query_zero_round_trace_composition_accepted_indices_subset:
  "ro_actual_query_zero_round_trace_composition_accepted_indices
      data prefix_state query_start
    \<subseteq> query_sample_space"
  unfolding
    ro_actual_query_zero_round_trace_composition_accepted_indices_def
    query_agreement_indices_def
  by auto

lemma
  ro_actual_query_zero_round_trace_composition_good_query_lists_subset:
  "ro_actual_query_zero_round_trace_composition_good_query_lists
      data prefix_state query_start
    \<subseteq> fri_query_index_list_space"
  unfolding
    ro_actual_query_zero_round_trace_composition_good_query_lists_def
    ro_actual_query_zero_round_trace_composition_accepted_query_lists_def
  using query_index_lists_over_subset_fri_query_index_list_space[
    OF ro_actual_query_zero_round_trace_composition_accepted_indices_subset]
  by auto

lemma
  ro_actual_query_zero_round_trace_composition_good_query_lists_card_bound:
  "card
      (ro_actual_query_zero_round_trace_composition_good_query_lists
        data prefix_state query_start)
    \<le> query_agreement_bound ^ rounds"
proof -
  have finite: "finite
      (ro_actual_query_zero_round_trace_composition_accepted_indices data prefix_state query_start)"
    by (rule finite_subset[OF
      ro_actual_query_zero_round_trace_composition_accepted_indices_subset finite_query_sample_space])
  show ?thesis
    unfolding ro_actual_query_zero_round_trace_composition_good_query_lists_def
      ro_actual_query_zero_round_trace_composition_accepted_query_lists_def
    apply (auto simp: card_query_index_lists_over[OF finite] intro!: power_mono)
    unfolding ro_actual_query_zero_round_trace_composition_accepted_indices_def
    by (rule query_agreement_indices_card_bound) auto
qed

lemma
  ro_actual_query_zero_round_trace_composition_good_query_lists_relation_fiber_bound:
  "query_index_raw_list_relation_fiber_bound
      (ro_actual_query_zero_round_trace_composition_good_query_lists
        data prefix_state query_start)
    \<le> rounds *
      (query_raw_preimage_card_envelope query_agreement_bound)"
  unfolding ro_actual_query_zero_round_trace_composition_good_query_lists_def
    ro_actual_query_zero_round_trace_composition_accepted_query_lists_def
  by (rule query_index_raw_list_relation_fiber_bound_guarded[
      OF ro_actual_query_zero_round_trace_composition_accepted_indices_subset])
    (auto simp: ro_actual_query_zero_round_trace_composition_accepted_indices_def
      intro: query_agreement_indices_card_bound)

definition
  ro_actual_query_zero_round_trace_composition_good_query_lists_for
where
  "ro_actual_query_zero_round_trace_composition_good_query_lists_for
      prefix prefix_state data query_start =
    ro_actual_query_zero_round_trace_composition_good_query_lists
      data prefix_state query_start"

lemma
  ro_actual_query_zero_round_trace_composition_good_query_lists_for_subset:
  "ro_actual_query_zero_round_trace_composition_good_query_lists_for
      prefix prefix_state data query_start
    \<subseteq> fri_query_index_list_space"
  unfolding
    ro_actual_query_zero_round_trace_composition_good_query_lists_for_def
  by (rule
    ro_actual_query_zero_round_trace_composition_good_query_lists_subset)

lemma
  ro_actual_query_zero_round_trace_composition_good_query_lists_for_card_bound:
  "card
      (ro_actual_query_zero_round_trace_composition_good_query_lists_for
        prefix prefix_state data query_start)
    \<le> query_agreement_bound ^ rounds"
  unfolding
    ro_actual_query_zero_round_trace_composition_good_query_lists_for_def
  by (rule
    ro_actual_query_zero_round_trace_composition_good_query_lists_card_bound)

lemma
  ro_actual_query_zero_round_trace_composition_good_query_lists_for_relation_fiber_bound:
  "query_index_raw_list_relation_fiber_bound
      (ro_actual_query_zero_round_trace_composition_good_query_lists_for
        prefix prefix_state data query_start)
    \<le> rounds *
      (query_raw_preimage_card_envelope query_agreement_bound)"
  unfolding
    ro_actual_query_zero_round_trace_composition_good_query_lists_for_def
  by (rule
    ro_actual_query_zero_round_trace_composition_good_query_lists_relation_fiber_bound)

definition
  ro_absorb_checked_staged_security_zero_round_trace_composition_all_queries_consistent
where
  "ro_absorb_checked_staged_security_zero_round_trace_composition_all_queries_consistent
      out \<longleftrightarrow>
    (case out of
      None \<Rightarrow> False
    | Some
        (((((prefix, prefix_state), data, query_start, raws, query_states),
            attacker_state), result), final_state) \<Rightarrow>
        trace_table_low_degree
          (ro_actual_query_zero_round_trace_table data prefix_state) \<and>
        composition_table_low_degree maxDegree
          (ro_actual_query_composition_candidate data query_start) \<and>
        all_queries_consistent
          (ro_actual_query_zero_round_trace_table data prefix_state)
          (ro_actual_query_composition_candidate data query_start)
          (staged_alphas data))"

end

setup \<open>Sign.root_path #> Sign.add_path "Soundness_FRI_Conditioned_Execution_Evidence"\<close>
context soundness
begin

lemma
  ro_absorb_checked_staged_actual_query_accepted_evidence_all_rounds:
  fixes final_state :: "'f protocol_channel"
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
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
    and clean: "\<not> hash_map_output_collision final_state"
  obtains f_fl fl fr f_final as final trace_round_layers
      composition_round_layers where
    "fr = staged_trace_root data"
    "query_start \<le> final_state"
    "prefix_state \<le> final_state"
    "map fst f_fl = staged_trace_fri_challenges data"
    "map snd f_fl = staged_trace_fri_roots data"
    "f_final = staged_trace_final data"
    "as = staged_alphas data"
    "map fst fl = staged_composition_fri_challenges data"
    "map snd fl = staged_composition_fri_roots data"
    "final = staged_composition_final data"
    "to_nat (staged_degree data) \<le> maxDegree"
    "length trace_round_layers = length raws"
    "length composition_round_layers = length raws"
    "\<forall>j < length raws.
      query_round_fri_layer_transcripts
        (map (\<lambda>raw. index (to_nat raw)) raws ! j)
        (staged_trace_fri_roots data)
        (staged_composition_fri_roots data)
        (staged_query_chunks data ! j)
        (trace_round_layers ! j) (composition_round_layers ! j)"
    "\<forall>raw \<in> set raws. index (to_nat raw) < clength * scale"
    "\<forall>round_idx < length raws.
      ro_recorded_query_fri_accepted_evidence
        fr f_fl f_final as fl final (raws ! round_idx)
        (trace_round_layers ! round_idx)
        (composition_round_layers ! round_idx) final_state"
proof (cases "ceil_log clength = 0")
  case True
  show thesis
    by (rule ro_absorb_checked_staged_zero_round_actual_query_accepted_evidence[
      OF True wf controlled builder_out verifier_out clean])
      (rule that; assumption)
next
  case False
  then have nonempty: "0 < ceil_log clength" by simp
  show thesis
    by (rule ro_absorb_checked_staged_first_root_actual_query_accepted_evidence[
      OF wf controlled nonempty builder_out verifier_out clean])
      (rule that; assumption)
qed

text \<open>Common evidence consumed by the conditioned trace and padded-composition
classifications. This consequence derives value chains, authenticated chunks,
transcript shape and cache extension from the supported accepting execution;
the clients retain their mathematical failure and Merkle-exclusion arguments.\<close>

lemma
  ro_absorb_checked_staged_actual_query_execution_evidenceE:
  fixes final_state :: "'f protocol_channel"
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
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
    and clean: "\<not> hash_map_output_collision final_state"
  obtains f_fl fl f_final final trace_round_layers composition_round_layers where
    "map fst f_fl = staged_trace_fri_challenges data"
    "map snd f_fl = staged_trace_fri_roots data"
    "f_final = staged_trace_final data"
    "map fst fl = staged_composition_fri_challenges data"
    "map snd fl = staged_composition_fri_roots data"
    "final = staged_composition_final data"
    "to_nat (staged_degree data) \<le> maxDegree"
    "generic_fri_recorded_value_chain_evidence
        (map snd f_fl) (map fst f_fl) f_final
        (map (\<lambda>raw. index (to_nat raw)) raws)
        trace_round_layers"
    "generic_fri_recorded_value_chain_evidence
        (map snd fl) (map fst fl) final
        (map (\<lambda>raw. index (to_nat raw)) raws)
        composition_round_layers"
    "generic_fri_recorded_chunks_authenticated
        (map snd f_fl) (map (\<lambda>raw. index (to_nat raw)) raws)
        trace_round_layers final_state"
    "generic_fri_recorded_chunks_authenticated
        (map snd fl) (map (\<lambda>raw. index (to_nat raw)) raws)
        composition_round_layers final_state"
    "Some (data, attacker_state) \<in>
        set_pmf
          ((ro_checked_staged_transcript_program A)
            adversary_initial_state)"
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
    "attacker_state \<le> final_state"
    "\<not> hash_map_output_collision attacker_state"
    "query_start \<le> final_state"
    "prefix_state \<le> final_state"
proof -
  obtain f_fl fl fr f_final as final trace_round_layers
      composition_round_layers where
    query_start_final: "query_start \<le> final_state"
    and prefix_final: "prefix_state \<le> final_state"
    and trace_challenges_eq:
      "map fst f_fl = staged_trace_fri_challenges data"
    and trace_roots_eq:
      "map snd f_fl = staged_trace_fri_roots data"
    and trace_final_eq: "f_final = staged_trace_final data"
    and composition_challenges_eq:
      "map fst fl = staged_composition_fri_challenges data"
    and composition_roots_eq:
      "map snd fl = staged_composition_fri_roots data"
    and composition_final_eq:
      "final = staged_composition_final data"
    and degree_bound: "to_nat (staged_degree data) \<le> maxDegree"
    and trace_layers_len:
      "length trace_round_layers = length raws"
    and composition_layers_len:
      "length composition_round_layers = length raws"
    and accepted:
      "\<forall>round_idx < length raws.
        ro_recorded_query_fri_accepted_evidence
          fr f_fl f_final as fl final (raws ! round_idx)
          (trace_round_layers ! round_idx)
          (composition_round_layers ! round_idx) final_state"
    by (rule ro_absorb_checked_staged_actual_query_accepted_evidence_all_rounds[
      OF wf controlled builder_out verifier_out clean])
      (rule that; assumption)

  let ?query_idxs = "map (\<lambda>raw. index (to_nat raw)) raws"
  have chains:
      "generic_fri_recorded_value_chain_evidence
         (map snd f_fl) (map fst f_fl) f_final
         ?query_idxs trace_round_layers \<and>
       generic_fri_recorded_value_chain_evidence
         (map snd fl) (map fst fl) final
         ?query_idxs composition_round_layers"
    by (rule ro_recorded_query_fri_accepted_evidence_all_value_chains[
      OF trace_layers_len composition_layers_len accepted])
  have authenticated:
      "generic_fri_recorded_chunks_authenticated
         (map snd f_fl) ?query_idxs trace_round_layers final_state \<and>
       generic_fri_recorded_chunks_authenticated
         (map snd fl) ?query_idxs composition_round_layers final_state"
    by (rule ro_recorded_query_fri_accepted_evidence_all_chunks_authenticated[
      OF trace_layers_len composition_layers_len accepted])
  have original_out:
      "Some (data, attacker_state) \<in>
        set_pmf
          ((ro_checked_staged_transcript_program A)
            adversary_initial_state)"
    by (rule
      ro_checked_staged_transcript_program_with_first_root_projection_outcome_all_rounds[
        OF builder_out])
  have attacker_verifier_ext:
      "attacker_state \<le>
        verifier_state_from_adversary attacker_state
          (staged_proof_transcript data)"
    by (rule hash_extends_verifier_state_from_adversary_right)
      (rule hash_ext_refl)
  have verifier_final_ext:
      "verifier_state_from_adversary attacker_state
          (staged_proof_transcript data) \<le> final_state"
    using ro_checked_staged_transcript_program_ro_verify_monad_sync[
      OF wf controlled original_out verifier_out]
    by blast
  have attacker_final_ext: "attacker_state \<le> final_state"
    by (rule hash_ext_trans[OF attacker_verifier_ext verifier_final_ext])
  have attacker_clean: "\<not> hash_map_output_collision attacker_state"
  proof
    assume collision: "hash_map_output_collision attacker_state"
    have "hash_map_output_collision final_state"
      by (rule hash_map_output_collision_mono[OF collision attacker_final_ext])
    then show False using clean by contradiction
  qed

  have shape:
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
    by (rule ro_checked_staged_transcript_program_outcome_shape[OF original_out])
  show thesis
    by (rule that[OF trace_challenges_eq trace_roots_eq trace_final_eq
      composition_challenges_eq composition_roots_eq composition_final_eq
      degree_bound conjunct1[OF chains] conjunct2[OF chains]
      conjunct1[OF authenticated] conjunct2[OF authenticated]
      original_out shape attacker_final_ext attacker_clean query_start_final
      prefix_final])
qed

end
setup \<open>Sign.root_path #> Sign.add_path "Soundness_FRI_RO_Actual_Query_Zero_Round_Composition_Classification"\<close>
end
