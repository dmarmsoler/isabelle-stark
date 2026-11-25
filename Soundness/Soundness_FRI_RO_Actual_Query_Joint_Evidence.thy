(*  Title:      Soundness_FRI_RO_Actual_Query_Joint_Evidence.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_RO_Actual_Query_Joint_Evidence
  imports
  "Stark.Soundness_FRI_First_Root_RO_Verifier_Query_Boundary" "Stark.Soundness_FRI_First_Root_Actual_Agreement" "Stark.Soundness_FRI_Generic_Low_Degree" "Stark.Soundness_FRI_RO_Actual_Query_Accepted_Evidence"
begin

context soundness
begin

lemma ro_absorb_checked_staged_actual_query_counter_zero_accepted_evidence_all_rounds:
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
    and counter_zero: "PQueryCounter query_start = 0"
    and prefix_attacker: "prefix_state \<le> attacker_state"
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
    "length f_fl = ceil_log clength"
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
  from ro_absorb_checked_staged_actual_query_boundary_syncE_all_rounds[
      OF wf controlled builder_out verifier_out clean counter_zero]
  obtain head_data query_chunks f_fl fl verifier_query_state
      fr f_final as final where
    query_out:
      "Some ((raws, query_states, query_chunks), attacker_state) \<in>
        set_pmf
          ((ro_checked_staged_query_program_with_witnesses A
              (staged_trace_fri_roots head_data)
              (staged_composition_fri_roots head_data)
              query_start 0 rounds)
            query_start)"
    and data_eq:
      "data = head_data\<lparr>staged_query_chunks := query_chunks\<rparr>"
    and fr_eq: "fr = staged_trace_root data"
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
    and trace_length: "length f_fl = ceil_log clength"
    and degree_bound: "to_nat (staged_degree data) \<le> maxDegree"
    and verifier_query_out:
      "Some (results, final_state) \<in>
        set_pmf
          ((ntimes
              (ro_verifier_query_round_program fr f_fl f_final as fl final)
              rounds)
            verifier_query_state)"
    and attacker_verifier_ext:
      "attacker_state \<le> verifier_query_state"
    and verifier_builder_state:
      "PState verifier_query_state = PState query_start"
    and counter_eq:
      "PQueryCounter verifier_query_state = PQueryCounter query_start"
    and verifier_transcript:
      "PTranscript verifier_query_state = List.concat query_chunks @ []"
    and raws_rounds: "length raws = rounds"
    and query_chunks_rounds: "length query_chunks = rounds"
    and raw_bound:
      "\<forall>raw \<in> set raws. index (to_nat raw) < clength * scale"
    .

  have query_bound:
      "0 + rounds \<le> length (query_opening_budgets budgets)"
    using wf unfolding staged_budget_wellformed_def by simp
  have chunk_shapes:
      "\<forall>j < rounds.
        verifier_query_round_chunk (index (to_nat (raws ! j)))
          (staged_trace_fri_roots data)
          (staged_composition_fri_roots data)
          (staged_query_chunks data ! j)"
    using ro_checked_staged_query_program_with_witnesses_outcome[
      OF controlled query_bound query_out]
    unfolding data_eq by simp
  have layer_exists:
      "\<forall>j < rounds. \<exists>trace_layers composition_layers.
        query_round_fri_layer_transcripts (index (to_nat (raws ! j)))
          (staged_trace_fri_roots data)
          (staged_composition_fri_roots data)
          (staged_query_chunks data ! j) trace_layers composition_layers"
    using chunk_shapes
    by (meson verifier_query_round_chunk_fri_layer_transcriptsE)
  then obtain trace_layers_of composition_layers_of where layer_of:
      "\<And>j. j < rounds \<Longrightarrow>
        query_round_fri_layer_transcripts (index (to_nat (raws ! j)))
          (staged_trace_fri_roots data)
          (staged_composition_fri_roots data)
          (staged_query_chunks data ! j)
          (trace_layers_of j) (composition_layers_of j)"
    by metis
  define trace_round_layers where
    "trace_round_layers = map trace_layers_of [0..<rounds]"
  define composition_round_layers where
    "composition_round_layers = map composition_layers_of [0..<rounds]"
  have trace_layers_len: "length trace_round_layers = length raws"
    using raws_rounds unfolding trace_round_layers_def by simp
  have composition_layers_len:
      "length composition_round_layers = length raws"
    using raws_rounds unfolding composition_round_layers_def by simp
  have layer_transcripts:
      "\<forall>j < length raws.
        query_round_fri_layer_transcripts
          (map (\<lambda>raw. index (to_nat raw)) raws ! j)
          (staged_trace_fri_roots data)
          (staged_composition_fri_roots data)
          (staged_query_chunks data ! j)
          (trace_round_layers ! j) (composition_round_layers ! j)"
    using layer_of raws_rounds
    unfolding trace_round_layers_def composition_round_layers_def by auto

  have original_out:
      "Some (data, attacker_state) \<in>
        set_pmf
          ((ro_checked_staged_transcript_program A)
            adversary_initial_state)"
    by (rule
        ro_checked_staged_transcript_program_with_first_root_projection_outcome_all_rounds[
          OF builder_out])
  have shape:
      "length (staged_trace_fri_roots data) = ceil_log clength \<and>
       length (staged_composition_fri_roots data) =
         ceil_log (to_nat (staged_degree data) + 1) \<and>
       ceil_log (to_nat (staged_degree data) + 1) \<le>
         ceil_log (maxDegree + 1)"
    using ro_checked_staged_transcript_program_outcome_shape[OF original_out]
    by blast

  obtain N where eval_power: "clength * scale = 2 ^ N"
    using eval_domain_length_power by blast
  have trace_count: "length f_fl \<le> N"
  proof -
    have clength_bound: "clength \<le> clength * scale"
      using scale_pos by simp
    have "ceil_log clength \<le> N"
      by (rule ceil_log_le_power)
        (use clength_bound eval_power in simp)
    then show ?thesis
      using trace_length by simp
  qed
  have composition_count: "length fl \<le> N"
  proof -
    have max_degree_bound: "maxDegree + 1 \<le> clength * scale"
      using maxDegree_less_eval_domain by linarith
    have ceil_bound: "ceil_log (maxDegree + 1) \<le> N"
      by (rule ceil_log_le_power)
        (use max_degree_bound eval_power in simp)
    have composition_len:
        "length fl = ceil_log (to_nat (staged_degree data) + 1)"
    proof -
      have len_eq:
          "length (map snd fl) =
            length (staged_composition_fri_roots data)"
        by (rule arg_cong[OF composition_roots_eq])
      show ?thesis
        using len_eq shape by simp
    qed
    show ?thesis
      using composition_len shape ceil_bound by linarith
  qed
  have trace_layers_rounds: "length trace_round_layers = rounds"
    using trace_layers_len raws_rounds by simp
  have composition_layers_rounds:
      "length composition_round_layers = rounds"
    using composition_layers_len raws_rounds by simp
  have layer_transcripts':
      "\<forall>j < rounds.
        query_round_fri_layer_transcripts
          (index (to_nat (raws ! j)))
          (staged_trace_fri_roots head_data)
          (staged_composition_fri_roots head_data)
          (query_chunks ! j)
          (trace_round_layers ! j) (composition_round_layers ! j)"
    using layer_transcripts raws_rounds data_eq by simp

  have accepted_result:
      "verifier_query_state \<le> final_state \<and>
       length raws = rounds \<and>
       length query_states = rounds \<and>
       length query_chunks = rounds \<and>
       (\<forall>j < rounds.
         ro_recorded_query_fri_accepted_evidence
           fr f_fl f_final as fl final (raws ! j)
           (trace_round_layers ! j) (composition_round_layers ! j)
           final_state)"
    by (rule
        ro_checked_staged_query_program_with_witnesses_recorded_fri_accepted_evidence[
          OF eval_power trace_count composition_count controlled query_bound
            query_out attacker_verifier_ext verifier_builder_state counter_eq
            verifier_transcript _ _ verifier_query_out
            trace_layers_rounds composition_layers_rounds
            layer_transcripts'])
      (use trace_roots_eq composition_roots_eq data_eq in simp_all)

  have accepted:
      "\<forall>round_idx < length raws.
        ro_recorded_query_fri_accepted_evidence
          fr f_fl f_final as fl final (raws ! round_idx)
          (trace_round_layers ! round_idx)
          (composition_round_layers ! round_idx) final_state"
    using accepted_result raws_rounds by simp
  have query_start_attacker: "query_start \<le> attacker_state"
    using ro_checked_staged_query_program_with_witnesses_outcome[
      OF controlled query_bound query_out]
    by blast
  have query_start_final: "query_start \<le> final_state"
    using query_start_attacker attacker_verifier_ext accepted_result
    by (meson hash_ext_trans)
  have prefix_state_final: "prefix_state \<le> final_state"
    using prefix_attacker attacker_verifier_ext accepted_result
    by (meson hash_ext_trans)
  show ?thesis
    by (rule that[OF fr_eq query_start_final prefix_state_final
          trace_challenges_eq trace_roots_eq trace_final_eq alphas_eq
          composition_challenges_eq composition_roots_eq
          composition_final_eq trace_length
          degree_bound trace_layers_len composition_layers_len layer_transcripts
          raw_bound accepted])
qed

lemma
  ro_absorb_checked_staged_first_root_actual_query_accepted_evidence:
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
    "f_fl \<noteq> []"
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
      "prefix_state \<le> attacker_state \<and> PQueryCounter query_start = 0"
    by (rule ro_checked_staged_transcript_program_with_first_root_good_fields[
        OF wf controlled nonempty builder_out])
  have positive_length:
      "\<And>xs :: ('f \<times> 'f) list.
        length xs = ceil_log clength \<Longrightarrow> xs \<noteq> []"
    using nonempty by auto
  show thesis
    by (rule ro_absorb_checked_staged_actual_query_counter_zero_accepted_evidence_all_rounds[
        OF wf controlled builder_out verifier_out clean])
      (use fields that positive_length in blast)+
qed

end

setup \<open>Sign.root_path #> Sign.add_path "Soundness_FRI_RO_Actual_Query_Joint_Evidence.soundness"\<close>
lemmas ro_absorb_checked_staged_actual_query_accepted_evidence_all_rounds =
  Soundness_FRI_RO_Actual_Query_Joint_Evidence.soundness.ro_absorb_checked_staged_actual_query_counter_zero_accepted_evidence_all_rounds
setup \<open>Sign.root_path #> Sign.add_path "Soundness_FRI_RO_Actual_Query_Joint_Evidence"\<close>

end
