(*  Title:      Soundness_FRI_Conditioned_Composition_Classification.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_Conditioned_Composition_Classification
imports "Stark.Soundness_FRI_Conditioned_Explicit_Security_Events"
  "Stark.Soundness_FRI_Conditioned_Security_Target_Bound"
  "Stark.Soundness_FRI_RO_Actual_Query_Trace_Composition_Target_Bound"
  "Stark.Soundness_FRI_RO_Actual_Query_Trace_Composition_Security_Query_Bound"
  "Stark.Soundness_FRI_First_Root_RO_Actual_Query_Route"
begin

context soundness
begin

lemma ro_absorb_checked_staged_security_accepted_clean_outcomeE:
  assumes accepted_out: "accepted out"
    and support: "out \<in> set_pmf
      ((ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses A)
        adversary_initial_state)"
    and clean: "\<not> final_hash_collision_event out"
  obtains prefix prefix_state data query_start raws query_states
      attacker_state result final_state where
    "out = Some (((((prefix, prefix_state), data, query_start, raws, query_states),
        attacker_state), result), final_state)"
    "Some ((((prefix, prefix_state), data, query_start, raws, query_states),
        attacker_state)) \<in> set_pmf
      ((ro_checked_staged_transcript_program_with_first_root_and_query_witnesses A)
        adversary_initial_state)"
    "Some (result, final_state) \<in> set_pmf
      (ro_verify_monad (verifier_state_from_adversary attacker_state
        (staged_proof_transcript data)))"
    "\<not> hash_map_output_collision final_state"
proof -
  from accepted_out obtain full where out_eq: "out = Some full"
    unfolding accepted_def by (cases out) auto
  obtain prefix prefix_state data query_start raws query_states
      attacker_state result final_state where
    full_eq:
      "full =
        (((((prefix, prefix_state), data, query_start, raws, query_states),
            attacker_state), result), final_state)"
    by (cases full) (auto split: prod.splits)
  have outcome:
      "Some
          (((((prefix, prefix_state), data, query_start, raws, query_states),
              attacker_state), result), final_state) \<in>
        set_pmf
          ((ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses
              A)
            adversary_initial_state)"
    using support out_eq full_eq by simp
  from
    ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses_outcomeE[
      OF outcome]
  have builder_out:
      "Some ((((prefix, prefix_state), data, query_start, raws, query_states),
          attacker_state)) \<in>
        set_pmf
          ((ro_checked_staged_transcript_program_with_first_root_and_query_witnesses
              A)
            adversary_initial_state)"
    and verifier_out:
      "Some (result, final_state) \<in>
        set_pmf
          (ro_verify_monad
            (verifier_state_from_adversary attacker_state
              (staged_proof_transcript data)))"
    by blast+
  have final_clean: "\<not> hash_map_output_collision final_state"
    using clean
    unfolding out_eq full_eq final_hash_collision_event_def
    by simp
  show thesis
    by (rule that[of prefix prefix_state data query_start raws query_states
      attacker_state result final_state])
      (use out_eq full_eq builder_out verifier_out final_clean in simp_all)
qed

lemma ro_absorb_checked_staged_security_builder_initial_target_hitI:
  assumes out_eq: "out = Some (((((prefix, prefix_state), data, query_start, raws, query_states),
        attacker_state), result), final_state)"
    and member: "PState adversary_initial_state \<in> hash_map_output_values attacker_state"
  shows "ro_absorb_checked_staged_security_builder_initial_target_hit out"
proof -
  from member obtain x where lookup:
      "fmlookup (HashMap attacker_state) x =
        Some (PState adversary_initial_state)"
    unfolding hash_map_output_values_def
    by blast
  have none:
      "fmlookup (HashMap adversary_initial_state) x = None"
    unfolding adversary_initial_state_def
    by simp
  have head_hit:
      "hash_new_output_hit_event {PState adversary_initial_state}
        adversary_initial_state
        (Some ((((prefix, prefix_state), data, query_start, raws,
          query_states), attacker_state)))"
    unfolding hash_new_output_hit_event_def hash_map_new_output_hit_def
    using none lookup
    by auto
  have initial_event:
      "ro_absorb_checked_staged_security_builder_initial_target_hit out"
    unfolding out_eq
      ro_absorb_checked_staged_security_builder_initial_target_hit_def
      ro_absorb_checked_staged_security_builder_head_event_def
    using head_hit
    by simp
  show ?thesis by (rule initial_event)
qed

text \<open>Composition classification is shared after trace evidence has been
discharged. Sampling consistency, padding and FRI failure are separate proved
provider obligations; this rule does not assume the desired event coverage.\<close>

lemma checked_builder_trace_low_composition_event_classification:
  fixes final_state :: "'f protocol_channel"
  assumes out_eq:
    "out = Some (((((prefix, prefix_state), data, query_start, raws, query_states),
        attacker_state), result), final_state)"
    and clean: "\<not> final_hash_collision_event out"
    and trace_low: "trace_table_low_degree trace_table"
    and prefix_event:
      "hash_map_new_output_hit trace_targets prefix_state final_state \<Longrightarrow>
        trace_event out"
    and sampled:
      "composition_table_low_degree maxDegree
          (ro_actual_query_composition_candidate data query_start) \<Longrightarrow>
       map (\<lambda>raw. index (to_nat raw)) raws \<in> accepted_lists \<or>
       hash_map_new_output_hit trace_targets prefix_state final_state \<or>
       hash_map_new_output_hit
         (ro_actual_query_composition_prefix_targets data query_start)
         query_start final_state"
    and good_lists:
      "composition_table_low_degree maxDegree
          (ro_actual_query_composition_candidate data query_start) \<Longrightarrow>
       \<not> all_queries_consistent trace_table
          (ro_actual_query_composition_candidate data query_start) (staged_alphas data) \<Longrightarrow>
       map (\<lambda>raw. index (to_nat raw)) raws \<in> accepted_lists \<Longrightarrow>
       map (\<lambda>raw. index (to_nat raw)) raws \<in>
         query_lists prefix prefix_state (ro_query_head_data data) query_start"
    and consistent:
      "composition_table_low_degree maxDegree
          (ro_actual_query_composition_candidate data query_start) \<Longrightarrow>
       all_queries_consistent trace_table
          (ro_actual_query_composition_candidate data query_start) (staged_alphas data) \<Longrightarrow>
       consistent_event out"
    and padding:
      "composition_table_low_degree
          (fri_padded_degree_bound (to_nat (staged_degree data)))
          (ro_actual_query_composition_candidate data query_start) \<Longrightarrow>
       \<not> composition_table_low_degree maxDegree
          (ro_actual_query_composition_candidate data query_start) \<Longrightarrow>
       hash_map_new_output_hit trace_targets prefix_state final_state \<or>
       hash_map_new_output_hit
         (ro_actual_query_composition_prefix_targets data query_start)
         query_start final_state \<or>
       hash_state_relation_transition
         (conditioned_fri_relation_bounded
           (ro_checked_staged_transcript_hash_query_budget_for budgets) padding_relation)
         (HashMap adversary_initial_state) (HashMap attacker_state)"
    and fri:
      "\<not> composition_table_low_degree
          (fri_padded_degree_bound (to_nat (staged_degree data)))
          (ro_actual_query_composition_candidate data query_start) \<Longrightarrow>
       hash_map_new_output_hit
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
  shows
    "ro_absorb_checked_staged_security_query_head_dependent_actual_query_index_list_hit
        query_lists out \<or>
     trace_event out \<or>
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
         (ro_checked_staged_transcript_hash_query_budget_for budgets) padding_relation) out \<or>
     consistent_event out"
proof -
  let ?candidate = "ro_actual_query_composition_candidate data query_start"
  let ?q = "ro_checked_staged_transcript_hash_query_budget_for budgets"
  have lift:
    "hash_map_new_output_hit trace_targets prefix_state final_state \<or>
     hash_map_new_output_hit (ro_actual_query_composition_prefix_targets data query_start)
       query_start final_state \<or>
     fri_checked_builder_merkle_target_hit data attacker_state final_state \<or>
     hash_state_relation_transition
       (conditioned_fri_relation_bounded ?q conditioned_composition_fri_bad_challenge_relation)
       (HashMap adversary_initial_state) (HashMap attacker_state) \<or>
     hash_state_relation_transition
       (conditioned_fri_relation_bounded ?q ro_conditioned_augmented_absorbed_query_relation)
       (HashMap adversary_initial_state) (HashMap attacker_state) \<or>
     hash_state_relation_transition (conditioned_fri_relation_bounded ?q padding_relation)
       (HashMap adversary_initial_state) (HashMap attacker_state) \<Longrightarrow> ?thesis"
    using prefix_event clean
    by (auto simp: out_eq final_hash_collision_event_def
      ro_absorb_checked_staged_security_with_first_root_clean_composition_prefix_target_hit_def
      ro_absorb_checked_staged_security_with_first_root_composition_prefix_target_hit_def
      ro_absorb_checked_staged_security_clean_builder_merkle_target_hit_def
      ro_absorb_checked_staged_security_builder_relation_transition_def
      ro_absorb_checked_staged_security_builder_head_event_def
      hash_state_relation_transition_event_def)
  show ?thesis
  proof (cases "composition_table_low_degree maxDegree ?candidate")
    case composition_low: True
    from sampled[OF composition_low] show ?thesis
    proof
      assume members: "map (\<lambda>raw. index (to_nat raw)) raws \<in> accepted_lists"
      show ?thesis
      proof (cases "all_queries_consistent trace_table ?candidate (staged_alphas data)")
        case True
        then show ?thesis using consistent[OF composition_low] by blast
      next
        case False
        have member: "map (\<lambda>raw. index (to_nat raw)) raws \<in>
            query_lists prefix prefix_state (ro_query_head_data data) query_start"
          by (rule good_lists[OF composition_low False members])
        have event:
          "ro_absorb_checked_staged_security_query_head_dependent_actual_query_index_list_hit
            query_lists out"
          using member
          by (simp add: out_eq
            ro_absorb_checked_staged_security_query_head_dependent_actual_query_index_list_hit_def
            ro_query_head_dependent_actual_query_index_list_hit_def)
        then show ?thesis by blast
      qed
    next
      assume targets:
        "hash_map_new_output_hit trace_targets prefix_state final_state \<or>
         hash_map_new_output_hit (ro_actual_query_composition_prefix_targets data query_start)
           query_start final_state"
      then show ?thesis by (intro lift) blast
    qed
  next
    case composition_bad: False
    show ?thesis
    proof (cases "composition_table_low_degree
        (fri_padded_degree_bound (to_nat (staged_degree data))) ?candidate")
      case True
      from padding[OF True composition_bad] show ?thesis by (intro lift) blast
    next
      case False
      from fri[OF False] show ?thesis by (intro lift) blast
    qed
  qed
qed

end
end
