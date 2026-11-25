(*  Title:      Soundness_FRI_Conditioned_Trace_Composition_Padding_Relation.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_Conditioned_Trace_Composition_Padding_Relation
  imports
  "Stark.Soundness_FRI_Conditioned_Trace_Composition_Padding_Agreement" "Stark.Soundness_FRI_Conditioned_Composition_Padding_Relation"
begin

context soundness
begin

lemma trace_composition_query_index_bound_for_mono:
  assumes degree: "d \<le> D"
  shows
    "trace_composition_query_index_bound_for d \<le>
      trace_composition_query_index_bound_for D"
  unfolding trace_composition_query_index_bound_for_def
  by (rule div_le_mono)
    (simp add: query_agreement_bound_for_mono[OF degree])

definition trace_composition_padding_query_index_bound :: nat
where
  "trace_composition_padding_query_index_bound =
    trace_composition_query_index_bound_for
      (fri_padded_degree_bound maxDegree)"

definition trace_composition_padding_query_raw_fiber_bound :: nat
where
  "trace_composition_padding_query_raw_fiber_bound =
    query_raw_preimage_card_envelope
      trace_composition_padding_query_index_bound"

definition ro_trace_composition_padding_header_query_lists
where
  "ro_trace_composition_padding_header_query_lists M fr trace_roots trace_final
      as dg composition_roots composition_final =
    (if to_nat dg \<le> maxDegree
     then trace_composition_padding_query_lists
       (conceptual_table (channel_for_hash_map M) fr (scale * clength))
       (first_trace_fri_root_prefix_first_table
         (fr, [], trace_composition_header_trace_root fr trace_roots)
         (channel_for_hash_map M))
       (ro_actual_query_composition_candidate
         (ro_trace_composition_header_data fr trace_roots trace_final as dg
           composition_roots composition_final)
         (channel_for_hash_map M))
       as (fri_padded_degree_bound (to_nat dg))
     else {})"

lemma ro_trace_composition_padding_header_query_lists_query_index_update[simp]:
  "ro_trace_composition_padding_header_query_lists
      (fmupd (QueryIndexChallenge c st) y M)
      fr trace_roots trace_final as dg composition_roots composition_final =
    ro_trace_composition_padding_header_query_lists M
      fr trace_roots trace_final as dg composition_roots composition_final"
  unfolding ro_trace_composition_padding_header_query_lists_def
    first_trace_fri_root_prefix_first_table_def
    ro_actual_query_composition_candidate_def
    ro_trace_composition_header_data_def
  by simp

lemma ro_trace_composition_padding_header_query_lists_fresh_update:
  assumes fresh: "fmlookup M x = None"
    and messages_target:
      "set
        (verifier_header_messages fr trace_roots trace_final as dg
          composition_roots composition_final)
        \<subseteq> transcript_absorb_message_values M"
    and no_target: "y \<notin> first_root_relation_drift_targets M x"
  shows
    "ro_trace_composition_padding_header_query_lists (fmupd x y M)
        fr trace_roots trace_final as dg composition_roots composition_final =
      ro_trace_composition_padding_header_query_lists M
        fr trace_roots trace_final as dg composition_roots composition_final"
proof -
  have fr_target: "fr \<in> transcript_absorb_message_values M"
    and trace_roots_target:
      "set trace_roots \<subseteq> transcript_absorb_message_values M"
    and composition_roots_target:
      "set composition_roots \<subseteq> transcript_absorb_message_values M"
    using messages_target
    unfolding verifier_header_messages_def
    by simp_all
  have trace_selected_target:
      "trace_composition_header_trace_root fr trace_roots \<in>
        transcript_absorb_message_values M"
    using fr_target trace_roots_target
    unfolding trace_composition_header_trace_root_def
    by (cases trace_roots) auto
  have original_eq:
      "conceptual_table (channel_for_hash_map (fmupd x y M))
          fr (scale * clength) =
        conceptual_table (channel_for_hash_map M)
          fr (scale * clength)"
    by (rule conceptual_table_fresh_update[
      OF fresh fr_target no_target])
  have first_eq:
      "first_trace_fri_root_prefix_first_table
          (fr, [], trace_composition_header_trace_root fr trace_roots)
          (channel_for_hash_map (fmupd x y M)) =
        first_trace_fri_root_prefix_first_table
          (fr, [], trace_composition_header_trace_root fr trace_roots)
          (channel_for_hash_map M)"
    unfolding first_trace_fri_root_prefix_first_table_def
    using conceptual_table_fresh_update[
      OF fresh trace_selected_target no_target]
    by simp
  have composition_eq:
      "ro_actual_query_composition_candidate
          (ro_trace_composition_header_data fr trace_roots trace_final as dg
            composition_roots composition_final)
          (channel_for_hash_map (fmupd x y M)) =
        ro_actual_query_composition_candidate
          (ro_trace_composition_header_data fr trace_roots trace_final as dg
            composition_roots composition_final)
          (channel_for_hash_map M)"
    by (rule ro_actual_query_composition_candidate_fresh_update[
          OF fresh _ no_target])
      (simp add: ro_trace_composition_header_data_def composition_roots_target)
  show ?thesis
    unfolding ro_trace_composition_padding_header_query_lists_def
    using original_eq first_eq composition_eq
    by simp
qed

lemma trace_composition_padding_query_index_bound_mono:
  assumes degree_bound: "to_nat dg \<le> maxDegree"
  shows
    "trace_composition_query_index_bound_for
        (fri_padded_degree_bound (to_nat dg)) \<le>
      trace_composition_padding_query_index_bound"
proof -
  have padded:
      "fri_padded_degree_bound (to_nat dg) \<le>
        fri_padded_degree_bound maxDegree"
    by (rule fri_padded_degree_bound_mono[OF degree_bound])
  show ?thesis
    unfolding trace_composition_padding_query_index_bound_def
    by (rule trace_composition_query_index_bound_for_mono[OF padded])
qed

lemma ro_trace_composition_padding_header_query_lists_position_card_bound:
  assumes i_bound: "i < rounds"
  shows
    "card
      (query_index_raw_list_position_values
        (ro_trace_composition_padding_header_query_lists M
          fr trace_roots trace_final as dg composition_roots
          composition_final)
        i)
      \<le> trace_composition_padding_query_raw_fiber_bound"
proof -
  have lengths:
      "length (conceptual_table (channel_for_hash_map M) fr (scale * clength)) =
       length (first_trace_fri_root_prefix_first_table
         (fr, [], trace_composition_header_trace_root fr trace_roots)
         (channel_for_hash_map M))"
    by (simp add: first_trace_fri_root_prefix_first_table_def)
  show ?thesis
    unfolding ro_trace_composition_padding_header_query_lists_def
      trace_composition_padding_query_lists_def trace_composition_padding_query_raw_fiber_bound_def
    apply (simp only: if_if_eq_conj)
    apply (rule query_index_raw_list_position_values_guarded_card_bound[
        OF i_bound trace_composition_accepted_indices_subset_query_sample_space])
    subgoal premises condition
      by (rule order_trans[OF trace_composition_accepted_indices_card_bound_for[OF lengths]
          trace_composition_padding_query_index_bound_mono])
        (use condition in blast)+
    done
qed

definition trace_composition_padding_absorbed_query_relation
  :: "(('f protocol_hash_input, 'f) fmap \<Rightarrow>
      'f protocol_hash_input \<Rightarrow> 'f \<Rightarrow> bool)"
where
  "trace_composition_padding_absorbed_query_relation M x y \<longleftrightarrow>
    (let s = channel_for_hash_map M in
      \<not> hash_map_output_collision s \<and>
      PState adversary_initial_state \<notin> hash_map_output_values s \<and>
      (\<exists>fr trace_roots trace_final as dg composition_roots
          composition_final query_chunks raws query_start final j.
        length trace_roots = ceil_log clength \<and>
        length as = length spec \<and>
        length composition_roots = ceil_log (to_nat dg + 1) \<and>
        ro_absorb_lookup_chain s (PState adversary_initial_state)
          (verifier_header_messages fr trace_roots trace_final as dg
            composition_roots composition_final)
          query_start \<and>
        ro_absorb_lookup_chain s query_start
          (List.concat (take j query_chunks)) final \<and>
        length raws = rounds \<and>
        map (\<lambda>raw. index (to_nat raw)) raws \<in>
          ro_trace_composition_padding_header_query_lists M
            fr trace_roots trace_final as dg composition_roots
            composition_final \<and>
        j < rounds \<and>
        x = QueryIndexChallenge j final \<and>
        y = raws ! j))"


lemma trace_composition_padding_absorbed_query_relation_direct_fiber_card_bound:
  "card {y. hash_state_relation_direct_activation
      trace_composition_padding_absorbed_query_relation M x y} \<le> trace_composition_padding_query_raw_fiber_bound"
apply (rule verifier_header_query_certificate_fiber_bound[
      where M=M and key=x and Q=ro_trace_composition_padding_header_query_lists])
  subgoal
    unfolding hash_state_relation_direct_activation_def hash_state_relation_active_def
      trace_composition_padding_absorbed_query_relation_def Let_def
      query_index_raw_list_position_values_def query_index_raw_list_preimage_def
    by (fastforce intro: ro_absorb_lookup_chain_append)
  subgoal by simp
  subgoal by (rule ro_trace_composition_padding_header_query_lists_position_card_bound)
  done


lemma trace_composition_padding_absorbed_query_relation_fresh_update_pullback:
  assumes fresh: "fmlookup M x = None"
    and key_neq: "k \<noteq> x"
    and active_lookup: "fmlookup (fmupd x y M) k = Some z"
    and rel:
      "trace_composition_padding_absorbed_query_relation (fmupd x y M) k z"
    and no_target: "y \<notin> first_root_relation_drift_targets M x"
  shows "trace_composition_padding_absorbed_query_relation M k z"
  using verifier_header_query_certificate_pullback[
    where Q=ro_trace_composition_padding_header_query_lists and header_ok="\<lambda>_ _ _ _ _ _ _. True",
    OF fresh key_neq active_lookup no_target
      ro_trace_composition_padding_header_query_lists_fresh_update[OF fresh _ no_target]] rel
  unfolding trace_composition_padding_absorbed_query_relation_def Let_def
  by simp

lemma trace_composition_padding_absorbed_query_relation_drift_fiber_card_bound:
  assumes fresh: "fmlookup M x = None"
  shows
    "card {y.
      hash_state_relation_drift_activation
        trace_composition_padding_absorbed_query_relation M x y}
      \<le> 5 * card (fmdom' M) + 2"
  unfolding hash_relation_drift_fmap
  by (rule fmap_drift_card_from_pullback[
      OF finite_first_root_relation_drift_targets card_first_root_relation_drift_targets_le])
    (rule trace_composition_padding_absorbed_query_relation_fresh_update_pullback[OF fresh])

lemma trace_composition_padding_bounded_transition_fiber_card_bound:
  assumes fresh: "fmlookup M x = None"
  shows
    "card {y.
      hash_state_relation_transition
        (conditioned_fri_relation_bounded L
          trace_composition_padding_absorbed_query_relation)
        M (fmupd x y M)}
      \<le> trace_composition_padding_query_raw_fiber_bound + (5 * L + 2)"
apply (rule conditioned_fri_bounded_transition_fiber_card_bound[OF fresh])
  subgoal by (rule trace_composition_padding_absorbed_query_relation_direct_fiber_card_bound)
  subgoal premises domain
    by (rule order_trans[OF trace_composition_padding_absorbed_query_relation_drift_fiber_card_bound[OF fresh]])
      (use domain in linarith)
  done

lemma
  wp_ro_checked_staged_transcript_with_query_witnesses_trace_composition_padding_relation:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
  defines "q \<equiv> ro_checked_staged_transcript_hash_query_budget_for budgets"
  shows
    "wp_event
      (ro_checked_staged_transcript_program_with_first_root_and_query_witnesses
        A)
      (hash_state_relation_transition_event
        (conditioned_fri_relation_bounded q
          trace_composition_padding_absorbed_query_relation)
        (HashMap adversary_initial_state))
      adversary_initial_state
      \<le> real
        (q * (trace_composition_padding_query_raw_fiber_bound + (5 * q + 2))) /
        real size"
unfolding q_def
  by (rule wp_ro_checked_staged_transcript_program_with_first_root_and_query_witnesses_adaptive_relation_bound_all_rounds[
        OF wf controlled])
    (rule trace_composition_padding_bounded_transition_fiber_card_bound)

lemma trace_composition_padding_absorbed_query_relation_activeI:
  assumes clean:
      "\<not> hash_map_output_collision (channel_for_hash_map M)"
    and no_initial:
      "PState adversary_initial_state \<notin>
        hash_map_output_values (channel_for_hash_map M)"
    and trace_len: "length trace_roots = ceil_log clength"
    and as_len: "length as = length spec"
    and composition_len:
      "length composition_roots = ceil_log (to_nat dg + 1)"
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
    and member:
      "map (\<lambda>raw. index (to_nat raw)) raws \<in>
        ro_trace_composition_padding_header_query_lists M
          fr trace_roots trace_final as dg composition_roots
          composition_final"
    and j_bound: "j < rounds"
    and lookup:
      "fmlookup M (QueryIndexChallenge j final) = Some (raws ! j)"
  shows
    "hash_state_relation_active
      trace_composition_padding_absorbed_query_relation M
      (QueryIndexChallenge j final) (raws ! j)"
proof -
  have rel:
      "trace_composition_padding_absorbed_query_relation M
        (QueryIndexChallenge j final) (raws ! j)"
    unfolding trace_composition_padding_absorbed_query_relation_def Let_def
    using clean no_initial trace_len as_len composition_len header_chain
      query_chain raws_len member j_bound
    by blast
  show ?thesis
    unfolding hash_state_relation_active_def
    using lookup rel by blast
qed

end

end
