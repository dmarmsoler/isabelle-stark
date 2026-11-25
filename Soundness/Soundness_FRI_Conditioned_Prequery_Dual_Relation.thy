(*  Title:      Soundness_FRI_Conditioned_Prequery_Dual_Relation.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_Conditioned_Prequery_Dual_Relation
  imports
  "Deterministic_Evidence.Certified_Challenge_Fibers"
  "Stark.Soundness_FRI_Conditioned_Prequery_Header" "Stark.Soundness_FRI_RO_Actual_Query_Trace_Composition_State_Relation" "Stark.Soundness_FRI_Conditioned_Query_Start" "Stark.Soundness_FRI_Conditioned_Query_Challenge_Dual"
begin

context soundness
begin

definition ro_conditioned_trace_challenge_evidence_at
  :: "(('f protocol_hash_input, 'f) fmap) \<Rightarrow>
      'f \<Rightarrow> 'f list \<Rightarrow> nat \<Rightarrow> 'f \<Rightarrow> bool"
where
  "ro_conditioned_trace_challenge_evidence_at M fr roots i b \<longleftrightarrow>
    i < length roots \<and>
    (\<exists>final.
      ro_absorb_lookup_chain (channel_for_hash_map M)
        (PState adversary_initial_state) (fr # take (Suc i) roots) final \<and>
      fmlookup M (TraceFriChallenge i final) = Some b)"

definition ro_conditioned_composition_challenge_evidence_at
  :: "(('f protocol_hash_input, 'f) fmap) \<Rightarrow>
      'f \<Rightarrow> 'f list \<Rightarrow> 'f \<Rightarrow> 'f list \<Rightarrow> 'f \<Rightarrow> 'f list \<Rightarrow> nat \<Rightarrow>
      'f \<Rightarrow> bool"
where
  "ro_conditioned_composition_challenge_evidence_at M
      fr trace_roots trace_final as dg roots i b \<longleftrightarrow>
    i < length roots \<and>
    (\<exists>final.
      ro_absorb_lookup_chain (channel_for_hash_map M)
        (PState adversary_initial_state)
        (composition_fri_challenge_prefix_messages
          fr trace_roots trace_final as dg roots i)
        final \<and>
      fmlookup M (CompositionFriChallenge i final) = Some b)"

lemma ro_conditioned_trace_challenge_evidence_at_unique:
  assumes left:
      "ro_conditioned_trace_challenge_evidence_at M fr roots i b"
    and right:
      "ro_conditioned_trace_challenge_evidence_at M fr roots i b'"
  shows "b = b'"
  proof -
  obtain p where p: "ro_absorb_lookup_chain (channel_for_hash_map M)
    (PState adversary_initial_state) (fr # take (Suc i) roots) p" "fmlookup M (TraceFriChallenge i p)=Some b"
    using left unfolding ro_conditioned_trace_challenge_evidence_at_def by blast
  obtain q where q: "ro_absorb_lookup_chain (channel_for_hash_map M)
    (PState adversary_initial_state) (fr # take (Suc i) roots) q" "fmlookup M (TraceFriChallenge i q)=Some b'"
    using right unfolding ro_conditioned_trace_challenge_evidence_at_def by blast
  have "p=q" by (rule ro_absorb_lookup_chain_functional[OF p(1) q(1)])
  then show ?thesis using p(2) q(2) by simp
qed


lemma ro_conditioned_composition_challenge_evidence_at_unique:
  assumes left:
      "ro_conditioned_composition_challenge_evidence_at M
        fr trace_roots trace_final as dg roots i b"
    and right:
      "ro_conditioned_composition_challenge_evidence_at M
        fr trace_roots trace_final as dg roots i b'"
  shows "b = b'"
  proof -
  obtain p where p: "ro_absorb_lookup_chain (channel_for_hash_map M)
    (PState adversary_initial_state) (composition_fri_challenge_prefix_messages fr trace_roots trace_final as dg roots i) p" "fmlookup M (CompositionFriChallenge i p)=Some b"
    using left unfolding ro_conditioned_composition_challenge_evidence_at_def by blast
  obtain q where q: "ro_absorb_lookup_chain (channel_for_hash_map M)
    (PState adversary_initial_state) (composition_fri_challenge_prefix_messages fr trace_roots trace_final as dg roots i) q" "fmlookup M (CompositionFriChallenge i q)=Some b'"
    using right unfolding ro_conditioned_composition_challenge_evidence_at_def by blast
  have "p=q" by (rule ro_absorb_lookup_chain_functional[OF p(1) q(1)])
  then show ?thesis using p(2) q(2) by simp
qed


lemma ro_conditioned_trace_challenge_evidence_imp_at:
  assumes evidence:
      "ro_conditioned_trace_challenge_evidence M fr roots challenges"
    and i_bound: "i < length roots"
  shows
    "ro_conditioned_trace_challenge_evidence_at M fr roots i
      (challenges ! i)"
  using evidence i_bound
  unfolding ro_conditioned_trace_challenge_evidence_def
    ro_conditioned_trace_challenge_evidence_at_def
  by blast

lemma ro_conditioned_composition_challenge_evidence_imp_at:
  assumes evidence:
      "ro_conditioned_composition_challenge_evidence M
        fr trace_roots trace_final as dg roots challenges"
    and i_bound: "i < length roots"
  shows
    "ro_conditioned_composition_challenge_evidence_at M
      fr trace_roots trace_final as dg roots i (challenges ! i)"
  using evidence i_bound
  unfolding ro_conditioned_composition_challenge_evidence_def
    ro_conditioned_composition_challenge_evidence_at_def
  by blast

definition ro_conditioned_trace_residual_query_lists_at_value
where
  "ro_conditioned_trace_residual_query_lists_at_value M
      roots b final_value i =
    fri_conditioned_quantitative_residual_query_lists_at_value
      (clength - 1) roots b final_value (channel_for_hash_map M) i"

definition ro_conditioned_composition_residual_query_lists_at_value
where
  "ro_conditioned_composition_residual_query_lists_at_value M
      dg roots b final_value i =
    (if to_nat dg \<le> maxDegree then
      fri_conditioned_quantitative_residual_query_lists_at_value
        (to_nat dg) roots b final_value (channel_for_hash_map M) i
     else {})"

definition ro_conditioned_trace_degenerate_query_lists_at
where
  "ro_conditioned_trace_degenerate_query_lists_at M
      roots final_value i round_idx =
    fri_conditioned_quantitative_degenerate_query_lists_at
      (clength - 1) roots final_value (channel_for_hash_map M)
      i round_idx"

definition ro_conditioned_composition_degenerate_query_lists_at
where
  "ro_conditioned_composition_degenerate_query_lists_at M
      dg roots final_value i round_idx =
    (if to_nat dg \<le> maxDegree then
      fri_conditioned_quantitative_degenerate_query_lists_at
        (to_nat dg) roots final_value (channel_for_hash_map M)
        i round_idx
     else {})"

definition ro_conditioned_trace_challenge_values_at
where
  "ro_conditioned_trace_challenge_values_at M fr roots i =
    {b. ro_conditioned_trace_challenge_evidence_at M fr roots i b}"

definition ro_conditioned_composition_challenge_values_at
where
  "ro_conditioned_composition_challenge_values_at M
      fr trace_roots trace_final as dg roots i =
    {b. ro_conditioned_composition_challenge_evidence_at M
      fr trace_roots trace_final as dg roots i b}"

definition ro_conditioned_trace_residual_query_lists_at
where
  "ro_conditioned_trace_residual_query_lists_at M fr roots final_value i =
    (\<Union>b \<in> ro_conditioned_trace_challenge_values_at M fr roots i.
      ro_conditioned_trace_residual_query_lists_at_value M
        roots b final_value i)"

definition ro_conditioned_composition_residual_query_lists_at
where
  "ro_conditioned_composition_residual_query_lists_at M
      fr trace_roots trace_final as dg roots final_value i =
    (\<Union>b \<in> ro_conditioned_composition_challenge_values_at M
        fr trace_roots trace_final as dg roots i.
      ro_conditioned_composition_residual_query_lists_at_value M
        dg roots b final_value i)"

lemma card_ro_conditioned_trace_residual_query_lists_at:
  assumes roots_len: "length roots = ceil_log clength"
    and i_bound: "i < length roots"
  shows
    "card
      (ro_conditioned_trace_residual_query_lists_at M fr roots
        final_value i) \<le>
      (modulo_preimage_card_envelope query_sample_space_size
        (length (fri_canonical_domain_at (Suc i)))
        (length (fri_canonical_domain_at (Suc i)) - 1)) ^ rounds"
proof -
  obtain N where ep: "clength * scale = 2 ^ N" using eval_domain_length_power by blast
  have count: "length roots = ceil_log (Suc (clength - 1))" using roots_len clength_pos by simp
  have fit: "ceil_log (Suc (clength - 1)) \<le> N"
    using ceil_log_clength_le_eval_power[OF ep] clength_pos by simp
  show ?thesis unfolding ro_conditioned_trace_residual_query_lists_at_def
    apply (rule functional_evidence_union_card_bound)
    subgoal using ro_conditioned_trace_challenge_evidence_at_unique
      by (auto simp: ro_conditioned_trace_challenge_values_at_def)
    subgoal unfolding ro_conditioned_trace_residual_query_lists_at_value_def
        fri_conditioned_quantitative_residual_query_lists_at_value_def Let_def
      by (rule finite_subset[OF _ finite_fri_query_index_list_space]) auto
    subgoal for b unfolding ro_conditioned_trace_residual_query_lists_at_value_def
      by (rule card_fri_conditioned_quantitative_residual_query_lists_at_value[OF ep count fit i_bound])
    done
qed


lemma card_ro_conditioned_composition_residual_query_lists_at:
  assumes roots_len: "length roots = ceil_log (Suc (to_nat dg))"
    and degree_bound: "to_nat dg \<le> maxDegree"
    and i_bound: "i < length roots"
  shows
    "card
      (ro_conditioned_composition_residual_query_lists_at M
        fr trace_roots trace_final as dg roots final_value i) \<le>
      (modulo_preimage_card_envelope query_sample_space_size
        (length (fri_canonical_domain_at (Suc i)))
        (length (fri_canonical_domain_at (Suc i)) - 1)) ^ rounds"
proof -
  obtain N where ep: "clength * scale = 2 ^ N" using eval_domain_length_power by blast
  have fit: "ceil_log (Suc (to_nat dg)) \<le> N"
    by (rule ceil_log_reachable_degree_le_eval_power[OF ep degree_bound])
  show ?thesis unfolding ro_conditioned_composition_residual_query_lists_at_def
    apply (rule functional_evidence_union_card_bound)
    subgoal using ro_conditioned_composition_challenge_evidence_at_unique
      by (auto simp: ro_conditioned_composition_challenge_values_at_def)
    subgoal unfolding ro_conditioned_composition_residual_query_lists_at_value_def
        fri_conditioned_quantitative_residual_query_lists_at_value_def Let_def
      by (rule finite_subset[OF _ finite_fri_query_index_list_space]) auto
    subgoal for b unfolding ro_conditioned_composition_residual_query_lists_at_value_def if_P[OF degree_bound]
      by (rule card_fri_conditioned_quantitative_residual_query_lists_at_value[OF ep roots_len fit i_bound])
    done
qed


definition ro_conditioned_trace_residual_query_lists
where
  "ro_conditioned_trace_residual_query_lists M fr roots final_value =
    (\<Union>i < length roots.
      ro_conditioned_trace_residual_query_lists_at M fr roots
        final_value i)"

definition ro_conditioned_composition_residual_query_lists
where
  "ro_conditioned_composition_residual_query_lists M
      fr trace_roots trace_final as dg roots final_value =
    (\<Union>i < length roots.
      ro_conditioned_composition_residual_query_lists_at M
        fr trace_roots trace_final as dg roots final_value i)"

definition ro_conditioned_combined_residual_query_lists
where
  "ro_conditioned_combined_residual_query_lists M
      fr trace_roots trace_final as dg composition_roots
      composition_final =
    ro_conditioned_trace_residual_query_lists M
        fr trace_roots trace_final \<union>
      ro_conditioned_composition_residual_query_lists M
        fr trace_roots trace_final as dg composition_roots
        composition_final"

lemma ro_conditioned_trace_residual_query_lists_subset:
  "ro_conditioned_trace_residual_query_lists M fr roots final_value \<subseteq>
    fri_query_index_list_space"
  unfolding ro_conditioned_trace_residual_query_lists_def
    ro_conditioned_trace_residual_query_lists_at_def
    ro_conditioned_trace_residual_query_lists_at_value_def
    ro_conditioned_trace_challenge_values_at_def
    fri_conditioned_quantitative_residual_query_lists_at_value_def Let_def
  by auto

lemma ro_conditioned_composition_residual_query_lists_subset:
  "ro_conditioned_composition_residual_query_lists M
      fr trace_roots trace_final as dg roots final_value \<subseteq>
    fri_query_index_list_space"
  unfolding ro_conditioned_composition_residual_query_lists_def
    ro_conditioned_composition_residual_query_lists_at_def
    ro_conditioned_composition_residual_query_lists_at_value_def
    ro_conditioned_composition_challenge_values_at_def
    fri_conditioned_quantitative_residual_query_lists_at_value_def Let_def
  by auto

lemma ro_conditioned_combined_residual_query_lists_subset:
  "ro_conditioned_combined_residual_query_lists M
      fr trace_roots trace_final as dg composition_roots
      composition_final \<subseteq> fri_query_index_list_space"
  unfolding ro_conditioned_combined_residual_query_lists_def
  using ro_conditioned_trace_residual_query_lists_subset
    ro_conditioned_composition_residual_query_lists_subset
  by blast

lemma card_ro_conditioned_trace_residual_query_lists:
  assumes roots_len: "length roots = ceil_log clength"
  shows
    "card
      (ro_conditioned_trace_residual_query_lists M fr roots final_value) \<le>
      fri_conditioned_residual_query_list_card_bound (clength - 1)"
proof -
  have count: "ceil_log (Suc (clength - 1)) = length roots" using roots_len clength_pos by simp
  show ?thesis unfolding ro_conditioned_trace_residual_query_lists_def
      fri_conditioned_residual_query_list_card_bound_def count
    by (rule indexed_union_card_bound)
      (simp, rule card_ro_conditioned_trace_residual_query_lists_at[OF roots_len], simp)
qed


lemma card_ro_conditioned_composition_residual_query_lists:
  assumes roots_len: "length roots = ceil_log (Suc (to_nat dg))"
    and degree_bound: "to_nat dg \<le> maxDegree"
  shows
    "card
      (ro_conditioned_composition_residual_query_lists M
        fr trace_roots trace_final as dg roots final_value) \<le>
      fri_conditioned_residual_query_list_card_bound (to_nat dg)"
  unfolding ro_conditioned_composition_residual_query_lists_def
    fri_conditioned_residual_query_list_card_bound_def roots_len[symmetric]
  by (rule indexed_union_card_bound)
    (simp, rule card_ro_conditioned_composition_residual_query_lists_at[OF roots_len degree_bound], simp)


lemma card_ro_conditioned_combined_residual_query_lists:
  assumes trace_len: "length trace_roots = ceil_log clength"
    and composition_len:
      "length composition_roots = ceil_log (Suc (to_nat dg))"
    and degree_bound: "to_nat dg \<le> maxDegree"
  shows
    "card
      (ro_conditioned_combined_residual_query_lists M
        fr trace_roots trace_final as dg composition_roots
        composition_final) \<le>
      fri_conditioned_residual_query_list_card_bound (clength - 1) +
        fri_conditioned_residual_query_list_card_bound maxDegree"
  unfolding ro_conditioned_combined_residual_query_lists_def
  by (rule order_trans[OF card_Un_le add_mono[
    OF card_ro_conditioned_trace_residual_query_lists[OF trace_len]
      order_trans[OF card_ro_conditioned_composition_residual_query_lists[OF composition_len degree_bound]
        fri_conditioned_residual_query_list_card_bound_mono[OF degree_bound]]]])

lemma
  ro_conditioned_combined_residual_query_lists_relation_fiber_bound:
  assumes trace_len: "length trace_roots = ceil_log clength"
    and composition_len:
      "length composition_roots = ceil_log (Suc (to_nat dg))"
    and degree_bound: "to_nat dg \<le> maxDegree"
  shows
    "query_index_raw_list_relation_fiber_bound
      (ro_conditioned_combined_residual_query_lists M
        fr trace_roots trace_final as dg composition_roots
        composition_final) \<le>
      rounds *
        query_raw_preimage_card_envelope
          (rounds *
            (fri_conditioned_residual_query_list_card_bound (clength - 1) +
             fri_conditioned_residual_query_list_card_bound maxDegree))"
  by (rule query_index_raw_list_relation_fiber_bound_by_card[
    OF ro_conditioned_combined_residual_query_lists_subset
      card_ro_conditioned_combined_residual_query_lists[OF trace_len composition_len degree_bound]])

definition ro_conditioned_trace_degenerate_raw_values
where
  "ro_conditioned_trace_degenerate_raw_values M roots final_value =
    (\<Union>i < length roots.
      fri_conditioned_quantitative_degenerate_raw_values_at
        (clength - 1) roots final_value (channel_for_hash_map M) i)"

definition ro_conditioned_composition_degenerate_raw_values
where
  "ro_conditioned_composition_degenerate_raw_values M
      dg roots final_value =
    (if to_nat dg \<le> maxDegree then
      (\<Union>i < length roots.
        fri_conditioned_quantitative_degenerate_raw_values_at
          (to_nat dg) roots final_value (channel_for_hash_map M) i)
     else {})"

definition ro_conditioned_combined_degenerate_raw_values
where
  "ro_conditioned_combined_degenerate_raw_values M
      trace_roots trace_final dg composition_roots composition_final =
    ro_conditioned_trace_degenerate_raw_values M
        trace_roots trace_final \<union>
      ro_conditioned_composition_degenerate_raw_values M
        dg composition_roots composition_final"

lemma card_ro_conditioned_trace_degenerate_raw_values:
  assumes roots_len: "length roots = ceil_log clength"
  shows
    "card
      (ro_conditioned_trace_degenerate_raw_values M roots final_value) \<le>
      fri_conditioned_degenerate_raw_value_card_bound (clength - 1)"
proof -
  obtain N where ep: "clength * scale = 2 ^ N" using eval_domain_length_power by blast
  have count: "length roots = ceil_log (Suc (clength - 1))" using roots_len clength_pos by simp
  have fit: "ceil_log (Suc (clength - 1)) \<le> N"
    using ceil_log_clength_le_eval_power[OF ep] clength_pos by simp
  show ?thesis unfolding ro_conditioned_trace_degenerate_raw_values_def
      fri_conditioned_degenerate_raw_value_card_bound_def count[symmetric]
    by (rule indexed_union_card_bound)
      (simp, rule card_fri_conditioned_quantitative_degenerate_raw_values_at[OF ep count fit], simp)
qed


lemma card_ro_conditioned_composition_degenerate_raw_values:
  assumes roots_len: "length roots = ceil_log (Suc (to_nat dg))"
    and degree_bound: "to_nat dg \<le> maxDegree"
  shows
    "card
      (ro_conditioned_composition_degenerate_raw_values M
        dg roots final_value) \<le>
      fri_conditioned_degenerate_raw_value_card_bound (to_nat dg)"
proof -
  obtain N where ep: "clength * scale = 2 ^ N" using eval_domain_length_power by blast
  have fit: "ceil_log (Suc (to_nat dg)) \<le> N"
    by (rule ceil_log_reachable_degree_le_eval_power[OF ep degree_bound])
  show ?thesis unfolding ro_conditioned_composition_degenerate_raw_values_def if_P[OF degree_bound]
      fri_conditioned_degenerate_raw_value_card_bound_def roots_len[symmetric]
    by (rule indexed_union_card_bound)
      (simp, rule card_fri_conditioned_quantitative_degenerate_raw_values_at[OF ep roots_len fit], simp)
qed


lemma card_ro_conditioned_combined_degenerate_raw_values:
  assumes trace_len: "length trace_roots = ceil_log clength"
    and composition_len:
      "length composition_roots = ceil_log (Suc (to_nat dg))"
    and degree_bound: "to_nat dg \<le> maxDegree"
  shows
    "card
      (ro_conditioned_combined_degenerate_raw_values M
        trace_roots trace_final dg composition_roots composition_final) \<le>
      fri_conditioned_degenerate_raw_value_card_bound (clength - 1) +
        fri_conditioned_degenerate_raw_value_card_bound maxDegree"
  unfolding ro_conditioned_combined_degenerate_raw_values_def
  by (rule order_trans[OF card_Un_le add_mono[
    OF card_ro_conditioned_trace_degenerate_raw_values[OF trace_len]
      order_trans[OF card_ro_conditioned_composition_degenerate_raw_values[OF composition_len degree_bound]
        fri_conditioned_degenerate_raw_value_card_bound_mono[OF degree_bound]]]])

lemma fri_conditioned_quantitative_degenerate_query_list_raw_value:
  fixes prefix_state :: "'f protocol_channel"
  assumes eval_power: "clength * scale = 2 ^ N"
    and round_count: "length roots = ceil_log (Suc d)"
    and rounds_le: "ceil_log (Suc d) \<le> N"
    and i_bound: "i < length roots"
    and qs:
      "query_idxs \<in>
        fri_conditioned_quantitative_degenerate_query_lists_at d roots
          final_value prefix_state i round_idx"
    and raw_index:
      "index (to_nat raw) = query_idxs ! round_idx"
  shows
    "raw \<in> fri_conditioned_quantitative_degenerate_raw_values_at d roots
      final_value prefix_state i"
proof -
  let ?layers =
    "fri_builder_conceptual_layers roots prefix_state final_value"
  have transition:
      "\<not> fri_table_low_degree_on
        (fri_degree_after i (fri_padded_degree_bound d))
        (fri_canonical_domain_at i)
        (fri_conditioned_layer_table i (?layers ! i)) \<and>
       fri_table_low_degree_on
        (fri_degree_after (Suc i) (fri_padded_degree_bound d))
        (fri_canonical_domain_at (Suc i))
        (fri_conditioned_layer_table (Suc i) (?layers ! Suc i))"
    using qs
    unfolding fri_conditioned_quantitative_degenerate_query_lists_at_def
      Let_def
    by blast
  have round_bound: "round_idx < length query_idxs"
    using qs
    unfolding fri_conditioned_quantitative_degenerate_query_lists_at_def
      Let_def
    by blast
  have qs_space: "set query_idxs \<subseteq> query_sample_space"
    using qs
    unfolding fri_conditioned_quantitative_degenerate_query_lists_at_def
      fri_query_index_list_space_def Let_def
    by blast
  have query_mem: "query_idxs ! round_idx \<in> set query_idxs"
    by (rule nth_mem[OF round_bound])
  have query_space: "query_idxs ! round_idx \<in> query_sample_space"
    using qs_space query_mem by blast
  have agreement:
      "fri_evidence_next_idx roots query_idxs round_idx i \<in>
        fri_conditioned_degenerate_agreement_indices i
          (?layers ! i) (?layers ! Suc i)"
    using qs
    unfolding fri_conditioned_quantitative_degenerate_query_lists_at_def
      Let_def
    by blast
  have roots_le: "length roots \<le> N"
    using round_count rounds_le by simp
  have evidence_at:
      "fri_evidence_next_idx roots query_idxs round_idx i =
        query_idxs ! round_idx mod
          length (fri_canonical_domain_at (Suc i))"
    by (rule fri_evidence_next_idx_at[
      OF eval_power roots_le i_bound round_bound])
  have index_in:
      "index (to_nat raw) \<in>
        fri_conditioned_query_indices roots i
          (fri_conditioned_degenerate_agreement_indices i
            (?layers ! i) (?layers ! Suc i))"
    unfolding fri_conditioned_query_indices_def
    using raw_index query_space agreement evidence_at
    by simp
  show ?thesis
    unfolding
      fri_conditioned_quantitative_degenerate_raw_values_at_def
      Let_def if_P[OF transition] query_index_raw_preimage_def
    using index_in by simp
qed

definition ro_conditioned_residual_absorbed_query_relation
  :: "(('f protocol_hash_input, 'f) fmap \<Rightarrow>
      'f protocol_hash_input \<Rightarrow> 'f \<Rightarrow> bool)"
where
  "ro_conditioned_residual_absorbed_query_relation M x y \<longleftrightarrow>
    (let s = channel_for_hash_map M in
      \<not> hash_map_output_collision s \<and>
      PState adversary_initial_state \<notin> hash_map_output_values s \<and>
      (\<exists>fr trace_roots trace_final as dg
          composition_roots composition_final
          query_chunks raws query_start final j.
        length trace_roots = ceil_log clength \<and>
        length as = length spec \<and>
        length composition_roots = ceil_log (Suc (to_nat dg)) \<and>
        to_nat dg \<le> maxDegree \<and>
        ro_absorb_lookup_chain s (PState adversary_initial_state)
          (verifier_header_messages fr trace_roots trace_final as dg
            composition_roots composition_final)
          query_start \<and>
        ro_absorb_lookup_chain s query_start
          (List.concat (take j query_chunks)) final \<and>
        length raws = rounds \<and>
        map (\<lambda>raw. index (to_nat raw)) raws \<in>
          ro_conditioned_combined_residual_query_lists M
            fr trace_roots trace_final as dg composition_roots
            composition_final \<and>
        j < rounds \<and>
        x = QueryIndexChallenge j final \<and>
        y = raws ! j))"

lemma ro_conditioned_residual_absorbed_query_relationD:
  assumes rel:
    "ro_conditioned_residual_absorbed_query_relation M x y"
  obtains fr trace_roots trace_final as dg
      composition_roots composition_final
      query_chunks raws query_start final j where
    "\<not> hash_map_output_collision (channel_for_hash_map M)"
    "PState adversary_initial_state \<notin>
      hash_map_output_values (channel_for_hash_map M)"
    "length trace_roots = ceil_log clength"
    "length as = length spec"
    "length composition_roots = ceil_log (Suc (to_nat dg))"
    "to_nat dg \<le> maxDegree"
    "ro_absorb_lookup_chain (channel_for_hash_map M)
      (PState adversary_initial_state)
      (verifier_header_messages fr trace_roots trace_final as dg
        composition_roots composition_final)
      query_start"
    "ro_absorb_lookup_chain (channel_for_hash_map M) query_start
      (List.concat (take j query_chunks)) final"
    "length raws = rounds"
    "map (\<lambda>raw. index (to_nat raw)) raws \<in>
      ro_conditioned_combined_residual_query_lists M
        fr trace_roots trace_final as dg composition_roots
        composition_final"
    "j < rounds"
    "x = QueryIndexChallenge j final"
    "y = raws ! j"
  using rel
  unfolding ro_conditioned_residual_absorbed_query_relation_def Let_def
  by blast

definition ro_conditioned_residual_query_raw_relation_fiber_bound :: nat
where
  "ro_conditioned_residual_query_raw_relation_fiber_bound =
    rounds *
      query_raw_preimage_card_envelope
        (rounds *
          (fri_conditioned_residual_query_list_card_bound (clength - 1) +
           fri_conditioned_residual_query_list_card_bound maxDegree))"

lemma transcript_absorb_lookup_query_index_update[simp]:
  "fmlookup
      (HashMap
        (channel_for_hash_map
          (fmupd (QueryIndexChallenge c st) y M)))
      (TranscriptAbsorb i message) =
    fmlookup (HashMap (channel_for_hash_map M))
      (TranscriptAbsorb i message)"
  unfolding channel_for_hash_map_def by simp

lemma ro_conditioned_residual_absorbed_query_relation_direct_fiber_card_bound:
  "card {y.
      hash_state_relation_direct_activation
        ro_conditioned_residual_absorbed_query_relation M x y}
    \<le> ro_conditioned_residual_query_raw_relation_fiber_bound"
proof (rule verifier_header_certificate_fiber_bound[
    where header_ok="\<lambda>fr trs tf as dg crs cf. to_nat dg \<le> maxDegree"
    and B="\<lambda>M fr trs tf as dg crs cf j. query_index_raw_list_position_values (ro_conditioned_combined_residual_query_lists M fr trs tf as dg crs cf) j"])
  fix y assume "y \<in> {y. hash_state_relation_direct_activation ro_conditioned_residual_absorbed_query_relation M x y}"
  then have rel: "ro_conditioned_residual_absorbed_query_relation (fmupd x y M) x y"
    unfolding hash_state_relation_direct_activation_def hash_state_relation_active_def by blast
  show "\<exists>fr trs tf as dg crs cf suffix final j.
      \<not> hash_map_output_collision (channel_for_hash_map (fmupd x y M)) \<and>
      PState adversary_initial_state \<notin> hash_map_output_values (channel_for_hash_map (fmupd x y M)) \<and>
      to_nat dg \<le> maxDegree \<and>
      length trs = ceil_log clength \<and> length as = length spec \<and>
      length crs = ceil_log (to_nat dg + 1) \<and>
      ro_absorb_lookup_chain (channel_for_hash_map (fmupd x y M))
        (PState adversary_initial_state)
        (verifier_header_messages fr trs tf as dg crs cf @ suffix) final \<and>
      j < rounds \<and> x = QueryIndexChallenge j final \<and>
      y \<in> query_index_raw_list_position_values (ro_conditioned_combined_residual_query_lists (fmupd x y M) fr trs tf as dg crs cf) j"
    using rel unfolding ro_conditioned_residual_absorbed_query_relation_def Let_def
      query_index_raw_list_position_values_def query_index_raw_list_preimage_def
    by (fastforce intro: ro_absorb_lookup_chain_append)
next
  show "\<And>j st y fr trs tf as dg crs cf i.
      query_index_raw_list_position_values (ro_conditioned_combined_residual_query_lists (fmupd (QueryIndexChallenge j st) y M) fr trs tf as dg crs cf) i =
      query_index_raw_list_position_values (ro_conditioned_combined_residual_query_lists M fr trs tf as dg crs cf) i"
    by (simp add: ro_conditioned_combined_residual_query_lists_def
      ro_conditioned_trace_residual_query_lists_def ro_conditioned_composition_residual_query_lists_def
      ro_conditioned_trace_residual_query_lists_at_def ro_conditioned_composition_residual_query_lists_at_def
      ro_conditioned_trace_challenge_values_at_def ro_conditioned_composition_challenge_values_at_def
      ro_conditioned_trace_challenge_evidence_at_def ro_conditioned_composition_challenge_evidence_at_def
      ro_conditioned_trace_residual_query_lists_at_value_def ro_conditioned_composition_residual_query_lists_at_value_def
      fri_conditioned_quantitative_residual_query_lists_at_value_def fri_builder_conceptual_layers_def)
next
  show "\<And>fr trs tf as dg crs cf j. to_nat dg \<le> maxDegree \<Longrightarrow> j < rounds \<Longrightarrow>
      length trs = ceil_log clength \<Longrightarrow> length as = length spec \<Longrightarrow>
      length crs = ceil_log (to_nat dg + 1) \<Longrightarrow>
      card (query_index_raw_list_position_values (ro_conditioned_combined_residual_query_lists M fr trs tf as dg crs cf) j) \<le> ro_conditioned_residual_query_raw_relation_fiber_bound"
  proof -
    fix fr tf dg cf :: 'f and trs as crs :: "'f list" and j :: nat
    assume degree: "to_nat dg \<le> maxDegree" and j: "j < rounds"
      and lens: "length trs = ceil_log clength" "length as = length spec"
        "length crs = ceil_log (to_nat dg + 1)"
    let ?Q = "ro_conditioned_combined_residual_query_lists M fr trs tf as dg crs cf"
    have position: "card (query_index_raw_list_position_values ?Q j) \<le>
        query_index_raw_list_relation_fiber_bound ?Q"
      unfolding query_index_raw_list_relation_fiber_bound_def
      by (rule member_le_sum) (use j in simp_all)
    have total: "query_index_raw_list_relation_fiber_bound ?Q \<le>
        ro_conditioned_residual_query_raw_relation_fiber_bound"
      unfolding ro_conditioned_residual_query_raw_relation_fiber_bound_def
      by (rule ro_conditioned_combined_residual_query_lists_relation_fiber_bound)
        (use lens degree in simp_all)
    show "card (query_index_raw_list_position_values ?Q j) \<le>
        ro_conditioned_residual_query_raw_relation_fiber_bound"
      by (rule order_trans[OF position total])
  qed
qed

definition ro_conditioned_degenerate_absorbed_query_relation
  :: "(('f protocol_hash_input, 'f) fmap \<Rightarrow>
      'f protocol_hash_input \<Rightarrow> 'f \<Rightarrow> bool)"
where
  "ro_conditioned_degenerate_absorbed_query_relation M x y \<longleftrightarrow>
    (let s = channel_for_hash_map M in
      \<not> hash_map_output_collision s \<and>
      PState adversary_initial_state \<notin> hash_map_output_values s \<and>
      (\<exists>fr trace_roots trace_final as dg
          composition_roots composition_final
          query_chunks raws query_start final j.
        length trace_roots = ceil_log clength \<and>
        length as = length spec \<and>
        length composition_roots = ceil_log (Suc (to_nat dg)) \<and>
        to_nat dg \<le> maxDegree \<and>
        ro_absorb_lookup_chain s (PState adversary_initial_state)
          (verifier_header_messages fr trace_roots trace_final as dg
            composition_roots composition_final)
          query_start \<and>
        ro_absorb_lookup_chain s query_start
          (List.concat (take j query_chunks)) final \<and>
        length raws = rounds \<and>
        ((\<exists>i < length trace_roots.
            map (\<lambda>raw. index (to_nat raw)) raws \<in>
              ro_conditioned_trace_degenerate_query_lists_at M
                trace_roots trace_final i j) \<or>
         (\<exists>i < length composition_roots.
            map (\<lambda>raw. index (to_nat raw)) raws \<in>
              ro_conditioned_composition_degenerate_query_lists_at M
                dg composition_roots composition_final i j)) \<and>
        j < rounds \<and>
        x = QueryIndexChallenge j final \<and>
        y = raws ! j))"

lemma ro_conditioned_degenerate_absorbed_query_relationD:
  assumes rel:
    "ro_conditioned_degenerate_absorbed_query_relation M x y"
  obtains fr trace_roots trace_final as dg
      composition_roots composition_final
      query_chunks raws query_start final j where
    "\<not> hash_map_output_collision (channel_for_hash_map M)"
    "PState adversary_initial_state \<notin>
      hash_map_output_values (channel_for_hash_map M)"
    "length trace_roots = ceil_log clength"
    "length as = length spec"
    "length composition_roots = ceil_log (Suc (to_nat dg))"
    "to_nat dg \<le> maxDegree"
    "ro_absorb_lookup_chain (channel_for_hash_map M)
      (PState adversary_initial_state)
      (verifier_header_messages fr trace_roots trace_final as dg
        composition_roots composition_final)
      query_start"
    "ro_absorb_lookup_chain (channel_for_hash_map M) query_start
      (List.concat (take j query_chunks)) final"
    "length raws = rounds"
    "(\<exists>i < length trace_roots.
        map (\<lambda>raw. index (to_nat raw)) raws \<in>
          ro_conditioned_trace_degenerate_query_lists_at M
            trace_roots trace_final i j) \<or>
     (\<exists>i < length composition_roots.
        map (\<lambda>raw. index (to_nat raw)) raws \<in>
          ro_conditioned_composition_degenerate_query_lists_at M
            dg composition_roots composition_final i j)"
    "j < rounds"
    "x = QueryIndexChallenge j final"
    "y = raws ! j"
  using rel
  unfolding ro_conditioned_degenerate_absorbed_query_relation_def Let_def
  by blast

lemma ro_conditioned_trace_degenerate_query_raw_value:
  assumes roots_len: "length roots = ceil_log clength"
    and i_bound: "i < length roots"
    and degenerate:
      "map (\<lambda>raw. index (to_nat raw)) raws \<in>
        ro_conditioned_trace_degenerate_query_lists_at M
          roots final_value i round_idx"
    and raws_len: "length raws = rounds"
    and round_bound: "round_idx < rounds"
  shows
    "raws ! round_idx \<in>
      ro_conditioned_trace_degenerate_raw_values M roots final_value"
proof -
  obtain N where ep: "clength * scale = 2 ^ N" using eval_domain_length_power by blast
  have count: "length roots = ceil_log (Suc (clength - 1))"
    using roots_len clength_pos by simp
  have fit: "ceil_log (Suc (clength - 1)) \<le> N"
    using ceil_log_clength_le_eval_power[OF ep] clength_pos by simp
  have raw: "raws ! round_idx \<in>
    fri_conditioned_quantitative_degenerate_raw_values_at (clength - 1) roots final_value
      (channel_for_hash_map M) i"
    by (rule fri_conditioned_quantitative_degenerate_query_list_raw_value[
        OF ep count fit i_bound])
      (use degenerate in \<open>simp add: ro_conditioned_trace_degenerate_query_lists_at_def\<close>,
       use raws_len round_bound in \<open>simp\<close>)
  show ?thesis using raw i_bound
    by (auto simp: ro_conditioned_trace_degenerate_raw_values_def)
qed


lemma ro_conditioned_composition_degenerate_query_raw_value:
  assumes roots_len: "length roots = ceil_log (Suc (to_nat dg))"
    and degree_bound: "to_nat dg \<le> maxDegree"
    and i_bound: "i < length roots"
    and degenerate:
      "map (\<lambda>raw. index (to_nat raw)) raws \<in>
        ro_conditioned_composition_degenerate_query_lists_at M
          dg roots final_value i round_idx"
    and raws_len: "length raws = rounds"
    and round_bound: "round_idx < rounds"
  shows
    "raws ! round_idx \<in>
      ro_conditioned_composition_degenerate_raw_values M
        dg roots final_value"
proof -
  obtain N where ep: "clength * scale = 2 ^ N" using eval_domain_length_power by blast
  have fit: "ceil_log (Suc (to_nat dg)) \<le> N"
    by (rule ceil_log_reachable_degree_le_eval_power[OF ep degree_bound])
  have raw: "raws ! round_idx \<in>
    fri_conditioned_quantitative_degenerate_raw_values_at (to_nat dg) roots final_value
      (channel_for_hash_map M) i"
    by (rule fri_conditioned_quantitative_degenerate_query_list_raw_value[
        OF ep roots_len fit i_bound])
      (use degenerate degree_bound in \<open>simp add: ro_conditioned_composition_degenerate_query_lists_at_def\<close>,
       use raws_len round_bound in \<open>simp\<close>)
  show ?thesis using raw i_bound
    by (auto simp: ro_conditioned_composition_degenerate_raw_values_def degree_bound)
qed


definition ro_conditioned_degenerate_query_raw_relation_fiber_bound :: nat
where
  "ro_conditioned_degenerate_query_raw_relation_fiber_bound =
    fri_conditioned_degenerate_raw_value_card_bound (clength - 1) +
    fri_conditioned_degenerate_raw_value_card_bound maxDegree"

lemma ro_conditioned_degenerate_absorbed_query_relation_direct_fiber_card_bound:
  "card {y.
      hash_state_relation_direct_activation
        ro_conditioned_degenerate_absorbed_query_relation M x y}
    \<le> ro_conditioned_degenerate_query_raw_relation_fiber_bound"
  apply (rule verifier_header_certificate_fiber_bound[
    where key=x and M=M and header_ok="\<lambda>fr trs tf as dg crs cf. to_nat dg \<le> maxDegree"
    and B="\<lambda>M fr trs tf as dg crs cf j. ro_conditioned_combined_degenerate_raw_values M trs tf dg crs cf"])
  subgoal for y
    unfolding hash_state_relation_direct_activation_def hash_state_relation_active_def
    by (fastforce simp: ro_conditioned_combined_degenerate_raw_values_def
      elim!: ro_conditioned_degenerate_absorbed_query_relationD
      intro: ro_absorb_lookup_chain_append
        ro_conditioned_trace_degenerate_query_raw_value
        ro_conditioned_composition_degenerate_query_raw_value)
  subgoal
    by (simp add: ro_conditioned_combined_degenerate_raw_values_def
      ro_conditioned_trace_degenerate_raw_values_def ro_conditioned_composition_degenerate_raw_values_def
      fri_conditioned_quantitative_degenerate_raw_values_at_def fri_builder_conceptual_layers_def)
  subgoal
    unfolding ro_conditioned_degenerate_query_raw_relation_fiber_bound_def
    by (rule card_ro_conditioned_combined_degenerate_raw_values) simp_all
  done

definition ro_conditioned_augmented_absorbed_query_relation
  :: "(('f protocol_hash_input, 'f) fmap \<Rightarrow>
      'f protocol_hash_input \<Rightarrow> 'f \<Rightarrow> bool)"
where
  "ro_conditioned_augmented_absorbed_query_relation M x y \<longleftrightarrow>
    ro_conditioned_residual_absorbed_query_relation M x y \<or>
    ro_conditioned_degenerate_absorbed_query_relation M x y"

definition ro_conditioned_augmented_query_raw_relation_fiber_bound :: nat
where
  "ro_conditioned_augmented_query_raw_relation_fiber_bound =
    ro_conditioned_residual_query_raw_relation_fiber_bound +
    ro_conditioned_degenerate_query_raw_relation_fiber_bound"

lemma ro_conditioned_augmented_absorbed_query_relation_direct_fiber_card_bound:
  "card {y.
      hash_state_relation_direct_activation
        ro_conditioned_augmented_absorbed_query_relation M x y}
    \<le> ro_conditioned_augmented_query_raw_relation_fiber_bound"
proof -
  let ?A =
    "{y. hash_state_relation_direct_activation
      ro_conditioned_residual_absorbed_query_relation M x y}"
  let ?B =
    "{y. hash_state_relation_direct_activation
      ro_conditioned_degenerate_absorbed_query_relation M x y}"
  have subset:
      "{y.
        hash_state_relation_direct_activation
          ro_conditioned_augmented_absorbed_query_relation M x y}
        \<subseteq> ?A \<union> ?B"
    unfolding hash_state_relation_direct_activation_def
      hash_state_relation_active_def
      ro_conditioned_augmented_absorbed_query_relation_def
    by blast
  have finite_union: "finite (?A \<union> ?B)" by simp
  have card_subset:
      "card {y.
        hash_state_relation_direct_activation
          ro_conditioned_augmented_absorbed_query_relation M x y}
        \<le> card (?A \<union> ?B)"
    by (rule card_mono[OF finite_union subset])
  have union_le: "card (?A \<union> ?B) \<le> card ?A + card ?B"
    by (rule card_Un_le)
  have residual:
      "card ?A \<le> ro_conditioned_residual_query_raw_relation_fiber_bound"
    by (rule
      ro_conditioned_residual_absorbed_query_relation_direct_fiber_card_bound)
  have degenerate:
      "card ?B \<le> ro_conditioned_degenerate_query_raw_relation_fiber_bound"
    by (rule
      ro_conditioned_degenerate_absorbed_query_relation_direct_fiber_card_bound)
  show ?thesis
    unfolding ro_conditioned_augmented_query_raw_relation_fiber_bound_def
    by (rule order_trans[OF card_subset])
      (rule order_trans[OF union_le], use residual degenerate in simp)
qed

end

end
