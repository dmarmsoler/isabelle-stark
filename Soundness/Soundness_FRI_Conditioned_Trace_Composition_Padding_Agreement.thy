(*  Title:      Soundness_FRI_Conditioned_Trace_Composition_Padding_Agreement.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_Conditioned_Trace_Composition_Padding_Agreement
  imports
  "Stark.Soundness_FRI_Conditioned_Composition_Padding_Agreement"
begin

context soundness
begin

definition trace_composition_query_index_bound_for :: "nat \<Rightarrow> nat"
where
  "trace_composition_query_index_bound_for d =
    (query_agreement_bound_for d +
      (powers - 1) * query_sample_space_size +
      (\<Sum>k \<in> {1..<powers}. k * scale)) div powers"

lemma trace_composition_accepted_indices_card_bound_semantic_for:
  assumes lengths: "length original = length candidate"
    and trace_low: "trace_table_low_degree candidate"
    and composition_low:
      "composition_table_low_degree composition_degree_bound composition"
    and composition_bad:
      "\<not> composition_table_low_degree maxDegree composition"
  shows
    "card (trace_composition_accepted_indices
        original candidate composition as) \<le>
      query_agreement_bound_for composition_degree_bound +
        (\<Sum>k \<in> {1..<powers}.
          ((query_sample_space_size -
            card (trace_table_base_agreement_indices original candidate)) +
            k * scale))"
proof -
  have count:
      "card (trace_composition_accepted_indices original candidate composition as) \<le>
        card (query_agreement_indices candidate composition as) +
        card (trace_power_boundary_indices original candidate)"
    by (rule order_trans[OF card_mono[
      OF _ trace_composition_accepted_indices_subset[OF lengths]] card_Un_le])
      (auto simp: query_agreement_indices_def query_sample_space_def intro:
        finite_subset[OF trace_power_boundary_indices_subset_query_sample_space
          finite_query_sample_space])
  show ?thesis
    by (rule order_trans[OF count add_mono[
      OF query_agreement_indices_card_bound_for_if_composition_not_low_max[OF trace_low composition_low composition_bad]
        trace_power_boundary_indices_card_bound]])
qed

lemma trace_composition_accepted_indices_card_bound_for:
  assumes lengths: "length original = length candidate"
    and trace_low: "trace_table_low_degree candidate"
    and composition_low:
      "composition_table_low_degree composition_degree_bound composition"
    and composition_bad:
      "\<not> composition_table_low_degree maxDegree composition"
  shows
    "card (trace_composition_accepted_indices
        original candidate composition as) \<le>
      trace_composition_query_index_bound_for composition_degree_bound"
proof -
  have space:
      "card (trace_table_base_agreement_indices original candidate) \<le>
        query_sample_space_size"
    using card_mono[OF finite_query_sample_space,
      where A="trace_table_base_agreement_indices original candidate"]
    by (auto simp: trace_table_base_agreement_indices_def)
  show ?thesis
    unfolding trace_composition_query_index_bound_for_def
    by (rule nat_averaged_complement_bound[where t="\<lambda>k. k*scale",
      OF powers_pos trace_composition_accepted_indices_card_le_base_agreement space
        trace_composition_accepted_indices_card_bound_semantic_for[OF lengths trace_low composition_low composition_bad]])
qed

definition trace_composition_padding_query_lists
where
  "trace_composition_padding_query_lists original candidate composition as d =
    (if trace_table_low_degree candidate \<and>
        composition_table_low_degree d composition \<and>
        \<not> composition_table_low_degree maxDegree composition
     then query_index_lists_over
       (trace_composition_accepted_indices original candidate composition as)
     else {})"

end

end
