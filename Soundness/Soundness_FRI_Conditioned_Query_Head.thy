(*  Title:      Soundness_FRI_Conditioned_Query_Head.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_Conditioned_Query_Head
  imports
  "Stark.Soundness_FRI_Sampled_Interface" "Stark.Soundness_FRI_Query_List_Prequery" "Stark.Soundness_Query_Index_Modulo_Bounds" "Stark.Soundness_FRI_Conditioned_Builder_Split"
begin

context soundness
begin

definition fri_conditioned_quantitative_residual_query_lists_at
  :: "nat \<Rightarrow> 'f list \<Rightarrow> 'f list \<Rightarrow> 'f \<Rightarrow> 'f protocol_channel \<Rightarrow> nat \<Rightarrow>
      nat list set"
where
  "fri_conditioned_quantitative_residual_query_lists_at d roots challenges
      final_value prefix_state i =
    {qs \<in> fri_query_index_list_space.
      challenges ! i \<notin>
        fri_conditioned_bad_challenges d
          (\<lambda>j _. fri_builder_conceptual_layers roots prefix_state
            final_value ! j)
          i (take i challenges) \<and>
      \<not> fri_table_low_degree_on
        (fri_degree_after i (fri_padded_degree_bound d))
        (fri_canonical_domain_at i)
        (fri_conditioned_layer_table i
          (fri_builder_conceptual_layers roots prefix_state
            final_value ! i)) \<and>
      fri_table_low_degree_on
        (fri_degree_after (Suc i) (fri_padded_degree_bound d))
        (fri_canonical_domain_at (Suc i))
        (fri_conditioned_layer_table (Suc i)
          (fri_builder_conceptual_layers roots prefix_state
            final_value ! Suc i)) \<and>
      qs \<in> fri_conditioned_residual_query_lists roots challenges
        (fri_builder_conceptual_layers roots prefix_state final_value) i}"

lemma fri_builder_conceptual_layers_cover:
  assumes j_bound: "j \<le> length roots"
  shows
    "length (fri_canonical_domain_at j) \<le>
      length (fri_builder_conceptual_layers roots prefix_state
        final_value ! j)"
proof (cases "j < length roots")
  case True
  then show ?thesis
    unfolding fri_builder_conceptual_layers_at[OF True] by simp
next
  case False
  then have j_eq: "j = length roots"
    using j_bound by simp
  show ?thesis
    unfolding j_eq
      fri_builder_conceptual_layers_final[
        of roots prefix_state final_value]
    by simp
qed

definition fri_conditioned_residual_query_list_card_bound :: "nat \<Rightarrow> nat"
where
  "fri_conditioned_residual_query_list_card_bound d =
    (\<Sum>i < ceil_log (Suc d).
      (modulo_preimage_card_envelope query_sample_space_size
        (length (fri_canonical_domain_at (Suc i)))
        (length (fri_canonical_domain_at (Suc i)) - 1)) ^ rounds)"

definition query_list_value_union :: "nat list set \<Rightarrow> nat set"
where
  "query_list_value_union Q = (\<Union>qs \<in> Q. set qs)"

lemma query_list_value_union_subset:
  assumes subset: "Q \<subseteq> fri_query_index_list_space"
  shows "query_list_value_union Q \<subseteq> query_sample_space"
  using subset
  unfolding query_list_value_union_def fri_query_index_list_space_def
  by auto

lemma query_index_raw_list_relation_fiber_bound_by_card:
  assumes subset: "Q \<subseteq> fri_query_index_list_space"
    and card_bound: "card Q \<le> K"
  shows
    "query_index_raw_list_relation_fiber_bound Q \<le>
      rounds *
        query_raw_preimage_card_envelope (rounds * K)"
proof -
  have contained: "query_list_value_union Q \<subseteq> query_sample_space"
    by (rule query_list_value_union_subset[OF subset])
  show ?thesis
    unfolding query_index_raw_list_relation_fiber_bound_def
      query_index_raw_list_position_values_generic
    by (rule sum_card_list_map_coordinate_values_by_card[where E=query_raw_preimage_card_envelope])
      (use finite_subset[OF subset finite_fri_query_index_list_space] subset card_bound
        card_query_index_raw_preimage_le_query_envelope[OF contained]
        query_raw_preimage_card_envelope_mono
        in \<open>auto simp: fri_query_index_list_space_def query_list_value_union_def
          query_index_raw_preimage_def\<close>)
qed

end

end
