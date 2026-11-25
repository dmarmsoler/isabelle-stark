(*  Title:      Soundness_FRI_Robust_Conceptual_Split.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_Robust_Conceptual_Split
  imports
  "Stark.Soundness_FRI_Robust_Multiround" "Stark.Soundness_FRI_Conditioned_Query_Fiber" "Stark.Soundness_FRI_Sampled_Interface"
begin

context soundness
begin

lemma fri_table_low_degree_distance_zero:
  assumes low: "fri_table_low_degree_on d fri_dom table"
  shows "fri_rs_distance_to_code d fri_dom (nth table) = 0"
proof -
  have word: "nth table \<in> fri_rs_code_functions d fri_dom"
    using low
    unfolding fri_table_low_degree_on_def
      fri_rs_code_functions_def fri_rs_code_tables_def
    by blast
  have upper:
      "fri_rs_distance_to_code d fri_dom (nth table) \<le>
        card (code_disagreement_indices
          {..<length fri_dom} (nth table) (nth table))"
    by (rule fri_rs_distance_to_code_le[OF word])
  have
      "card (code_disagreement_indices
        {..<length fri_dom} (nth table) (nth table)) = 0"
    unfolding code_disagreement_indices_def by simp
  then show ?thesis
    using upper by simp
qed

definition fri_robust_conditioned_agreement_indices ::
  "'f list \<Rightarrow> 'f list list \<Rightarrow> nat \<Rightarrow> nat set"
where
  "fri_robust_conditioned_agreement_indices challenges layers i =
    fri_fold_next_agreement_indices
      (challenges ! i) (length (fri_canonical_domain_at i))
      (fri_canonical_domain_at i)
      (fri_conditioned_layer_table i (layers ! i))
      (fri_conditioned_layer_table (Suc i) (layers ! Suc i))"

definition fri_robust_conditioned_residual_query_lists ::
  "'f list \<Rightarrow> 'f list \<Rightarrow> 'f list list \<Rightarrow>
    nat \<Rightarrow> nat list set"
where
  "fri_robust_conditioned_residual_query_lists roots challenges layers i =
    {qs. \<forall>round_idx < length qs.
      fri_evidence_next_idx roots qs round_idx i \<in>
        fri_robust_conditioned_agreement_indices challenges layers i}"

lemma sampled_fold_imp_robust_conditioned_agreement:
  fixes i N idx pw :: nat
  assumes eval_power: "clength * scale = 2 ^ N"
    and i_lt_N: "i < N"
    and successor_cover:
      "length (fri_canonical_domain_at (Suc i)) \<le>
        length (layers ! Suc i)"
    and idx_bound:
      "idx < length (fri_canonical_domain_at i) div 2"
    and sampled_value:
      "fri_conditioned_layer_table (Suc i) (layers ! Suc i) ! idx =
        fri_table_fold_value (challenges ! i)
          (fri_conditioned_layer_table i (layers ! i))
          (fri_canonical_domain_at i)
          (length (fri_canonical_domain_at i)) pw idx"
  shows
    "idx \<in> fri_robust_conditioned_agreement_indices
      challenges layers i"
proof -
  have successor_length:
      "length (fri_conditioned_layer_table (Suc i)
          (layers ! Suc i)) =
        length (fri_canonical_domain_at i) div 2"
    unfolding length_fri_conditioned_layer_table[OF successor_cover]
    by (rule fri_canonical_domain_successor_length[
          OF eval_power i_lt_N])
  have idx_next:
      "idx < length (fri_conditioned_layer_table (Suc i)
        (layers ! Suc i))"
    using idx_bound successor_length by simp
  have fold_eq:
      "fri_folded_received (challenges ! i)
          (length (fri_canonical_domain_at i))
          (fri_canonical_domain_at i)
          (fri_conditioned_layer_table i (layers ! i)) idx =
        nth (fri_conditioned_layer_table (Suc i)
          (layers ! Suc i)) idx"
    using sampled_value
    unfolding fri_folded_received_def fri_table_fold_value_def
    by simp
  show ?thesis
    using idx_next fold_eq
    unfolding fri_robust_conditioned_agreement_indices_def
      fri_fold_next_agreement_indices_def code_agreement_indices_def
    by simp
qed

lemma fri_robust_conditioned_residual_restricted_subset:
  assumes eval_power: "clength * scale = 2 ^ N"
    and roots_le: "length roots \<le> N"
    and layer_bound: "i < length roots"
  shows
    "fri_robust_conditioned_residual_query_lists
        roots challenges layers i \<inter> fri_query_index_list_space
      \<subseteq>
      fri_conditioned_query_lists
        (fri_conditioned_query_indices roots i
          (fri_robust_conditioned_agreement_indices
            challenges layers i))"
proof
  fix qs
  assume qs:
      "qs \<in>
        fri_robust_conditioned_residual_query_lists
            roots challenges layers i \<inter>
          fri_query_index_list_space"
  then have qs_len: "length qs = rounds"
    and qs_space: "set qs \<subseteq> query_sample_space"
    unfolding fri_query_index_list_space_def by auto
  have entries:
      "set qs \<subseteq>
        fri_conditioned_query_indices roots i
          (fri_robust_conditioned_agreement_indices
            challenges layers i)"
  proof
    fix q
    assume q_in: "q \<in> set qs"
    then obtain round_idx where round_bound: "round_idx < length qs"
      and q_eq: "q = qs ! round_idx"
      by (metis in_set_conv_nth)
    have agreement:
        "fri_evidence_next_idx roots qs round_idx i \<in>
          fri_robust_conditioned_agreement_indices challenges layers i"
      using qs round_bound
      unfolding fri_robust_conditioned_residual_query_lists_def by auto
    have mod_agreement:
        "q mod length (fri_canonical_domain_at (Suc i)) \<in>
          fri_robust_conditioned_agreement_indices challenges layers i"
      using agreement
        fri_evidence_next_idx_at[
          OF eval_power roots_le layer_bound round_bound]
        q_eq
      by simp
    show
      "q \<in> fri_conditioned_query_indices roots i
        (fri_robust_conditioned_agreement_indices challenges layers i)"
      using qs_space q_in mod_agreement
      unfolding fri_conditioned_query_indices_def by auto
  qed
  show
      "qs \<in> fri_conditioned_query_lists
        (fri_conditioned_query_indices roots i
          (fri_robust_conditioned_agreement_indices
            challenges layers i))"
    unfolding fri_conditioned_query_lists_def
    using qs_len entries by simp
qed

end

end
