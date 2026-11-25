(*  Title:      Soundness_FRI_Zero_Round_Target.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_Zero_Round_Target
  imports
  "Stark.Soundness_FRI"
begin

context soundness
begin

definition fri_final_value_agreement_set :: "'f list \<Rightarrow> 'f \<Rightarrow> nat set"
  where
    "fri_final_value_agreement_set table final =
      {idx \<in> query_sample_space. idx < length table \<and> table ! idx = final}"

lemma fri_final_value_agreement_set_subset:
  "fri_final_value_agreement_set table final \<subseteq> query_sample_space"
  unfolding fri_final_value_agreement_set_def by blast

lemma finite_fri_final_value_agreement_set[simp]:
  "finite (fri_final_value_agreement_set table final)"
  by (rule finite_subset[OF fri_final_value_agreement_set_subset])
    simp

lemma fri_final_value_agreement_setD:
  assumes "idx \<in> fri_final_value_agreement_set table final"
  shows "idx \<in> query_sample_space"
    and "idx < length table"
    and "table ! idx = final"
  using assms unfolding fri_final_value_agreement_set_def by blast+

lemma powers_scaled_hd:
  "hd (powers_scaled idx) = idx"
  unfolding powers_scaled_def
  using powers_pos by (simp add: upt_conv_Cons)

lemma fri_final_value_agreement_set_card_le:
  "card (fri_final_value_agreement_set table final) \<le>
    query_sample_space_size"
proof -
  have "card (fri_final_value_agreement_set table final) \<le>
      card query_sample_space"
    by (rule card_mono[OF finite_query_sample_space
          fri_final_value_agreement_set_subset])
  then show ?thesis by simp
qed

lemma fri_final_constant_consistent_if_query_sample_is_whole_table:
  assumes table_len: "length table = query_sample_space_size"
    and all_query: "\<forall>idx \<in> query_sample_space. table ! idx = final"
  shows "fri_final_constant_consistent table final"
proof -
  have all_idx: "\<And>idx. idx < length table \<Longrightarrow> table ! idx = final"
  proof -
    fix idx
    assume idx_bound: "idx < length table"
    then have "idx \<in> query_sample_space"
      using table_len unfolding query_sample_space_def by simp
    then show "table ! idx = final"
      using all_query by simp
  qed
  show ?thesis
    unfolding fri_final_constant_consistent_def
    using all_idx by (auto simp: in_set_conv_nth)
qed

lemma fri_final_value_agreement_set_card_lt_if_not_constant_whole_sample:
  assumes table_len: "length table = query_sample_space_size"
    and not_final: "\<not> fri_final_constant_consistent table final"
  shows "card (fri_final_value_agreement_set table final) <
    query_sample_space_size"
proof (rule ccontr)
  assume "\<not> card (fri_final_value_agreement_set table final) <
      query_sample_space_size"
  then have card_eq:
    "card (fri_final_value_agreement_set table final) =
      query_sample_space_size"
    using fri_final_value_agreement_set_card_le[of table final] by linarith
  have set_eq:
    "fri_final_value_agreement_set table final = query_sample_space"
    by (rule card_subset_eq[OF finite_query_sample_space
          fri_final_value_agreement_set_subset])
      (use card_eq in simp)
  have all_query:
    "\<forall>idx \<in> query_sample_space. table ! idx = final"
    using set_eq fri_final_value_agreement_setD(3) by metis
  have "fri_final_constant_consistent table final"
    by (rule fri_final_constant_consistent_if_query_sample_is_whole_table
        [OF table_len all_query])
  then show False
    using not_final by simp
qed

end

end
