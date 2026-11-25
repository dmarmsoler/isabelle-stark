(*  Title:      Soundness_FRI_Query_List_Exact_Product.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_Query_List_Exact_Product
  imports
  "Stark.Soundness_Query_Index_Modulo_Bounds" "Stark.Soundness_FRI_Sampled_Interface" "Stark.Soundness_FRI_Query_List_Prequery"
begin

context soundness
begin

lemma query_index_raw_singleton_card_le_max:
  assumes b_in: "b \<in> query_sample_space"
  shows "card (query_index_raw_preimage {b}) \<le>
    query_raw_preimage_card_envelope 1"
proof -
  have subset: "{b} \<subseteq> query_sample_space"
    using b_in by simp
  show ?thesis
    using card_query_index_raw_preimage_le_query_envelope[OF subset]
    by simp
qed

lemma query_index_raw_list_preimage_card_bound:
  assumes subset: "Q \<subseteq> fri_query_index_list_space"
  shows "card (query_index_raw_list_preimage Q)
    \<le> card Q * query_raw_preimage_card_envelope 1 ^ rounds"
proof -
  have finite_Q: "finite Q"
    using subset by (rule finite_subset) (rule finite_fri_query_index_list_space)
  have preimages: "query_index_raw_list_preimage Q =
    {raws :: 'f list. set raws \<subseteq> UNIV \<and>
      map (\<lambda>raw. index (to_nat raw)) raws \<in> Q}"
    using subset unfolding query_index_raw_list_preimage_def
      fri_query_index_list_space_def by force
  show ?thesis
    unfolding preimages
  proof (rule card_list_map_preimage_le)
    show "finite (UNIV :: 'f set)" by simp
    show "finite Q" by (rule finite_Q)
    show "length qs = rounds" if "qs \<in> Q" for qs
      using subset that unfolding fri_query_index_list_space_def by auto
    fix qs q assume "qs \<in> Q" and "q \<in> set qs"
    then have "q \<in> query_sample_space"
      using subset unfolding fri_query_index_list_space_def by auto
    from query_index_raw_singleton_card_le_max[OF this]
    show "card {raw \<in> UNIV :: 'f set. index (to_nat raw) = q} \<le>
      query_raw_preimage_card_envelope 1"
      by (simp add: query_index_raw_preimage_def)
  qed
qed

lemma query_index_raw_list_preimage_probability_bound:
  assumes subset: "Q \<subseteq> fri_query_index_list_space"
  shows
    "real (card (query_index_raw_list_preimage Q)) *
      (1 / real size) ^ rounds
    \<le> real (card Q) *
      (real (query_raw_preimage_card_envelope 1) /
        real size) ^ rounds"
proof -
  have card_le:
    "card (query_index_raw_list_preimage Q) \<le>
      card Q * query_raw_preimage_card_envelope 1 ^ rounds"
    by (rule query_index_raw_list_preimage_card_bound[OF subset])
  have le:
    "real (card (query_index_raw_list_preimage Q)) *
      (1 / real size) ^ rounds
    \<le> real
        (card Q * query_raw_preimage_card_envelope 1 ^ rounds) *
      (1 / real size) ^ rounds"
    by (rule mult_right_mono, rule of_nat_mono[OF card_le]) simp
  have product_eq:
    "real
        (card Q * query_raw_preimage_card_envelope 1 ^ rounds) *
      (1 / real size) ^ rounds =
      real (card Q) *
        (real (query_raw_preimage_card_envelope 1) /
          real size) ^ rounds"
    by (simp add: power_divide algebra_simps)
  show ?thesis
    using le by (simp only: product_eq)
qed

end

end
