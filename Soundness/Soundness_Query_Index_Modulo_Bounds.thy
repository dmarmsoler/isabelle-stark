(*  Title:      Soundness_Query_Index_Modulo_Bounds.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_Query_Index_Modulo_Bounds
  imports
  "Stark.Soundness_Core_Events"
  "FRI_Mathematics.Modulo_Arithmetic"
begin

context soundness
begin

lemma query_index_nat_preimage_eq_modulo_preimage:
  "query_index_nat_preimage B =
    {n. n < size \<and> n mod query_sample_space_size \<in> B}"
  unfolding query_index_nat_preimage_def to_nat_range
  by auto

lemma card_query_index_nat_preimage_le_envelope:
  assumes subset: "B \<subseteq> query_sample_space"
  shows "card (query_index_nat_preimage B) \<le>
    modulo_preimage_card_envelope
      size query_sample_space_size (card B)"
proof -
  have subset':
    "B \<subseteq> {..<query_sample_space_size}"
    using subset unfolding query_sample_space_def by auto
  show ?thesis
    unfolding query_index_nat_preimage_eq_modulo_preimage
    by (rule card_modulo_set_preimage_le_envelope[
          OF query_sample_space_size_pos subset'])
qed

lemma card_query_index_raw_preimage_le_envelope:
  assumes subset: "B \<subseteq> query_sample_space"
  shows "card (query_index_raw_preimage B) \<le>
    modulo_preimage_card_envelope
      size query_sample_space_size (card B)"
  unfolding card_query_index_raw_preimage_eq_nat_preimage
  by (rule card_query_index_nat_preimage_le_envelope[OF subset])

lemma query_raw_preimage_card_envelope_eq_modulo:
  "query_raw_preimage_card_envelope k =
    modulo_preimage_card_envelope size query_sample_space_size k"
  unfolding query_raw_preimage_card_envelope_def
    modulo_preimage_card_envelope_def
  by simp

lemma query_raw_preimage_card_envelope_mono:
  assumes kl: "k \<le> l"
  shows "query_raw_preimage_card_envelope k \<le>
    query_raw_preimage_card_envelope l"
  unfolding query_raw_preimage_card_envelope_eq_modulo
  by (rule modulo_preimage_card_envelope_mono[OF kl])

lemma query_raw_preimage_card_envelope_query_sample_space[simp]:
  "query_raw_preimage_card_envelope query_sample_space_size = size"
  unfolding query_raw_preimage_card_envelope_eq_modulo
  by (rule modulo_preimage_card_envelope_full[OF query_sample_space_size_pos])

lemma query_raw_preimage_card_envelope_le_size:
  assumes "k \<le> query_sample_space_size"
  shows "query_raw_preimage_card_envelope k \<le> size"
  using query_raw_preimage_card_envelope_mono[OF assms] by simp

lemma card_query_index_raw_preimage_le_query_envelope:
  assumes subset: "B \<subseteq> query_sample_space"
  shows "card (query_index_raw_preimage B) \<le>
    query_raw_preimage_card_envelope (card B)"
  unfolding query_raw_preimage_card_envelope_eq_modulo
  by (rule card_query_index_raw_preimage_le_envelope[OF subset])

end

end
