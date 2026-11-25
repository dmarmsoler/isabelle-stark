(*  Title:      Soundness_Staged_Query.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_Staged_Query
  imports
  "Stark.Soundness_Query_Index_Modulo_Bounds" "Stark.Soundness_Oracle_Target"
begin

context soundness
begin

lemma hash_map_output_collision_mono:
  assumes collision: "hash_map_output_collision s"
    and ext: "s \<le> t"
  shows "hash_map_output_collision t"
proof -
  obtain x y z where neq: "x \<noteq> y"
    and x_lookup: "fmlookup (HashMap s) x = Some z"
    and y_lookup: "fmlookup (HashMap s) y = Some z"
    using collision unfolding hash_map_output_collision_def by blast
  have x_lookup_t: "fmlookup (HashMap t) x = Some z"
    by (rule hash_extension_lookup[OF x_lookup ext])
  have y_lookup_t: "fmlookup (HashMap t) y = Some z"
    by (rule hash_extension_lookup[OF y_lookup ext])
  show ?thesis
    by (rule hash_map_output_collisionI[OF neq x_lookup_t y_lookup_t])
qed

lemma query_sample_space_envelope_fraction_le_one:
  assumes subset: "B \<subseteq> query_sample_space"
  shows
    "real (query_raw_preimage_card_envelope (card B)) / real size \<le>
      (1::real)"
proof -
  have card_le: "card B \<le> query_sample_space_size"
    using card_mono[OF finite_query_sample_space subset] by simp
  have envelope_le:
    "query_raw_preimage_card_envelope (card B) \<le> size"
    by (rule query_raw_preimage_card_envelope_le_size[OF card_le])
  have "real (query_raw_preimage_card_envelope (card B)) / real size \<le>
      real size / real size"
    by (rule real_nat_divide_right_mono[OF envelope_le])
  also have "... = (1::real)"
    by (rule real_nat_divide_self) (simp add: size_card)
  finally show ?thesis .
qed

end

end
