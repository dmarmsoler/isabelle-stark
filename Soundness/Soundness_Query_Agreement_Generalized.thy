(*  Title:      Soundness_Query_Agreement_Generalized.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_Query_Agreement_Generalized
  imports
  "Stark.Soundness_Core_Base"
begin

context soundness
begin

definition query_agreement_bound_for :: "nat \<Rightarrow> nat"
where
  "query_agreement_bound_for composition_degree_bound =
    max maxDegree composition_degree_bound + length all_constraint_roots"

lemma common_denominator_numerator_degree_le_bound_for:
  assumes deg_f: "degree f < clength"
  shows
    "degree (common_denominator_numerator f as) \<le>
      query_agreement_bound_for composition_degree_bound"
proof -
  have old:
    "degree (common_denominator_numerator f as) \<le> query_agreement_bound"
    by (rule common_denominator_numerator_degree_le_bound[OF deg_f])
  show ?thesis
    using old
    unfolding query_agreement_bound_def query_agreement_bound_for_def
    by linarith
qed

lemma common_denominator_product_degree_le_bound_for:
  assumes deg_q: "degree q \<le> composition_degree_bound"
  shows
    "degree (common_denominator_poly * q) \<le>
      query_agreement_bound_for composition_degree_bound"
proof -
  have product:
    "degree (common_denominator_poly * q) \<le>
      degree common_denominator_poly + degree q"
    by (rule degree_mult_le)
  have denominator:
    "degree common_denominator_poly \<le> length all_constraint_roots"
    by (rule common_denominator_poly_degree_le)
  show ?thesis
    using product denominator deg_q
    unfolding query_agreement_bound_for_def
    by linarith
qed

lemma common_denominator_residual_degree_le_bound_for:
  assumes deg_f: "degree f < clength"
    and deg_q: "degree q \<le> composition_degree_bound"
  shows
    "degree (common_denominator_numerator f as -
      common_denominator_poly * q) \<le>
      query_agreement_bound_for composition_degree_bound"
  by (rule degree_diff_le)
    (rule common_denominator_numerator_degree_le_bound_for[OF deg_f],
     rule common_denominator_product_degree_le_bound_for[OF deg_q])

end

end
