(*  Title:      Soundness_FRI_Conditioned_Interface.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_Conditioned_Interface
  imports
  "Stark.Soundness_FRI_Generic_Low_Degree" "Stark.Soundness_FRI_Padded_Degree"
  "FRI_Mathematics.Polynomial_Parity"
begin

context soundness
begin



lemma fri_symbolic_fold_degree_le_half:
  "degree (fri_symbolic_fold_polynomial q b) \<le> degree q div 2"
  using parity_affine_fold_degree[where q=q and b=b]
  by (simp add: fri_symbolic_fold_polynomial_def CP_def monom_0)



lemma fri_symbolic_fold_polynomial_eval:
  fixes q :: "'f poly"
    and b z :: 'f
  assumes z_nonzero: "z \<noteq> 0"
  shows
    "((poly q z + poly q (-z)) div 2 +
        b * ((poly q z - poly q (-z)) div (2 * z))) =
      poly (fri_symbolic_fold_polynomial q b) (z * z)"
  using parity_affine_fold_eval[OF two_nonzero z_nonzero, of q b]
  by (simp add: fri_symbolic_fold_polynomial_def CP_def monom_0)

definition fri_table_interpolant
  :: "'f list \<Rightarrow> 'f list \<Rightarrow> 'f poly"
where
  "fri_table_interpolant fri_dom table =
    lagrange_interpolation_poly (zip fri_dom table)"

lemma degree_fri_table_interpolant_le:
  "degree (fri_table_interpolant fri_dom table) \<le>
    min (length fri_dom) (length table) - 1"
  unfolding fri_table_interpolant_def
  using degree_lagrange_interpolation_poly[of "zip fri_dom table"]
  by simp

lemma fri_table_interpolant_reproduces:
  assumes distinct_dom: "distinct fri_dom"
    and lengths: "length table = length fri_dom"
  shows
    "map (poly (fri_table_interpolant fri_dom table)) fri_dom = table"
  unfolding fri_table_interpolant_def
  by (rule lagrange_list_reproduces[OF distinct_dom lengths])

lemma fri_table_interpolant_low_degree_iff:
  assumes distinct_dom: "distinct fri_dom"
    and lengths: "length table = length fri_dom"
  shows
    "fri_table_low_degree_on d fri_dom table \<longleftrightarrow>
      degree (fri_table_interpolant fri_dom table) \<le> d"
  unfolding fri_table_low_degree_on_def fri_table_interpolant_def
  by (rule lagrange_list_degree_iff[OF distinct_dom lengths])

lemma distinct_fri_round_domain:
  assumes len_pos: "0 < len"
    and pw_pos: "0 < pw"
    and round: "len * pw = clength * scale"
  shows
    "distinct
      (map (\<lambda>idx. (h ^ idx * shift) ^ pw) [0..<len])"
proof -
  have original: "inj_on (\<lambda>i. h ^ i) {..<clength * scale}"
    by (auto simp: inj_on_def intro: h_power_inj_on_eval_domain)
  have injective: "inj_on (\<lambda>i. (h ^ i * shift) ^ pw) {..<len}"
    by (rule powered_shifted_domain_inj[OF original shift_nonzero pw_pos]) (simp add: round)
  show ?thesis using injective by (simp add: distinct_map atLeast0LessThan)
qed

lemma fri_table_fold_value_polynomial:
  fixes p :: "'f poly"
  assumes len_pos: "0 < len"
    and even_len: "2 dvd len"
    and round: "len * pw = clength * scale"
    and fri_dom:
      "fri_dom = map (\<lambda>idx. (h ^ idx * shift) ^ pw) [0..<len]"
    and layer: "layer = map (poly p) fri_dom"
    and idx_bound: "idx < len div 2"
  shows
    "fri_table_fold_value b layer fri_dom len pw idx =
      poly (fri_symbolic_fold_polynomial p b) ((fri_dom ! idx) ^ 2)"
proof -
  have index: "idx < len" using idx_bound by simp
  have sibling: "fri_sibling_index len idx < len" using len_pos
    unfolding fri_sibling_index_def by simp
  have negative: "fri_dom ! fri_sibling_index len idx = - (fri_dom ! idx)"
    using fri_sibling_domain_round[OF len_pos even_len round, of idx] index sibling
    by (simp add: fri_dom fri_sibling_index_def)
  show ?thesis using fri_symbolic_fold_polynomial_eval[where q=p and b=b and z="fri_dom ! idx"]
      h_nonzero shift_nonzero index sibling negative
    by (simp add: fri_table_fold_value_def fri_fold_value_def fri_fold_denominator_def
      layer fri_dom power2_eq_square)
qed

definition fri_polynomial_agreement_indices
  :: "'f poly \<Rightarrow> 'f poly \<Rightarrow> 'f list \<Rightarrow> nat set"
where
  "fri_polynomial_agreement_indices p q fri_dom =
    {i. i < length fri_dom \<and> poly p (fri_dom ! i) = poly q (fri_dom ! i)}"

end

end
