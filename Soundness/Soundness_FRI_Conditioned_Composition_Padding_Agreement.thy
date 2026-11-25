(*  Title:      Soundness_FRI_Conditioned_Composition_Padding_Agreement.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_Conditioned_Composition_Padding_Agreement
  imports
  "Stark.Soundness_FRI_RO_Actual_Query_Trace_Composition_Boundary" "Stark.Soundness_Query_Agreement_Generalized"
begin

context soundness
begin



lemma common_denominator_residual_zero_imp_degree_le_max:
  assumes deg_f: "degree f < clength"
    and residual_zero:
      "common_denominator_numerator f as -
        common_denominator_poly * q = 0"
  shows "degree q \<le> maxDegree"
by (rule Constraint_Composition_Algebra.quotient_degree_le[where N="common_denominator_numerator f as" and D=common_denominator_poly])
   (use common_denominator_numerator_degree_le_bound[OF deg_f, where as=as] residual_zero
     in \<open>simp_all add: common_denominator_poly_def stark_prod_roots query_agreement_bound_def\<close>)


lemma composition_not_low_max_residual_witness:
  assumes trace_low: "trace_table_low_degree trace_table"
    and composition_low:
      "composition_table_low_degree composition_degree_bound composition_table"
    and composition_not_low:
      "\<not> composition_table_low_degree maxDegree composition_table"
  obtains f q where
    "degree f < clength"
    "trace_table = map (poly f) eval_domain"
    "degree q \<le> composition_degree_bound"
    "composition_table = map (poly q) eval_domain"
    "common_denominator_numerator f as -
      common_denominator_poly * q \<noteq> 0"
proof -
  from trace_low obtain f where
    deg_f: "degree f < clength"
    and trace_table_eq: "trace_table = map (poly f) eval_domain"
    unfolding trace_table_low_degree_def by blast
  from composition_low obtain q where
    deg_q: "degree q \<le> composition_degree_bound"
    and composition_table_eq:
      "composition_table = map (poly q) eval_domain"
    unfolding composition_table_low_degree_def by blast
  have residual_nonzero:
      "common_denominator_numerator f as -
        common_denominator_poly * q \<noteq> 0"
  proof
    assume residual_zero:
        "common_denominator_numerator f as -
          common_denominator_poly * q = 0"
    have degree_max: "degree q \<le> maxDegree"
      by (rule common_denominator_residual_zero_imp_degree_le_max[
        OF deg_f residual_zero])
    have "composition_table_low_degree maxDegree composition_table"
      unfolding composition_table_low_degree_def
      using degree_max composition_table_eq by blast
    then show False using composition_not_low by contradiction
  qed
  show ?thesis
    by (rule that[OF deg_f trace_table_eq deg_q composition_table_eq
          residual_nonzero])
qed

lemma query_agreement_indices_card_bound_for_if_composition_not_low_max:
  assumes trace_low: "trace_table_low_degree trace_table"
    and composition_low:
      "composition_table_low_degree composition_degree_bound composition_table"
    and composition_not_low:
      "\<not> composition_table_low_degree maxDegree composition_table"
  shows
    "card (query_agreement_indices trace_table composition_table as) \<le>
      query_agreement_bound_for composition_degree_bound"
proof -
 from composition_not_low_max_residual_witness[OF trace_low composition_low composition_not_low]
 obtain f q where deg_f: "degree f<clength"
   and trace: "trace_table=map(poly f) eval_domain" and deg_q: "degree q\<le>composition_degree_bound"
   and composition: "composition_table=map(poly q) eval_domain"
   and nonzero: "common_denominator_numerator f as-common_denominator_poly*q\<noteq>0" .
 let ?A="query_agreement_indices trace_table composition_table as"
 have subset: "?A\<subseteq>query_sample_space" unfolding query_agreement_indices_def by auto
 have roots: "poly(common_denominator_numerator f as-common_denominator_poly*q) (h^i*shift)=0"
   if "i\<in>?A" for i
   by (rule query_consistent_at_imp_residual_zero[OF trace composition])
      (use that in \<open>auto simp: query_agreement_indices_def\<close>)
 have count: "card ?A\<le>degree(common_denominator_numerator f as-common_denominator_poly*q)"
   by (rule Constraint_Composition_Algebra.polynomial_index_roots_card[
       OF nonzero inj_on_subset[OF query_sample_evaluation_inj subset] roots])
 show ?thesis using count common_denominator_residual_degree_le_bound_for[OF deg_f deg_q, where as=as] by linarith
qed


definition composition_padding_query_lists
  :: "'f list \<Rightarrow> 'f list \<Rightarrow> 'f list \<Rightarrow> nat \<Rightarrow> nat list set"
where
  "composition_padding_query_lists trace_table composition_table as
      composition_degree_bound =
    (if trace_table_low_degree trace_table \<and>
        composition_table_low_degree composition_degree_bound composition_table \<and>
        \<not> composition_table_low_degree maxDegree composition_table
     then query_index_lists_over
       (query_agreement_indices trace_table composition_table as)
     else {})"

end

end
