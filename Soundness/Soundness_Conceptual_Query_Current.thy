(*  Title:      Soundness_Conceptual_Query_Current.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_Conceptual_Query_Current
  imports
  "Stark.Soundness_Core_Base"
begin

context soundness
begin

lemma low_degree_all_queries_consistent_imp_composition_trace_bad_alpha_space:
  assumes false_statement: "\<not> exists_valid_trace"
    and len_as: "length as = length spec"
    and trace_low: "trace_table_low_degree trace_table"
    and composition_low:
      "composition_table_low_degree maxDegree composition_table"
    and all_queries:
      "all_queries_consistent trace_table composition_table as"
  shows "as \<in> composition_trace_bad_alpha_space trace_table"
proof -
  from trace_low obtain f where deg_f: "degree f < clength"
    and trace_table: "trace_table = map (poly f) eval_domain"
    unfolding trace_table_low_degree_def by blast
  have bounds: "common_denominator_degree_bounds f as"
    by (rule common_denominator_degree_bounds_from_spec_degree_wellformed
        [OF spec_degree_wellformed_from_spec_query_margin deg_f])
  have hides:
    "random_combination_common_denominator_hides_violations f as"
    by (rule random_combination_common_denominator_hides_from_queries
        [OF len_as false_statement deg_f trace_table composition_low
          all_queries bounds])
  have violated: "violated_constraints f \<noteq> {}"
    by (rule false_statement_violated_constraints
        [OF false_statement deg_f])
  have as_common: "as \<in> common_denominator_hiding_alpha_space f"
    using len_as hides
    unfolding common_denominator_hiding_alpha_space_def alpha_space_def
    by simp
  have witness_eq: "low_degree_trace_witness trace_table = f"
    by (rule low_degree_trace_witness_eq[OF deg_f trace_table])
  show ?thesis
    using deg_f trace_table violated bounds as_common
    unfolding composition_trace_bad_alpha_space_def witness_eq
    by simp
qed

end

end
