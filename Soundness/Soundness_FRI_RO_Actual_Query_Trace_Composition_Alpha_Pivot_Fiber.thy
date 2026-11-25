(*  Title:      Soundness_FRI_RO_Actual_Query_Trace_Composition_Alpha_Pivot_Fiber.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_RO_Actual_Query_Trace_Composition_Alpha_Pivot_Fiber
  imports
  "Stark.Soundness_Core_Base"
begin

context soundness
begin

definition composition_alpha_root_good
where
  "composition_alpha_root_good f r \<longleftrightarrow>
    (\<exists>c roots d.
      (c, roots, d) \<in> violated_constraints f \<and> r \<in> set roots) \<and>
    (\<exists>i < length spec.
      common_denominator_constraint_root_residual
        f r (1, spec ! i) \<noteq> 0)"

definition composition_alpha_selected_root
where
  "composition_alpha_selected_root f =
    (SOME r. composition_alpha_root_good f r)"

lemma composition_alpha_root_good_exists:
  assumes violated: "violated_constraints f \<noteq> {}"
  shows "\<exists>r. composition_alpha_root_good f r"
proof -
  from violated_constraints_has_common_denominator_coefficient[OF violated]
  obtain i c roots d r where
    i_bound: "i < length spec"
    and spec_i: "spec ! i = (c, roots, d)"
    and entry: "(c, roots, d) \<in> violated_constraints f"
    and r_in: "r \<in> set roots"
    and coeff:
      "poly (c (trace_powers_of f)) (g ^ r) *
        poly (constraint_root_cofactor roots) (g ^ r) \<noteq> 0"
    by blast
  have residual:
      "common_denominator_constraint_root_residual
        f r (1, spec ! i) \<noteq> 0"
    using spec_i r_in coeff
    unfolding common_denominator_constraint_root_residual_def
    by simp
  show ?thesis
    unfolding composition_alpha_root_good_def
  proof (rule exI[of _ r], intro conjI)
    show "\<exists>c roots d.
        (c, roots, d) \<in> violated_constraints f \<and> r \<in> set roots"
      using entry r_in by blast
    show "\<exists>i<length spec.
        common_denominator_constraint_root_residual f r
          (1, spec ! i) \<noteq> 0"
      using i_bound residual by blast
  qed
qed

lemma composition_alpha_selected_root_good:
  assumes violated: "violated_constraints f \<noteq> {}"
  shows
    "composition_alpha_root_good f
      (composition_alpha_selected_root f)"
  unfolding composition_alpha_selected_root_def
  by (rule someI_ex[OF composition_alpha_root_good_exists[OF violated]])

lemma composition_alpha_selected_root_violated:
  assumes violated: "violated_constraints f \<noteq> {}"
  obtains c roots d where
    "(c, roots, d) \<in> violated_constraints f"
    "composition_alpha_selected_root f \<in> set roots"
  using composition_alpha_selected_root_good[OF violated]
  unfolding composition_alpha_root_good_def
  by blast

lemma composition_alpha_selected_root_has_nonzero:
  assumes violated: "violated_constraints f \<noteq> {}"
  shows
    "\<exists>i < length spec.
      common_denominator_constraint_root_residual f
        (composition_alpha_selected_root f) (1, spec ! i) \<noteq> 0"
  using composition_alpha_selected_root_good[OF violated]
  unfolding composition_alpha_root_good_def
  by blast

definition composition_alpha_nonzero_positions
where
  "composition_alpha_nonzero_positions f =
    {i. i < length spec \<and>
      common_denominator_constraint_root_residual f
        (composition_alpha_selected_root f) (1, spec ! i) \<noteq> 0}"

definition composition_alpha_pivot
where
  "composition_alpha_pivot f =
    Max (composition_alpha_nonzero_positions f)"

lemma finite_composition_alpha_nonzero_positions[simp]:
  "finite (composition_alpha_nonzero_positions f)"
  unfolding composition_alpha_nonzero_positions_def
  by (rule finite_subset[of _ "{..<length spec}"]) auto

lemma composition_alpha_nonzero_positions_nonempty:
  assumes violated: "violated_constraints f \<noteq> {}"
  shows "composition_alpha_nonzero_positions f \<noteq> {}"
  using composition_alpha_selected_root_has_nonzero[OF violated]
  unfolding composition_alpha_nonzero_positions_def
  by blast

lemma composition_alpha_pivot_mem:
  assumes violated: "violated_constraints f \<noteq> {}"
  shows
    "composition_alpha_pivot f \<in>
      composition_alpha_nonzero_positions f"
  unfolding composition_alpha_pivot_def
proof (rule Max_in)
  show "finite (composition_alpha_nonzero_positions f)"
    by simp
  show "composition_alpha_nonzero_positions f \<noteq> {}"
    by (rule composition_alpha_nonzero_positions_nonempty[OF violated])
qed

lemma composition_alpha_pivot_bound:
  assumes violated: "violated_constraints f \<noteq> {}"
  shows "composition_alpha_pivot f < length spec"
  using composition_alpha_pivot_mem[OF violated]
  unfolding composition_alpha_nonzero_positions_def
  by blast

lemma composition_alpha_pivot_nonzero:
  assumes violated: "violated_constraints f \<noteq> {}"
  shows
    "common_denominator_constraint_root_residual f
      (composition_alpha_selected_root f)
      (1, spec ! composition_alpha_pivot f) \<noteq> 0"
  using composition_alpha_pivot_mem[OF violated]
  unfolding composition_alpha_nonzero_positions_def
  by blast

lemma composition_alpha_after_pivot_zero:
  assumes violated: "violated_constraints f \<noteq> {}"
    and pivot_lt: "composition_alpha_pivot f < j"
    and j_bound: "j < length spec"
  shows
    "common_denominator_constraint_root_residual f
      (composition_alpha_selected_root f) (1, spec ! j) = 0"
proof (rule ccontr)
  assume nonzero:
    "common_denominator_constraint_root_residual f
      (composition_alpha_selected_root f) (1, spec ! j) \<noteq> 0"
  have j_mem:
      "j \<in> composition_alpha_nonzero_positions f"
    unfolding composition_alpha_nonzero_positions_def
    using j_bound nonzero by simp
  have "j \<le> composition_alpha_pivot f"
    unfolding composition_alpha_pivot_def
    by (rule Max_ge[OF finite_composition_alpha_nonzero_positions j_mem])
  then show False
    using pivot_lt by simp
qed

lemma common_denominator_constraint_root_residual_scale:
  "common_denominator_constraint_root_residual f r (a, entry) =
    a * common_denominator_constraint_root_residual f r (1, entry)"
  unfolding common_denominator_constraint_root_residual_def
  by (cases entry) (simp add: algebra_simps)

lemma composition_trace_bad_alpha_space_violated:
  assumes as_bad: "as \<in> composition_trace_bad_alpha_space trace_table"
  shows
    "violated_constraints (low_degree_trace_witness trace_table) \<noteq> {}"
  using as_bad
  unfolding composition_trace_bad_alpha_space_def Let_def
  by (auto split: if_splits)

lemma composition_trace_bad_alpha_space_hides:
  assumes as_bad: "as \<in> composition_trace_bad_alpha_space trace_table"
  shows
    "random_combination_common_denominator_hides_violations
      (low_degree_trace_witness trace_table) as"
  using as_bad
  unfolding composition_trace_bad_alpha_space_def Let_def
    common_denominator_hiding_alpha_space_def
  by (auto split: if_splits)

lemma composition_trace_bad_alpha_space_length:
  assumes as_bad: "as \<in> composition_trace_bad_alpha_space trace_table"
  shows "length as = length spec"
  using as_bad composition_trace_bad_alpha_space_subset_alpha_space
  unfolding alpha_space_def
  by blast

lemma composition_trace_bad_alpha_space_selected_root_zero:
  assumes as_bad: "as \<in> composition_trace_bad_alpha_space trace_table"
  shows
    "common_denominator_composition_root_residual
      (low_degree_trace_witness trace_table) as
      (composition_alpha_selected_root
        (low_degree_trace_witness trace_table)) = 0"
proof -
  let ?f = "low_degree_trace_witness trace_table"
  have violated: "violated_constraints ?f \<noteq> {}"
    by (rule composition_trace_bad_alpha_space_violated[OF as_bad])
  from composition_alpha_selected_root_violated[OF violated]
  obtain c roots d where
    entry: "(c, roots, d) \<in> violated_constraints ?f"
    and root:
      "composition_alpha_selected_root ?f \<in> set roots"
    by blast
  have hides:
      "random_combination_common_denominator_hides_violations ?f as"
    by (rule composition_trace_bad_alpha_space_hides[OF as_bad])
  show ?thesis
    using hides entry root
    unfolding random_combination_common_denominator_hides_violations_def
    by auto
qed

lemma common_denominator_composition_root_residual_weighted_sum:
 assumes len: "length as=length spec"
 shows "common_denominator_composition_root_residual f as r =
   (\<Sum>i<length spec. as!i*common_denominator_constraint_root_residual f r (1,spec!i))"
 unfolding common_denominator_composition_root_residual_sum_nth[OF len]
 by (simp only: atLeast0LessThan) (intro sum.cong refl, rule common_denominator_constraint_root_residual_scale)

lemma composition_trace_bad_alpha_pivot_prefix_unique:
  assumes as_bad:
      "as \<in> composition_trace_bad_alpha_space trace_table"
    and bs_bad:
      "bs \<in> composition_trace_bad_alpha_space trace_table"
    and prefix_eq:
      "take
        (composition_alpha_pivot
          (low_degree_trace_witness trace_table)) as =
       take
        (composition_alpha_pivot
          (low_degree_trace_witness trace_table)) bs"
  shows
    "as ! composition_alpha_pivot
        (low_degree_trace_witness trace_table) =
     bs ! composition_alpha_pivot
        (low_degree_trace_witness trace_table)"
proof -
 let ?f="low_degree_trace_witness trace_table"
 let ?r="composition_alpha_selected_root ?f"
 let ?i="composition_alpha_pivot ?f"
 let ?c="\<lambda>j. common_denominator_constraint_root_residual ?f ?r (1,spec!j)"
 have violated: "violated_constraints ?f\<noteq>{}" by (rule composition_trace_bad_alpha_space_violated[OF as_bad])
 have as_len: "length as=length spec" by (rule composition_trace_bad_alpha_space_length[OF as_bad])
 have bs_len: "length bs=length spec" by (rule composition_trace_bad_alpha_space_length[OF bs_bad])
 have first: "(\<Sum>j<length spec. as!j*?c j)=0"
   using composition_trace_bad_alpha_space_selected_root_zero[OF as_bad]
     common_denominator_composition_root_residual_weighted_sum[OF as_len, where f="?f" and r="?r"] by simp
 have second: "(\<Sum>j<length spec. bs!j*?c j)=0"
   using composition_trace_bad_alpha_space_selected_root_zero[OF bs_bad]
     common_denominator_composition_root_residual_weighted_sum[OF bs_len, where f="?f" and r="?r"] by simp
 have prefix: "as!j=bs!j" if "j<?i" for j
   using arg_cong[OF prefix_eq, where f="\<lambda>xs. xs!j"] that by simp
 show ?thesis
   by (rule Constraint_Composition_Algebra.linear_combination_prefix_unique[
       OF composition_alpha_pivot_bound[OF violated] composition_alpha_pivot_nonzero[OF violated]
         composition_alpha_after_pivot_zero[OF violated] prefix first second])
qed


definition composition_trace_bad_alpha_pivot_values
where
  "composition_trace_bad_alpha_pivot_values trace_table prefix =
    {y. \<exists>as \<in> composition_trace_bad_alpha_space trace_table.
      take
        (composition_alpha_pivot
          (low_degree_trace_witness trace_table)) as = prefix \<and>
      y = as ! composition_alpha_pivot
        (low_degree_trace_witness trace_table)}"

lemma composition_trace_bad_alpha_pivot_values_card_le_one:
  "card
      (composition_trace_bad_alpha_pivot_values trace_table prefix) \<le> 1"
unfolding composition_trace_bad_alpha_pivot_values_def
 by (rule Constraint_Composition_Algebra.prefix_fiber_card_le_one)
    (rule composition_trace_bad_alpha_pivot_prefix_unique)


lemma composition_trace_bad_alpha_pivot_value_member:
  assumes as_bad: "as \<in> composition_trace_bad_alpha_space trace_table"
  shows
    "as ! composition_alpha_pivot
        (low_degree_trace_witness trace_table) \<in>
      composition_trace_bad_alpha_pivot_values trace_table
        (take
          (composition_alpha_pivot
            (low_degree_trace_witness trace_table)) as)"
  unfolding composition_trace_bad_alpha_pivot_values_def
  using as_bad by blast

end

end
