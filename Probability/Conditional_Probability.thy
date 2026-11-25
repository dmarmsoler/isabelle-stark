(*  Title:      Conditional_Probability.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Conditional_Probability
  imports
  "HOL-Probability.SPMF"
begin

setup \<open>Sign.root_path #> Sign.add_path "SPMF_Conditional_Bounds"\<close>

lemma spmf_event_as_boolean:
  "measure (measure_spmf p) {x. E x} = spmf (map_spmf E p) True"
  by (simp add: spmf_map vimage_def)

lemma spmf_event_mono_on_support:
  assumes "\<And>x. x \<in> set_spmf p \<Longrightarrow> E x \<Longrightarrow> A x"
  shows "measure (measure_spmf p) {x. E x} \<le> measure (measure_spmf p) {x. A x}"
  by (rule measure_spmf.finite_measure_mono_AE) (use assms in auto)

lemma spmf_event_conditional_bound:
  assumes nonneg: "0 \<le> C"
    and transport: "\<And>y. y \<in> set_spmf p \<Longrightarrow> E y \<Longrightarrow> A y"
    and budget: "measure (measure_spmf p) {y. A y} \<le> cost"
    and cap: "(\<exists>y\<in>set_spmf p. E y) \<Longrightarrow> cost \<le> C"
  shows "measure (measure_spmf p) {y. E y} \<le> C"
proof (cases "\<exists>y\<in>set_spmf p. E y")
  case False
  have "measure (measure_spmf p) {y. E y} = measure (measure_spmf p) {}"
    by (rule measure_spmf.finite_measure_eq_AE) (use False in auto)
  then show ?thesis using nonneg by simp
next
  case True
  have "measure (measure_spmf p) {y. E y} \<le> measure (measure_spmf p) {y. A y}"
    by (rule spmf_event_mono_on_support[OF transport])
  also have "... \<le> cost" by (rule budget)
  also have "... \<le> C" by (rule cap[OF True])
  finally show ?thesis .
qed

lemma spmf_event_bind_union_bound:
  assumes nonneg: "0 \<le> b"
    and split: "\<And>x y. x \<in> set_spmf p \<Longrightarrow> y \<in> set_spmf (k x) \<Longrightarrow>
      E y \<Longrightarrow> A x \<or> D x y"
    and head: "measure (measure_spmf p) {x. A x} \<le> a"
    and tail: "\<And>x. x \<in> set_spmf p \<Longrightarrow> \<not> A x \<Longrightarrow>
      measure (measure_spmf (k x)) {y. D x y} \<le> b"
  shows "measure (measure_spmf (bind_spmf p k)) {y. E y} \<le> a + b"
proof -
  have ind: "integrable (measure_spmf p) (indicator {x. A x} :: _ \<Rightarrow> real)"
    by (rule measure_spmf.integrable_const_bound[where B=1])
       (auto simp: indicator_def)
  have plus: "integrable (measure_spmf p) (\<lambda>x. indicator {x. A x} x + b)"
    using ind by simp
  have int: "integrable (measure_spmf p) (\<lambda>x. spmf (map_spmf E (k x)) True)"
    by (rule measure_spmf.integrable_const_bound[where B=1]) (auto simp: pmf_le_1)
  have point: "spmf (map_spmf E (k x)) True \<le> indicator {x. A x} x + b"
    if "x \<in> set_spmf p" for x
  proof (cases "A x")
    case True
    then show ?thesis using pmf_le_1[of "map_spmf E (k x)" "Some True"] nonneg
      by (simp add: indicator_def; linarith)
  next
    case False
    have "measure (measure_spmf (k x)) {y. E y} \<le>
        measure (measure_spmf (k x)) {y. D x y}"
      by (rule spmf_event_mono_on_support) (use split[OF that] False in blast)
    also have "... \<le> b" by (rule tail[OF that False])
    finally show ?thesis using False by (simp add: indicator_def spmf_event_as_boolean)
  qed
  have "measure (measure_spmf (bind_spmf p k)) {y. E y} =
      (\<integral>x. spmf (map_spmf E (k x)) True \<partial>measure_spmf p)"
    by (simp only: spmf_event_as_boolean map_spmf_bind_spmf spmf_bind o_def)
  also have "... \<le> (\<integral>x. indicator {x. A x} x + b \<partial>measure_spmf p)"
    by (rule integral_mono_AE[OF int plus]) (use point in auto)
  also have "... = measure (measure_spmf p) {x. A x} + weight_spmf p * b"
    by (simp add: ind weight_spmf_def)
  also have "... \<le> a + b"
    using head mult_right_mono[OF weight_spmf_le_1[of p] nonneg] by linarith
  finally show ?thesis .
qed

end
