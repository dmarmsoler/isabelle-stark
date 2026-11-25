(*  Title:      Polynomial_Evaluation_Codes.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Polynomial_Evaluation_Codes
  imports
  "Polynomial_Products.Cyclic_Power_Domains"
  "HOL-Computational_Algebra.Polynomial"
  "Polynomial_Interpolation.Lagrange_Interpolation"
begin

setup \<open>Sign.root_path #> Sign.add_path "Evaluation_Code_List"\<close>

text \<open>Evaluation uniqueness uses injective index maps and strict degree margins.
The power interval needs only absence of an earlier return to one; concrete
field and domain conditions remain obligations of the instantiation.\<close>

lemma powers_initial_segment_inj:
  fixes a :: "'a::idom"
  assumes nonzero: "a \<noteq> 0"
    and no_return: "\<And>k. 0 < k \<Longrightarrow> k < n \<Longrightarrow> a ^ k \<noteq> 1"
  shows "inj_on (\<lambda>i. a ^ i) {..<n}"
proof -
  have apart: "a ^ i \<noteq> a ^ j" if ij: "i < j" and jn: "j < n" for i j
  proof
    assume eq: "a ^ i = a ^ j"
    have cancel: "a ^ i * a ^ (j - i) = a ^ i * 1"
      by (metis eq ij power_add less_imp_le le_add_diff_inverse mult.right_neutral)
    have "a ^ (j - i) = 1" using cancel nonzero by simp
    moreover have "0 < j - i" "j - i < n" using ij jn by auto
    ultimately show False using no_return by blast
  qed
  show ?thesis
    by (intro inj_onI) (metis apart lessThan_iff linorder_neqE_nat)
qed

lemma shifted_powers_initial_segment_inj:
  fixes a c :: "'a::idom"
  assumes nonzero: "a \<noteq> 0" and shift: "c \<noteq> 0"
    and no_return: "\<And>k. 0 < k \<Longrightarrow> k < n \<Longrightarrow> a ^ k \<noteq> 1"
    and subset: "I \<subseteq> {..<n}"
  shows "inj_on (\<lambda>i. a ^ i * c) I"
  using powers_initial_segment_inj[OF nonzero no_return] shift subset
  by (auto simp: inj_on_def)

lemma polynomial_eq_on_indices:
  fixes p q :: "'a::idom poly"
  assumes injective: "inj_on point I"
    and p_degree: "degree p < card I"
    and q_degree: "degree q < card I"
    and agree: "\<And>i. i \<in> I \<Longrightarrow> poly p (point i) = poly q (point i)"
  shows "p = q"
proof (rule poly_eqI_degree[where A="point ` I"])
  show "\<And>x. x \<in> point ` I \<Longrightarrow> poly p x = poly q x" using agree by blast
  show "degree p < card (point ` I)" using p_degree by (simp add: card_image injective)
  show "degree q < card (point ` I)" using q_degree by (simp add: card_image injective)
qed

lemma polynomial_eq_on_evaluation_list:
  fixes p q :: "'a::idom poly"
  assumes distinct: "distinct xs"
    and p_degree: "degree p < length xs"
    and q_degree: "degree q < length xs"
    and equal: "map (poly p) xs = map (poly q) xs"
  shows "p = q"
proof (rule poly_eqI_degree[where A="set xs"])
  show "\<And>x. x \<in> set xs \<Longrightarrow> poly p x = poly q x" using equal by simp
  show "degree p < card (set xs)" using p_degree distinct by (simp add: distinct_card)
  show "degree q < card (set xs)" using q_degree distinct by (simp add: distinct_card)
qed

text \<open>Strided power domains and interpolation over arbitrary distinct lists
provide the mathematical contracts used by each concrete FRI round.\<close>

lemma lagrange_list_reproduces:
  fixes xs :: "'a::field list"
  assumes distinct: "distinct xs" and lengths: "length ys = length xs"
  shows "map (poly (lagrange_interpolation_poly (zip xs ys))) xs = ys"
proof (rule nth_equalityI)
  show "length (map (poly (lagrange_interpolation_poly (zip xs ys))) xs) = length ys"
    using lengths by simp
  fix i assume i: "i < length (map (poly (lagrange_interpolation_poly (zip xs ys))) xs)"
  have pair: "(xs ! i, ys ! i) \<in> set (zip xs ys)"
    using nth_mem[of i "zip xs ys"] i lengths by simp
  have dist: "distinct (map fst (zip xs ys))" using distinct lengths by simp
  have eval: "poly (lagrange_interpolation_poly (zip xs ys)) (xs ! i) = ys ! i"
    by (rule lagrange_interpolation_poly[OF dist refl pair])
  show "map (poly (lagrange_interpolation_poly (zip xs ys))) xs ! i = ys ! i"
    using i eval by simp
qed

lemma lagrange_list_degree_iff:
  fixes xs :: "'a::field list"
  assumes distinct: "distinct xs" and lengths: "length ys = length xs"
  shows "(\<exists>p. degree p \<le> d \<and> ys = map (poly p) xs) \<longleftrightarrow>
    degree (lagrange_interpolation_poly (zip xs ys)) \<le> d"
proof
  assume low: "\<exists>p. degree p \<le> d \<and> ys = map (poly p) xs"
  then obtain p where degree: "degree p \<le> d" and table: "ys = map (poly p) xs" by blast
  have reproduces: "map (poly (lagrange_interpolation_poly (zip xs ys))) xs = ys"
    by (rule lagrange_list_reproduces[OF distinct lengths])
  show "degree (lagrange_interpolation_poly (zip xs ys)) \<le> d"
  proof (cases "length xs - 1 \<le> d")
    case True
    show ?thesis using degree_lagrange_interpolation_poly[of "zip xs ys"] lengths True by simp
  next
    case False
    have nonempty: "xs \<noteq> []" using False by auto
    have interp_degree: "degree (lagrange_interpolation_poly (zip xs ys)) < length xs"
    proof -
      have "degree (lagrange_interpolation_poly (zip xs ys)) \<le> length xs - 1"
        using degree_lagrange_interpolation_poly[of "zip xs ys"] lengths by simp
      also have "length xs - 1 < length xs" using nonempty by simp
      finally show ?thesis .
    qed
    have p_degree: "degree p < length xs" using degree False by linarith
    have equal: "lagrange_interpolation_poly (zip xs ys) = p"
      by (rule polynomial_eq_on_evaluation_list[OF distinct interp_degree p_degree])
        (use reproduces table in simp)
    show ?thesis using equal degree by simp
  qed
next
  assume degree: "degree (lagrange_interpolation_poly (zip xs ys)) \<le> d"
  show "\<exists>p. degree p \<le> d \<and> ys = map (poly p) xs"
    using degree lagrange_list_reproduces[OF distinct lengths]
    by (intro exI[of _ "lagrange_interpolation_poly (zip xs ys)"]) simp
qed

lemma polynomial_evaluation_agreement_bound:
  fixes p q :: "'a::idom poly"
  assumes distinct: "distinct xs" and different: "p \<noteq> q"
  shows "card {i. i < length xs \<and> poly p (xs ! i) = poly q (xs ! i)} \<le>
    max (degree p) (degree q)"
proof -
  let ?A = "{i. i < length xs \<and> poly p (xs ! i) = poly q (xs ! i)}"
  have nonzero: "p - q \<noteq> 0" using different by simp
  have inj: "inj_on (nth xs) ?A" by (rule inj_on_nth[OF distinct]) simp
  have subset: "nth xs ` ?A \<subseteq> {x. poly (p - q) x = 0}" by auto
  have "card ?A = card (nth xs ` ?A)" by (simp add: card_image inj)
  also have "... \<le> card {x. poly (p - q) x = 0}"
    by (rule card_mono[OF poly_roots_finite[OF nonzero] subset])
  also have "... \<le> degree (p - q)" by (rule card_poly_roots_bound[OF nonzero])
  also have "... \<le> max (degree p) (degree q)" by (rule degree_diff_le_max)
  finally show ?thesis .
qed

text \<open>Separated degree ranges bound residual agreement after a fold.
The caller supplies the fold cap and proves the evaluation domain distinct.\<close>

lemma polynomial_evaluation_residual_agreement_bound:
  fixes p q :: "'a::idom poly"
  assumes distinct: "distinct xs"
    and low: "degree q \<le> k"
    and high: "k < degree p"
    and cap: "degree p \<le> n"
  shows "card {i. i < length xs \<and> poly p (xs ! i) = poly q (xs ! i)} \<le> n"
proof -
  have different: "p \<noteq> q" using low high by auto
  have lower: "degree q \<le> degree p" using low high by linarith
  have "card {i. i < length xs \<and> poly p (xs ! i) = poly q (xs ! i)} \<le>
      max (degree p) (degree q)"
    by (rule polynomial_evaluation_agreement_bound[OF distinct different])
  also have "max (degree p) (degree q) \<le> n"
    using lower cap by simp
  finally show ?thesis .
qed

definition evaluation_code_words ::
  "nat \<Rightarrow> 'a::idom list \<Rightarrow> (nat \<Rightarrow> 'a) set"
where
  "evaluation_code_words d xs =
    {nth (map (poly p) xs) | p. degree p \<le> d}"

end
