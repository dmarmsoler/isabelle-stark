(*  Title:      Polynomial_Root_Products.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Polynomial_Root_Products
  imports
  "HOL-Computational_Algebra.Polynomial"
begin

definition poly_root_product :: "'a::idom list \<Rightarrow> 'a poly" where
  "poly_root_product roots = prod_list (map (\<lambda>r. [:-r,1:]) roots)"

lemma poly_root_product_Nil [simp]: "poly_root_product [] = 1"
  by (simp add: poly_root_product_def)

lemma poly_root_product_Cons [simp]:
  "poly_root_product (r#roots) = [:-r,1:] * poly_root_product roots"
  by (simp add: poly_root_product_def)

lemma poly_root_product_fold:
  "fold (\<lambda>r acc. [:-r,1:] * acc) roots acc = poly_root_product roots * acc"
  by (induction roots arbitrary: acc)
    (simp_all only: fold_simps poly_root_product_Nil poly_root_product_Cons mult_1_left mult_1_right mult_ac)

lemma poly_root_product_append:
  "poly_root_product (xs@ys) = poly_root_product xs * poly_root_product ys"
  by (simp add: poly_root_product_def)

lemma poly_root_product_nonzero [simp]: "poly_root_product roots \<noteq> 0"
  by (induction roots) (simp_all del: mult_pCons_left)

lemma poly_root_product_degree [simp]:
  "degree (poly_root_product roots) = length roots"
  by (induction roots) (simp_all add: degree_mult_eq del: mult_pCons_left)

lemma poly_root_product_eval_zero_iff [simp]:
  "poly (poly_root_product roots) x = 0 \<longleftrightarrow> x\<in>set roots"
  by (induction roots) (auto simp: algebra_simps)

lemma poly_root_product_dvd:
  assumes vanish: "\<And>r. r\<in>set roots \<Longrightarrow> poly q r=0"
    and distinct: "distinct roots"
  shows "poly_root_product roots dvd q"
  using assms
proof (induction roots arbitrary: q)
  case Nil
  then show ?case by simp
next
  case (Cons r roots)
  have factor: "[:-r,1:] dvd q"
    using Cons.prems(1)[of r] by (simp add: poly_eq_0_iff_dvd)
  then obtain p where q: "q = [:-r,1:] * p" by (auto simp: dvd_def)
  have vanish: "\<And>x. x\<in>set roots \<Longrightarrow> poly p x=0"
    using Cons.prems unfolding q by (auto simp: algebra_simps)
  have "poly_root_product roots dvd p"
    by (rule Cons.IH[OF vanish]) (use Cons.prems(2) in auto)
  then show ?case unfolding q
    by (simp only: poly_root_product_Cons) (rule mult_dvd_mono, simp_all)
qed

end
