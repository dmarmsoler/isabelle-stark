(*  Title:      Affine_Polynomial_Reconstruction.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Affine_Polynomial_Reconstruction
imports
  "HOL-Computational_Algebra.Polynomial"
begin

setup \<open>Sign.root_path #> Sign.add_path "Polynomial_Fold_Reconstruction"\<close>

definition affine_fold_pair :: "'a::field \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a \<times> 'a" where
  "affine_fold_pair xp xn d = ((xp + xn) / 2, (xp - xn) / d)"

lemma affine_fold_pair_injective:
  fixes xp xn yp yn d :: "'a::field"
  assumes two: "(2::'a) \<noteq> 0" and denom: "d \<noteq> 0"
    and pair: "affine_fold_pair xp xn d = affine_fold_pair yp yn d"
  shows "xp = yp \<and> xn = yn"
proof -
  have sum: "xp + xn = yp + yn" and diff: "xp - xn = yp - yn"
    using pair two denom unfolding affine_fold_pair_def
    by (blast dest: divide_cancel_right[THEN iffD1])+
  have "2 * xp = 2 * yp"
    using arg_cong2[OF sum diff, where f="(+)"]
    by (simp add: algebra_simps)
  then have "xp = yp" using two by simp
  then show ?thesis using sum by simp
qed

definition two_fold_odd_part :: "'a::field \<Rightarrow> 'a \<Rightarrow> 'a poly \<Rightarrow> 'a poly \<Rightarrow> 'a poly" where
  "two_fold_odd_part b0 b q0 q = [:inverse (b - b0):] * (q - q0)"

definition two_fold_even_part :: "'a::field \<Rightarrow> 'a \<Rightarrow> 'a poly \<Rightarrow> 'a poly \<Rightarrow> 'a poly" where
  "two_fold_even_part b0 b q0 q = q0 - [:b0:] * two_fold_odd_part b0 b q0 q"

definition two_fold_reconstruction :: "'a::field \<Rightarrow> 'a \<Rightarrow> 'a poly \<Rightarrow> 'a poly \<Rightarrow> 'a poly" where
  "two_fold_reconstruction b0 b q0 q =
    pcompose (two_fold_even_part b0 b q0 q) [:0,0,1:] +
      [:0,1:] * pcompose (two_fold_odd_part b0 b q0 q) [:0,0,1:]"

lemma two_fold_odd_part_degree:
  assumes "degree q0 \<le> k" "degree q \<le> k"
  shows "degree (two_fold_odd_part b0 b q0 q) \<le> k"
  unfolding two_fold_odd_part_def
  using degree_mult_le[of "[:inverse (b-b0):]" "q-q0"]
    degree_diff_le[OF assms(2,1)] by simp

lemma two_fold_even_part_degree:
  assumes "degree q0 \<le> k" "degree q \<le> k"
  shows "degree (two_fold_even_part b0 b q0 q) \<le> k"
proof -
  have "degree ([:b0:] * two_fold_odd_part b0 b q0 q) \<le> k"
    using degree_mult_le[of "[:b0:]" "two_fold_odd_part b0 b q0 q"]
      two_fold_odd_part_degree[OF assms, of b0 b] by (simp; linarith)
  then show ?thesis unfolding two_fold_even_part_def
    by (rule degree_diff_le[OF assms(1)])
qed

lemma two_fold_even_at_anchor:
  "poly (two_fold_even_part b0 b q0 q) x +
    b0 * poly (two_fold_odd_part b0 b q0 q) x = poly q0 x"
  by (simp add: two_fold_even_part_def)

lemma two_fold_at_other:
  assumes "b \<noteq> b0"
  shows "poly (two_fold_even_part b0 b q0 q) x +
    b * poly (two_fold_odd_part b0 b q0 q) x = poly q x"
proof -
  have nz: "b - b0 \<noteq> 0" using assms by simp
  have scaled: "(b - b0) * poly (two_fold_odd_part b0 b q0 q) x =
      poly q x - poly q0 x"
    unfolding two_fold_odd_part_def using nz by simp
  have "poly (two_fold_even_part b0 b q0 q) x +
      b * poly (two_fold_odd_part b0 b q0 q) x =
      poly q0 x + (b - b0) * poly (two_fold_odd_part b0 b q0 q) x"
    by (simp add: two_fold_even_part_def algebra_simps)
  then show ?thesis using scaled by simp
qed


text \<open>Two distinct affine folds recover their even and odd parts. Native
polynomial degree laws then bound recomposition through the square map.\<close>

lemma binary_recomposition_degree:
 fixes even_p odd_p::"'a::comm_semiring_1 poly"
 assumes e:"degree even_p\<le>k" and o:"degree odd_p\<le>k"
 shows "degree(pcompose even_p [:0,0,1:]+[:0,1:]*pcompose odd_p [:0,0,1:])\<le>2*k+1"
proof -
 have even:"degree(pcompose even_p [:0,0,1:])\<le>2*k"
  using degree_pcompose_le[of even_p "[:0,0,1:]"] e by simp
 have odd:"degree([:0,1:]*pcompose odd_p [:0,0,1:])\<le>2*k+1"
  using degree_mult_le[of "[:0,1:]" "pcompose odd_p [:0,0,1:]"]
   degree_pcompose_le[of odd_p "[:0,0,1:]"] o by simp
 show ?thesis
  using degree_add_le_max[of "pcompose even_p [:0,0,1:]" "[:0,1:]*pcompose odd_p [:0,0,1:]"] even odd by simp
qed

lemma two_fold_parts_recover:
 fixes epart opart::"'a::field poly"
 assumes different:"b\<noteq>b0"
 shows "Polynomial_Fold_Reconstruction.two_fold_odd_part b0 b
   (epart+smult b0 opart)(epart+smult b opart)=opart"
 and "Polynomial_Fold_Reconstruction.two_fold_even_part b0 b
   (epart+smult b0 opart)(epart+smult b opart)=epart"
proof -
 have odd:"Polynomial_Fold_Reconstruction.two_fold_odd_part b0 b
   (epart+smult b0 opart)(epart+smult b opart)=opart"
  using different
  by(simp add:Polynomial_Fold_Reconstruction.two_fold_odd_part_def smult_diff_left[symmetric])
 show "Polynomial_Fold_Reconstruction.two_fold_odd_part b0 b
   (epart+smult b0 opart)(epart+smult b opart)=opart" by(rule odd)
 show "Polynomial_Fold_Reconstruction.two_fold_even_part b0 b
   (epart+smult b0 opart)(epart+smult b opart)=epart"
  using odd by(simp add:Polynomial_Fold_Reconstruction.two_fold_even_part_def)
qed

lemma two_affine_folds_parts_degree:
 fixes epart opart::"'a::field poly"
 assumes different:"b\<noteq>b0"
  and first:"degree(epart+smult b0 opart)\<le>k"
  and second:"degree(epart+smult b opart)\<le>k"
 shows "degree epart\<le>k \<and> degree opart\<le>k"
proof -
 have even:"degree(Polynomial_Fold_Reconstruction.two_fold_even_part b0 b
   (epart+smult b0 opart)(epart+smult b opart))\<le>k"
  by(rule Polynomial_Fold_Reconstruction.two_fold_even_part_degree[OF first second])
 have odd:"degree(Polynomial_Fold_Reconstruction.two_fold_odd_part b0 b
   (epart+smult b0 opart)(epart+smult b opart))\<le>k"
  by(rule Polynomial_Fold_Reconstruction.two_fold_odd_part_degree[OF first second])
 show ?thesis
  using even odd Polynomial_Fold_Reconstruction.two_fold_parts_recover[OF different,where epart=epart and opart=opart] by simp
qed

end
