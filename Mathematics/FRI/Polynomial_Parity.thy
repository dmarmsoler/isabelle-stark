(*  Title:      Polynomial_Parity.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Polynomial_Parity
imports "Code_Proximity_Library.Indexed_Lists"
  "FRI_Mathematics.Affine_Polynomial_Reconstruction"
begin

text \<open>Coefficient selection uses native lists and polynomials. Degree bounds
need no characteristic restriction; reconstruction through division requires
characteristic different from two and, for the odd part, a nonzero point.\<close>




lemma parity_coefficients:
  fixes q :: "'a::zero poly"
  shows "coeff (Poly (nths (coeffs q) {i. even i})) n = coeff q (2*n)"
    and "coeff (Poly (nths (coeffs q) {i. odd i})) n = coeff q (2*n+1)"
  using nth_default_parity_nths[where z=0 and xs="coeffs q" and n=n]
  by (simp_all add: nth_default_coeffs_eq)


lemma poly_parity_list_evaluation:
  fixes xs :: "'a::comm_ring_1 list"
  shows "poly (Poly xs) x =
    poly (Poly (nths xs {i. even i})) (x*x) +
      x * poly (Poly (nths xs {i. odd i})) (x*x)"
  by (induction xs) (auto simp: nths_Cons algebra_simps)


lemma coefficient_stride_degree:
  fixes p q :: "'a::zero poly"
  assumes stride: "0 < d"
    and sampling: "\<And>i. coeff p i = coeff q (d * i + r)"
  shows "degree p \<le> degree q div d"
proof (rule degree_le, intro allI impI)
  fix i assume large: "degree q div d < i"
  have base: "degree q < d * i"
    using large stride by (simp add: div_less_iff_less_mult mult.commute)
  have bound: "degree q < d * i + r" using base by linarith
  show "coeff p i = 0" using sampling[of i] coeff_eq_0[OF bound] by simp
qed

lemma parity_degrees:
  fixes q :: "'a::zero poly"
  shows "degree (Poly (nths (coeffs q) {i. even i})) \<le> degree q div 2"
    and "degree (Poly (nths (coeffs q) {i. odd i})) \<le> degree q div 2"
proof -
  show "degree (Poly (nths (coeffs q) {i. even i})) \<le> degree q div 2"
    by (rule coefficient_stride_degree[where d=2 and r=0])
      (use parity_coefficients(1)[where q=q] in auto)
  show "degree (Poly (nths (coeffs q) {i. odd i})) \<le> degree q div 2"
    by (rule coefficient_stride_degree[where d=2 and r=1])
      (use parity_coefficients(2)[where q=q] in auto)
qed

lemma parity_even_reconstruct:
  fixes q :: "'a::field poly"
  assumes two: "(2::'a) \<noteq> 0"
  shows "poly (Poly (nths (coeffs q) {i. even i})) (x*x) = (poly q x + poly q (-x)) / 2"
  using poly_parity_list_evaluation[of "coeffs q" x]
    poly_parity_list_evaluation[of "coeffs q" "-x"] two
  by (simp add: field_simps)

lemma parity_odd_reconstruct:
  fixes q :: "'a::field poly"
  assumes two: "(2::'a) \<noteq> 0" and nonzero: "x \<noteq> 0"
  shows "poly (Poly (nths (coeffs q) {i. odd i})) (x*x) = (poly q x - poly q (-x)) / (2*x)"
  using poly_parity_list_evaluation[of "coeffs q" x]
    poly_parity_list_evaluation[of "coeffs q" "-x"] two nonzero
  by (simp add: field_simps)

lemma parity_affine_fold_eval:
  fixes q :: "'a::field poly"
  assumes two: "(2::'a) \<noteq> 0" and nonzero: "x \<noteq> 0"
  shows "(poly q x + poly q (-x)) / 2 + b * ((poly q x - poly q (-x)) / (2*x)) =
    poly ([:b:] * Poly (nths (coeffs q) {i. odd i}) + Poly (nths (coeffs q) {i. even i})) (x*x)"
  using parity_even_reconstruct[OF two, where q=q and x=x]
    parity_odd_reconstruct[OF two nonzero, where q=q]
  by (simp add: add.commute)

lemma parity_affine_fold_degree:
  fixes q :: "'a::comm_ring_1 poly"
  shows "degree ([:b:] * Poly (nths (coeffs q) {i. odd i}) + Poly (nths (coeffs q) {i. even i})) \<le> degree q div 2"
proof (rule degree_add_le)
  show "degree ([:b:] * Poly (nths (coeffs q) {i. odd i})) \<le> degree q div 2"
    using degree_mult_le[of "[:b:]" "Poly (nths (coeffs q) {i. odd i})"]
      parity_degrees(2)[where q=q] by simp
  show "degree (Poly (nths (coeffs q) {i. even i})) \<le> degree q div 2"
    by (rule parity_degrees(1))
qed




text \<open>Recomposition is an identity of polynomial constructors, including in
characteristic two. The converse fold-degree and cardinality bounds use distinct
challenges and hold over every field.\<close>

lemma poly_parity_list_recompose:
 fixes xs::"'a::comm_semiring_1 list"
 shows "Poly xs=pcompose(Poly(nths xs {i. even i}))[:0,0,1:]+
   [:0,1:]*pcompose(Poly(nths xs {i. odd i}))[:0,0,1:]"
 proof(induction xs)
 case Nil then show ?case by simp
next
 case (Cons a xs)
 then show ?case
 by (simp add: nths_Cons pcompose_pCons algebra_simps)
qed

lemma parity_two_low_folds_degree:
 fixes p::"'a::field poly"
 assumes different:"b\<noteq>b0"
  and first:"degree(Poly(nths(coeffs p){i. even i})+smult b0(Poly(nths(coeffs p){i. odd i})))\<le>k"
  and second:"degree(Poly(nths(coeffs p){i. even i})+smult b(Poly(nths(coeffs p){i. odd i})))\<le>k"
 shows "degree p\<le>2*k+1"
proof -
 have parts:"degree(Poly(nths(coeffs p){i. even i}))\<le>k \<and> degree(Poly(nths(coeffs p){i. odd i}))\<le>k"
  by(rule Polynomial_Fold_Reconstruction.two_affine_folds_parts_degree[OF different first second])
 have shape:"p=pcompose(Poly(nths(coeffs p){i. even i}))[:0,0,1:]+
   [:0,1:]*pcompose(Poly(nths(coeffs p){i. odd i}))[:0,0,1:]"
  using Polynomial_Parity.poly_parity_list_recompose[where xs="coeffs p"] by simp
 show ?thesis
  using Polynomial_Fold_Reconstruction.binary_recomposition_degree[OF parts(1)[THEN conjunct1] parts(1)[THEN conjunct2]] shape by simp
qed

lemma parity_low_fold_challenges_card_le_one:
 fixes p::"'a::field poly"
 assumes high:"2*k+1<degree p"
 shows "card {b. degree(Poly(nths(coeffs p){i. even i})+
   smult b(Poly(nths(coeffs p){i. odd i})))\<le>k}\<le>1"
proof -
 let ?bad="{b. degree(Poly(nths(coeffs p){i. even i})+
   smult b(Poly(nths(coeffs p){i. odd i})))\<le>k}"
 show ?thesis
 proof(cases "?bad={}")
  case True then show ?thesis by simp
 next
  case False
  then obtain anchor where anchor:"anchor\<in>?bad" by blast
  have subset:"?bad\<subseteq>{anchor}"
  proof
   fix b assume b:"b\<in>?bad"
   have "b=anchor"
   proof(rule ccontr)
    assume diff:"b\<noteq>anchor"
    have "degree p\<le>2*k+1"
     by(rule Polynomial_Parity.parity_two_low_folds_degree[OF diff])
      (use anchor b in auto)
    then show False using high by simp
   qed
   then show "b\<in>{anchor}" by simp
  qed
  have "card ?bad\<le>card {anchor}" by (rule card_mono[OF _ subset]) simp
  then show ?thesis by simp
 qed
qed

end
