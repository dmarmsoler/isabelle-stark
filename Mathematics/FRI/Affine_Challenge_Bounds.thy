(*  Title:      Affine_Challenge_Bounds.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Affine_Challenge_Bounds
imports "FRI_Mathematics.Affine_Polynomial_Reconstruction" "HOL-Probability.Probability_Mass_Function"
begin

lemma affine_collision_challenges:
  fixes a c a' c' :: "'f::field"
  assumes different: "(a,c)\<noteq>(a',c')"
  shows "{b. a+b*c=a'+b*c'} =
    (if c=c' then {} else {(a'-a)/(c-c')})"
proof (cases "c=c'")
  case True
  then show ?thesis using different by auto
next
  case False
  have nz: "c-c'\<noteq>0" using False by simp
  show ?thesis using False nz
    by (auto simp: field_simps algebra_simps)
qed

lemma affine_collision_challenges_card_le_one:
  fixes a c a' c' :: "'f::field"
  assumes "(a,c)\<noteq>(a',c')"
  shows "card {b. a+b*c=a'+b*c'} \<le> 1"
  by (simp add: affine_collision_challenges[OF assms])

lemma affine_collision_probability:
  fixes a c a' c' :: "'f::field"
  assumes finite: "finite U" and nonempty: "U\<noteq>{}" and different: "(a,c)\<noteq>(a',c')"
  shows "measure (measure_pmf (pmf_of_set U)) {b. a+b*c=a'+b*c'} \<le>
    1 / real(card U)"
proof -
  have subcard: "card (U\<inter>{b. a+b*c=a'+b*c'}) \<le> card {b. a+b*c=a'+b*c'}"
    by (rule card_mono) (auto simp: affine_collision_challenges[OF different])
  have card: "card (U\<inter>{b. a+b*c=a'+b*c'}) \<le> 1"
    by (rule order_trans[OF subcard affine_collision_challenges_card_le_one[OF different]])
  show ?thesis
    unfolding measure_pmf_of_set[OF nonempty finite]
    by (rule divide_right_mono) (use card in auto)
qed

text \<open>The values and denominator are fixed before the challenge is sampled.
This is a one-fold collision bound, not a complete proximity theorem.\<close>

lemma affine_fold_collision_probability:
  fixes xp xn yp yn denom :: "'f::field"
  assumes finite: "finite U" and nonempty: "U\<noteq>{}"
    and two: "(2::'f)\<noteq>0" and denom: "denom\<noteq>0"
    and different: "(xp,xn)\<noteq>(yp,yn)"
  shows "measure (measure_pmf (pmf_of_set U))
    {b. fst(affine_fold_pair xp xn denom)+ b * snd(affine_fold_pair xp xn denom)=
        fst(affine_fold_pair yp yn denom)+ b * snd(affine_fold_pair yp yn denom)}
    \<le> 1 / real(card U)"
proof -
  have coeffs: "affine_fold_pair xp xn denom\<noteq>affine_fold_pair yp yn denom"
    using affine_fold_pair_injective[OF two denom] different by auto
  show ?thesis
    by (rule affine_collision_probability[OF finite nonempty])
       (use coeffs in \<open>auto simp: prod_eq_iff\<close>)
qed

end
