(*  Title:      Soundness_FRI_Robust_One_Round_Algebra.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_Robust_One_Round_Algebra
  imports
  "Stark.Soundness_FRI" "FRI_Mathematics.Affine_Polynomial_Reconstruction"
begin

context soundness
begin

lemma fri_fold_coeff_pair_eq_affine:
  "fri_fold_coeff_pair xp xn d = affine_fold_pair xp xn d"
  unfolding fri_fold_coeff_pair_def affine_fold_pair_def by simp

definition fri_two_fold_odd_part ::
  "'f \<Rightarrow> 'f \<Rightarrow> 'f poly \<Rightarrow> 'f poly \<Rightarrow> 'f poly"
where
  "fri_two_fold_odd_part b0 b q0 q =
    CP (inverse (b - b0)) * (q - q0)"

definition fri_two_fold_even_part ::
  "'f \<Rightarrow> 'f \<Rightarrow> 'f poly \<Rightarrow> 'f poly \<Rightarrow> 'f poly"
where
  "fri_two_fold_even_part b0 b q0 q =
    q0 - CP b0 * fri_two_fold_odd_part b0 b q0 q"

definition fri_two_fold_reconstruction ::
  "'f \<Rightarrow> 'f \<Rightarrow> 'f poly \<Rightarrow> 'f poly \<Rightarrow> 'f poly"
where
  "fri_two_fold_reconstruction b0 b q0 q =
    pcompose (fri_two_fold_even_part b0 b q0 q) [:0, 0, 1:] +
      [:0, 1:] *
        pcompose (fri_two_fold_odd_part b0 b q0 q) [:0, 0, 1:]"

end

end
