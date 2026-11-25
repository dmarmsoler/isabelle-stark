(*  Title:      Soundness_FRI_Polynomial_Fold_Bounds.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_Polynomial_Fold_Bounds
  imports
  "Stark.Soundness_FRI_Padded_Degree"
  "FRI_Mathematics.Polynomial_Parity"
begin

context soundness
begin

definition fri_low_fold_challenges
  :: "'f poly \<Rightarrow> nat \<Rightarrow> 'f set"
where
  "fri_low_fold_challenges p k =
    {b. degree (fri_symbolic_fold_polynomial p b) \<le> k}"

lemma card_fri_low_fold_challenges_le_one:
  assumes high: "degree p > 2 * k + 1"
  shows "card (fri_low_fold_challenges p k) \<le> 1"
  using Polynomial_Parity.parity_low_fold_challenges_card_le_one[OF high]
  by (simp add: fri_low_fold_challenges_def fri_symbolic_fold_polynomial_def CP_def monom_0 add.commute)

end

end
