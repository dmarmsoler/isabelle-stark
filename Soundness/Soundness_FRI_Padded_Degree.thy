(*  Title:      Soundness_FRI_Padded_Degree.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_Padded_Degree
  imports
  "Stark.Soundness_Core_Base"
begin

context soundness
begin







definition fri_symbolic_fold_polynomial
  :: "'f poly \<Rightarrow> 'f \<Rightarrow> 'f poly"
where
  "fri_symbolic_fold_polynomial p b =
    CP b * poly_of_list (nths_pred (coeffs p) odd) +
      poly_of_list (nths_pred (coeffs p) even)"

end

end
