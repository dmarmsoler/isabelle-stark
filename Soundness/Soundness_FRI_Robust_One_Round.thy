(*  Title:      Soundness_FRI_Robust_One_Round.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_Robust_One_Round
  imports
  "Stark.Soundness_FRI"
begin

context soundness
begin

definition fri_folded_received ::
  "'f \<Rightarrow> nat \<Rightarrow> 'f list \<Rightarrow> 'f list \<Rightarrow> nat \<Rightarrow> 'f"
where
  "fri_folded_received b len fri_dom current =
    (\<lambda>i. fri_table_fold_value b current fri_dom len 1 i)"

end

end
