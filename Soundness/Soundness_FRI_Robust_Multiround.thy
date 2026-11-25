(*  Title:      Soundness_FRI_Robust_Multiround.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_Robust_Multiround
  imports
  "Stark.Soundness_FRI_Robust_RS_List" "Stark.Soundness_FRI_Robust_One_Round"
begin

context soundness
begin

definition fri_fold_next_agreement_indices ::
  "'f \<Rightarrow> nat \<Rightarrow> 'f list \<Rightarrow> 'f list \<Rightarrow> 'f list \<Rightarrow> nat set"
where
  "fri_fold_next_agreement_indices b len fri_dom current next =
    code_agreement_indices {..<length next}
      (fri_folded_received b len fri_dom current) (nth next)"

definition fri_canonical_table_decoder ::
  "nat \<Rightarrow> nat \<Rightarrow> 'f list \<Rightarrow> nat \<Rightarrow> 'f"
where
  "fri_canonical_table_decoder d i table =
    fri_rs_canonical_decoder
      (fri_degree_after i (fri_padded_degree_bound d))
      (fri_canonical_domain_at i) (nth table)"

end

end
