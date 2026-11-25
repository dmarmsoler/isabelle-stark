(*  Title:      Soundness_FRI_Full_Cover_Reasons.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_Full_Cover_Reasons
  imports
  "Stark.Soundness_FRI"
begin

context soundness
begin

lemma fri_final_constant_consistent_low_degree_if_lengths:
  assumes final: "fri_final_constant_consistent table final_value"
    and len: "length table = length fri_dom"
  shows "fri_table_low_degree_on d fri_dom table"
proof -
  have table: "table = map (poly [:final_value:]) fri_dom"
  proof (rule nth_equalityI)
    show "length table = length (map (poly [:final_value:]) fri_dom)"
      using len by simp
  next
    fix i
    assume i_bound: "i < length table"
    have "table ! i = final_value"
      by (rule fri_final_constant_consistent_nth[OF final i_bound])
    then show "table ! i = map (poly [:final_value:]) fri_dom ! i"
      using i_bound len by simp
  qed
  show ?thesis
    unfolding fri_table_low_degree_on_def
    using table by (intro exI[where x="[:final_value:]"]) simp
qed

end

end
