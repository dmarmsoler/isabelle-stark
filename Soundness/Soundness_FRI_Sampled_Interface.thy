(*  Title:      Soundness_FRI_Sampled_Interface.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_Sampled_Interface
  imports
  "Stark.Soundness_Core_Base"
begin

context soundness
begin

definition fri_query_index_list_space :: "nat list set"
where
  "fri_query_index_list_space =
    {query_idxs. length query_idxs = rounds \<and>
      set query_idxs \<subseteq> query_sample_space}"

lemma finite_fri_query_index_list_space:
  "finite fri_query_index_list_space"
proof -
  have subset:
    "fri_query_index_list_space \<subseteq>
      {query_idxs. set query_idxs \<subseteq> query_sample_space \<and>
        length query_idxs = rounds}"
    unfolding fri_query_index_list_space_def by auto
  have finite_super:
    "finite
      {query_idxs. set query_idxs \<subseteq> query_sample_space \<and>
        length query_idxs = rounds}"
    by (rule finite_lists_length_eq[OF finite_query_sample_space])
  show ?thesis
    by (rule finite_subset[OF subset finite_super])
qed

end

end
