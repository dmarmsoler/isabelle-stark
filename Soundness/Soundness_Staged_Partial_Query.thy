(*  Title:      Soundness_Staged_Partial_Query.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_Staged_Partial_Query
  imports
  "Stark.Soundness_Partial_Merkle"
begin

context soundness
begin

definition partial_query_openings_consistent
  :: "'f authenticated_opening list \<Rightarrow>
      'f authenticated_opening list \<Rightarrow> 'f list \<Rightarrow> nat \<Rightarrow> bool"
where
  "partial_query_openings_consistent trace_openings composition_openings as idx
    \<longleftrightarrow>
      idx \<in> query_sample_space \<and>
      map opening_index trace_openings = powers_scaled idx \<and>
      map opening_index composition_openings =
        [idx, fri_sibling_index (scale * clength) idx] \<and>
      composition_openings \<noteq> [] \<and>
      opening_value (composition_openings ! 0) =
        cp_eval as (map opening_value trace_openings) (h ^ idx * shift)"

lemma partial_query_openings_consistentI:
  assumes idx_sample: "idx \<in> query_sample_space"
    and trace_indices:
      "map opening_index trace_openings = powers_scaled idx"
    and comp_indices:
      "map opening_index composition_openings =
        [idx, fri_sibling_index (scale * clength) idx]"
    and comp_value:
      "opening_value (composition_openings ! 0) =
        cp_eval as (map opening_value trace_openings) (h ^ idx * shift)"
  shows
    "partial_query_openings_consistent trace_openings composition_openings
      as idx"
proof -
  have comp_nonempty: "composition_openings \<noteq> []"
  proof -
    have "length (map opening_index composition_openings) =
        length [idx, fri_sibling_index (scale * clength) idx]"
      using arg_cong[OF comp_indices, of length] by simp
    then have "length composition_openings = 2"
      by simp
    then show ?thesis by auto
  qed
  show ?thesis
    unfolding partial_query_openings_consistent_def
    using idx_sample trace_indices comp_indices comp_nonempty comp_value
    by simp
qed

lemma table_agrees_with_authenticated_openings_values:
  assumes agrees:
      "table_agrees_with_authenticated_openings table len openings"
    and indices: "map opening_index openings = idxs"
  shows "map ((!) table) idxs = map opening_value openings"
proof (rule nth_equalityI)
  show "length (map ((!) table) idxs) = length (map opening_value openings)"
    by (simp add: indices[symmetric])
next
  fix i
  assume i_bound: "i < length (map ((!) table) idxs)"
  have i_openings: "i < length openings"
    using i_bound by (simp add: indices[symmetric])
  have opn_in: "openings ! i \<in> set openings"
    by (rule nth_mem[OF i_openings])
  have table_value:
    "table ! opening_index (openings ! i) = opening_value (openings ! i)"
    using agrees opn_in
    unfolding table_agrees_with_authenticated_openings_def by auto
  have "idxs ! i = opening_index (openings ! i)"
    using i_bound by (simp add: indices[symmetric])
  then show "map ((!) table) idxs ! i = map opening_value openings ! i"
    using table_value i_bound i_openings by simp
qed

end

end
