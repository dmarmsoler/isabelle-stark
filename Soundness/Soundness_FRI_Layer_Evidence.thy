(*  Title:      Soundness_FRI_Layer_Evidence.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_Layer_Evidence
  imports
  "Stark.Soundness_FRI"
begin

context soundness
begin

definition fri_layer_step_evidence
  :: "'f \<Rightarrow> 'f \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow>
      nat \<Rightarrow> 'f \<Rightarrow> 'f list \<Rightarrow> 'f \<Rightarrow> 'f list \<Rightarrow>
      nat \<Rightarrow> 'f \<Rightarrow> 'f list \<Rightarrow> bool"
where
  "fri_layer_step_evidence rt ch len idx pw sibling_idx
      xp xp_path xn xn_path next_idx next_value chunk \<longleftrightarrow>
    sibling_idx = fri_sibling_index len idx \<and>
    next_idx = idx mod (len div 2) \<and>
    next_value =
      fri_fold_value ch xp xn
        (fri_fold_denominator ((h ^ idx) * shift) pw) \<and>
    fri_layer_opening_chunk len xp xp_path xn xn_path chunk"

definition fri_round_layer_evidence
  :: "'f list \<Rightarrow> 'f list \<Rightarrow> nat list \<Rightarrow>
      nat \<Rightarrow> nat \<Rightarrow> 'f list list list \<Rightarrow> bool"
where
  "fri_round_layer_evidence roots challenges query_idxs round_idx
      layer_idx round_layers \<longleftrightarrow>
    round_idx < length query_idxs \<and>
    layer_idx < length roots \<and>
    length challenges = length roots \<and>
    length round_layers = length query_idxs \<and>
    (\<exists>xp xp_path xn xn_path.
      fri_layer_step_evidence
        (roots ! layer_idx)
        (challenges ! layer_idx)
        (fri_layer_lengths (length roots) (clength * scale) ! layer_idx)
        (fri_layer_indices (length roots) (query_idxs ! round_idx)
          (clength * scale) ! layer_idx)
        (2 ^ layer_idx)
        (fri_sibling_index
          (fri_layer_lengths (length roots) (clength * scale) ! layer_idx)
          (fri_layer_indices (length roots) (query_idxs ! round_idx)
            (clength * scale) ! layer_idx))
        xp xp_path xn xn_path
        ((fri_layer_indices (length roots) (query_idxs ! round_idx)
            (clength * scale) ! layer_idx) mod
          ((fri_layer_lengths (length roots) (clength * scale) ! layer_idx)
            div 2))
        (fri_fold_value (challenges ! layer_idx) xp xn
          (fri_fold_denominator
            ((h ^
              (fri_layer_indices (length roots) (query_idxs ! round_idx)
                (clength * scale) ! layer_idx)) * shift)
            (2 ^ layer_idx)))
        (round_layers ! round_idx ! layer_idx))"

definition fri_all_round_layer_evidence
  :: "'f list \<Rightarrow> 'f list \<Rightarrow> nat list \<Rightarrow>
      'f list list list \<Rightarrow> bool"
where
  "fri_all_round_layer_evidence roots challenges query_idxs round_layers
    \<longleftrightarrow>
      length challenges = length roots \<and>
      length round_layers = length query_idxs \<and>
      (\<forall>round_idx < length query_idxs.
        \<forall>layer_idx < length roots.
          fri_round_layer_evidence roots challenges query_idxs round_idx
            layer_idx round_layers)"

definition fri_evidence_layer_len :: "'f list \<Rightarrow> nat \<Rightarrow> nat"
where
  "fri_evidence_layer_len roots layer_idx =
    fri_layer_lengths (length roots) (clength * scale) ! layer_idx"

definition fri_evidence_layer_idx
  :: "'f list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat"
where
  "fri_evidence_layer_idx roots query_idxs round_idx layer_idx =
    fri_layer_indices (length roots) (query_idxs ! round_idx)
      (clength * scale) ! layer_idx"

definition fri_evidence_next_idx
  :: "'f list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat"
where
  "fri_evidence_next_idx roots query_idxs round_idx layer_idx =
    fri_evidence_layer_idx roots query_idxs round_idx layer_idx mod
      (fri_evidence_layer_len roots layer_idx div 2)"

definition fri_sampled_table_fold
  :: "'f \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'f list \<Rightarrow>
      'f list \<Rightarrow> 'f list \<Rightarrow> 'f \<Rightarrow> bool"
where
  "fri_sampled_table_fold ch len idx pw fri_dom layer chunk next_value
    \<longleftrightarrow>
      (\<exists>xp xp_path xn xn_path.
        fri_layer_opening_chunk len xp xp_path xn xn_path chunk \<and>
        fri_opening_matches_table len idx layer xp xn \<and>
        fri_dom ! idx = (h ^ idx * shift) ^ pw \<and>
        next_value = fri_table_fold_value ch layer fri_dom len pw idx)"

lemma fri_layer_step_evidenceI:
  assumes "sibling_idx = fri_sibling_index len idx"
    and "next_idx = idx mod (len div 2)"
    and "next_value =
      fri_fold_value ch xp xn
        (fri_fold_denominator ((h ^ idx) * shift) pw)"
    and "fri_layer_opening_chunk len xp xp_path xn xn_path chunk"
  shows "fri_layer_step_evidence rt ch len idx pw sibling_idx
    xp xp_path xn xn_path next_idx next_value chunk"
  using assms unfolding fri_layer_step_evidence_def by simp

lemma fri_layer_step_evidenceD:
  assumes "fri_layer_step_evidence rt ch len idx pw sibling_idx
    xp xp_path xn xn_path next_idx next_value chunk"
  shows "sibling_idx = fri_sibling_index len idx"
    and "next_idx = idx mod (len div 2)"
    and "next_value =
      fri_fold_value ch xp xn
        (fri_fold_denominator ((h ^ idx) * shift) pw)"
    and "fri_layer_opening_chunk len xp xp_path xn xn_path chunk"
  using assms unfolding fri_layer_step_evidence_def by simp_all

lemma fri_layer_opening_chunk_values_unique:
  assumes first:
    "fri_layer_opening_chunk len xp xp_path xn xn_path chunk"
    and second:
    "fri_layer_opening_chunk len yp yp_path yn yn_path chunk"
  shows "xp = yp"
    and "xn = yn"
proof -
  have chunk_eq:
    "[xp] @ xp_path @ [xn] @ xn_path =
      [yp] @ yp_path @ [yn] @ yn_path"
    using first second unfolding fri_layer_opening_chunk_def by simp
  then show "xp = yp"
    by simp
  have len_eq: "length xp_path = length yp_path"
    using first second unfolding fri_layer_opening_chunk_def by simp
  have left:
    "([xp] @ xp_path @ [xn] @ xn_path) ! Suc (length xp_path) = xn"
    by simp
  have right:
    "([yp] @ yp_path @ [yn] @ yn_path) ! Suc (length xp_path) = yn"
    using len_eq by simp
  show "xn = yn"
    using chunk_eq left right by metis
qed

lemma fri_layer_step_evidence_fold_table_if_opening_matches:
  assumes evidence:
    "fri_layer_step_evidence rt ch len idx pw sibling_idx
      xp xp_path xn xn_path next_idx next_value chunk"
    and dom_i: "fri_dom ! idx = (h ^ idx * shift) ^ pw"
    and match: "fri_opening_matches_table len idx layer xp xn"
  shows "next_value = fri_table_fold_value ch layer fri_dom len pw idx"
proof -
  have next_value_eq:
    "next_value =
      fri_fold_value ch xp xn
        (fri_fold_denominator ((h ^ idx) * shift) pw)"
    using fri_layer_step_evidenceD(3)[OF evidence] .
  also have "... = fri_table_fold_value ch layer fri_dom len pw idx"
    by (rule fri_fold_value_eq_table_fold_value[OF dom_i match])
  finally show ?thesis .
qed

lemma fri_layer_step_evidence_fold_table_if_matching_chunk:
  assumes evidence:
    "fri_layer_step_evidence rt ch len idx pw sibling_idx
      xp xp_path xn xn_path next_idx next_value chunk"
    and dom_i: "fri_dom ! idx = (h ^ idx * shift) ^ pw"
    and chunk_match:
      "fri_layer_opening_chunk len yp yp_path yn yn_path chunk"
    and table_match: "fri_opening_matches_table len idx layer yp yn"
  shows "next_value = fri_table_fold_value ch layer fri_dom len pw idx"
proof -
  have step_chunk: "fri_layer_opening_chunk len xp xp_path xn xn_path chunk"
    by (rule fri_layer_step_evidenceD(4)[OF evidence])
  have xp_eq: "xp = yp"
    by (rule fri_layer_opening_chunk_values_unique(1)
        [OF step_chunk chunk_match])
  have xn_eq: "xn = yn"
    by (rule fri_layer_opening_chunk_values_unique(2)
        [OF step_chunk chunk_match])
  have table_match':
    "fri_opening_matches_table len idx layer xp xn"
    using table_match xp_eq xn_eq by simp
  show ?thesis
    by (rule fri_layer_step_evidence_fold_table_if_opening_matches
        [OF evidence dom_i table_match'])
qed

lemma fri_sampled_table_foldI:
  assumes
    "fri_layer_opening_chunk len xp xp_path xn xn_path chunk"
    and "fri_opening_matches_table len idx layer xp xn"
    and "fri_dom ! idx = (h ^ idx * shift) ^ pw"
    and "next_value = fri_table_fold_value ch layer fri_dom len pw idx"
  shows "fri_sampled_table_fold ch len idx pw fri_dom layer chunk
    next_value"
  using assms unfolding fri_sampled_table_fold_def by blast

lemma fri_sampled_table_foldE:
  assumes "fri_sampled_table_fold ch len idx pw fri_dom layer chunk
    next_value"
  obtains xp xp_path xn xn_path
  where "fri_layer_opening_chunk len xp xp_path xn xn_path chunk"
    and "fri_opening_matches_table len idx layer xp xn"
    and "fri_dom ! idx = (h ^ idx * shift) ^ pw"
    and "next_value = fri_table_fold_value ch layer fri_dom len pw idx"
  using assms unfolding fri_sampled_table_fold_def by blast

lemma fri_layer_step_evidence_sampled_table_fold_if_matching_chunk:
  assumes evidence:
    "fri_layer_step_evidence rt ch len idx pw sibling_idx
      xp xp_path xn xn_path next_idx next_value chunk"
    and dom_i: "fri_dom ! idx = (h ^ idx * shift) ^ pw"
    and chunk_match:
      "fri_layer_opening_chunk len yp yp_path yn yn_path chunk"
    and table_match: "fri_opening_matches_table len idx layer yp yn"
  shows "fri_sampled_table_fold ch len idx pw fri_dom layer chunk
    next_value"
proof -
  have fold_eq:
    "next_value = fri_table_fold_value ch layer fri_dom len pw idx"
    by (rule fri_layer_step_evidence_fold_table_if_matching_chunk
        [OF evidence dom_i chunk_match table_match])
  show ?thesis
    by (rule fri_sampled_table_foldI
        [OF chunk_match table_match dom_i fold_eq])
qed

end

end
