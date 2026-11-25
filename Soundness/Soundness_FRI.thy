(*  Title:      Soundness_FRI.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI
  imports
  "Stark.Soundness_Core_Events" "FRI_Mathematics.Affine_Challenge_Bounds" "Stark.Probability_WP_Bounds"
begin
setup \<open>Native_Probability_Visibility.restore\<close>

context soundness
begin

definition fri_table_fold_value
  :: "'f \<Rightarrow> 'f list \<Rightarrow> 'f list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'f"
  where
    "fri_table_fold_value b layer fri_dom len pw i =
      fri_fold_value b (layer ! i) (layer ! fri_sibling_index len i)
        (fri_fold_denominator (fri_dom ! i) 1)"

definition fri_opening_matches_table
  :: "nat \<Rightarrow> nat \<Rightarrow> 'f list \<Rightarrow> 'f \<Rightarrow> 'f \<Rightarrow> bool"
  where
    "fri_opening_matches_table len idx layer xp xn \<longleftrightarrow>
      idx < len \<and>
      len \<le> length layer \<and>
      layer ! idx = xp \<and>
      layer ! fri_sibling_index len idx = xn"

lemma fri_opening_matches_tableD:
  assumes "fri_opening_matches_table len idx layer xp xn"
  shows "idx < len"
    and "len \<le> length layer"
    and "layer ! idx = xp"
    and "layer ! fri_sibling_index len idx = xn"
  using assms unfolding fri_opening_matches_table_def by auto

lemma fri_fold_value_eq_table_fold_value:
  assumes dom_idx: "fri_dom ! idx = (h ^ idx * shift) ^ pw"
    and match: "fri_opening_matches_table len idx layer xp xn"
  shows
    "fri_fold_value b xp xn (fri_fold_denominator (h ^ idx * shift) pw) =
      fri_table_fold_value b layer fri_dom len pw idx"
  using dom_idx fri_opening_matches_tableD(3,4)[OF match]
  unfolding fri_table_fold_value_def fri_fold_denominator_def by simp

definition fri_fold_coeff_pair :: "'f \<Rightarrow> 'f \<Rightarrow> 'f \<Rightarrow> 'f \<times> 'f"
  where
    "fri_fold_coeff_pair xp xn denom =
      ((xp + xn) div 2, (xp - xn) div denom)"

definition fri_multiround_bad_challenge_lists
  :: "nat \<Rightarrow> (nat \<Rightarrow> 'f list \<Rightarrow> 'f set) \<Rightarrow> 'f list set"
  where
    "fri_multiround_bad_challenge_lists n bad =
      {bs \<in> fri_challenge_space n.
        \<exists>i < n. bs ! i \<in> bad i (take i bs)}"

definition fri_final_constant_consistent :: "'f list \<Rightarrow> 'f \<Rightarrow> bool"
  where
    "fri_final_constant_consistent layer final \<longleftrightarrow>
      (\<forall>x \<in> set layer. x = final)"

lemma fri_final_constant_consistent_nth:
  assumes "fri_final_constant_consistent layer final"
    and "i < length layer"
  shows "layer ! i = final"
  using assms unfolding fri_final_constant_consistent_def
  by (simp add: nth_mem)

definition fri_table_low_degree_on :: "nat \<Rightarrow> 'f list \<Rightarrow> 'f list \<Rightarrow> bool"
  where
    "fri_table_low_degree_on d fri_dom table \<longleftrightarrow>
      (\<exists>p. degree p \<le> d \<and> table = map (poly p) fri_dom)"





definition trace_fri_algebraic_round_count :: nat
  where
    "trace_fri_algebraic_round_count =
      fri_round_count_for_degree_bound (clength - 1)"

lemma trace_fri_algebraic_round_count_eq:
  "trace_fri_algebraic_round_count = ceil_log clength"
  unfolding trace_fri_algebraic_round_count_def
    fri_round_count_for_degree_bound_def
  using clength_pos by simp

end

end
