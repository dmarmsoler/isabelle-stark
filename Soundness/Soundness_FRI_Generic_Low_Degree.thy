(*  Title:      Soundness_FRI_Generic_Low_Degree.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_Generic_Low_Degree
  imports
  "Stark.Soundness_FRI_Layer_Evidence"
  "FRI_Mathematics.Modulo_Arithmetic"
  "Polynomial_Products.Cyclic_Power_Domains"
begin

context soundness
begin

definition generic_fri_partial_evidence
  :: "('f list \<Rightarrow> bool) \<Rightarrow> 'f list \<Rightarrow> nat \<Rightarrow>
      'f list \<Rightarrow> 'f list \<Rightarrow> 'f \<Rightarrow> nat list \<Rightarrow>
      'f list list list \<Rightarrow> bool"
where
  "generic_fri_partial_evidence low_degree candidate_table degree_bound
      roots challenges final_value query_idxs round_layers \<longleftrightarrow>
    length roots = fri_round_count_for_degree_bound degree_bound \<and>
    length challenges = length roots \<and>
    fri_all_round_layer_evidence roots challenges query_idxs round_layers"

definition generic_fri_bad_challenge_lists
  :: "nat \<Rightarrow> (nat \<Rightarrow> 'f list \<Rightarrow> 'f set) \<Rightarrow> 'f list set"
where
  "generic_fri_bad_challenge_lists n bad =
    fri_multiround_bad_challenge_lists n bad"

lemma fri_fold_value_swap_neg_denominator:
  "fri_fold_value b xp xn (- denom) =
    fri_fold_value b xn xp denom"
  unfolding fri_fold_value_def
  by (simp add: algebra_simps add_divide_distrib[symmetric])

lemma fri_layer_lengths_nth_div:
  assumes j_bound: "j < n"
  shows "fri_layer_lengths n len ! j = len div 2 ^ j"
  unfolding fri_layer_lengths_dyadic fri_layer_indices_dyadic
  by (rule dyadic_layer_lengths_nth_div[OF assms])

lemma fri_sibling_domain_round:
  assumes len_pos: "0 < len"
    and even_len: "2 dvd len"
    and round: "len * pw = clength * scale"
  shows
    "((h ^ ((i + len div 2) mod len)) * shift) ^ pw =
      - (((h ^ i) * shift) ^ pw)"
  by (rule shifted_power_half_turn[OF even_len round h_order h_half_order])

lemma fri_sibling_fold_denominator:
  assumes len_pos: "0 < len"
    and even_len: "2 dvd len"
    and round: "len * pw = clength * scale"
  shows
    "fri_fold_denominator ((h ^ fri_sibling_index len i * shift) ^ pw) 1 =
      - fri_fold_denominator ((h ^ i * shift) ^ pw) 1"
  using fri_sibling_domain_round[OF len_pos even_len round, of i]
  unfolding fri_sibling_index_def fri_fold_denominator_def
  by simp

lemma fri_sibling_index_involution_first_half:
  fixes len idx :: nat
  assumes even_len: "2 dvd len"
    and idx_bound: "idx < len div 2"
  shows "fri_sibling_index len (fri_sibling_index len idx) = idx"
proof -
  have shape: "len = 2*(len div 2)" using even_len by simp
  have bound: "idx < len" using idx_bound shape by linarith
  show ?thesis unfolding fri_sibling_index_def
    by (rule Modulo_Arithmetic.half_turn_involution[OF even_len bound])
qed

lemma fri_sibling_index_mod_half_second_half:
  fixes len raw :: nat
  assumes even_len: "2 dvd len"
    and raw_bound: "raw < len"
    and second_half: "\<not> raw < len div 2"
  shows "raw = fri_sibling_index len (raw mod (len div 2))"
  using Modulo_Arithmetic.second_half_representative[where len=len and raw=raw] assms
  unfolding fri_sibling_index_def by auto

lemma fri_table_fold_value_sibling_first_half:
  assumes even_len: "2 dvd len"
    and idx_bound: "idx < len div 2"
    and round: "len * pw = clength * scale"
    and dom_idx: "fri_dom ! idx = (h ^ idx * shift) ^ pw"
    and dom_sib:
      "fri_dom ! fri_sibling_index len idx =
        (h ^ fri_sibling_index len idx * shift) ^ pw"
  shows
    "fri_table_fold_value ch layer fri_dom len pw
      (fri_sibling_index len idx) =
     fri_table_fold_value ch layer fri_dom len pw idx"
proof -
  have positive: "0 < len" using idx_bound by simp
  show ?thesis
    unfolding fri_table_fold_value_def
    using fri_sibling_index_involution_first_half[OF even_len idx_bound]
      fri_sibling_fold_denominator[OF positive even_len round, of idx]
      dom_idx dom_sib
    by (simp add: fri_fold_value_swap_neg_denominator)
qed

lemma fri_sampled_table_fold_eq_at_mod_index:
  assumes fold:
    "fri_sampled_table_fold ch len raw pw fri_dom layer chunk next_value"
    and even_len: "2 dvd len"
    and round: "len * pw = clength * scale"
    and dom_norm:
      "fri_dom ! (raw mod (len div 2)) =
        (h ^ (raw mod (len div 2)) * shift) ^ pw"
  shows "next_value =
    fri_table_fold_value ch layer fri_dom len pw (raw mod (len div 2))"
proof -
  from fold have raw_bound: "raw < len"
    and dom_raw: "fri_dom ! raw = (h ^ raw * shift) ^ pw"
    and next_eq: "next_value = fri_table_fold_value ch layer fri_dom len pw raw"
    by (auto elim!: fri_sampled_table_foldE dest: fri_opening_matches_tableD(1))
  show ?thesis
  proof (cases "raw < len div 2")
    case True
    then show ?thesis using next_eq by simp
  next
    case False
    let ?idx = "raw mod (len div 2)"
    have half_pos: "0 < len div 2" using raw_bound False even_len by (cases len) auto
    have index: "?idx < len div 2" using half_pos by simp
    note raw_eq = fri_sibling_index_mod_half_second_half[OF even_len raw_bound False]
    have dom_sib: "fri_dom ! fri_sibling_index len ?idx =
        (h ^ fri_sibling_index len ?idx * shift) ^ pw"
      using dom_raw raw_eq by simp
    show ?thesis using next_eq raw_eq
      fri_table_fold_value_sibling_first_half[OF even_len index round dom_norm dom_sib] by simp
  qed
qed

lemma trace_table_low_degree_iff_fri_table_low_degree_on_eval_domain:
  "trace_table_low_degree trace_table \<longleftrightarrow>
    fri_table_low_degree_on (clength - 1) eval_domain trace_table"
proof -
  have degree_bound: "degree p < clength \<longleftrightarrow> degree p \<le> clength - 1" for p :: "'f poly"
    using clength_pos by arith
  show ?thesis by (simp add: trace_table_low_degree_def fri_table_low_degree_on_def degree_bound)
qed

lemma composition_table_low_degree_iff_fri_table_low_degree_on_eval_domain:
  "composition_table_low_degree d composition_table \<longleftrightarrow>
    fri_table_low_degree_on d eval_domain composition_table"
  unfolding composition_table_low_degree_def fri_table_low_degree_on_def
  by simp

end

end
