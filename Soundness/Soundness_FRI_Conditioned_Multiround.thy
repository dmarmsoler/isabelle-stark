(*  Title:      Soundness_FRI_Conditioned_Multiround.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_Conditioned_Multiround
  imports
  "Stark.Soundness_FRI_Polynomial_Fold_Bounds" "Stark.Soundness_FRI_Conditioned_Interface" "Stark.Soundness_FRI_Full_Cover_Domains"
begin

context soundness
begin

definition fri_conditioned_layer_table :: "nat \<Rightarrow> 'f list \<Rightarrow> 'f list"
where
  "fri_conditioned_layer_table i layer =
    take (length (fri_canonical_domain_at i)) layer"

lemma length_fri_conditioned_layer_table:
  assumes "length (fri_canonical_domain_at i) \<le> length layer"
  shows "length (fri_conditioned_layer_table i layer) =
    length (fri_canonical_domain_at i)"
  using assms unfolding fri_conditioned_layer_table_def by simp

lemma fri_conditioned_layer_table_nth:
  assumes idx_bound: "idx < length (fri_canonical_domain_at i)"
  shows "fri_conditioned_layer_table i layer ! idx = layer ! idx"
  using idx_bound unfolding fri_conditioned_layer_table_def by simp

lemma fri_table_fold_value_conditioned_layer:
  assumes len_pos: "0 < len"
    and len_eq: "len = length (fri_canonical_domain_at i)"
    and idx_bound: "idx < len div 2"
  shows
    "fri_table_fold_value b (fri_conditioned_layer_table i layer)
        (fri_canonical_domain_at i) len pw idx =
      fri_table_fold_value b layer (fri_canonical_domain_at i) len pw idx"
proof -
  have idx_len: "idx < length (fri_canonical_domain_at i)"
    using idx_bound len_eq by simp
  have sibling_len:
      "fri_sibling_index len idx < length (fri_canonical_domain_at i)"
    using len_pos len_eq unfolding fri_sibling_index_def by simp
  show ?thesis
    unfolding fri_table_fold_value_def
    using fri_conditioned_layer_table_nth[OF idx_len, of layer]
      fri_conditioned_layer_table_nth[OF sibling_len, of layer]
    by simp
qed







definition fri_conditioned_bad_challenges
  :: "nat \<Rightarrow> (nat \<Rightarrow> 'f list \<Rightarrow> 'f list) \<Rightarrow> nat \<Rightarrow> 'f list \<Rightarrow> 'f set"
where
  "fri_conditioned_bad_challenges d committed i prefix =
    (let p = fri_table_interpolant (fri_canonical_domain_at i)
        (fri_conditioned_layer_table i (committed i prefix));
         k = fri_degree_after (Suc i) (fri_padded_degree_bound d)
     in if degree p > 2 * k + 1 then fri_low_fold_challenges p k else {})"

definition fri_conditioned_agreement_indices
  :: "nat \<Rightarrow> 'f list \<Rightarrow> 'f list \<Rightarrow> 'f \<Rightarrow> nat set"
where
  "fri_conditioned_agreement_indices i current next b =
    fri_polynomial_agreement_indices
      (fri_symbolic_fold_polynomial
        (fri_table_interpolant (fri_canonical_domain_at i)
          (fri_conditioned_layer_table i current)) b)
      (fri_table_interpolant (fri_canonical_domain_at (Suc i))
        (fri_conditioned_layer_table (Suc i) next))
      (fri_canonical_domain_at (Suc i))"

lemma card_fri_conditioned_bad_challenges_le_one:
  "card (fri_conditioned_bad_challenges d committed i prefix) \<le> 1"
proof -
  let ?p = "fri_table_interpolant (fri_canonical_domain_at i)
    (fri_conditioned_layer_table i (committed i prefix))"
  let ?k = "fri_degree_after (Suc i) (fri_padded_degree_bound d)"
  show ?thesis
  proof (cases "degree ?p > 2 * ?k + 1")
    case True
    have bound: "card (fri_low_fold_challenges ?p ?k) \<le> 1"
      by (rule card_fri_low_fold_challenges_le_one[OF True])
    show ?thesis
      unfolding fri_conditioned_bad_challenges_def Let_def
      by (simp only: if_True True bound)
  next
    case False
    show ?thesis
      unfolding fri_conditioned_bad_challenges_def Let_def
      using False by simp
  qed
qed

lemma fri_canonical_domain_at_length_power:
  assumes eval_power: "clength * scale = 2 ^ N"
    and i_bound: "i \<le> N"
  shows "length (fri_canonical_domain_at i) = 2 ^ (N - i)"
  unfolding fri_canonical_domain_at_eq_dyadic_power_domain
  by (rule dyadic_power_domain_length_power[OF eval_power i_bound])

lemma fri_canonical_domain_at_pos:
  assumes eval_power: "clength * scale = 2 ^ N"
    and i_bound: "i \<le> N"
  shows "0 < length (fri_canonical_domain_at i)"
  unfolding fri_canonical_domain_at_eq_dyadic_power_domain
  by (rule dyadic_power_domain_pos[OF eval_power i_bound])

lemma fri_canonical_domain_at_even:
  assumes eval_power: "clength * scale = 2 ^ N"
    and i_bound: "i < N"
  shows "2 dvd length (fri_canonical_domain_at i)"
  unfolding fri_canonical_domain_at_eq_dyadic_power_domain
  by (rule dyadic_power_domain_even[OF eval_power i_bound])

lemma fri_canonical_domain_at_round_product:
  assumes eval_power: "clength * scale = 2 ^ N"
    and i_bound: "i \<le> N"
  shows "length (fri_canonical_domain_at i) * 2 ^ i =
    clength * scale"
  unfolding fri_canonical_domain_at_eq_dyadic_power_domain
  by (rule dyadic_power_domain_round_product[OF eval_power i_bound])

lemma fri_canonical_domain_successor_length:
  assumes eval_power: "clength * scale = 2 ^ N"
    and i_bound: "i < N"
  shows
    "length (fri_canonical_domain_at (Suc i)) =
      length (fri_canonical_domain_at i) div 2"
  unfolding fri_canonical_domain_at_eq_dyadic_power_domain
  by (rule dyadic_power_domain_successor_length)

lemma fri_canonical_domain_successor_map_square:
  assumes eval_power: "clength * scale = 2 ^ N"
    and i_bound: "i < N"
  shows
    "fri_canonical_domain_at (Suc i) =
      map (\<lambda>j. (fri_canonical_domain_at i ! j) ^ 2)
        [0..<length (fri_canonical_domain_at i) div 2]"
  unfolding fri_canonical_domain_at_eq_dyadic_power_domain
  by (rule dyadic_power_domain_successor_map_square)

lemma distinct_fri_canonical_domain_at:
  assumes eval_power: "clength * scale = 2 ^ N"
    and i_bound: "i \<le> N"
  shows "distinct (fri_canonical_domain_at i)"
proof -
  have original: "inj_on (\<lambda>j. h ^ j) {..<clength * scale}"
    by (auto simp: inj_on_def intro: h_power_inj_on_eval_domain)
  show ?thesis unfolding fri_canonical_domain_at_eq_dyadic_power_domain
    by (rule distinct_dyadic_power_domain[OF original shift_nonzero])
qed

lemma conditioned_sample_agreement:
  assumes eval_power: "clength * scale = 2 ^ N"
    and active: "i < N"
    and current_cover: "length (fri_canonical_domain_at i) \<le> length current"
    and next_cover: "length (fri_canonical_domain_at (Suc i)) \<le> length next"
    and idx_bound: "idx < length (fri_canonical_domain_at i) div 2"
    and sampled:
      "fri_conditioned_layer_table (Suc i) next ! idx =
        fri_table_fold_value b (fri_conditioned_layer_table i current)
          (fri_canonical_domain_at i)
          (length (fri_canonical_domain_at i)) (2 ^ i) idx"
  shows "idx \<in> fri_conditioned_agreement_indices i current next b"
proof -
  let ?cur_dom = "fri_canonical_domain_at i"
  let ?next_dom = "fri_canonical_domain_at (Suc i)"
  let ?cur = "fri_conditioned_layer_table i current"
  let ?next = "fri_conditioned_layer_table (Suc i) next"
  let ?p = "fri_table_interpolant ?cur_dom ?cur"
  let ?q = "fri_table_interpolant ?next_dom ?next"
  have i_lt_N: "i < N" by (rule active)
  have i_le_N: "i \<le> N" using i_lt_N by simp
  have successor_le_N: "Suc i \<le> N" using i_lt_N by simp
  have cur_reproduces: "map (poly ?p) ?cur_dom = ?cur"
    by (rule fri_table_interpolant_reproduces[
      OF distinct_fri_canonical_domain_at[OF eval_power i_le_N]
        length_fri_conditioned_layer_table[OF current_cover]])
  have next_reproduces: "map (poly ?q) ?next_dom = ?next"
    by (rule fri_table_interpolant_reproduces[
      OF distinct_fri_canonical_domain_at[OF eval_power successor_le_N]
        length_fri_conditioned_layer_table[OF next_cover]])
  have successor_length: "length ?next_dom = length ?cur_dom div 2"
    by (rule fri_canonical_domain_successor_length[OF eval_power i_lt_N])
  have idx_next: "idx < length ?next_dom" using idx_bound successor_length by simp
  have successor_idx: "?next_dom ! idx = (?cur_dom ! idx) ^ 2"
    using fri_canonical_domain_successor_map_square[OF eval_power i_lt_N]
      idx_bound by simp
  have cur_dom_def:
      "?cur_dom = map (\<lambda>j. (h ^ j * shift) ^ (2 ^ i)) [0..<length ?cur_dom]"
    unfolding fri_canonical_domain_at_def fri_canonical_domain_at_length by simp
  have folded:
      "fri_table_fold_value b ?cur ?cur_dom (length ?cur_dom) (2 ^ i) idx =
        poly (fri_symbolic_fold_polynomial ?p b) ((?cur_dom ! idx) ^ 2)"
    by (rule fri_table_fold_value_polynomial[
      OF fri_canonical_domain_at_pos[OF eval_power i_le_N]
        fri_canonical_domain_at_even[OF eval_power i_lt_N]
        fri_canonical_domain_at_round_product[OF eval_power i_le_N]
        cur_dom_def cur_reproduces[symmetric] idx_bound])
  have next_value: "poly ?q (?next_dom ! idx) = ?next ! idx"
    using arg_cong[OF next_reproduces, of "\<lambda>xs. xs ! idx"] idx_next by simp
  show ?thesis
    using sampled folded next_value successor_idx idx_next
    unfolding fri_conditioned_agreement_indices_def fri_polynomial_agreement_indices_def by simp
qed


definition fri_conditioned_residual_query_lists
  :: "'f list \<Rightarrow> 'f list \<Rightarrow> 'f list list \<Rightarrow> nat \<Rightarrow> nat list set"
where
  "fri_conditioned_residual_query_lists roots challenges layers i =
    {qs. \<forall>round_idx < length qs.
      fri_evidence_next_idx roots qs round_idx i \<in>
        fri_conditioned_agreement_indices i
          (layers ! i) (layers ! Suc i) (challenges ! i)}"

lemma card_fri_conditioned_agreement_indices_strict:
  assumes eval_power: "clength * scale = 2 ^ N"
    and round_bound: "i < ceil_log (Suc d)"
    and rounds_le: "ceil_log (Suc d) \<le> N"
    and current_cover:
      "length (fri_canonical_domain_at i) \<le> length current"
    and next_cover:
      "length (fri_canonical_domain_at (Suc i)) \<le> length next"
    and committed: "committed i prefix = current"
    and current_not_low:
      "\<not> fri_table_low_degree_on
        (fri_degree_after i (fri_padded_degree_bound d))
        (fri_canonical_domain_at i)
        (fri_conditioned_layer_table i current)"
    and next_low:
      "fri_table_low_degree_on
        (fri_degree_after (Suc i) (fri_padded_degree_bound d))
        (fri_canonical_domain_at (Suc i))
        (fri_conditioned_layer_table (Suc i) next)"
    and not_cover:
      "b \<notin> fri_conditioned_bad_challenges d committed i prefix"
  shows
    "card (fri_conditioned_agreement_indices i current next b) \<le>
      length (fri_canonical_domain_at (Suc i)) - 1"
proof -
  let ?D = "fri_padded_degree_bound d"
  let ?k = "fri_degree_after (Suc i) ?D"
  let ?cur_dom = "fri_canonical_domain_at i"
  let ?next_dom = "fri_canonical_domain_at (Suc i)"
  let ?cur = "fri_conditioned_layer_table i current"
  let ?next = "fri_conditioned_layer_table (Suc i) next"
  let ?p = "fri_table_interpolant ?cur_dom ?cur"
  let ?q = "fri_table_interpolant ?next_dom ?next"
  have i_le_N: "i \<le> N" using round_bound rounds_le by simp
  have suc_le_N: "Suc i \<le> N" using round_bound rounds_le by simp
  have i_lt_N: "i < N" using round_bound rounds_le by simp
  have cur_len: "length ?cur = length ?cur_dom"
    by (rule length_fri_conditioned_layer_table[OF current_cover])
  have next_len: "length ?next = length ?next_dom"
    by (rule length_fri_conditioned_layer_table[OF next_cover])
  have cur_distinct: "distinct ?cur_dom"
    by (rule distinct_fri_canonical_domain_at[OF eval_power i_le_N])
  have next_distinct: "distinct ?next_dom"
    by (rule distinct_fri_canonical_domain_at[OF eval_power suc_le_N])
  have p_high_target: "degree ?p > fri_degree_after i ?D"
    using current_not_low
      fri_table_interpolant_low_degree_iff[OF cur_distinct cur_len,
        of "fri_degree_after i ?D"]
    by simp
  have target_step: "fri_degree_after i ?D = 2 * ?k + 1"
    by (rule fri_degree_after_padded_step[OF round_bound])
  have p_high: "degree ?p > 2 * ?k + 1"
    using p_high_target target_step by linarith
  have cover_eq:
      "fri_conditioned_bad_challenges d committed i prefix =
        fri_low_fold_challenges ?p ?k"
    unfolding fri_conditioned_bad_challenges_def Let_def committed
    using p_high by simp
  have folded_high:
      "degree (fri_symbolic_fold_polynomial ?p b) > ?k"
    using not_cover cover_eq unfolding fri_low_fold_challenges_def by simp
  have q_degree_low: "degree ?q \<le> ?k"
    using next_low
      fri_table_interpolant_low_degree_iff[OF next_distinct next_len, of ?k]
    by simp
  have p_degree: "degree ?p \<le> length ?cur_dom - 1"
    using degree_fri_table_interpolant_le[of ?cur_dom ?cur] cur_len
    by simp
  have folded_degree:
      "degree (fri_symbolic_fold_polynomial ?p b) \<le> degree ?p div 2"
    by (rule fri_symbolic_fold_degree_le_half)
  have cur_even: "2 dvd length ?cur_dom"
    by (rule fri_canonical_domain_at_even[OF eval_power i_lt_N])
  have cur_pos: "0 < length ?cur_dom"
    by (rule fri_canonical_domain_at_pos[OF eval_power i_le_N])
  obtain m where cur_eq: "length ?cur_dom = 2 * m"
    using cur_even by blast
  have m_pos: "0 < m"
    using cur_pos cur_eq by simp
  have half_pred:
      "(length ?cur_dom - 1) div 2 = length ?cur_dom div 2 - 1"
    using cur_eq m_pos by simp
  have successor_len:
      "length ?next_dom = length ?cur_dom div 2"
    by (rule fri_canonical_domain_successor_length[OF eval_power i_lt_N])
  have p_degree_half:
      "degree ?p div 2 \<le> (length ?cur_dom - 1) div 2"
    by (rule div_le_mono[OF p_degree])
  have folded_le:
      "degree (fri_symbolic_fold_polynomial ?p b) \<le>
        length ?next_dom - 1"
    using folded_degree p_degree_half half_pred successor_len
    by linarith
  show ?thesis
    unfolding fri_conditioned_agreement_indices_def fri_polynomial_agreement_indices_def
    by (rule polynomial_evaluation_residual_agreement_bound[
      OF next_distinct q_degree_low folded_high folded_le])
qed

end

end
