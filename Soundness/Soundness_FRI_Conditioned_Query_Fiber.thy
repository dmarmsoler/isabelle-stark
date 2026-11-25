(*  Title:      Soundness_FRI_Conditioned_Query_Fiber.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_Conditioned_Query_Fiber
  imports
  "Stark.Soundness_FRI_Conditioned_Multiround" "Stark.Soundness_FRI_Composition_Replay_Gaps" "Stark.Soundness_Query_Index_Modulo_Bounds"
begin

context soundness
begin

lemma fri_evidence_layer_len_canonical:
  assumes layer_bound: "i < length roots"
  shows
    "fri_evidence_layer_len roots i =
      length (fri_canonical_domain_at i)"
  unfolding fri_evidence_layer_len_def fri_canonical_domain_at_length
  using fri_layer_lengths_nth_div[
      OF layer_bound, of "clength * scale"]
  by simp

lemma fri_evidence_next_idx_singleton_mod_canonical:
  assumes eval_power: "clength * scale = 2 ^ N"
    and roots_le: "length roots \<le> N"
    and layer_bound: "i < length roots"
  shows
    "fri_evidence_next_idx roots [q] 0 i =
      q mod length (fri_canonical_domain_at (Suc i))"
  using layer_bound
proof (induction i)
  case 0
  have zero_lt_N: "0 < N"
    using 0 roots_le by linarith
  have idx0:
      "fri_layer_indices (length roots) q (clength * scale) ! 0 = q"
    using fri_layer_indices_prefix_nth[OF 0, of q "clength * scale"]
    by simp
  show ?case
    unfolding fri_evidence_next_idx_def fri_evidence_layer_idx_def
      fri_evidence_layer_len_canonical[OF 0]
    using fri_canonical_domain_successor_length[OF eval_power zero_lt_N]
      idx0
    by simp
next
  case (Suc i)
  have i_bound: "i < length roots"
    using Suc.prems by simp
  have suc_lt_N: "Suc i < N"
    using Suc.prems roots_le by linarith
  have ih:
      "fri_evidence_next_idx roots [q] 0 i =
        q mod length (fri_canonical_domain_at (Suc i))"
    by (rule Suc.IH[OF i_bound])
  have layer_idx:
      "fri_evidence_layer_idx roots [q] 0 (Suc i) =
        fri_evidence_next_idx roots [q] 0 i"
    by (rule fri_evidence_layer_idx_Suc)
      (rule Suc.prems)
  have len_current:
      "fri_evidence_layer_len roots (Suc i) =
        length (fri_canonical_domain_at (Suc i))"
    by (rule fri_evidence_layer_len_canonical[OF Suc.prems])
  have len_next:
      "length (fri_canonical_domain_at (Suc (Suc i))) =
        length (fri_canonical_domain_at (Suc i)) div 2"
    by (rule fri_canonical_domain_successor_length[
        OF eval_power suc_lt_N])
  have divisor:
      "length (fri_canonical_domain_at (Suc (Suc i))) dvd
        length (fri_canonical_domain_at (Suc i))"
    unfolding len_next
    using fri_canonical_domain_at_even[OF eval_power suc_lt_N]
    by auto
  have next_unfold:
      "fri_evidence_next_idx roots [q] 0 (Suc i) =
        fri_evidence_next_idx roots [q] 0 i mod
          length (fri_canonical_domain_at (Suc (Suc i)))"
    unfolding fri_evidence_next_idx_def layer_idx len_current len_next
    by simp
  show ?case
    unfolding next_unfold ih
    by (rule mod_mod_cancel[OF divisor])
qed

lemma fri_evidence_next_idx_at:
  assumes eval_power: "clength * scale = 2 ^ N"
    and roots_le: "length roots \<le> N"
    and layer_bound: "i < length roots"
    and round_bound: "round_idx < length query_idxs"
  shows
    "fri_evidence_next_idx roots query_idxs round_idx i =
      query_idxs ! round_idx mod
        length (fri_canonical_domain_at (Suc i))"
proof -
  have same:
      "fri_evidence_next_idx roots query_idxs round_idx i =
        fri_evidence_next_idx roots [query_idxs ! round_idx] 0 i"
    unfolding fri_evidence_next_idx_def fri_evidence_layer_idx_def
      fri_evidence_layer_len_def
    by simp
  show ?thesis
    unfolding same
    by (rule fri_evidence_next_idx_singleton_mod_canonical[
        OF eval_power roots_le layer_bound])
qed

definition fri_conditioned_query_indices
  :: "'f list \<Rightarrow> nat \<Rightarrow> nat set \<Rightarrow> nat set"
where
  "fri_conditioned_query_indices roots i A =
    {q \<in> query_sample_space.
      q mod length (fri_canonical_domain_at (Suc i)) \<in> A}"

lemma fri_conditioned_query_indices_subset:
  "fri_conditioned_query_indices roots i A \<subseteq> query_sample_space"
  unfolding fri_conditioned_query_indices_def by simp

lemma finite_fri_conditioned_query_indices[simp]:
  "finite (fri_conditioned_query_indices roots i A)"
  by (rule finite_subset[OF fri_conditioned_query_indices_subset])
    (rule finite_query_sample_space)

definition fri_conditioned_query_lists :: "nat set \<Rightarrow> nat list set"
where
  "fri_conditioned_query_lists indices =
    {query_idxs. set query_idxs \<subseteq> indices \<and> length query_idxs = rounds}"

lemma card_fri_conditioned_query_lists:
  assumes "finite indices"
  shows
    "card (fri_conditioned_query_lists indices) = card indices ^ rounds"
  unfolding fri_conditioned_query_lists_def
  using card_lists_length_eq[OF assms, of rounds]
  by (simp add: conj_commute)

lemma modulo_preimage_card_envelope_mono:
  assumes "k \<le> l"
  shows
    "modulo_preimage_card_envelope N q k \<le>
      modulo_preimage_card_envelope N q l"
  using assms
  unfolding modulo_preimage_card_envelope_def
  by (intro add_mono mult_le_mono1 min.mono) simp_all

lemma card_fri_conditioned_query_indices:
  assumes modulus_pos:
      "0 < length (fri_canonical_domain_at (Suc i))"
    and agreement_subset:
      "A \<subseteq> {..<length (fri_canonical_domain_at (Suc i))}"
    and agreement_card: "card A \<le> K"
  shows
    "card (fri_conditioned_query_indices roots i A) \<le>
      modulo_preimage_card_envelope query_sample_space_size
        (length (fri_canonical_domain_at (Suc i))) K"
proof -
  let ?m = "length (fri_canonical_domain_at (Suc i))"
  have set_eq:
      "fri_conditioned_query_indices roots i A =
        {q. q < query_sample_space_size \<and> q mod ?m \<in> A}"
    unfolding fri_conditioned_query_indices_def query_sample_space_def
    by auto
  have base:
      "card {q. q < query_sample_space_size \<and> q mod ?m \<in> A} \<le>
        modulo_preimage_card_envelope query_sample_space_size ?m (card A)"
    by (rule card_modulo_set_preimage_le_envelope[
        OF modulus_pos agreement_subset])
  have mono:
      "modulo_preimage_card_envelope query_sample_space_size ?m (card A) \<le>
        modulo_preimage_card_envelope query_sample_space_size ?m K"
    by (rule modulo_preimage_card_envelope_mono[OF agreement_card])
  show ?thesis
    unfolding set_eq
    by (rule order_trans[OF base mono])
qed

lemma fri_conditioned_agreement_indices_subset:
  "fri_conditioned_agreement_indices i current next b \<subseteq>
    {..<length (fri_canonical_domain_at (Suc i))}"
  unfolding fri_conditioned_agreement_indices_def
    fri_polynomial_agreement_indices_def
  by auto

end

end
