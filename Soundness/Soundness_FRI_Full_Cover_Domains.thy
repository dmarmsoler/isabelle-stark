(*  Title:      Soundness_FRI_Full_Cover_Domains.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_Full_Cover_Domains
  imports
  "Stark.Soundness_Core_Base"
begin

context soundness
begin

definition fri_canonical_domain_at :: "nat \<Rightarrow> 'f list"
where
  "fri_canonical_domain_at layer_idx =
    map (\<lambda>idx. (h ^ idx * shift) ^ (2 ^ layer_idx))
      [0..<((clength * scale) div 2 ^ layer_idx)]"

lemma fri_canonical_domain_at_eq_dyadic_power_domain:
  "fri_canonical_domain_at i = dyadic_power_domain h shift (clength * scale) i"
  unfolding fri_canonical_domain_at_def dyadic_power_domain_def by simp

lemma fri_canonical_domain_at_length:
  "length (fri_canonical_domain_at layer_idx) =
    (clength * scale) div 2 ^ layer_idx"
  unfolding fri_canonical_domain_at_eq_dyadic_power_domain
  by (rule length_dyadic_power_domain)

lemma fri_canonical_domain_at_nth:
  assumes "idx < length (fri_canonical_domain_at layer_idx)"
  shows "fri_canonical_domain_at layer_idx ! idx =
    (h ^ idx * shift) ^ (2 ^ layer_idx)"
  using assms unfolding fri_canonical_domain_at_eq_dyadic_power_domain
  by (rule dyadic_power_domain_nth)

lemma fri_canonical_domain_at_0:
  "fri_canonical_domain_at 0 = eval_domain"
proof (rule nth_equalityI)
  show "length (fri_canonical_domain_at 0) = length eval_domain"
    by (simp add: fri_canonical_domain_at_length eval_domain_length)
next
  fix i
  assume i_bound: "i < length (fri_canonical_domain_at 0)"
  then have i_eval: "i < clength * scale"
    by (simp add: fri_canonical_domain_at_length)
  show "fri_canonical_domain_at 0 ! i = eval_domain ! i"
    using fri_canonical_domain_at_nth[OF i_bound] eval_domain_nth[OF i_eval]
    by simp
qed

lemma fri_canonical_domain_successor_square:
  assumes next_bound:
    "idx < length (fri_canonical_domain_at (Suc layer_idx))"
    and cur_bound:
    "idx < length (fri_canonical_domain_at layer_idx)"
  shows "fri_canonical_domain_at (Suc layer_idx) ! idx =
    (fri_canonical_domain_at layer_idx ! idx)\<^sup>2"
  using next_bound cur_bound unfolding fri_canonical_domain_at_eq_dyadic_power_domain
  by (rule dyadic_power_domain_successor_square)

end

end
