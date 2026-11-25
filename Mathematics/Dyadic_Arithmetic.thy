(*  Title:      Dyadic_Arithmetic.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Dyadic_Arithmetic
  imports "HOL-Library.Discrete_Functions"
begin

text \<open>Natural-number arithmetic for binary round counts, degree halving and
power-of-two padding. Historical qualified names are preserved while their
mathematical proofs are independent of protocol, hashing and probability.\<close>

setup \<open>Sign.root_path #> Sign.add_path "Stark"\<close>

definition ceil_log :: "nat \<Rightarrow> nat" where
  "ceil_log n = (if n \<le> 1 then 0 else Suc (floor_log (n - 1)))"

setup \<open>Sign.root_path #> Sign.add_path "Soundness_FRI.soundness"\<close>

fun fri_degree_after :: "nat \<Rightarrow> nat \<Rightarrow> nat"
  where
    "fri_degree_after 0 d = d"
  | "fri_degree_after (Suc n) d = fri_degree_after n d div 2"

definition fri_round_count_for_degree_bound :: "nat \<Rightarrow> nat"
  where "fri_round_count_for_degree_bound d = ceil_log (d + 1)"

setup \<open>Sign.root_path #> Sign.add_path "Soundness_Oracle_Verifier.soundness"\<close>

lemma ceil_log_mono:
  assumes "m \<le> n"
  shows "ceil_log m \<le> ceil_log n"
proof (cases "m \<le> 1")
  case True
  then show ?thesis
    unfolding ceil_log_def by simp
next
  case False
  then have m_pos: "0 < m" and m_minus: "m - 1 \<le> n - 1"
    using assms by simp_all
  have n_gt: "1 < n"
    using False assms by linarith
  have "floor_log (m - 1) \<le> floor_log (n - 1)"
    using floor_log_le_iff m_minus by blast
  then show ?thesis
    using False n_gt unfolding ceil_log_def by simp
qed

setup \<open>Sign.root_path #> Sign.add_path "Soundness_FRI_Sampled_Assignment_Chain.soundness"\<close>

lemma ceil_log_le_power:
  assumes le_power: "m \<le> (2::nat) ^ N"
  shows "ceil_log m \<le> N"
proof (cases "m \<le> 1")
  case True
  then show ?thesis
    unfolding ceil_log_def by simp
next
  case False
  then have m_gt: "1 < m"
    by simp
  then have m_pred_pos: "0 < m - 1"
    by simp
  have m_pred_lt: "m - 1 < (2::nat) ^ N"
    using le_power m_gt by linarith
  have floor_less: "floor_log (m - 1) < N"
  proof (rule ccontr)
    assume "\<not> floor_log (m - 1) < N"
    then have N_le: "N \<le> floor_log (m - 1)"
      by simp
    then have "(2::nat) ^ N \<le> 2 ^ floor_log (m - 1)"
      by simp
    also have "... \<le> m - 1"
      by (rule floor_log_exp2_le[OF m_pred_pos])
    finally show False
      using m_pred_lt by simp
  qed
  then show ?thesis
    unfolding ceil_log_def using m_gt by simp
qed

setup \<open>Sign.root_path #> Sign.add_path "Soundness_FRI_Padded_Degree.soundness"\<close>

definition fri_padded_degree_bound :: "nat \<Rightarrow> nat"
where
  "fri_padded_degree_bound d = 2 ^ ceil_log (Suc d) - 1"

lemma ceil_log_Suc_power_gt_soundness:
  "d < 2 ^ ceil_log (Suc d)"
proof (cases d)
  case 0
  then show ?thesis
    unfolding ceil_log_def by simp
next
  case (Suc d')
  then show ?thesis
    using floor_log_exp2_gt[of d]
    unfolding ceil_log_def
    by simp
qed

lemma fri_degree_le_padded_degree_bound:
  "d \<le> fri_padded_degree_bound d"
  unfolding fri_padded_degree_bound_def
  using ceil_log_Suc_power_gt_soundness[of d]
  by linarith

setup \<open>Sign.root_path #> Sign.add_path "Modulo_Arithmetic"\<close>

lemma power_minus_one_div_power:
  assumes "i \<le> n"
  shows "((2::nat) ^ n - 1) div 2 ^ i = 2 ^ (n - i) - 1"
proof -
  obtain k where n_eq: "n = i + k"
    using assms by (metis le_iff_add)
  have split:
      "(2::nat) ^ i * 2 ^ k - 1 =
        2 ^ i * (2 ^ k - 1) + (2 ^ i - 1)"
    by (simp add: algebra_simps)
  have quotient:
      "((2::nat) ^ i * (2 ^ k - 1) + (2 ^ i - 1)) div 2 ^ i =
        2 ^ k - 1"
  proof -
    have
      "((2::nat) ^ i * (2 ^ k - 1) + (2 ^ i - 1)) div 2 ^ i =
        ((2 ^ i - 1) + (2 ^ k - 1) * 2 ^ i) div 2 ^ i"
      by (simp add: add.commute mult.commute)
    also have "... = (2 ^ k - 1) + (2 ^ i - 1) div 2 ^ i"
      by (rule div_mult_self1) simp
    also have "... = 2 ^ k - 1"
      by simp
    finally show ?thesis .
  qed
  show ?thesis
    unfolding n_eq power_add
    using split quotient by simp
qed

setup \<open>Sign.root_path #> Sign.add_path "Soundness_FRI_Conditioned_Multiround.soundness"\<close>

lemma fri_degree_after_closed_form:
  "fri_degree_after i d = d div 2 ^ i"
  by (induction i) (simp_all add: div_mult2_eq[symmetric] mult.commute)

lemma fri_degree_after_padded:
  assumes i_bound: "i \<le> ceil_log (Suc d)"
  shows
    "fri_degree_after i (fri_padded_degree_bound d) =
      2 ^ (ceil_log (Suc d) - i) - 1"
  unfolding fri_degree_after_closed_form fri_padded_degree_bound_def
  by (rule power_minus_one_div_power[OF i_bound])

lemma fri_degree_after_padded_step:
  assumes i_bound: "i < ceil_log (Suc d)"
  shows
    "fri_degree_after i (fri_padded_degree_bound d) =
      2 * fri_degree_after (Suc i) (fri_padded_degree_bound d) + 1"
proof -
  have current: "i \<le> ceil_log (Suc d)" using i_bound by simp
  have successor: "Suc i \<le> ceil_log (Suc d)" using i_bound by simp
  have diff: "ceil_log (Suc d) - i = Suc (ceil_log (Suc d) - Suc i)"
    using i_bound by arith
  have positive: "0 < (2::nat) ^ (ceil_log (Suc d) - Suc i)" by simp
  show ?thesis
    unfolding fri_degree_after_padded[OF current]
      fri_degree_after_padded[OF successor] diff power_Suc
    using positive by linarith
qed

setup \<open>Sign.root_path #> Sign.add_path "Soundness_FRI_Conditioned_Composition_Padding_Relation.soundness"\<close>

lemma fri_padded_degree_bound_mono:
  assumes "d \<le> D"
  shows "fri_padded_degree_bound d \<le> fri_padded_degree_bound D"
proof -
  have logs: "ceil_log (Suc d) \<le> ceil_log (Suc D)"
    by (rule ceil_log_mono) (use assms in simp)
  have powers:
      "(2::nat) ^ ceil_log (Suc d) \<le> 2 ^ ceil_log (Suc D)"
    by (rule power_increasing[where a = "2::nat", OF logs]) simp
  show ?thesis
    unfolding fri_padded_degree_bound_def
    by (rule diff_le_mono[OF powers])
qed

setup \<open>Sign.root_path #> Sign.add_path "Dyadic_Arithmetic"\<close>

end
