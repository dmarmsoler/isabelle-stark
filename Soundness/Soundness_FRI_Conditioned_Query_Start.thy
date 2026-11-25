(*  Title:      Soundness_FRI_Conditioned_Query_Start.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_Conditioned_Query_Start
  imports
  "Stark.Soundness_FRI_Conditioned_Query_Head" "Stark.Soundness_Oracle_Verifier"
begin

context soundness
begin

lemma ceil_log_clength_le_eval_power:
  assumes eval_power: "clength * scale = 2 ^ N"
  shows "ceil_log clength \<le> N"
proof (rule ceil_log_le_power)
  have "clength \<le> clength * scale"
    using scale_pos by simp
  then show "clength \<le> 2 ^ N"
    using eval_power by simp
qed

lemma ceil_log_reachable_degree_le_eval_power:
  assumes eval_power: "clength * scale = 2 ^ N"
    and degree_bound: "d \<le> maxDegree"
  shows "ceil_log (Suc d) \<le> N"
proof (rule ceil_log_le_power)
  have "Suc d \<le> maxDegree + 1"
    using degree_bound by simp
  also have "... \<le> clength * scale"
    using maxDegree_less_eval_domain by simp
  also have "... = 2 ^ N"
    by (rule eval_power)
  finally show "Suc d \<le> 2 ^ N" .
qed

lemma fri_conditioned_residual_query_list_card_bound_mono:
  assumes le: "d \<le> D"
  shows
    "fri_conditioned_residual_query_list_card_bound d \<le>
      fri_conditioned_residual_query_list_card_bound D"
proof -
  have ceil_le: "ceil_log (Suc d) \<le> ceil_log (Suc D)"
    by (rule ceil_log_mono) (use le in simp)
  show ?thesis
    unfolding fri_conditioned_residual_query_list_card_bound_def
    by (rule sum_mono2) (use ceil_le in auto)
qed

end

end
