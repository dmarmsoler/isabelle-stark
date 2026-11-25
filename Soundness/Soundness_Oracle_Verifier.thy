(*  Title:      Soundness_Oracle_Verifier.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_Oracle_Verifier
  imports
  "Stark.Soundness_Core_Base"
begin

context soundness
begin



definition verifier_fri_layer_hash_budget :: nat
  where "verifier_fri_layer_hash_budget =
    Suc (floor_log (clength * scale)) + Suc (floor_log (clength * scale))"

definition verifier_query_decommit_hash_budget :: nat
  where "verifier_query_decommit_hash_budget =
    powers * Suc (floor_log (clength * scale))"

definition verifier_header_hash_budget :: nat
  where "verifier_header_hash_budget =
    ceil_log clength + length spec + ceil_log (maxDegree + 1)"

lemma ceil_log_to_nat_degree_bound:
  assumes "to_nat dg \<le> maxDegree"
  shows "ceil_log (to_nat dg + 1) \<le> ceil_log (maxDegree + 1)"
  by (rule ceil_log_mono) (use assms in simp)

end

end
