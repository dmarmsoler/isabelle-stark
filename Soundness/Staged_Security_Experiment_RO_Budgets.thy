(*  Title:      Staged_Security_Experiment_RO_Budgets.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Staged_Security_Experiment_RO_Budgets
  imports
  "Stark.Staged_Security_Experiment_Budgets"
begin

context soundness
begin

lemma hash_range_target_collision_ro_staged_alpha_program:
  "hash_range_budget (2 * n) (ro_staged_alpha_program n) \<and>
    hash_target_program B (2 * n) (ro_staged_alpha_program n) \<and>
    hash_collision_budget (2 * n) (ro_staged_alpha_program n)"
  by (rule lc_program_range_target_collision)
    (rule lc_program_ro_staged_alpha_program)

lemma hash_range_budget_ro_staged_alpha_program:
  "hash_range_budget (2 * n) (ro_staged_alpha_program n)"
  using hash_range_target_collision_ro_staged_alpha_program[where B="{}"] by blast

lemma hash_target_program_ro_staged_alpha_program:
  "hash_target_program B (2 * n) (ro_staged_alpha_program n)"
  using hash_range_target_collision_ro_staged_alpha_program by blast

lemma hash_range_target_collision_guarded_ro_staged_composition_fri_program:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
  shows
    "hash_range_budget
      (sum_list (composition_fri_budgets budgets) +
        2 * ceil_log (maxDegree + 1))
      (assert (ceil_log (to_nat dg + 1) \<le> ceil_log (maxDegree + 1)) \<bind>
        (\<lambda>_. ro_staged_composition_fri_program A dg 0
          (ceil_log (to_nat dg + 1)) [])) \<and>
    hash_target_program B
      (sum_list (composition_fri_budgets budgets) +
        2 * ceil_log (maxDegree + 1))
      (assert (ceil_log (to_nat dg + 1) \<le> ceil_log (maxDegree + 1)) \<bind>
        (\<lambda>_. ro_staged_composition_fri_program A dg 0
          (ceil_log (to_nat dg + 1)) [])) \<and>
    hash_collision_budget
      (sum_list (composition_fri_budgets budgets) +
        2 * ceil_log (maxDegree + 1))
      (assert (ceil_log (to_nat dg + 1) \<le> ceil_log (maxDegree + 1)) \<bind>
        (\<lambda>_. ro_staged_composition_fri_program A dg 0
          (ceil_log (to_nat dg + 1)) []))"
  by (rule lc_program_range_target_collision)
    (rule lc_program_guarded_ro_staged_composition_fri_program[OF wf controlled])

lemma hash_range_budget_guarded_ro_staged_composition_fri_program:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
  shows
    "hash_range_budget
      (sum_list (composition_fri_budgets budgets) +
        2 * ceil_log (maxDegree + 1))
      (assert (ceil_log (to_nat dg + 1) \<le> ceil_log (maxDegree + 1)) \<bind>
        (\<lambda>_. ro_staged_composition_fri_program A dg 0
          (ceil_log (to_nat dg + 1)) []))"
  using hash_range_target_collision_guarded_ro_staged_composition_fri_program[where B="{}"] assms by blast

lemma hash_target_program_guarded_ro_staged_composition_fri_program:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
  shows
    "hash_target_program B
      (sum_list (composition_fri_budgets budgets) +
        2 * ceil_log (maxDegree + 1))
      (assert (ceil_log (to_nat dg + 1) \<le> ceil_log (maxDegree + 1)) \<bind>
        (\<lambda>_. ro_staged_composition_fri_program A dg 0
          (ceil_log (to_nat dg + 1)) []))"
  using hash_range_target_collision_guarded_ro_staged_composition_fri_program assms by blast


lemma hash_range_target_collision_ro_checked_staged_query_program_closed:
  assumes controlled: "staged_adversary_controlled budgets A"
    and bound: "i + n \<le> length (query_opening_budgets budgets)"
    and trace_len: "length trace_roots = ceil_log clength"
    and composition_len:
      "length composition_roots \<le> ceil_log (maxDegree + 1)"
  shows
    "hash_range_budget
      (sum_list (take n (drop i (query_opening_budgets budgets))) + n +
        n * ro_checked_query_round_transcript_bound)
      (ro_checked_staged_query_program A trace_roots composition_roots i n) \<and>
    hash_target_program B
      (sum_list (take n (drop i (query_opening_budgets budgets))) + n +
        n * ro_checked_query_round_transcript_bound)
      (ro_checked_staged_query_program A trace_roots composition_roots i n) \<and>
    hash_collision_budget
      (sum_list (take n (drop i (query_opening_budgets budgets))) + n +
        n * ro_checked_query_round_transcript_bound)
      (ro_checked_staged_query_program A trace_roots composition_roots i n)"
  by (rule lc_program_range_target_collision)
    (rule lc_program_ro_checked_staged_query_program_closed[OF controlled bound trace_len composition_len])

lemma hash_target_program_ro_checked_staged_query_program_closed:
  assumes controlled: "staged_adversary_controlled budgets A"
    and bound: "i + n \<le> length (query_opening_budgets budgets)"
    and trace_len: "length trace_roots = ceil_log clength"
    and composition_len:
      "length composition_roots \<le> ceil_log (maxDegree + 1)"
  shows
    "hash_target_program B
      (sum_list (take n (drop i (query_opening_budgets budgets))) + n +
        n * ro_checked_query_round_transcript_bound)
      (ro_checked_staged_query_program A trace_roots composition_roots i n)"
  using hash_range_target_collision_ro_checked_staged_query_program_closed assms by blast

lemma hash_relation_program_ro_checked_staged_query_program_closed:
  assumes controlled: "staged_adversary_controlled budgets A"
    and bound: "i + n \<le> length (query_opening_budgets budgets)"
    and fibers: "\<And>x. card {y. R x y} \<le> b"
    and trace_len: "length trace_roots = ceil_log clength"
    and composition_len:
      "length composition_roots \<le> ceil_log (maxDegree + 1)"
  shows
    "hash_relation_program R b
      (sum_list (take n (drop i (query_opening_budgets budgets))) + n +
        n * ro_checked_query_round_transcript_bound)
      (ro_checked_staged_query_program A trace_roots composition_roots i n)"
  by (rule lc_program_relation)
    (rule lc_program_ro_checked_staged_query_program_closed[OF controlled bound trace_len composition_len], rule fibers)

end

end
