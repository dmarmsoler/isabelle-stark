(*  Title:      Soundness_FRI_Query_Head_Range.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_Query_Head_Range
  imports
  "Stark.Soundness_Staged_Query" "Stark.Soundness_FRI_First_Root_RO_Prefix_Target_Bound"
begin

context soundness
begin

lemma hash_range_budget_ro_checked_staged_after_first_trace_fri_root_prefix:
  assumes nonempty: "0 < ceil_log clength"
    and wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
  shows
    "hash_range_budget
      (ro_checked_staged_after_first_root_hash_query_budget_for budgets)
      (ro_checked_staged_after_first_trace_fri_root_prefix_program A prefix)"
  by (rule lc_program_range)
    (rule lc_program_ro_checked_staged_after_first_trace_fri_root_prefix[
      OF nonempty wf controlled])

definition ro_checked_staged_query_head_hash_query_budget_for :: "staged_budgets \<Rightarrow> nat"
where
 "ro_checked_staged_query_head_hash_query_budget_for budgets =
    trace_root_budget budgets + sum_list (trace_fri_budgets budgets) +
    trace_final_budget budgets + degree_budget budgets +
    sum_list (composition_fri_budgets budgets) +
    composition_final_budget budgets +
    4 + 2 * ceil_log clength + 2 * length spec +
    2 * ceil_log (maxDegree + 1)"

lemma ro_checked_staged_query_head_budget_split:
 assumes nonempty: "0 < ceil_log clength"
   and wf: "staged_budget_wellformed budgets"
 shows "ro_checked_staged_query_head_hash_query_budget_for budgets =
   (staged_trace_fri_search_queries budgets 0 + 2) +
   ro_checked_staged_after_first_root_hash_query_budget_for budgets"
proof -
 obtain n where rounds_eq: "ceil_log clength = Suc n"
   using nonempty by (cases "ceil_log clength") auto
 obtain b bs where bs_eq: "trace_fri_budgets budgets = b # bs"
   using wf nonempty unfolding staged_budget_wellformed_def
   by (cases "trace_fri_budgets budgets") auto
 have len: "length bs = n"
   using wf unfolding staged_budget_wellformed_def rounds_eq bs_eq by simp
 show ?thesis
   unfolding ro_checked_staged_query_head_hash_query_budget_for_def staged_trace_fri_search_queries_def
     ro_checked_staged_after_first_root_hash_query_budget_for_def
   by (simp add: rounds_eq bs_eq len[symmetric] algebra_simps)
qed

lemma hash_range_budget_ro_checked_staged_first_root_query_head_program:
 assumes nonempty: "0 < ceil_log clength"
   and wf: "staged_budget_wellformed budgets"
   and controlled: "staged_adversary_controlled budgets A"
 shows "hash_range_budget (ro_checked_staged_query_head_hash_query_budget_for budgets)
   (ro_checked_staged_first_root_query_head_program A)"
proof -
 have raw: "hash_range_budget
   ((staged_trace_fri_search_queries budgets 0 + 2) +
     (ro_checked_staged_after_first_root_hash_query_budget_for budgets + (0+0)))
   (ro_checked_staged_first_root_query_head_program A)"
   unfolding ro_checked_staged_first_root_query_head_program_def
   apply (rule hash_range_budget_bind)
    apply (rule hash_range_budget_ro_staged_first_trace_fri_root_prefix_program[OF nonempty wf controlled])
   apply (rule hash_range_budget_bind)
    apply (rule hash_range_budget_ro_checked_staged_after_first_trace_fri_root_prefix[OF nonempty wf controlled])
   apply (rule hash_range_budget_bind)
    apply (rule hash_range_budget_get)
   apply (rule hash_range_budget_return)
   done
 show ?thesis using raw ro_checked_staged_query_head_budget_split[OF nonempty wf] by simp
qed

lemma ro_checked_staged_query_head_plus_tail_budget:
 "ro_checked_staged_query_head_hash_query_budget_for budgets +
   (sum_list (query_opening_budgets budgets) + rounds +
     rounds * ro_checked_query_round_transcript_bound) =
   ro_checked_staged_transcript_hash_query_budget_for budgets"
 by (simp add: ro_checked_staged_query_head_hash_query_budget_for_def
   ro_checked_staged_transcript_hash_query_budget_for_def algebra_simps)

lemma ro_checked_staged_query_start_output_budget:
 assumes nonempty: "0 < ceil_log clength"
   and wf: "staged_budget_wellformed budgets"
   and controlled: "staged_adversary_controlled budgets A"
   and head: "Some ((prefix_with_state, data, query_start), t) \<in>
     set_pmf ((ro_checked_staged_first_root_query_head_program A)
       adversary_initial_state)"
 shows "card (hash_map_output_values query_start) \<le> ro_checked_staged_query_head_hash_query_budget_for budgets"
proof -
 have eq: "t = query_start"
   by (rule ro_checked_staged_first_root_query_head_program_state[OF head])
 have raw: "card (hash_map_output_values query_start) \<le>
     card (hash_map_output_values adversary_initial_state) + ro_checked_staged_query_head_hash_query_budget_for budgets"
   using hash_range_budget_ro_checked_staged_first_root_query_head_program[OF nonempty wf controlled] head eq
   unfolding hash_range_budget_def by blast
 show ?thesis using raw by simp
qed

lemma ro_checked_staged_clean_query_start_domain_budget:
 assumes nonempty: "0 < ceil_log clength"
   and wf: "staged_budget_wellformed budgets"
   and controlled: "staged_adversary_controlled budgets A"
   and head: "Some ((prefix_with_state, data, query_start), t) \<in>
     set_pmf ((ro_checked_staged_first_root_query_head_program A)
       adversary_initial_state)"
   and ext: "query_start \<le> later"
   and clean: "\<not> hash_map_output_collision later"
 shows "card (fmdom' (HashMap query_start)) \<le> ro_checked_staged_query_head_hash_query_budget_for budgets"
proof -
 have prefix_clean: "\<not> hash_map_output_collision query_start"
   using clean ext hash_map_output_collision_mono by blast
 show ?thesis
   by (rule order_trans[
     OF card_fmdom_le_hash_map_output_values_if_no_collision[OF prefix_clean]
       ro_checked_staged_query_start_output_budget[OF nonempty wf controlled head]])
qed

end

end
