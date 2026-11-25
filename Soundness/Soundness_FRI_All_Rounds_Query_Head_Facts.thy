(*  Title:      Soundness_FRI_All_Rounds_Query_Head_Facts.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_All_Rounds_Query_Head_Facts
  imports
  "Stark.Soundness_FRI_First_Root_RO_Prequery_Closed_Bound" "Stark.Soundness_FRI_Query_Head_Range" "Stark.Soundness_FRI_RO_Actual_Query_Zero_Round_Prefix_Target_Bound"
begin

context soundness
begin

lemma hash_range_budget_ro_checked_staged_after_first_root_zero_header:
  assumes zero: "ceil_log clength = 0"
    and wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
  shows
    "hash_range_budget
      (ro_checked_staged_zero_after_first_root_header_hash_query_budget_for
        budgets)
      (ro_checked_staged_after_first_trace_fri_root_prefix_program
        A prefix)"
proof -
  let ?trace_final = "trace_final_budget budgets"
  let ?alpha = "2 * length spec"
  let ?degree = "degree_budget budgets"
  let ?composition_fri =
    "sum_list (composition_fri_budgets budgets) +
      2 * ceil_log (maxDegree + 1)"
  let ?composition_final = "composition_final_budget budgets"
  have trace_final_program:
    "hash_range_budget ?trace_final (trace_final_stage A [])"
    using controlled unfolding staged_adversary_controlled_def
    by (blast intro: controlled_ro_program_range)
  have alpha_program:
    "hash_range_budget ?alpha
      (ro_staged_alpha_program (length spec))"
    by (rule hash_range_budget_ro_staged_alpha_program)
  have degree_program:
    "\<And>as. hash_range_budget ?degree (degree_stage A as)"
    using controlled unfolding staged_adversary_controlled_def
    by (blast intro: controlled_ro_program_range)
  have composition_fri_program:
    "\<And>dg. hash_range_budget ?composition_fri
      (assert (ceil_log (to_nat dg + 1) \<le> ceil_log (maxDegree + 1)) \<bind>
        (\<lambda>_. ro_staged_composition_fri_program A dg 0
          (ceil_log (to_nat dg + 1)) []))"
    by (rule
      hash_range_budget_guarded_ro_staged_composition_fri_program[
        OF wf controlled])
  have composition_final_program:
    "\<And>dg bs. hash_range_budget ?composition_final
      (composition_final_stage A dg bs)"
    using controlled unfolding staged_adversary_controlled_def
    by (blast intro: controlled_ro_program_range)
  obtain fr trace_bs first_root where prefix_eq:
    "prefix = (fr, trace_bs, first_root)"
    by (cases prefix) auto
  show ?thesis
    unfolding prefix_eq
      ro_checked_staged_after_first_trace_fri_root_prefix_program_def zero
      ro_checked_staged_zero_after_first_root_header_hash_query_budget_for_def
      Let_def split_def
    apply (simp only: nat.case prod.sel)
    apply (rule hash_range_budget_bind)
     apply (rule trace_final_program)
    subgoal for trace_final
      apply (rule hash_range_budget_bind)
       apply (rule hash_range_budget_ro_record_staged_message)
      subgoal
        apply (rule hash_range_budget_bind)
         apply (rule alpha_program)
        subgoal for as
          apply (rule hash_range_budget_bind)
           apply (rule degree_program)
          subgoal for dg
            apply (rule hash_range_budget_bind)
             apply (rule hash_range_budget_ro_record_staged_message)
            subgoal
              apply (subst sm_bind_assoc[symmetric])
              apply (rule hash_range_budget_bind)
               apply (rule composition_fri_program)
              subgoal for composition_pair
                apply (cases composition_pair)
                apply (rule hash_range_budget_bind)
                 apply (rule composition_final_program)
                subgoal for composition_final
                  apply (rule hash_range_budget_bind)
                   apply (rule hash_range_budget_ro_record_staged_message)
                  apply (rule hash_range_budget_return)
                  done
                done
              done
            done
          done
        done
      done
    done
qed

lemma hash_range_budget_ro_checked_staged_first_root_query_head_program_all_rounds:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
  shows "hash_range_budget (ro_checked_staged_query_head_hash_query_budget_for budgets)
    (ro_checked_staged_first_root_query_head_program A)"
proof (cases "ceil_log clength = 0")
  case True
  have trace_nil: "trace_fri_budgets budgets = []"
    using wf True by (auto simp: staged_budget_wellformed_def)
  have budget_split:
    "ro_checked_staged_query_head_hash_query_budget_for budgets =
      ro_zero_round_first_root_prefix_hash_query_budget_for budgets +
      ro_checked_staged_zero_after_first_root_header_hash_query_budget_for budgets"
    unfolding ro_checked_staged_query_head_hash_query_budget_for_def
      ro_zero_round_first_root_prefix_hash_query_budget_for_def
      ro_checked_staged_zero_after_first_root_header_hash_query_budget_for_def
    by (simp add: True trace_nil algebra_simps)
  have raw: "hash_range_budget
    (ro_zero_round_first_root_prefix_hash_query_budget_for budgets +
      (ro_checked_staged_zero_after_first_root_header_hash_query_budget_for budgets + (0+0)))
    (ro_checked_staged_first_root_query_head_program A)"
    unfolding ro_checked_staged_first_root_query_head_program_def
    apply (rule hash_range_budget_bind)
     apply (rule hash_range_budget_ro_staged_first_trace_fri_root_prefix_program_zero[OF True controlled])
    apply (rule hash_range_budget_bind)
     apply (rule hash_range_budget_ro_checked_staged_after_first_root_zero_header[OF True wf controlled])
    apply (rule hash_range_budget_bind)
     apply (rule hash_range_budget_get)
    apply (rule hash_range_budget_return)
    done
  show ?thesis using raw budget_split by simp
next
  case False
  show ?thesis
    by (rule hash_range_budget_ro_checked_staged_first_root_query_head_program[OF _ wf controlled])
      (use False in simp)
qed

lemma ro_checked_staged_query_head_lengths_all_rounds:
  assumes outcome:
    "Some (((prefix, prefix_state), data, query_start), t) \<in>
      set_pmf
        ((ro_checked_staged_first_root_query_head_program A) s)"
  shows
    "length (staged_trace_fri_roots data) = ceil_log clength \<and>
      length (staged_composition_fri_roots data) \<le>
        ceil_log (maxDegree + 1)"
proof (cases "ceil_log clength = 0")
  case True
  obtain prefix_final where after:
    "Some (data, query_start) \<in> set_pmf
      ((ro_checked_staged_after_first_trace_fri_root_prefix_program A prefix)
        prefix_final)"
    using outcome
    unfolding ro_checked_staged_first_root_query_head_program_def
    by (auto elim!: set_pmf_bindE split: prod.splits)
  show ?thesis
    by (rule ro_checked_staged_after_first_trace_fri_root_prefix_program_zero_output_lengths[
      OF True after])
next
  case False
  have positive: "0 < ceil_log clength"
    using False by simp
  show ?thesis
    by (rule
      ro_checked_staged_first_root_query_head_program_output_lengths[
        OF positive outcome])
qed

lemma ro_checked_staged_query_headE_all_rounds:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
    and head: "Some (x,t) \<in> set_pmf
      ((ro_checked_staged_first_root_query_head_program A)
        adversary_initial_state)"
  obtains prefix prefix_state data query_start where
    "x = ((prefix,prefix_state),data,query_start)"
    "t = query_start"
    "length (staged_trace_fri_roots data) = ceil_log clength \<and>
      length (staged_composition_fri_roots data) \<le> ceil_log (maxDegree+1)"
    "\<And>later. query_start \<le> later \<Longrightarrow>
      \<not> hash_map_output_collision later \<Longrightarrow>
      card (fmdom' (HashMap query_start)) \<le>
        ro_checked_staged_query_head_hash_query_budget_for budgets"
proof -
  obtain prefix prefix_state data query_start where
    eq: "x = ((prefix,prefix_state),data,query_start)"
    by (cases x) (auto split: prod.splits)
  have state: "t = query_start"
    by (rule ro_checked_staged_first_root_query_head_program_state[OF head[unfolded eq]])
  have lengths: "length (staged_trace_fri_roots data) = ceil_log clength \<and>
      length (staged_composition_fri_roots data) \<le> ceil_log (maxDegree+1)"
    by (rule ro_checked_staged_query_head_lengths_all_rounds[OF head[unfolded eq]])
  have domain: "card (fmdom' (HashMap query_start)) \<le>
      ro_checked_staged_query_head_hash_query_budget_for budgets"
    if ext: "query_start \<le> later" and clean: "\<not> hash_map_output_collision later" for later
  proof -
    have prefix_clean: "\<not> hash_map_output_collision query_start"
      using clean ext hash_map_output_collision_mono by blast
    have raw: "card (hash_map_output_values query_start) \<le>
        card (hash_map_output_values adversary_initial_state) +
          ro_checked_staged_query_head_hash_query_budget_for budgets"
      using hash_range_budget_ro_checked_staged_first_root_query_head_program_all_rounds[OF wf controlled]
        head state
      unfolding hash_range_budget_def by blast
    have bounded: "card (hash_map_output_values query_start) \<le>
        ro_checked_staged_query_head_hash_query_budget_for budgets"
      using raw by simp
    show ?thesis
      by (rule order_trans[
        OF card_fmdom_le_hash_map_output_values_if_no_collision[OF prefix_clean] bounded])
  qed
  show thesis by (rule that[OF eq state lengths domain])
qed

end

end
