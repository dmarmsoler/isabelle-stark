(*  Title:      Soundness_FRI_Query_Head_Adaptive_Actual_Product.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_Query_Head_Adaptive_Actual_Product
  imports
  "Stark.Soundness_FRI_RO_Query_Head_Dependent_Product" "Stark.Staged_Security_Experiment_RO_Query_List_Future_Count_Exact_Product"
begin

context soundness
begin

definition ro_query_head_dependent_actual_query_index_list_counted_hit
where
  "ro_query_head_dependent_actual_query_index_list_counted_hit Q out \<longleftrightarrow>
    (case out of
      None \<Rightarrow> False
    | Some
        ((((prefix, prefix_state), data, query_start, raws, query_states),
          attacker_state)) \<Rightarrow>
        ro_query_witnesses_index_list_set_hit
          (Q prefix prefix_state (ro_query_head_data data) query_start)
          (Some ((raws, query_states, staged_query_chunks data),
            attacker_state)))"

lemma
  ro_query_head_dependent_actual_query_index_list_counted_hit_None[simp]:
  "\<not> ro_query_head_dependent_actual_query_index_list_counted_hit Q None"
  unfolding
    ro_query_head_dependent_actual_query_index_list_counted_hit_def
  by simp

lemma ro_query_witnesses_index_list_set_hit_None[simp]:
  "\<not> ro_query_witnesses_index_list_set_hit Q None"
  unfolding ro_query_witnesses_index_list_set_hit_def by simp

lemma
  ro_query_head_dependent_actual_query_index_list_hit_imp_counted_hit:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
    and outcome:
      "Some ((((prefix, prefix_state), data, query_start, raws, query_states),
          attacker_state)) \<in>
        set_pmf
          ((ro_checked_staged_transcript_program_with_first_root_and_query_witnesses
              A)
            adversary_initial_state)"
    and actual:
      "ro_query_head_dependent_actual_query_index_list_hit Q
        (Some ((((prefix, prefix_state), data, query_start, raws, query_states),
          attacker_state)))"
  shows
    "ro_query_head_dependent_actual_query_index_list_counted_hit Q
      (Some ((((prefix, prefix_state), data, query_start, raws, query_states),
        attacker_state)))"
proof -
  have props:
    "length raws = rounds \<and>
     length query_states = rounds \<and>
     length (staged_query_chunks data) = rounds"
    using
      ro_checked_staged_transcript_program_with_first_root_and_query_witnesses_outcome[
        OF wf controlled outcome]
    by blast
  have query_in:
    "map (\<lambda>raw. index (to_nat raw)) raws \<in>
      Q prefix prefix_state (ro_query_head_data data) query_start"
    using actual
    unfolding ro_query_head_dependent_actual_query_index_list_hit_def
    by simp
  show ?thesis
    unfolding
      ro_query_head_dependent_actual_query_index_list_counted_hit_def
      ro_query_witnesses_index_list_set_hit_def
      ro_query_witnesses_index_list_eq_hit_def
    using props query_in by auto
qed

lemma wp_ro_query_head_dependent_actual_query_index_list_hit_le_counted:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
  shows
    "wp_event
        (ro_checked_staged_transcript_program_with_first_root_and_query_witnesses
          A)
        (ro_query_head_dependent_actual_query_index_list_hit Q)
        adversary_initial_state
      \<le>
      wp_event
        (ro_checked_staged_transcript_program_with_first_root_and_query_witnesses
          A)
        (ro_query_head_dependent_actual_query_index_list_counted_hit Q)
        adversary_initial_state"
proof (rule wp_event_mono_on_support)
  fix out
  assume support:
      "out \<in> set_pmf
        ((ro_checked_staged_transcript_program_with_first_root_and_query_witnesses
          A) adversary_initial_state)"
    and actual: "ro_query_head_dependent_actual_query_index_list_hit Q out"
  obtain prefix prefix_state data query_start raws query_states
      attacker_state where out_eq:
    "out = Some
      ((((prefix, prefix_state), data, query_start, raws, query_states),
        attacker_state))"
    using actual
    unfolding ro_query_head_dependent_actual_query_index_list_hit_def
    by (cases out) (auto split: prod.splits)
  show "ro_query_head_dependent_actual_query_index_list_counted_hit Q out"
    unfolding out_eq
    by (rule ro_query_head_dependent_actual_query_index_list_hit_imp_counted_hit[
          OF wf controlled])
      (use support actual in \<open>auto simp: out_eq\<close>)
qed

end

end
