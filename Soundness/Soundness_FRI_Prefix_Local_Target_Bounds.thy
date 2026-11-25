(*  Title:      Soundness_FRI_Prefix_Local_Target_Bounds.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_Prefix_Local_Target_Bounds
 imports
  "Stark.Soundness_FRI_Conditioned_Explicit_Residual_Complete_List_Classification" "Stark.Soundness_FRI_RO_Actual_Query_Trace_Composition_Target_Bound" "Stark.Soundness_FRI_Conditioned_Explicit_Residual_Query_Phase_Target"
begin

context soundness
begin

definition ro_absorb_checked_staged_local_composition_prefix_target_error
  :: "staged_budgets \<Rightarrow> real"
where
 "ro_absorb_checked_staged_local_composition_prefix_target_error budgets =
   (let h = ro_checked_staged_query_head_hash_query_budget_for budgets;
        tail = sum_list (query_opening_budgets budgets) + rounds +
          rounds * ro_checked_query_round_transcript_bound + ro_verifier_hash_query_budget
    in real (tail * (1 + 2*h)) / real size)"

definition ro_checked_staged_local_query_phase_target_error
  :: "staged_budgets \<Rightarrow> real"
where
 "ro_checked_staged_local_query_phase_target_error budgets =
   (let h = ro_checked_staged_query_head_hash_query_budget_for budgets;
        tail = sum_list (query_opening_budgets budgets) + rounds +
          rounds * ro_checked_query_round_transcript_bound
    in real (tail * (ceil_log clength + ceil_log (maxDegree+1) + 2*h)) / real size)"

lemma
  wp_ro_absorb_checked_staged_clean_composition_prefix_target_hit_local_bound:
  assumes nonempty: "0 < ceil_log clength"
    and wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
  shows
    "wp_event
      (ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses
        A)
      ro_absorb_checked_staged_security_with_first_root_clean_composition_prefix_target_hit
      adversary_initial_state
    \<le> ro_absorb_checked_staged_local_composition_prefix_target_error budgets"
  unfolding ro_absorb_checked_staged_local_composition_prefix_target_error_def Let_def
  by (rule wp_ro_absorb_checked_staged_clean_composition_prefix_target_hit_bound_with_head_cap[OF wf controlled order_refl])

lemma wp_ro_checked_staged_query_phase_builder_merkle_target_hit_local_bound:
  assumes nonempty: "0 < ceil_log clength"
    and wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
  shows
    "wp_event
      (ro_checked_staged_transcript_program_with_first_root_and_query_witnesses A)
      ro_query_head_dependent_fri_builder_merkle_target_hit
      adversary_initial_state
    \<le> ro_checked_staged_local_query_phase_target_error budgets"
proof -
  let ?M = "ro_checked_staged_first_root_query_head_program A"
  let ?K =
    "\<lambda>(prefix_with_state, data, query_start).
      ro_checked_staged_query_program_with_witnesses A
          (staged_trace_fri_roots data)
          (staged_composition_fri_roots data)
          query_start 0 rounds \<bind>
        (\<lambda>(raws, query_states, query_chunks).
          return
            (prefix_with_state,
              data\<lparr>staged_query_chunks := query_chunks\<rparr>,
              query_start, raws, query_states))"
  let ?E = "ro_query_head_dependent_fri_builder_merkle_target_hit"
  let ?B =
    "\<lambda>(prefix_with_state, data, query_start) t.
      fri_checked_builder_merkle_targets
        (ro_query_head_data data) query_start"
  let ?tail =
    "sum_list (query_opening_budgets budgets) + rounds +
      rounds * ro_checked_query_round_transcript_bound"
  let ?q = "ro_checked_staged_query_head_hash_query_budget_for budgets"
  have decomposition:
    "ro_checked_staged_transcript_program_with_first_root_and_query_witnesses
      A = ?M \<bind> ?K"
    unfolding
      ro_checked_staged_transcript_program_with_first_root_and_query_witnesses_def
    by (simp add: sm_bind_assoc split_def)
  have none: "\<not> ?E None"
    by (simp add: ro_query_head_dependent_fri_builder_merkle_target_hit_def)
  let ?cap = "ceil_log clength + ceil_log (maxDegree+1) + 2*?q"
  have tail:
      "hash_target_budget (?B x t) ?tail (?K x) \<and>
        (\<forall>out\<in>set_pmf ((?K x) t). ?E out \<longrightarrow>
          hash_new_output_hit_event (?B x t) t out) \<and>
        ((\<exists>out\<in>set_pmf ((?K x) t). ?E out) \<longrightarrow>
          card (?B x t) \<le> ?cap)"
    if head: "Some (x,t) \<in> set_pmf (?M adversary_initial_state)" for x t
  proof -
    obtain prefix prefix_state data query_start where
      x_eq: "x = ((prefix,prefix_state),data,query_start)"
      and state_eq: "t = query_start"
      and lengths: "length (staged_trace_fri_roots data) = ceil_log clength \<and>
        length (staged_composition_fri_roots data) \<le> ceil_log (maxDegree+1)"
      and domain: "\<And>later. query_start \<le> later \<Longrightarrow>
        \<not> hash_map_output_collision later \<Longrightarrow>
        card (fmdom' (HashMap query_start)) \<le>
          ro_checked_staged_query_head_hash_query_budget_for budgets"
      by (rule ro_checked_staged_query_headE[OF nonempty wf controlled head]) blast
    have program: "hash_target_program B ?tail (?K x)" for B
      unfolding x_eq
      apply (simp only: prod.case)
      apply (rule hash_target_program_bind[where n'=0, simplified])
       apply (rule hash_target_program_ro_checked_staged_query_program_with_witnesses_closed[
          OF wf controlled conjunct1[OF lengths] conjunct2[OF lengths]])
      by (auto simp: hash_target_program_return split: prod.splits)
    have event_imp: "hash_new_output_hit_event (?B x t) t out"
      if support: "out \<in> set_pmf ((?K x) t)" and event: "?E out" for out
        using event support
        unfolding x_eq state_eq
          ro_query_head_dependent_fri_builder_merkle_target_hit_def
          hash_new_output_hit_event_def ro_query_head_data_def
        by (cases out) (auto elim!: set_pmf_bindE split: prod.splits)
    have target_cap: "(\<exists>out\<in>set_pmf ((?K x) t). ?E out) \<Longrightarrow>
        card (?B x t) \<le> ?cap"
    proof -
      assume witness: "\<exists>out\<in>set_pmf ((?K x) t). ?E out"
      obtain tail_result later where
        support: "Some (tail_result,later) \<in> set_pmf ((?K x) t)"
        and event: "?E (Some (tail_result,later))"
        using witness none by (auto simp: Bex_def split_option_ex)
      have clean: "\<not> hash_map_output_collision later"
        using event unfolding ro_query_head_dependent_fri_builder_merkle_target_hit_def
        by (cases tail_result) (auto split: prod.splits)
      have ext: "query_start \<le> later"
        using program[of "{}"] support
        unfolding state_eq hash_target_program_def hash_extension_preserving_def by blast
      have domain_start: "card (fmdom' (HashMap query_start)) \<le> ?q"
        by (rule domain[OF ext clean])
      have target_card: "card (?B x t) \<le>
          ceil_log clength + ceil_log (maxDegree+1) + 2*?q"
        unfolding x_eq
        apply (simp only: prod.case)
        apply (rule fri_checked_builder_merkle_targets_card_bound_from_head[
          where data="ro_query_head_data data" and s=query_start and q="?q"])
          using lengths apply (simp add: ro_query_head_data_def)
         using lengths apply (simp add: ro_query_head_data_def)
        using domain_start apply simp
        done
      show "card (?B x t) \<le> ?cap" by (rule target_card)
    qed
    show ?thesis
      using hash_target_program_budget[OF program, where B="?B x t"]
        event_imp target_cap by blast
  qed
  show ?thesis
    unfolding decomposition ro_checked_staged_local_query_phase_target_error_def Let_def
    by (rule wp_event_bind_target_card_bound_if_event[
        where B="?B" and n="?tail" and c="?cap"])
      (use none tail in auto)
qed

end

end
