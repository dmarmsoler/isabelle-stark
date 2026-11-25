(*  Title:      Soundness_FRI_RO_Actual_Query_Trace_Composition_Target_Bound.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_RO_Actual_Query_Trace_Composition_Target_Bound
  imports
  "Stark.Soundness_FRI_All_Rounds_Query_Head_Facts"
  "Stark.Soundness_FRI_First_Root_RO_Security_Query_Bound" "Stark.Staged_Security_Experiment_RO_Verifier_Budgets" "Stark.Soundness_FRI_RO_Actual_Query_Trace_Composition_Prequery_Closed_Bound"
begin

context soundness
begin

definition
  ro_absorb_checked_staged_security_with_first_root_clean_composition_prefix_target_hit
where
  "ro_absorb_checked_staged_security_with_first_root_clean_composition_prefix_target_hit
      out \<longleftrightarrow>
    \<not> final_hash_collision_event out \<and>
    ro_absorb_checked_staged_security_with_first_root_composition_prefix_target_hit
      out"

definition
  ro_absorb_checked_staged_trace_composition_prefix_target_error
    :: "staged_budgets \<Rightarrow> real"
where
  "ro_absorb_checked_staged_trace_composition_prefix_target_error budgets =
    (let q = ro_absorb_checked_staged_security_hash_query_budget_for budgets;
         tail =
           sum_list (query_opening_budgets budgets) + rounds +
             rounds * ro_checked_query_round_transcript_bound +
             ro_verifier_hash_query_budget
     in real (tail * (1 + 2 * q)) / real size)"

lemma
  hash_target_program_ro_absorb_checked_staged_query_and_verifier_tail:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
    and trace_len:
      "length (staged_trace_fri_roots data) = ceil_log clength"
    and composition_len:
      "length (staged_composition_fri_roots data) \<le>
        ceil_log (maxDegree + 1)"
  shows
    "hash_target_program B
      (sum_list (query_opening_budgets budgets) + rounds +
        rounds * ro_checked_query_round_transcript_bound +
        ro_verifier_hash_query_budget)
      (ro_checked_staged_query_program_with_witnesses A
          (staged_trace_fri_roots data)
          (staged_composition_fri_roots data)
          query_start 0 rounds \<bind>
        (\<lambda>(raws, query_states, query_chunks).
          ro_checked_verifier_state_transfer_with_saved
              (staged_proof_transcript
                (data\<lparr>staged_query_chunks := query_chunks\<rparr>)) \<bind>
            (\<lambda>attacker_state.
              ro_verify_monad \<bind>
                (\<lambda>result.
                  return
                    (((prefix_with_state,
                        data\<lparr>staged_query_chunks := query_chunks\<rparr>,
                        query_start, raws, query_states),
                      attacker_state), result)))))"
proof -
  let ?query =
    "sum_list (query_opening_budgets budgets) + rounds +
      rounds * ro_checked_query_round_transcript_bound"
  have query:
      "hash_target_program B ?query
        (ro_checked_staged_query_program_with_witnesses A
          (staged_trace_fri_roots data)
          (staged_composition_fri_roots data)
          query_start 0 rounds)"
    by (rule
      hash_target_program_ro_checked_staged_query_program_with_witnesses_closed[
        OF wf controlled trace_len composition_len])
  have continuation:
      "\<And>raws query_states query_chunks.
        hash_target_program B
          (0 + (ro_verifier_hash_query_budget + 0))
          (ro_checked_verifier_state_transfer_with_saved
              (staged_proof_transcript
                (data\<lparr>staged_query_chunks := query_chunks\<rparr>)) \<bind>
            (\<lambda>attacker_state.
              ro_verify_monad \<bind>
                (\<lambda>result.
                  return
                    (((prefix_with_state,
                        data\<lparr>staged_query_chunks := query_chunks\<rparr>,
                        query_start, raws, query_states),
                      attacker_state), result))))"
    by (rule hash_target_program_bind,
        rule hash_target_program_ro_checked_verifier_state_transfer_with_saved,
        rule hash_target_program_bind,
        rule hash_target_program_ro_verify_monad,
        rule hash_target_program_return)
  show ?thesis
    apply (rule hash_target_program_bind[OF query])
    apply (auto split: prod.splits)
    apply (rule continuation[simplified])
    done
qed

text \<open>The clean-prefix event argument works with any upper cap on the query-head cost. Public bounds retain their distinct cap choices.\<close>

lemma wp_ro_absorb_checked_staged_clean_composition_prefix_target_hit_bound_with_head_cap:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
    and head_budget:
      "ro_checked_staged_query_head_hash_query_budget_for budgets \<le> head_cap"
  shows
    "wp_event
      (ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses A)
      ro_absorb_checked_staged_security_with_first_root_clean_composition_prefix_target_hit
      adversary_initial_state \<le>
      real ((sum_list (query_opening_budgets budgets) + rounds +
        rounds * ro_checked_query_round_transcript_bound + ro_verifier_hash_query_budget) *
        (1 + 2 * head_cap)) / real size"
proof -
  let ?M = "ro_checked_staged_first_root_query_head_program A"
  let ?K =
    "\<lambda>((prefix, prefix_state), data, query_start).
      ro_checked_staged_query_program_with_witnesses A
          (staged_trace_fri_roots data)
          (staged_composition_fri_roots data)
          query_start 0 rounds \<bind>
        (\<lambda>(raws, query_states, query_chunks).
          ro_checked_verifier_state_transfer_with_saved
              (staged_proof_transcript
                (data\<lparr>staged_query_chunks := query_chunks\<rparr>)) \<bind>
            (\<lambda>attacker_state.
              ro_verify_monad \<bind>
                (\<lambda>result.
                  return
                    (((((prefix, prefix_state),
                        data\<lparr>staged_query_chunks := query_chunks\<rparr>,
                        query_start, raws, query_states),
                      attacker_state), result)))))"
  let ?E =
    "ro_absorb_checked_staged_security_with_first_root_clean_composition_prefix_target_hit"
  let ?B =
    "\<lambda>((prefix, prefix_state), data, query_start) t.
      ro_actual_query_composition_prefix_targets
        (ro_query_head_data data) query_start"
  let ?tail =
    "sum_list (query_opening_budgets budgets) + rounds +
      rounds * ro_checked_query_round_transcript_bound +
      ro_verifier_hash_query_budget"
  let ?q = "head_cap"
  have decomposition:
      "ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses
          A = ?M \<bind> ?K"
    unfolding
      ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses_def
      ro_checked_staged_transcript_program_with_first_root_and_query_witnesses_def
      ro_checked_verifier_state_transfer_with_saved_def
    by (simp add: sm_bind_assoc split_def)
  have none: "\<not> ?E None"
    by (simp add: ro_absorb_checked_staged_security_with_first_root_clean_composition_prefix_target_hit_def
          ro_absorb_checked_staged_security_with_first_root_composition_prefix_target_hit_def
          final_hash_collision_event_def)
  let ?cap = "1 + 2*?q"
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
      by (rule ro_checked_staged_query_headE_all_rounds[OF wf controlled head]) blast
    have program: "hash_target_program B ?tail (?K x)" for B
      unfolding x_eq
      apply (simp only: prod.case)
      by (rule hash_target_program_ro_absorb_checked_staged_query_and_verifier_tail[
          OF wf controlled conjunct1[OF lengths] conjunct2[OF lengths]])
    have event_imp: "hash_new_output_hit_event (?B x t) t out"
      if support: "out \<in> set_pmf ((?K x) t)" and event: "?E out" for out
        using event support
        unfolding x_eq state_eq
          ro_absorb_checked_staged_security_with_first_root_clean_composition_prefix_target_hit_def
          ro_absorb_checked_staged_security_with_first_root_composition_prefix_target_hit_def
          hash_new_output_hit_event_def ro_query_head_data_def
          ro_actual_query_composition_prefix_targets_def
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
        using event unfolding ro_absorb_checked_staged_security_with_first_root_clean_composition_prefix_target_hit_def
          final_hash_collision_event_def by simp
      have ext: "query_start \<le> later"
        using program[of "{}"] support
        unfolding state_eq hash_target_program_def hash_extension_preserving_def by blast
      have domain_start: "card (fmdom' (HashMap query_start)) \<le> ?q"
        by (rule order_trans[OF domain[OF ext clean] head_budget])
      have target_card: "card (?B x t) \<le> 1 + 2*?q"
      proof -
        have "card (?B x t) \<le> 1 + 2 * card (fmdom' (HashMap query_start))"
          unfolding x_eq
          by (simp only: prod.case; rule ro_actual_query_composition_prefix_targets_card_bound)
        also have "... \<le> 1 + 2*?q" using domain_start by simp
        finally show ?thesis .
      qed
      show "card (?B x t) \<le> ?cap" by (rule target_card)
    qed
    show ?thesis
      using hash_target_program_budget[OF program, where B="?B x t"]
        event_imp target_cap by blast
  qed
  show ?thesis
    unfolding decomposition
    by (rule wp_event_bind_target_card_bound_if_event[
        where B="?B" and n="?tail" and c="?cap"])
      (use none tail in auto)
qed

end

setup \<open>Sign.root_path #> Sign.add_path "Soundness_FRI_RO_Actual_Query_Zero_Round_Parameter_Bound"\<close>

context soundness
begin

lemma
  wp_ro_absorb_checked_staged_security_with_first_root_clean_composition_prefix_target_hit_bound_all_rounds:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
  shows
    "wp_event
      (ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses
        A)
      ro_absorb_checked_staged_security_with_first_root_clean_composition_prefix_target_hit
      adversary_initial_state
    \<le> ro_absorb_checked_staged_trace_composition_prefix_target_error budgets"
proof -
  have head_budget:
      "ro_checked_staged_query_head_hash_query_budget_for budgets \<le>
        ro_absorb_checked_staged_security_hash_query_budget_for budgets"
    by (simp add: ro_absorb_checked_staged_security_hash_query_budget_for_def
        ro_checked_staged_query_head_plus_tail_budget[symmetric])
  show ?thesis
    unfolding ro_absorb_checked_staged_trace_composition_prefix_target_error_def Let_def
    by (rule wp_ro_absorb_checked_staged_clean_composition_prefix_target_hit_bound_with_head_cap[OF wf controlled head_budget])
qed

end

setup \<open>Sign.root_path #> Sign.add_path "Soundness_FRI_RO_Actual_Query_Trace_Composition_Target_Bound"\<close>

context soundness
begin

lemma
  wp_ro_absorb_checked_staged_security_with_first_root_clean_composition_prefix_target_hit_bound:
  assumes nonempty: "0 < ceil_log clength"
    and wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
  shows
    "wp_event
      (ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses
        A)
      ro_absorb_checked_staged_security_with_first_root_clean_composition_prefix_target_hit
      adversary_initial_state
    \<le> ro_absorb_checked_staged_trace_composition_prefix_target_error budgets"
  by (rule wp_ro_absorb_checked_staged_security_with_first_root_clean_composition_prefix_target_hit_bound_all_rounds[OF wf controlled])

end

end
