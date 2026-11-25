(*  Title:      Soundness_FRI_Conditioned_Security_Target_Bound.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_Conditioned_Security_Target_Bound
  imports
  "Stark.Soundness_FRI_Conditioned_RO_Security" "Stark.Soundness_FRI_Conditioned_Security_Bridge" "Stark.Staged_Security_Experiment_RO_Verifier_Budgets" "Stark.Soundness_FRI_RO_Actual_Query_Trace_Composition_Prequery_Closed_Bound"
begin

context soundness
begin

lemma hash_target_program_ro_verify_monad_with_fri_prefixes:
  "hash_target_program B ro_verifier_hash_query_budget
    ro_verify_monad_with_fri_prefixes"
proof (rule hash_target_program_of_projection[
    where n=ro_verify_monad and project=snd])
  show "ro_verify_monad_with_fri_prefixes \<bind>
      (\<lambda>x. return (snd x)) = ro_verify_monad"
    by (rule ro_verify_monad_with_fri_prefixes_projection)
  show "hash_target_program B ro_verifier_hash_query_budget ro_verify_monad"
    by (rule hash_target_program_ro_verify_monad)
qed

definition
  ro_absorb_checked_staged_security_with_fri_prefixes_clean_builder_merkle_target_hit
where
  "ro_absorb_checked_staged_security_with_fri_prefixes_clean_builder_merkle_target_hit
      out \<longleftrightarrow>
    \<not> final_hash_collision_event out \<and>
    (case out of
      None \<Rightarrow> False
    | Some
        ((((((prefix, prefix_state), data, query_start, raws, query_states),
             attacker_state), fri_prefixes), result), final_state) \<Rightarrow>
        fri_checked_builder_merkle_target_hit
          data attacker_state final_state)"

definition ro_absorb_checked_staged_fri_builder_merkle_target_error
  :: "staged_budgets \<Rightarrow> real"
where
  "ro_absorb_checked_staged_fri_builder_merkle_target_error budgets =
    (let q = ro_checked_staged_transcript_hash_query_budget_for budgets
     in real
          (ro_verifier_hash_query_budget *
            (ceil_log clength + ceil_log (maxDegree + 1) + 2 * q)) /
        real size)"

lemma ro_absorb_checked_staged_fri_builder_merkle_target_error_nonneg [simp]:
  "0 \<le> ro_absorb_checked_staged_fri_builder_merkle_target_error budgets"
  by (simp add: ro_absorb_checked_staged_fri_builder_merkle_target_error_def Let_def)

lemma hash_target_program_ro_absorb_conditioned_verifier_tail:
  "hash_target_program B ro_verifier_hash_query_budget
    (ro_checked_verifier_state_transfer_with_saved
        (staged_proof_transcript data) \<bind>
      (\<lambda>attacker_state.
        ro_verify_monad_with_fri_prefixes \<bind>
          (\<lambda>verifier_result.
            return
              ((((prefix_with_state, data, query_start, raws, query_states),
                  attacker_state), fst verifier_result),
                snd verifier_result))))"
proof -
  have whole:
      "hash_target_program B
        (0 + (ro_verifier_hash_query_budget + 0))
        (ro_checked_verifier_state_transfer_with_saved
            (staged_proof_transcript data) \<bind>
          (\<lambda>attacker_state.
            ro_verify_monad_with_fri_prefixes \<bind>
              (\<lambda>verifier_result.
                return
                  ((((prefix_with_state, data, query_start, raws, query_states),
                      attacker_state), fst verifier_result),
                    snd verifier_result))))"
    by (rule hash_target_program_bind,
        rule hash_target_program_ro_checked_verifier_state_transfer_with_saved,
        rule hash_target_program_bind,
        rule hash_target_program_ro_verify_monad_with_fri_prefixes,
        rule hash_target_program_return)
  show ?thesis
    using whole by simp
qed

lemma fri_checked_builder_merkle_targets_card_bound:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
    and outcome:
      "Some ((((prefix, prefix_state), data, query_start, raws, query_states),
          attacker_state)) \<in>
        set_pmf
          ((ro_checked_staged_transcript_program_with_first_root_and_query_witnesses
              A)
            adversary_initial_state)"
    and clean: "\<not> hash_map_output_collision attacker_state"
  shows
    "card (fri_checked_builder_merkle_targets data attacker_state) \<le>
      ceil_log clength + ceil_log (maxDegree + 1) +
        2 * ro_checked_staged_transcript_hash_query_budget_for budgets"
proof -
  have original_out:
      "Some (data, attacker_state) \<in>
        set_pmf
          ((ro_checked_staged_transcript_program A)
            adversary_initial_state)"
    by (rule
      ro_checked_staged_transcript_program_with_first_root_projection_outcome_all_rounds[
        OF outcome])
  have shape:
      "length (staged_trace_fri_roots data) = ceil_log clength \<and>
       length (staged_composition_fri_roots data) =
         ceil_log (to_nat (staged_degree data) + 1) \<and>
       ceil_log (to_nat (staged_degree data) + 1) \<le>
         ceil_log (maxDegree + 1)"
    using ro_checked_staged_transcript_program_outcome_shape[OF original_out]
    by blast
  have roots_card:
      "card
          (set (staged_trace_fri_roots data) \<union>
            set (staged_composition_fri_roots data)) \<le>
        ceil_log clength + ceil_log (maxDegree + 1)"
  proof -
    have "card
        (set (staged_trace_fri_roots data) \<union>
          set (staged_composition_fri_roots data)) \<le>
        card (set (staged_trace_fri_roots data)) +
          card (set (staged_composition_fri_roots data))"
      by (rule card_Un_le)
    also have "... \<le>
        length (staged_trace_fri_roots data) +
          length (staged_composition_fri_roots data)"
      by (rule add_mono; rule card_length)
    also have "... \<le>
        ceil_log clength + ceil_log (maxDegree + 1)"
      using shape by simp
    finally show ?thesis .
  qed
  have map_card:
      "card (fmdom' (HashMap attacker_state)) \<le>
        ro_checked_staged_transcript_hash_query_budget_for budgets"
    by (rule
      ro_checked_staged_transcript_program_with_first_root_map_domain_bound_all_rounds[
        OF wf controlled outcome clean])
  have target_card:
      "card (fri_checked_builder_merkle_targets data attacker_state) \<le>
        card
          (set (staged_trace_fri_roots data) \<union>
            set (staged_composition_fri_roots data)) +
          2 * card (fmdom' (HashMap attacker_state))"
    unfolding fri_checked_builder_merkle_targets_def
    by (rule card_merkle_prefix_path_targets_le) simp
  show ?thesis
    using target_card roots_card map_card by linarith
qed

lemma
  wp_ro_absorb_checked_staged_security_with_fri_prefixes_clean_builder_merkle_target_hit_bound:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
  shows
    "wp_event
      (ro_absorb_checked_staged_security_experiment_with_fri_prefixes_and_query_witnesses
        A)
      ro_absorb_checked_staged_security_with_fri_prefixes_clean_builder_merkle_target_hit
      adversary_initial_state
    \<le> ro_absorb_checked_staged_fri_builder_merkle_target_error budgets"
proof -
  let ?M = "ro_checked_staged_transcript_program_with_first_root_and_query_witnesses A"
  let ?K = "\<lambda>(p,data,query_start,raws,query_states).
    ro_checked_verifier_state_transfer_with_saved (staged_proof_transcript data) \<bind>
      (\<lambda>attacker_state. ro_verify_monad_with_fri_prefixes \<bind>
        (\<lambda>vr. return ((((p,data,query_start,raws,query_states),attacker_state),fst vr),snd vr)))"
  let ?E = "ro_absorb_checked_staged_security_with_fri_prefixes_clean_builder_merkle_target_hit"
  let ?B = "\<lambda>(p,data,query_start,raws,query_states) t. fri_checked_builder_merkle_targets data t"
  let ?n = "ro_verifier_hash_query_budget"
  let ?cap = "ceil_log clength + ceil_log (maxDegree + 1) +
    2 * ro_checked_staged_transcript_hash_query_budget_for budgets"
  have decomposition:
      "ro_absorb_checked_staged_security_experiment_with_fri_prefixes_and_query_witnesses A = ?M \<bind> ?K"
    unfolding ro_absorb_checked_staged_security_experiment_with_fri_prefixes_and_query_witnesses_def
      ro_checked_verifier_state_transfer_with_saved_def
    by (simp add: sm_bind_assoc split_def)
  have program: "hash_target_program (?B x t) ?n (?K x)" for x t
    by (cases x) (auto intro: hash_target_program_ro_absorb_conditioned_verifier_tail split: prod.splits)
  have event_imp: "hash_new_output_hit_event (?B x t) t out"
    if "out \<in> set_pmf ((?K x) t)" "?E out" for x t out
    using that
    unfolding ro_absorb_checked_staged_security_with_fri_prefixes_clean_builder_merkle_target_hit_def
      fri_checked_builder_merkle_target_hit_def hash_new_output_hit_event_def
      ro_checked_verifier_state_transfer_with_saved_def
    by (cases x; cases out) (auto elim!: set_pmf_bindE split: prod.splits)
  have cap: "card (?B x t) \<le> ?cap"
    if head: "Some (x,t) \<in> set_pmf (?M adversary_initial_state)"
      and witness: "\<exists>out\<in>set_pmf ((?K x) t). ?E out" for x t
  proof -
    obtain out where tail: "out \<in> set_pmf ((?K x) t)" and event: "?E out"
      using witness by blast
    have extends: "t \<le> u" if "out = Some (a,u)" for a u
      using program[of x t] tail that
      unfolding hash_target_program_def hash_extension_preserving_def by blast
    have clean: "\<not> hash_map_output_collision t"
      using event extends hash_map_output_collision_mono
      unfolding ro_absorb_checked_staged_security_with_fri_prefixes_clean_builder_merkle_target_hit_def
        final_hash_collision_event_def
      by (cases out) (auto split: prod.splits)
    show ?thesis
      using head clean
      by (cases x) (auto simp only: prod.case intro!: fri_checked_builder_merkle_targets_card_bound[
        OF wf controlled] split: prod.splits)
  qed
  show ?thesis
    unfolding decomposition ro_absorb_checked_staged_fri_builder_merkle_target_error_def Let_def
    apply (rule wp_event_bind_target_card_bound_if_event[where B="?B" and n="?n" and c="?cap"])
    subgoal by (simp add:
        ro_absorb_checked_staged_security_with_fri_prefixes_clean_builder_merkle_target_hit_def)
    subgoal by (rule event_imp)
    subgoal using program by (rule hash_target_program_budget)
    subgoal by (rule cap)
    done
qed

definition
  ro_absorb_checked_staged_security_clean_builder_merkle_target_hit
where
  "ro_absorb_checked_staged_security_clean_builder_merkle_target_hit out \<longleftrightarrow>
    \<not> final_hash_collision_event out \<and>
    (case out of
      None \<Rightarrow> False
    | Some
        (((((prefix, prefix_state), data, query_start, raws, query_states),
             attacker_state), result), final_state) \<Rightarrow>
        fri_checked_builder_merkle_target_hit
          data attacker_state final_state)"

lemma
  wp_ro_absorb_checked_staged_security_clean_builder_merkle_target_hit_bound:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
  shows
    "wp_event
      (ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses
        A)
      ro_absorb_checked_staged_security_clean_builder_merkle_target_hit
      adversary_initial_state
    \<le> ro_absorb_checked_staged_fri_builder_merkle_target_error budgets"
proof -
  have event_preimage:
    "ro_absorb_checked_staged_security_clean_builder_merkle_target_hit \<circ>
      map_option (map_prod (\<lambda>((base,fri_prefixes),result). (base,result)) id) =
      ro_absorb_checked_staged_security_with_fri_prefixes_clean_builder_merkle_target_hit"
    unfolding ro_absorb_checked_staged_security_clean_builder_merkle_target_hit_def
      ro_absorb_checked_staged_security_with_fri_prefixes_clean_builder_merkle_target_hit_def
      final_hash_collision_event_def
    by (rule ext) (auto split: option.splits prod.splits)
  have mapped:
    "wp_event (ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses A)
        ro_absorb_checked_staged_security_clean_builder_merkle_target_hit adversary_initial_state =
      wp_event (ro_absorb_checked_staged_security_experiment_with_fri_prefixes_and_query_witnesses A)
        ro_absorb_checked_staged_security_with_fri_prefixes_clean_builder_merkle_target_hit adversary_initial_state"
    using wp_event_projection[OF
      ro_absorb_checked_staged_security_experiment_with_fri_prefixes_and_query_witnesses_projection[where A=A, unfolded split_def],
      where P=ro_absorb_checked_staged_security_clean_builder_merkle_target_hit and s=adversary_initial_state]
    by (simp only: event_preimage[unfolded split_def[abs_def]])
  show ?thesis unfolding mapped
    by (rule wp_ro_absorb_checked_staged_security_with_fri_prefixes_clean_builder_merkle_target_hit_bound[OF wf controlled])
qed

end

end
