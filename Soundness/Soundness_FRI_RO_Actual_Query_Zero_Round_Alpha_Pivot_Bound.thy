(*  Title:      Soundness_FRI_RO_Actual_Query_Zero_Round_Alpha_Pivot_Bound.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_RO_Actual_Query_Zero_Round_Alpha_Pivot_Bound
  imports
  "Stark.Soundness_Conceptual_Query_Current" "Stark.Soundness_FRI_RO_Actual_Query_Trace_Composition_Alpha_Pivot_Outcome_Bridge" "Stark.Soundness_FRI_RO_Actual_Query_Zero_Round_Composition_Classification"
begin

context soundness
begin

definition
  ro_checked_staged_zero_round_trace_composition_all_queries_consistent
where
  "ro_checked_staged_zero_round_trace_composition_all_queries_consistent
      out \<longleftrightarrow>
    (case out of
      None \<Rightarrow> False
    | Some
        ((((prefix, prefix_state), data, query_start, raws, query_states),
          attacker_state)) \<Rightarrow>
        trace_table_low_degree
          (ro_actual_query_zero_round_trace_table data prefix_state) \<and>
        composition_table_low_degree maxDegree
          (ro_actual_query_composition_candidate data query_start) \<and>
        all_queries_consistent
          (ro_actual_query_zero_round_trace_table data prefix_state)
          (ro_actual_query_composition_candidate data query_start)
          (staged_alphas data))"

lemma zero_round_trace_composition_bad_alpha_imp_alpha_pivot_relation_transition:
  assumes zero: "ceil_log clength = 0"
    and wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
    and outcome:
      "Some ((((prefix, prefix_state), data, query_start, raws, query_states),
          attacker_state)) \<in>
        set_pmf
          ((ro_checked_staged_transcript_program_with_first_root_and_query_witnesses
              A)
            adversary_initial_state)"
    and clean: "\<not> hash_map_output_collision attacker_state"
    and no_initial:
      "PState adversary_initial_state \<notin>
        hash_map_output_values attacker_state"
    and no_trace_merkle:
      "\<not> hash_map_new_output_hit
        (ro_zero_round_first_root_prefix_merkle_targets prefix prefix_state)
        prefix_state attacker_state"
    and as_bad:
      "staged_alphas data \<in>
        composition_trace_bad_alpha_space
          (ro_actual_query_zero_round_trace_table data prefix_state)"
  shows
    "hash_state_relation_transition
      (alpha_pivot_absorbed_query_relation_bounded
        (ro_checked_staged_transcript_hash_query_budget_for budgets))
      (HashMap adversary_initial_state)
      (HashMap attacker_state)"
proof -
  from ro_checked_staged_transcript_program_with_first_root_zero_fields[
      OF zero wf controlled outcome]
  obtain fr where zero_fields:
      "prefix = (fr, [], fr) \<and>
       staged_trace_root data = fr \<and>
       staged_trace_fri_roots data = [] \<and>
       staged_trace_fri_challenges data = [] \<and>
       prefix_state \<le> query_start \<and>
       query_start \<le> attacker_state \<and>
       PQueryCounter query_start = 0"
    by blast
  have prefix_query: "prefix_state \<le> query_start"
    using zero_fields by blast
  have query_attacker: "query_start \<le> attacker_state"
    using zero_fields by blast
  have prefix_ext: "prefix_state \<le> attacker_state"
    by (rule hash_ext_trans[OF prefix_query query_attacker])
  have original_out:
      "Some (data, attacker_state) \<in>
        set_pmf
          ((ro_checked_staged_transcript_program A)
            adversary_initial_state)"
    by (rule
      ro_checked_staged_transcript_program_with_first_root_projection_outcome_all_rounds[
        OF outcome])
  have prefix_clean: "\<not> hash_map_output_collision prefix_state"
  proof
    assume collision: "hash_map_output_collision prefix_state"
    have "hash_map_output_collision attacker_state"
      by (rule hash_map_output_collision_mono[OF collision prefix_ext])
    then show False using clean by contradiction
  qed
  have no_trace_merkle':
      "\<not> hash_map_new_output_hit
        (merkle_prefix_path_targets {staged_trace_root data} prefix_state)
        prefix_state attacker_state"
    using no_trace_merkle prefix_clean zero_fields
    unfolding ro_zero_round_first_root_prefix_merkle_targets_def
    by simp
  let ?final = "channel_for_hash_map (HashMap attacker_state)"
  have final_map: "HashMap ?final = HashMap attacker_state"
    unfolding channel_for_hash_map_def by simp
  have table_eq:
      "conceptual_table ?final (staged_trace_root data) (scale * clength) =
       conceptual_table prefix_state (staged_trace_root data)
         (scale * clength)"
    by (rule conceptual_table_cong_extension_no_target[
      OF final_map prefix_ext no_trace_merkle'])
  have trace_table_eq:
      "alpha_pivot_trace_table (HashMap attacker_state)
          (staged_trace_root data) (staged_trace_fri_roots data) =
       ro_actual_query_zero_round_trace_table data prefix_state"
    unfolding ro_actual_query_zero_round_trace_table_def
    using zero_fields table_eq
    by (simp add: alpha_pivot_trace_table_empty)
  let ?table = "alpha_pivot_trace_table (HashMap attacker_state)
    (staged_trace_root data) (staged_trace_fri_roots data)"
  have bad:
      "staged_alphas data \<in>
        composition_trace_bad_alpha_space
          (alpha_pivot_trace_table (HashMap attacker_state)
            (staged_trace_root data) (staged_trace_fri_roots data))"
    using as_bad trace_table_eq by simp
  from ro_checked_staged_bad_alpha_pivot_certificate[OF wf controlled original_out bad]
  obtain alpha_start alpha_prefix pivot_state z where cert:
    "length (staged_trace_fri_roots data) = ceil_log clength"
    "ro_absorb_lookup_chain (channel_for_hash_map (HashMap attacker_state))
      (PState adversary_initial_state)
      ([staged_trace_root data] @ staged_trace_fri_roots data @ [staged_trace_final data]) alpha_start"
    "ro_alpha_lookup_prefix (HashMap attacker_state) (PAlphaCounter adversary_initial_state)
      alpha_start alpha_prefix pivot_state"
    "length alpha_prefix = composition_alpha_pivot (low_degree_trace_witness ?table)"
    "fmlookup (HashMap attacker_state)
      (AlphaChallenge (PAlphaCounter adversary_initial_state + length alpha_prefix) pivot_state) = Some z"
    "z \<in> composition_trace_bad_alpha_pivot_values ?table alpha_prefix" .
  have final_map: "HashMap (channel_for_hash_map (HashMap attacker_state)) = HashMap attacker_state"
    by (simp add: channel_for_hash_map_def)
  have clean_final: "\<not> hash_map_output_collision (channel_for_hash_map (HashMap attacker_state))"
    using clean final_map unfolding hash_map_output_collision_def by simp
  have no_initial_final: "PState adversary_initial_state \<notin>
      hash_map_output_values (channel_for_hash_map (HashMap attacker_state))"
    using no_initial final_map unfolding hash_map_output_values_def by simp
  have relation: "alpha_pivot_absorbed_query_relation (HashMap attacker_state)
      (AlphaChallenge (PAlphaCounter adversary_initial_state + length alpha_prefix) pivot_state) z"
    unfolding alpha_pivot_absorbed_query_relation_def Let_def
    by (rule conjI[OF clean_final], rule conjI[OF no_initial_final],
        rule exI[of _ "staged_trace_root data"], rule exI[of _ "staged_trace_fri_roots data"],
        rule exI[of _ "staged_trace_final data"], rule exI[of _ alpha_start],
        rule exI[of _ alpha_prefix], rule exI[of _ pivot_state])
      (use cert in simp_all)
  have map_bound: "card (fmdom' (HashMap attacker_state)) \<le>
      ro_checked_staged_transcript_hash_query_budget_for budgets"
    by (rule ro_checked_staged_transcript_program_with_first_root_map_domain_bound_all_rounds[
      OF wf controlled outcome clean])
  have bounded: "alpha_pivot_absorbed_query_relation_bounded
      (ro_checked_staged_transcript_hash_query_budget_for budgets) (HashMap attacker_state)
      (AlphaChallenge (PAlphaCounter adversary_initial_state + length alpha_prefix) pivot_state) z"
    using relation map_bound unfolding alpha_pivot_absorbed_query_relation_bounded_def by simp
  have initial: "HashMap adversary_initial_state = fmempty" by (simp add: adversary_initial_state_def)
  show ?thesis
    unfolding hash_relation_transition_fmap initial fmap_relation_transition_empty fmap_relation_active_def
    using cert(5) bounded by blast
qed

definition ro_checked_staged_zero_round_alpha_pivot_side_event
where
  "ro_checked_staged_zero_round_alpha_pivot_side_event budgets out \<longleftrightarrow>
    final_hash_collision_event out \<or>
    hash_new_output_hit_event {PState adversary_initial_state}
      adversary_initial_state out \<or>
    ro_checked_staged_zero_round_prefix_merkle_target_hit out \<or>
    hash_state_relation_transition_event
      (alpha_pivot_absorbed_query_relation_bounded
        (ro_checked_staged_transcript_hash_query_budget_for budgets))
      (HashMap adversary_initial_state) out"

definition ro_checked_staged_zero_round_alpha_pivot_error
where
  "ro_checked_staged_zero_round_alpha_pivot_error budgets =
    (let q = ro_checked_staged_transcript_hash_query_budget_for budgets
     in hash_collision_budget_value 0 q +
       real q / real size +
       ro_checked_staged_zero_round_prefix_merkle_target_error budgets +
       real (q * (1 + (6 * q + 2))) / real size)"

lemma ro_checked_staged_zero_round_all_queries_consistent_some_imp_alpha_pivot_side_event:
  assumes false_statement: "\<not> exists_valid_trace"
    and zero: "ceil_log clength = 0"
    and wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
    and outcome:
      "Some ((((prefix, prefix_state), data, query_start, raws, query_states),
          attacker_state)) \<in>
        set_pmf
          ((ro_checked_staged_transcript_program_with_first_root_and_query_witnesses
              A)
            adversary_initial_state)"
    and all_consistent:
      "ro_checked_staged_zero_round_trace_composition_all_queries_consistent
        (Some ((((prefix, prefix_state), data, query_start, raws, query_states),
          attacker_state)))"
  shows
    "ro_checked_staged_zero_round_alpha_pivot_side_event budgets
      (Some ((((prefix, prefix_state), data, query_start, raws, query_states),
        attacker_state)))"
proof -
  note original = ro_checked_staged_transcript_program_with_first_root_projection_outcome_all_rounds[OF outcome]
  have bad: "staged_alphas data \<in> composition_trace_bad_alpha_space (ro_actual_query_zero_round_trace_table data prefix_state)"
    by (rule low_degree_all_queries_consistent_imp_composition_trace_bad_alpha_space[OF false_statement])
      (use ro_checked_staged_transcript_program_outcome_shape[OF original] all_consistent
        in \<open>auto simp: ro_checked_staged_zero_round_trace_composition_all_queries_consistent_def\<close>)
  have initial_hit:
      "PState adversary_initial_state \<in> hash_map_output_values attacker_state \<Longrightarrow>
       hash_map_new_output_hit {PState adversary_initial_state} adversary_initial_state attacker_state"
    unfolding hash_map_output_values_def hash_map_new_output_hit_def by auto
  note activate = zero_round_trace_composition_bad_alpha_imp_alpha_pivot_relation_transition[OF zero wf controlled outcome _ _ _ bad]
  show ?thesis using initial_hit activate
    unfolding ro_checked_staged_zero_round_alpha_pivot_side_event_def final_hash_collision_event_def
      hash_new_output_hit_event_def ro_checked_staged_zero_round_prefix_merkle_target_hit_def hash_state_relation_transition_event_def
    by auto
qed

lemma ro_checked_staged_zero_round_all_queries_consistent_imp_alpha_pivot_side_event:
  assumes false_statement: "\<not> exists_valid_trace"
    and zero: "ceil_log clength = 0"
    and wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
    and support:
      "out \<in>
        set_pmf
          ((ro_checked_staged_transcript_program_with_first_root_and_query_witnesses
              A)
            adversary_initial_state)"
    and all_consistent:
      "ro_checked_staged_zero_round_trace_composition_all_queries_consistent out"
  shows
    "ro_checked_staged_zero_round_alpha_pivot_side_event budgets out"
proof (cases out)
  case None
  then show ?thesis using all_consistent
    unfolding ro_checked_staged_zero_round_trace_composition_all_queries_consistent_def by simp
next
  case (Some packed)
  obtain prefix prefix_state data query_start raws query_states attacker_state where
    packed: "packed = (((prefix, prefix_state), data, query_start, raws, query_states), attacker_state)"
    by (cases packed) (auto split: prod.splits)
  show ?thesis
    unfolding Some packed
    by (rule ro_checked_staged_zero_round_all_queries_consistent_some_imp_alpha_pivot_side_event[
          OF false_statement zero wf controlled])
      (use support all_consistent in \<open>simp only: Some packed\<close>)+
qed

lemma wp_ro_checked_staged_zero_round_all_queries_consistent_bound:
  assumes false_statement: "\<not> exists_valid_trace"
    and zero: "ceil_log clength = 0"
    and wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
  shows
    "wp_event
      (ro_checked_staged_transcript_program_with_first_root_and_query_witnesses
        A)
      ro_checked_staged_zero_round_trace_composition_all_queries_consistent
      adversary_initial_state
    \<le> ro_checked_staged_zero_round_alpha_pivot_error budgets"
proof -
  let ?M = "ro_checked_staged_transcript_program_with_first_root_and_query_witnesses A"
  let ?q = "ro_checked_staged_transcript_hash_query_budget_for budgets"
  let ?ledger =
    "[(final_hash_collision_event, hash_collision_budget_value 0 ?q),
      (hash_new_output_hit_event {PState adversary_initial_state} adversary_initial_state,
        real ?q / real size),
      (ro_checked_staged_zero_round_prefix_merkle_target_hit, ro_checked_staged_zero_round_prefix_merkle_target_error budgets),
      (hash_state_relation_transition_event (alpha_pivot_absorbed_query_relation_bounded ?q)
        (HashMap adversary_initial_state), real (?q * (1 + (6 * ?q + 2))) / real size)]"
  have cover: "\<And>out. out \<in> set_pmf (?M adversary_initial_state) \<Longrightarrow>
      ro_checked_staged_zero_round_trace_composition_all_queries_consistent out \<Longrightarrow> \<exists>(E,c) \<in> set ?ledger. E out"
    using ro_checked_staged_zero_round_all_queries_consistent_imp_alpha_pivot_side_event[OF false_statement zero wf controlled]
    unfolding ro_checked_staged_zero_round_alpha_pivot_side_event_def by auto
  have bounds: "\<And>E c. (E,c) \<in> set ?ledger \<Longrightarrow>
      wp_event ?M E adversary_initial_state \<le> c"
    using wp_ro_checked_staged_transcript_program_with_first_root_collision_bound_all_rounds[OF wf controlled]
      wp_ro_checked_staged_transcript_program_with_first_root_initial_target_bound_all_rounds[OF wf controlled]
      wp_ro_checked_staged_zero_round_prefix_merkle_target_hit_bound[OF zero wf controlled]
      wp_ro_checked_staged_transcript_program_with_first_root_and_query_witnesses_alpha_pivot_bounded_relation_all_rounds[OF wf controlled]
    by auto
  show ?thesis using native_event_ledger_bound[OF cover bounds]
    by (simp add: ro_checked_staged_zero_round_alpha_pivot_error_def Let_def add.assoc)
qed

lemma wp_ro_absorb_checked_staged_security_zero_round_trace_composition_all_queries_consistent_le:
  "wp_event
      (ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses
        A)
      ro_absorb_checked_staged_security_zero_round_trace_composition_all_queries_consistent
      s
    \<le>
    wp_event
      (ro_checked_staged_transcript_program_with_first_root_and_query_witnesses
        A)
      ro_checked_staged_zero_round_trace_composition_all_queries_consistent
      s"
  unfolding
    ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses_def
  by (rule wp_event_bind_bound_by_head_event[where P="ro_checked_staged_zero_round_trace_composition_all_queries_consistent"])
    (auto simp: wpsimps
      ro_absorb_checked_staged_security_zero_round_trace_composition_all_queries_consistent_def
      ro_checked_staged_zero_round_trace_composition_all_queries_consistent_def
      elim!: set_pmf_bindE split: option.splits prod.splits)

lemma wp_ro_absorb_checked_staged_security_zero_round_trace_composition_all_queries_consistent_bound:
  assumes false_statement: "\<not> exists_valid_trace"
    and zero: "ceil_log clength = 0"
    and wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
  shows
    "wp_event
      (ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses
        A)
      ro_absorb_checked_staged_security_zero_round_trace_composition_all_queries_consistent
      adversary_initial_state
    \<le> ro_checked_staged_zero_round_alpha_pivot_error budgets"
  by (rule order_trans[
    OF
      wp_ro_absorb_checked_staged_security_zero_round_trace_composition_all_queries_consistent_le
      wp_ro_checked_staged_zero_round_all_queries_consistent_bound[
        OF false_statement zero wf controlled]])

end

end
