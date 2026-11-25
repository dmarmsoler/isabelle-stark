(*  Title:      Soundness_FRI_RO_Actual_Query_Zero_Round_State_Relation.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_RO_Actual_Query_Zero_Round_State_Relation
  imports
  "Stark.Soundness_FRI_RO_Actual_Query_Trace_Composition_State_Relation" "Stark.Soundness_FRI_First_Root_RO_Adaptive_Query_Budget" "Stark.Soundness_FRI_RO_Actual_Query_Zero_Round_Query_Classification"
begin

context soundness
begin

definition ro_zero_round_header_bad_query_lists
where
  "ro_zero_round_header_bad_query_lists M fr trace_final =
    (let table =
      conceptual_table (channel_for_hash_map M) fr (scale * clength)
     in if \<not> trace_table_low_degree table
        then query_index_lists_over
          (fri_final_value_agreement_set table trace_final)
        else {})"

lemma ro_zero_round_header_bad_query_lists_query_index_update[simp]:
  "ro_zero_round_header_bad_query_lists
      (fmupd (QueryIndexChallenge c st) y M) fr trace_final =
    ro_zero_round_header_bad_query_lists M fr trace_final"
  unfolding ro_zero_round_header_bad_query_lists_def
  by simp

lemma ro_zero_round_header_bad_query_lists_position_card_bound:
  assumes zero: "ceil_log clength = 0"
    and i_bound: "i < rounds"
  shows
    "card
      (query_index_raw_list_position_values
        (ro_zero_round_header_bad_query_lists M fr trace_final) i)
      \<le> query_raw_preimage_card_envelope
          (query_sample_space_size - 1)"
proof -
  let ?data =
    "ro_trace_composition_header_data fr [] trace_final []
      0 [] 0"
  have family_eq:
    "ro_zero_round_header_bad_query_lists M fr trace_final =
      ro_actual_query_zero_round_bad_query_lists
        (fr, [], fr) (channel_for_hash_map M) ?data
        (channel_for_hash_map M)"
    unfolding ro_zero_round_header_bad_query_lists_def
      ro_actual_query_zero_round_bad_query_lists_def
      ro_actual_query_zero_round_trace_query_lists_def
      ro_actual_query_zero_round_trace_indices_def
      ro_actual_query_zero_round_trace_table_def
      ro_trace_composition_header_data_def Let_def
    by simp
  have bound:
      "card
        (query_index_raw_list_position_values
          (ro_actual_query_zero_round_bad_query_lists
            (fr, [], fr) (channel_for_hash_map M) ?data
            (channel_for_hash_map M)) i)
        \<le> query_raw_preimage_card_envelope
            (query_sample_space_size - 1)"
    by (rule
      ro_actual_query_zero_round_bad_query_lists_position_card_bound[
        OF zero i_bound])
  show ?thesis
    by (subst family_eq) (rule bound)
qed

definition zero_round_absorbed_query_relation
  :: "(('f protocol_hash_input, 'f) fmap \<Rightarrow>
      'f protocol_hash_input \<Rightarrow> 'f \<Rightarrow> bool)"
where
  "zero_round_absorbed_query_relation M x y \<longleftrightarrow>
    (let s = channel_for_hash_map M in
      \<not> hash_map_output_collision s \<and>
      PState adversary_initial_state \<notin> hash_map_output_values s \<and>
      (\<exists>fr trace_final as dg composition_roots composition_final
          query_chunks raws query_start final j.
        ceil_log clength = 0 \<and>
        length as = length spec \<and>
        length composition_roots = ceil_log (to_nat dg + 1) \<and>
        ro_absorb_lookup_chain s (PState adversary_initial_state)
          (verifier_header_messages fr [] trace_final as dg
            composition_roots composition_final)
          query_start \<and>
        ro_absorb_lookup_chain s query_start
          (List.concat (take j query_chunks)) final \<and>
        length raws = rounds \<and>
        map (\<lambda>raw. index (to_nat raw)) raws \<in>
          ro_zero_round_header_bad_query_lists M fr trace_final \<and>
        j < rounds \<and>
        x = QueryIndexChallenge j final \<and>
        y = raws ! j))"


lemma zero_round_absorbed_query_relation_direct_fiber_card_bound:
  "card {y.
      hash_state_relation_direct_activation
        zero_round_absorbed_query_relation M x y}
    \<le> query_raw_preimage_card_envelope
        (query_sample_space_size - 1)"
apply (rule verifier_header_certificate_fiber_bound[
      where M=M and key=x
      and header_ok="\<lambda>fr trs tf as dg crs cf. ceil_log clength = 0"
      and B="\<lambda>M fr trs tf as dg crs cf j. query_index_raw_list_position_values (ro_zero_round_header_bad_query_lists M fr tf) j"])
  subgoal
    unfolding hash_state_relation_direct_activation_def hash_state_relation_active_def
      zero_round_absorbed_query_relation_def Let_def
      query_index_raw_list_position_values_def query_index_raw_list_preimage_def
    by (fastforce intro: ro_absorb_lookup_chain_append)
  subgoal by simp
  subgoal by (rule ro_zero_round_header_bad_query_lists_position_card_bound)
  done

lemma zero_round_absorbed_query_relation_fresh_update_pullback:
  assumes fresh: "fmlookup M x = None"
    and key_neq: "k \<noteq> x"
    and active_lookup: "fmlookup (fmupd x y M) k = Some z"
    and rel:
      "zero_round_absorbed_query_relation (fmupd x y M) k z"
    and no_target: "y \<notin> first_root_relation_drift_targets M x"
  shows "zero_round_absorbed_query_relation M k z"
proof -
  have stable: "ro_zero_round_header_bad_query_lists (fmupd x y M) fr tf =
      ro_zero_round_header_bad_query_lists M fr tf"
    if messages: "set (verifier_header_messages fr trs tf as dg crs cf) \<subseteq>
      transcript_absorb_message_values M" for fr trs tf as dg crs cf
  proof -
    have root: "fr \<in> transcript_absorb_message_values M"
      using messages by (simp add: verifier_header_messages_def)
    have table: "conceptual_table (channel_for_hash_map (fmupd x y M)) fr (scale * clength) =
        conceptual_table (channel_for_hash_map M) fr (scale * clength)"
      by (rule conceptual_table_fresh_update[OF fresh root no_target])
    show ?thesis by (simp add: ro_zero_round_header_bad_query_lists_def Let_def table)
  qed
  show ?thesis
    using verifier_header_query_certificate_pullback[
      where Q="\<lambda>T fr trs tf as dg crs cf. ro_zero_round_header_bad_query_lists T fr tf"
        and header_ok="\<lambda>fr trs tf as dg crs cf. trs = []",
      OF fresh key_neq active_lookup no_target stable] rel
    unfolding zero_round_absorbed_query_relation_def Let_def
    by auto
qed

lemma zero_round_absorbed_query_relation_drift_fiber_card_bound:
  assumes fresh: "fmlookup M x = None"
  shows
    "card {y.
      hash_state_relation_drift_activation
        zero_round_absorbed_query_relation M x y}
      \<le> 5 * card (fmdom' M) + 2"
  unfolding hash_relation_drift_fmap
  by (rule fmap_drift_card_from_pullback[
      OF finite_first_root_relation_drift_targets card_first_root_relation_drift_targets_le])
    (rule zero_round_absorbed_query_relation_fresh_update_pullback[OF fresh])

definition zero_round_absorbed_query_relation_bounded
  :: "nat \<Rightarrow>
      (('f protocol_hash_input, 'f) fmap \<Rightarrow>
        'f protocol_hash_input \<Rightarrow> 'f \<Rightarrow> bool)"
where
  "zero_round_absorbed_query_relation_bounded L M x y \<longleftrightarrow>
    card (fmdom' M) \<le> L \<and>
    zero_round_absorbed_query_relation M x y"

lemma zero_round_bounded_transition_fiber_card_bound:
  assumes fresh: "fmlookup M x = None"
  shows
    "card {y.
      hash_state_relation_transition
        (zero_round_absorbed_query_relation_bounded L)
        M (fmupd x y M)}
      \<le>
      query_raw_preimage_card_envelope
          (query_sample_space_size - 1) +
        (5 * L + 2)"

proof -
  have eq: "zero_round_absorbed_query_relation_bounded L = fmap_guarded_relation (\<lambda>M. card (fmdom' M) \<le> L) zero_round_absorbed_query_relation"
    by (rule ext)+ (simp add: zero_round_absorbed_query_relation_bounded_def fmap_guarded_relation_def)
  have native: "card {v\<in>UNIV. fmap_relation_transition
      (fmap_guarded_relation (\<lambda>M. card (fmdom' M) \<le> L) zero_round_absorbed_query_relation) M (fmupd x v M)}
      \<le> query_raw_preimage_card_envelope (query_sample_space_size - 1) + (5*L+2)"
  proof (rule fmap_guarded_update_card)
    show "finite (UNIV::'f set)" by simp
  next
    show "\<And>v. card (fmdom' (fmupd x v M)) \<le> L \<Longrightarrow> card (fmdom' M) \<le> L"
      by (rule fmap_domain_cap_update)
    show "card (fmdom' M) \<le> L \<Longrightarrow> card {v\<in>UNIV. fmap_relation_direct zero_round_absorbed_query_relation M x v} \<le> query_raw_preimage_card_envelope (query_sample_space_size - 1)"
      using zero_round_absorbed_query_relation_direct_fiber_card_bound[of M x]
      by (simp add: hash_relation_direct_fmap)
    assume cap: "card (fmdom' M) \<le> L"
    have raw: "card {v. fmap_relation_drift zero_round_absorbed_query_relation M x v} \<le> 5*card (fmdom' M)+2"
      using zero_round_absorbed_query_relation_drift_fiber_card_bound[OF fresh]
      by (simp add: hash_relation_drift_fmap)
    show "card {v\<in>UNIV. fmap_relation_drift zero_round_absorbed_query_relation M x v} \<le> 5*L+2"
      using raw cap by (simp; linarith)
  qed
  show ?thesis using native by (simp add: hash_relation_transition_fmap eq)
qed

lemma wp_ro_checked_staged_transcript_zero_round_bounded_relation:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
  defines
    "q \<equiv> ro_checked_staged_transcript_hash_query_budget_for budgets"
  shows
    "wp_event
        (ro_checked_staged_transcript_program_with_first_root_and_query_witnesses
          A)
        (hash_state_relation_transition_event
          (zero_round_absorbed_query_relation_bounded q)
          (HashMap adversary_initial_state))
        adversary_initial_state
      \<le>
      real
        (q *
          (query_raw_preimage_card_envelope
              (query_sample_space_size - 1) +
            (5 * q + 2))) /
        real size"
unfolding q_def
  by (rule wp_ro_checked_staged_transcript_program_with_first_root_and_query_witnesses_adaptive_relation_bound_all_rounds[
        OF wf controlled])
    (rule zero_round_bounded_transition_fiber_card_bound)

lemma ro_checked_staged_transcript_zero_round_header_query_prefix_chain:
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
    and j_bound: "j < rounds"
  shows
    "\<exists>fr.
      prefix = (fr, [], fr) \<and>
      staged_trace_root data = fr \<and>
      staged_trace_fri_roots data = [] \<and>
      ro_absorb_lookup_chain attacker_state
        (PState adversary_initial_state)
        (verifier_header_messages
          (staged_trace_root data)
          (staged_trace_fri_roots data)
          (staged_trace_final data)
          (staged_alphas data)
          (staged_degree data)
          (staged_composition_fri_roots data)
          (staged_composition_final data))
        (PState query_start) \<and>
      ro_absorb_lookup_chain attacker_state
        (PState query_start)
        (List.concat (take j (staged_query_chunks data)))
        (PState (query_states ! j))"
proof -
  from ro_checked_staged_transcript_program_with_first_root_outcomeE[
      OF outcome]
  obtain head_data query_chunks prefix_final where
    prefix_out:
      "Some ((prefix, prefix_state), prefix_final) \<in>
        set_pmf
          ((ro_staged_first_trace_fri_root_prefix_program A)
            adversary_initial_state)"
    and after_out:
      "Some (head_data, query_start) \<in>
        set_pmf
          ((ro_checked_staged_after_first_trace_fri_root_prefix_program
              A prefix)
            prefix_final)"
    and query_out:
      "Some ((raws, query_states, query_chunks), attacker_state) \<in>
        set_pmf
          ((ro_checked_staged_query_program_with_witnesses A
              (staged_trace_fri_roots head_data)
              (staged_composition_fri_roots head_data)
              query_start 0 rounds)
            query_start)"
    and data_eq:
      "data = head_data\<lparr>staged_query_chunks := query_chunks\<rparr>"
    by blast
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
  have original_out:
    "Some (data, attacker_state) \<in>
      set_pmf
        ((ro_checked_staged_transcript_program A)
          adversary_initial_state)"
    by (rule
      ro_checked_staged_transcript_program_with_first_root_projection_outcome_all_rounds[
        OF outcome])
  have full_chain:
    "ro_absorb_lookup_chain attacker_state
      (PState adversary_initial_state)
      (staged_proof_transcript data) (PState attacker_state)"
    using ro_checked_staged_transcript_program_absorb_lookup_chain[
      OF wf controlled original_out]
    by blast
  let ?header =
    "verifier_header_messages
      (staged_trace_root data)
      (staged_trace_fri_roots data)
      (staged_trace_final data)
      (staged_alphas data)
      (staged_degree data)
      (staged_composition_fri_roots data)
      (staged_composition_final data)"
  have transcript_eq:
    "staged_proof_transcript data =
      ?header @ List.concat (staged_query_chunks data)"
    unfolding staged_proof_transcript_def by simp
  from ro_absorb_lookup_chain_append_split[
      OF full_chain[unfolded transcript_eq]]
  obtain header_end where
    header_chain:
      "ro_absorb_lookup_chain attacker_state
        (PState adversary_initial_state) ?header header_end"
    and query_tail:
      "ro_absorb_lookup_chain attacker_state header_end
        (List.concat (staged_query_chunks data))
        (PState attacker_state)"
    by blast
  have query_bound:
    "0 + rounds \<le> length (query_opening_budgets budgets)"
    using wf unfolding staged_budget_wellformed_def by simp
  have query_full:
    "ro_absorb_lookup_chain attacker_state
      (PState query_start)
      (List.concat (staged_query_chunks data))
      (PState attacker_state)"
    using
      ro_checked_staged_query_program_with_witnesses_absorb_lookup_chain[
        OF controlled query_bound query_out]
      data_eq
    by simp
  have header_end_eq: "header_end = PState query_start"
    by (rule ro_absorb_lookup_chain_start_functional_if_clean[
      OF clean query_tail query_full])
  have header_chain':
    "ro_absorb_lookup_chain attacker_state
      (PState adversary_initial_state) ?header (PState query_start)"
    using header_chain header_end_eq by simp
  have query_prefix:
    "ro_absorb_lookup_chain attacker_state
      (PState query_start)
      (List.concat (take j (staged_query_chunks data)))
      (PState (query_states ! j))"
    using ro_checked_staged_query_program_with_witnesses_prefix_chain[
      OF controlled query_bound query_out j_bound]
      data_eq
    by simp
  show ?thesis
    by (intro exI[of _ fr])
      (use zero_fields header_chain' query_prefix in simp)
qed

lemma zero_round_absorbed_query_relation_bounded_activeI:
  assumes map_bound: "card (fmdom' (HashMap attacker_state)) \<le> L"
    and clean: "\<not> hash_map_output_collision attacker_state"
    and no_initial:
      "PState adversary_initial_state \<notin>
        hash_map_output_values attacker_state"
    and prefix_ext: "prefix_state \<le> attacker_state"
    and query_start_ext: "query_start \<le> attacker_state"
    and prefix_eq:
      "prefix =
        (staged_trace_root data, [], staged_trace_root data)"
    and no_trace_merkle:
      "\<not> hash_map_new_output_hit
        (ro_actual_query_zero_round_trace_merkle_targets data prefix_state)
        prefix_state attacker_state"
    and header_chain:
      "ro_absorb_lookup_chain attacker_state
        (PState adversary_initial_state)
        (verifier_header_messages
          (staged_trace_root data) []
          (staged_trace_final data)
          (staged_alphas data)
          (staged_degree data)
          (staged_composition_fri_roots data)
          (staged_composition_final data))
        (PState query_start)"
    and query_chain:
      "ro_absorb_lookup_chain attacker_state
        (PState query_start)
        (List.concat (take j (staged_query_chunks data)))
        (PState (query_states ! j))"
    and zero: "ceil_log clength = 0"
    and alpha_len: "length (staged_alphas data) = length spec"
    and composition_len:
      "length (staged_composition_fri_roots data) =
        ceil_log (to_nat (staged_degree data) + 1)"
    and raws_len: "length raws = rounds"
    and raws_in:
      "map (\<lambda>raw. index (to_nat raw)) raws \<in>
        ro_actual_query_zero_round_bad_query_lists
          prefix prefix_state (ro_query_head_data data) query_start"
    and j_bound: "j < rounds"
    and lookup:
      "fmlookup (HashMap attacker_state)
        (QueryIndexChallenge j (PState (query_states ! j))) =
        Some (raws ! j)"
  shows
    "hash_state_relation_active
      (zero_round_absorbed_query_relation_bounded L)
      (HashMap attacker_state)
      (QueryIndexChallenge j (PState (query_states ! j)))
      (raws ! j)"
proof -
  let ?final = "channel_for_hash_map (HashMap attacker_state)"
  have final_map: "HashMap ?final = HashMap attacker_state"
    unfolding channel_for_hash_map_def by simp
  have prefix_clean: "\<not> hash_map_output_collision prefix_state"
  proof
    assume collision: "hash_map_output_collision prefix_state"
    have "hash_map_output_collision attacker_state"
      by (rule hash_map_output_collision_mono[OF collision prefix_ext])
    then show False using clean by contradiction
  qed
  have no_trace:
    "\<not> hash_map_new_output_hit
      (merkle_prefix_path_targets {staged_trace_root data} prefix_state)
      prefix_state attacker_state"
    using no_trace_merkle
    unfolding ro_actual_query_zero_round_trace_merkle_targets_def
    by simp
  have table_eq:
    "conceptual_table ?final (staged_trace_root data)
        (scale * clength) =
      conceptual_table prefix_state (staged_trace_root data)
        (scale * clength)"
    by (rule conceptual_table_cong_extension_no_target[
      OF final_map prefix_ext no_trace])
  have query_lists_eq:
    "ro_zero_round_header_bad_query_lists
        (HashMap attacker_state)
        (staged_trace_root data) (staged_trace_final data) =
      ro_actual_query_zero_round_bad_query_lists
        prefix prefix_state (ro_query_head_data data) query_start"
    unfolding ro_zero_round_header_bad_query_lists_def
      ro_actual_query_zero_round_bad_query_lists_def
      ro_actual_query_zero_round_trace_query_lists_def
      ro_actual_query_zero_round_trace_indices_def
      ro_actual_query_zero_round_trace_table_def
      ro_query_head_data_def Let_def
    using table_eq
    by simp
  have raws_in_final:
    "map (\<lambda>raw. index (to_nat raw)) raws \<in>
      ro_zero_round_header_bad_query_lists
        (HashMap attacker_state)
        (staged_trace_root data) (staged_trace_final data)"
    using raws_in query_lists_eq by simp
  have header_chain_final:
    "ro_absorb_lookup_chain ?final
      (PState adversary_initial_state)
      (verifier_header_messages
        (staged_trace_root data) []
        (staged_trace_final data)
        (staged_alphas data)
        (staged_degree data)
        (staged_composition_fri_roots data)
        (staged_composition_final data))
      (PState query_start)"
    by (subst ro_absorb_lookup_chain_cong_hash_map[OF final_map])
      (rule header_chain)
  have query_chain_final:
    "ro_absorb_lookup_chain ?final
      (PState query_start)
      (List.concat (take j (staged_query_chunks data)))
      (PState (query_states ! j))"
    by (subst ro_absorb_lookup_chain_cong_hash_map[OF final_map])
      (rule query_chain)
  have clean_final: "\<not> hash_map_output_collision ?final"
    using clean final_map
    unfolding hash_map_output_collision_def by simp
  have no_initial_final:
    "PState adversary_initial_state \<notin> hash_map_output_values ?final"
    using no_initial final_map
    unfolding hash_map_output_values_def by simp
  have relation:
    "zero_round_absorbed_query_relation
      (HashMap attacker_state)
      (QueryIndexChallenge j (PState (query_states ! j)))
      (raws ! j)"
    unfolding zero_round_absorbed_query_relation_def Let_def
    using clean_final no_initial_final zero alpha_len composition_len
      header_chain_final query_chain_final raws_len raws_in_final j_bound
    by blast
  have bounded_relation:
    "zero_round_absorbed_query_relation_bounded L
      (HashMap attacker_state)
      (QueryIndexChallenge j (PState (query_states ! j)))
      (raws ! j)"
    unfolding zero_round_absorbed_query_relation_bounded_def
    using map_bound relation by simp
  show ?thesis
    unfolding hash_state_relation_active_def
    using lookup bounded_relation by simp
qed

end

end
