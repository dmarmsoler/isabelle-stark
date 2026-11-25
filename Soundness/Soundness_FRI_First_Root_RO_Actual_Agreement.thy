(*  Title:      Soundness_FRI_First_Root_RO_Actual_Agreement.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_First_Root_RO_Actual_Agreement
  imports
  "Stark.Staged_Security_Experiment_RO_Query_Rounds_Replay" "Stark.Staged_Security_Experiment_RO_Query_List_Actual_Product" "Stark.Soundness_FRI_First_Root_RO_Authenticated_Openings"
begin

context soundness
begin



lemma ro_checked_staged_query_program_with_witnesses_Suc_verifier_syncE:
  fixes builder sent verifier_state verifier_final :: "'f protocol_channel"
    and rest :: "'f list"
  assumes controlled: "staged_adversary_controlled budgets A"
    and bound: "i + Suc n \<le> length (query_opening_budgets budgets)"
    and builder_out:
      "Some ((raws, query_states, chunks), sent) \<in> set_pmf
        ((ro_checked_staged_query_program_with_witnesses A trace_roots
          composition_roots builder i (Suc n)) builder)"
    and sent_ext: "sent \<le> verifier_state"
    and state_eq: "PState verifier_state = PState builder"
    and counter_eq: "PQueryCounter verifier_state = PQueryCounter builder"
    and transcript_prefix: "PTranscript verifier_state = List.concat chunks @ rest"
    and trace_roots_eq: "trace_roots = map snd f_fl"
    and composition_roots_eq: "composition_roots = map snd fl"
    and verifier_out:
      "Some (results, verifier_final) \<in> set_pmf
        ((ntimes (ro_verifier_query_round_program fr f_fl f_final as fl final)
          (Suc n)) verifier_state)"
  obtains witness_raw witness_chunk raws_tail query_states_tail chunks_tail
      ws3 verifier_mid results_tail where
    "Some ((raws_tail, query_states_tail, chunks_tail), sent) \<in> set_pmf
        ((ro_checked_staged_query_program_with_witnesses A trace_roots
          composition_roots ws3 (Suc i) n) ws3)"
    "Some ((), verifier_mid) \<in> set_pmf
        ((ro_verifier_query_round_program fr f_fl f_final as fl final) verifier_state)"
    "Some (results_tail, verifier_final) \<in> set_pmf
        ((ntimes (ro_verifier_query_round_program fr f_fl f_final as fl final) n) verifier_mid)"
    "raws = witness_raw # raws_tail"
    "query_states = builder # query_states_tail"
    "chunks = witness_chunk # chunks_tail"
    "Suc i + n \<le> length (query_opening_budgets budgets)"
    "verifier_state \<le> verifier_mid"
    "sent \<le> verifier_mid"
    "PState verifier_mid = PState ws3"
    "PQueryCounter verifier_mid = PQueryCounter ws3"
    "PTranscript verifier_mid = List.concat chunks_tail @ rest"
    "fmlookup (HashMap verifier_mid)
        (QueryIndexChallenge (PQueryCounter builder) (PState builder)) = Some witness_raw"
    "PTranscript verifier_state = witness_chunk @ PTranscript verifier_mid"
proof -
  let ?round =
    "ro_verifier_query_round_program fr f_fl f_final as fl final"
  from builder_out
  obtain witness_raw witness_chunk raws_tail query_states_tail chunks_tail
      ws1 ws2 ws_assert ws3 where
    witness_challenge:
      "Some (witness_raw, ws1) \<in>
        set_pmf (receive_query_index_challenge builder)"
    and witness_stage:
      "Some (witness_chunk, ws2) \<in>
        set_pmf ((query_opening_stage A i witness_raw) ws1)"
    and witness_assert:
      "Some ((), ws_assert) \<in>
        set_pmf
          ((assert
              (verifier_query_round_chunk (index (to_nat witness_raw))
                trace_roots composition_roots witness_chunk))
            ws2)"
    and witness_record:
      "Some ((), ws3) \<in>
        set_pmf ((ro_record_staged_messages witness_chunk) ws_assert)"
    and witness_tail:
      "Some ((raws_tail, query_states_tail, chunks_tail), sent) \<in>
        set_pmf
          ((ro_checked_staged_query_program_with_witnesses A trace_roots
              composition_roots ws3 (Suc i) n)
            ws3)"
    and raws_eq: "raws = witness_raw # raws_tail"
    and query_states_eq: "query_states = builder # query_states_tail"
    and chunks_eq: "chunks = witness_chunk # chunks_tail"
    unfolding ro_checked_staged_query_program_with_witnesses.simps Let_def
    by (auto elim!: set_pmf_bindE split: prod.splits)
  have witness_assert_props:
    "ws_assert = ws2 \<and>
      verifier_query_round_chunk (index (to_nat witness_raw))
        trace_roots composition_roots witness_chunk"
    using witness_assert
    unfolding assert_def
    by (cases
        "verifier_query_round_chunk (index (to_nat witness_raw))
          trace_roots composition_roots witness_chunk")
      (simp_all add: throw_no_outcome)
  have ws_assert_eq: "ws_assert = ws2"
    using witness_assert_props by simp
  have witness_record':
    "Some ((), ws3) \<in>
      set_pmf ((ro_record_staged_messages witness_chunk) ws2)"
    using witness_record ws_assert_eq by simp

  from verifier_out
  obtain verifier_mid results_tail where
    verifier_head:
      "Some ((), verifier_mid) \<in>
        set_pmf (?round verifier_state)"
    and verifier_tail:
      "Some (results_tail, verifier_final) \<in>
        set_pmf ((ntimes ?round n) verifier_mid)"
    and results_eq: "results = () # results_tail"
    by (auto elim!: set_pmf_bindE)

  have i_bound: "i < length (query_opening_budgets budgets)"
    using bound by simp
  have tail_bound: "Suc i + n \<le> length (query_opening_budgets budgets)"
    using bound by simp
  have witness_stage_controlled:
    "controlled_ro_program (query_opening_budgets budgets ! i)
      (query_opening_stage A i witness_raw)"
    using controlled i_bound unfolding staged_adversary_controlled_def by blast
  have witness_tail_ext: "ws3 \<le> sent"
    using ro_checked_staged_query_program_with_witnesses_outcome[
      OF controlled tail_bound witness_tail] by simp
  note head = ro_recorded_query_head_evidence[
    OF witness_stage_controlled witness_challenge witness_stage
      witness_record' witness_tail_ext]
  have head_chain:
    "ro_absorb_lookup_chain sent (PState builder) witness_chunk (PState ws3)"
    and recorded:
      "fmlookup (HashMap sent)
        (QueryIndexChallenge (PQueryCounter builder) (PState builder)) = Some witness_raw"
    using head by auto
  have shape:
    "verifier_query_round_chunk (index (to_nat witness_raw))
      (map snd f_fl) (map snd fl) witness_chunk"
    using witness_assert_props trace_roots_eq composition_roots_eq by simp
  have prefix:
    "PTranscript verifier_state = witness_chunk @ (List.concat chunks_tail @ rest)"
    using transcript_prefix chunks_eq by simp
  note replay = ro_verifier_query_round_supplied_head_replay[
    OF head_chain recorded shape sent_ext state_eq counter_eq prefix verifier_head]
  have sent_mid: "sent \<le> verifier_mid"
    by (rule hash_ext_trans[OF sent_ext]) (use replay in auto)
  show thesis
    by (rule that[OF witness_tail verifier_head verifier_tail raws_eq query_states_eq
          chunks_eq tail_bound])
      (use replay head sent_mid prefix in auto)
qed

lemma ro_checked_staged_query_program_with_witnesses_verifier_round_evidence:
  fixes builder sent verifier_state verifier_final :: "'f protocol_channel"
    and rest :: "'f list"
  assumes controlled: "staged_adversary_controlled budgets A"
    and bound: "i + n \<le> length (query_opening_budgets budgets)"
    and builder_out:
      "Some ((raws, query_states, chunks), sent) \<in> set_pmf
        ((ro_checked_staged_query_program_with_witnesses A trace_roots
          composition_roots builder i n) builder)"
    and sent_ext: "sent \<le> verifier_state"
    and state_eq: "PState verifier_state = PState builder"
    and counter_eq: "PQueryCounter verifier_state = PQueryCounter builder"
    and transcript_prefix: "PTranscript verifier_state = List.concat chunks @ rest"
    and trace_roots_eq: "trace_roots = map snd f_fl"
    and composition_roots_eq: "composition_roots = map snd fl"
    and verifier_out:
      "Some (results, verifier_final) \<in> set_pmf
        ((ntimes (ro_verifier_query_round_program fr f_fl f_final as fl final)
          n) verifier_state)"
  shows
    "verifier_state \<le> verifier_final \<and>
     length raws = n \<and> length query_states = n \<and> length chunks = n \<and>
     (\<forall>j < n. \<exists>u v.
       Some ((), v) \<in> set_pmf
         ((ro_verifier_query_round_program fr f_fl f_final as fl final) u) \<and>
       fmlookup (HashMap v)
         (QueryIndexChallenge (PQueryCounter u) (PState u)) = Some (raws ! j) \<and>
       PTranscript u = chunks ! j @ PTranscript v \<and> v \<le> verifier_final)"
  using bound builder_out sent_ext state_eq counter_eq transcript_prefix verifier_out
proof (induction n arbitrary: i builder sent verifier_state verifier_final
    raws query_states chunks results)
  case 0
  then show ?case by (auto intro: hash_ext_refl)
next
  case (Suc n)
  let ?round = "ro_verifier_query_round_program fr f_fl f_final as fl final"
  from ro_checked_staged_query_program_with_witnesses_Suc_verifier_syncE[
      OF controlled Suc.prems(1-6) trace_roots_eq composition_roots_eq Suc.prems(7)]
  obtain witness_raw witness_chunk raws_tail query_states_tail chunks_tail
      ws3 verifier_mid results_tail where
    witness_tail:
      "Some ((raws_tail, query_states_tail, chunks_tail), sent) \<in> set_pmf
        ((ro_checked_staged_query_program_with_witnesses A trace_roots
          composition_roots ws3 (Suc i) n) ws3)"
    and verifier_head: "Some ((), verifier_mid) \<in> set_pmf (?round verifier_state)"
    and verifier_tail: "Some (results_tail, verifier_final) \<in> set_pmf ((ntimes ?round n) verifier_mid)"
    and raws_eq: "raws = witness_raw # raws_tail"
    and query_states_eq: "query_states = builder # query_states_tail"
    and chunks_eq: "chunks = witness_chunk # chunks_tail"
    and tail_bound: "Suc i + n \<le> length (query_opening_budgets budgets)"
    and verifier_step_ext: "verifier_state \<le> verifier_mid"
    and sent_mid: "sent \<le> verifier_mid"
    and tail_state_eq: "PState verifier_mid = PState ws3"
    and tail_counter_eq: "PQueryCounter verifier_mid = PQueryCounter ws3"
    and tail_transcript: "PTranscript verifier_mid = List.concat chunks_tail @ rest"
    and witness_lookup_mid:
      "fmlookup (HashMap verifier_mid)
        (QueryIndexChallenge (PQueryCounter builder) (PState builder)) = Some witness_raw"
    and head_transcript: "PTranscript verifier_state = witness_chunk @ PTranscript verifier_mid"
    .
  have tail_result:
    "verifier_mid \<le> verifier_final \<and>
     length raws_tail = n \<and> length query_states_tail = n \<and> length chunks_tail = n \<and>
     (\<forall>j < n. \<exists>u v.
       Some ((), v) \<in> set_pmf (?round u) \<and>
       fmlookup (HashMap v)
         (QueryIndexChallenge (PQueryCounter u) (PState u)) = Some (raws_tail ! j) \<and>
       PTranscript u = chunks_tail ! j @ PTranscript v \<and> v \<le> verifier_final)"
    by (rule Suc.IH[OF tail_bound witness_tail sent_mid tail_state_eq
          tail_counter_eq tail_transcript verifier_tail])
  have verifier_mid_final: "verifier_mid \<le> verifier_final"
    using tail_result by simp
  have head_lookup:
    "fmlookup (HashMap verifier_mid)
      (QueryIndexChallenge (PQueryCounter verifier_state) (PState verifier_state)) =
      Some witness_raw"
    using witness_lookup_mid Suc.prems(4) Suc.prems(5) by simp
  have all_rounds:
    "\<forall>j < Suc n. \<exists>u v.
       Some ((), v) \<in> set_pmf (?round u) \<and>
       fmlookup (HashMap v)
         (QueryIndexChallenge (PQueryCounter u) (PState u)) = Some (raws ! j) \<and>
       PTranscript u = chunks ! j @ PTranscript v \<and> v \<le> verifier_final"
  proof (intro allI impI)
    fix j assume j: "j < Suc n"
    show "\<exists>u v. Some ((), v) \<in> set_pmf (?round u) \<and>
       fmlookup (HashMap v)
         (QueryIndexChallenge (PQueryCounter u) (PState u)) = Some (raws ! j) \<and>
       PTranscript u = chunks ! j @ PTranscript v \<and> v \<le> verifier_final"
    proof (cases j)
      case 0
      show ?thesis
        by (intro exI[of _ verifier_state] exI[of _ verifier_mid])
          (use verifier_head head_lookup head_transcript verifier_mid_final
            raws_eq chunks_eq 0 in simp)
    next
      case (Suc k)
      have "\<exists>u v. Some ((), v) \<in> set_pmf (?round u) \<and>
          fmlookup (HashMap v)
            (QueryIndexChallenge (PQueryCounter u) (PState u)) = Some (raws_tail ! k) \<and>
          PTranscript u = chunks_tail ! k @ PTranscript v \<and> v \<le> verifier_final"
        using tail_result Suc j by auto
      then show ?thesis using raws_eq chunks_eq Suc by simp
    qed
  qed
  have ext: "verifier_state \<le> verifier_final"
    by (rule hash_ext_trans[OF verifier_step_ext verifier_mid_final])
  show ?case using ext tail_result all_rounds raws_eq query_states_eq chunks_eq by simp
qed

lemma ro_checked_staged_query_program_with_witnesses_verifier_authenticated_openings:
  fixes builder sent verifier_state verifier_final :: "'f protocol_channel"
    and rest :: "'f list"
  assumes controlled: "staged_adversary_controlled budgets A"
    and bound: "i + n \<le> length (query_opening_budgets budgets)"
    and builder_out:
      "Some ((raws, query_states, chunks), sent) \<in>
        set_pmf
          ((ro_checked_staged_query_program_with_witnesses A trace_roots
              composition_roots builder i n)
            builder)"
    and sent_ext: "sent \<le> verifier_state"
    and state_eq: "PState verifier_state = PState builder"
    and counter_eq: "PQueryCounter verifier_state = PQueryCounter builder"
    and transcript_prefix:
      "PTranscript verifier_state = List.concat chunks @ rest"
    and f_fl_eq: "f_fl = (b, rt) # f_fl_tail"
    and trace_roots_eq: "trace_roots = map snd f_fl"
    and composition_roots_eq: "composition_roots = map snd fl"
    and verifier_out:
      "Some (results, verifier_final) \<in>
        set_pmf
          ((ntimes
              (ro_verifier_query_round_program fr f_fl f_final as fl final)
              n)
            verifier_state)"
  shows
    "\<exists>trace_openings_at first_openings_at.
      verifier_state \<le> verifier_final \<and>
      length raws = n \<and>
      length query_states = n \<and>
      length chunks = n \<and>
      (\<forall>j < n.
        map opening_index (trace_openings_at j) =
          powers_scaled (index (to_nat (raws ! j))) \<and>
        partial_authenticated_table fr (scale * clength)
          (trace_openings_at j) verifier_final \<and>
        map opening_index (first_openings_at j) =
          [index (to_nat (raws ! j)),
            fri_sibling_index (scale * clength)
              (index (to_nat (raws ! j)))] \<and>
        partial_authenticated_table rt (scale * clength)
          (first_openings_at j) verifier_final \<and>
        opening_value (trace_openings_at j ! 0) =
          opening_value (first_openings_at j ! 0))"
proof -
  note execution = ro_checked_staged_query_program_with_witnesses_verifier_round_evidence[
    OF controlled bound builder_out sent_ext state_eq counter_eq transcript_prefix
      trace_roots_eq composition_roots_eq verifier_out]
  let ?evidence = "\<lambda>j p.
    map opening_index (fst p) = powers_scaled (index (to_nat (raws ! j))) \<and>
    partial_authenticated_table fr (scale * clength) (fst p) verifier_final \<and>
    map opening_index (snd p) =
      [index (to_nat (raws ! j)),
        fri_sibling_index (scale * clength) (index (to_nat (raws ! j)))] \<and>
    partial_authenticated_table rt (scale * clength) (snd p) verifier_final \<and>
    opening_value (fst p ! 0) = opening_value (snd p ! 0)"
  have each: "\<forall>j. \<exists>p. j < n \<longrightarrow> ?evidence j p"
  proof
    fix j
    show "\<exists>p. j < n \<longrightarrow> ?evidence j p"
    proof (cases "j < n")
      case True
      from execution True obtain u v where
        run: "Some ((), v) \<in> set_pmf
          ((ro_verifier_query_round_program fr f_fl f_final as fl final) u)"
        and lookup:
          "fmlookup (HashMap v)
            (QueryIndexChallenge (PQueryCounter u) (PState u)) = Some (raws ! j)"
        and transcript: "PTranscript u = chunks ! j @ PTranscript v"
        and final_ext: "v \<le> verifier_final"
        by blast
      from ro_verifier_query_round_program_authenticated_trace_first_fri_openings[
          OF f_fl_eq run]
      obtain auth_raw auth_idx trace_openings first_openings where
        auth_index: "auth_idx = index (to_nat auth_raw)"
        and auth_lookup:
          "fmlookup (HashMap v)
            (QueryIndexChallenge (PQueryCounter u) (PState u)) = Some auth_raw"
        and trace_indices: "map opening_index trace_openings = powers_scaled auth_idx"
        and trace_table: "partial_authenticated_table fr (scale * clength) trace_openings v"
        and first_indices:
          "map opening_index first_openings =
            [auth_idx, fri_sibling_index (scale * clength) auth_idx]"
        and first_table: "partial_authenticated_table rt (scale * clength) first_openings v"
        and same_value:
          "opening_value (trace_openings ! 0) = opening_value (first_openings ! 0)"
        by metis
      have auth_index_raw: "auth_idx = index (to_nat (raws ! j))"
        using auth_index auth_lookup lookup by auto
      have trace_table_final:
        "partial_authenticated_table fr (scale * clength) trace_openings verifier_final"
        by (rule partial_authenticated_table_mono[OF trace_table final_ext])
      have first_table_final:
        "partial_authenticated_table rt (scale * clength) first_openings verifier_final"
        by (rule partial_authenticated_table_mono[OF first_table final_ext])
      show ?thesis
        by (intro exI[of _ "(trace_openings, first_openings)"])
          (use auth_index_raw trace_indices trace_table_final first_indices
            first_table_final same_value in simp)
    next
      case False
      show ?thesis by (intro exI[of _ "([], [])"]) (use False in simp)
    qed
  qed
  from choice[OF each] obtain pair_at where pair_at:
    "\<forall>j. j < n \<longrightarrow> ?evidence j (pair_at j)"
    by blast
  have common: "verifier_state \<le> verifier_final \<and>
      length raws = n \<and> length query_states = n \<and> length chunks = n"
    using execution by blast
  show ?thesis
    by (intro exI[of _ "\<lambda>j. fst (pair_at j)"]
          exI[of _ "\<lambda>j. snd (pair_at j)"])
      (use common pair_at in auto)
qed

end

end
