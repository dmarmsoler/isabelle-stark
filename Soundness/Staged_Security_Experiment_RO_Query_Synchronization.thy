(*  Title:      Staged_Security_Experiment_RO_Query_Synchronization.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Staged_Security_Experiment_RO_Query_Synchronization
  imports
  "Stark.Staged_Security_Experiment_RO_Checked_Replay"
begin

context soundness
begin

lemma ro_recorded_query_head_evidence:
  fixes stage :: "('f list,'f protocol_channel) state_monad"
  assumes controlled: "controlled_ro_program q stage"
    and challenge: "Some (raw,s1) \<in> set_pmf (receive_query_index_challenge builder)"
    and stage_out: "Some (chunk,s2) \<in> set_pmf (stage s1)"
    and record_out: "Some ((),s3) \<in> set_pmf ((ro_record_staged_messages chunk) s2)"
    and tail_ext: "s3 \<le> sent"
  shows "builder \<le> s1 \<and> PState s1 = PState builder \<and>
    PQueryCounter s1 = Suc (PQueryCounter builder) \<and>
    PQueryCounter s3 = Suc (PQueryCounter builder) \<and>
    ro_absorb_lookup_chain sent (PState builder) chunk (PState s3) \<and>
    fmlookup (HashMap sent)
      (QueryIndexChallenge (PQueryCounter builder) (PState builder)) = Some raw"
proof -
  have challenge_props:
    "builder \<le> s1 \<and> PState s1 = PState builder \<and>
      PTranscript s1 = PTranscript builder \<and>
      fmlookup (HashMap s1)
        (QueryIndexChallenge (PQueryCounter builder) (PState builder)) = Some raw"
    by (rule receive_query_index_challenge_outcome[OF challenge])
  have challenge_counter: "PQueryCounter s1 = Suc (PQueryCounter builder)"
    using receive_query_index_challenge_counter_outcome[OF challenge] by simp
  have stage_fields:
    "PState s2 = PState s1 \<and> PQueryCounter s2 = PQueryCounter s1"
    using controlled_stage_outcome_fields[OF controlled stage_out] by simp
  have stage_ext: "s1 \<le> s2"
    using controlled_ro_program_extension[OF controlled] stage_out
    unfolding hash_extension_preserving_def by blast
  have record_chain:
    "ro_absorb_lookup_chain s3 (PState s2) chunk (PState s3) \<and> s2 \<le> s3"
    by (rule ro_record_staged_messages_absorb_lookup_chain[OF record_out])
  have record_counter: "PQueryCounter s3 = PQueryCounter s2"
    using ro_record_staged_messages_hash_extends_query_counter[OF record_out] by simp
  have s1_sent: "s1 \<le> sent"
    by (rule hash_ext_trans[OF stage_ext])
      (rule hash_ext_trans[OF conjunct2[OF record_chain] tail_ext])
  have recorded:
    "fmlookup (HashMap sent)
      (QueryIndexChallenge (PQueryCounter builder) (PState builder)) = Some raw"
    by (rule hash_extension_lookup)
      (use challenge_props s1_sent in simp_all)
  have chain:
    "ro_absorb_lookup_chain sent (PState builder) chunk (PState s3)"
  proof -
    have "ro_absorb_lookup_chain sent (PState s2) chunk (PState s3)"
      by (rule ro_absorb_lookup_chain_mono[OF conjunct1[OF record_chain] tail_ext])
    then show ?thesis using challenge_props stage_fields by simp
  qed
  show ?thesis
    using challenge_props challenge_counter stage_fields record_counter chain recorded by simp
qed

lemma ro_checked_staged_query_program_Suc_synchronizationE:
  assumes controlled: "staged_adversary_controlled budgets A"
    and bound: "i + Suc n \<le> length (query_opening_budgets budgets)"
    and outcome:
      "Some (chunks, t) \<in>
        set_pmf
          ((ro_checked_staged_query_program A trace_roots composition_roots
              i (Suc n)) s)"
  obtains raw chunk chunks' s1 s2 s3 where
    "Some (raw, s1) \<in>
      set_pmf (receive_query_index_challenge s)"
    "Some (chunk, s2) \<in>
      set_pmf ((query_opening_stage A i raw) s1)"
    "verifier_query_round_chunk (index (to_nat raw))
      trace_roots composition_roots chunk"
    "Some ((), s3) \<in>
      set_pmf ((ro_record_staged_messages chunk) s2)"
    "Some (chunks', t) \<in>
      set_pmf
        ((ro_checked_staged_query_program A trace_roots composition_roots
            (Suc i) n) s3)"
    "chunks = chunk # chunks'"
    "s \<le> s1"
    "PState s1 = PState s"
    "PQueryCounter s1 = Suc (PQueryCounter s)"
    "s3 \<le> t"
    "PQueryCounter s3 = Suc (PQueryCounter s)"
    "ro_absorb_lookup_chain t (PState s) chunk (PState s3)"
    "fmlookup (HashMap t)
      (QueryIndexChallenge (PQueryCounter s) (PState s)) = Some raw"
proof -
  from ro_checked_staged_query_program_Suc_outcomeE[OF outcome]
  obtain raw chunk chunks' s1 s2 s3 where
    challenge_out: "Some (raw,s1) \<in> set_pmf (receive_query_index_challenge s)"
    and stage_out: "Some (chunk,s2) \<in> set_pmf ((query_opening_stage A i raw) s1)"
    and chunk_shape:
      "verifier_query_round_chunk (index (to_nat raw)) trace_roots composition_roots chunk"
    and record_out: "Some ((),s3) \<in> set_pmf ((ro_record_staged_messages chunk) s2)"
    and rest_out: "Some (chunks',t) \<in> set_pmf
      ((ro_checked_staged_query_program A trace_roots composition_roots (Suc i) n) s3)"
    and chunks_eq: "chunks = chunk # chunks'"
    .
  have i_bound: "i < length (query_opening_budgets budgets)" using bound by simp
  have tail_bound: "Suc i + n \<le> length (query_opening_budgets budgets)"
    using bound by simp
  have stage_controlled:
    "controlled_ro_program (query_opening_budgets budgets ! i) (query_opening_stage A i raw)"
    using controlled i_bound unfolding staged_adversary_controlled_def by blast
  have tail_ext: "s3 \<le> t"
    using ro_checked_staged_query_program_absorb_lookup_chain[
      OF controlled tail_bound rest_out] by simp
  note head = ro_recorded_query_head_evidence[
    OF stage_controlled challenge_out stage_out record_out tail_ext]
  show ?thesis
    by (rule that[OF challenge_out stage_out chunk_shape record_out rest_out chunks_eq])
      (use head tail_ext in auto)
qed

lemma receive_query_index_challenge_matches_extended_recorded_lookup:
  fixes builder sent vstate vstate' :: "'f protocol_channel"
  assumes recorded:
      "fmlookup (HashMap sent)
        (QueryIndexChallenge (PQueryCounter builder) (PState builder)) =
        Some raw"
    and sent_ext: "sent \<le> vstate"
    and state_eq: "PState vstate = PState builder"
    and counter_eq: "PQueryCounter vstate = PQueryCounter builder"
    and outcome:
      "Some (raw', vstate') \<in>
        set_pmf (receive_query_index_challenge vstate)"
  shows
    "raw' = raw \<and>
      PState vstate' = PState builder \<and>
      PTranscript vstate' = PTranscript vstate \<and>
      vstate \<le> vstate' \<and>
      PQueryCounter vstate' = Suc (PQueryCounter builder) \<and>
      fmlookup (HashMap vstate')
        (QueryIndexChallenge (PQueryCounter builder) (PState builder)) =
        Some raw"
proof -
  have lookup_vstate:
    "fmlookup (HashMap vstate)
      (QueryIndexChallenge (PQueryCounter builder) (PState builder)) =
      Some raw"
    by (rule hash_extension_lookup[OF recorded sent_ext])
  have lookup_current:
    "fmlookup (HashMap vstate)
      (QueryIndexChallenge (PQueryCounter vstate) (PState vstate)) =
      Some raw"
    using lookup_vstate state_eq counter_eq by simp
  have known:
    "raw' = raw \<and>
      PState vstate' = PState vstate \<and>
      PTranscript vstate' = PTranscript vstate \<and> vstate \<le> vstate'"
    by (rule receive_query_index_challenge_known_outcome
        [OF lookup_current outcome])
  have counter:
    "PQueryCounter vstate' = Suc (PQueryCounter vstate)"
    using receive_query_index_challenge_counter_outcome[OF outcome] by simp
  have lookup_vstate':
    "fmlookup (HashMap vstate')
      (QueryIndexChallenge (PQueryCounter builder) (PState builder)) =
      Some raw"
  proof -
    have ext: "vstate \<le> vstate'"
      using known by simp
    show ?thesis
      by (rule hash_extension_lookup[OF lookup_vstate ext])
  qed
  show ?thesis
    using known counter state_eq counter_eq lookup_vstate' by simp
qed

end

end
