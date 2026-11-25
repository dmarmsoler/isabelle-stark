(*  Title:      Soundness_FRI_First_Root_RO_Verifier_Query_Boundary.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_First_Root_RO_Verifier_Query_Boundary
  imports
  "Stark.Staged_Security_Experiment_RO_Verify_Header_Replay"
  "Stark.Soundness_FRI_First_Root_RO_Prequery_Bridge"
begin

context soundness
begin

lemma ro_verifier_query_round_program_aligns_expected_chunk:
  fixes s t :: "'f protocol_channel"
    and rest chunk :: "'f list"
  assumes chunk_shape:
      "verifier_query_round_chunk expected_idx trace_roots composition_roots
        chunk"
    and tr: "PTranscript s = chunk @ rest"
    and trace_roots_eq: "trace_roots = map snd f_fl"
    and composition_roots_eq: "composition_roots = map snd fl"
    and outcome:
      "Some ((), t) \<in>
        set_pmf
          ((ro_verifier_query_round_program fr f_fl f_final as fl final) s)"
  shows
    "PTranscript t = rest \<and>
     ro_absorb_lookup_chain t (PState s) chunk (PState t) \<and>
     s \<le> t \<and>
     PQueryCounter t = Suc (PQueryCounter s)"
proof -
  from ro_verifier_query_round_program_outcome_with_lookup_chain[OF outcome]
  obtain raw s1 parsed_chunk where
    challenge:
      "Some (raw, s1) \<in>
        set_pmf (receive_query_index_challenge s)"
    and parsed_shape:
      "verifier_query_round_chunk (index (to_nat raw))
        (map snd f_fl) (map snd fl) parsed_chunk"
    and parsed_tr:
      "PTranscript s = parsed_chunk @ PTranscript t"
    and parsed_chain:
      "ro_absorb_lookup_chain t (PState s) parsed_chunk (PState t)"
    and ext: "s \<le> t"
    and counter: "PQueryCounter t = Suc (PQueryCounter s)"
    by blast
  have chunk_len:
    "length chunk =
      verifier_query_round_transcript_length expected_idx
        trace_roots composition_roots"
    by (rule verifier_query_round_chunk_length[OF chunk_shape])
  have parsed_len:
    "length parsed_chunk =
      verifier_query_round_transcript_length (index (to_nat raw))
        (map snd f_fl) (map snd fl)"
    by (rule verifier_query_round_chunk_length[OF parsed_shape])
  have len_eq: "length parsed_chunk = length chunk"
    using chunk_len parsed_len trace_roots_eq composition_roots_eq
    by (simp add: verifier_query_round_transcript_length_index_irrelevant)
  have parsed_take:
    "parsed_chunk = take (length parsed_chunk) (PTranscript s)"
    using parsed_tr by simp
  have chunk_take: "chunk = take (length chunk) (PTranscript s)"
    using tr by simp
  have parsed_eq: "parsed_chunk = chunk"
    using parsed_take chunk_take len_eq by simp
  show ?thesis
    using tr parsed_tr parsed_chain ext counter parsed_eq by simp
qed

lemma ntimes_ro_verifier_query_round_program_aligns_expected_chunks:
  fixes s t :: "'f protocol_channel"
    and chunks :: "'f list list"
    and rest :: "'f list"
  assumes chunks_len: "length chunks = n"
    and expected_len: "length expected_idxs = n"
    and chunk_shapes:
      "\<forall>j < n.
        verifier_query_round_chunk (expected_idxs ! j) trace_roots
          composition_roots (chunks ! j)"
    and tr: "PTranscript s = List.concat chunks @ rest"
    and trace_roots_eq: "trace_roots = map snd f_fl"
    and composition_roots_eq: "composition_roots = map snd fl"
    and outcome:
      "Some (results, t) \<in>
        set_pmf
          ((ntimes
              (ro_verifier_query_round_program fr f_fl f_final as fl final)
              n)
            s)"
  shows
    "PTranscript t = rest \<and>
     ro_absorb_lookup_chain t (PState s) (List.concat chunks) (PState t) \<and>
     s \<le> t \<and>
     PQueryCounter t = PQueryCounter s + n"
  using chunks_len expected_len chunk_shapes tr outcome
proof (induction n arbitrary: s chunks results t expected_idxs)
  case 0
  then show ?case
    by (simp add: hash_ext_refl)
next
  case (Suc n)
  let ?round =
    "ro_verifier_query_round_program fr f_fl f_final as fl final"
  from Suc.prems(1) obtain chunk chunks_tail where
    chunks_eq: "chunks = chunk # chunks_tail"
    and chunks_tail_len: "length chunks_tail = n"
    by (cases chunks) auto
  from Suc.prems(5) obtain result s1 results_tail where
    head: "Some (result, s1) \<in> set_pmf (?round s)"
    and tail:
      "Some (results_tail, t) \<in>
        set_pmf ((ntimes ?round n) s1)"
    and results_eq: "results = result # results_tail"
    by (auto elim!: set_pmf_bindE)
  have result_eq: "result = ()"
    by (cases result) simp
  have head_out: "Some ((), s1) \<in> set_pmf (?round s)"
    using head result_eq by simp
  have expected_idxs_nonempty: "expected_idxs \<noteq> []"
    using Suc.prems(2) by auto
  then obtain expected_idx expected_idxs_tail where
    expected_idxs_eq: "expected_idxs = expected_idx # expected_idxs_tail"
    by (cases expected_idxs) auto
  have expected_idxs_tail_len: "length expected_idxs_tail = n"
    using Suc.prems(2) expected_idxs_eq by simp
  have head_shape':
    "verifier_query_round_chunk (expected_idxs ! 0) trace_roots
      composition_roots (chunks ! 0)"
    by (rule Suc.prems(3)[rule_format]) simp
  have head_shape:
    "verifier_query_round_chunk expected_idx trace_roots composition_roots
      chunk"
    using head_shape' chunks_eq expected_idxs_eq by simp
  have tail_shapes:
    "\<forall>j < n.
      verifier_query_round_chunk (expected_idxs_tail ! j) trace_roots
        composition_roots (chunks_tail ! j)"
  proof (intro allI impI)
    fix j
    assume j_bound: "j < n"
    have
      "verifier_query_round_chunk (expected_idxs ! Suc j) trace_roots
        composition_roots (chunks ! Suc j)"
      by (rule Suc.prems(3)[rule_format]) (use j_bound in simp)
    then show
      "verifier_query_round_chunk (expected_idxs_tail ! j) trace_roots
        composition_roots (chunks_tail ! j)"
      using chunks_eq expected_idxs_eq by simp
  qed
  have tr_head:
    "PTranscript s = chunk @ (List.concat chunks_tail @ rest)"
    using Suc.prems(4) chunks_eq by simp
  have head_props:
    "PTranscript s1 = List.concat chunks_tail @ rest \<and>
     ro_absorb_lookup_chain s1 (PState s) chunk (PState s1) \<and>
     s \<le> s1 \<and>
     PQueryCounter s1 = Suc (PQueryCounter s)"
    by (rule ro_verifier_query_round_program_aligns_expected_chunk[
          OF head_shape tr_head trace_roots_eq composition_roots_eq
            head_out])
  have tail_props:
    "PTranscript t = rest \<and>
     ro_absorb_lookup_chain t (PState s1) (List.concat chunks_tail)
       (PState t) \<and>
     s1 \<le> t \<and>
     PQueryCounter t = PQueryCounter s1 + n"
    by (rule Suc.IH[OF chunks_tail_len expected_idxs_tail_len
          tail_shapes _ tail])
      (use head_props in simp)
  have head_chain_s1:
    "ro_absorb_lookup_chain s1 (PState s) chunk (PState s1)"
    using head_props by simp
  have tail_ext: "s1 \<le> t"
    using tail_props by simp
  have head_chain_final:
    "ro_absorb_lookup_chain t (PState s) chunk (PState s1)"
    by (rule ro_absorb_lookup_chain_mono[OF head_chain_s1 tail_ext])
  have tail_chain:
    "ro_absorb_lookup_chain t (PState s1) (List.concat chunks_tail)
      (PState t)"
    using tail_props by simp
  have chain:
    "ro_absorb_lookup_chain t (PState s)
      (chunk @ List.concat chunks_tail) (PState t)"
    by (rule ro_absorb_lookup_chain_append[
          OF head_chain_final tail_chain])
  have ext: "s \<le> t"
    using head_props tail_props by (meson hash_ext_trans)
  show ?case
    using chunks_eq head_props tail_props chain ext by simp
qed

lemma ro_absorb_checked_staged_actual_query_boundary_syncE_all_rounds:
  fixes final_state :: "'f protocol_channel"
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
    and builder_out:
      "Some ((((prefix, prefix_state), data, query_start, raws, query_states),
          attacker_state)) \<in>
        set_pmf
          ((ro_checked_staged_transcript_program_with_first_root_and_query_witnesses
              A)
            adversary_initial_state)"
    and verifier_out:
      "Some (results, final_state) \<in>
        set_pmf
          (ro_verify_monad
            (verifier_state_from_adversary attacker_state
              (staged_proof_transcript data)))"
    and clean: "\<not> hash_map_output_collision final_state"
    and counter_zero: "PQueryCounter query_start = 0"
  obtains head_data query_chunks f_fl fl verifier_query_state
      fr f_final as final where
    "Some ((raws, query_states, query_chunks), attacker_state) \<in>
      set_pmf
        ((ro_checked_staged_query_program_with_witnesses A
            (staged_trace_fri_roots head_data)
            (staged_composition_fri_roots head_data)
            query_start 0 rounds)
          query_start)"
    "data = head_data\<lparr>staged_query_chunks := query_chunks\<rparr>"
    "fr = staged_trace_root data"
    "map fst f_fl = staged_trace_fri_challenges data"
    "map snd f_fl = staged_trace_fri_roots data"
    "f_final = staged_trace_final data"
    "as = staged_alphas data"
    "map fst fl = staged_composition_fri_challenges data"
    "map snd fl = staged_composition_fri_roots data"
    "final = staged_composition_final data"
    "length f_fl = ceil_log clength"
    "to_nat (staged_degree data) \<le> maxDegree"
    "Some (results, final_state) \<in>
      set_pmf
        ((ntimes
            (ro_verifier_query_round_program fr f_fl f_final as fl final)
            rounds)
          verifier_query_state)"
    "attacker_state \<le> verifier_query_state"
    "PState verifier_query_state = PState query_start"
    "PQueryCounter verifier_query_state = PQueryCounter query_start"
    "PTranscript verifier_query_state = List.concat query_chunks @ []"
    "length raws = rounds"
    "length query_chunks = rounds"
    "\<forall>raw \<in> set raws. index (to_nat raw) < clength * scale"
proof -
  from ro_checked_staged_transcript_program_with_first_root_outcomeE[
      OF builder_out]
  obtain head_data query_chunks prefix_final where
    prefix_out:
      "Some ((prefix, prefix_state), prefix_final) \<in>
        set_pmf
          ((ro_staged_first_trace_fri_root_prefix_program A)
            adversary_initial_state)"
    and after_out:
      "Some (head_data, query_start) \<in>
        set_pmf
          ((ro_checked_staged_after_first_trace_fri_root_prefix_program A
              prefix)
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

  have original_out:
      "Some (data, attacker_state) \<in>
        set_pmf
          ((ro_checked_staged_transcript_program A)
            adversary_initial_state)"
    by (rule
        ro_checked_staged_transcript_program_with_first_root_projection_outcome_all_rounds[
          OF builder_out])
  note shape = ro_checked_staged_transcript_program_outcome_shape[ OF original_out]

  have query_bound:
      "0 + rounds \<le> length (query_opening_budgets budgets)"
    using wf unfolding staged_budget_wellformed_def by simp
  note query_props = ro_checked_staged_query_program_with_witnesses_outcome[ OF controlled query_bound query_out]

  have boundary_trace_len:
      "length (staged_trace_fri_roots data) = ceil_log clength"
    using shape by simp
  have boundary_composition_len:
      "length (staged_composition_fri_roots data) =
        ceil_log (to_nat (staged_degree data) + 1)"
    using shape by simp
  have boundary_alphas_len:
      "length (staged_alphas data) = length spec"
    using shape by simp
  have boundary_query_idxs_len:
      "length (map (\<lambda>raw. index (to_nat raw)) raws) = rounds"
    using query_props by simp
  have boundary_chunks_len:
      "length (staged_query_chunks data) = rounds"
    using shape by simp
  have boundary_chunk_shapes:
      "\<forall>j < rounds.
        verifier_query_round_chunk
          (map (\<lambda>raw. index (to_nat raw)) raws ! j)
          (staged_trace_fri_roots data)
          (staged_composition_fri_roots data)
          (staged_query_chunks data ! j)"
    using query_props data_eq by simp

  from ro_checked_staged_transcript_program_ro_verify_monad_full_sync[ OF wf controlled original_out verifier_out]
  obtain fr f_fl f_final as dg fl final verifier_query_state where
    fr_eq: "fr = staged_trace_root data"
    and trace_challenges_eq:
      "map fst f_fl = staged_trace_fri_challenges data"
    and trace_roots_eq:
      "map snd f_fl = staged_trace_fri_roots data"
    and trace_final_eq: "f_final = staged_trace_final data"
    and alphas_eq: "as = staged_alphas data"
    and degree_eq: "dg = staged_degree data"
    and degree_bound_raw: "to_nat dg \<le> maxDegree"
    and composition_challenges_eq:
      "map fst fl = staged_composition_fri_challenges data"
    and composition_roots_eq:
      "map snd fl = staged_composition_fri_roots data"
    and composition_final_eq: "final = staged_composition_final data"
    and verifier_query_out:
      "Some (results, final_state) \<in>
        set_pmf
          ((ntimes
              (ro_verifier_query_round_program fr f_fl f_final as fl final)
              rounds)
            verifier_query_state)"
    and attacker_verifier_ext:
      "attacker_state \<le> verifier_query_state"
    and verifier_transcript:
      "PTranscript verifier_query_state =
        List.concat (staged_query_chunks data)"
    and verifier_counter: "PQueryCounter verifier_query_state = 0"
    by blast
  have f_fl_length: "length f_fl = ceil_log clength"
    using arg_cong[OF trace_roots_eq, where f=length] boundary_trace_len by simp
  have degree_bound: "to_nat (staged_degree data) \<le> maxDegree"
    using degree_eq degree_bound_raw by simp
  have verifier_query_props:
      "PTranscript final_state = [] \<and>
       ro_absorb_lookup_chain final_state (PState verifier_query_state)
         (List.concat (staged_query_chunks data)) (PState final_state) \<and>
       verifier_query_state \<le> final_state \<and>
       PQueryCounter final_state =
         PQueryCounter verifier_query_state + rounds"
    by (rule
        ntimes_ro_verifier_query_round_program_aligns_expected_chunks[
          OF boundary_chunks_len boundary_query_idxs_len
            boundary_chunk_shapes _ _ _ verifier_query_out])
      (use verifier_transcript trace_roots_eq composition_roots_eq in simp_all)
  have verifier_chain:
      "ro_absorb_lookup_chain final_state (PState verifier_query_state)
        (List.concat (staged_query_chunks data)) (PState final_state)"
    using verifier_query_props by simp
  have verifier_ext: "verifier_query_state \<le> final_state"
    using verifier_query_props by simp

  have attacker_final_ext: "attacker_state \<le> final_state"
    by (rule hash_ext_trans[OF attacker_verifier_ext verifier_ext])
  have builder_chain_attacker:
      "ro_absorb_lookup_chain attacker_state (PState query_start)
        (List.concat query_chunks) (PState attacker_state)"
    using ro_checked_staged_query_program_with_witnesses_absorb_lookup_chain[
      OF controlled query_bound query_out]
    by blast
  have builder_chain_final:
      "ro_absorb_lookup_chain final_state (PState query_start)
        (List.concat query_chunks) (PState attacker_state)"
    by (rule ro_absorb_lookup_chain_mono[
          OF builder_chain_attacker attacker_final_ext])

  have sync:
      "PState final_state = PState attacker_state \<and>
       PTranscript final_state = [] \<and>
       verifier_state_from_adversary attacker_state
         (staged_proof_transcript data) \<le> final_state \<and>
       PQueryCounter final_state = rounds"
    by (rule ro_checked_staged_transcript_program_ro_verify_monad_sync[
          OF wf controlled original_out verifier_out])
  have builder_chain_final':
      "ro_absorb_lookup_chain final_state (PState query_start)
        (List.concat (staged_query_chunks data)) (PState final_state)"
    using builder_chain_final sync data_eq by simp
  have verifier_builder_state:
      "PState verifier_query_state = PState query_start"
    by (rule ro_absorb_lookup_chain_start_functional_if_clean[
          OF clean verifier_chain builder_chain_final'])

  have counter_eq:
      "PQueryCounter verifier_query_state = PQueryCounter query_start"
    using verifier_counter counter_zero by simp
  have verifier_transcript':
      "PTranscript verifier_query_state = List.concat query_chunks @ []"
    using verifier_transcript data_eq by simp

  show ?thesis
    by (rule that[OF query_out data_eq fr_eq trace_challenges_eq
          trace_roots_eq trace_final_eq alphas_eq
          composition_challenges_eq composition_roots_eq
          composition_final_eq f_fl_length degree_bound verifier_query_out
          attacker_verifier_ext verifier_builder_state counter_eq
          verifier_transcript'])
      (use query_props in simp_all)
qed
end

end
