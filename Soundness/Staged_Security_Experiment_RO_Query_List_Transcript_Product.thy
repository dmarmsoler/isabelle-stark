(*  Title:      Staged_Security_Experiment_RO_Query_List_Transcript_Product.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Staged_Security_Experiment_RO_Query_List_Transcript_Product
  imports
  "Stark.Staged_Security_Experiment_RO_Query_List_Actual_Product"
begin

context soundness
begin

definition ro_checked_staged_transcript_prefix_program
  :: "'f staged_adversary \<Rightarrow>
      ('f staged_proof_data, 'f protocol_channel) state_monad"
where
  "ro_checked_staged_transcript_prefix_program A =
    do {
      fr \<leftarrow> trace_root_stage A;
      ro_record_staged_message fr;
      (trace_roots, trace_bs) \<leftarrow>
        ro_staged_trace_fri_program A 0 (ceil_log clength) [];
      trace_final \<leftarrow> trace_final_stage A trace_bs;
      ro_record_staged_message trace_final;
      as \<leftarrow> ro_staged_alpha_program (length spec);
      dg \<leftarrow> degree_stage A as;
      ro_record_staged_message dg;
      let composition_rounds = ceil_log (to_nat dg + 1);
      assert (composition_rounds \<le> ceil_log (maxDegree + 1));
      (composition_roots, composition_bs) \<leftarrow>
        ro_staged_composition_fri_program A dg 0 composition_rounds [];
      composition_final \<leftarrow> composition_final_stage A dg composition_bs;
      ro_record_staged_message composition_final;
      return
        \<lparr>staged_trace_root = fr,
         staged_trace_fri_roots = trace_roots,
         staged_trace_fri_challenges = trace_bs,
         staged_trace_final = trace_final,
         staged_alphas = as,
         staged_degree = dg,
         staged_composition_fri_roots = composition_roots,
         staged_composition_fri_challenges = composition_bs,
         staged_composition_final = composition_final,
         staged_query_chunks = []\<rparr>
    }"

definition ro_checked_staged_transcript_program_with_query_witnesses
  :: "'f staged_adversary \<Rightarrow>
      ('f staged_proof_data \<times> 'f protocol_channel \<times>
        'f list \<times> 'f protocol_channel list,
       'f protocol_channel) state_monad"
where
  "ro_checked_staged_transcript_program_with_query_witnesses A =
    do {
      data \<leftarrow> ro_checked_staged_transcript_prefix_program A;
      query_start \<leftarrow> get;
      (raws, query_states, query_chunks) \<leftarrow>
        ro_checked_staged_query_program_with_witnesses A
          (staged_trace_fri_roots data)
          (staged_composition_fri_roots data)
          query_start 0 rounds;
      return
        (data\<lparr>staged_query_chunks := query_chunks\<rparr>,
          query_start, raws, query_states)
    }"

lemma ro_checked_staged_transcript_program_prefix_decomposition:
  "ro_checked_staged_transcript_program A =
    do {
      data \<leftarrow> ro_checked_staged_transcript_prefix_program A;
      query_chunks \<leftarrow>
        ro_checked_staged_query_program A
          (staged_trace_fri_roots data)
          (staged_composition_fri_roots data)
          0 rounds;
      return (data\<lparr>staged_query_chunks := query_chunks\<rparr>)
    }"
  unfolding ro_checked_staged_transcript_program_def
    ro_checked_staged_transcript_prefix_program_def
  by (simp add: Let_def sm_bind_assoc split_def)

lemma ro_checked_staged_transcript_program_with_query_witnesses_projection:
  "ro_checked_staged_transcript_program_with_query_witnesses A \<bind>
      (\<lambda>(data, query_start, raws, query_states). return data) =
    ro_checked_staged_transcript_program A"
proof -
  have query_map:
    "ro_checked_staged_query_program_with_witnesses A
        (staged_trace_fri_roots data) (staged_composition_fri_roots data)
        query_start 0 rounds \<bind>
      (\<lambda>x. return (data\<lparr>staged_query_chunks := snd (snd x)\<rparr>)) =
     ro_checked_staged_query_program A
        (staged_trace_fri_roots data) (staged_composition_fri_roots data) 0 rounds \<bind>
      (\<lambda>chunks. return (data\<lparr>staged_query_chunks := chunks\<rparr>))"
    for data query_start
    using sm_bind_projection[OF ro_checked_staged_query_program_with_witnesses_projection[unfolded split_def],
      where k="\<lambda>chunks. return (data\<lparr>staged_query_chunks := chunks\<rparr>)"]
    by (simp add: split_def)
  show ?thesis
    unfolding ro_checked_staged_transcript_program_with_query_witnesses_def
    by (simp add: sm_bind_assoc split_def query_map sm_bind_get_ignore
      ro_checked_staged_transcript_program_prefix_decomposition)
qed

lemma ro_checked_staged_transcript_program_with_query_witnesses_outcome:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
    and outcome:
      "Some ((data, query_start, raws, query_states), t) \<in>
        set_pmf
          ((ro_checked_staged_transcript_program_with_query_witnesses A)
            s)"
  shows
    "length raws = rounds \<and>
     length query_states = rounds \<and>
     length (staged_query_chunks data) = rounds \<and>
     query_start \<le> t \<and>
     PQueryCounter t = PQueryCounter query_start + rounds \<and>
     (\<forall>j < rounds.
       query_states ! j \<le> t \<and>
       PQueryCounter (query_states ! j) =
         PQueryCounter query_start + j \<and>
       fmlookup (HashMap t)
         (QueryIndexChallenge
           (PQueryCounter (query_states ! j))
           (PState (query_states ! j))) =
         Some (raws ! j) \<and>
       verifier_query_round_chunk
         (index (to_nat (raws ! j)))
         (staged_trace_fri_roots data)
         (staged_composition_fri_roots data)
         (staged_query_chunks data ! j)) \<and>
     (\<forall>raw \<in> set raws. index (to_nat raw) < clength * scale)"
proof -
  from outcome obtain prefix_data query_chunks where
    prefix_out:
      "Some (prefix_data, query_start) \<in>
        set_pmf
          ((ro_checked_staged_transcript_prefix_program A) s)"
    and query_out:
      "Some ((raws, query_states, query_chunks), t) \<in>
        set_pmf
          ((ro_checked_staged_query_program_with_witnesses A
              (staged_trace_fri_roots prefix_data)
              (staged_composition_fri_roots prefix_data)
              query_start 0 rounds)
            query_start)"
    and data_eq:
      "data = prefix_data\<lparr>staged_query_chunks := query_chunks\<rparr>"
    unfolding
      ro_checked_staged_transcript_program_with_query_witnesses_def
    by (auto elim!: set_pmf_bindE split: prod.splits)

  have query_bound:
    "0 + rounds \<le> length (query_opening_budgets budgets)"
    using wf unfolding staged_budget_wellformed_def by simp
  have query_result:
    "length raws = rounds \<and>
     length query_states = rounds \<and>
     length query_chunks = rounds \<and>
     query_start \<le> t \<and>
     PQueryCounter t = PQueryCounter query_start + rounds \<and>
     (\<forall>j < rounds.
       query_states ! j \<le> t \<and>
       PQueryCounter (query_states ! j) =
         PQueryCounter query_start + j \<and>
       fmlookup (HashMap t)
         (QueryIndexChallenge
           (PQueryCounter (query_states ! j))
           (PState (query_states ! j))) =
         Some (raws ! j) \<and>
       verifier_query_round_chunk
         (index (to_nat (raws ! j)))
         (staged_trace_fri_roots prefix_data)
         (staged_composition_fri_roots prefix_data)
         (query_chunks ! j)) \<and>
     (\<forall>raw \<in> set raws. index (to_nat raw) < clength * scale)"
    by (rule
        ro_checked_staged_query_program_with_witnesses_outcome
          [OF controlled query_bound query_out])
  show ?thesis using query_result unfolding data_eq by auto
qed

end

end
