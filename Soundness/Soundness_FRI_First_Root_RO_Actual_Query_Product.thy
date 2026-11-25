(*  Title:      Soundness_FRI_First_Root_RO_Actual_Query_Product.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_First_Root_RO_Actual_Query_Product
  imports
  "Stark.Staged_Security_Experiment_RO_Query_List_Transcript_Product"
begin

context soundness
begin

definition ro_staged_first_trace_fri_root_prefix_program
  :: "'f staged_adversary \<Rightarrow>
      (('f \<times> 'f list \<times> 'f) \<times> 'f protocol_channel,
       'f protocol_channel) state_monad"
where
  "ro_staged_first_trace_fri_root_prefix_program A =
    do {
      fr \<leftarrow> trace_root_stage A;
      ro_record_staged_message fr;
      (case ceil_log clength of
        0 \<Rightarrow> do {
          prefix_state \<leftarrow> get;
          return ((fr, [], fr), prefix_state)
        }
      | Suc n \<Rightarrow> do {
          first_root \<leftarrow> trace_fri_root_stage A 0 [];
          ro_record_staged_message first_root;
          prefix_state \<leftarrow> get;
          return ((fr, [], first_root), prefix_state)
        })
    }"

definition ro_checked_staged_after_first_trace_fri_root_prefix_program
  :: "'f staged_adversary \<Rightarrow> ('f \<times> 'f list \<times> 'f) \<Rightarrow>
      ('f staged_proof_data, 'f protocol_channel) state_monad"
where
  "ro_checked_staged_after_first_trace_fri_root_prefix_program A prefix =
    (case prefix of (fr, trace_bs, first_root) \<Rightarrow>
      (case ceil_log clength of
        0 \<Rightarrow> do {
          trace_final \<leftarrow> trace_final_stage A [];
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
             staged_trace_fri_roots = [],
             staged_trace_fri_challenges = [],
             staged_trace_final = trace_final,
             staged_alphas = as,
             staged_degree = dg,
             staged_composition_fri_roots = composition_roots,
             staged_composition_fri_challenges = composition_bs,
             staged_composition_final = composition_final,
             staged_query_chunks = []\<rparr>
        }
      | Suc n \<Rightarrow> do {
          b \<leftarrow> receive_trace_fri_challenge;
          (trace_roots, trace_bs') \<leftarrow>
            ro_staged_trace_fri_program A 1 n (trace_bs @ [b]);
          trace_final \<leftarrow> trace_final_stage A trace_bs';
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
             staged_trace_fri_roots = first_root # trace_roots,
             staged_trace_fri_challenges = trace_bs',
             staged_trace_final = trace_final,
             staged_alphas = as,
             staged_degree = dg,
             staged_composition_fri_roots = composition_roots,
             staged_composition_fri_challenges = composition_bs,
             staged_composition_final = composition_final,
             staged_query_chunks = []\<rparr>
        }))"

definition ro_checked_staged_first_root_query_head_program
  :: "'f staged_adversary \<Rightarrow>
      ((('f \<times> 'f list \<times> 'f) \<times> 'f protocol_channel) \<times>
        'f staged_proof_data \<times> 'f protocol_channel,
       'f protocol_channel) state_monad"
where
  "ro_checked_staged_first_root_query_head_program A =
    do {
      prefix_with_state \<leftarrow> ro_staged_first_trace_fri_root_prefix_program A;
      data \<leftarrow>
        ro_checked_staged_after_first_trace_fri_root_prefix_program A
          (fst prefix_with_state);
      query_start \<leftarrow> get;
      return (prefix_with_state, data, query_start)
    }"

definition
  ro_checked_staged_transcript_program_with_first_root_and_query_witnesses
  :: "'f staged_adversary \<Rightarrow>
      ((('f \<times> 'f list \<times> 'f) \<times> 'f protocol_channel) \<times>
        'f staged_proof_data \<times> 'f protocol_channel \<times>
        'f list \<times> 'f protocol_channel list,
       'f protocol_channel) state_monad"
where
  "ro_checked_staged_transcript_program_with_first_root_and_query_witnesses A =
    do {
      (prefix_with_state, data, query_start) \<leftarrow>
        ro_checked_staged_first_root_query_head_program A;
      (raws, query_states, query_chunks) \<leftarrow>
        ro_checked_staged_query_program_with_witnesses A
          (staged_trace_fri_roots data)
          (staged_composition_fri_roots data)
          query_start 0 rounds;
      return
        (prefix_with_state,
          data\<lparr>staged_query_chunks := query_chunks\<rparr>,
          query_start, raws, query_states)
    }"



lemma
  ro_checked_staged_transcript_program_with_first_root_and_query_witnesses_projection_all_rounds:
  "ro_checked_staged_transcript_program_with_first_root_and_query_witnesses A \<bind>
      (\<lambda>(prefix_with_state, data, query_start, raws, query_states).
        return (data, query_start, raws, query_states)) =
    ro_checked_staged_transcript_program_with_query_witnesses A"
proof (cases "ceil_log clength")
  case 0
  show ?thesis
    unfolding
      ro_checked_staged_transcript_program_with_first_root_and_query_witnesses_def
      ro_checked_staged_first_root_query_head_program_def
      ro_checked_staged_transcript_program_with_query_witnesses_def
      ro_staged_first_trace_fri_root_prefix_program_def
      ro_checked_staged_after_first_trace_fri_root_prefix_program_def
      ro_checked_staged_transcript_prefix_program_def
      0
    by (simp add: sm_bind_assoc Let_def split_def sm_bind_get_ignore)
next
  case (Suc n)
  show ?thesis
    unfolding
      ro_checked_staged_transcript_program_with_first_root_and_query_witnesses_def
      ro_checked_staged_first_root_query_head_program_def
      ro_checked_staged_transcript_program_with_query_witnesses_def
      ro_staged_first_trace_fri_root_prefix_program_def
      ro_checked_staged_after_first_trace_fri_root_prefix_program_def
      ro_checked_staged_transcript_prefix_program_def
      Suc
    by (simp add: sm_bind_assoc Let_def split_def sm_bind_get_ignore)
qed

lemma ro_checked_staged_first_root_query_head_program_state:
  assumes outcome:
    "Some ((prefix_with_state, data, query_start), t) \<in>
      set_pmf
        ((ro_checked_staged_first_root_query_head_program A) s)"
  shows "t = query_start"
  using outcome
  unfolding ro_checked_staged_first_root_query_head_program_def
  by (auto elim!: set_pmf_bindE)

lemma first_root_transcript_projection:
 "(ro_checked_staged_transcript_program_with_first_root_and_query_witnesses A
   \<bind> (\<lambda>(_,data,query_start,raws,query_states). return data)) =
  ro_checked_staged_transcript_program A"
  using sm_projection_compose[OF
    ro_checked_staged_transcript_program_with_first_root_and_query_witnesses_projection_all_rounds[unfolded split_def]
    ro_checked_staged_transcript_program_with_query_witnesses_projection[unfolded split_def]]
  by (simp add: split_def)

lemma
  ro_checked_staged_transcript_program_with_first_root_witnesses_projection_outcome_all_rounds:
  assumes outcome:
      "Some ((((prefix, prefix_state), data, query_start, raws, query_states),
          attacker_state)) \<in>
        set_pmf
          ((ro_checked_staged_transcript_program_with_first_root_and_query_witnesses
              A)
            s)"
  shows
    "Some ((data, query_start, raws, query_states), attacker_state) \<in>
      set_pmf
        ((ro_checked_staged_transcript_program_with_query_witnesses A)
          s)"
  using sm_projection_outcome[OF
    ro_checked_staged_transcript_program_with_first_root_and_query_witnesses_projection_all_rounds[unfolded split_def] outcome]
  by simp

lemma
  ro_checked_staged_transcript_program_with_first_root_projection_outcome_all_rounds:
  assumes outcome:
      "Some ((((prefix, prefix_state), data, query_start, raws, query_states),
          attacker_state)) \<in>
        set_pmf
          ((ro_checked_staged_transcript_program_with_first_root_and_query_witnesses
              A)
            s)"
  shows
    "Some (data, attacker_state) \<in>
      set_pmf ((ro_checked_staged_transcript_program A) s)"
  using sm_projection_outcome[OF
    first_root_transcript_projection[unfolded split_def] outcome]
  by simp

lemma ro_checked_staged_transcript_program_with_first_root_final_state_event_all_rounds:
  "wp_event
      (ro_checked_staged_transcript_program_with_first_root_and_query_witnesses
        A)
      (\<lambda>out. case out of None \<Rightarrow> False | Some (_, t) \<Rightarrow> P t)
      s =
    wp_event
      (ro_checked_staged_transcript_program A)
      (\<lambda>out. case out of None \<Rightarrow> False | Some (_, t) \<Rightarrow> P t)
      s"
  using wp_event_state_projection[OF first_root_transcript_projection[where A=A, unfolded split_def],
    where b=False and E=P and s=s]
  unfolding outcome_state_event_def[abs_def] split_def[abs_def]
  by (rule sym)

end

end
