(*  Title:      Soundness_FRI_First_Root_RO_Prequery_Bridge.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_First_Root_RO_Prequery_Bridge
  imports
  "Stark.Soundness_Merkle_Prefix_Target" "Stark.Staged_Security_Experiment_RO_Query_State_Bridge" "Stark.Staged_Security_Experiment_RO_Query_Round_Replay" "Stark.Soundness_FRI_First_Root_RO_Query_Phase_Prequery" "Stark.Soundness_FRI_First_Root_RO_State_Relation"
begin

context soundness
begin

lemma ro_checked_staged_query_program_with_witnesses_prefix_chain:
  assumes controlled: "staged_adversary_controlled budgets A"
    and bound: "i + n \<le> length (query_opening_budgets budgets)"
    and outcome:
      "Some ((raws, query_states, chunks), t) \<in>
        set_pmf
          ((ro_checked_staged_query_program_with_witnesses A trace_roots
              composition_roots query_state i n)
            query_state)"
    and j_bound: "j < n"
  shows
    "ro_absorb_lookup_chain t (PState query_state)
      (List.concat (take j chunks)) (PState (query_states ! j))"
  using bound outcome j_bound
proof (induction n arbitrary: i query_state t raws query_states chunks j)
  case 0
  then show ?case by simp
next
  case (Suc n)
  from Suc.prems(2)
  obtain raw chunk raws_tail query_states_tail chunks_tail
      s1 s2 s_assert s3 where
    challenge_out:
      "Some (raw, s1) \<in>
        set_pmf (receive_query_index_challenge query_state)"
    and stage_out:
      "Some (chunk, s2) \<in>
        set_pmf ((query_opening_stage A i raw) s1)"
    and assert_out:
      "Some ((), s_assert) \<in>
        set_pmf
          ((assert
              (verifier_query_round_chunk (index (to_nat raw))
                trace_roots composition_roots chunk))
            s2)"
    and record_out:
      "Some ((), s3) \<in>
        set_pmf ((ro_record_staged_messages chunk) s_assert)"
    and rest_out:
      "Some ((raws_tail, query_states_tail, chunks_tail), t) \<in>
        set_pmf
          ((ro_checked_staged_query_program_with_witnesses A trace_roots
              composition_roots s3 (Suc i) n)
            s3)"
    and raws_eq: "raws = raw # raws_tail"
    and query_states_eq: "query_states = query_state # query_states_tail"
    and chunks_eq: "chunks = chunk # chunks_tail"
    unfolding ro_checked_staged_query_program_with_witnesses.simps Let_def
    by (auto elim!: set_pmf_bindE split: prod.splits)
  have assert_eq: "s_assert = s2"
    using assert_out
    unfolding assert_def
    by (cases
        "verifier_query_round_chunk (index (to_nat raw))
          trace_roots composition_roots chunk")
      (simp_all add: throw_no_outcome)
  have i_bound: "i < length (query_opening_budgets budgets)"
    using Suc.prems(1) by simp
  have stage_controlled:
    "controlled_ro_program (query_opening_budgets budgets ! i)
      (query_opening_stage A i raw)"
    using controlled i_bound
    unfolding staged_adversary_controlled_def
    by blast
  have challenge_state: "PState s1 = PState query_state"
    using receive_query_index_challenge_outcome[OF challenge_out]
    by simp
  have stage_state: "PState s2 = PState s1"
    using controlled_stage_outcome_fields[OF stage_controlled stage_out]
    by simp
  have record_out':
    "Some ((), s3) \<in>
      set_pmf ((ro_record_staged_messages chunk) s2)"
    using record_out assert_eq by simp
  have record_props:
    "ro_absorb_lookup_chain s3 (PState s2) chunk (PState s3) \<and>
      s2 \<le> s3"
    by (rule ro_record_staged_messages_absorb_lookup_chain[OF record_out'])
  have tail_bound:
    "Suc i + n \<le> length (query_opening_budgets budgets)"
    using Suc.prems(1) by simp
  have tail_props: "s3 \<le> t"
    using ro_checked_staged_query_program_with_witnesses_outcome[
        OF controlled tail_bound rest_out]
    by blast
  show ?case
  proof (cases j)
    case 0
    then show ?thesis
      unfolding query_states_eq chunks_eq
      by simp
  next
    case (Suc k)
    have k_bound: "k < n"
      using Suc.prems(3) unfolding Suc by simp
    have tail_chain:
      "ro_absorb_lookup_chain t (PState s3)
        (List.concat (take k chunks_tail))
        (PState (query_states_tail ! k))"
      by (rule Suc.IH[OF tail_bound rest_out k_bound])
    have head_chain:
      "ro_absorb_lookup_chain t (PState query_state) chunk (PState s3)"
    proof -
      have lifted:
        "ro_absorb_lookup_chain t (PState s2) chunk (PState s3)"
        by (rule ro_absorb_lookup_chain_mono[
              OF conjunct1[OF record_props] tail_props])
      show ?thesis
        using lifted challenge_state stage_state by simp
    qed
    have combined:
      "ro_absorb_lookup_chain t (PState query_state)
        (chunk @ List.concat (take k chunks_tail))
        (PState (query_states_tail ! k))"
      by (rule ro_absorb_lookup_chain_append[OF head_chain tail_chain])
    show ?thesis
      unfolding query_states_eq chunks_eq Suc
      using combined by simp
  qed
qed

lemma ro_staged_first_trace_fri_root_prefix_program_chain:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
    and nonempty: "0 < ceil_log clength"
    and outcome:
      "Some (((fr, trace_bs, first_root), prefix_state), t) \<in>
        set_pmf
          ((ro_staged_first_trace_fri_root_prefix_program A) s)"
  shows
    "trace_bs = [] \<and> prefix_state = t \<and> s \<le> t \<and>
      ro_absorb_lookup_chain t (PState s) [fr, first_root] (PState t) \<and>
      PQueryCounter t = PQueryCounter s"
proof -
  obtain n where rounds_eq: "ceil_log clength = Suc n"
    using nonempty by (cases "ceil_log clength") auto
  from outcome obtain s1 s2 s3 s4 where
    root_out: "Some (fr,s1) \<in> set_pmf ((trace_root_stage A) s)"
    and root_record: "Some ((),s2) \<in> set_pmf ((ro_record_staged_message fr) s1)"
    and first_out: "Some (first_root,s3) \<in> set_pmf ((trace_fri_root_stage A 0 []) s2)"
    and first_record: "Some ((),s4) \<in> set_pmf ((ro_record_staged_message first_root) s3)"
    and result: "trace_bs=[] \<and> prefix_state=s4 \<and> t=s4"
    unfolding ro_staged_first_trace_fri_root_prefix_program_def rounds_eq
    by (auto elim!: set_pmf_bindE)
  have root_controlled:
    "controlled_ro_program (trace_root_budget budgets) (trace_root_stage A)"
    using controlled unfolding staged_adversary_controlled_def by blast
  note root = controlled_recorded_stage_evidence[OF root_controlled root_out root_record]
  have first_controlled:
    "controlled_ro_program (trace_fri_budgets budgets ! 0) (trace_fri_root_stage A 0 [])"
    using controlled wf nonempty
    unfolding staged_adversary_controlled_def staged_budget_wellformed_def by auto
  note first = controlled_recorded_stage_evidence[OF first_controlled first_out first_record]
  note combined = ro_absorb_lookup_chain_compose[OF root(1) first(1)]
  show ?thesis using result combined root(2) first(2) by simp
qed

lemma ro_staged_first_trace_fri_root_prefix_program_zero_chain:
  assumes controlled: "staged_adversary_controlled budgets A"
    and zero: "ceil_log clength = 0"
    and outcome:
      "Some (((fr, trace_bs, first_root), prefix_state), t) \<in>
        set_pmf
          ((ro_staged_first_trace_fri_root_prefix_program A) s)"
  shows
    "trace_bs = [] \<and> first_root = fr \<and> prefix_state = t \<and> s \<le> t \<and>
      ro_absorb_lookup_chain t (PState s) [fr] (PState t) \<and>
      PQueryCounter t = PQueryCounter s"
proof -
  from outcome obtain s1 s2 where
    root_out: "Some (fr,s1) \<in> set_pmf ((trace_root_stage A) s)"
    and root_record: "Some ((),s2) \<in> set_pmf ((ro_record_staged_message fr) s1)"
    and result: "trace_bs=[] \<and> first_root=fr \<and> prefix_state=s2 \<and> t=s2"
    unfolding ro_staged_first_trace_fri_root_prefix_program_def zero
    by (auto elim!: set_pmf_bindE)
  have root_controlled:
    "controlled_ro_program (trace_root_budget budgets) (trace_root_stage A)"
    using controlled unfolding staged_adversary_controlled_def by blast
  show ?thesis
    using controlled_recorded_stage_evidence[OF root_controlled root_out root_record]
      result by auto
qed









lemma ro_checked_staged_transcript_program_with_first_root_outcomeE:
  assumes outcome:
      "Some ((((prefix, prefix_state), data, query_start, raws, query_states),
          attacker_state)) \<in>
        set_pmf
          ((ro_checked_staged_transcript_program_with_first_root_and_query_witnesses
              A)
            s)"
  obtains head_data query_chunks prefix_final where
    "Some ((prefix, prefix_state), prefix_final) \<in>
      set_pmf
        ((ro_staged_first_trace_fri_root_prefix_program A) s)"
    "Some (head_data, query_start) \<in>
      set_pmf
        ((ro_checked_staged_after_first_trace_fri_root_prefix_program A prefix)
          prefix_final)"
    "Some ((raws, query_states, query_chunks), attacker_state) \<in>
      set_pmf
        ((ro_checked_staged_query_program_with_witnesses A
            (staged_trace_fri_roots head_data)
            (staged_composition_fri_roots head_data)
            query_start 0 rounds)
          query_start)"
    "data = head_data\<lparr>staged_query_chunks := query_chunks\<rparr>"
  using outcome
  unfolding
    ro_checked_staged_transcript_program_with_first_root_and_query_witnesses_def
    ro_checked_staged_first_root_query_head_program_def
  by (auto elim!: set_pmf_bindE split: prod.splits)

lemma ro_absorb_lookup_chain_cong_hash_map:
  assumes "HashMap s = HashMap t"
  shows "ro_absorb_lookup_chain s start xs final =
    ro_absorb_lookup_chain t start xs final"
  using assms
  by (induction xs arbitrary: start) auto

lemma ro_absorb_lookup_chain_start_functional_if_clean:
  assumes clean: "\<not> hash_map_output_collision s"
    and left: "ro_absorb_lookup_chain s start_left xs final"
    and right: "ro_absorb_lookup_chain s start_right xs final"
  shows "start_left = start_right"
proof (cases xs)
  case Nil
  then show ?thesis using left right by simp
next
  case (Cons a rest)
  let ?channel = "channel_for_hash_map (HashMap s)"
  let ?leaf = "\<lambda>(st,msg). TranscriptAbsorb st msg"
  let ?node = "\<lambda>(_::unit) child msg. TranscriptAbsorb child msg"
  have maps: "HashMap s = HashMap ?channel"
    by (simp add: channel_for_hash_map_def)
  have first: "lookup_path_certificate ?leaf ?node id (HashMap s) final ()
      (start_left,a) (rev rest)"
    and second: "lookup_path_certificate ?leaf ?node id (HashMap s) final ()
      (start_right,a) (rev rest)"
    using left right Cons
    by (simp_all only: Cons ro_absorb_lookup_chain_cong_hash_map[OF maps]
        ro_absorb_lookup_chain_path_certificate)
  have payload: "(start_left,a) = (start_right,a)"
    by (rule lookup_path_certificate_unique_payload[OF first second])
      (use clean in \<open>auto simp: hash_map_output_collision_def inj_def split: prod.splits\<close>)
  then show ?thesis by simp
qed

lemma ro_checked_staged_query_program_with_witnesses_absorb_lookup_chain:
  assumes controlled: "staged_adversary_controlled budgets A"
    and bound: "i + n \<le> length (query_opening_budgets budgets)"
    and outcome:
      "Some ((raws, query_states, chunks), t) \<in>
        set_pmf
          ((ro_checked_staged_query_program_with_witnesses A trace_roots
              composition_roots query_state i n)
            query_state)"
  shows
    "ro_absorb_lookup_chain t (PState query_state)
        (List.concat chunks) (PState t) \<and>
      query_state \<le> t"
proof -
  have mapped:
    "Some (chunks, t) \<in>
      set_pmf
        ((ro_checked_staged_query_program_with_witnesses A trace_roots
              composition_roots query_state i n \<bind>
            (\<lambda>(raws, query_states, chunks). return chunks))
          query_state)"
  proof (rule set_pmf_bindI, rule outcome)
    show
      "Some (chunks, t) \<in>
        set_pmf
          ((case ((raws, query_states, chunks))
             of (raws, query_states, chunks) \<Rightarrow> return chunks)
            t)"
      by simp
  qed
  have ordinary:
    "Some (chunks, t) \<in>
      set_pmf
        ((ro_checked_staged_query_program A trace_roots
            composition_roots i n)
          query_state)"
    using mapped
      ro_checked_staged_query_program_with_witnesses_projection[
        of A trace_roots composition_roots query_state i n]
    by simp
  show ?thesis
    by (rule ro_checked_staged_query_program_absorb_lookup_chain[
          OF controlled bound ordinary])
qed

lemma ro_checked_staged_after_first_trace_fri_root_prefix_program_fields:
  assumes nonempty: "0 < ceil_log clength"
    and outcome:
    "Some (data, t) \<in>
      set_pmf
        ((ro_checked_staged_after_first_trace_fri_root_prefix_program A
            (fr, trace_bs, first_root))
          s)"
  shows
    "staged_trace_root data = fr \<and>
      (\<exists>roots. staged_trace_fri_roots data = first_root # roots)"
proof -
  obtain n where rounds_eq: "ceil_log clength = Suc n"
    using nonempty by (cases "ceil_log clength") auto
  show ?thesis
    using outcome
    unfolding ro_checked_staged_after_first_trace_fri_root_prefix_program_def
      rounds_eq
    by (auto simp: Let_def elim!: set_pmf_bindE split: prod.splits)
qed

lemma ro_checked_staged_after_first_trace_fri_root_prefix_program_zero_fields:
  assumes zero: "ceil_log clength = 0"
    and outcome:
    "Some (data, t) \<in>
      set_pmf
        ((ro_checked_staged_after_first_trace_fri_root_prefix_program A
            (fr, trace_bs, first_root))
          s)"
  shows
    "staged_trace_root data = fr \<and>
      staged_trace_fri_roots data = [] \<and>
      staged_trace_fri_challenges data = []"
  using outcome
  unfolding ro_checked_staged_after_first_trace_fri_root_prefix_program_def zero
  by (auto simp: Let_def elim!: set_pmf_bindE split: prod.splits)

lemma ro_checked_staged_after_first_trace_fri_root_prefix_program_facts_all_rounds:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
    and outcome: "Some (data,t) \<in> set_pmf
      ((ro_checked_staged_after_first_trace_fri_root_prefix_program A
        (fr,trace_bs,first_root)) s)"
  shows "s \<le> t \<and> PQueryCounter t = PQueryCounter s"
proof -
  let ?R = "\<lambda>(s :: 'f protocol_channel) t.
    s \<le> t \<and> PQueryCounter t = PQueryCounter s"
  have trans: "?R u v \<Longrightarrow> ?R v w \<Longrightarrow> ?R u w" for u v w
    by (auto intro: hash_ext_trans)
  let ?tail = "\<lambda>bs finish. do {
    trace_final \<leftarrow> trace_final_stage A bs;
    ro_record_staged_message trace_final;
    as \<leftarrow> ro_staged_alpha_program (length spec);
    dg \<leftarrow> degree_stage A as;
    ro_record_staged_message dg;
    assert (ceil_log (to_nat dg + 1) \<le> ceil_log (maxDegree + 1));
    (roots,cs) \<leftarrow> ro_staged_composition_fri_program A dg 0
      (ceil_log (to_nat dg + 1)) [];
    final \<leftarrow> composition_final_stage A dg cs;
    ro_record_staged_message final;
    return (finish trace_final as dg roots cs final) }"
  have tail: "Some (x,v) \<in> set_pmf ((?tail bs finish) u) \<Longrightarrow> ?R u v"
    for bs finish x u v
  proof -
    assume out: "Some (x,v) \<in> set_pmf ((?tail bs finish) u)"
    then obtain tf s1 s2 as s3 dg s4 s5 roots cs s6 final s7 where
      tf: "Some (tf,s1) \<in> set_pmf ((trace_final_stage A bs) u)"
      and rtf: "Some ((),s2) \<in> set_pmf ((ro_record_staged_message tf) s1)"
      and alpha: "Some (as,s3) \<in> set_pmf ((ro_staged_alpha_program (length spec)) s2)"
      and degree: "Some (dg,s4) \<in> set_pmf ((degree_stage A as) s3)"
      and rdg: "Some ((),s5) \<in> set_pmf ((ro_record_staged_message dg) s4)"
      and guard: "ceil_log (to_nat dg + 1) \<le> ceil_log (maxDegree + 1)"
      and composition: "Some ((roots,cs),s6) \<in> set_pmf
        ((ro_staged_composition_fri_program A dg 0 (ceil_log (to_nat dg + 1)) []) s5)"
      and final: "Some (final,s7) \<in> set_pmf ((composition_final_stage A dg cs) s6)"
      and rfinal: "Some ((),v) \<in> set_pmf ((ro_record_staged_message final) s7)"
      by (auto simp: assert_def elim!: set_pmf_bindE split: if_splits prod.splits)
    have tf_controlled: "controlled_ro_program (trace_final_budget budgets)
        (trace_final_stage A bs)"
      and dg_controlled: "controlled_ro_program (degree_budget budgets) (degree_stage A as)"
      and final_controlled: "controlled_ro_program (composition_final_budget budgets)
        (composition_final_stage A dg cs)"
      using controlled unfolding staged_adversary_controlled_def by blast+
    have a: "?R u s2"
      using controlled_recorded_stage_evidence[OF tf_controlled tf rtf] by auto
    have b: "?R s2 s3"
      using ro_staged_alpha_program_absorb_lookup_chain[OF alpha]
        ro_staged_alpha_program_query_counter[OF alpha] by blast
    have c: "?R s3 s5"
      using controlled_recorded_stage_evidence[OF dg_controlled degree rdg] by auto
    have bound: "0 + ceil_log (to_nat dg + 1) \<le>
      length (composition_fri_budgets budgets)"
      using wf guard unfolding staged_budget_wellformed_def by simp
    have d: "?R s5 s6"
      using ro_staged_composition_fri_program_absorb_lookup_chain[
        OF controlled bound composition]
        ro_staged_composition_fri_program_query_counter[OF controlled bound composition]
      by blast
    have e: "?R s6 v"
      using controlled_recorded_stage_evidence[OF final_controlled final rfinal] by auto
    show "?R u v" using a b c d e by (meson trans)
  qed
  let ?finish = "\<lambda>trs tbs tf as dg roots cs final.
    \<lparr>staged_trace_root = fr,
     staged_trace_fri_roots = trs,
     staged_trace_fri_challenges = tbs,
     staged_trace_final = tf,
     staged_alphas = as,
     staged_degree = dg,
     staged_composition_fri_roots = roots,
     staged_composition_fri_challenges = cs,
     staged_composition_final = final,
     staged_query_chunks = []\<rparr>"
  show ?thesis
  proof (cases "ceil_log clength")
    case 0
    have program: "ro_checked_staged_after_first_trace_fri_root_prefix_program A
      (fr,trace_bs,first_root) = ?tail [] (?finish [] [])"
      unfolding ro_checked_staged_after_first_trace_fri_root_prefix_program_def
      by (simp add: 0 Let_def)
    show ?thesis by (rule tail) (use outcome in \<open>simp only: program\<close>)
  next
    case (Suc n)
    have program: "ro_checked_staged_after_first_trace_fri_root_prefix_program A
      (fr,trace_bs,first_root) = receive_trace_fri_challenge \<bind> (\<lambda>b.
        ro_staged_trace_fri_program A 1 n (trace_bs @ [b]) \<bind>
          (\<lambda>(trs,tbs). ?tail tbs (?finish (first_root # trs) tbs)))"
      unfolding ro_checked_staged_after_first_trace_fri_root_prefix_program_def
      by (simp add: Suc Let_def)
    from outcome[unfolded program] obtain b s1 trs tbs s2 where
      challenge: "Some (b,s1) \<in> set_pmf (receive_trace_fri_challenge s)"
      and trace: "Some ((trs,tbs),s2) \<in> set_pmf
        ((ro_staged_trace_fri_program A 1 n (trace_bs @ [b])) s1)"
      and after: "Some (data,t) \<in> set_pmf
        ((?tail tbs (?finish (first_root # trs) tbs)) s2)"
      by (elim set_pmf_bindE) (auto split: prod.splits)
    have a: "?R s s1"
      using receive_trace_fri_challenge_outcome[OF challenge]
        receive_trace_fri_challenge_counter_outcome[OF challenge] by auto
    have bound: "1 + n \<le> length (trace_fri_budgets budgets)"
      using wf Suc unfolding staged_budget_wellformed_def by simp
    have b: "?R s1 s2"
      using ro_staged_trace_fri_program_absorb_lookup_chain[OF controlled bound trace]
        ro_staged_trace_fri_program_query_counter[OF controlled bound trace] by blast
    have c: "?R s2 t" by (rule tail[OF after])
    show ?thesis by (rule trans[OF trans[OF a b] c])
  qed
qed

lemma ro_checked_staged_after_first_trace_fri_root_prefix_program_facts:
  assumes nonempty: "0 < ceil_log clength"
    and wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
    and outcome:
      "Some (data, t) \<in>
        set_pmf
          ((ro_checked_staged_after_first_trace_fri_root_prefix_program A
              (fr, trace_bs, first_root))
            s)"
  shows "s \<le> t \<and> PQueryCounter t = PQueryCounter s"
  by (rule ro_checked_staged_after_first_trace_fri_root_prefix_program_facts_all_rounds[
    OF wf controlled outcome])

lemma ro_checked_staged_transcript_program_with_first_root_good_fields:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
    and nonempty: "0 < ceil_log clength"
    and outcome:
      "Some ((((prefix, prefix_state), data, query_start, raws, query_states),
          attacker_state)) \<in>
        set_pmf
          ((ro_checked_staged_transcript_program_with_first_root_and_query_witnesses
              A)
            adversary_initial_state)"
  shows "prefix_state \<le> attacker_state \<and> PQueryCounter query_start = 0"
proof -
  from ro_checked_staged_transcript_program_with_first_root_outcomeE[OF outcome]
  obtain head_data query_chunks prefix_final where
    prefix_out:
      "Some ((prefix, prefix_state), prefix_final) \<in>
        set_pmf
          ((ro_staged_first_trace_fri_root_prefix_program A)
            adversary_initial_state)"
    and after_out:
      "Some (head_data, query_start) \<in>
        set_pmf
          ((ro_checked_staged_after_first_trace_fri_root_prefix_program A prefix)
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
  obtain fr trace_bs first_root where prefix_eq:
    "prefix = (fr, trace_bs, first_root)"
    by (cases prefix) auto
  have prefix_props:
    "prefix_state = prefix_final \<and>
      adversary_initial_state \<le> prefix_final \<and>
      PQueryCounter prefix_final = PQueryCounter adversary_initial_state"
    using ro_staged_first_trace_fri_root_prefix_program_chain[
      OF wf controlled nonempty prefix_out[unfolded prefix_eq]]
    by blast
  have after_props:
    "prefix_final \<le> query_start \<and>
      PQueryCounter query_start = PQueryCounter prefix_final"
    by (rule ro_checked_staged_after_first_trace_fri_root_prefix_program_facts[
      OF nonempty wf controlled after_out[unfolded prefix_eq]])
  have query_ext: "query_start \<le> attacker_state"
    using
      ro_checked_staged_transcript_program_with_first_root_and_query_witnesses_outcome[
        OF wf controlled outcome]
    by blast
  have prefix_ext: "prefix_state \<le> attacker_state"
    using prefix_props after_props query_ext
    by (metis hash_ext_trans)
  have query_counter: "PQueryCounter query_start = 0"
    using prefix_props after_props
    unfolding adversary_initial_state_def
    by simp
  show ?thesis
    using prefix_ext query_counter by blast
qed

lemma ro_checked_staged_transcript_program_with_first_root_map_domain_bound_all_rounds:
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
    "card (fmdom' (HashMap attacker_state)) \<le>
      ro_checked_staged_transcript_hash_query_budget_for budgets"
proof -
  have original_out:
    "Some (data, attacker_state) \<in>
      set_pmf
        ((ro_checked_staged_transcript_program A)
          adversary_initial_state)"
    by (rule
      ro_checked_staged_transcript_program_with_first_root_projection_outcome_all_rounds[
        OF outcome])
  have output_bound:
    "card (hash_map_output_values attacker_state) \<le>
      card (hash_map_output_values adversary_initial_state) +
        ro_checked_staged_transcript_hash_query_budget_for budgets"
    using hash_range_budget_ro_checked_staged_transcript_program[
      OF wf controlled] original_out
    unfolding hash_range_budget_def
    by blast
  have initial_empty:
    "hash_map_output_values adversary_initial_state = {}"
    unfolding adversary_initial_state_def hash_map_output_values_def
    by simp
  have output_bound':
    "card (hash_map_output_values attacker_state) \<le>
      ro_checked_staged_transcript_hash_query_budget_for budgets"
    using output_bound initial_empty by simp
  have domain_output:
    "card (fmdom' (HashMap attacker_state)) \<le>
      card (hash_map_output_values attacker_state)"
    by (rule card_fmdom_le_hash_map_output_values_if_no_collision[OF clean])
  show ?thesis
    using domain_output output_bound' by simp
qed

lemma ro_checked_staged_transcript_program_with_first_root_map_domain_bound:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
    and nonempty: "0 < ceil_log clength"
    and outcome:
      "Some ((((prefix, prefix_state), data, query_start, raws, query_states),
          attacker_state)) \<in>
        set_pmf
          ((ro_checked_staged_transcript_program_with_first_root_and_query_witnesses
              A)
            adversary_initial_state)"
    and clean: "\<not> hash_map_output_collision attacker_state"
  shows
    "card (fmdom' (HashMap attacker_state)) \<le>
      ro_checked_staged_transcript_hash_query_budget_for budgets"
  by (rule ro_checked_staged_transcript_program_with_first_root_map_domain_bound_all_rounds[OF wf controlled outcome clean])

end

end
