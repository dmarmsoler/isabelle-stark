(*  Title:      Staged_Security_Experiment_RO_Query_List_Future_Count_Product.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Staged_Security_Experiment_RO_Query_List_Future_Count_Product
  imports
  "Stark.Staged_Security_Experiment_RO_Query_List_Actual_Product" "Stark.Soundness_Staged_Query" "Stark.Soundness_FRI_Query_Future_Count"
begin

context soundness
begin

definition ro_query_witnesses_index_set_hit
  :: "nat set \<Rightarrow>
      (('f list \<times> 'f protocol_channel list \<times> 'f list list) \<times>
        'f protocol_channel) option \<Rightarrow> bool"
where
  "ro_query_witnesses_index_set_hit indices out \<longleftrightarrow>
    (case out of
      None \<Rightarrow> False
    | Some ((raws, query_states, chunks), _) \<Rightarrow>
        length query_states = length raws \<and>
        length chunks = length raws \<and>
        set (map (\<lambda>raw. index (to_nat raw)) raws) \<subseteq> indices)"

lemma ro_query_witnesses_index_set_hit_None[simp]:
  "\<not> ro_query_witnesses_index_set_hit indices None"
  unfolding ro_query_witnesses_index_set_hit_def by simp

lemma ro_query_witnesses_index_set_hit_tail:
  assumes hit:
    "ro_query_witnesses_index_set_hit indices
      (Some ((raw # raws, query_state # query_states,
        chunk # chunks), t))"
  shows
    "ro_query_witnesses_index_set_hit indices
      (Some ((raws, query_states, chunks), t))"
  using hit
  unfolding ro_query_witnesses_index_set_hit_def
  by auto

lemma query_index_raw_preimage_envelope_probability_bound:
  assumes subset: "indices \<subseteq> query_sample_space"
  shows
    "real (card (query_index_raw_preimage indices)) / real size \<le>
      real (query_raw_preimage_card_envelope (card indices)) /
        real size"
proof -
  have card_le:
    "card (query_index_raw_preimage indices) \<le>
      query_raw_preimage_card_envelope (card indices)"
    by (rule card_query_index_raw_preimage_le_query_envelope[OF subset])
  show ?thesis
    by (rule real_nat_divide_right_mono[OF card_le])
qed

lemma wp_receive_query_index_challenge_fresh_index_set_le:
  assumes fresh:
      "fmlookup (HashMap s)
        (QueryIndexChallenge (PQueryCounter s) (PState s)) = None"
    and subset: "indices \<subseteq> query_sample_space"
  shows
    "wp_event receive_query_index_challenge
      (\<lambda>out. case out of
        None \<Rightarrow> False
      | Some (raw, _) \<Rightarrow> raw \<in> query_index_raw_preimage indices)
      s \<le>
      real (query_raw_preimage_card_envelope (card indices)) /
        real size"
proof -
  have raw:
    "wp_event receive_query_index_challenge
      (\<lambda>out. case out of
        None \<Rightarrow> False
      | Some (raw, _) \<Rightarrow> raw \<in> query_index_raw_preimage indices)
      s \<le>
      real (card (query_index_raw_preimage indices)) / real size"
    by (rule wp_receive_query_index_challenge_raw_set_le[OF fresh])
  show ?thesis
    by (rule order_trans[OF raw
          query_index_raw_preimage_envelope_probability_bound[OF subset]])
qed

lemma wp_ro_checked_staged_query_program_after_raw_future_count_bound:
  fixes p :: real
  assumes p_le: "p \<le> 1"
    and controlled:
      "controlled_ro_program q (query_opening_stage A i raw)"
    and tail_bound:
      "\<And>next_query_state.
        wp_event
          (ro_checked_staged_query_program_with_witnesses A trace_roots
            composition_roots next_query_state (Suc i) n)
          (ro_query_witnesses_index_set_hit indices)
          next_query_state \<le>
        p ^ (n - (query_future_prequery_count next_query_state + b))"
    and p_nonneg: "0 \<le> p"
  shows
    "wp_event
      (do {
        chunk \<leftarrow> query_opening_stage A i raw;
        assert
          (verifier_query_round_chunk (index (to_nat raw)) trace_roots
            composition_roots chunk);
        ro_record_staged_messages chunk;
        next_query_state \<leftarrow> get;
        (raws, query_states, chunks) \<leftarrow>
          ro_checked_staged_query_program_with_witnesses A trace_roots
            composition_roots next_query_state (Suc i) n;
        return
          (raw # raws, query_state # query_states, chunk # chunks)
      })
      (ro_query_witnesses_index_set_hit indices) s \<le>
    p ^ (n - (query_future_prequery_count s + q + b))"
proof -
  let ?Q = "ro_query_witnesses_index_set_hit indices"
  let ?D = "p ^ (n - (query_future_prequery_count s + q + b))"
  let ?prefix = "do {
    chunk \<leftarrow> query_opening_stage A i raw;
    assert (verifier_query_round_chunk (index (to_nat raw)) trace_roots composition_roots chunk);
    ro_record_staged_messages chunk;
    next_query_state \<leftarrow> get;
    return (chunk,next_query_state)
  }"
  let ?tail = "\<lambda>next_query_state. ro_checked_staged_query_program_with_witnesses A
    trace_roots composition_roots next_query_state (Suc i) n"
  let ?continue = "\<lambda>(chunk,next_query_state). ?tail next_query_state \<bind>
    (\<lambda>(raws,query_states,chunks). return (raw#raws,query_state#query_states,chunk#chunks))"
  have mapped: "wp_event (?continue (chunk,t)) ?Q t \<le> wp_event (?tail t) ?Q t" for chunk t
    apply (simp only: prod.case split_def wp_event_bind_result_map fst_conv snd_conv)
    apply (rule wp_event_mono_on_support)
    by (auto split: option.splits prod.splits dest: ro_query_witnesses_index_set_hit_tail)

  have prefix_count: "next_state=t \<and> query_future_prequery_count t \<le> query_future_prequery_count s+q"
    if out: "Some ((chunk,next_state),t)\<in>set_pmf (?prefix s)" for chunk next_state t
  proof -
    obtain s1 where sampled: "Some (chunk,s1)\<in>set_pmf ((query_opening_stage A i raw) s)"
      and recording: "Some ((),t)\<in>set_pmf ((ro_record_staged_messages chunk) s1)"
      and state: "next_state=t"
      using out by (auto elim!: set_pmf_bindE simp: assert_def split: if_splits)
    have count: "query_future_prequery_count s1\<le>query_future_prequery_count s+q"
      by (rule controlled_ro_program_query_future_prequery_count_bound[OF controlled sampled])
    have preserved: "query_future_prequery_count t=query_future_prequery_count s1"
      by (rule ro_record_staged_messages_query_future_prequery_count_eq[OF recording])
    show ?thesis using count preserved state by simp
  qed
  have bound: "wp_event (?prefix \<bind> ?continue) ?Q s \<le> ?D"
  proof (rule wp_event_bind_le_const[OF _ _ zero_le_power[OF p_nonneg]])
    show "\<not>?Q None" by simp
  next
    fix result t assume out: "Some (result,t)\<in>set_pmf (?prefix s)"
    obtain chunk next_state where result: "result=(chunk,next_state)" by (cases result)
    have state: "next_state=t" and count: "query_future_prequery_count t\<le>query_future_prequery_count s+q"
      using prefix_count[OF out[unfolded result]] by auto
    have tail: "wp_event (?continue result) ?Q t\<le>p^(n-(query_future_prequery_count t+b))"
      unfolding result state by (rule order_trans[OF mapped tail_bound])
    have power: "p^(n-(query_future_prequery_count t+b))\<le>?D"
      by (rule prob_power_nat_diff_antitone[OF p_le _ p_nonneg]) (use count in simp)
    show "wp_event (?continue result) ?Q t\<le>?D" by (rule order_trans[OF tail power])
  qed
  show ?thesis using bound by (simp add: sm_bind_assoc)
qed

lemma wp_ro_checked_staged_query_program_after_raw_not_in_zero:
  assumes raw_not: "raw \<notin> query_index_raw_preimage indices"
  shows
    "wp_event
      (do {
        chunk \<leftarrow> query_opening_stage A i raw;
        assert
          (verifier_query_round_chunk (index (to_nat raw)) trace_roots
            composition_roots chunk);
        ro_record_staged_messages chunk;
        next_query_state \<leftarrow> get;
        (raws, query_states, chunks) \<leftarrow>
          ro_checked_staged_query_program_with_witnesses A trace_roots
            composition_roots next_query_state (Suc i) n;
        return
          (raw # raws, query_state # query_states, chunk # chunks)
      })
      (ro_query_witnesses_index_set_hit indices) s = 0"
proof -
  have impossible:
      "\<not> ro_query_witnesses_index_set_hit indices
        (Some ((raw # raws, query_state # query_states, chunk # chunks), t))"
    for raws query_states chunk chunks t
    using raw_not unfolding ro_query_witnesses_index_set_hit_def
      query_index_raw_preimage_def by auto
  show ?thesis
    unfolding wp_event_zero_iff
    by (intro ballI; rename_tac out; case_tac out;
        auto simp: impossible elim!: set_pmf_bindE split: prod.splits)
qed

lemma wp_ro_checked_staged_query_program_index_set_future_count_bound:
  assumes len_qs: "length qs = n"
    and controlled:
      "\<forall>j < n. \<forall>raw.
        controlled_ro_program (qs ! j)
          (query_opening_stage A (i + j) raw)"
    and subset: "indices \<subseteq> query_sample_space"
  shows
    "wp_event
      (ro_checked_staged_query_program_with_witnesses A trace_roots
        composition_roots s i n)
      (ro_query_witnesses_index_set_hit indices) s \<le>
    (real (query_raw_preimage_card_envelope (card indices)) /
      real size) ^
      (n - (query_future_prequery_count s + sum_list qs))"
  using len_qs controlled subset
proof (induction n arbitrary: i s qs)
  case 0
  then have qs_eq: "qs = []"
    by simp
  show ?case
    unfolding qs_eq
      ro_checked_staged_query_program_with_witnesses.simps
      ro_query_witnesses_index_set_hit_def
    by (simp add: wp_event_def wpsimps)
next
  case (Suc n)
  obtain q qs_tail where qs_eq: "qs = q # qs_tail"
    using Suc.prems(1) by (cases qs) auto
  have len_tail: "length qs_tail = n"
    using Suc.prems(1) unfolding qs_eq by simp
  let ?p =
    "real (query_raw_preimage_card_envelope (card indices)) /
      real size"
  let ?b = "sum_list qs_tail"
  have p_le: "?p \<le> 1"
    by (rule query_sample_space_envelope_fraction_le_one[
          OF Suc.prems(3)])
  have p_nonneg: "0 \<le> ?p" by simp
  have head_control:
    "\<And>raw. controlled_ro_program q (query_opening_stage A i raw)"
  proof -
    fix raw
    show
      "controlled_ro_program q (query_opening_stage A i raw)"
      using Suc.prems(2)[rule_format, of 0 raw]
      unfolding qs_eq
      by simp
  qed
  have tail_control:
    "\<forall>j < n. \<forall>raw.
      controlled_ro_program (qs_tail ! j)
        (query_opening_stage A (Suc i + j) raw)"
  proof (intro allI impI)
    fix j raw
    assume j_lt: "j < n"
    have sj_lt: "Suc j < Suc n"
      using j_lt by simp
    show
      "controlled_ro_program (qs_tail ! j)
        (query_opening_stage A (Suc i + j) raw)"
      using Suc.prems(2)[rule_format, of "Suc j" raw] sj_lt
      unfolding qs_eq
      by simp
  qed
  have tail_bound:
    "\<And>next_query_state.
      wp_event
        (ro_checked_staged_query_program_with_witnesses A trace_roots
          composition_roots next_query_state (Suc i) n)
        (ro_query_witnesses_index_set_hit indices)
        next_query_state \<le>
      ?p ^
        (n -
          (query_future_prequery_count next_query_state +
            sum_list qs_tail))"
  proof -
    fix next_query_state
    show
      "wp_event
        (ro_checked_staged_query_program_with_witnesses A trace_roots
          composition_roots next_query_state (Suc i) n)
        (ro_query_witnesses_index_set_hit indices)
        next_query_state \<le>
      ?p ^
        (n -
          (query_future_prequery_count next_query_state +
            sum_list qs_tail))"
      by (rule Suc.IH[OF len_tail tail_control Suc.prems(3)])
  qed

  let ?H = "\<lambda>out. case out of None \<Rightarrow> False | Some(raw,t) \<Rightarrow> raw \<in> query_index_raw_preimage indices"
  let ?Q = "ro_query_witnesses_index_set_hit indices"
  let ?K = "\<lambda>raw. do {
    chunk \<leftarrow> query_opening_stage A i raw;
    assert (verifier_query_round_chunk (index (to_nat raw)) trace_roots composition_roots chunk);
    ro_record_staged_messages chunk;
    next_query_state \<leftarrow> get;
    (raws, query_states, chunks) \<leftarrow> ro_checked_staged_query_program_with_witnesses A trace_roots
      composition_roots next_query_state (Suc i) n;
    return (raw # raws, s # query_states, chunk # chunks) }"
  let ?cached = "fmlookup (HashMap s) (QueryIndexChallenge (PQueryCounter s) (PState s)) \<noteq> None"
  have step: "wp_event (sm_bind receive_query_index_challenge ?K) ?Q s \<le>
    ?p ^ (Suc n - (query_future_prequery_count s + (q+?b)))"
  proof (rule cached_fresh_credit_step[where cached="?cached" and credit=query_future_prequery_count,
      OF p_nonneg p_le])
    show "\<not> ?Q None" by simp
  next
    fix raw t
    assume out: "Some(raw,t) \<in> set_pmf (receive_query_index_challenge s)"
      and nohit: "\<not> ?H (Some(raw,t))"
    have raw_not: "raw \<notin> query_index_raw_preimage indices" using nohit by simp
    show "wp_event (?K raw) ?Q t = 0"
      by (rule wp_ro_checked_staged_query_program_after_raw_not_in_zero[OF raw_not])
  next
    fix raw t
    assume out: "Some(raw,t) \<in> set_pmf (receive_query_index_challenge s)"
      and hit: "?H (Some(raw,t))"
    have b: "wp_event (?K raw) ?Q t \<le> ?p ^ (n - (query_future_prequery_count t + q + ?b))"
      by (rule wp_ro_checked_staged_query_program_after_raw_future_count_bound[
        OF p_le head_control tail_bound p_nonneg])
    show "wp_event (?K raw) ?Q t \<le> ?p ^ (n - (query_future_prequery_count t + (q+?b)))"
      using b by (simp add: add.assoc)
  next
    fix raw t
    assume "\<not> ?cached" and out: "Some(raw,t) \<in> set_pmf (receive_query_index_challenge s)"
      and "?H (Some(raw,t))"
    show "query_future_prequery_count t \<le> query_future_prequery_count s"
      by (rule receive_query_index_challenge_future_count_le[OF out])
  next
    fix raw t
    assume cached: "?cached" and out: "Some(raw,t) \<in> set_pmf (receive_query_index_challenge s)"
      and "?H (Some(raw,t))"
    obtain old where old: "fmlookup (HashMap s)
      (QueryIndexChallenge (PQueryCounter s) (PState s)) = Some old" using cached by auto
    show "Suc (query_future_prequery_count t) \<le> query_future_prequery_count s"
      by (rule receive_query_index_challenge_known_future_count_Suc_le[OF old out])
  next
    assume fresh: "\<not> ?cached"
    have fresh': "fmlookup (HashMap s)
      (QueryIndexChallenge (PQueryCounter s) (PState s)) = None" using fresh by simp
    show "wp_event receive_query_index_challenge ?H s \<le> ?p"
      by (rule wp_receive_query_index_challenge_fresh_index_set_le[OF fresh' Suc.prems(3)])
  qed
  show ?case
    using step
    by (simp add: qs_eq ro_checked_staged_query_program_with_witnesses.simps Let_def add.assoc)
qed

end

end
