(*  Title:      Staged_Security_Experiment_RO_Query_List_Actual_Product.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Staged_Security_Experiment_RO_Query_List_Actual_Product
  imports
  "Stark.Staged_Security_Experiment_RO_Checked_Replay" "Stark.Staged_Security_Experiment_Composition" "Stark.Soundness_FRI_Query_List_Prequery"
  "Evidence_Probability.Supported_State_Iteration"
begin

setup \<open>Native_Probability_Visibility.restore\<close>

context soundness
begin

primrec ro_checked_staged_query_program_with_witnesses
  :: "'f staged_adversary \<Rightarrow> 'f list \<Rightarrow> 'f list \<Rightarrow> 'f protocol_channel \<Rightarrow>
      nat \<Rightarrow> nat \<Rightarrow>
      ('f list \<times> 'f protocol_channel list \<times> 'f list list,
       'f protocol_channel) state_monad"
where
  "ro_checked_staged_query_program_with_witnesses A trace_roots
      composition_roots query_state i 0 = return ([], [], [])"
| "ro_checked_staged_query_program_with_witnesses A trace_roots
      composition_roots query_state i (Suc n) =
    do {
      raw \<leftarrow> receive_query_index_challenge;
      let idx = index (to_nat raw);
      chunk \<leftarrow> query_opening_stage A i raw;
      assert
        (verifier_query_round_chunk idx trace_roots composition_roots chunk);
      ro_record_staged_messages chunk;
      next_query_state \<leftarrow> get;
      (raws, query_states, chunks) \<leftarrow>
        ro_checked_staged_query_program_with_witnesses A trace_roots
          composition_roots next_query_state (Suc i) n;
      return (raw # raws, query_state # query_states, chunk # chunks)
    }"

definition ro_query_witnesses_raws_fresh_hit
  :: "'f list \<Rightarrow>
      (('f list \<times> 'f protocol_channel list \<times> 'f list list) \<times>
        'f protocol_channel) option \<Rightarrow> bool"
where
  "ro_query_witnesses_raws_fresh_hit raws out \<longleftrightarrow>
    (case out of
      None \<Rightarrow> False
    | Some ((raws', query_states, chunks), _) \<Rightarrow>
        raws' = raws \<and>
        length query_states = length raws \<and>
        length chunks = length raws \<and>
        (\<forall>j < length raws.
          fmlookup (HashMap (query_states ! j))
            (QueryIndexChallenge
              (PQueryCounter (query_states ! j))
              (PState (query_states ! j))) = None))"

definition ro_query_witnesses_query_index_list_fresh_hit
  :: "nat list set \<Rightarrow>
      (('f list \<times> 'f protocol_channel list \<times> 'f list list) \<times>
        'f protocol_channel) option \<Rightarrow> bool"
where
  "ro_query_witnesses_query_index_list_fresh_hit Q out \<longleftrightarrow>
    (\<exists>raws \<in> query_index_raw_list_preimage Q.
      ro_query_witnesses_raws_fresh_hit raws out)"

lemma ro_query_witnesses_raws_fresh_hit_None[simp]:
  "\<not> ro_query_witnesses_raws_fresh_hit raws None"
  unfolding ro_query_witnesses_raws_fresh_hit_def by simp

lemma ro_query_witnesses_query_index_list_fresh_hitI:
  assumes raw_in: "raws \<in> query_index_raw_list_preimage Q"
    and hit: "ro_query_witnesses_raws_fresh_hit raws out"
  shows "ro_query_witnesses_query_index_list_fresh_hit Q out"
  using raw_in hit
  unfolding ro_query_witnesses_query_index_list_fresh_hit_def by blast

lemma ro_query_witnesses_raws_fresh_hit_tail:
  assumes hit:
    "ro_query_witnesses_raws_fresh_hit (raw # raws)
      (Some ((raw' # raws', query_state # query_states,
        chunk # chunks), t))"
  shows
    "ro_query_witnesses_raws_fresh_hit raws
      (Some ((raws', query_states, chunks), t))"
  using hit unfolding ro_query_witnesses_raws_fresh_hit_def
  by auto

lemma wp_receive_query_index_challenge_fresh_singleton_raw_bound:
  "wp_event receive_query_index_challenge
    (\<lambda>out. case out of
      None \<Rightarrow> False
    | Some (raw', _) \<Rightarrow>
        fmlookup (HashMap s)
          (QueryIndexChallenge (PQueryCounter s) (PState s)) = None \<and>
        raw' = raw)
    s \<le> 1 / real size"
proof (cases "fmlookup (HashMap s)
    (QueryIndexChallenge (PQueryCounter s) (PState s)) = None")
  case True
  show ?thesis
    by (rule order_trans[OF wp_event_mono
      wp_receive_query_index_challenge_raw_set_le[OF True, where B="{raw}", simplified]])
      (auto split: option.splits prod.splits)
next
  case False
  show ?thesis
    by (rule order_trans[OF wp_event_mono[where Q="\<lambda>_. False"]])
      (use False in \<open>auto split: option.splits prod.splits\<close>)
qed

lemma wp_ro_checked_staged_query_program_with_witnesses_after_raw_bound:
  assumes tail_bound:
    "\<And>next_query_state.
      wp_event
        (ro_checked_staged_query_program_with_witnesses A trace_roots
          composition_roots next_query_state (Suc i) n)
        (ro_query_witnesses_raws_fresh_hit raws) next_query_state \<le> D"
  shows
    "wp_event
      (do {
        chunk \<leftarrow> query_opening_stage A i raw;
        assert
          (verifier_query_round_chunk (index (to_nat raw)) trace_roots
            composition_roots chunk);
        ro_record_staged_messages chunk;
        next_query_state \<leftarrow> get;
        (raws', query_states, chunks) \<leftarrow>
          ro_checked_staged_query_program_with_witnesses A trace_roots
            composition_roots next_query_state (Suc i) n;
        return
          (raw # raws', query_state # query_states, chunk # chunks)
      })
      (ro_query_witnesses_raws_fresh_hit (raw # raws)) s \<le> D"
proof -
  have D_nonneg: "0 \<le> D"
    by (rule order_trans[OF wp_event_nonneg tail_bound[of s]])
  let ?Q = "ro_query_witnesses_raws_fresh_hit (raw # raws)"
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
    (\<lambda>(raws',query_states,chunks).
      return (raw#raws',query_state#query_states,chunk#chunks))"
  have mapped: "wp_event (?continue (chunk,t)) ?Q t \<le>
      wp_event (?tail t) (ro_query_witnesses_raws_fresh_hit raws) t" for chunk t
    apply (simp only: prod.case split_def wp_event_bind_result_map fst_conv snd_conv)
    apply (rule wp_event_mono_on_support)
    by (auto split: option.splits prod.splits dest: ro_query_witnesses_raws_fresh_hit_tail)
  have prefix_state: "next_state=t"
    if out: "Some ((chunk,next_state),t)\<in>set_pmf (?prefix s)" for chunk next_state t
    using out by (auto elim!: set_pmf_bindE simp: assert_def split: if_splits)
  have bound: "wp_event (?prefix \<bind> ?continue) ?Q s \<le> D"
  proof (rule wp_event_bind_le_const[OF _ _ D_nonneg])
    show "\<not>?Q None" by simp
  next
    fix result t assume out: "Some (result,t)\<in>set_pmf (?prefix s)"
    obtain chunk next_state where result: "result=(chunk,next_state)" by (cases result)
    have state: "next_state=t"
      by (rule prefix_state[OF out[unfolded result]])
    show "wp_event (?continue result) ?Q t\<le>D"
      unfolding result state by (rule order_trans[OF mapped tail_bound])
  qed
  show ?thesis using bound by (simp add: sm_bind_assoc)
qed

lemma wp_ro_checked_staged_query_program_with_witnesses_raws_fresh_bound:
  assumes len_raws: "length raws = n"
  shows
    "wp_event
      (ro_checked_staged_query_program_with_witnesses A trace_roots
        composition_roots s i n)
      (ro_query_witnesses_raws_fresh_hit raws) s \<le>
      (1 / real size) ^ n"
  using len_raws
proof (induction n arbitrary: i s raws)
  case 0
  then show ?case
    unfolding ro_query_witnesses_raws_fresh_hit_def
    by (simp add: wp_event_def)
next
  case (Suc n)
  obtain raw raws_tail where raws_eq: "raws = raw # raws_tail"
    by (rule list_length_SucE[OF Suc.prems])
  have len_tail: "length raws_tail = n"
    using Suc.prems unfolding raws_eq by simp
  let ?Head = "\<lambda>out. case out of None \<Rightarrow> False | Some (raw', _) \<Rightarrow>
    fmlookup (HashMap s) (QueryIndexChallenge (PQueryCounter s) (PState s)) = None \<and>
    raw' = raw"
  let ?Q = "ro_query_witnesses_raws_fresh_hit (raw # raws_tail)"
  let ?D = "(1 / real size) ^ n"
  let ?after = "\<lambda>raw'. do {
    chunk \<leftarrow> query_opening_stage A i raw';
    assert (verifier_query_round_chunk (index (to_nat raw')) trace_roots composition_roots chunk);
    ro_record_staged_messages chunk;
    next_query_state \<leftarrow> get;
    (raws',query_states,chunks) \<leftarrow> ro_checked_staged_query_program_with_witnesses A
      trace_roots composition_roots next_query_state (Suc i) n;
    return (raw'#raws',s#query_states,chunk#chunks)
  }"
  have D_nonneg: "0 \<le> ?D" by simp
  have head_bound: "wp_event receive_query_index_challenge ?Head s \<le> 1 / real size"
    by (rule wp_receive_query_index_challenge_fresh_singleton_raw_bound)
  have no_head: "wp_event (?after raw') ?Q query_state = 0"
    if not_head: "\<not> ?Head (Some (raw',query_state))" for raw' query_state
  proof -
    have impossible:
        "\<not> ?Q (Some ((raw'#raws',s#query_states,chunk#chunks),t))"
      for raws' query_states chunk chunks t
      using not_head unfolding ro_query_witnesses_raws_fresh_hit_def
      by (auto dest: spec[where x=0])
    show ?thesis
      unfolding wp_event_zero_iff
      by (intro ballI; rename_tac out; case_tac out;
        auto simp: impossible elim!: set_pmf_bindE split: prod.splits)
  qed
  have after_bound: "wp_event (?after raw') ?Q query_state \<le> ?D"
    if head_hit: "?Head (Some (raw',query_state))" for raw' query_state
  proof -
    have raw_eq: "raw'=raw" using head_hit by simp
    show ?thesis
      unfolding raw_eq Let_def
    proof (rule wp_ro_checked_staged_query_program_with_witnesses_after_raw_bound
        [where query_state=s and s=query_state and raws=raws_tail and D="?D"])
      fix next_query_state
      show "wp_event (ro_checked_staged_query_program_with_witnesses A trace_roots
          composition_roots next_query_state (Suc i) n)
        (ro_query_witnesses_raws_fresh_hit raws_tail) next_query_state \<le> ?D"
        by (rule Suc.IH[OF len_tail])
    qed
  qed
  have bind_bound:
      "wp_event (ro_checked_staged_query_program_with_witnesses A trace_roots
          composition_roots s i (Suc n)) ?Q s \<le>
        wp_event receive_query_index_challenge ?Head s * ?D"
    unfolding ro_checked_staged_query_program_with_witnesses.simps Let_def
    by (rule wp_event_bind_bound_by_head_and_cont[OF _ _ _ D_nonneg])
      (use no_head after_bound in auto)
  have product_bound:
      "wp_event receive_query_index_challenge ?Head s * ?D \<le>
        (1 / real size) * ?D"
    by (rule mult_right_mono[OF head_bound]) simp
  show ?case
    unfolding raws_eq power_Suc
    by (rule order_trans[OF bind_bound product_bound])
qed

lemma wp_ro_checked_staged_query_program_with_witnesses_query_index_list_fresh_bound:
  "wp_event
    (ro_checked_staged_query_program_with_witnesses A trace_roots
      composition_roots s i rounds)
    (ro_query_witnesses_query_index_list_fresh_hit Q) s \<le>
    real (card (query_index_raw_list_preimage Q)) *
      (1 / real size) ^ rounds"
  unfolding ro_query_witnesses_query_index_list_fresh_hit_def
  apply (rule order_trans[OF Probability_WP_Bounds.wp_event_finite_UN_bound[
    where C="\<lambda>_. (1 / real size) ^ rounds"]])
  subgoal by simp
  subgoal for raws
    by (rule wp_ro_checked_staged_query_program_with_witnesses_raws_fresh_bound)
      (auto simp: query_index_raw_list_preimage_def)
  subgoal by simp
  done

lemma ro_checked_staged_query_program_with_witnesses_projection:
  "ro_checked_staged_query_program_with_witnesses A trace_roots
      composition_roots query_state i n \<bind>
      (\<lambda>(raws, query_states, chunks). return chunks) =
    ro_checked_staged_query_program A trace_roots composition_roots i n"
proof (induction n arbitrary: i query_state)
  case 0
  then show ?case by (simp add: ro_checked_staged_query_program_with_witnesses_def)
next
  case (Suc n)
  have tail:
    "ro_checked_staged_query_program_with_witnesses A trace_roots composition_roots
        next_query_state (Suc i) n \<bind> (\<lambda>x. return (chunk # snd (snd x))) =
      ro_checked_staged_query_program A trace_roots composition_roots (Suc i) n \<bind>
        (\<lambda>chunks. return (chunk # chunks))" for next_query_state chunk
    by (rule Probability_WP_Bounds.sm_bind_projection[
      where f="\<lambda>x. snd (snd x)" and k="\<lambda>chunks. return (chunk # chunks)"])
      (rule Suc.IH[unfolded split_def])
  show ?case
    by (simp add: Let_def sm_bind_assoc split_def tail sm_bind_get_ignore)
qed

lemma ro_checked_staged_query_program_with_witnesses_outcome:
  assumes controlled: "staged_adversary_controlled budgets A"
    and bound: "i + n \<le> length (query_opening_budgets budgets)"
    and outcome:
      "Some ((raws, query_states, chunks), t) \<in>
        set_pmf
          ((ro_checked_staged_query_program_with_witnesses A trace_roots
              composition_roots s i n)
            s)"
  shows
    "length raws = n \<and>
     length query_states = n \<and>
     length chunks = n \<and>
     s \<le> t \<and>
     PQueryCounter t = PQueryCounter s + n \<and>
     (\<forall>j < n.
       query_states ! j \<le> t \<and>
       PQueryCounter (query_states ! j) = PQueryCounter s + j \<and>
       fmlookup (HashMap t)
         (QueryIndexChallenge
           (PQueryCounter (query_states ! j))
           (PState (query_states ! j))) =
         Some (raws ! j) \<and>
       verifier_query_round_chunk (index (to_nat (raws ! j)))
         trace_roots composition_roots (chunks ! j)) \<and>
     (\<forall>raw \<in> set raws. index (to_nat raw) < clength * scale)"
proof -
  let ?K="length (query_opening_budgets budgets)"
  let ?run="\<lambda>j m c t. j+m\<le>?K \<and>
    Some ((fst (snd c),fst (snd (snd c)),snd (snd (snd c))),t)\<in>set_pmf
      ((ro_checked_staged_query_program_with_witnesses A trace_roots composition_roots (fst c) j m) (fst c))"
  let ?terminal="\<lambda>c t. fst c=t \<and> snd c=([],[],[])"
  let ?edge="\<lambda>j c d. \<exists>raw chunk.
    snd c=(raw#fst (snd d),fst c#fst (snd (snd d)),chunk#snd (snd (snd d))) \<and>
    fst c\<le>fst d \<and> PQueryCounter (fst d)=Suc (PQueryCounter (fst c)) \<and>
    fmlookup (HashMap (fst d)) (QueryIndexChallenge (PQueryCounter (fst c)) (PState (fst c)))=Some raw \<and>
    verifier_query_round_chunk (index (to_nat raw)) trace_roots composition_roots chunk"
  have zero: "?run j 0 c t \<Longrightarrow> ?terminal c t" for j c t
    by (auto simp: ro_checked_staged_query_program_with_witnesses_def)
  have successor: "\<exists>d. ?edge j c d \<and> ?run (Suc j) m d t"
    if run: "?run j (Suc m) c t" for j m c t
  proof -
    obtain u rs qs cs where c: "c=(u,rs,qs,cs)" by (cases c) auto
    obtain raw chunk rs' qs' cs' s1 s2 s_assert s3 where
      challenge_out: "Some(raw,s1)\<in>set_pmf (receive_query_index_challenge u)"
      and stage_out: "Some(chunk,s2)\<in>set_pmf ((query_opening_stage A j raw) s1)"
      and assert_out: "Some((),s_assert)\<in>set_pmf
        ((assert (verifier_query_round_chunk (index (to_nat raw)) trace_roots composition_roots chunk)) s2)"
      and record_out: "Some((),s3)\<in>set_pmf ((ro_record_staged_messages chunk) s_assert)"
      and tail: "Some((rs',qs',cs'),t)\<in>set_pmf
        ((ro_checked_staged_query_program_with_witnesses A trace_roots composition_roots s3 (Suc j) m) s3)"
      and lists: "rs=raw#rs'" "qs=u#qs'" "cs=chunk#cs'"
      using run unfolding c ro_checked_staged_query_program_with_witnesses.simps Let_def
      by (auto elim!: set_pmf_bindE split: prod.splits)
    have checked: "s_assert=s2 \<and>
      verifier_query_round_chunk (index (to_nat raw)) trace_roots composition_roots chunk"
      using assert_out unfolding assert_def
      by (cases "verifier_query_round_chunk (index (to_nat raw)) trace_roots composition_roots chunk")
        (simp_all add: throw_no_outcome)
    have stage: "controlled_ro_program (query_opening_budgets budgets!j) (query_opening_stage A j raw)"
      using controlled run unfolding staged_adversary_controlled_def by auto
    have challenge: "u\<le>s1 \<and> PState s1=PState u \<and> PTranscript s1=PTranscript u \<and>
      fmlookup (HashMap s1) (QueryIndexChallenge (PQueryCounter u) (PState u))=Some raw"
      by (rule receive_query_index_challenge_outcome[OF challenge_out])
    have counter: "PQueryCounter s1=Suc (PQueryCounter u)"
      using receive_query_index_challenge_counter_outcome[OF challenge_out] by simp
    have ext12: "s1\<le>s2"
      using controlled_ro_program_extension[OF stage] stage_out
      unfolding hash_extension_preserving_def by blast
    have counter2: "PQueryCounter s2=PQueryCounter s1"
      using controlled_stage_outcome_fields[OF stage stage_out] by simp
    have record_props: "s2\<le>s3 \<and> PQueryCounter s3=PQueryCounter s2"
      by (rule ro_record_staged_messages_hash_extends_query_counter)
        (use record_out checked in simp)
    have ext13: "s1\<le>s3" by (rule hash_ext_trans[OF ext12]) (use record_props in simp)
    have ext: "u\<le>s3" by (rule hash_ext_trans[OF _ ext13]) (use challenge in simp)
    have lookup: "fmlookup (HashMap s3) (QueryIndexChallenge (PQueryCounter u) (PState u))=Some raw"
      by (rule hash_extension_lookup) (use ext13 challenge in simp_all)
    show ?thesis
      by (intro exI[of _ "(s3,rs',qs',cs')"])
        (use run tail lists checked ext counter counter2 record_props lookup in \<open>auto simp: c\<close>)
  qed
  have initial: "?run i n (s,raws,query_states,chunks) t" using bound outcome by simp
  obtain path where first: "path 0=(s,raws,query_states,chunks)"
    and last: "?terminal (path n) t"
    and edges: "\<And>j. j<n \<Longrightarrow> ?edge (i+j) (path j) (path (Suc j))"
    apply (rule indexed_run_trajectory[where run="?run" and terminal="?terminal" and edge="?edge"
      and i=i and n=n and c="(s,raws,query_states,chunks)" and r=t])
    subgoal by (meson zero)
    subgoal by (meson successor)
    subgoal by (rule initial)
    subgoal by (rule that; assumption)
    done
  let ?S="\<lambda>j. fst (path j)"
  let ?R="\<lambda>j. fst (snd (path j))"
  let ?Q="\<lambda>j. fst (snd (snd (path j)))"
  let ?C="\<lambda>j. snd (snd (snd (path j)))"
  have properties: "?R j=hd (?R j)#?R (Suc j) \<and> ?Q j=?S j#?Q (Suc j) \<and>
      ?C j=hd (?C j)#?C (Suc j) \<and> ?S j\<le>?S (Suc j) \<and>
      PQueryCounter (?S (Suc j))=Suc (PQueryCounter (?S j)) \<and>
      fmlookup (HashMap (?S (Suc j))) (QueryIndexChallenge (PQueryCounter (?S j)) (PState (?S j)))=Some (hd (?R j)) \<and>
      verifier_query_round_chunk (index (to_nat (hd (?R j)))) trace_roots composition_roots (hd (?C j))"
    if "j<n" for j using edges[OF that] by auto
  have raws: "raws=map (\<lambda>j. hd (?R j)) [0..<n]"
    using finite_concat_chain[where F="?R" and piece="\<lambda>j. [hd (?R j)]" and n=n]
      properties first last by auto
  have states: "query_states=map ?S [0..<n]"
    using finite_concat_chain[where F="?Q" and piece="\<lambda>j. [?S j]" and n=n]
      properties first last by auto
  have chunks: "chunks=map (\<lambda>j. hd (?C j)) [0..<n]"
    using finite_concat_chain[where F="?C" and piece="\<lambda>j. [hd (?C j)]" and n=n]
      properties first last by auto
  have extension: "?S j\<le>?S k" if "j\<le>k" "k\<le>n" for j k
    by (rule finite_trajectory_transitive[where R="(\<le>)" and path="?S" and n=n and j=j and k=k])
      (rule hash_ext_refl, meson hash_ext_trans, meson properties, rule that(1), rule that(2))
  have counter: "PQueryCounter (?S j)=PQueryCounter s+j" if "j\<le>n" for j
    using that
  proof (induction j)
    case 0 show ?case by (simp add: first)
  next
    case (Suc j)
    show ?case using Suc properties[of j] by simp
  qed
  have point: "query_states!j\<le>t \<and> PQueryCounter (query_states!j)=PQueryCounter s+j \<and>
      fmlookup (HashMap t) (QueryIndexChallenge (PQueryCounter (query_states!j)) (PState (query_states!j)))=Some (raws!j) \<and>
      verifier_query_round_chunk (index (to_nat (raws!j))) trace_roots composition_roots (chunks!j)"
    if j: "j<n" for j
  proof -
    have persisted: "fmlookup (HashMap t) (QueryIndexChallenge (PQueryCounter (?S j)) (PState (?S j)))=Some (hd (?R j))"
      by (rule hash_extension_lookup)
        (use extension[of "Suc j" n] properties[OF j] last j in auto)
    show ?thesis using extension[of j n] counter[of j] properties[OF j] persisted last j
      by (simp add: raws states chunks)
  qed
  have lengths: "length raws=n \<and> length query_states=n \<and> length chunks=n"
    by (simp add: raws states chunks)
  have ext: "s\<le>t" using extension[of 0 n] first last by simp
  have count: "PQueryCounter t=PQueryCounter s+n" using counter[of n] last by simp
  show ?thesis using lengths ext count point index_less_domain by blast
qed

end

end
