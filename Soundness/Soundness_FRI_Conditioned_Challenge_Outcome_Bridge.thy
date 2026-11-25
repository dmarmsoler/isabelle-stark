(*  Title:      Soundness_FRI_Conditioned_Challenge_Outcome_Bridge.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_Conditioned_Challenge_Outcome_Bridge
  imports
  "Evidence_Probability.Supported_State_Iteration"
  "Stark.Staged_Security_Experiment_RO_Verify_Header_Replay" "Stark.Soundness_FRI_First_Root_RO_Prequery_Bridge" "Stark.Soundness_FRI_Conditioned_Challenge_Relation"
  "Stark.Soundness_FRI_Conditioned_Prequery_Header"
begin
setup \<open>Native_Probability_Visibility.restore\<close>

context soundness
begin

lemma controlled_record_challenge_prefix_step:
  fixes stage challenge :: "('f,'f protocol_channel) state_monad"
    and counter :: "'f protocol_channel \<Rightarrow> nat"
    and root b :: "'f"
  assumes controlled: "controlled_ro_program q stage"
    and counter_frame: "\<And>v w.
      (PTraceFriCounter v, PCompositionFriCounter v, PAlphaCounter v, PQueryCounter v) =
      (PTraceFriCounter w, PCompositionFriCounter w, PAlphaCounter w, PQueryCounter w)
      \<Longrightarrow> counter v = counter w"
    and challenge_evidence: "\<And>b v w. Some (b,w) \<in> set_pmf (challenge v) \<Longrightarrow>
      v \<le> w \<and> PState w = PState v \<and> counter w = Suc (counter v) \<and>
      fmlookup (HashMap w) (tag (counter v) (PState v)) = Some b"
    and outcome: "Some ((root,b),u) \<in>
      set_pmf ((stage \<bind> (\<lambda>r. ro_record_staged_message r \<bind>
        (\<lambda>_. challenge \<bind> (\<lambda>c. return (r,c))))) s)"
    and extension: "u \<le> finish"
  shows "counter u = Suc (counter s) \<and>
    ro_absorb_lookup_chain finish (PState s) [root] (PState u) \<and>
    fmlookup (HashMap finish) (tag (counter s) (PState u)) = Some b"
proof -
  have prefix: "fmlookup (HashMap u) (TranscriptAbsorb (PState s) root) =
      Some (PState u) \<and> s \<le> u"
    by (rule controlled_record_challenge_lookup[OF controlled _ outcome])
      (use challenge_evidence in auto)
  from outcome obtain staged sent where
    stage_out: "Some (root,staged) \<in> set_pmf (stage s)"
    and record_out: "Some ((),sent) \<in>
      set_pmf ((ro_record_staged_message root) staged)"
    and challenge_out: "Some (b,u) \<in> set_pmf (challenge sent)"
    by (auto elim!: set_pmf_bindE)
  have framed: "counter sent = counter s"
    by (rule counter_frame)
      (use controlled_stage_outcome_fields[OF controlled stage_out]
        ro_record_staged_message_counter_preserves[OF record_out] in auto)
  have state: "PState u = PState sent"
    and advance: "counter u = Suc (counter sent)"
    and lookup: "fmlookup (HashMap u) (tag (counter sent) (PState sent)) = Some b"
    using challenge_evidence[OF challenge_out] by auto
  have absorb: "fmlookup (HashMap finish) (TranscriptAbsorb (PState s) root) =
      Some (PState u)"
    by (rule hash_extension_lookup[OF conjunct1[OF prefix] extension])
  have tagged: "fmlookup (HashMap finish) (tag (counter s) (PState u)) = Some b"
    using hash_extension_lookup[OF lookup extension] state framed by simp
  show ?thesis using advance framed absorb tagged by simp
qed

lemma ro_staged_trace_fri_program_challenge_prefix:
  assumes controlled: "staged_adversary_controlled budgets A"
    and bound: "i + n \<le> length (trace_fri_budgets budgets)"
    and outcome:
      "Some ((roots, bs'), t) \<in>
        set_pmf ((ro_staged_trace_fri_program A i n bs) s)"
  shows
    "\<exists>sampled.
      bs' = bs @ sampled \<and>
      length roots = n \<and>
      length sampled = n \<and>
      (\<forall>j < n. \<exists>final.
        ro_absorb_lookup_chain t (PState s) (take (Suc j) roots) final \<and>
        fmlookup (HashMap t)
          (TraceFriChallenge (PTraceFriCounter s + j) final) =
          Some (sampled ! j))"
proof (rule spmf_recursive_prefix_evidence[
  where program="ro_staged_trace_fri_program A" and K="length (trace_fri_budgets budgets)"
    and observe=PState and counter=PTraceFriCounter
    and chain=ro_absorb_lookup_chain
    and lookup="\<lambda>t j final b. fmlookup (HashMap t) (TraceFriChallenge j final) = Some b"])
  show "\<And>j acc start rs acc' finish.
    ((rs,acc'),finish) \<in> set_spmf ((ro_staged_trace_fri_program A j 0 acc) start) \<Longrightarrow> rs=[] \<and> acc'=acc"
    by (auto simp: in_set_spmf)
next
  fix j k acc start rs acc' finish
  assume step_bound: "j + Suc k \<le> length (trace_fri_budgets budgets)"
    and step_out: "((rs,acc'),finish) \<in> set_spmf ((ro_staged_trace_fri_program A j (Suc k) acc) start)"
  let ?step = "trace_fri_root_stage A j acc \<bind> (\<lambda>r.
    ro_record_staged_message r \<bind> (\<lambda>_.
      receive_trace_fri_challenge \<bind> (\<lambda>b. return (r,b))))"
  have program: "ro_staged_trace_fri_program A j (Suc k) acc =
    ?step \<bind> (\<lambda>(r,b). ro_staged_trace_fri_program A (Suc j) k (acc@[b]) \<bind>
      (\<lambda>(tail,cs). return (r#tail,cs)))"
    by (simp add: sm_bind_assoc)
  from step_out[unfolded program in_set_spmf] obtain rb mid where
    prefix: "Some (rb,mid) \<in> set_pmf (?step start)"
    and rest: "Some ((rs,acc'),finish) \<in>
      set_pmf ((case rb of (r,b) \<Rightarrow> ro_staged_trace_fri_program A (Suc j) k (acc@[b]) \<bind>
        (\<lambda>(tail,cs). return (r#tail,cs))) mid)"
    by (rule set_pmf_bindE)
  obtain root b where rb: "rb = (root,b)" by (cases rb) auto
  have head: "Some ((root,b),mid) \<in> set_pmf (?step start)"
    using prefix unfolding rb .
  from rest obtain tail where
    tail: "Some ((tail,acc'),finish) \<in>
      set_pmf ((ro_staged_trace_fri_program A (Suc j) k (acc@[b])) mid)"
    and roots: "rs = root#tail"
    unfolding rb by (auto elim!: set_pmf_bindE split: prod.splits)
  have stage_controlled: "controlled_ro_program (trace_fri_budgets budgets ! j)
      (trace_fri_root_stage A j acc)"
    using controlled step_bound unfolding staged_adversary_controlled_def by auto
  have tail_bound: "Suc j + k \<le> length (trace_fri_budgets budgets)"
    using step_bound by simp
  have extension: "mid \<le> finish"
    using ro_staged_trace_fri_program_absorb_lookup_chain[
      OF controlled tail_bound tail] by simp
  have evidence: "PTraceFriCounter mid = Suc (PTraceFriCounter start) \<and>
    ro_absorb_lookup_chain finish (PState start) [root] (PState mid) \<and>
    fmlookup (HashMap finish) (TraceFriChallenge (PTraceFriCounter start) (PState mid)) = Some b"
    by (rule controlled_record_challenge_prefix_step[
      OF stage_controlled _ _ head extension])
      (auto dest: receive_trace_fri_challenge_outcome receive_trace_fri_challenge_counter_outcome)
  show "\<exists>r b u tail. rs=r#tail \<and> PTraceFriCounter u=Suc(PTraceFriCounter start) \<and>
    ((tail,acc'),finish) \<in> set_spmf ((ro_staged_trace_fri_program A (Suc j) k (acc@[b])) u) \<and>
    ro_absorb_lookup_chain finish (PState start) [r] (PState u) \<and>
    fmlookup (HashMap finish) (TraceFriChallenge (PTraceFriCounter start) (PState u)) = Some b"
    using roots tail evidence by (auto simp: in_set_spmf)
next
  show "\<And>u a xs b ys c. ro_absorb_lookup_chain u a xs b \<Longrightarrow>
    ro_absorb_lookup_chain u b ys c \<Longrightarrow> ro_absorb_lookup_chain u a (xs@ys) c"
    by (rule ro_absorb_lookup_chain_append)
next
  show "((roots,bs'),t) \<in> set_spmf ((ro_staged_trace_fri_program A i n bs) s)"
    using outcome by (simp add: in_set_spmf)
next
  show "i+n \<le> length (trace_fri_budgets budgets)" by (rule bound)
qed

lemma ro_staged_composition_fri_program_challenge_prefix:
  assumes controlled: "staged_adversary_controlled budgets A"
    and bound: "i + n \<le> length (composition_fri_budgets budgets)"
    and outcome:
      "Some ((roots, bs'), t) \<in>
        set_pmf
          ((ro_staged_composition_fri_program A dg i n bs) s)"
  shows
    "\<exists>sampled.
      bs' = bs @ sampled \<and>
      length roots = n \<and>
      length sampled = n \<and>
      (\<forall>j < n. \<exists>final.
        ro_absorb_lookup_chain t (PState s) (take (Suc j) roots) final \<and>
        fmlookup (HashMap t)
          (CompositionFriChallenge (PCompositionFriCounter s + j) final) =
          Some (sampled ! j))"
proof (rule spmf_recursive_prefix_evidence[
  where program="ro_staged_composition_fri_program A dg" and K="length (composition_fri_budgets budgets)"
    and observe=PState and counter=PCompositionFriCounter
    and chain=ro_absorb_lookup_chain
    and lookup="\<lambda>t j final b. fmlookup (HashMap t) (CompositionFriChallenge j final) = Some b"])
  show "\<And>j acc start rs acc' finish.
    ((rs,acc'),finish) \<in> set_spmf ((ro_staged_composition_fri_program A dg j 0 acc) start) \<Longrightarrow> rs=[] \<and> acc'=acc"
    by (auto simp: in_set_spmf)
next
  fix j k acc start rs acc' finish
  assume step_bound: "j + Suc k \<le> length (composition_fri_budgets budgets)"
    and step_out: "((rs,acc'),finish) \<in> set_spmf ((ro_staged_composition_fri_program A dg j (Suc k) acc) start)"
  let ?step = "composition_fri_root_stage A dg j acc \<bind> (\<lambda>r.
    ro_record_staged_message r \<bind> (\<lambda>_.
      receive_composition_fri_challenge \<bind> (\<lambda>b. return (r,b))))"
  have program: "ro_staged_composition_fri_program A dg j (Suc k) acc =
    ?step \<bind> (\<lambda>(r,b). ro_staged_composition_fri_program A dg (Suc j) k (acc@[b]) \<bind>
      (\<lambda>(tail,cs). return (r#tail,cs)))"
    by (simp add: sm_bind_assoc)
  from step_out[unfolded program in_set_spmf] obtain rb mid where
    prefix: "Some (rb,mid) \<in> set_pmf (?step start)"
    and rest: "Some ((rs,acc'),finish) \<in>
      set_pmf ((case rb of (r,b) \<Rightarrow> ro_staged_composition_fri_program A dg (Suc j) k (acc@[b]) \<bind>
        (\<lambda>(tail,cs). return (r#tail,cs))) mid)"
    by (rule set_pmf_bindE)
  obtain root b where rb: "rb = (root,b)" by (cases rb) auto
  have head: "Some ((root,b),mid) \<in> set_pmf (?step start)"
    using prefix unfolding rb .
  from rest obtain tail where
    tail: "Some ((tail,acc'),finish) \<in>
      set_pmf ((ro_staged_composition_fri_program A dg (Suc j) k (acc@[b])) mid)"
    and roots: "rs = root#tail"
    unfolding rb by (auto elim!: set_pmf_bindE split: prod.splits)
  have stage_controlled: "controlled_ro_program (composition_fri_budgets budgets ! j)
      (composition_fri_root_stage A dg j acc)"
    using controlled step_bound unfolding staged_adversary_controlled_def by auto
  have tail_bound: "Suc j + k \<le> length (composition_fri_budgets budgets)"
    using step_bound by simp
  have extension: "mid \<le> finish"
    using ro_staged_composition_fri_program_absorb_lookup_chain[
      OF controlled tail_bound tail] by simp
  have evidence: "PCompositionFriCounter mid = Suc (PCompositionFriCounter start) \<and>
    ro_absorb_lookup_chain finish (PState start) [root] (PState mid) \<and>
    fmlookup (HashMap finish) (CompositionFriChallenge (PCompositionFriCounter start) (PState mid)) = Some b"
    by (rule controlled_record_challenge_prefix_step[
      OF stage_controlled _ _ head extension])
      (auto dest: receive_composition_fri_challenge_outcome receive_composition_fri_challenge_counter_outcome)
  show "\<exists>r b u tail. rs=r#tail \<and> PCompositionFriCounter u=Suc(PCompositionFriCounter start) \<and>
    ((tail,acc'),finish) \<in> set_spmf ((ro_staged_composition_fri_program A dg (Suc j) k (acc@[b])) u) \<and>
    ro_absorb_lookup_chain finish (PState start) [r] (PState u) \<and>
    fmlookup (HashMap finish) (CompositionFriChallenge (PCompositionFriCounter start) (PState u)) = Some b"
    using roots tail evidence by (auto simp: in_set_spmf)
next
  show "\<And>u a xs b ys c. ro_absorb_lookup_chain u a xs b \<Longrightarrow>
    ro_absorb_lookup_chain u b ys c \<Longrightarrow> ro_absorb_lookup_chain u a (xs@ys) c"
    by (rule ro_absorb_lookup_chain_append)
next
  show "((roots,bs'),t) \<in> set_spmf ((ro_staged_composition_fri_program A dg i n bs) s)"
    using outcome by (simp add: in_set_spmf)
next
  show "i+n \<le> length (composition_fri_budgets budgets)" by (rule bound)
qed

lemma ro_checked_staged_transcript_program_conditioned_challenge_prefixes:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
    and outcome:
      "Some (data, t) \<in>
        set_pmf
          ((ro_checked_staged_transcript_program A)
            adversary_initial_state)"
  shows
    "length (staged_trace_fri_roots data) = ceil_log clength \<and>
     length (staged_trace_fri_challenges data) = ceil_log clength \<and>
     (\<forall>j < length (staged_trace_fri_roots data). \<exists>final.
       ro_absorb_lookup_chain t (PState adversary_initial_state)
         (staged_trace_root data #
           take (Suc j) (staged_trace_fri_roots data)) final \<and>
       fmlookup (HashMap t) (TraceFriChallenge j final) =
         Some (staged_trace_fri_challenges data ! j)) \<and>
     length (staged_alphas data) = length spec \<and>
     length (staged_composition_fri_roots data) =
       ceil_log (Suc (to_nat (staged_degree data))) \<and>
     length (staged_composition_fri_challenges data) =
       ceil_log (Suc (to_nat (staged_degree data))) \<and>
     (\<forall>j < length (staged_composition_fri_roots data). \<exists>final.
       ro_absorb_lookup_chain t (PState adversary_initial_state)
         (composition_fri_challenge_prefix_messages
           (staged_trace_root data)
           (staged_trace_fri_roots data)
           (staged_trace_final data)
           (staged_alphas data)
           (staged_degree data)
           (staged_composition_fri_roots data) j) final \<and>
       fmlookup (HashMap t) (CompositionFriChallenge j final) =
         Some (staged_composition_fri_challenges data ! j))"
proof -
  obtain fr trace_roots trace_bs trace_final as dg composition_roots
      composition_bs composition_final query_chunks where
    data_eq:
      "data =
        \<lparr>staged_trace_root = fr,
         staged_trace_fri_roots = trace_roots,
         staged_trace_fri_challenges = trace_bs,
         staged_trace_final = trace_final,
         staged_alphas = as,
         staged_degree = dg,
         staged_composition_fri_roots = composition_roots,
         staged_composition_fri_challenges = composition_bs,
         staged_composition_final = composition_final,
         staged_query_chunks = query_chunks\<rparr>"
    by (cases data) auto
  obtain s2 s3 s5 s6 s8 s10 s12 where
    trace_out: "Some ((trace_roots,trace_bs),s3) \<in> set_pmf ((ro_staged_trace_fri_program A 0
      (ceil_log clength) []) s2)"
    and alpha_out: "Some (as,s6) \<in> set_pmf ((ro_staged_alpha_program (length spec)) s5)"
    and composition_out8: "Some ((composition_roots,composition_bs),s10) \<in> set_pmf ((ro_staged_composition_fri_program A dg 0 (ceil_log (to_nat dg + 1)) []) s8)"
    and trace_bound: "0 + ceil_log clength \<le> length (trace_fri_budgets budgets)"
    and composition_bound: "0 + ceil_log (to_nat dg + 1) \<le> length (composition_fri_budgets budgets)"
    and phase0: "ro_absorb_lookup_chain s2 (PState adversary_initial_state) [fr] (PState s2) \<and>
      adversary_initial_state \<le> s2"
    and phase1: "ro_absorb_lookup_chain s3 (PState s2) trace_roots (PState s3) \<and> s2 \<le> s3"
    and phase2: "ro_absorb_lookup_chain s5 (PState s3) [trace_final] (PState s5) \<and> s3 \<le> s5"
    and phase3: "ro_absorb_lookup_chain s6 (PState s5) as (PState s6) \<and> s5 \<le> s6"
    and phase4: "ro_absorb_lookup_chain s8 (PState s6) [dg] (PState s8) \<and> s6 \<le> s8"
    and counter0: "(PTraceFriCounter s2, PCompositionFriCounter s2, PAlphaCounter s2, PQueryCounter s2) =
      (PTraceFriCounter adversary_initial_state, PCompositionFriCounter adversary_initial_state,
      PAlphaCounter adversary_initial_state, PQueryCounter adversary_initial_state)"
    and counter2: "(PTraceFriCounter s5, PCompositionFriCounter s5, PAlphaCounter s5, PQueryCounter s5) =
      (PTraceFriCounter s3, PCompositionFriCounter s3, PAlphaCounter s3, PQueryCounter s3)"
    and counter4: "(PTraceFriCounter s8, PCompositionFriCounter s8, PAlphaCounter s8, PQueryCounter s8) =
      (PTraceFriCounter s6, PCompositionFriCounter s6, PAlphaCounter s6, PQueryCounter s6)"
    and ext_s2: "s2 \<le> t"
    and ext_s3: "s3 \<le> t"
    and ext_s8: "s8 \<le> t"
    and ext_s10: "s10 \<le> t"
    by (rule ro_checked_staged_transcript_program_phase_evidenceE[OF wf controlled outcome])
      (use data_eq in auto)
  obtain s9 where s9_eq: "s9 = s8" by blast
  have composition_out:
    "Some ((composition_roots,composition_bs),s10) \<in> set_pmf
      ((ro_staged_composition_fri_program A dg 0
        (ceil_log (to_nat dg + 1)) []) s9)"
    using composition_out8 s9_eq by simp
  from ro_staged_trace_fri_program_challenge_prefix[
      OF controlled trace_bound trace_out]
  obtain trace_sampled where
    trace_bs_eq: "trace_bs = [] @ trace_sampled"
    and trace_roots_len: "length trace_roots = ceil_log clength"
    and trace_sampled_len: "length trace_sampled = ceil_log clength"
    and trace_prefix:
      "\<forall>j<ceil_log clength. \<exists>final.
        ro_absorb_lookup_chain s3 (PState s2)
          (take (Suc j) trace_roots) final \<and>
        fmlookup (HashMap s3)
          (TraceFriChallenge (PTraceFriCounter s2 + j) final) =
          Some (trace_sampled ! j)"
    by blast
  have trace_bs_sampled: "trace_bs = trace_sampled"
    using trace_bs_eq by simp
  from ro_staged_composition_fri_program_challenge_prefix[
      OF controlled composition_bound composition_out]
  obtain composition_sampled where
    composition_bs_eq: "composition_bs = [] @ composition_sampled"
    and composition_roots_len:
      "length composition_roots = ceil_log (to_nat dg + 1)"
    and composition_sampled_len:
      "length composition_sampled = ceil_log (to_nat dg + 1)"
    and composition_prefix:
      "\<forall>j<ceil_log (to_nat dg + 1). \<exists>final.
        ro_absorb_lookup_chain s10 (PState s9)
          (take (Suc j) composition_roots) final \<and>
        fmlookup (HashMap s10)
          (CompositionFriChallenge
            (PCompositionFriCounter s9 + j) final) =
          Some (composition_sampled ! j)"
    by blast
  have composition_bs_sampled: "composition_bs = composition_sampled"
    using composition_bs_eq by simp
  have alpha_len: "length as = length spec"
    by (rule ro_staged_alpha_program_output_length[OF alpha_out])

  have trace_counters: "PCompositionFriCounter s3 = PCompositionFriCounter s2"
    using ro_staged_trace_fri_program_counters[OF controlled trace_bound trace_out] by simp
  have alpha_counter: "PCompositionFriCounter s6 = PCompositionFriCounter s5"
    using ro_staged_alpha_program_counters[OF alpha_out] by simp
  have trace_start_counter: "PTraceFriCounter s2 = 0"
    using counter0 by simp
  have composition_start_counter: "PCompositionFriCounter s9 = 0"
    using counter0 counter2 counter4 trace_counters alpha_counter s9_eq by auto
  note s3_t = ext_s3
  note s10_t = ext_s10
  have root_chain_t:
    "ro_absorb_lookup_chain t (PState adversary_initial_state) [fr] (PState s2)"
    by (rule ro_absorb_lookup_chain_mono[OF conjunct1[OF phase0] ext_s2])
  note through_trace = ro_absorb_lookup_chain_compose[OF phase0 phase1]
  note through_trace_final = ro_absorb_lookup_chain_compose[OF through_trace phase2]
  note through_alpha = ro_absorb_lookup_chain_compose[OF through_trace_final phase3]
  note through_degree = ro_absorb_lookup_chain_compose[OF through_alpha phase4]
  have precomposition_chain:
    "ro_absorb_lookup_chain t (PState adversary_initial_state)
      (fr # trace_roots @ [trace_final] @ as @ [dg]) (PState s8)"
    using ro_absorb_lookup_chain_mono[OF conjunct1[OF through_degree] ext_s8] by simp

  have trace_result:
      "\<forall>j<length trace_roots. \<exists>final.
        ro_absorb_lookup_chain t (PState adversary_initial_state)
          (fr # take (Suc j) trace_roots) final \<and>
        fmlookup (HashMap t) (TraceFriChallenge j final) =
          Some (trace_bs ! j)"
  proof (intro allI impI)
    fix j
    assume j_bound: "j < length trace_roots"
    have j_round: "j < ceil_log clength"
      using j_bound trace_roots_len by simp
    from trace_prefix j_round obtain final where
      prefix_chain_s3:
        "ro_absorb_lookup_chain s3 (PState s2)
          (take (Suc j) trace_roots) final"
      and lookup_s3:
        "fmlookup (HashMap s3)
          (TraceFriChallenge (PTraceFriCounter s2 + j) final) =
          Some (trace_sampled ! j)"
      by blast
    have prefix_chain_t:
        "ro_absorb_lookup_chain t (PState s2)
          (take (Suc j) trace_roots) final"
      by (rule ro_absorb_lookup_chain_mono[OF prefix_chain_s3 s3_t])
    have chain:
        "ro_absorb_lookup_chain t (PState adversary_initial_state)
          ([fr] @ take (Suc j) trace_roots) final"
      by (rule ro_absorb_lookup_chain_append[OF root_chain_t prefix_chain_t])
    have lookup_t:
        "fmlookup (HashMap t) (TraceFriChallenge j final) =
          Some (trace_bs ! j)"
      using hash_extension_lookup[OF lookup_s3 s3_t]
        trace_start_counter trace_bs_sampled
      by simp
    show "\<exists>final.
        ro_absorb_lookup_chain t (PState adversary_initial_state)
          (fr # take (Suc j) trace_roots) final \<and>
        fmlookup (HashMap t) (TraceFriChallenge j final) =
          Some (trace_bs ! j)"
      apply (rule exI[where x=final])
      apply (rule conjI)
       using chain apply simp
      using lookup_t by simp
  qed

  have composition_result:
      "\<forall>j<length composition_roots. \<exists>final.
        ro_absorb_lookup_chain t (PState adversary_initial_state)
          (composition_fri_challenge_prefix_messages
            fr trace_roots trace_final as dg composition_roots j) final \<and>
        fmlookup (HashMap t) (CompositionFriChallenge j final) =
          Some (composition_bs ! j)"
  proof (intro allI impI)
    fix j
    assume j_bound: "j < length composition_roots"
    have j_round: "j < ceil_log (to_nat dg + 1)"
      using j_bound composition_roots_len by simp
    from composition_prefix j_round obtain final where
      prefix_chain_s10:
        "ro_absorb_lookup_chain s10 (PState s9)
          (take (Suc j) composition_roots) final"
      and lookup_s10:
        "fmlookup (HashMap s10)
          (CompositionFriChallenge
            (PCompositionFriCounter s9 + j) final) =
          Some (composition_sampled ! j)"
      by blast
    have prefix_chain_t:
        "ro_absorb_lookup_chain t (PState s8)
          (take (Suc j) composition_roots) final"
      using ro_absorb_lookup_chain_mono[OF prefix_chain_s10 s10_t] s9_eq
      by simp
    have chain:
        "ro_absorb_lookup_chain t (PState adversary_initial_state)
          ((fr # trace_roots @ [trace_final] @ as @ [dg]) @
            take (Suc j) composition_roots) final"
      by (rule ro_absorb_lookup_chain_append[
        OF precomposition_chain prefix_chain_t])
    have chain':
        "ro_absorb_lookup_chain t (PState adversary_initial_state)
          (composition_fri_challenge_prefix_messages
            fr trace_roots trace_final as dg composition_roots j) final"
      using chain
      unfolding composition_fri_challenge_prefix_messages_def by simp
    have lookup_t:
        "fmlookup (HashMap t) (CompositionFriChallenge j final) =
          Some (composition_bs ! j)"
      using hash_extension_lookup[OF lookup_s10 s10_t]
        composition_start_counter composition_bs_sampled
      by simp
    show "\<exists>final.
        ro_absorb_lookup_chain t (PState adversary_initial_state)
          (composition_fri_challenge_prefix_messages
            fr trace_roots trace_final as dg composition_roots j) final \<and>
        fmlookup (HashMap t) (CompositionFriChallenge j final) =
          Some (composition_bs ! j)"
      using chain' lookup_t by blast
  qed

  show ?thesis
    using trace_roots_len trace_sampled_len trace_bs_sampled trace_result
      alpha_len composition_roots_len composition_sampled_len
      composition_bs_sampled composition_result data_eq
    by simp
qed

lemma checked_builder_trace_online_bad_imp_conditioned_relation_active:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
    and outcome:
      "Some (data, t) \<in>
        set_pmf
          ((ro_checked_staged_transcript_program A)
            adversary_initial_state)"
    and clean: "\<not> hash_map_output_collision t"
    and no_initial:
      "PState adversary_initial_state \<notin> hash_map_output_values t"
    and hit:
      "\<exists>j < length (staged_trace_fri_roots data).
        staged_trace_fri_challenges data ! j \<in>
          fri_online_bad_challenges (clength - 1) j t
            (staged_trace_fri_roots data ! j)"
  shows
    "\<exists>x y.
      hash_state_relation_active
        conditioned_trace_fri_bad_challenge_relation (HashMap t) x y"
proof -
  note prefixes = ro_checked_staged_transcript_program_conditioned_challenge_prefixes[
    OF wf controlled outcome]
  let ?roots = "staged_trace_fri_roots data"
  let ?answers = "staged_trace_fri_challenges data"
  from hit obtain j where j: "j < length ?roots"
    and bad: "?answers ! j \<in> fri_online_bad_challenges (clength - 1) j t (?roots ! j)"
    by blast
  let ?prefix = "\<lambda>j. staged_trace_root data # take (Suc j) ?roots"
  obtain final where chain: "ro_absorb_lookup_chain t (PState adversary_initial_state)
      (?prefix j) final"
    and lookup: "fmlookup (HashMap t) (TraceFriChallenge j final) = Some (?answers ! j)"
    using prefixes j by blast
  let ?s = "channel_for_hash_map (HashMap t)"
  have map: "HashMap ?s = HashMap t" by (simp add: channel_for_hash_map_def)
  have chains: "ro_absorb_lookup_chain ?s start xs final =
      ro_absorb_lookup_chain t start xs final" for start xs final
    by (rule ro_absorb_lookup_chain_cong_hash_map[OF map])
  have tables: "conceptual_table ?s = conceptual_table t"
    by (rule ext)+ (rule conceptual_table_cong_hash_map[OF map])
  have bads: "fri_online_bad_challenges d j ?s rt =
      fri_online_bad_challenges d j t rt" for d j rt
    by (simp add: fri_online_bad_challenges_def fri_online_conceptual_layer_def tables)
  have rel: "conditioned_trace_fri_bad_challenge_relation (HashMap t)
      (TraceFriChallenge j final) (?answers ! j)"
    unfolding conditioned_trace_fri_bad_challenge_relation_def Let_def
    apply (intro conjI)
    subgoal using clean by (simp add: hash_map_output_collision_def map)
    subgoal using no_initial by (simp add: hash_map_output_values_def map)
    apply (rule exI[where x="staged_trace_root data"],
      rule exI[where x="?roots"],
      rule exI[where x=final], rule exI[where x=j])
    using prefixes j chain bad
    by (simp add: map chains bads)
  show ?thesis using lookup rel unfolding hash_state_relation_active_def by blast
qed

lemma checked_builder_composition_online_bad_imp_conditioned_relation_active:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
    and outcome:
      "Some (data, t) \<in>
        set_pmf
          ((ro_checked_staged_transcript_program A)
            adversary_initial_state)"
    and clean: "\<not> hash_map_output_collision t"
    and no_initial:
      "PState adversary_initial_state \<notin> hash_map_output_values t"
    and degree_bound: "to_nat (staged_degree data) \<le> maxDegree"
    and hit:
      "\<exists>j < length (staged_composition_fri_roots data).
        staged_composition_fri_challenges data ! j \<in>
          fri_online_bad_challenges (to_nat (staged_degree data)) j t
            (staged_composition_fri_roots data ! j)"
  shows
    "\<exists>x y.
      hash_state_relation_active
        conditioned_composition_fri_bad_challenge_relation (HashMap t) x y"
proof -
  note prefixes = ro_checked_staged_transcript_program_conditioned_challenge_prefixes[
    OF wf controlled outcome]
  let ?roots = "staged_composition_fri_roots data"
  let ?answers = "staged_composition_fri_challenges data"
  from hit obtain j where j: "j < length ?roots"
    and bad: "?answers ! j \<in>
      fri_online_bad_challenges (to_nat (staged_degree data)) j t (?roots ! j)"
    by blast
  let ?prefix = "composition_fri_challenge_prefix_messages
    (staged_trace_root data) (staged_trace_fri_roots data) (staged_trace_final data)
    (staged_alphas data) (staged_degree data) ?roots"
  obtain final where chain: "ro_absorb_lookup_chain t (PState adversary_initial_state)
      (?prefix j) final"
    and lookup: "fmlookup (HashMap t) (CompositionFriChallenge j final) = Some (?answers ! j)"
    using prefixes j by blast
  let ?s = "channel_for_hash_map (HashMap t)"
  have map: "HashMap ?s = HashMap t" by (simp add: channel_for_hash_map_def)
  have chains: "ro_absorb_lookup_chain ?s start xs final =
      ro_absorb_lookup_chain t start xs final" for start xs final
    by (rule ro_absorb_lookup_chain_cong_hash_map[OF map])
  have tables: "conceptual_table ?s = conceptual_table t"
    by (rule ext)+ (rule conceptual_table_cong_hash_map[OF map])
  have bads: "fri_online_bad_challenges d j ?s rt =
      fri_online_bad_challenges d j t rt" for d j rt
    by (simp add: fri_online_bad_challenges_def fri_online_conceptual_layer_def tables)
  have rel: "conditioned_composition_fri_bad_challenge_relation (HashMap t)
      (CompositionFriChallenge j final) (?answers ! j)"
    unfolding conditioned_composition_fri_bad_challenge_relation_def Let_def
    apply (intro conjI)
    subgoal using clean by (simp add: hash_map_output_collision_def map)
    subgoal using no_initial by (simp add: hash_map_output_values_def map)
    apply (rule exI[where x="staged_trace_root data"],
      rule exI[where x="staged_trace_fri_roots data"],
      rule exI[where x="staged_trace_final data"],
      rule exI[where x="staged_alphas data"],
      rule exI[where x="staged_degree data"],
      rule exI[where x="?roots"],
      rule exI[where x=final], rule exI[where x=j])
    using prefixes degree_bound j chain bad
    by (simp add: map chains bads)
  show ?thesis using lookup rel unfolding hash_state_relation_active_def by blast
qed

lemma conditioned_relation_active_imp_bounded_initial_transition:
  assumes active: "\<exists>x y. hash_state_relation_active R M x y"
    and domain: "card (fmdom' M) \<le> L"
  shows
    "hash_state_relation_transition
      (conditioned_fri_relation_bounded L R)
      (HashMap adversary_initial_state) M"
proof -
  from active obtain x y where
    active_xy: "hash_state_relation_active R M x y"
    by blast
  have bounded_active:
      "hash_state_relation_active
        (conditioned_fri_relation_bounded L R) M x y"
    using active_xy domain
    unfolding hash_state_relation_active_def
      conditioned_fri_relation_bounded_def
    by blast
  have inactive_initial:
      "\<not> hash_state_relation_active
        (conditioned_fri_relation_bounded L R)
        (HashMap adversary_initial_state) x y"
    unfolding hash_state_relation_active_def adversary_initial_state_def
    by simp
  show ?thesis
    unfolding hash_state_relation_transition_def
    using bounded_active inactive_initial by blast
qed

lemma checked_builder_trace_online_bad_imp_bounded_relation_transition:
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
    and no_initial:
      "PState adversary_initial_state \<notin>
        hash_map_output_values attacker_state"
    and hit:
      "\<exists>j < length (staged_trace_fri_roots data).
        staged_trace_fri_challenges data ! j \<in>
          fri_online_bad_challenges (clength - 1) j attacker_state
            (staged_trace_fri_roots data ! j)"
  shows
    "hash_state_relation_transition
      (conditioned_fri_relation_bounded
        (ro_checked_staged_transcript_hash_query_budget_for budgets)
        conditioned_trace_fri_bad_challenge_relation)
      (HashMap adversary_initial_state)
      (HashMap attacker_state)"
proof -
  have original_out:
      "Some (data, attacker_state) \<in>
        set_pmf
          ((ro_checked_staged_transcript_program A)
            adversary_initial_state)"
    by (rule
      ro_checked_staged_transcript_program_with_first_root_projection_outcome_all_rounds[
        OF outcome])
  have active:
      "\<exists>x y.
        hash_state_relation_active
          conditioned_trace_fri_bad_challenge_relation
          (HashMap attacker_state) x y"
    by (rule checked_builder_trace_online_bad_imp_conditioned_relation_active[
      OF wf controlled original_out clean no_initial hit])
  have domain:
      "card (fmdom' (HashMap attacker_state)) \<le>
        ro_checked_staged_transcript_hash_query_budget_for budgets"
    by (rule
      ro_checked_staged_transcript_program_with_first_root_map_domain_bound_all_rounds[
        OF wf controlled outcome clean])
  show ?thesis
    by (rule conditioned_relation_active_imp_bounded_initial_transition[
      OF active domain])
qed

lemma checked_builder_composition_online_bad_imp_bounded_relation_transition:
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
    and no_initial:
      "PState adversary_initial_state \<notin>
        hash_map_output_values attacker_state"
    and degree_bound: "to_nat (staged_degree data) \<le> maxDegree"
    and hit:
      "\<exists>j < length (staged_composition_fri_roots data).
        staged_composition_fri_challenges data ! j \<in>
          fri_online_bad_challenges (to_nat (staged_degree data)) j
            attacker_state
            (staged_composition_fri_roots data ! j)"
  shows
    "hash_state_relation_transition
      (conditioned_fri_relation_bounded
        (ro_checked_staged_transcript_hash_query_budget_for budgets)
        conditioned_composition_fri_bad_challenge_relation)
      (HashMap adversary_initial_state)
      (HashMap attacker_state)"
proof -
  have original_out:
      "Some (data, attacker_state) \<in>
        set_pmf
          ((ro_checked_staged_transcript_program A)
            adversary_initial_state)"
    by (rule
      ro_checked_staged_transcript_program_with_first_root_projection_outcome_all_rounds[
        OF outcome])
  have active:
      "\<exists>x y.
        hash_state_relation_active
          conditioned_composition_fri_bad_challenge_relation
          (HashMap attacker_state) x y"
    by (rule
      checked_builder_composition_online_bad_imp_conditioned_relation_active[
        OF wf controlled original_out clean no_initial degree_bound hit])
  have domain:
      "card (fmdom' (HashMap attacker_state)) \<le>
        ro_checked_staged_transcript_hash_query_budget_for budgets"
    by (rule
      ro_checked_staged_transcript_program_with_first_root_map_domain_bound_all_rounds[
        OF wf controlled outcome clean])
  show ?thesis
    by (rule conditioned_relation_active_imp_bounded_initial_transition[
      OF active domain])
qed


lemma ro_checked_staged_transcript_trace_challenge_evidence:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
    and outcome: "Some (data,t) \<in> set_pmf
      (ro_checked_staged_transcript_program A adversary_initial_state)"
  shows "ro_conditioned_trace_challenge_evidence (HashMap t)
      (staged_trace_root data) (staged_trace_fri_roots data)
      (staged_trace_fri_challenges data)"
proof -
  have same: "HashMap (channel_for_hash_map (HashMap t)) = HashMap t"
    by (simp add: channel_for_hash_map_def adversary_initial_state_def)
  note prefix = ro_checked_staged_transcript_program_conditioned_challenge_prefixes[
    OF wf controlled outcome]
  show ?thesis
    using prefix unfolding ro_conditioned_trace_challenge_evidence_def
      ro_absorb_lookup_chain_cong_hash_map[OF same]
    by auto
qed

lemma ro_checked_staged_transcript_composition_challenge_evidence:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
    and outcome: "Some (data,t) \<in> set_pmf
      (ro_checked_staged_transcript_program A adversary_initial_state)"
  shows "ro_conditioned_composition_challenge_evidence (HashMap t)
      (staged_trace_root data) (staged_trace_fri_roots data) (staged_trace_final data)
      (staged_alphas data) (staged_degree data) (staged_composition_fri_roots data)
      (staged_composition_fri_challenges data)"
proof -
  have same: "HashMap (channel_for_hash_map (HashMap t)) = HashMap t"
    by (simp add: channel_for_hash_map_def adversary_initial_state_def)
  note prefix = ro_checked_staged_transcript_program_conditioned_challenge_prefixes[
    OF wf controlled outcome]
  show ?thesis
    using prefix unfolding ro_conditioned_composition_challenge_evidence_def
      ro_absorb_lookup_chain_cong_hash_map[OF same]
    by auto
qed

end

end
