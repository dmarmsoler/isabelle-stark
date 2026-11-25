(*  Title:      Staged_Security_Experiment_RO_Query_State_Bridge.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Staged_Security_Experiment_RO_Query_State_Bridge
  imports
  "Stark.Staged_Security_Experiment_RO_Checked_Replay"
begin

text \<open>Canonical counter contracts belong to the staged programs. Query
counter observations below use their full counter-vector laws; verifier-header
replay imports these contracts. Existing qualified theorem names are retained.\<close>

setup \<open>Sign.root_path #> Sign.add_path "Staged_Security_Experiment_RO_Verify_Header_Replay"\<close>

context soundness
begin

lemma ro_record_staged_message_counter_preserves:
  assumes outcome:
    "Some ((), t) \<in> set_pmf ((ro_record_staged_message x) s)"
  shows
    "PTraceFriCounter t = PTraceFriCounter s \<and>
     PCompositionFriCounter t = PCompositionFriCounter s \<and>
     PAlphaCounter t = PAlphaCounter s \<and>
     PQueryCounter t = PQueryCounter s"
  by (rule ro_record_staged_message_outcome[OF outcome]) simp

lemma controlled_record_challenge_counters:
  fixes stage challenge :: "('f,'f protocol_channel) state_monad"
    and root b :: 'f and s t :: "'f protocol_channel"
    and update :: "(nat \<times> nat \<times> nat \<times> nat) \<Rightarrow> nat \<times> nat \<times>
      nat \<times> nat"
  assumes controlled: "controlled_ro_program q stage"
    and advance: "\<And>b s t. Some (b,t) \<in> set_pmf (challenge s)
      \<Longrightarrow> (PTraceFriCounter t, PCompositionFriCounter t, PAlphaCounter t, PQueryCounter t)
        = update (PTraceFriCounter s, PCompositionFriCounter s, PAlphaCounter s, PQueryCounter s)"
    and outcome: "Some ((root,b),t) \<in>
      set_pmf ((stage \<bind> (\<lambda>r. ro_record_staged_message r \<bind>
        (\<lambda>_. challenge \<bind> (\<lambda>c. return (r,c))))) s)"
  shows "(PTraceFriCounter t, PCompositionFriCounter t, PAlphaCounter t, PQueryCounter t) = update
    (PTraceFriCounter s, PCompositionFriCounter s, PAlphaCounter s, PQueryCounter s)"
proof -
  from outcome obtain staged sent where
    stage_out: "Some (root,staged) \<in> set_pmf (stage s)"
    and record_out: "Some ((),sent) \<in>
      set_pmf ((ro_record_staged_message root) staged)"
    and challenge_out: "Some (b,t) \<in> set_pmf (challenge sent)"
    by (auto elim!: set_pmf_bindE)
  have unchanged: "(PTraceFriCounter sent, PCompositionFriCounter sent, PAlphaCounter sent, PQueryCounter
    sent) = (PTraceFriCounter s, PCompositionFriCounter s, PAlphaCounter s, PQueryCounter s)"
    using controlled_stage_outcome_fields[OF controlled stage_out]
      ro_record_staged_message_counter_preserves[OF record_out] by auto
  show ?thesis using advance[OF challenge_out] unchanged by simp
qed

lemma ro_staged_trace_fri_program_counters:
  assumes controlled: "staged_adversary_controlled budgets A"
    and bound: "i + n \<le> length (trace_fri_budgets budgets)"
    and outcome:
      "Some ((roots, bs'), sent) \<in>
        set_pmf
          ((ro_staged_trace_fri_program A i n bs) builder)"
  shows
    "PTraceFriCounter sent = PTraceFriCounter builder + n \<and>
     PCompositionFriCounter sent = PCompositionFriCounter builder \<and>
     PAlphaCounter sent = PAlphaCounter builder \<and>
     PQueryCounter sent = PQueryCounter builder"
proof -
  let ?R = "\<lambda>rs (s :: 'f protocol_channel) t. PTraceFriCounter t = PTraceFriCounter s + length rs
    \<and>
    PCompositionFriCounter t = PCompositionFriCounter s \<and>
    PAlphaCounter t = PAlphaCounter s \<and> PQueryCounter t = PQueryCounter s"
  let ?step = "\<lambda>j cs. trace_fri_root_stage A j cs \<bind> (\<lambda>r.
    ro_record_staged_message r \<bind> (\<lambda>_.
      receive_trace_fri_challenge \<bind> (\<lambda>b. return (r,b))))"
  have inv: "length roots = n \<and> ?R roots builder sent"
  proof (rule supported_round_invariant
      [where build="ro_staged_trace_fri_program A" and step="?step" and R="?R"
        and L="length (trace_fri_budgets budgets)", OF _ _ _ _ _ bound outcome])
    show "ro_staged_trace_fri_program A j 0 cs = return ([],cs)" for j cs by simp
    show "ro_staged_trace_fri_program A j (Suc m) cs = ?step j cs \<bind> (\<lambda>(r,b).
        ro_staged_trace_fri_program A (Suc j) m (cs @ [b]) \<bind>
          (\<lambda>(rs,cs'). return (r # rs,cs')))" for j m cs
      by (simp add: sm_bind_assoc)
  next
    show "?R [] s s" for s by (simp add: hash_ext_refl)
    show "?R xs s mid \<Longrightarrow> ?R ys mid t \<Longrightarrow> ?R (xs @ ys) s t" for xs ys s mid t
      by (auto simp: add.assoc)
  next
    fix j cs r b s t
    assume index: "j < length (trace_fri_budgets budgets)"
      and step: "Some ((r,b),t) \<in> set_pmf ((?step j cs) s)"
    have controlled_step: "controlled_ro_program (trace_fri_budgets budgets ! j)
        (trace_fri_root_stage A j cs)"
      using controlled index unfolding staged_adversary_controlled_def by blast
    have head: "(PTraceFriCounter t, PCompositionFriCounter t, PAlphaCounter t, PQueryCounter t) =
        (\<lambda>(a,b,c,d). (Suc a,b,c,d)) (PTraceFriCounter s, PCompositionFriCounter s, PAlphaCounter
          s, PQueryCounter s)"
      by (rule controlled_record_challenge_counters[OF controlled_step _ step])
        (use receive_trace_fri_challenge_counter_outcome in auto)
    show "?R [r] s t" using head by auto
  qed
  show ?thesis using inv by simp
qed

lemma ro_staged_alpha_program_counters:
  assumes outcome:
    "Some (as, sent) \<in> set_pmf ((ro_staged_alpha_program n) builder)"
  shows
    "PTraceFriCounter sent = PTraceFriCounter builder \<and>
     PCompositionFriCounter sent = PCompositionFriCounter builder \<and>
     PAlphaCounter sent = PAlphaCounter builder + n \<and>
     PQueryCounter sent = PQueryCounter builder"
  using outcome
proof (induction n arbitrary: as builder sent)
  case 0
  then show ?case
    by simp
next
  case (Suc n)
  from Suc.prems obtain a s1 s2 as_tail where
    challenge_out:
      "Some (a, s1) \<in> set_pmf (receive_alpha_challenge builder)"
    and record_out:
      "Some ((), s2) \<in> set_pmf ((ro_record_staged_message a) s1)"
    and tail_out:
      "Some (as_tail, sent) \<in>
        set_pmf ((ro_staged_alpha_program n) s2)"
    unfolding ro_staged_alpha_program.simps
    by (auto elim!: set_pmf_bindE)
  have challenge_counters:
    "PTraceFriCounter s1 = PTraceFriCounter builder \<and>
     PCompositionFriCounter s1 = PCompositionFriCounter builder \<and>
     PAlphaCounter s1 = Suc (PAlphaCounter builder) \<and>
     PQueryCounter s1 = PQueryCounter builder"
    by (rule receive_alpha_challenge_counter_outcome[OF challenge_out])
  have record_counters:
    "PTraceFriCounter s2 = PTraceFriCounter s1 \<and>
     PCompositionFriCounter s2 = PCompositionFriCounter s1 \<and>
     PAlphaCounter s2 = PAlphaCounter s1 \<and>
     PQueryCounter s2 = PQueryCounter s1"
    by (rule ro_record_staged_message_counter_preserves[OF record_out])
  have tail_counters:
    "PTraceFriCounter sent = PTraceFriCounter s2 \<and>
     PCompositionFriCounter sent = PCompositionFriCounter s2 \<and>
     PAlphaCounter sent = PAlphaCounter s2 + n \<and>
     PQueryCounter sent = PQueryCounter s2"
    by (rule Suc.IH[OF tail_out])
  show ?case
    using challenge_counters record_counters tail_counters
    by simp
qed

lemma ro_staged_composition_fri_program_counters:
  assumes controlled: "staged_adversary_controlled budgets A"
    and bound: "i + n \<le> length (composition_fri_budgets budgets)"
    and outcome:
      "Some ((roots, bs'), sent) \<in>
        set_pmf
          ((ro_staged_composition_fri_program A dg i n bs) builder)"
  shows
    "PTraceFriCounter sent = PTraceFriCounter builder \<and>
     PCompositionFriCounter sent = PCompositionFriCounter builder + n \<and>
     PAlphaCounter sent = PAlphaCounter builder \<and>
     PQueryCounter sent = PQueryCounter builder"
proof -
  let ?R = "\<lambda>rs (s :: 'f protocol_channel) t. PTraceFriCounter t = PTraceFriCounter s \<and>
    PCompositionFriCounter t = PCompositionFriCounter s + length rs \<and>
    PAlphaCounter t = PAlphaCounter s \<and> PQueryCounter t = PQueryCounter s"
  let ?step = "\<lambda>j cs. composition_fri_root_stage A dg j cs \<bind> (\<lambda>r.
    ro_record_staged_message r \<bind> (\<lambda>_.
      receive_composition_fri_challenge \<bind> (\<lambda>b. return (r,b))))"
  have inv: "length roots = n \<and> ?R roots builder sent"
  proof (rule supported_round_invariant
      [where build="ro_staged_composition_fri_program A dg" and step="?step" and R="?R"
        and L="length (composition_fri_budgets budgets)", OF _ _ _ _ _ bound outcome])
    show "ro_staged_composition_fri_program A dg j 0 cs = return ([],cs)" for j cs by simp
    show "ro_staged_composition_fri_program A dg j (Suc m) cs = ?step j cs \<bind> (\<lambda>(r,b).
        ro_staged_composition_fri_program A dg (Suc j) m (cs @ [b]) \<bind>
          (\<lambda>(rs,cs'). return (r # rs,cs')))" for j m cs
      by (simp add: sm_bind_assoc)
  next
    show "?R [] s s" for s by (simp add: hash_ext_refl)
    show "?R xs s mid \<Longrightarrow> ?R ys mid t \<Longrightarrow> ?R (xs @ ys) s t" for xs ys s mid t
      by (auto simp: add.assoc)
  next
    fix j cs r b s t
    assume index: "j < length (composition_fri_budgets budgets)"
      and step: "Some ((r,b),t) \<in> set_pmf ((?step j cs) s)"
    have controlled_step: "controlled_ro_program (composition_fri_budgets budgets ! j)
        (composition_fri_root_stage A dg j cs)"
      using controlled index unfolding staged_adversary_controlled_def by blast
    have head: "(PTraceFriCounter t, PCompositionFriCounter t, PAlphaCounter t, PQueryCounter t) =
        (\<lambda>(a,b,c,d). (a,Suc b,c,d)) (PTraceFriCounter s, PCompositionFriCounter s, PAlphaCounter
          s, PQueryCounter s)"
      by (rule controlled_record_challenge_counters[OF controlled_step _ step])
        (use receive_composition_fri_challenge_counter_outcome in auto)
    show "?R [r] s t" using head by auto
  qed
  show ?thesis using inv by simp
qed

end

setup \<open>Sign.root_path #> Sign.add_path "Staged_Security_Experiment_RO_Query_State_Bridge"\<close>

context soundness
begin

lemma ro_staged_trace_fri_program_query_counter:
  assumes controlled: "staged_adversary_controlled budgets A"
    and bound: "i + n \<le> length (trace_fri_budgets budgets)"
    and outcome:
      "Some ((roots, bs'), t) \<in>
        set_pmf
          ((ro_staged_trace_fri_program A i n bs) s)"
  shows "PQueryCounter t = PQueryCounter s"
  using ro_staged_trace_fri_program_counters[OF controlled bound outcome]
  by simp

lemma ro_staged_alpha_program_query_counter:
  assumes outcome:
    "Some (as, t) \<in> set_pmf ((ro_staged_alpha_program n) s)"
  shows "PQueryCounter t = PQueryCounter s"
  using ro_staged_alpha_program_counters[OF outcome]
  by simp

lemma ro_staged_composition_fri_program_query_counter:
  assumes controlled: "staged_adversary_controlled budgets A"
    and bound: "i + n \<le> length (composition_fri_budgets budgets)"
    and outcome:
      "Some ((roots, bs'), t) \<in>
        set_pmf
          ((ro_staged_composition_fri_program A dg i n bs) s)"
  shows "PQueryCounter t = PQueryCounter s"
  using ro_staged_composition_fri_program_counters[OF controlled bound outcome]
  by simp

end

end
