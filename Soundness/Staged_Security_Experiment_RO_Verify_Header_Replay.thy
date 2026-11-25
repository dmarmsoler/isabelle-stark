(*  Title:      Staged_Security_Experiment_RO_Verify_Header_Replay.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Staged_Security_Experiment_RO_Verify_Header_Replay
  imports
  "Stark.Staged_Security_Experiment_RO_Query_Rounds_Replay"
  "Stark.Staged_Security_Experiment_RO_Query_State_Bridge"
  "Stark.RO_Honest_Verifier_Replay"
begin

setup \<open>Sign.root_path #> Sign.add_path "RO_Honest_Verifier_Header_Primitives"\<close>

definition ro_replay_state :: "'f protocol_channel \<Rightarrow> 'f protocol_channel \<Rightarrow> 'f list \<Rightarrow> 'f protocol_channel"
where "ro_replay_state base producer xs = producer\<lparr>HashMap := HashMap base, PTranscript := xs\<rparr>"

lemma ro_replay_state_fields [simp]:
  "HashMap (ro_replay_state base s xs)=HashMap base"
  "PState (ro_replay_state base s xs)=PState s"
  "PTranscript (ro_replay_state base s xs)=xs"
  "PTraceFriCounter (ro_replay_state base s xs)=PTraceFriCounter s"
  "PCompositionFriCounter (ro_replay_state base s xs)=PCompositionFriCounter s"
  "PAlphaCounter (ro_replay_state base s xs)=PAlphaCounter s"
  "PQueryCounter (ro_replay_state base s xs)=PQueryCounter s"
  by (simp_all add: ro_replay_state_def)

context soundness
begin

lemma ro_recorded_scalar_replay:
  assumes out: "Some((),t)\<in>set_pmf((ro_record_staged_message x) s)"
    and ext: "t\<le>base"
  shows "wp protocol_absorb_read Q (ro_replay_state base s (x#rest)) =
    Q (Some(x,ro_replay_state base t rest))"
proof -
  note p=ro_record_staged_message_absorb_lookup_state[OF out]
  note c=ro_record_staged_message_counter_preserves[OF out]
  have key: "fmlookup (HashMap (ro_replay_state base s (x#rest)))
    (TranscriptAbsorb (PState (ro_replay_state base s (x#rest))) x)=Some(PState t)"
    using hash_extension_lookup[OF conjunct1[OF p] ext] by simp
  have eq: "(ro_replay_state base s (x#rest))\<lparr>PState:=PState t,PTranscript:=rest\<rparr> =
    ro_replay_state base t rest"
    using c by (cases s; cases t) (simp add: ro_replay_state_def)
  show ?thesis using protocol_absorb_read_known_wp[OF _ key, where Q=Q] eq by simp
qed

lemma ro_alpha_challenge_replay:
  assumes out: "Some(b,t)\<in>set_pmf(receive_alpha_challenge s)"
    and ext: "t\<le>base"
  shows "wp receive_alpha_challenge Q (ro_replay_state base s xs) =
    Q (Some(b,ro_replay_state base t xs))"
proof -
  note p=receive_alpha_challenge_outcome[OF out]
  note c=receive_alpha_challenge_counter_outcome[OF out]
  have key: "fmlookup (HashMap (ro_replay_state base s xs))
    (AlphaChallenge (PAlphaCounter (ro_replay_state base s xs))
      (PState (ro_replay_state base s xs)))=Some b"
    using hash_extension_lookup[OF conjunct2[OF conjunct2[OF conjunct2[OF p]]] ext] by simp
  have eq: "(ro_replay_state base s xs)\<lparr>PAlphaCounter:=Suc(PAlphaCounter s)\<rparr> =
    ro_replay_state base t xs"
    using p c by (cases s; cases t) (simp add: ro_replay_state_def)
  show ?thesis using receive_alpha_challenge_known_wp[OF key, where Q=Q] eq by simp
qed

lemma ro_alphas_replay:
  assumes out: "Some(as,t)\<in>set_pmf((ro_staged_alpha_program n) s)"
    and ext: "t\<le>base"
  shows "wp (mmap (replicate n ro_alpha_round)) Q (ro_replay_state base s (as@rest)) =
    Q (Some(as,ro_replay_state base t rest))"
  using out ext
proof (induction n arbitrary: s as t base rest Q)
  case 0 then show ?case by (simp add: wp_return)
next
  case (Suc n)
  obtain a s1 s2 tail where
    recv: "Some(a,s1)\<in>set_pmf(receive_alpha_challenge s)"
    and rec: "Some((),s2)\<in>set_pmf((ro_record_staged_message a) s1)"
    and tail: "Some(tail,t)\<in>set_pmf((ro_staged_alpha_program n) s2)"
    and as: "as=a#tail"
    using Suc.prems(1) by (auto elim!: set_pmf_bindE)
  have s2base: "s2\<le>base"
    using ro_staged_alpha_program_absorb_lookup_chain[OF tail] Suc.prems(2)
    by (meson hash_ext_trans)
  have s1base: "s1\<le>base"
    using ro_record_staged_message_absorb_lookup_state[OF rec] s2base
    by (meson hash_ext_trans)
  have step: "wp ro_alpha_round F (ro_replay_state base s (a#xs)) =
    F (Some(a,ro_replay_state base s2 xs))" for F xs
    unfolding ro_alpha_round_def
    by (simp add: wp_bind wp_return Let_def assert_def
      ro_alpha_challenge_replay[OF recv s1base] ro_recorded_scalar_replay[OF rec s2base])
  show ?case
    by (simp add: wp_bind wp_return step Suc.IH[OF tail Suc.prems(2)] as)
qed

end

setup \<open>Sign.root_path #> Sign.add_path "Staged_Security_Experiment_RO_Verify_Header_Replay"\<close>

context soundness
begin

lemma protocol_absorb_read_counter_preserves:
  fixes s t :: "'f protocol_channel"
  assumes outcome: "Some (x, t) \<in> set_pmf (protocol_absorb_read s)"
  shows
    "PTraceFriCounter t = PTraceFriCounter s \<and>
     PCompositionFriCounter t = PCompositionFriCounter s \<and>
     PAlphaCounter t = PAlphaCounter s \<and>
     PQueryCounter t = PQueryCounter s"
proof (cases "PTranscript s")
  case Nil
  then show ?thesis
    using outcome
    unfolding protocol_absorb_read_def assert_def
    by (auto simp: throw_no_Some_set_pmf elim!: set_pmf_bindE)
next
  case (Cons z zs)
  let ?s0 = "s\<lparr>PTranscript := []\<rparr>"
  have s_eq: "s = ?s0\<lparr>PTranscript := z # zs\<rparr>"
    using Cons by simp
  have outcome':
    "Some (x, t) \<in>
      set_pmf (protocol_absorb_read (?s0\<lparr>PTranscript := z # zs\<rparr>))"
    using outcome s_eq by simp
  from protocol_absorb_read_cons_outcome[OF outcome'] obtain h u where
    hash_out:
      "Some (h, u) \<in>
        set_pmf
          ((hash (TranscriptAbsorb (PState ?s0) z))
            (?s0\<lparr>PTranscript := z # zs\<rparr>))"
    and t_eq: "t = u\<lparr>PState := h, PTranscript := zs\<rparr>"
    by blast
  have counters_u:
    "PTraceFriCounter u = PTraceFriCounter s \<and>
     PCompositionFriCounter u = PCompositionFriCounter s \<and>
     PAlphaCounter u = PAlphaCounter s \<and>
     PQueryCounter u = PQueryCounter s"
    using protocol_hash_channel_preserves(3-6)[OF hash_out] s_eq
    by simp
  show ?thesis
    unfolding t_eq using counters_u by simp
qed

lemma controlled_ro_record_staged_message_absorb_read_sync:
  fixes builder staged sent verifier verifier' :: "'f protocol_channel"
    and stage :: "('f, 'f protocol_channel) state_monad"
  assumes controlled: "controlled_ro_program q stage"
    and stage_out:
      "Some (x, staged) \<in> set_pmf (stage builder)"
    and record_out:
      "Some ((), sent) \<in>
        set_pmf ((ro_record_staged_message x) staged)"
    and sent_ext: "sent \<le> verifier"
    and state_eq: "PState verifier = PState builder"
    and transcript_prefix: "PTranscript verifier = x # rest"
    and verifier_out:
      "Some (y, verifier') \<in> set_pmf (protocol_absorb_read verifier)"
  shows
    "y = x \<and>
     PState verifier' = PState sent \<and>
     PTranscript verifier' = rest \<and>
     verifier \<le> verifier' \<and>
     PTraceFriCounter verifier' = PTraceFriCounter verifier \<and>
     PCompositionFriCounter verifier' = PCompositionFriCounter verifier \<and>
     PAlphaCounter verifier' = PAlphaCounter verifier \<and>
     PQueryCounter verifier' = PQueryCounter verifier"
proof -
  have staged_state:
    "PState staged = PState builder"
    using controlled_ro_program_preserves_protocol_fields[OF controlled]
      stage_out
    unfolding protocol_fields_preserving_def by blast
  have lookup_sent:
    "fmlookup (HashMap sent) (TranscriptAbsorb (PState staged) x) =
      Some (PState sent)"
    using ro_record_staged_message_absorb_lookup_state[OF record_out] by blast
  have lookup_verifier:
    "fmlookup (HashMap verifier) (TranscriptAbsorb (PState verifier) x) =
      Some (PState sent)"
  proof -
    have "fmlookup (HashMap verifier)
        (TranscriptAbsorb (PState staged) x) = Some (PState sent)"
      by (rule hash_extension_lookup[OF lookup_sent sent_ext])
    then show ?thesis
      using staged_state state_eq by simp
  qed
  have absorb_props:
    "y = x \<and> PState verifier' = PState sent \<and>
     PTranscript verifier' = rest \<and> verifier \<le> verifier'"
    by (rule protocol_absorb_read_known_nonempty_outcome
        [OF transcript_prefix lookup_verifier verifier_out])
  have counters:
    "PTraceFriCounter verifier' = PTraceFriCounter verifier \<and>
     PCompositionFriCounter verifier' = PCompositionFriCounter verifier \<and>
     PAlphaCounter verifier' = PAlphaCounter verifier \<and>
     PQueryCounter verifier' = PQueryCounter verifier"
    by (rule protocol_absorb_read_counter_preserves[OF verifier_out])
  show ?thesis
    using absorb_props counters by simp
qed

text \<open>One-round replay separates cached challenge lookup and controlled
message recording from recursive transcript transport. The shared round rule
preserves the channel state and four counters; the recursive clients recover
counter totals from their existing builder invariants.\<close>

lemma trace_fri_challenge_replay:
  assumes builder: "Some (b,t) \<in> set_pmf (receive_trace_fri_challenge s)"
    and extension: "t \<le> v"
    and observed: "(PState v, PTraceFriCounter v, PCompositionFriCounter v, PAlphaCounter v,
      PQueryCounter v) = (PState s, PTraceFriCounter s, PCompositionFriCounter s, PAlphaCounter s,
      PQueryCounter s)"
    and verifier: "Some (b',v') \<in> set_pmf (receive_trace_fri_challenge v)"
  shows "b' = b \<and> (PState v', PTraceFriCounter v', PCompositionFriCounter v', PAlphaCounter v',
    PQueryCounter v') = (PState t, PTraceFriCounter t, PCompositionFriCounter t, PAlphaCounter t,
    PQueryCounter t) \<and>
    PTranscript v' = PTranscript v \<and> v \<le> v'"
proof -
  have lookup_t: "fmlookup (HashMap t)
      (TraceFriChallenge (PTraceFriCounter s) (PState s)) = Some b"
    using receive_trace_fri_challenge_outcome[OF builder] by simp
  have lookup_v: "fmlookup (HashMap v)
      (TraceFriChallenge (PTraceFriCounter v) (PState v)) = Some b"
    using hash_extension_lookup[OF lookup_t extension] observed by simp
  have known: "b' = b \<and> PState v' = PState v \<and>
      PTranscript v' = PTranscript v \<and> v \<le> v'"
    by (rule receive_trace_fri_challenge_known_outcome[OF lookup_v verifier])
  show ?thesis
    using known receive_trace_fri_challenge_counter_outcome[OF builder]
      receive_trace_fri_challenge_counter_outcome[OF verifier]
      receive_trace_fri_challenge_outcome[OF builder] observed
    by auto
qed

lemma composition_fri_challenge_replay:
  assumes builder: "Some (b,t) \<in> set_pmf (receive_composition_fri_challenge s)"
    and extension: "t \<le> v"
    and observed: "(PState v, PTraceFriCounter v, PCompositionFriCounter v, PAlphaCounter v,
      PQueryCounter v) = (PState s, PTraceFriCounter s, PCompositionFriCounter s, PAlphaCounter s,
      PQueryCounter s)"
    and verifier: "Some (b',v') \<in> set_pmf (receive_composition_fri_challenge v)"
  shows "b' = b \<and> (PState v', PTraceFriCounter v', PCompositionFriCounter v', PAlphaCounter v',
    PQueryCounter v') = (PState t, PTraceFriCounter t, PCompositionFriCounter t, PAlphaCounter t,
    PQueryCounter t) \<and>
    PTranscript v' = PTranscript v \<and> v \<le> v'"
proof -
  have lookup_t: "fmlookup (HashMap t)
      (CompositionFriChallenge (PCompositionFriCounter s) (PState s)) = Some b"
    using receive_composition_fri_challenge_outcome[OF builder] by simp
  have lookup_v: "fmlookup (HashMap v)
      (CompositionFriChallenge (PCompositionFriCounter v) (PState v)) = Some b"
    using hash_extension_lookup[OF lookup_t extension] observed by simp
  have known: "b' = b \<and> PState v' = PState v \<and>
      PTranscript v' = PTranscript v \<and> v \<le> v'"
    by (rule receive_composition_fri_challenge_known_outcome[OF lookup_v verifier])
  show ?thesis
    using known receive_composition_fri_challenge_counter_outcome[OF builder]
      receive_composition_fri_challenge_counter_outcome[OF verifier]
      receive_composition_fri_challenge_outcome[OF builder] observed
    by auto
qed

lemma controlled_fri_round_replay:
  fixes stage challenge :: "('f, 'f protocol_channel) state_monad"
    and root root' b b' :: "'f"
    and s t v v' :: "'f protocol_channel"
  assumes controlled: "controlled_ro_program q stage"
    and challenge_ext: "\<And>b s t. Some (b,t) \<in> set_pmf (challenge s) \<Longrightarrow> s
      \<le> t"
    and challenge_replay: "\<And>b t s v b' v'.
      Some (b,t) \<in> set_pmf (challenge s) \<Longrightarrow> t \<le> v \<Longrightarrow>
      (PState v, PTraceFriCounter v, PCompositionFriCounter v, PAlphaCounter v, PQueryCounter v) =
        (PState s, PTraceFriCounter s, PCompositionFriCounter s, PAlphaCounter s, PQueryCounter s)
        \<Longrightarrow>
      Some (b',v') \<in> set_pmf (challenge v) \<Longrightarrow>
      b' = b \<and> (PState v', PTraceFriCounter v', PCompositionFriCounter v', PAlphaCounter v',
        PQueryCounter v') = (PState t, PTraceFriCounter t, PCompositionFriCounter t, PAlphaCounter t,
        PQueryCounter t) \<and>
      PTranscript v' = PTranscript v \<and> v \<le> v'"
    and builder: "Some ((root,b),t) \<in>
      set_pmf ((stage \<bind> (\<lambda>r. ro_record_staged_message r \<bind>
        (\<lambda>_. challenge \<bind> (\<lambda>c. return (r,c))))) s)"
    and extension: "t \<le> v"
    and observed: "(PState v, PTraceFriCounter v, PCompositionFriCounter v, PAlphaCounter v,
      PQueryCounter v) = (PState s, PTraceFriCounter s, PCompositionFriCounter s, PAlphaCounter s,
      PQueryCounter s)"
    and prefix: "PTranscript v = root # rest"
    and verifier: "Some ((b',root'),v') \<in>
      set_pmf ((ro_receive_fri_commits_with challenge) v)"
  shows "b' = b \<and> root' = root \<and> (PState v', PTraceFriCounter v', PCompositionFriCounter v',
    PAlphaCounter v', PQueryCounter v') = (PState t, PTraceFriCounter t, PCompositionFriCounter t,
    PAlphaCounter t, PQueryCounter t) \<and>
    PTranscript v' = rest \<and> v \<le> v'"
proof -
  from builder obtain staged sent where
    stage: "Some (root,staged) \<in> set_pmf (stage s)"
    and record_out: "Some ((),sent) \<in>
      set_pmf ((ro_record_staged_message root) staged)"
    and challenge: "Some (b,t) \<in> set_pmf (challenge sent)"
    by (auto elim!: set_pmf_bindE)
  from verifier obtain mid where
    absorb: "Some (root',mid) \<in> set_pmf (protocol_absorb_read v)"
    and read: "Some (b',v') \<in> set_pmf (challenge mid)"
    unfolding ro_receive_fri_commits_with_def by (auto elim!: set_pmf_bindE)
  have sent_ext_t: "sent \<le> t" by (rule challenge_ext[OF challenge])
  have sent_ext_v: "sent \<le> v" by (rule hash_ext_trans[OF sent_ext_t extension])
  have absorb_sync: "root' = root \<and> PState mid = PState sent \<and>
      PTranscript mid = rest \<and> v \<le> mid \<and>
      PTraceFriCounter mid = PTraceFriCounter v \<and>
      PCompositionFriCounter mid = PCompositionFriCounter v \<and>
      PAlphaCounter mid = PAlphaCounter v \<and>
      PQueryCounter mid = PQueryCounter v"
    by (rule controlled_ro_record_staged_message_absorb_read_sync
        [OF controlled stage record_out sent_ext_v _ prefix absorb])
      (use observed in simp)
  have observe_mid: "(PState mid, PTraceFriCounter mid, PCompositionFriCounter mid, PAlphaCounter mid,
    PQueryCounter mid) = (PState sent, PTraceFriCounter sent, PCompositionFriCounter sent, PAlphaCounter
    sent, PQueryCounter sent)"
    using absorb_sync observed controlled_stage_outcome_fields[OF controlled stage]
      ro_record_staged_message_counter_preserves[OF record_out] by auto
  have t_ext_mid: "t \<le> mid"
    by (rule hash_ext_trans[OF extension]) (use absorb_sync in simp)
  have replay: "b' = b \<and> (PState v', PTraceFriCounter v', PCompositionFriCounter v', PAlphaCounter
    v', PQueryCounter v') = (PState t, PTraceFriCounter t, PCompositionFriCounter t, PAlphaCounter t,
    PQueryCounter t) \<and>
      PTranscript v' = PTranscript mid \<and> mid \<le> v'"
    by (rule challenge_replay[OF challenge t_ext_mid observe_mid read])
  have ext: "v \<le> v'"
    by (rule hash_ext_trans) (use absorb_sync replay in auto)
  show ?thesis using absorb_sync replay ext by simp
qed



lemma ro_verify_monad_outcomeE:
  fixes s t :: "'f protocol_channel"
  assumes outcome:
    "Some (result, t) \<in> set_pmf (ro_verify_monad s)"
  obtains fr trace_pairs f_final alphas dg composition_pairs final
      s1 s2 s3 s4 s5 s6 s7 s8 where
    "Some (fr, s1) \<in> set_pmf (protocol_absorb_read s)"
    "Some (trace_pairs, s2) \<in>
      set_pmf
        ((ntimes ro_receive_trace_fri_commits (ceil_log clength))
          s1)"
    "Some (f_final, s3) \<in> set_pmf (protocol_absorb_read s2)"
    "Some (alphas, s4) \<in>
      set_pmf
        ((mmap (replicate (length spec) ro_alpha_round)) s3)"
    "Some (dg, s5) \<in> set_pmf (protocol_absorb_read s4)"
    "Some ((), s6) \<in>
      set_pmf ((assert (to_nat dg \<le> maxDegree)) s5)"
    "Some (composition_pairs, s7) \<in>
      set_pmf
        ((ntimes ro_receive_composition_fri_commits
            (ceil_log (to_nat dg + 1))) s6)"
    "Some (final, s8) \<in> set_pmf (protocol_absorb_read s7)"
    "Some (result, t) \<in>
      set_pmf
        ((ntimes
            (ro_verifier_query_round_program fr trace_pairs f_final alphas
              composition_pairs final) rounds) s8)"
  using outcome
  unfolding ro_verify_monad_def
  by (auto elim!: set_pmf_bindE split: prod.splits)

lemma assert_unit_outcomeD:
  assumes outcome: "Some ((), t) \<in> set_pmf ((assert P) s)"
  shows "P" and "t = s"
  using outcome
  unfolding assert_def
  by (cases P; auto simp: throw_no_Some_set_pmf)+

text \<open>A controlled root stage and message recording preserve the counter
observer. The challenge determines one update; the shared builder invariant
composes those updates over the emitted roots.\<close>

lemma ro_staged_trace_fri_program_ro_receive_trace_fri_commits_sync:
  fixes builder sent verifier verifier' :: "'f protocol_channel"
    and rest :: "'f list"
  assumes controlled: "staged_adversary_controlled budgets A"
    and bound: "i + n \<le> length (trace_fri_budgets budgets)"
    and builder_out:
      "Some ((roots, bs'), sent) \<in>
        set_pmf
          ((ro_staged_trace_fri_program A i n bs) builder)"
    and sent_ext: "sent \<le> verifier"
    and state_eq: "PState verifier = PState builder"
    and trace_counter_eq:
      "PTraceFriCounter verifier = PTraceFriCounter builder"
    and composition_counter_eq:
      "PCompositionFriCounter verifier = PCompositionFriCounter builder"
    and alpha_counter_eq:
      "PAlphaCounter verifier = PAlphaCounter builder"
    and query_counter_eq:
      "PQueryCounter verifier = PQueryCounter builder"
    and transcript_prefix: "PTranscript verifier = roots @ rest"
    and verifier_out:
      "Some (pairs, verifier') \<in>
        set_pmf ((ntimes ro_receive_trace_fri_commits n) verifier)"
  shows
    "\<exists>challenges.
      bs' = bs @ challenges \<and>
      pairs = zip challenges roots \<and>
      PState verifier' = PState sent \<and>
      PTranscript verifier' = rest \<and>
      verifier \<le> verifier' \<and>
      PTraceFriCounter verifier' = PTraceFriCounter builder + n \<and>
      PCompositionFriCounter verifier' = PCompositionFriCounter builder \<and>
      PAlphaCounter verifier' = PAlphaCounter builder \<and>
      PQueryCounter verifier' = PQueryCounter builder"
proof -
  let ?observe = "\<lambda>s. (PState s, PTraceFriCounter s, PCompositionFriCounter s, PAlphaCounter s,
    PQueryCounter s)"
  let ?step = "\<lambda>j cs. trace_fri_root_stage A j cs \<bind> (\<lambda>r.
    ro_record_staged_message r \<bind> (\<lambda>_.
      receive_trace_fri_challenge \<bind> (\<lambda>b. return (r,b))))"
  have replay: "\<exists>cs. bs' = bs @ cs \<and> pairs = zip cs roots \<and>
      ?observe verifier' = ?observe sent \<and>
      PTranscript verifier' = rest \<and> verifier \<le> verifier'"
  proof (rule supported_round_replay
      [where build="ro_staged_trace_fri_program A" and step="?step" and
        read="ro_receive_trace_fri_commits"
        and observe="?observe" and stream=PTranscript and extends="(\<le>)"
        and L="length (trace_fri_budgets budgets)",
        OF _ _ hash_ext_refl hash_ext_trans _ _ bound builder_out sent_ext
          _ transcript_prefix verifier_out])
    show "ro_staged_trace_fri_program A j 0 cs = return ([],cs)" for j cs by simp
    show "ro_staged_trace_fri_program A j (Suc m) cs =
        ?step j cs \<bind> (\<lambda>(r,b).
          ro_staged_trace_fri_program A (Suc j) m (cs @ [b]) \<bind>
            (\<lambda>(rs,cs'). return (r # rs,cs')))" for j m cs
      by (simp add: sm_bind_assoc)
  next
    fix j m cs rs cs' s t
    assume bound: "j + m \<le> length (trace_fri_budgets budgets)"
      and outcome: "Some ((rs,cs'),t) \<in>
        set_pmf ((ro_staged_trace_fri_program A j m cs) s)"
    show "s \<le> t"
      using ro_staged_trace_fri_program_absorb_lookup_chain
        [OF controlled bound outcome] by simp
  next
    fix j cs r b s t v v' b' r' rest
    assume index: "j < length (trace_fri_budgets budgets)"
      and step: "Some ((r,b),t) \<in> set_pmf ((?step j cs) s)"
      and extension: "t \<le> v"
      and observed: "?observe v = ?observe s"
      and prefix: "PTranscript v = r # rest"
      and verifier: "Some ((b',r'),v') \<in> set_pmf (ro_receive_trace_fri_commits v)"
    have controlled_step: "controlled_ro_program (trace_fri_budgets budgets ! j)
        (trace_fri_root_stage A j cs)"
      using controlled index unfolding staged_adversary_controlled_def by blast
    show "b' = b \<and> r' = r \<and> ?observe v' = ?observe t \<and>
        PTranscript v' = rest \<and> v \<le> v'"
      by (rule controlled_fri_round_replay
          [OF controlled_step _ trace_fri_challenge_replay step extension
            observed prefix verifier[unfolded ro_receive_trace_fri_commits_def]])
        (use receive_trace_fri_challenge_outcome in auto)
  next
    show "?observe verifier = ?observe builder"
      using state_eq trace_counter_eq composition_counter_eq alpha_counter_eq
        query_counter_eq by simp
  qed
  show ?thesis
    using replay ro_staged_trace_fri_program_counters[OF controlled bound builder_out]
    by auto
qed

lemma ro_staged_alpha_program_ro_alpha_round_sync:
  fixes builder sent verifier verifier' :: "'f protocol_channel"
    and rest :: "'f list"
  assumes builder_out:
      "Some (as, sent) \<in> set_pmf ((ro_staged_alpha_program n) builder)"
    and sent_ext: "sent \<le> verifier"
    and state_eq: "PState verifier = PState builder"
    and trace_counter_eq:
      "PTraceFriCounter verifier = PTraceFriCounter builder"
    and composition_counter_eq:
      "PCompositionFriCounter verifier = PCompositionFriCounter builder"
    and alpha_counter_eq:
      "PAlphaCounter verifier = PAlphaCounter builder"
    and query_counter_eq:
      "PQueryCounter verifier = PQueryCounter builder"
    and transcript_prefix: "PTranscript verifier = as @ rest"
    and verifier_out:
      "Some (as', verifier') \<in>
        set_pmf ((mmap (replicate n ro_alpha_round)) verifier)"
  shows
    "as' = as \<and>
     PState verifier' = PState sent \<and>
     PTranscript verifier' = rest \<and>
     verifier \<le> verifier' \<and>
     PTraceFriCounter verifier' = PTraceFriCounter builder \<and>
     PCompositionFriCounter verifier' = PCompositionFriCounter builder \<and>
     PAlphaCounter verifier' = PAlphaCounter builder + n \<and>
     PQueryCounter verifier' = PQueryCounter builder"
proof -
  have start: "verifier = ro_replay_state verifier builder (as @ rest)"
    using state_eq trace_counter_eq composition_counter_eq alpha_counter_eq
      query_counter_eq transcript_prefix
    by (cases builder; cases verifier) (simp add: ro_replay_state_def)
  let ?final = "Some (as, ro_replay_state verifier sent rest)"
  have zero: "wp (mmap (replicate n ro_alpha_round))
      (\<lambda>out. if out = ?final then 0 else 1) verifier = 0"
    using ro_alphas_replay[OF builder_out sent_ext, where rest=rest and
      Q="\<lambda>out. if out = ?final then 0 else 1"] start
    by simp
  have point: "(if Some (as',verifier') = ?final then 0 else 1) = (0::ennreal)"
    using zero verifier_out unfolding wp_zero_iff by blast
  have unique: "Some (as',verifier') = ?final"
    using point by (auto split: if_splits)
  show ?thesis
    using unique ro_staged_alpha_program_counters[OF builder_out]
    by (auto simp: less_eq_hash_ext_def less_eq_fmap_def)
qed

lemma ro_staged_composition_fri_program_ro_receive_composition_fri_commits_sync:
  fixes builder sent verifier verifier' :: "'f protocol_channel"
    and rest :: "'f list"
  assumes controlled: "staged_adversary_controlled budgets A"
    and bound: "i + n \<le> length (composition_fri_budgets budgets)"
    and builder_out:
      "Some ((roots, bs'), sent) \<in>
        set_pmf
          ((ro_staged_composition_fri_program A dg i n bs) builder)"
    and sent_ext: "sent \<le> verifier"
    and state_eq: "PState verifier = PState builder"
    and trace_counter_eq:
      "PTraceFriCounter verifier = PTraceFriCounter builder"
    and composition_counter_eq:
      "PCompositionFriCounter verifier = PCompositionFriCounter builder"
    and alpha_counter_eq:
      "PAlphaCounter verifier = PAlphaCounter builder"
    and query_counter_eq:
      "PQueryCounter verifier = PQueryCounter builder"
    and transcript_prefix: "PTranscript verifier = roots @ rest"
    and verifier_out:
      "Some (pairs, verifier') \<in>
        set_pmf ((ntimes ro_receive_composition_fri_commits n) verifier)"
  shows
    "\<exists>challenges.
      bs' = bs @ challenges \<and>
      pairs = zip challenges roots \<and>
      PState verifier' = PState sent \<and>
      PTranscript verifier' = rest \<and>
      verifier \<le> verifier' \<and>
      PTraceFriCounter verifier' = PTraceFriCounter builder \<and>
      PCompositionFriCounter verifier' = PCompositionFriCounter builder + n \<and>
      PAlphaCounter verifier' = PAlphaCounter builder \<and>
      PQueryCounter verifier' = PQueryCounter builder"
proof -
  let ?observe = "\<lambda>s. (PState s, PTraceFriCounter s, PCompositionFriCounter s, PAlphaCounter s,
    PQueryCounter s)"
  let ?step = "\<lambda>j cs. composition_fri_root_stage A dg j cs \<bind> (\<lambda>r.
    ro_record_staged_message r \<bind> (\<lambda>_.
      receive_composition_fri_challenge \<bind> (\<lambda>b. return (r,b))))"
  have replay: "\<exists>cs. bs' = bs @ cs \<and> pairs = zip cs roots \<and>
      ?observe verifier' = ?observe sent \<and>
      PTranscript verifier' = rest \<and> verifier \<le> verifier'"
  proof (rule supported_round_replay
      [where build="ro_staged_composition_fri_program A dg" and step="?step" and
        read="ro_receive_composition_fri_commits"
        and observe="?observe" and stream=PTranscript and extends="(\<le>)"
        and L="length (composition_fri_budgets budgets)",
        OF _ _ hash_ext_refl hash_ext_trans _ _ bound builder_out sent_ext
          _ transcript_prefix verifier_out])
    show "ro_staged_composition_fri_program A dg j 0 cs = return ([],cs)" for j cs by simp
    show "ro_staged_composition_fri_program A dg j (Suc m) cs =
        ?step j cs \<bind> (\<lambda>(r,b).
          ro_staged_composition_fri_program A dg (Suc j) m (cs @ [b]) \<bind>
            (\<lambda>(rs,cs'). return (r # rs,cs')))" for j m cs
      by (simp add: sm_bind_assoc)
  next
    fix j m cs rs cs' s t
    assume bound: "j + m \<le> length (composition_fri_budgets budgets)"
      and outcome: "Some ((rs,cs'),t) \<in>
        set_pmf ((ro_staged_composition_fri_program A dg j m cs) s)"
    show "s \<le> t"
      using ro_staged_composition_fri_program_absorb_lookup_chain
        [OF controlled bound outcome] by simp
  next
    fix j cs r b s t v v' b' r' rest
    assume index: "j < length (composition_fri_budgets budgets)"
      and step: "Some ((r,b),t) \<in> set_pmf ((?step j cs) s)"
      and extension: "t \<le> v"
      and observed: "?observe v = ?observe s"
      and prefix: "PTranscript v = r # rest"
      and verifier: "Some ((b',r'),v') \<in> set_pmf (ro_receive_composition_fri_commits v)"
    have controlled_step: "controlled_ro_program (composition_fri_budgets budgets ! j)
        (composition_fri_root_stage A dg j cs)"
      using controlled index unfolding staged_adversary_controlled_def by blast
    show "b' = b \<and> r' = r \<and> ?observe v' = ?observe t \<and>
        PTranscript v' = rest \<and> v \<le> v'"
      by (rule controlled_fri_round_replay
          [OF controlled_step _ composition_fri_challenge_replay step extension
            observed prefix verifier[unfolded ro_receive_composition_fri_commits_def]])
        (use receive_composition_fri_challenge_outcome in auto)
  next
    show "?observe verifier = ?observe builder"
      using state_eq trace_counter_eq composition_counter_eq alpha_counter_eq
        query_counter_eq by simp
  qed
  show ?thesis
    using replay ro_staged_composition_fri_program_counters[OF controlled bound builder_out]
    by auto
qed

text \<open>Recorded lookup evidence replays one message against an extended
map. Returned values require that lookup and the transcript prefix; counter
agreement alone does not identify them.\<close>

lemma recorded_message_phase_replay:
  fixes built s verifier final :: "'f protocol_channel"
  assumes chain: "ro_absorb_lookup_chain built (PState s) [x] (PState built)"
    and ext: "built \<le> verifier"
    and state: "PState verifier = PState s"
    and prefix: "PTranscript verifier = x # rest"
    and outcome: "Some (y,final) \<in> set_pmf (protocol_absorb_read verifier)"
  shows "y = x \<and> PState final = PState built \<and> PTranscript final = rest \<and>
    verifier \<le> final \<and> (PTraceFriCounter final, PCompositionFriCounter final, PAlphaCounter
      final, PQueryCounter final) = (PTraceFriCounter verifier, PCompositionFriCounter verifier,
      PAlphaCounter verifier, PQueryCounter verifier)"
proof -
  have lifted: "ro_absorb_lookup_chain verifier (PState s) [x] (PState built)"
    by (rule ro_absorb_lookup_chain_mono[OF chain ext])
  have lookup: "fmlookup (HashMap verifier) (TranscriptAbsorb (PState verifier) x) =
      Some (PState built)" using lifted state by simp
  show ?thesis
    using protocol_absorb_read_known_nonempty_outcome[OF prefix lookup outcome]
      protocol_absorb_read_counter_preserves[OF outcome] by auto
qed

text \<open>Trace root, FRI rounds and final trace message form one replay phase.\<close>

lemma trace_header_phase_replay:
  fixes s t mid sent v vf :: "'f protocol_channel"
    and last :: 'f
  assumes controlled: "staged_adversary_controlled budgets A"
    and bound: "0 + n \<le> length (trace_fri_budgets budgets)"
    and builder_out: "Some ((roots,bs),mid) \<in> set_pmf ((ro_staged_trace_fri_program A 0 n
      []) r)"
    and root_chain: "ro_absorb_lookup_chain r (PState s) [fr] (PState r)"
    and root_counters: "(PTraceFriCounter r, PCompositionFriCounter r, PAlphaCounter r, PQueryCounter r)
      = (PTraceFriCounter s, PCompositionFriCounter s, PAlphaCounter s, PQueryCounter s)"
    and root_ext: "r \<le> sent"
    and final_chain: "ro_absorb_lookup_chain t (PState mid) [last] (PState t)"
    and final_counters: "(PTraceFriCounter t, PCompositionFriCounter t, PAlphaCounter t, PQueryCounter t)
      = (PTraceFriCounter mid, PCompositionFriCounter mid, PAlphaCounter mid, PQueryCounter mid)"
    and mid_ext: "mid \<le> sent"
    and final_ext: "t \<le> sent"
    and sent_ext: "sent \<le> v"
    and state: "PState v = PState s"
    and counters: "(PTraceFriCounter v, PCompositionFriCounter v, PAlphaCounter v, PQueryCounter v) =
      (PTraceFriCounter s, PCompositionFriCounter s, PAlphaCounter s, PQueryCounter s)"
    and prefix: "PTranscript v = fr # (roots @ last # rest)"
    and read_root: "Some (fr_v,vr) \<in> set_pmf (protocol_absorb_read v)"
    and read_fri: "Some (pairs,v1) \<in> set_pmf ((ntimes ro_receive_trace_fri_commits n) vr)"
    and read_last: "Some (last_v,vf) \<in> set_pmf (protocol_absorb_read v1)"
  shows "fr_v = fr \<and> last_v = last \<and> map fst pairs = bs \<and> map snd pairs = roots \<and>
    PState vf = PState t \<and> PTranscript vf = rest \<and> v \<le> vf \<and> sent \<le> vf \<and>
    (PTraceFriCounter vf, PCompositionFriCounter vf, PAlphaCounter vf, PQueryCounter vf) =
    (PTraceFriCounter t, PCompositionFriCounter t, PAlphaCounter t, PQueryCounter t) \<and> PQueryCounter
    t = PQueryCounter s"
proof -
  have r_ext: "r \<le> v" by (rule hash_ext_trans[OF root_ext sent_ext])
  have root_sync: "fr_v = fr \<and> PState vr = PState r \<and>
      PTranscript vr = roots @ last # rest \<and> v \<le> vr \<and> (PTraceFriCounter vr,
        PCompositionFriCounter vr, PAlphaCounter vr, PQueryCounter vr) = (PTraceFriCounter v,
        PCompositionFriCounter v, PAlphaCounter v, PQueryCounter v)"
    by (rule recorded_message_phase_replay[OF root_chain r_ext state prefix read_root])
  have sent_ext_start: "sent \<le> vr"
    by (rule hash_ext_trans[OF sent_ext]) (use root_sync in simp)
  have start_state: "PState vr = PState r" using root_sync by simp
  have start_counters: "(PTraceFriCounter vr, PCompositionFriCounter vr, PAlphaCounter vr, PQueryCounter
    vr) = (PTraceFriCounter r, PCompositionFriCounter r, PAlphaCounter r, PQueryCounter r)"
    using root_sync counters root_counters by simp
  have start_prefix: "PTranscript vr = roots @ last # rest" using root_sync by simp
  have builder_ext_start: "mid \<le> vr"
    by (rule hash_ext_trans[OF mid_ext sent_ext_start])
  have rounds: "\<exists>cs. bs = [] @ cs \<and> pairs = zip cs roots \<and> PState v1 = PState mid
    \<and> PTranscript v1 = last # rest \<and> vr \<le> v1 \<and> PTraceFriCounter v1 = PTraceFriCounter
    r + n \<and> PCompositionFriCounter v1 = PCompositionFriCounter r \<and> PAlphaCounter v1 =
    PAlphaCounter r \<and> PQueryCounter v1 = PQueryCounter r"
    by (rule ro_staged_trace_fri_program_ro_receive_trace_fri_commits_sync
        [OF controlled bound builder_out builder_ext_start start_state _ _ _ _ start_prefix read_fri])
      (use start_counters in auto)
  note builder_counters = ro_staged_trace_fri_program_counters[OF controlled bound builder_out]
  from rounds obtain cs where returned_values: "bs = cs \<and> pairs = zip cs roots"
    and mid_state: "PState v1 = PState mid"
    and mid_prefix: "PTranscript v1 = last # rest"
    and step_ext: "vr \<le> v1"
    and mid_counters: "(PTraceFriCounter v1, PCompositionFriCounter v1, PAlphaCounter v1, PQueryCounter
      v1) = (PTraceFriCounter mid, PCompositionFriCounter mid, PAlphaCounter mid, PQueryCounter mid)"
    using builder_counters by auto
  have sent_ext_mid: "sent \<le> v1"
    by (rule hash_ext_trans[OF sent_ext_start step_ext])
  have final_ext_mid: "t \<le> v1"
    by (rule hash_ext_trans[OF final_ext sent_ext_mid])
  have final_sync: "last_v = last \<and> PState vf = PState t \<and>
      PTranscript vf = rest \<and> v1 \<le> vf \<and> (PTraceFriCounter vf, PCompositionFriCounter vf,
        PAlphaCounter vf, PQueryCounter vf) = (PTraceFriCounter v1, PCompositionFriCounter v1,
        PAlphaCounter v1, PQueryCounter v1)"
    by (rule recorded_message_phase_replay[OF final_chain final_ext_mid mid_state mid_prefix read_last])
  have start_ext_final: "v \<le> vf"
    using root_sync step_ext final_sync by (meson hash_ext_trans)
  have sent_ext_final: "sent \<le> vf"
    using sent_ext_mid final_sync by (meson hash_ext_trans)
  have output_lengths: "length roots = n \<and> length bs = n"
    using ro_staged_trace_fri_program_output_lengths[OF builder_out] by simp
  show ?thesis
    using returned_values output_lengths final_sync mid_counters final_counters
      start_ext_final sent_ext_final builder_counters root_counters root_sync by auto
qed

text \<open>Alpha replay and the recorded degree preserve the phase boundary.
The degree bound comes from the supported verifier assertion, separately from
the builder's rounded assertion.\<close>

lemma alpha_degree_phase_replay:
  fixes s mid t sent v v1 v2 vf :: "'f protocol_channel"
  assumes builder_out: "Some (as,mid) \<in> set_pmf ((ro_staged_alpha_program n) s)"
    and degree_chain: "ro_absorb_lookup_chain t (PState mid) [dg] (PState t)"
    and degree_counters: "(PTraceFriCounter t, PCompositionFriCounter t, PAlphaCounter t, PQueryCounter
      t) = (PTraceFriCounter mid, PCompositionFriCounter mid, PAlphaCounter mid, PQueryCounter mid)"
    and mid_ext: "mid \<le> sent"
    and degree_ext: "t \<le> sent"
    and sent_ext: "sent \<le> v"
    and state: "PState v = PState s"
    and counters: "(PTraceFriCounter v, PCompositionFriCounter v, PAlphaCounter v, PQueryCounter v) =
      (PTraceFriCounter s, PCompositionFriCounter s, PAlphaCounter s, PQueryCounter s)"
    and prefix: "PTranscript v = as @ dg # rest"
    and alpha_out: "Some (as_v,v1) \<in>
      set_pmf ((mmap (replicate n ro_alpha_round)) v)"
    and degree_out: "Some (dg_v,v2) \<in> set_pmf (protocol_absorb_read v1)"
    and assert_out: "Some ((),vf) \<in>
      set_pmf ((assert (to_nat dg_v \<le> maxDegree)) v2)"
  shows "as_v = as \<and> dg_v = dg \<and> to_nat dg \<le> maxDegree \<and>
    PState vf = PState t \<and> PTranscript vf = rest \<and> v \<le> vf \<and>
    sent \<le> vf \<and> (PTraceFriCounter vf, PCompositionFriCounter vf, PAlphaCounter vf, PQueryCounter
      vf) = (PTraceFriCounter t, PCompositionFriCounter t, PAlphaCounter t, PQueryCounter t) \<and>
      PQueryCounter t = PQueryCounter s"
proof -
  have builder_ext_start: "mid \<le> v" by (rule hash_ext_trans[OF mid_ext sent_ext])
  have alpha_sync: "as_v = as \<and> PState v1 = PState mid \<and>
      PTranscript v1 = dg # rest \<and> v \<le> v1 \<and>
      PTraceFriCounter v1 = PTraceFriCounter s \<and>
      PCompositionFriCounter v1 = PCompositionFriCounter s \<and>
      PAlphaCounter v1 = PAlphaCounter s + n \<and> PQueryCounter v1 = PQueryCounter s"
    by (rule ro_staged_alpha_program_ro_alpha_round_sync
        [OF builder_out builder_ext_start state _ _ _ _ prefix alpha_out])
      (use counters in auto)
  note builder_counters = ro_staged_alpha_program_counters[OF builder_out]
  have mid_counters: "(PTraceFriCounter v1, PCompositionFriCounter v1, PAlphaCounter v1, PQueryCounter
    v1) = (PTraceFriCounter mid, PCompositionFriCounter mid, PAlphaCounter mid, PQueryCounter mid)" using
    alpha_sync builder_counters by auto
  have sent_ext_mid: "sent \<le> v1"
    using sent_ext alpha_sync by (meson hash_ext_trans)
  have degree_ext_mid: "t \<le> v1" by (rule hash_ext_trans[OF degree_ext sent_ext_mid])
  have degree_sync: "dg_v = dg \<and> PState v2 = PState t \<and>
      PTranscript v2 = rest \<and> v1 \<le> v2 \<and> (PTraceFriCounter v2, PCompositionFriCounter v2,
        PAlphaCounter v2, PQueryCounter v2) = (PTraceFriCounter v1, PCompositionFriCounter v1,
        PAlphaCounter v1, PQueryCounter v1)"
    by (rule recorded_message_phase_replay[OF degree_chain degree_ext_mid _ _ degree_out])
      (use alpha_sync in simp_all)
  have final_eq: "vf = v2" and checked: "to_nat dg_v \<le> maxDegree"
    using assert_unit_outcomeD[OF assert_out] by auto
  have start_ext_final: "v \<le> vf"
    using alpha_sync degree_sync final_eq by (meson hash_ext_trans)
  have sent_ext_final: "sent \<le> vf"
    using sent_ext_mid degree_sync final_eq by (meson hash_ext_trans)
  show ?thesis
    using alpha_sync degree_sync final_eq checked start_ext_final sent_ext_final
      mid_counters degree_counters builder_counters by auto
qed

text \<open>Composition FRI rounds and their final message form one replay phase.\<close>

lemma composition_header_phase_replay:
  fixes s t mid sent v vf :: "'f protocol_channel"
    and last :: 'f
  assumes controlled: "staged_adversary_controlled budgets A"
    and bound: "0 + n \<le> length (composition_fri_budgets budgets)"
    and builder_out: "Some ((roots,bs),mid) \<in> set_pmf ((ro_staged_composition_fri_program A
      dg 0 n []) s)"
    and final_chain: "ro_absorb_lookup_chain t (PState mid) [last] (PState t)"
    and final_counters: "(PTraceFriCounter t, PCompositionFriCounter t, PAlphaCounter t, PQueryCounter t)
      = (PTraceFriCounter mid, PCompositionFriCounter mid, PAlphaCounter mid, PQueryCounter mid)"
    and mid_ext: "mid \<le> sent"
    and final_ext: "t \<le> sent"
    and sent_ext: "sent \<le> v"
    and state: "PState v = PState s"
    and counters: "(PTraceFriCounter v, PCompositionFriCounter v, PAlphaCounter v, PQueryCounter v) =
      (PTraceFriCounter s, PCompositionFriCounter s, PAlphaCounter s, PQueryCounter s)"
    and prefix: "PTranscript v = roots @ last # rest"
    and read_fri: "Some (pairs,v1) \<in> set_pmf ((ntimes ro_receive_composition_fri_commits n)
      v)"
    and read_last: "Some (last_v,vf) \<in> set_pmf (protocol_absorb_read v1)"
  shows "last_v = last \<and> map fst pairs = bs \<and> map snd pairs = roots \<and> PState vf = PState t
    \<and> PTranscript vf = rest \<and> v \<le> vf \<and> sent \<le> vf \<and> (PTraceFriCounter vf,
    PCompositionFriCounter vf, PAlphaCounter vf, PQueryCounter vf) = (PTraceFriCounter t,
    PCompositionFriCounter t, PAlphaCounter t, PQueryCounter t) \<and> PQueryCounter t = PQueryCounter s"
proof -
  note sent_ext_start = sent_ext
  note start_state = state
  note start_counters = counters
  note start_prefix = prefix
  have builder_ext_start: "mid \<le> v"
    by (rule hash_ext_trans[OF mid_ext sent_ext_start])
  have rounds: "\<exists>cs. bs = [] @ cs \<and> pairs = zip cs roots \<and> PState v1 = PState mid
    \<and> PTranscript v1 = last # rest \<and> v \<le> v1 \<and> PTraceFriCounter v1 = PTraceFriCounter s
    \<and> PCompositionFriCounter v1 = PCompositionFriCounter s + n \<and> PAlphaCounter v1 =
    PAlphaCounter s \<and> PQueryCounter v1 = PQueryCounter s"
    by (rule ro_staged_composition_fri_program_ro_receive_composition_fri_commits_sync
        [OF controlled bound builder_out builder_ext_start start_state _ _ _ _ start_prefix read_fri])
      (use start_counters in auto)
  note builder_counters = ro_staged_composition_fri_program_counters[OF controlled bound builder_out]
  from rounds obtain cs where returned_values: "bs = cs \<and> pairs = zip cs roots"
    and mid_state: "PState v1 = PState mid"
    and mid_prefix: "PTranscript v1 = last # rest"
    and step_ext: "v \<le> v1"
    and mid_counters: "(PTraceFriCounter v1, PCompositionFriCounter v1, PAlphaCounter v1, PQueryCounter
      v1) = (PTraceFriCounter mid, PCompositionFriCounter mid, PAlphaCounter mid, PQueryCounter mid)"
    using builder_counters by auto
  have sent_ext_mid: "sent \<le> v1"
    by (rule hash_ext_trans[OF sent_ext_start step_ext])
  have final_ext_mid: "t \<le> v1"
    by (rule hash_ext_trans[OF final_ext sent_ext_mid])
  have final_sync: "last_v = last \<and> PState vf = PState t \<and>
      PTranscript vf = rest \<and> v1 \<le> vf \<and> (PTraceFriCounter vf, PCompositionFriCounter vf,
        PAlphaCounter vf, PQueryCounter vf) = (PTraceFriCounter v1, PCompositionFriCounter v1,
        PAlphaCounter v1, PQueryCounter v1)"
    by (rule recorded_message_phase_replay[OF final_chain final_ext_mid mid_state mid_prefix read_last])
  have start_ext_final: "v \<le> vf"
    using step_ext final_sync by (meson hash_ext_trans)
  have sent_ext_final: "sent \<le> vf"
    using sent_ext_mid final_sync by (meson hash_ext_trans)
  have output_lengths: "length roots = n \<and> length bs = n"
    using ro_staged_composition_fri_program_output_lengths[OF builder_out] by simp
  show ?thesis
    using returned_values output_lengths final_sync mid_counters final_counters
      start_ext_final sent_ext_final builder_counters by auto
qed

lemma ro_checked_staged_transcript_program_ro_verify_monad_full_sync:
  fixes verifier_final :: "'f protocol_channel"
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
    and transcript_out:
      "Some (data, sent) \<in>
        set_pmf
          ((ro_checked_staged_transcript_program A)
            adversary_initial_state)"
    and verifier_out:
      "Some (results, verifier_final) \<in>
        set_pmf
          (ro_verify_monad
            (verifier_state_from_adversary sent
              (staged_proof_transcript data)))"
  shows
    "(PState verifier_final = PState sent \<and>
      PTranscript verifier_final = [] \<and>
      verifier_state_from_adversary sent (staged_proof_transcript data) \<le>
        verifier_final \<and>
      PQueryCounter verifier_final = rounds) \<and>
     (\<exists>fr trace_pairs f_final as dg composition_pairs final
          verifier_query_state.
        fr = staged_trace_root data \<and>
        map fst trace_pairs = staged_trace_fri_challenges data \<and>
        map snd trace_pairs = staged_trace_fri_roots data \<and>
        f_final = staged_trace_final data \<and>
        as = staged_alphas data \<and>
        dg = staged_degree data \<and>
        to_nat dg \<le> maxDegree \<and>
        map fst composition_pairs =
          staged_composition_fri_challenges data \<and>
        map snd composition_pairs = staged_composition_fri_roots data \<and>
        final = staged_composition_final data \<and>
        Some (results, verifier_final) \<in>
          set_pmf
            ((ntimes
                (ro_verifier_query_round_program fr trace_pairs f_final as
                  composition_pairs final)
                rounds)
              verifier_query_state) \<and>
        sent \<le> verifier_query_state \<and>
        PTranscript verifier_query_state =
          List.concat (staged_query_chunks data) \<and>
        PQueryCounter verifier_query_state = 0)"
proof -
  let ?start = "verifier_state_from_adversary sent (staged_proof_transcript data)"
  obtain s2 s3 s5 s6 s8 s10 s12 where
    trace_out: "Some (((staged_trace_fri_roots data),(staged_trace_fri_challenges data)),s3) \<in>
      set_pmf ((ro_staged_trace_fri_program A 0 (ceil_log clength) []) s2)"
    and alpha_out: "Some ((staged_alphas data),s6) \<in> set_pmf ((ro_staged_alpha_program
      (length spec)) s5)"
    and composition_out: "Some (((staged_composition_fri_roots data),(staged_composition_fri_challenges
      data)),s10) \<in> set_pmf ((ro_staged_composition_fri_program A (staged_degree data) 0
      (ceil_log (to_nat (staged_degree data) + 1)) []) s8)"
    and query_out: "Some ((staged_query_chunks data),sent) \<in> set_pmf ((ro_checked_staged_query_program A (staged_trace_fri_roots data) (staged_composition_fri_roots
      data) 0 rounds) s12)"
    and trace_bound: "0 + ceil_log clength \<le> length (trace_fri_budgets budgets)"
    and composition_bound: "0 + ceil_log (to_nat (staged_degree data) + 1) \<le> length
      (composition_fri_budgets budgets)"
    and query_bound: "0 + rounds \<le> length (query_opening_budgets budgets)"
    and phase0: "ro_absorb_lookup_chain s2 (PState adversary_initial_state) [(staged_trace_root data)]
      (PState s2) \<and> adversary_initial_state \<le> s2"
    and phase2: "ro_absorb_lookup_chain s5 (PState s3) [(staged_trace_final data)] (PState s5) \<and> s3
      \<le> s5"
    and phase4: "ro_absorb_lookup_chain s8 (PState s6) [(staged_degree data)] (PState s8) \<and> s6 \<le>
      s8"
    and phase6: "ro_absorb_lookup_chain s12 (PState s10) [(staged_composition_final data)] (PState s12)
      \<and> s10 \<le> s12"
    and counter0: "(PTraceFriCounter s2, PCompositionFriCounter s2, PAlphaCounter s2, PQueryCounter s2) =
      (PTraceFriCounter adversary_initial_state, PCompositionFriCounter adversary_initial_state,
      PAlphaCounter adversary_initial_state, PQueryCounter adversary_initial_state)"
    and counter2: "(PTraceFriCounter s5, PCompositionFriCounter s5, PAlphaCounter s5, PQueryCounter s5) =
      (PTraceFriCounter s3, PCompositionFriCounter s3, PAlphaCounter s3, PQueryCounter s3)"
    and counter4: "(PTraceFriCounter s8, PCompositionFriCounter s8, PAlphaCounter s8, PQueryCounter s8) =
      (PTraceFriCounter s6, PCompositionFriCounter s6, PAlphaCounter s6, PQueryCounter s6)"
    and counter6: "(PTraceFriCounter s12, PCompositionFriCounter s12, PAlphaCounter s12, PQueryCounter
      s12) = (PTraceFriCounter s10, PCompositionFriCounter s10, PAlphaCounter s10, PQueryCounter s10)"
    and ext_s2: "s2 \<le> sent"
    and ext_s3: "s3 \<le> sent"
    and ext_s5: "s5 \<le> sent"
    and ext_s6: "s6 \<le> sent"
    and ext_s8: "s8 \<le> sent"
    and ext_s10: "s10 \<le> sent"
    and ext_s12: "s12 \<le> sent"
    by (rule ro_checked_staged_transcript_program_phase_evidenceE[OF wf controlled transcript_out]) blast

  from verifier_out obtain fr_v trace_pairs trace_final_v as_v dg_v
      composition_pairs composition_final_v v1 v2 v3 v4 v5 v6 v7 v8 where
    verifier_root_out:
      "Some (fr_v, v1) \<in> set_pmf (protocol_absorb_read ?start)"
    and verifier_trace_out:
      "Some (trace_pairs, v2) \<in>
        set_pmf
          ((ntimes ro_receive_trace_fri_commits (ceil_log clength))
            v1)"
    and verifier_trace_final_out:
      "Some (trace_final_v, v3) \<in> set_pmf (protocol_absorb_read v2)"
    and verifier_alpha_out:
      "Some (as_v, v4) \<in>
        set_pmf
          ((mmap (replicate (length spec) ro_alpha_round)) v3)"
    and verifier_degree_out:
      "Some (dg_v, v5) \<in> set_pmf (protocol_absorb_read v4)"
    and verifier_assert_out:
      "Some ((), v6) \<in>
        set_pmf ((assert (to_nat dg_v \<le> maxDegree)) v5)"
    and verifier_composition_out:
      "Some (composition_pairs, v7) \<in>
        set_pmf
          ((ntimes ro_receive_composition_fri_commits
              (ceil_log (to_nat dg_v + 1))) v6)"
    and verifier_composition_final_out:
      "Some (composition_final_v, v8) \<in> set_pmf (protocol_absorb_read v7)"
    and verifier_query_out:
      "Some (results, verifier_final) \<in>
        set_pmf
          ((ntimes
              (ro_verifier_query_round_program fr_v trace_pairs
                trace_final_v as_v composition_pairs composition_final_v)
              rounds) v8)"
    by (rule ro_verify_monad_outcomeE)

  have start_ext: "sent \<le> ?start"
    unfolding verifier_state_from_adversary_def less_eq_hash_ext_def less_eq_fmap_def by simp
  have trace_sync:
    "fr_v = staged_trace_root data \<and> trace_final_v = staged_trace_final data \<and>
     map fst trace_pairs = staged_trace_fri_challenges data \<and>
     map snd trace_pairs = staged_trace_fri_roots data \<and>
     PState v3 = PState s5 \<and>
     PTranscript v3 = staged_alphas data @ [staged_degree data] @
       staged_composition_fri_roots data @ [staged_composition_final data] @
       List.concat (staged_query_chunks data) \<and>
     ?start \<le> v3 \<and> sent \<le> v3 \<and> (PTraceFriCounter v3, PCompositionFriCounter v3,
       PAlphaCounter v3, PQueryCounter v3) = (PTraceFriCounter s5, PCompositionFriCounter s5,
       PAlphaCounter s5, PQueryCounter s5) \<and>
     PQueryCounter s5 = PQueryCounter adversary_initial_state"
    by (rule trace_header_phase_replay
        [OF controlled trace_bound trace_out conjunct1[OF phase0] counter0 ext_s2
          conjunct1[OF phase2] counter2 ext_s3 ext_s5 start_ext _ _ _
          verifier_root_out verifier_trace_out verifier_trace_final_out])
      (simp_all add: staged_proof_transcript_def verifier_header_messages_def append_assoc)
  have alpha_sync:
    "as_v = staged_alphas data \<and> dg_v = staged_degree data \<and>
     to_nat (staged_degree data) \<le> maxDegree \<and>
     PState v6 = PState s8 \<and>
     PTranscript v6 = staged_composition_fri_roots data @
       [staged_composition_final data] @ List.concat (staged_query_chunks data) \<and>
     v3 \<le> v6 \<and> sent \<le> v6 \<and> (PTraceFriCounter v6, PCompositionFriCounter v6,
       PAlphaCounter v6, PQueryCounter v6) = (PTraceFriCounter s8, PCompositionFriCounter s8,
       PAlphaCounter s8, PQueryCounter s8) \<and>
     PQueryCounter s8 = PQueryCounter s5"
    by (rule alpha_degree_phase_replay
        [OF alpha_out conjunct1[OF phase4] counter4 ext_s6 ext_s8 _ _ _ _
          verifier_alpha_out verifier_degree_out verifier_assert_out])
      (use trace_sync in auto)
  have verifier_composition_out':
    "Some (composition_pairs,v7) \<in> set_pmf
      ((ntimes ro_receive_composition_fri_commits
        (ceil_log (to_nat (staged_degree data) + 1))) v6)"
    using verifier_composition_out alpha_sync by simp
  have composition_sync:
    "composition_final_v = staged_composition_final data \<and>
     map fst composition_pairs = staged_composition_fri_challenges data \<and>
     map snd composition_pairs = staged_composition_fri_roots data \<and>
     PState v8 = PState s12 \<and>
     PTranscript v8 = List.concat (staged_query_chunks data) \<and>
     v6 \<le> v8 \<and> sent \<le> v8 \<and> (PTraceFriCounter v8, PCompositionFriCounter v8,
       PAlphaCounter v8, PQueryCounter v8) = (PTraceFriCounter s12, PCompositionFriCounter s12,
       PAlphaCounter s12, PQueryCounter s12) \<and>
     PQueryCounter s12 = PQueryCounter s8"
    by (rule composition_header_phase_replay
        [OF controlled composition_bound composition_out conjunct1[OF phase6]
          counter6 ext_s10 ext_s12 _ _ _ _ verifier_composition_out'
          verifier_composition_final_out])
      (use alpha_sync in auto)
  have query_zero: "PQueryCounter s12 = 0"
    using trace_sync alpha_sync composition_sync by auto
  have query_sync:
    "PState verifier_final = PState sent \<and>
     PTranscript verifier_final = [] \<and> v8 \<le> verifier_final \<and>
     PQueryCounter verifier_final = PQueryCounter s12 + rounds"
    by (rule ro_checked_staged_query_program_verifier_rounds_sync
        [OF controlled query_bound query_out _ _ _ _ _ _ verifier_query_out])
      (use trace_sync alpha_sync composition_sync in auto)
  have start_ext_query: "?start \<le> v8"
    using trace_sync alpha_sync composition_sync by (meson hash_ext_trans)
  have start_ext_final: "?start \<le> verifier_final"
    using start_ext_query query_sync by (meson hash_ext_trans)
  have header_sync:
      "\<exists>fr trace_pairs f_final as dg composition_pairs final
          verifier_query_state.
        fr = staged_trace_root data \<and>
        map fst trace_pairs = staged_trace_fri_challenges data \<and>
        map snd trace_pairs = staged_trace_fri_roots data \<and>
        f_final = staged_trace_final data \<and>
        as = staged_alphas data \<and>
        dg = staged_degree data \<and>
        to_nat dg \<le> maxDegree \<and>
        map fst composition_pairs =
          staged_composition_fri_challenges data \<and>
        map snd composition_pairs = staged_composition_fri_roots data \<and>
        final = staged_composition_final data \<and>
        Some (results, verifier_final) \<in>
          set_pmf
            ((ntimes
                (ro_verifier_query_round_program fr trace_pairs f_final as
                  composition_pairs final)
                rounds)
              verifier_query_state) \<and>
        sent \<le> verifier_query_state \<and>
        PTranscript verifier_query_state =
          List.concat (staged_query_chunks data) \<and>
        PQueryCounter verifier_query_state = 0"
    apply (rule exI[of _ fr_v])
    apply (rule exI[of _ trace_pairs])
    apply (rule exI[of _ trace_final_v])
    apply (rule exI[of _ as_v])
    apply (rule exI[of _ dg_v])
    apply (rule exI[of _ composition_pairs])
    apply (rule exI[of _ composition_final_v])
    apply (rule exI[of _ v8])
    using trace_sync alpha_sync composition_sync verifier_query_out query_zero
    by auto
  show ?thesis
    using query_sync start_ext_final query_zero header_sync by simp
qed

lemma ro_checked_staged_transcript_program_ro_verify_monad_sync:
  fixes verifier_final :: "'f protocol_channel"
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
    and transcript_out:
      "Some (data, sent) \<in>
        set_pmf
          ((ro_checked_staged_transcript_program A)
            adversary_initial_state)"
    and verifier_out:
      "Some (results, verifier_final) \<in>
        set_pmf
          (ro_verify_monad
            (verifier_state_from_adversary sent
              (staged_proof_transcript data)))"
  shows
    "PState verifier_final = PState sent \<and>
     PTranscript verifier_final = [] \<and>
     verifier_state_from_adversary sent (staged_proof_transcript data) \<le>
       verifier_final \<and>
     PQueryCounter verifier_final = rounds"
  using ro_checked_staged_transcript_program_ro_verify_monad_full_sync[
      OF wf controlled transcript_out verifier_out]
  by blast

end

end
