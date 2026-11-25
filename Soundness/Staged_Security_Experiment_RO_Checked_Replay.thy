(*  Title:      Staged_Security_Experiment_RO_Checked_Replay.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Staged_Security_Experiment_RO_Checked_Replay
  imports
  "Stark.Security_Experiment" "Stark.Staged_Security_Experiment_RO_Transcript_Budgets"
begin

primrec ro_absorb_lookup_chain
  :: "('f, 'a) protocol_channel_scheme \<Rightarrow> 'f \<Rightarrow> 'f list \<Rightarrow> 'f \<Rightarrow> bool"
where
  "ro_absorb_lookup_chain s st [] final \<longleftrightarrow> final = st"
| "ro_absorb_lookup_chain s st (x # xs) final \<longleftrightarrow>
    (\<exists>st'.
      fmlookup (HashMap s) (TranscriptAbsorb st x) = Some st' \<and>
      ro_absorb_lookup_chain s st' xs final)"

lemma ro_absorb_lookup_chain_mono:
  assumes chain: "ro_absorb_lookup_chain s st xs final"
    and ext: "s \<le> t"
  shows "ro_absorb_lookup_chain t st xs final"
  using chain
proof (induction xs arbitrary: st)
  case Nil
  then show ?case
    by simp
next
  case (Cons x xs)
  then obtain st' where
    lookup_s: "fmlookup (HashMap s) (TranscriptAbsorb st x) = Some st'"
    and tail_s: "ro_absorb_lookup_chain s st' xs final"
    by auto
  have lookup_t:
    "fmlookup (HashMap t) (TranscriptAbsorb st x) = Some st'"
    by (rule protocol_merkle.hash_extension_lookup[OF lookup_s ext])
  have tail_t: "ro_absorb_lookup_chain t st' xs final"
    by (rule Cons.IH[OF tail_s])
  show ?case
    using lookup_t tail_t by auto
qed

lemma ro_absorb_lookup_chain_append:
  assumes first: "ro_absorb_lookup_chain s st xs mid"
    and second: "ro_absorb_lookup_chain s mid ys final"
  shows "ro_absorb_lookup_chain s st (xs @ ys) final"
  using first
proof (induction xs arbitrary: st)
  case Nil
  then show ?case
    using second by simp
next
  case (Cons x xs)
  then obtain st' where
    lookup: "fmlookup (HashMap s) (TranscriptAbsorb st x) = Some st'"
    and tail: "ro_absorb_lookup_chain s st' xs mid"
    by auto
  have tail_append: "ro_absorb_lookup_chain s st' (xs @ ys) final"
    by (rule Cons.IH[OF tail])
  show ?case
    using lookup tail_append by auto
qed

text \<open>The snoc decomposition belongs beside the transcript lookup relation.
Its historical qualified name is preserved.\<close>

setup \<open>Sign.root_path #> Sign.add_path "Staged_Security_Experiment_RO_Query_Round_Replay"\<close>

context soundness
begin

lemma ro_absorb_lookup_chain_snoc:
  assumes chain:
    "ro_absorb_lookup_chain s start (xs @ [x]) final"
  shows
    "\<exists>mid.
      ro_absorb_lookup_chain s start xs mid \<and>
      fmlookup (HashMap s) (TranscriptAbsorb mid x) = Some final"
  using chain
proof (induction xs arbitrary: start)
  case Nil
  then show ?case by auto
next
  case (Cons a xs)
  then obtain nxt where
    lookup:
      "fmlookup (HashMap s) (TranscriptAbsorb start a) = Some nxt"
    and tail:
      "ro_absorb_lookup_chain s nxt (xs @ [x]) final"
    by auto
  from Cons.IH[OF tail] obtain mid where
    prefix: "ro_absorb_lookup_chain s nxt xs mid"
    and last:
      "fmlookup (HashMap s) (TranscriptAbsorb mid x) = Some final"
    by blast
  have full_prefix: "ro_absorb_lookup_chain s start (a # xs) mid"
    using lookup prefix by auto
  show ?case
    using full_prefix last by blast
qed

end

setup \<open>Sign.root_path #> Sign.add_path "Staged_Security_Experiment_RO_Checked_Replay"\<close>

text \<open>Lookup relations compose across map extensions. A staged round
supplies the singleton relation consumed by the shared builder invariant.\<close>

lemma ro_absorb_lookup_chain_compose:
  fixes s mid t :: "('f,'a) protocol_channel_scheme"
  assumes first: "ro_absorb_lookup_chain mid (PState s) xs (PState mid) \<and> s \<le> mid"
    and second: "ro_absorb_lookup_chain t (PState mid) ys (PState t) \<and> mid \<le> t"
  shows "ro_absorb_lookup_chain t (PState s) (xs @ ys) (PState t) \<and> s \<le> t"
proof -
  have lifted: "ro_absorb_lookup_chain t (PState s) xs (PState mid)"
    by (rule ro_absorb_lookup_chain_mono[OF conjunct1[OF first] conjunct2[OF second]])
  have chain: "ro_absorb_lookup_chain t (PState s) (xs @ ys) (PState t)"
    by (rule ro_absorb_lookup_chain_append[OF lifted conjunct1[OF second]])
  have ext: "s \<le> t"
    using conjunct2[OF first] conjunct2[OF second]
    unfolding less_eq_hash_ext_def less_eq_fmap_def by (metis order.trans)
  show ?thesis using chain ext by simp
qed

context soundness
begin

lemma controlled_ro_program_hash_extension_preserving:
  assumes controlled: "controlled_ro_program q m"
  shows "hash_extension_preserving m"
  by (rule controlled_ro_program_extension[OF controlled])

lemma protocol_absorb_read_known_nonempty_outcome:
  assumes tr: "PTranscript r = x # xs"
    and lookup:
      "fmlookup (HashMap r) (TranscriptAbsorb (PState r) x) =
        Some absorbed"
    and outcome:
      "Some (y, t) \<in> set_pmf (protocol_absorb_read r)"
  shows
    "y = x \<and> PState t = absorbed \<and> PTranscript t = xs \<and> r \<le> t"
proof -
  let ?s = "r\<lparr>PTranscript := []\<rparr>"
  have r_eq: "r = ?s\<lparr>PTranscript := x # xs\<rparr>"
    using tr by simp
  from outcome have outcome':
    "Some (y, t) \<in>
      set_pmf (protocol_absorb_read (?s\<lparr>PTranscript := x # xs\<rparr>))"
    using r_eq by simp
  obtain h' u where
    y_eq: "y = x"
    and hash_out:
      "Some (h', u) \<in>
        set_pmf
          ((hash (TranscriptAbsorb (PState ?s) x))
            (?s\<lparr>PTranscript := x # xs\<rparr>))"
    and t_eq: "t = u\<lparr>PState := h', PTranscript := xs\<rparr>"
    and ext_start_u: "?s\<lparr>PTranscript := x # xs\<rparr> \<le> u"
    by (rule protocol_absorb_read_cons_outcome[OF outcome']) blast
  have ext_r_u: "r \<le> u"
    using ext_start_u r_eq by simp
  have lookup_u_old:
    "fmlookup (HashMap u) (TranscriptAbsorb (PState r) x) =
      Some absorbed"
    by (rule hash_extension_lookup[OF lookup ext_r_u])
  have lookup_u_new:
    "fmlookup (HashMap u) (TranscriptAbsorb (PState r) x) = Some h'"
    using protocol_merkle.hash_outcome(2)[OF hash_out] by simp
  have h'_eq: "h' = absorbed"
    using lookup_u_old lookup_u_new by simp
  have ext_u_t: "u \<le> t"
    unfolding t_eq less_eq_hash_ext_def less_eq_fmap_def by simp
  have ext_r_t: "r \<le> t"
    by (rule hash_ext_trans[OF ext_r_u ext_u_t])
  show ?thesis
    using y_eq t_eq h'_eq ext_r_t by simp
qed

lemma ro_record_staged_message_absorb_lookup_state:
  assumes outcome:
    "Some ((), t) \<in> set_pmf ((ro_record_staged_message x) s)"
  shows
    "fmlookup (HashMap t) (TranscriptAbsorb (PState s) x) =
      Some (PState t) \<and> s \<le> t"
proof -
  obtain h u where
    hash_out:
      "Some (h, u) \<in>
        set_pmf ((hash (TranscriptAbsorb (PState s) x)) s)"
    and t_eq: "t = u\<lparr>PState := h, PTranscript := PTranscript u @ [x]\<rparr>"
    and ext_s_u: "s \<le> u"
    by (rule ro_record_staged_message_outcome[OF outcome]) blast
  have lookup_u:
    "fmlookup (HashMap u) (TranscriptAbsorb (PState s) x) = Some h"
    using protocol_merkle.hash_outcome(2)[OF hash_out] .
  have lookup_t:
    "fmlookup (HashMap t) (TranscriptAbsorb (PState s) x) = Some h"
    using lookup_u t_eq by simp
  have state_t: "PState t = h"
    using t_eq by simp
  have ext_u_t: "u \<le> t"
    unfolding t_eq less_eq_hash_ext_def less_eq_fmap_def by simp
  have ext_s_t: "s \<le> t"
    by (rule hash_ext_trans[OF ext_s_u ext_u_t])
  show ?thesis
    using lookup_t state_t ext_s_t by simp
qed

lemma ro_record_staged_messages_absorb_lookup_chain:
  assumes outcome:
    "Some ((), t) \<in> set_pmf ((ro_record_staged_messages xs) s)"
  shows "ro_absorb_lookup_chain t (PState s) xs (PState t) \<and> s \<le> t"
  using outcome
proof (induction xs arbitrary: s t)
  case Nil
  then show ?case
    unfolding ro_record_staged_messages_def
    by (simp add: hash_ext_refl)
next
  case (Cons x xs)
  from Cons.prems obtain s1 where
    head:
      "Some ((), s1) \<in>
        set_pmf ((ro_record_staged_message x) s)"
    and tail:
      "Some ((), t) \<in>
        set_pmf ((ro_record_staged_messages xs) s1)"
    unfolding ro_record_staged_messages_def
    by (auto elim!: set_pmf_bindE)
  have head_props:
    "fmlookup (HashMap s1) (TranscriptAbsorb (PState s) x) =
      Some (PState s1) \<and> s \<le> s1"
    by (rule ro_record_staged_message_absorb_lookup_state[OF head])
  have tail_props:
    "ro_absorb_lookup_chain t (PState s1) xs (PState t) \<and> s1 \<le> t"
    by (rule Cons.IH[OF tail])
  have lookup_t:
    "fmlookup (HashMap t) (TranscriptAbsorb (PState s) x) =
      Some (PState s1)"
    by (rule hash_extension_lookup[OF conjunct1[OF head_props]
          conjunct2[OF tail_props]])
  have chain_t:
    "ro_absorb_lookup_chain t (PState s) (x # xs) (PState t)"
    using lookup_t tail_props by auto
  have ext_s_t: "s \<le> t"
    by (rule hash_ext_trans[OF conjunct2[OF head_props]
          conjunct2[OF tail_props]])
  show ?case
    using chain_t ext_s_t by simp
qed

lemma ro_staged_alpha_program_absorb_lookup_chain:
  assumes outcome:
    "Some (as, t) \<in> set_pmf ((ro_staged_alpha_program n) s)"
  shows "ro_absorb_lookup_chain t (PState s) as (PState t) \<and> s \<le> t"
  using outcome
proof (induction n arbitrary: s as t)
  case 0
  then show ?case
    by (simp add: hash_ext_refl)
next
  case (Suc n)
  from Suc.prems obtain a s1 s2 as_tail where
    challenge_out:
      "Some (a, s1) \<in> set_pmf (receive_alpha_challenge s)"
    and record_out:
      "Some ((), s2) \<in> set_pmf ((ro_record_staged_message a) s1)"
    and tail_out:
      "Some (as_tail, t) \<in> set_pmf ((ro_staged_alpha_program n) s2)"
    and as_eq: "as = a # as_tail"
    by (auto elim!: set_pmf_bindE)
  have challenge_props:
    "s \<le> s1 \<and> PState s1 = PState s \<and> PTranscript s1 = PTranscript s \<and>
      fmlookup (HashMap s1)
        (AlphaChallenge (PAlphaCounter s) (PState s)) = Some a"
    using receive_alpha_challenge_outcome[OF challenge_out] by simp
  have record_props:
    "fmlookup (HashMap s2) (TranscriptAbsorb (PState s1) a) =
      Some (PState s2) \<and> s1 \<le> s2"
    by (rule ro_record_staged_message_absorb_lookup_state[OF record_out])
  have tail_props:
    "ro_absorb_lookup_chain t (PState s2) as_tail (PState t) \<and> s2 \<le> t"
    by (rule Suc.IH[OF tail_out])
  have lookup_t_old:
    "fmlookup (HashMap t) (TranscriptAbsorb (PState s1) a) =
      Some (PState s2)"
    by (rule hash_extension_lookup[OF conjunct1[OF record_props]
          conjunct2[OF tail_props]])
  have lookup_t:
    "fmlookup (HashMap t) (TranscriptAbsorb (PState s) a) =
      Some (PState s2)"
    using lookup_t_old challenge_props by simp
  have chain_t: "ro_absorb_lookup_chain t (PState s) as (PState t)"
    unfolding as_eq using lookup_t tail_props by auto
  have ext_s_s2: "s \<le> s2"
    by (rule hash_ext_trans[OF conjunct1[OF challenge_props]
          conjunct2[OF record_props]])
  have ext_s_t: "s \<le> t"
    by (rule hash_ext_trans[OF ext_s_s2 conjunct2[OF tail_props]])
  show ?case
    using chain_t ext_s_t by simp
qed

lemma controlled_record_challenge_lookup:
  fixes stage challenge :: "('f,'f protocol_channel) state_monad"
    and root b :: 'f and s t :: "'f protocol_channel"
  assumes controlled: "controlled_ro_program q stage"
    and challenge_state: "\<And>b s t. Some (b,t) \<in> set_pmf (challenge s)
      \<Longrightarrow> s \<le> t \<and> PState t = PState s"
    and outcome: "Some ((root,b),t) \<in>
      set_pmf ((stage \<bind> (\<lambda>r. ro_record_staged_message r \<bind>
        (\<lambda>_. challenge \<bind> (\<lambda>c. return (r,c))))) s)"
  shows "fmlookup (HashMap t) (TranscriptAbsorb (PState s) root) = Some (PState t) \<and>
    s \<le> t"
proof -
  from outcome obtain staged sent where
    stage_out: "Some (root,staged) \<in> set_pmf (stage s)"
    and record_out: "Some ((),sent) \<in>
      set_pmf ((ro_record_staged_message root) staged)"
    and challenge_out: "Some (b,t) \<in> set_pmf (challenge sent)"
    by (auto elim!: set_pmf_bindE)
  have stage_ext: "s \<le> staged"
    using controlled_ro_program_extension[OF controlled] stage_out
    unfolding hash_extension_preserving_def by blast
  have stage_state: "PState staged = PState s"
    using controlled_stage_outcome_fields[OF controlled stage_out] by simp
  have record_props: "fmlookup (HashMap sent) (TranscriptAbsorb (PState staged) root) =
      Some (PState sent) \<and> staged \<le> sent"
    by (rule ro_record_staged_message_absorb_lookup_state[OF record_out])
  have challenge_props: "sent \<le> t \<and> PState t = PState sent"
    by (rule challenge_state[OF challenge_out])
  have staged_ext: "staged \<le> t"
    by (rule hash_ext_trans[OF conjunct2[OF record_props] conjunct1[OF challenge_props]])
  have ext: "s \<le> t" by (rule hash_ext_trans[OF stage_ext staged_ext])
  have lookup: "fmlookup (HashMap t) (TranscriptAbsorb (PState staged) root) =
      Some (PState sent)"
    by (rule hash_extension_lookup[OF conjunct1[OF record_props] conjunct1[OF challenge_props]])
  show ?thesis using lookup stage_state challenge_props ext by simp
qed

lemma ro_staged_trace_fri_program_absorb_lookup_chain:
  assumes controlled: "staged_adversary_controlled budgets A"
    and bound: "i + n \<le> length (trace_fri_budgets budgets)"
    and outcome:
      "Some ((roots, bs'), t) \<in>
        set_pmf
          ((ro_staged_trace_fri_program A i n bs) s)"
  shows "ro_absorb_lookup_chain t (PState s) roots (PState t) \<and> s \<le> t"
proof -
  let ?R = "\<lambda>rs (s :: 'f protocol_channel) t. ro_absorb_lookup_chain t (PState s) rs (PState t)
    \<and> s \<le> t"
  let ?step = "\<lambda>j cs. trace_fri_root_stage A j cs \<bind> (\<lambda>r.
    ro_record_staged_message r \<bind> (\<lambda>_.
      receive_trace_fri_challenge \<bind> (\<lambda>b. return (r,b))))"
  have inv: "length roots = n \<and> ?R roots s t"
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
      by (rule ro_absorb_lookup_chain_compose; assumption)
  next
    fix j cs r b s t
    assume index: "j < length (trace_fri_budgets budgets)"
      and step: "Some ((r,b),t) \<in> set_pmf ((?step j cs) s)"
    have controlled_step: "controlled_ro_program (trace_fri_budgets budgets ! j)
        (trace_fri_root_stage A j cs)"
      using controlled index unfolding staged_adversary_controlled_def by blast
    have head: "fmlookup (HashMap t) (TranscriptAbsorb (PState s) r) =
        Some (PState t) \<and> s \<le> t"
      by (rule controlled_record_challenge_lookup[OF controlled_step _ step])
        (use receive_trace_fri_challenge_outcome in auto)
    show "?R [r] s t" using head by auto
  qed
  show ?thesis using inv by simp
qed

lemma ro_staged_composition_fri_program_absorb_lookup_chain:
  assumes controlled: "staged_adversary_controlled budgets A"
    and bound: "i + n \<le> length (composition_fri_budgets budgets)"
    and outcome:
      "Some ((roots, bs'), t) \<in>
        set_pmf
          ((ro_staged_composition_fri_program A dg i n bs) s)"
  shows "ro_absorb_lookup_chain t (PState s) roots (PState t) \<and> s \<le> t"
proof -
  let ?R = "\<lambda>rs (s :: 'f protocol_channel) t. ro_absorb_lookup_chain t (PState s) rs (PState t)
    \<and> s \<le> t"
  let ?step = "\<lambda>j cs. composition_fri_root_stage A dg j cs \<bind> (\<lambda>r.
    ro_record_staged_message r \<bind> (\<lambda>_.
      receive_composition_fri_challenge \<bind> (\<lambda>b. return (r,b))))"
  have inv: "length roots = n \<and> ?R roots s t"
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
      by (rule ro_absorb_lookup_chain_compose; assumption)
  next
    fix j cs r b s t
    assume index: "j < length (composition_fri_budgets budgets)"
      and step: "Some ((r,b),t) \<in> set_pmf ((?step j cs) s)"
    have controlled_step: "controlled_ro_program (composition_fri_budgets budgets ! j)
        (composition_fri_root_stage A dg j cs)"
      using controlled index unfolding staged_adversary_controlled_def by blast
    have head: "fmlookup (HashMap t) (TranscriptAbsorb (PState s) r) =
        Some (PState t) \<and> s \<le> t"
      by (rule controlled_record_challenge_lookup[OF controlled_step _ step])
        (use receive_composition_fri_challenge_outcome in auto)
    show "?R [r] s t" using head by auto
  qed
  show ?thesis using inv by simp
qed

lemma ro_record_staged_message_hash_extends_query_counter:
  assumes outcome:
    "Some ((), t) \<in> set_pmf ((ro_record_staged_message x) s)"
  shows "s \<le> t \<and> PQueryCounter t = PQueryCounter s"
  by (rule ro_record_staged_message_outcome[OF outcome])
    (auto simp: less_eq_hash_ext_def less_eq_fmap_def)

lemma ro_record_staged_messages_hash_extends_query_counter:
  assumes outcome:
    "Some ((), t) \<in> set_pmf ((ro_record_staged_messages xs) s)"
  shows "s \<le> t \<and> PQueryCounter t = PQueryCounter s"
  using outcome
proof (induction xs arbitrary: s t)
  case Nil
  then show ?case
    unfolding ro_record_staged_messages_def
    by (simp add: hash_ext_refl)
next
  case (Cons x xs)
  from Cons.prems obtain u where
    head:
      "Some ((), u) \<in>
        set_pmf ((ro_record_staged_message x) s)"
    and tail:
      "Some ((), t) \<in>
        set_pmf ((ro_record_staged_messages xs) u)"
    unfolding ro_record_staged_messages_def
    by (auto elim!: set_pmf_bindE)
  have head_props: "s \<le> u \<and> PQueryCounter u = PQueryCounter s"
    by (rule ro_record_staged_message_hash_extends_query_counter[OF head])
  have tail_props: "u \<le> t \<and> PQueryCounter t = PQueryCounter u"
    by (rule Cons.IH[OF tail])
  have "s \<le> t"
    by (rule hash_ext_trans[OF conjunct1[OF head_props]
          conjunct1[OF tail_props]])
  moreover have "PQueryCounter t = PQueryCounter s"
    using head_props tail_props by simp
  ultimately show ?case
    by simp
qed

lemma ro_checked_staged_query_program_Suc_outcomeE:
  assumes outcome:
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
  using outcome
  unfolding ro_checked_staged_query_program.simps assert_def Let_def
  by (auto simp: throw_no_outcome elim!: set_pmf_bindE intro: that
      split: if_splits)

lemma ro_checked_staged_query_program_chunks_match_verifier:
  assumes outcome:
    "Some (chunks, t) \<in>
      set_pmf
        ((ro_checked_staged_query_program A trace_roots composition_roots
            i n) s)"
  shows
    "\<exists>raw_idxs query_idxs.
      length raw_idxs = n \<and>
      query_idxs = map (\<lambda>raw. index (to_nat raw)) raw_idxs \<and>
      length chunks = n \<and>
      (\<forall>j < n.
        verifier_query_round_chunk (query_idxs ! j)
          trace_roots composition_roots (chunks ! j)) \<and>
      (\<forall>idx \<in> set query_idxs. idx < clength * scale)"
  using outcome
proof (induction n arbitrary: i chunks s t)
  case 0
  then show ?case
    by (intro exI[of _ "[]"] exI[of _ "[]"]) simp
next
  case (Suc n)
  obtain raw chunk chunks' s1 s2 s3 where
    chunk_shape:
      "verifier_query_round_chunk (index (to_nat raw))
        trace_roots composition_roots chunk"
    and rest_out:
      "Some (chunks', t) \<in>
        set_pmf
          ((ro_checked_staged_query_program A trace_roots composition_roots
              (Suc i) n) s3)"
    and chunks_eq: "chunks = chunk # chunks'"
  proof (rule ro_checked_staged_query_program_Suc_outcomeE[OF Suc.prems])
    fix raw chunk chunks' s1 s2 s3
    assume shape:
      "verifier_query_round_chunk (index (to_nat raw))
        trace_roots composition_roots chunk"
      and rest:
        "Some (chunks', t) \<in>
          set_pmf
            ((ro_checked_staged_query_program A trace_roots composition_roots
                (Suc i) n) s3)"
      and chunks: "chunks = chunk # chunks'"
    show ?thesis
      by (rule that[OF shape rest chunks])
  qed
  from Suc.IH[OF rest_out]
  obtain raw_tail idx_tail where
    len_raw_tail: "length raw_tail = n"
    and idx_tail_def:
      "idx_tail = map (\<lambda>raw. index (to_nat raw)) raw_tail"
    and len_chunks_tail: "length chunks' = n"
    and tail_shape:
      "\<forall>j < n.
        verifier_query_round_chunk (idx_tail ! j)
          trace_roots composition_roots (chunks' ! j)"
    and idx_tail_bound:
      "\<forall>idx \<in> set idx_tail. idx < clength * scale"
    by blast
  let ?raws = "raw # raw_tail"
  let ?idxs = "index (to_nat raw) # idx_tail"
  have idxs_def: "?idxs = map (\<lambda>raw. index (to_nat raw)) ?raws"
    using idx_tail_def by simp
  have shape_all:
    "\<forall>j < Suc n.
      verifier_query_round_chunk (?idxs ! j)
        trace_roots composition_roots ((chunk # chunks') ! j)"
  proof (intro allI impI)
    fix j
    assume j_bound: "j < Suc n"
    show "verifier_query_round_chunk (?idxs ! j)
        trace_roots composition_roots ((chunk # chunks') ! j)"
    proof (cases j)
      case 0
      then show ?thesis
        using chunk_shape by simp
    next
      case (Suc k)
      then have k_bound: "k < n"
        using j_bound by simp
      then show ?thesis
        using tail_shape Suc by simp
    qed
  qed
  have idx_bound_all:
    "\<forall>idx \<in> set ?idxs. idx < clength * scale"
    using idx_tail_bound index_less_domain by auto
  show ?case
    unfolding chunks_eq
    by (intro exI[of _ ?raws] exI[of _ ?idxs] conjI)
      (use len_raw_tail idxs_def len_chunks_tail shape_all idx_bound_all
        in simp_all)
qed

lemma ro_checked_staged_query_program_absorb_lookup_chain:
  assumes controlled: "staged_adversary_controlled budgets A"
    and bound: "i + n \<le> length (query_opening_budgets budgets)"
    and outcome:
      "Some (chunks, t) \<in>
        set_pmf
          ((ro_checked_staged_query_program A trace_roots composition_roots
              i n) s)"
  shows
    "ro_absorb_lookup_chain t (PState s) (List.concat chunks)
      (PState t) \<and> s \<le> t"
  using bound outcome
proof (induction n arbitrary: i chunks s t)
  case 0
  then show ?case
    by (simp add: hash_ext_refl)
next
  case (Suc n)
  from ro_checked_staged_query_program_Suc_outcomeE[OF Suc.prems(2)]
  obtain raw chunk chunks' s1 s2 s3 where
    challenge_out:
      "Some (raw, s1) \<in>
        set_pmf (receive_query_index_challenge s)"
    and stage_out:
      "Some (chunk, s2) \<in>
        set_pmf ((query_opening_stage A i raw) s1)"
    and chunk_shape:
      "verifier_query_round_chunk (index (to_nat raw))
        trace_roots composition_roots chunk"
    and record_out:
      "Some ((), s3) \<in>
        set_pmf ((ro_record_staged_messages chunk) s2)"
    and rest_out:
      "Some (chunks', t) \<in>
        set_pmf
          ((ro_checked_staged_query_program A trace_roots composition_roots
              (Suc i) n) s3)"
    and chunks_eq: "chunks = chunk # chunks'"
    .
  have i_bound: "i < length (query_opening_budgets budgets)"
    using Suc.prems(1) by simp
  have stage_controlled:
    "controlled_ro_program (query_opening_budgets budgets ! i)
      (query_opening_stage A i raw)"
    using controlled i_bound
    unfolding staged_adversary_controlled_def by blast
  have challenge_props:
    "s \<le> s1 \<and> PState s1 = PState s"
    using receive_query_index_challenge_outcome[OF challenge_out] by simp
  have stage_ext: "s1 \<le> s2"
    using controlled_ro_program_extension[OF stage_controlled] stage_out
    unfolding hash_extension_preserving_def by blast
  have stage_state: "PState s2 = PState s1"
    using controlled_stage_outcome_fields[OF stage_controlled stage_out]
    by simp
  have record_props:
    "ro_absorb_lookup_chain s3 (PState s2) chunk (PState s3) \<and>
      s2 \<le> s3"
    by (rule ro_record_staged_messages_absorb_lookup_chain[OF record_out])
  have tail_bound:
    "Suc i + n \<le> length (query_opening_budgets budgets)"
    using Suc.prems(1) by simp
  have tail_props:
    "ro_absorb_lookup_chain t (PState s3) (List.concat chunks')
      (PState t) \<and> s3 \<le> t"
    by (rule Suc.IH[OF tail_bound rest_out])
  have head_chain_t:
    "ro_absorb_lookup_chain t (PState s) chunk (PState s3)"
  proof -
    have chain_from_s2:
      "ro_absorb_lookup_chain t (PState s2) chunk (PState s3)"
      by (rule ro_absorb_lookup_chain_mono[OF conjunct1[OF record_props]
            conjunct2[OF tail_props]])
    then show ?thesis
      using challenge_props stage_state by simp
  qed
  have chain_t:
    "ro_absorb_lookup_chain t (PState s) (List.concat chunks)
      (PState t)"
    unfolding chunks_eq List.concat.simps
    by (rule ro_absorb_lookup_chain_append[OF head_chain_t
          conjunct1[OF tail_props]])
  have ext_s_s3: "s \<le> s3"
  proof -
    have ext_s_s1: "s \<le> s1"
      using challenge_props by simp
    have ext_s_s2: "s \<le> s2"
      by (rule hash_ext_trans[OF ext_s_s1 stage_ext])
    show ?thesis
      by (rule hash_ext_trans[OF ext_s_s2 conjunct2[OF record_props]])
  qed
  have ext_s_t: "s \<le> t"
    by (rule hash_ext_trans[OF ext_s_s3 conjunct2[OF tail_props]])
  show ?case
    using chain_t ext_s_t by simp
qed

text \<open>A controlled stage followed by recording has one evidence contract:
the emitted message is linked by a stored lookup, the map extends, and the
four counters are unchanged.\<close>

lemma controlled_recorded_stage_evidence:
  fixes stage :: "('f,'f protocol_channel) state_monad"
  assumes controlled: "controlled_ro_program q stage"
    and stage_out: "Some (x,u) \<in> set_pmf (stage s)"
    and record_out: "Some ((),t) \<in> set_pmf ((ro_record_staged_message x) u)"
  shows "ro_absorb_lookup_chain t (PState s) [x] (PState t) \<and> s \<le> t"
    and "(PTraceFriCounter t, PCompositionFriCounter t, PAlphaCounter t, PQueryCounter t) =
      (PTraceFriCounter s, PCompositionFriCounter s, PAlphaCounter s, PQueryCounter s)"
proof -
  have fields: "PState u = PState s \<and> (PTraceFriCounter u, PCompositionFriCounter u, PAlphaCounter
    u, PQueryCounter u) = (PTraceFriCounter s, PCompositionFriCounter s, PAlphaCounter s, PQueryCounter
    s)"
    using controlled_stage_outcome_fields[OF controlled stage_out] by auto
  have stage_ext: "s \<le> u"
    using controlled_ro_program_extension[OF controlled] stage_out
    unfolding hash_extension_preserving_def by blast
  have lookup: "fmlookup (HashMap t) (TranscriptAbsorb (PState u) x) =
      Some (PState t) \<and> u \<le> t"
    by (rule ro_record_staged_message_absorb_lookup_state[OF record_out])
  have ext: "s \<le> t" by (rule hash_ext_trans[OF stage_ext conjunct2[OF lookup]])
  show "ro_absorb_lookup_chain t (PState s) [x] (PState t) \<and> s \<le> t"
    using lookup fields ext by auto
  have record_fields: "(PTraceFriCounter t, PCompositionFriCounter t, PAlphaCounter t, PQueryCounter t) =
    (PTraceFriCounter u, PCompositionFriCounter u, PAlphaCounter u, PQueryCounter u)"
    by (rule ro_record_staged_message_outcome[OF record_out]) auto
  show "(PTraceFriCounter t, PCompositionFriCounter t, PAlphaCounter t, PQueryCounter t) =
    (PTraceFriCounter s, PCompositionFriCounter s, PAlphaCounter s, PQueryCounter s)" using record_fields
    fields by simp
qed

text \<open>The supported transcript is decomposed once into builder phases.
The interface exposes their lookup/extension evidence, recorded-stage counters
and supported recursive outcomes. The verifier's degree check stays separate.\<close>

lemma ro_checked_staged_transcript_program_phase_evidenceE:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
    and outcome: "Some (data,sent) \<in>
      set_pmf ((ro_checked_staged_transcript_program A) s)"
  obtains s2 s3 s5 s6 s8 s10 s12 where
    "Some (((staged_trace_fri_roots data),(staged_trace_fri_challenges data)),s3) \<in> set_pmf ((ro_staged_trace_fri_program A 0 (ceil_log clength) []) s2)"
    "Some ((staged_alphas data),s6) \<in> set_pmf ((ro_staged_alpha_program (length spec)) s5)"
    "Some (((staged_composition_fri_roots data),(staged_composition_fri_challenges data)),s10) \<in>
      set_pmf ((ro_staged_composition_fri_program A (staged_degree data) 0 (ceil_log (to_nat
      (staged_degree data) + 1)) []) s8)"
    "Some ((staged_query_chunks data),sent) \<in> set_pmf ((ro_checked_staged_query_program A
      (staged_trace_fri_roots data) (staged_composition_fri_roots data) 0 rounds) s12)"
    "0 + ceil_log clength \<le> length (trace_fri_budgets budgets)"
    "0 + ceil_log (to_nat (staged_degree data) + 1) \<le> length (composition_fri_budgets budgets)"
    "0 + rounds \<le> length (query_opening_budgets budgets)"
    "ro_absorb_lookup_chain s2 (PState s) [(staged_trace_root data)] (PState s2) \<and> s \<le> s2"
    "ro_absorb_lookup_chain s3 (PState s2) (staged_trace_fri_roots data) (PState s3) \<and> s2 \<le> s3"
    "ro_absorb_lookup_chain s5 (PState s3) [(staged_trace_final data)] (PState s5) \<and> s3 \<le> s5"
    "ro_absorb_lookup_chain s6 (PState s5) (staged_alphas data) (PState s6) \<and> s5 \<le> s6"
    "ro_absorb_lookup_chain s8 (PState s6) [(staged_degree data)] (PState s8) \<and> s6 \<le> s8"
    "ro_absorb_lookup_chain s10 (PState s8) (staged_composition_fri_roots data) (PState s10) \<and> s8
      \<le> s10"
    "ro_absorb_lookup_chain s12 (PState s10) [(staged_composition_final data)] (PState s12) \<and> s10
      \<le> s12"
    "ro_absorb_lookup_chain sent (PState s12) (List.concat (staged_query_chunks data)) (PState sent)
      \<and> s12 \<le> sent"
    "(PTraceFriCounter s2, PCompositionFriCounter s2, PAlphaCounter s2, PQueryCounter s2) =
      (PTraceFriCounter s, PCompositionFriCounter s, PAlphaCounter s, PQueryCounter s)"
    "(PTraceFriCounter s5, PCompositionFriCounter s5, PAlphaCounter s5, PQueryCounter s5) =
      (PTraceFriCounter s3, PCompositionFriCounter s3, PAlphaCounter s3, PQueryCounter s3)"
    "(PTraceFriCounter s8, PCompositionFriCounter s8, PAlphaCounter s8, PQueryCounter s8) =
      (PTraceFriCounter s6, PCompositionFriCounter s6, PAlphaCounter s6, PQueryCounter s6)"
    "(PTraceFriCounter s12, PCompositionFriCounter s12, PAlphaCounter s12, PQueryCounter s12) =
      (PTraceFriCounter s10, PCompositionFriCounter s10, PAlphaCounter s10, PQueryCounter s10)"
    "s2 \<le> sent"
    "s3 \<le> sent"
    "s5 \<le> sent"
    "s6 \<le> sent"
    "s8 \<le> sent"
    "s10 \<le> sent"
    "s12 \<le> sent"
proof -
  from outcome obtain fr s1 s2 trace_roots trace_bs s3
      trace_final s4 s5 as s6 dg s7 s8 s9
      composition_roots composition_bs s10 composition_final s11 s12
      query_chunks where
    root_out:
      "Some (fr, s1) \<in> set_pmf ((trace_root_stage A) s)"
    and root_record_out:
      "Some ((), s2) \<in> set_pmf ((ro_record_staged_message fr) s1)"
    and trace_out:
      "Some ((trace_roots, trace_bs), s3) \<in>
        set_pmf
          ((ro_staged_trace_fri_program A 0 (ceil_log clength) []) s2)"
    and trace_final_out:
      "Some (trace_final, s4) \<in>
        set_pmf ((trace_final_stage A trace_bs) s3)"
    and trace_final_record_out:
      "Some ((), s5) \<in>
        set_pmf ((ro_record_staged_message trace_final) s4)"
    and alpha_out:
      "Some (as, s6) \<in>
        set_pmf ((ro_staged_alpha_program (length spec)) s5)"
    and degree_out:
      "Some (dg, s7) \<in> set_pmf ((degree_stage A as) s6)"
    and degree_record_out:
      "Some ((), s8) \<in> set_pmf ((ro_record_staged_message dg) s7)"
    and assert_out:
      "Some ((), s9) \<in>
        set_pmf
          ((assert
              (ceil_log (to_nat dg + 1) \<le> ceil_log (maxDegree + 1))) s8)"
    and composition_out:
      "Some ((composition_roots, composition_bs), s10) \<in>
        set_pmf
          ((ro_staged_composition_fri_program A dg 0
              (ceil_log (to_nat dg + 1)) []) s9)"
    and composition_final_out:
      "Some (composition_final, s11) \<in>
        set_pmf
          ((composition_final_stage A dg composition_bs) s10)"
    and composition_final_record_out:
      "Some ((), s12) \<in>
        set_pmf
          ((ro_record_staged_message composition_final) s11)"
    and query_out:
      "Some (query_chunks, sent) \<in>
        set_pmf
          ((ro_checked_staged_query_program A trace_roots composition_roots
              0 rounds) s12)"
    and data_eq:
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
    unfolding ro_checked_staged_transcript_program_def Let_def
    by (auto elim!: set_pmf_bindE split: prod.splits)
  have root_controlled: "controlled_ro_program (trace_root_budget budgets) (trace_root_stage A)"
    using controlled unfolding staged_adversary_controlled_def by blast
  note root_evidence = controlled_recorded_stage_evidence
    [OF root_controlled root_out root_record_out]
  have phase0: "ro_absorb_lookup_chain s2 (PState s) [fr] (PState s2) \<and> s \<le> s2" by (rule
    root_evidence(1))
  have counter0: "(PTraceFriCounter s2, PCompositionFriCounter s2, PAlphaCounter s2, PQueryCounter s2) =
    (PTraceFriCounter s, PCompositionFriCounter s, PAlphaCounter s, PQueryCounter s)" by (rule
    root_evidence(2))
  have trace_final_controlled: "controlled_ro_program (trace_final_budget budgets) (trace_final_stage A
    trace_bs)"
    using controlled unfolding staged_adversary_controlled_def by blast
  note trace_final_evidence = controlled_recorded_stage_evidence
    [OF trace_final_controlled trace_final_out trace_final_record_out]
  have phase2: "ro_absorb_lookup_chain s5 (PState s3) [trace_final] (PState s5) \<and> s3 \<le> s5" by
    (rule trace_final_evidence(1))
  have counter2: "(PTraceFriCounter s5, PCompositionFriCounter s5, PAlphaCounter s5, PQueryCounter s5) =
    (PTraceFriCounter s3, PCompositionFriCounter s3, PAlphaCounter s3, PQueryCounter s3)" by (rule
    trace_final_evidence(2))
  have degree_controlled: "controlled_ro_program (degree_budget budgets) (degree_stage A as)"
    using controlled unfolding staged_adversary_controlled_def by blast
  note degree_evidence = controlled_recorded_stage_evidence
    [OF degree_controlled degree_out degree_record_out]
  have phase4: "ro_absorb_lookup_chain s8 (PState s6) [dg] (PState s8) \<and> s6 \<le> s8" by (rule
    degree_evidence(1))
  have counter4: "(PTraceFriCounter s8, PCompositionFriCounter s8, PAlphaCounter s8, PQueryCounter s8) =
    (PTraceFriCounter s6, PCompositionFriCounter s6, PAlphaCounter s6, PQueryCounter s6)" by (rule
    degree_evidence(2))
  have composition_final_controlled: "controlled_ro_program (composition_final_budget budgets)
    (composition_final_stage A dg composition_bs)"
    using controlled unfolding staged_adversary_controlled_def by blast
  note composition_final_evidence = controlled_recorded_stage_evidence
    [OF composition_final_controlled composition_final_out composition_final_record_out]
  have phase6: "ro_absorb_lookup_chain s12 (PState s10) [composition_final] (PState s12) \<and> s10 \<le>
    s12" by (rule composition_final_evidence(1))
  have counter6: "(PTraceFriCounter s12, PCompositionFriCounter s12, PAlphaCounter s12, PQueryCounter
    s12) = (PTraceFriCounter s10, PCompositionFriCounter s10, PAlphaCounter s10, PQueryCounter s10)" by
    (rule composition_final_evidence(2))
  have trace_bound: "0 + ceil_log clength \<le> length (trace_fri_budgets budgets)"
    and query_bound: "0 + rounds \<le> length (query_opening_budgets budgets)"
    using wf unfolding staged_budget_wellformed_def by simp_all
  have s9_eq: "s9 = s8"
    using assert_out unfolding assert_def
    by (cases "ceil_log (to_nat dg + 1) \<le> ceil_log (maxDegree + 1)")
      (auto simp: throw_no_outcome)
  have composition_bound: "0 + ceil_log (to_nat dg + 1) \<le>
      length (composition_fri_budgets budgets)"
    using assert_out wf unfolding assert_def staged_budget_wellformed_def
    by (cases "ceil_log (to_nat dg + 1) \<le> ceil_log (maxDegree + 1)")
      (auto simp: throw_no_outcome)
  have composition_out': "Some ((composition_roots,composition_bs),s10) \<in>
      set_pmf ((ro_staged_composition_fri_program A dg 0
        (ceil_log (to_nat dg + 1)) []) s8)"
    using composition_out s9_eq by simp
  have phase1: "ro_absorb_lookup_chain s3 (PState s2) trace_roots (PState s3) \<and> s2 \<le> s3"
    by (rule ro_staged_trace_fri_program_absorb_lookup_chain[OF controlled trace_bound trace_out])
  have phase3: "ro_absorb_lookup_chain s6 (PState s5) as (PState s6) \<and> s5 \<le> s6"
    by (rule ro_staged_alpha_program_absorb_lookup_chain[OF alpha_out])
  have phase5: "ro_absorb_lookup_chain s10 (PState s8) composition_roots (PState s10) \<and> s8 \<le>
    s10"
    by (rule ro_staged_composition_fri_program_absorb_lookup_chain[OF controlled composition_bound
      composition_out'])
  have phase7: "ro_absorb_lookup_chain sent (PState s12) (List.concat query_chunks) (PState sent) \<and>
    s12 \<le> sent"
    by (rule ro_checked_staged_query_program_absorb_lookup_chain[OF controlled query_bound query_out])
  have ext_s12: "s12 \<le> sent" using phase7 by simp
  have ext_s10: "s10 \<le> sent"
    by (rule hash_ext_trans[OF conjunct2[OF phase6] ext_s12])
  have ext_s8: "s8 \<le> sent"
    by (rule hash_ext_trans[OF conjunct2[OF phase5] ext_s10])
  have ext_s6: "s6 \<le> sent"
    by (rule hash_ext_trans[OF conjunct2[OF phase4] ext_s8])
  have ext_s5: "s5 \<le> sent"
    by (rule hash_ext_trans[OF conjunct2[OF phase3] ext_s6])
  have ext_s3: "s3 \<le> sent"
    by (rule hash_ext_trans[OF conjunct2[OF phase2] ext_s5])
  have ext_s2: "s2 \<le> sent"
    by (rule hash_ext_trans[OF conjunct2[OF phase1] ext_s3])
  show ?thesis
    by (rule that[of s3 s2 s6 s5 s10 s8 s12])
      (use data_eq trace_out alpha_out composition_out' query_out
        trace_bound composition_bound query_bound phase0 phase1 phase2 phase3
        phase4 phase5 phase6 phase7 counter0 counter2 counter4 counter6
        ext_s2 ext_s3 ext_s5 ext_s6 ext_s8 ext_s10 ext_s12 in simp_all)
qed

lemma ro_checked_staged_transcript_program_absorb_lookup_chain:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
    and outcome:
      "Some (data, t) \<in>
        set_pmf
          ((ro_checked_staged_transcript_program A) s)"
  shows
    "ro_absorb_lookup_chain t (PState s) (staged_proof_transcript data)
      (PState t) \<and> s \<le> t"
proof -
  obtain s2 s3 s5 s6 s8 s10 s12 where
    phase0: "ro_absorb_lookup_chain s2 (PState s) [(staged_trace_root data)] (PState s2) \<and> s \<le>
      s2"
    and phase1: "ro_absorb_lookup_chain s3 (PState s2) (staged_trace_fri_roots data) (PState s3) \<and>
      s2 \<le> s3"
    and phase2: "ro_absorb_lookup_chain s5 (PState s3) [(staged_trace_final data)] (PState s5) \<and> s3
      \<le> s5"
    and phase3: "ro_absorb_lookup_chain s6 (PState s5) (staged_alphas data) (PState s6) \<and> s5 \<le>
      s6"
    and phase4: "ro_absorb_lookup_chain s8 (PState s6) [(staged_degree data)] (PState s8) \<and> s6 \<le>
      s8"
    and phase5: "ro_absorb_lookup_chain s10 (PState s8) (staged_composition_fri_roots data) (PState s10)
      \<and> s8 \<le> s10"
    and phase6: "ro_absorb_lookup_chain s12 (PState s10) [(staged_composition_final data)] (PState s12)
      \<and> s10 \<le> s12"
    and phase7: "ro_absorb_lookup_chain t (PState s12) (List.concat (staged_query_chunks data)) (PState
      t) \<and> s12 \<le> t"
    by (rule ro_checked_staged_transcript_program_phase_evidenceE[OF wf controlled outcome]) blast
  note joined1 = ro_absorb_lookup_chain_compose[OF phase0 phase1]
  note joined2 = ro_absorb_lookup_chain_compose[OF joined1 phase2]
  note joined3 = ro_absorb_lookup_chain_compose[OF joined2 phase3]
  note joined4 = ro_absorb_lookup_chain_compose[OF joined3 phase4]
  note joined5 = ro_absorb_lookup_chain_compose[OF joined4 phase5]
  note joined6 = ro_absorb_lookup_chain_compose[OF joined5 phase6]
  note joined7 = ro_absorb_lookup_chain_compose[OF joined6 phase7]
  show ?thesis
    using joined7 unfolding staged_proof_transcript_def verifier_header_messages_def
    by (simp add: append_assoc)
qed

lemma ro_staged_alpha_program_output_length:
  assumes out:
    "Some (as, t) \<in> set_pmf ((ro_staged_alpha_program n) s)"
  shows "length as = n"
  using out
proof (induction n arbitrary: s as t)
  case 0
  then show ?case by simp
next
  case (Suc n)
  then obtain a s1 s2 as' where
    tail:
      "Some (as', t) \<in> set_pmf ((ro_staged_alpha_program n) s2)"
    and as_eq: "as = a # as'"
    unfolding ro_staged_alpha_program.simps
    by (auto elim!: set_pmf_bindE)
  from Suc.IH[OF tail] as_eq show ?case
    by simp
qed

lemma ro_checked_staged_transcript_program_outcome_shape:
  assumes outcome:
      "Some (data, t) \<in>
        set_pmf
          ((ro_checked_staged_transcript_program A)
            adversary_initial_state)"
  shows
    "length (staged_trace_fri_roots data) = ceil_log clength \<and>
     length (staged_trace_fri_challenges data) = ceil_log clength \<and>
     length (staged_alphas data) = length spec \<and>
     length (staged_composition_fri_roots data) =
       ceil_log (to_nat (staged_degree data) + 1) \<and>
     length (staged_composition_fri_challenges data) =
       ceil_log (to_nat (staged_degree data) + 1) \<and>
     ceil_log (to_nat (staged_degree data) + 1) \<le>
       ceil_log (maxDegree + 1) \<and>
     length (staged_query_chunks data) = rounds"
proof -
  from outcome obtain fr s1 s2 trace_roots trace_bs s3 trace_final s4 s5
      as s6 dg s7 s8 s9 composition_roots composition_bs s10
      composition_final s11 s12 query_chunks where
    trace_out:
      "Some ((trace_roots, trace_bs), s3) \<in>
        set_pmf
          ((ro_staged_trace_fri_program A 0 (ceil_log clength) []) s2)"
    and alpha_out:
      "Some (as, s6) \<in>
        set_pmf ((ro_staged_alpha_program (length spec)) s5)"
    and degree_eq: "staged_degree data = dg"
    and assert_out:
      "Some ((), s9) \<in>
        set_pmf
          ((assert
              (ceil_log (to_nat dg + 1) \<le>
                ceil_log (maxDegree + 1))) s8)"
    and composition_out:
      "Some ((composition_roots, composition_bs), s10) \<in>
        set_pmf
          ((ro_staged_composition_fri_program A dg 0
              (ceil_log (to_nat dg + 1)) []) s9)"
    and query_out:
      "Some (query_chunks, s12) \<in>
        set_pmf
          ((ro_checked_staged_query_program A trace_roots composition_roots
              0 rounds)
            s11)"
    and data_eq:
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
    unfolding ro_checked_staged_transcript_program_def Let_def
    by (auto elim!: set_pmf_bindE split: prod.splits)
  have trace_len:
    "length trace_roots = ceil_log clength \<and>
     length trace_bs = ceil_log clength"
    using ro_staged_trace_fri_program_output_lengths[OF trace_out] by simp
  have alpha_len: "length as = length spec"
    using ro_staged_alpha_program_output_length[OF alpha_out] by simp
  have round_bound:
    "ceil_log (to_nat dg + 1) \<le> ceil_log (maxDegree + 1)"
    using assert_out unfolding assert_def
    by (cases
        "ceil_log (to_nat dg + 1) \<le> ceil_log (maxDegree + 1)")
      (auto simp: throw_no_outcome)
  have composition_len:
    "length composition_roots = ceil_log (to_nat dg + 1) \<and>
     length composition_bs = ceil_log (to_nat dg + 1)"
    using ro_staged_composition_fri_program_output_lengths[OF composition_out]
    by simp
  have query_len: "length query_chunks = rounds"
    using ro_checked_staged_query_program_chunks_match_verifier[OF query_out]
    by blast
  show ?thesis
    unfolding data_eq degree_eq
    using trace_len alpha_len composition_len round_bound query_len by simp
qed

end

end
