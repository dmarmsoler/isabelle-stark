(*  Title:      RO_Honest_Execution_Replay.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory RO_Honest_Execution_Replay
imports "Stark.RO_Honest_Commitment_Replay" "Stark.RO_Honest_Verifier_Header" "Stark.RO_Honest_Verifier_Query_Replay"
begin

text \<open>Native completion of the honest execution contracts needed by the restored absorbing-RO application. Existing canonical declarations are reused.\<close>

setup \<open>Sign.root_path #> Sign.add_path "RO_Honest_Verifier_Replay"\<close>

lemma ro_recorded_messages_exact_replay:
  fixes sent s :: "'f::finite protocol_channel"
  assumes chain: "ro_absorb_lookup_chain sent start xs final"
    and ext: "sent \<le> s"
    and cursor: "PState s = start"
    and transcript: "PTranscript s = xs @ rest"
  shows "wp (ntimes protocol_absorb_read (length xs)) Q s =
    Q (Some (xs,s\<lparr>PState := final, PTranscript := rest\<rparr>))"
  using chain ext cursor transcript
proof (induction xs arbitrary: start s Q)
  case Nil
  then show ?case
    apply (simp add: wp_return)
    by fastforce
next
  case (Cons x xs)
  then obtain nxt where key:
    "fmlookup (HashMap sent) (TranscriptAbsorb start x) = Some nxt"
    and tail: "ro_absorb_lookup_chain sent nxt xs final" by auto
  have known: "fmlookup (HashMap s) (TranscriptAbsorb (PState s) x) = Some nxt"
    using protocol_merkle.hash_extension_lookup[OF key Cons.prems(2)] Cons.prems(3) by simp
  let ?t = "s\<lparr>PState := nxt,PTranscript := xs @ rest\<rparr>"
  have ext: "sent \<le> ?t"
    using Cons.prems(2) by (simp add: less_eq_hash_ext_def)
  have step: "wp protocol_absorb_read Q' s = Q' (Some (x,?t))" for Q'
    by (rule protocol_absorb_read_known_wp[OF _ known]) (use Cons.prems(4) in simp)
  show ?case
    by (simp add: wp_bind wp_return step Cons.IH[OF tail ext])
qed

lemma ro_absorb_lookup_chain_append_iff:
  "ro_absorb_lookup_chain s start (xs @ ys) final \<longleftrightarrow>
    (\<exists>mid. ro_absorb_lookup_chain s start xs mid \<and>
      ro_absorb_lookup_chain s mid ys final)"
  by (induction xs arbitrary: start) auto

lemma protocol_absorb_read_leaf_path_wp:
  fixes s sent :: "'f::finite protocol_channel"
  assumes chain: "ro_absorb_lookup_chain sent (PState s) (leaf # path) final"
    and ext: "sent \<le> s"
    and tr: "PTranscript s = (leaf # path) @ rest"
    and len: "length path=n"
  shows "wp (protocol_absorb_read \<bind> (\<lambda>v.
    ntimes protocol_absorb_read n \<bind> (\<lambda>ap. return (v,ap)))) Q s =
    Q (Some ((leaf,path),s\<lparr>PState := final,PTranscript := rest\<rparr>))"
proof -
  obtain mid where key:
    "fmlookup (HashMap sent) (TranscriptAbsorb (PState s) leaf)=Some mid"
    and tail: "ro_absorb_lookup_chain sent mid path final" using chain by auto
  have known: "fmlookup (HashMap s) (TranscriptAbsorb (PState s) leaf)=Some mid"
    by (rule protocol_merkle.hash_extension_lookup[OF key ext])
  let ?t = "s\<lparr>PState := mid,PTranscript := path@rest\<rparr>"
  have ext': "sent \<le> ?t" using ext by (simp add: less_eq_hash_ext_def)
  have head: "wp protocol_absorb_read F s=F (Some (leaf,?t))" for F
    by (rule protocol_absorb_read_known_wp[OF _ known]) (use tr in simp)
  have tail: "wp (ntimes protocol_absorb_read n) F ?t =
    F (Some (path,s\<lparr>PState := final,PTranscript := rest\<rparr>))" for F
    using ro_recorded_messages_exact_replay[OF tail ext', of rest F] len by simp
  show ?thesis by (simp add: wp_bind wp_return head tail)
qed

context soundness
begin
lemma receive_query_index_challenge_known_wp:
  assumes "fmlookup (HashMap s) (QueryIndexChallenge (PQueryCounter s) (PState s)) = Some b"
  shows "wp receive_query_index_challenge Q s =
    Q (Some (b,s\<lparr>PQueryCounter := Suc (PQueryCounter s)\<rparr>))"
  unfolding receive_query_index_challenge_def
  by (rule protocol_counted_challenge_known_wp) (rule assms)

lemma ro_recorded_messages_actual_wp:
  assumes recorded: "Some ((),sent) \<in> set_pmf ((ro_record_staged_messages xs) builder)"
    and ext: "sent \<le> s"
    and cursor: "PState s=PState builder"
    and transcript: "PTranscript s=xs@rest"
  shows "wp (ntimes protocol_absorb_read (length xs)) Q s =
    Q (Some (xs,s\<lparr>PState := PState sent,PTranscript := rest\<rparr>))"
  by (rule ro_recorded_messages_exact_replay[OF
    conjunct1[OF ro_record_staged_messages_absorb_lookup_chain[OF recorded]]
    ext cursor transcript])

lemma ro_receive_trace_fri_commits_known_wp:
  fixes root :: "'f"
  assumes tr: "PTranscript s=root#rest"
    and absorb: "fmlookup (HashMap s) (TranscriptAbsorb (PState s) root)=Some cursor"
    and challenge: "fmlookup (HashMap s) (TraceFriChallenge (PTraceFriCounter s) cursor)=Some b"
  shows "wp ro_receive_trace_fri_commits Q s=
    Q (Some ((b,root),s\<lparr>PState := cursor,PTranscript := rest,
      PTraceFriCounter := Suc (PTraceFriCounter s)\<rparr>))"
proof -
  have ch: "fmlookup (HashMap (s\<lparr>PState := cursor,PTranscript := rest\<rparr>))
    (TraceFriChallenge (PTraceFriCounter (s\<lparr>PState := cursor,PTranscript := rest\<rparr>))
      (PState (s\<lparr>PState := cursor,PTranscript := rest\<rparr>)))=Some b"
    using challenge by simp
  show ?thesis
    unfolding ro_receive_trace_fri_commits_def ro_receive_fri_commits_with_def
    by (simp add: wp_bind wp_return protocol_absorb_read_known_wp[OF tr absorb]
      receive_trace_fri_challenge_known_wp[OF ch])
qed

lemma ro_receive_composition_fri_commits_known_wp:
  fixes root :: "'f"
  assumes tr: "PTranscript s=root#rest"
    and absorb: "fmlookup (HashMap s) (TranscriptAbsorb (PState s) root)=Some cursor"
    and challenge: "fmlookup (HashMap s) (CompositionFriChallenge (PCompositionFriCounter s) cursor)=Some b"
  shows "wp ro_receive_composition_fri_commits Q s=
    Q (Some ((b,root),s\<lparr>PState := cursor,PTranscript := rest,
      PCompositionFriCounter := Suc (PCompositionFriCounter s)\<rparr>))"
proof -
  have ch: "fmlookup (HashMap (s\<lparr>PState := cursor,PTranscript := rest\<rparr>))
    (CompositionFriChallenge (PCompositionFriCounter (s\<lparr>PState := cursor,PTranscript := rest\<rparr>))
      (PState (s\<lparr>PState := cursor,PTranscript := rest\<rparr>)))=Some b"
    using challenge by simp
  show ?thesis
    unfolding ro_receive_composition_fri_commits_def ro_receive_fri_commits_with_def
    by (simp add: wp_bind wp_return protocol_absorb_read_known_wp[OF tr absorb]
      receive_composition_fri_challenge_known_wp[OF ch])
qed

lemma ro_alpha_round_known_wp:
  assumes tr: "PTranscript s=a#rest"
    and challenge: "fmlookup (HashMap s) (AlphaChallenge (PAlphaCounter s) (PState s))=Some a"
    and absorb: "fmlookup (HashMap s) (TranscriptAbsorb (PState s) a)=Some cursor"
  shows "wp ro_alpha_round Q s=
    Q (Some (a,s\<lparr>PAlphaCounter := Suc (PAlphaCounter s),
      PState := cursor,PTranscript := rest\<rparr>))"
proof -
  have tr': "PTranscript (s\<lparr>PAlphaCounter := Suc (PAlphaCounter s)\<rparr>)=a#rest" using tr by simp
  have key: "fmlookup (HashMap (s\<lparr>PAlphaCounter := Suc (PAlphaCounter s)\<rparr>))
    (TranscriptAbsorb (PState (s\<lparr>PAlphaCounter := Suc (PAlphaCounter s)\<rparr>)) a)=Some cursor"
    using absorb by simp
  show ?thesis unfolding ro_alpha_round_def
    by (simp add: wp_bind wp_return Let_def assert_def
      receive_alpha_challenge_known_wp[OF challenge]
      protocol_absorb_read_known_wp[OF tr' key])
qed

end

setup \<open>Sign.root_path #> Sign.add_path "RO_Honest_Verifier_Header_Primitives"\<close>

context soundness
begin
lemma ro_recorded_messages_counter_fields:
  assumes out: "Some((),t)\<in>set_pmf((ro_record_staged_messages xs) s)"
  shows "PTraceFriCounter t=PTraceFriCounter s \<and>
    PCompositionFriCounter t=PCompositionFriCounter s \<and>
    PAlphaCounter t=PAlphaCounter s \<and> PQueryCounter t=PQueryCounter s"
  using out unfolding ro_record_staged_messages_def
proof (induction xs arbitrary: s)
  case Nil then show ?case by simp
next
  case (Cons x xs)
  then obtain u where
    rec: "Some((),u)\<in>set_pmf((ro_record_staged_message x) s)"
    and tail: "Some((),t)\<in>set_pmf((mfold2 ro_record_staged_message xs) u)"
    by (auto elim!: set_pmf_bindE)
  show ?case using Cons.IH[OF tail] ro_record_staged_message_counter_preserves[OF rec] by simp
qed

end

setup \<open>Sign.root_path #> Sign.add_path "RO_Honest_Verifier_Header"\<close>

context soundness
begin
lemma ro_replay_initial_state:
  "ro_replay_state base adversary_initial_state xs = verifier_state_from_adversary base xs"
  by (simp add: ro_replay_state_def adversary_initial_state_def verifier_state_from_adversary_def)

lemma ro_complete_header_replay:
  assumes root: "hash_only_ro qr (trace_root_stage A)"
    and roots: "\<And>i bs. hash_only_ro qt (trace_fri_root_stage A i bs)"
    and tfinal: "\<And>bs. hash_only_ro qtf (trace_final_stage A bs)"
    and degree: "\<And>as. hash_only_ro qd (degree_stage A as)"
    and croots: "\<And>dg i bs. hash_only_ro qc (composition_fri_root_stage A dg i bs)"
    and cfinal: "\<And>dg bs. hash_only_ro qcf (composition_final_stage A dg bs)"
    and out: "Some(((fr,rs,bs,tf,as),dg,crs,cbs,cv),t)\<in>set_pmf
      ((ro_commitment_prefix A) s)"
    and guard: "to_nat dg\<le>maxDegree"
    and ext: "t\<le>base"
  shows "wp (protocol_absorb_read \<bind> (\<lambda>fr.
    ntimes ro_receive_trace_fri_commits (ceil_log clength) \<bind> (\<lambda>fl.
    protocol_absorb_read \<bind> (\<lambda>tf.
    mmap (replicate (length spec) ro_alpha_round) \<bind> (\<lambda>as.
    protocol_absorb_read \<bind> (\<lambda>dg.
    assert(to_nat dg\<le>maxDegree) \<bind> (\<lambda>_.
    ntimes ro_receive_composition_fri_commits (ceil_log(to_nat dg+1)) \<bind> (\<lambda>cfl.
    protocol_absorb_read \<bind> (\<lambda>cv. K fr fl tf as dg cfl cv)))))))))
    Q (ro_replay_state base s ((fr#rs@[tf]@as@[dg]@crs@[cv])@rest)) =
    wp (K fr (zip bs rs) tf as dg (zip cbs crs) cv) Q (ro_replay_state base t rest)"
proof -
  obtain h d dr c f where
    header: "Some((fr,rs,bs,tf,as),h)\<in>set_pmf((ro_header_prefix A) s)"
    and dout: "Some(dg,d)\<in>set_pmf((degree_stage A as) h)"
    and drec: "Some((),dr)\<in>set_pmf((ro_record_staged_message dg) d)"
    and chain: "Some((crs,cbs),c)\<in>set_pmf
      ((ro_staged_composition_fri_program A dg 0 (ceil_log(to_nat dg+1)) []) dr)"
    and fout: "Some(cv,f)\<in>set_pmf((composition_final_stage A dg cbs) c)"
    and frec: "Some((),t)\<in>set_pmf((ro_record_staged_message cv) f)"
    using out unfolding ro_commitment_prefix_def
    by (auto simp: assert_def throw_no_outcome elim!: set_pmf_bindE split: prod.splits if_splits)
  have fb: "f\<le>base"
    using ro_record_staged_message_absorb_lookup_state[OF frec] ext by (meson hash_ext_trans)
  have cf: "c\<le>f" using hash_only_ro_extends[OF cfinal] fout
    unfolding hash_extension_preserving_def by blast
  have cb: "c\<le>base" by (rule hash_ext_trans[OF cf fb])
  have drb: "dr\<le>base"
    using composition_prefix_properties[OF croots chain] cb by (meson hash_ext_trans)
  have db: "d\<le>base"
    using ro_record_staged_message_absorb_lookup_state[OF drec] drb by (meson hash_ext_trans)
  have hd: "h\<le>d" using hash_only_ro_extends[OF degree] dout
    unfolding hash_extension_preserving_def by blast
  have hb: "h\<le>base" by (rule hash_ext_trans[OF hd db])
  have df: "ro_replay_state base d xs=ro_replay_state base h xs" for xs
    by (rule ro_replay_hash_only_fields[OF degree dout])
  have ff: "ro_replay_state base f xs=ro_replay_state base c xs" for xs
    by (rule ro_replay_hash_only_fields[OF cfinal fout])
  have dw: "wp protocol_absorb_read F (ro_replay_state base h (dg#xs)) =
    F (Some(dg,ro_replay_state base dr xs))" for F xs
    using ro_recorded_scalar_replay[OF drec drb] df by simp
  have fw: "wp protocol_absorb_read F (ro_replay_state base c (cv#xs)) =
    F (Some(cv,ro_replay_state base t xs))" for F xs
    using ro_recorded_scalar_replay[OF frec ext] ff by simp
  show ?thesis
    apply (simp only: append_assoc append_Cons append_Nil)
    apply (subst ro_trace_header_replay[OF root roots tfinal header hb,
      where rest="(dg#crs@[cv])@rest", simplified append_assoc append_Cons append_Nil])
    by (simp add: wp_bind wp_return assert_def guard dw
      ro_composition_commitments_replay[OF croots chain cb, simplified] fw)
qed

end

setup \<open>Sign.root_path #> Sign.add_path "RO_Honest_Verifier_Query_Replay"\<close>

context soundness
begin
lemma ro_honest_query_replay_state:
  assumes open_cb: "hash_only_ro q m"
    and query: "Some(raw,u)\<in>set_pmf(receive_query_index_challenge before)"
    and opened: "Some(chunk,t)\<in>set_pmf(m u)"
    and recorded: "Some((),v)\<in>set_pmf((ro_record_staged_messages chunk) t)"
  shows "(ro_replay_state base before xs)\<lparr>PState:=PState v,PTranscript:=rest,
      PQueryCounter:=Suc(PQueryCounter before)\<rparr> = ro_replay_state base v rest"
  using receive_query_index_challenge_outcome[OF query]
    receive_query_index_challenge_counter_outcome[OF query]
    hash_only_ro_fields[OF open_cb opened] ro_recorded_messages_counter_fields[OF recorded]
  by (cases before; cases u; cases t; cases v) (simp add: ro_replay_state_def)

lemma ro_honest_checked_queries_replay_wp:
  fixes m :: "(unit, 'f protocol_channel) state_monad"
  assumes open_cb: "\<And>i raw. hash_only_ro q (query_opening_stage A i raw)"
    and step: "\<And>i raw before u chunk t v base rest Q.
      initial\<le>before \<Longrightarrow>
      Some(raw,u)\<in>set_pmf(receive_query_index_challenge before) \<Longrightarrow>
      Some(chunk,t)\<in>set_pmf((query_opening_stage A i raw) u) \<Longrightarrow>
      Some((),v)\<in>set_pmf((ro_record_staged_messages chunk) t) \<Longrightarrow>
      v\<le>base \<Longrightarrow>
      wp m Q (ro_replay_state base before (chunk@rest)) =
        Q (Some((),ro_replay_state base v rest))"
    and out: "Some(chunks,t)\<in>set_pmf
      ((ro_checked_staged_query_program A trs crs i n) before)"
    and prior: "initial\<le>before"
    and ext: "t\<le>base"
  shows "wp (ntimes m n) Q (ro_replay_state base before (List.concat chunks@rest)) =
    Q (Some(replicate n (),ro_replay_state base t rest))"
  using out prior ext
proof (induction n arbitrary: i before chunks Q)
  case 0
  then show ?case by (simp add: wp_return)
next
  case (Suc n)
  obtain raw chunk chunks' u v w where
    query: "Some(raw,u)\<in>set_pmf(receive_query_index_challenge before)"
    and opened: "Some(chunk,v)\<in>set_pmf((query_opening_stage A i raw) u)"
    and recorded: "Some((),w)\<in>set_pmf((ro_record_staged_messages chunk) v)"
    and tail: "Some(chunks',t)\<in>set_pmf
      ((ro_checked_staged_query_program A trs crs (Suc i) n) w)"
    and chunks: "chunks=chunk#chunks'"
    by (rule ro_checked_staged_query_program_Suc_outcomeE[OF Suc.prems(1)]) blast
  have bu: "before\<le>u" using receive_query_index_challenge_outcome[OF query] by simp
  have uv: "u\<le>v" using hash_only_ro_extends[OF open_cb] opened
    unfolding hash_extension_preserving_def by blast
  have vw: "v\<le>w" using ro_record_staged_messages_absorb_lookup_chain[OF recorded] by simp
  have iw: "initial\<le>w" using Suc.prems(2) bu uv vw by (meson hash_ext_trans)
  have wt: "w\<le>t" by (rule ro_honest_checked_queries_extend[OF open_cb tail])
  have wb: "w\<le>base" by (rule hash_ext_trans[OF wt Suc.prems(3)])
  have first: "wp m F (ro_replay_state base before (chunk@(List.concat chunks'@rest))) =
    F (Some((),ro_replay_state base w (List.concat chunks'@rest)))" for F
    by (rule step[OF Suc.prems(2) query opened recorded wb])
  have remaining: "wp (ntimes m n) F (ro_replay_state base w (List.concat chunks'@rest)) =
    F (Some(replicate n (),ro_replay_state base t rest))" for F
    by (rule Suc.IH[OF tail iw Suc.prems(3)])
  show ?case
    by (simp only: chunks concat.simps append_assoc ntimes.simps wp_bind first
      option.case prod.case remaining wp_return replicate.simps)
qed

lemma ro_replay_wp_no_failure:
  assumes replay: "\<And>Q. wp m Q s=Q (Some(x,t))"
  shows "None\<notin>set_pmf (m s)"
proof -
  have zero: "wp m (\<lambda>out. if out=None then 1 else 0) s=0"
    using replay[of "\<lambda>out. if out=None then 1 else 0"] by simp
  show ?thesis using zero by (auto simp: wp_zero_iff)
qed

end

end
