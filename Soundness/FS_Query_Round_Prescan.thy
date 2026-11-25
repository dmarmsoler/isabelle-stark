(*  Title:      FS_Query_Round_Prescan.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory FS_Query_Round_Prescan
  imports
  "Stark.Staged_Security_Experiment_RO_Query_Round_Replay" "Stark.FS_Transcript_Prescan"
begin

context soundness
begin

definition fs_query_round_body
  where "fs_query_round_body fr f_fl f_final as fl final raw =
    (let idx = index (to_nat raw) in do {
      fv \<leftarrow> mmap (ro_check_decommit_on_query fr idx);
      (fi,fx,flen,fpow) \<leftarrow> mfold (idx,hd fv,clength*scale,1)
        (ro_receive_query_commits f_fl);
      assert (fx=f_final);
      (i,x,len,pw) \<leftarrow> mfold (idx,cp_eval as fv (h^idx*shift),clength*scale,1)
        (ro_receive_query_commits fl);
      assert (x=final)
    })"

lemma fs_query_round_body_exact:
  "ro_verifier_query_round_program fr f_fl f_final as fl final =
    (receive_query_index_challenge \<bind> fs_query_round_body fr f_fl f_final as fl final)"
  by (simp add: ro_verifier_query_round_program_def fs_query_round_body_def[abs_def])

lemma fs_query_receive_known:
  assumes "fmlookup (HashMap s) (QueryIndexChallenge (PQueryCounter s) (PState s))=Some a"
  shows "wp receive_query_index_challenge F s =
    F (Some(a,s\<lparr>PQueryCounter:=Suc(PQueryCounter s)\<rparr>))"
  unfolding receive_query_index_challenge_def protocol_receive_counted_tagged_random_field_element_def
  by (simp add: wp_bind wp_get wp_modify wp_return hash_known_wp[OF assms])

lemma fs_record_shadow_wp:
  fixes s :: "'f protocol_channel"
  shows "wp (ro_record_staged_messages xs) F s =
    wp (shadow_absorb xs (PState s))
      (\<lambda>out. case out of None \<Rightarrow> F None | Some(cursor,t) \<Rightarrow>
        F (Some((),t\<lparr>PState:=cursor,PTranscript:=PTranscript s @ xs\<rparr>))) s"
proof (induction xs arbitrary: s F)
  case Nil
  then show ?case
    by (simp add: ro_record_staged_messages_def wp_return)
next
  case (Cons x xs)
  let ?key = "TranscriptAbsorb (PState s) x"
  let ?t = "\<lambda>a. s\<lparr>HashMap:=fmupd ?key a (HashMap s)\<rparr>"
  let ?f = "\<lambda>a t. t\<lparr>PState:=a,PTranscript:=PTranscript t@[x]\<rparr>"
  let ?post = "\<lambda>out. case out of None \<Rightarrow> F None | Some(cursor,t) \<Rightarrow>
      F (Some((),t\<lparr>PState:=cursor,PTranscript:=PTranscript s @ (x#xs)\<rparr>))"
  have step: "wp (ro_record_staged_messages xs) F (?f a (?t a)) =
      wp (shadow_absorb xs a) ?post (?t a)" for a
  proof -
    note transport = fs_shadow_transport[where f="?f a" and xs=xs and cursor=a
      and s="?t a" and F="\<lambda>out. case out of None \<Rightarrow> F None | Some(cursor,t) \<Rightarrow>
        F (Some((),t\<lparr>PState:=cursor,PTranscript:=(PTranscript s@[x])@xs\<rparr>))"]
    show ?thesis
      using Cons.IH[of F "?f a (?t a)"] transport
      by (simp cong: option.case_cong prod.case_cong)
  qed
  show ?case
    using step
    by (simp add: ro_record_staged_messages_def ro_record_staged_message_def
      wp_bind wp_get wp_hash wp_modify)
qed

lemma fs_query_chunk_index_irrelevant:
  "verifier_query_round_chunk idx trs crs chunk =
    verifier_query_round_chunk idx' trs crs chunk"
  unfolding verifier_query_round_chunk_def query_decommitment_transcript_def powers_scaled_def
  by simp

lemma fs_actual_query_success_shape:
  assumes outcome: "Some((),t)\<in>set_pmf
    ((ro_verifier_query_round_program fr ffl tf as cfl cf) s)"
  defines "L \<equiv> verifier_query_round_transcript_length 0 (map snd ffl) (map snd cfl)"
  shows "verifier_query_round_chunk 0 (map snd ffl) (map snd cfl)
    (take L (PTranscript s))"
proof -
  obtain raw chunk where shape:
    "verifier_query_round_chunk (index (to_nat raw)) (map snd ffl) (map snd cfl) chunk"
    and split: "PTranscript s=chunk@PTranscript t"
    using ro_verifier_query_round_program_outcome_with_lookup_chain[OF outcome] by blast
  have len: "length chunk=L"
    using verifier_query_round_chunk_length[OF shape]
      verifier_query_round_transcript_length_index_irrelevant
    unfolding L_def by metis
  show ?thesis
    using shape split len fs_query_chunk_index_irrelevant[of "index(to_nat raw)" "map snd ffl" "map snd cfl" chunk 0]
    by simp
qed

end

end
