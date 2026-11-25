(*  Title:      RO_Honest_Verifier_Query_Replay.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory RO_Honest_Verifier_Query_Replay
  imports
  "Stark.RO_Honest_Trace_Reconstruction"
begin

context soundness
begin

lemma ro_honest_checked_queries_extend:
  assumes open_cb: "\<And>i raw. hash_only_ro q (query_opening_stage A i raw)"
    and out: "Some(chunks,t)\<in>set_pmf
      ((ro_checked_staged_query_program A trs crs i n) before)"
  shows "before\<le>t"
  using out
proof (induction n arbitrary: i before chunks)
  case 0
  then show ?case by (simp add: hash_ext_refl)
next
  case (Suc n)
  obtain raw chunk chunks' u v w where
    query: "Some(raw,u)\<in>set_pmf(receive_query_index_challenge before)"
    and opened: "Some(chunk,v)\<in>set_pmf((query_opening_stage A i raw) u)"
    and recorded: "Some((),w)\<in>set_pmf((ro_record_staged_messages chunk) v)"
    and tail: "Some(chunks',t)\<in>set_pmf
      ((ro_checked_staged_query_program A trs crs (Suc i) n) w)"
    by (rule ro_checked_staged_query_program_Suc_outcomeE[OF Suc.prems]) blast
  have bu: "before\<le>u" using receive_query_index_challenge_outcome[OF query] by simp
  have uv: "u\<le>v" using hash_only_ro_extends[OF open_cb] opened
    unfolding hash_extension_preserving_def by blast
  have vw: "v\<le>w" using ro_record_staged_messages_absorb_lookup_chain[OF recorded] by simp
  have wt: "w\<le>t" by (rule Suc.IH[OF tail])
  show ?case using bu uv vw wt by (meson hash_ext_trans)
qed

end

end
