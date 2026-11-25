(*  Title:      RO_Honest_Verifier_Header.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory RO_Honest_Verifier_Header
  imports
  "Stark.RO_Honest_Verifier_Header_Primitives"
begin

context soundness
begin

lemma ro_trace_header_replay:
  assumes root: "hash_only_ro qr (trace_root_stage A)"
    and roots: "\<And>i bs. hash_only_ro qt (trace_fri_root_stage A i bs)"
    and final: "\<And>bs. hash_only_ro qf (trace_final_stage A bs)"
    and out: "Some((fr,rs,bs,tf,as),t)\<in>set_pmf((ro_header_prefix A) s)"
    and ext: "t\<le>base"
  shows "wp (protocol_absorb_read \<bind> (\<lambda>fr.
    ntimes ro_receive_trace_fri_commits (ceil_log clength) \<bind> (\<lambda>fl.
    protocol_absorb_read \<bind> (\<lambda>tf.
    mmap (replicate (length spec) ro_alpha_round) \<bind> (\<lambda>as. K fr fl tf as)))))
      Q (ro_replay_state base s ((fr#rs@[tf]@as)@rest)) =
    wp (K fr (zip bs rs) tf as) Q (ro_replay_state base t rest)"
proof -
  obtain s1 s2 s3 s4 s5 where
    rout: "Some(fr,s1)\<in>set_pmf((trace_root_stage A) s)"
    and rrec: "Some((),s2)\<in>set_pmf((ro_record_staged_message fr) s1)"
    and tr: "Some((rs,bs),s3)\<in>set_pmf
      ((ro_staged_trace_fri_program A 0 (ceil_log clength) []) s2)"
    and fout: "Some(tf,s4)\<in>set_pmf((trace_final_stage A bs) s3)"
    and frec: "Some((),s5)\<in>set_pmf((ro_record_staged_message tf) s4)"
    and alphas: "Some(as,t)\<in>set_pmf((ro_staged_alpha_program (length spec)) s5)"
    using out unfolding ro_header_prefix_def
    by (auto elim!: set_pmf_bindE split: prod.splits)
  have s5b: "s5\<le>base"
    using ro_staged_alpha_program_absorb_lookup_chain[OF alphas] ext by (meson hash_ext_trans)
  have s4b: "s4\<le>base"
    using ro_record_staged_message_absorb_lookup_state[OF frec] s5b by (meson hash_ext_trans)
  have s3s4: "s3\<le>s4" using hash_only_ro_extends[OF final] fout
    unfolding hash_extension_preserving_def by blast
  have s3b: "s3\<le>base" by (rule hash_ext_trans[OF s3s4 s4b])
  have s2b: "s2\<le>base"
    using trace_prefix_properties[OF roots tr] s3b by (meson hash_ext_trans)
  have rf: "ro_replay_state base s1 xs=ro_replay_state base s xs" for xs
    by (rule ro_replay_hash_only_fields[OF root rout])
  have ff: "ro_replay_state base s4 xs=ro_replay_state base s3 xs" for xs
    by (rule ro_replay_hash_only_fields[OF final fout])
  have rw: "wp protocol_absorb_read F (ro_replay_state base s (fr#xs)) =
    F (Some(fr,ro_replay_state base s2 xs))" for F xs
    using ro_recorded_scalar_replay[OF rrec s2b] rf by simp
  have fw: "wp protocol_absorb_read F (ro_replay_state base s3 (tf#xs)) =
    F (Some(tf,ro_replay_state base s5 xs))" for F xs
    using ro_recorded_scalar_replay[OF frec s5b] ff by simp
  show ?thesis
    by (simp add: wp_bind rw ro_trace_commitments_replay[OF roots tr s3b]
      fw ro_alphas_replay[OF alphas ext])
qed

end

end
