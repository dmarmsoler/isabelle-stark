(*  Title:      RO_Honest_Verifier_Header_Primitives.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory RO_Honest_Verifier_Header_Primitives
  imports
  "Stark.RO_Honest_Verifier_Replay" "Stark.RO_Honest_Composition_Reconstruction"
begin

context soundness
begin

lemma ro_replay_hash_only_fields:
  assumes prog: "hash_only_ro q m"
    and out: "Some(x,t)\<in>set_pmf(m s)"
  shows "ro_replay_state base t xs=ro_replay_state base s xs"
  using hash_only_ro_fields[OF prog out]
  by (cases s; cases t) (simp add: ro_replay_state_def)

lemma ro_trace_fri_challenge_replay:
  assumes out: "Some(b,t)\<in>set_pmf(receive_trace_fri_challenge s)"
    and ext: "t\<le>base"
  shows "wp receive_trace_fri_challenge Q (ro_replay_state base s xs) =
    Q (Some(b,ro_replay_state base t xs))"
proof -
  note p=receive_trace_fri_challenge_outcome[OF out]
  note c=receive_trace_fri_challenge_counter_outcome[OF out]
  have key: "fmlookup (HashMap (ro_replay_state base s xs))
    (TraceFriChallenge (PTraceFriCounter (ro_replay_state base s xs))
      (PState (ro_replay_state base s xs)))=Some b"
    using hash_extension_lookup[OF conjunct2[OF conjunct2[OF conjunct2[OF p]]] ext] by simp
  have eq: "(ro_replay_state base s xs)\<lparr>PTraceFriCounter:=Suc(PTraceFriCounter s)\<rparr> =
    ro_replay_state base t xs"
    using p c by (cases s; cases t) (simp add: ro_replay_state_def)
  show ?thesis using receive_trace_fri_challenge_known_wp[OF key, where Q=Q] eq by simp
qed

lemma ro_composition_fri_challenge_replay:
  assumes out: "Some(b,t)\<in>set_pmf(receive_composition_fri_challenge s)"
    and ext: "t\<le>base"
  shows "wp receive_composition_fri_challenge Q (ro_replay_state base s xs) =
    Q (Some(b,ro_replay_state base t xs))"
proof -
  note p=receive_composition_fri_challenge_outcome[OF out]
  note c=receive_composition_fri_challenge_counter_outcome[OF out]
  have key: "fmlookup (HashMap (ro_replay_state base s xs))
    (CompositionFriChallenge (PCompositionFriCounter (ro_replay_state base s xs))
      (PState (ro_replay_state base s xs)))=Some b"
    using hash_extension_lookup[OF conjunct2[OF conjunct2[OF conjunct2[OF p]]] ext] by simp
  have eq: "(ro_replay_state base s xs)\<lparr>PCompositionFriCounter:=Suc(PCompositionFriCounter s)\<rparr> =
    ro_replay_state base t xs"
    using p c by (cases s; cases t) (simp add: ro_replay_state_def)
  show ?thesis using receive_composition_fri_challenge_known_wp[OF key, where Q=Q] eq by simp
qed

lemma ro_trace_challenge_history:
  assumes out: "Some((rs,bs'),t)\<in>set_pmf((ro_staged_trace_fri_program A i n bs) s)"
  shows "bs'=bs @ drop (length bs) bs'"
  using out
proof (induction n arbitrary: i bs s rs bs' t)
  case 0 then show ?case by simp
next
  case (Suc n)
  then obtain b s3 tail where
    tail: "Some((tail,bs'),t)\<in>set_pmf
      ((ro_staged_trace_fri_program A (Suc i) n (bs@[b])) s3)"
    by (auto elim!: set_pmf_bindE split: prod.splits)
  from Suc.IH[OF tail] show ?case by (metis append_assoc append_eq_conv_conj)
qed

lemma ro_trace_commitments_replay:
  assumes roots: "\<And>j bs. hash_only_ro q (trace_fri_root_stage A j bs)"
    and out: "Some((rs,bs'),t)\<in>set_pmf((ro_staged_trace_fri_program A i n bs) s)"
    and ext: "t\<le>base"
  shows "wp (ntimes ro_receive_trace_fri_commits n) Q (ro_replay_state base s (rs@rest)) =
    Q (Some(zip (drop (length bs) bs') rs,ro_replay_state base t rest))"
  using out ext
proof (induction n arbitrary: i bs s rs bs' t base rest Q)
  case 0 then show ?case by (simp add: wp_return)
next
  case (Suc n)
  obtain r s1 s2 b s3 tail where
    rout: "Some(r,s1)\<in>set_pmf((trace_fri_root_stage A i bs) s)"
    and rec: "Some((),s2)\<in>set_pmf((ro_record_staged_message r) s1)"
    and recv: "Some(b,s3)\<in>set_pmf(receive_trace_fri_challenge s2)"
    and tail: "Some((tail,bs'),t)\<in>set_pmf
      ((ro_staged_trace_fri_program A (Suc i) n (bs@[b])) s3)"
    and rs: "rs=r#tail"
    using Suc.prems(1) by (auto elim!: set_pmf_bindE split: prod.splits)
  have s3base: "s3\<le>base"
    using trace_prefix_properties[OF roots tail] Suc.prems(2) by (meson hash_ext_trans)
  have s2base: "s2\<le>base"
    using receive_trace_fri_challenge_outcome[OF recv] s3base by (meson hash_ext_trans)
  have fields: "ro_replay_state base s1 xs=ro_replay_state base s xs" for xs
    by (rule ro_replay_hash_only_fields[OF roots rout])
  have step: "wp ro_receive_trace_fri_commits F (ro_replay_state base s (r#xs)) =
    F (Some((b,r),ro_replay_state base s3 xs))" for F xs
    unfolding ro_receive_trace_fri_commits_def ro_receive_fri_commits_with_def
    using ro_recorded_scalar_replay[OF rec s2base] fields
    by (simp add: wp_bind wp_return ro_trace_fri_challenge_replay[OF recv s3base])
  have history: "bs'=(bs@[b])@drop (length (bs@[b])) bs'"
    by (rule ro_trace_challenge_history[OF tail])
  have drop: "drop (length bs) bs'=b#drop (length (bs@[b])) bs'"
    using arg_cong[OF history, of "drop (length bs)"] by simp
  show ?case
    by (simp add: wp_bind wp_return step Suc.IH[OF tail Suc.prems(2)] rs drop)
qed

lemma ro_composition_challenge_history:
  assumes out: "Some((rs,bs'),t)\<in>set_pmf((ro_staged_composition_fri_program A dg i n bs) s)"
  shows "bs'=bs @ drop (length bs) bs'"
  using out
proof (induction n arbitrary: i bs s rs bs' t)
  case 0 then show ?case by simp
next
  case (Suc n)
  then obtain b s3 tail where
    tail: "Some((tail,bs'),t)\<in>set_pmf
      ((ro_staged_composition_fri_program A dg (Suc i) n (bs@[b])) s3)"
    by (auto elim!: set_pmf_bindE split: prod.splits)
  from Suc.IH[OF tail] show ?case by (metis append_assoc append_eq_conv_conj)
qed

lemma ro_composition_commitments_replay:
  assumes roots: "\<And>j bs. hash_only_ro q (composition_fri_root_stage A dg j bs)"
    and out: "Some((rs,bs'),t)\<in>set_pmf((ro_staged_composition_fri_program A dg i n bs) s)"
    and ext: "t\<le>base"
  shows "wp (ntimes ro_receive_composition_fri_commits n) Q (ro_replay_state base s (rs@rest)) =
    Q (Some(zip (drop (length bs) bs') rs,ro_replay_state base t rest))"
  using out ext
proof (induction n arbitrary: i bs s rs bs' t base rest Q)
  case 0 then show ?case by (simp add: wp_return)
next
  case (Suc n)
  obtain r s1 s2 b s3 tail where
    rout: "Some(r,s1)\<in>set_pmf((composition_fri_root_stage A dg i bs) s)"
    and rec: "Some((),s2)\<in>set_pmf((ro_record_staged_message r) s1)"
    and recv: "Some(b,s3)\<in>set_pmf(receive_composition_fri_challenge s2)"
    and tail: "Some((tail,bs'),t)\<in>set_pmf
      ((ro_staged_composition_fri_program A dg (Suc i) n (bs@[b])) s3)"
    and rs: "rs=r#tail"
    using Suc.prems(1) by (auto elim!: set_pmf_bindE split: prod.splits)
  have s3base: "s3\<le>base"
    using composition_prefix_properties[OF roots tail] Suc.prems(2) by (meson hash_ext_trans)
  have s2base: "s2\<le>base"
    using receive_composition_fri_challenge_outcome[OF recv] s3base by (meson hash_ext_trans)
  have fields: "ro_replay_state base s1 xs=ro_replay_state base s xs" for xs
    by (rule ro_replay_hash_only_fields[OF roots rout])
  have step: "wp ro_receive_composition_fri_commits F (ro_replay_state base s (r#xs)) =
    F (Some((b,r),ro_replay_state base s3 xs))" for F xs
    unfolding ro_receive_composition_fri_commits_def ro_receive_fri_commits_with_def
    using ro_recorded_scalar_replay[OF rec s2base] fields
    by (simp add: wp_bind wp_return ro_composition_fri_challenge_replay[OF recv s3base])
  have history: "bs'=(bs@[b])@drop (length (bs@[b])) bs'"
    by (rule ro_composition_challenge_history[OF tail])
  have drop: "drop (length bs) bs'=b#drop (length (bs@[b])) bs'"
    using arg_cong[OF history, of "drop (length bs)"] by simp
  show ?case
    by (simp add: wp_bind wp_return step Suc.IH[OF tail Suc.prems(2)] rs drop)
qed

end

end
