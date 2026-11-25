(*  Title:      RO_Honest_Trace_Reconstruction.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory RO_Honest_Trace_Reconstruction
  imports
  "Stark.Staged_Security_Experiment_RO_Verify_Header_Replay" "Stark.RO_Honest_Replay_Primitives"
begin

context soundness
begin

lemma hash_only_ro_extends:
  assumes "hash_only_ro q m"
  shows "hash_extension_preserving m"
  by (rule controlled_ro_program_extension[OF hash_only_ro_controlled[OF assms]])

lemma hash_only_ro_fields:
  assumes prog: "hash_only_ro q m"
    and out: "Some (x,t) \<in> set_pmf (m s)"
  shows "PState t=PState s \<and> PTranscript t=PTranscript s \<and>
    PTraceFriCounter t=PTraceFriCounter s \<and>
    PCompositionFriCounter t=PCompositionFriCounter s \<and>
    PAlphaCounter t=PAlphaCounter s \<and> PQueryCounter t=PQueryCounter s"
  using controlled_stage_outcome_fields[OF hash_only_ro_controlled[OF prog] out] by auto

lemma trace_prefix_properties:
  assumes roots: "\<And>i bs. hash_only_ro q (trace_fri_root_stage A i bs)"
    and out: "Some ((rs,bs'),t) \<in> set_pmf ((ro_staged_trace_fri_program A i n bs) s)"
  shows "s \<le> t \<and> PTraceFriCounter t = PTraceFriCounter s+n \<and>
    PAlphaCounter t = PAlphaCounter s \<and> length bs' = length bs+n"
  using out
proof (induction n arbitrary: i bs s rs bs' t)
  case 0
  then show ?case by (simp add: hash_ext_refl)
next
  case (Suc n)
  obtain r s1 s2 b s3 tail where
    rout: "Some (r,s1) \<in> set_pmf ((trace_fri_root_stage A i bs) s)"
    and rec: "Some ((),s2) \<in> set_pmf ((ro_record_staged_message r) s1)"
    and recv: "Some (b,s3) \<in> set_pmf (receive_trace_fri_challenge s2)"
    and tout: "Some ((tail,bs'),t) \<in> set_pmf
      ((ro_staged_trace_fri_program A (Suc i) n (bs@[b])) s3)"
    using Suc.prems by (auto elim!: set_pmf_bindE split: prod.splits)
  have root_ext: "s \<le> s1" using hash_only_ro_extends[OF roots] rout
    unfolding hash_extension_preserving_def by blast
  note root_fields = hash_only_ro_fields[OF roots rout]
  have rec_ext: "s1 \<le> s2"
    using ro_record_staged_message_absorb_lookup_state[OF rec] by simp
  note rec_fields = ro_record_staged_message_counter_preserves[OF rec]
  have recv_ext: "s2 \<le> s3" using receive_trace_fri_challenge_outcome[OF recv] by simp
  note recv_fields = receive_trace_fri_challenge_counter_outcome[OF recv]
  note rest = Suc.IH[OF tout]
  have "s \<le> t"
    using root_ext rec_ext recv_ext rest by (meson hash_ext_trans)
  then show ?case using root_fields rec_fields recv_fields rest by simp
qed

end

end
