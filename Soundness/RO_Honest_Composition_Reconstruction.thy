(*  Title:      RO_Honest_Composition_Reconstruction.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory RO_Honest_Composition_Reconstruction
  imports
  "Stark.RO_Honest_Trace_Reconstruction" "Stark.RO_Honest_Header_Reconstruction"
begin

context soundness
begin

lemma composition_prefix_properties:
  assumes roots: "\<And>i bs. hash_only_ro q (composition_fri_root_stage A dg i bs)"
    and out: "Some ((rs,bs'),t) \<in> set_pmf ((ro_staged_composition_fri_program A dg i n bs) s)"
  shows "s \<le> t \<and> PCompositionFriCounter t = PCompositionFriCounter s+n \<and>
    PTraceFriCounter t = PTraceFriCounter s \<and> length bs' = length bs+n"
  using out
proof (induction n arbitrary: i bs s rs bs' t)
  case 0
  then show ?case by (simp add: hash_ext_refl)
next
  case (Suc n)
  obtain r s1 s2 b s3 tail where
    rout: "Some (r,s1) \<in> set_pmf ((composition_fri_root_stage A dg i bs) s)"
    and rec: "Some ((),s2) \<in> set_pmf ((ro_record_staged_message r) s1)"
    and recv: "Some (b,s3) \<in> set_pmf (receive_composition_fri_challenge s2)"
    and tout: "Some ((tail,bs'),t) \<in> set_pmf
      ((ro_staged_composition_fri_program A dg (Suc i) n (bs@[b])) s3)"
    using Suc.prems by (auto elim!: set_pmf_bindE split: prod.splits)
  have root_ext: "s \<le> s1" using hash_only_ro_extends[OF roots] rout
    unfolding hash_extension_preserving_def by blast
  note root_fields = hash_only_ro_fields[OF roots rout]
  have rec_ext: "s1 \<le> s2"
    using ro_record_staged_message_absorb_lookup_state[OF rec] by simp
  note rec_fields = ro_record_staged_message_counter_preserves[OF rec]
  have recv_ext: "s2 \<le> s3" using receive_composition_fri_challenge_outcome[OF recv] by simp
  note recv_fields = receive_composition_fri_challenge_counter_outcome[OF recv]
  note rest = Suc.IH[OF tout]
  have "s \<le> t"
    using root_ext rec_ext recv_ext rest by (meson hash_ext_trans)
  then show ?case using root_fields rec_fields recv_fields rest by simp
qed

definition ro_commitment_prefix where
  "ro_commitment_prefix A =
    (ro_header_prefix A \<bind> (\<lambda>data.
     case data of (fr,rs,bs,ffinal,as) \<Rightarrow>
     degree_stage A as \<bind> (\<lambda>dg.
     ro_record_staged_message dg \<bind> (\<lambda>_.
     assert (ceil_log (to_nat dg+1) \<le> ceil_log (maxDegree+1)) \<bind> (\<lambda>_.
     ro_staged_composition_fri_program A dg 0 (ceil_log (to_nat dg+1)) [] \<bind> (\<lambda>(crs,cbs).
     composition_final_stage A dg cbs \<bind> (\<lambda>cv.
     ro_record_staged_message cv \<bind> (\<lambda>_.
     return (data,dg,crs,cbs,cv)))))))))"

definition ro_after_commitment_prefix where
  "ro_after_commitment_prefix A prefix =
    (case prefix of ((fr,rs,bs,ffinal,as),dg,crs,cbs,cv) \<Rightarrow>
     ro_checked_staged_query_program A rs crs 0 rounds \<bind> (\<lambda>chunks.
     return \<lparr>staged_trace_root=fr,staged_trace_fri_roots=rs,
       staged_trace_fri_challenges=bs,staged_trace_final=ffinal,
       staged_alphas=as,staged_degree=dg,staged_composition_fri_roots=crs,
       staged_composition_fri_challenges=cbs,staged_composition_final=cv,
       staged_query_chunks=chunks\<rparr>))"

lemma ro_commitment_prefix_decomposition:
  "ro_checked_staged_transcript_program A =
    ro_commitment_prefix A \<bind> ro_after_commitment_prefix A"
  unfolding ro_checked_program_header_decomposition ro_after_header_def
    ro_commitment_prefix_def ro_after_commitment_prefix_def
  by (simp add: sm_bind_assoc case_prod_unfold)

end

end
