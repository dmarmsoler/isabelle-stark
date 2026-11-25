(*  Title:      RO_Honest_Commitment_Replay.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory RO_Honest_Commitment_Replay
imports "Stark.RO_Honest_Shadow_Replay" "Stark.RO_Honest_Composition_Reconstruction"
begin

text \<open>Native completion of the honest execution contracts needed by the restored absorbing-RO application. Existing canonical declarations are reused.\<close>

lemma wp_eq_const_on_support:
  assumes "\<And>out. out \<in> set_pmf (m s) \<Longrightarrow> Q out = c"
  shows "wp m Q s = c"
proof -
  have "wp m Q s = wp m (\<lambda>_. c) s"
    unfolding wp_def
    by (rule nn_integral_cong_AE)
      (use assms in \<open>auto simp: AE_measure_pmf_iff\<close>)
  then show ?thesis by simp
qed

setup \<open>Sign.root_path #> Sign.add_path "RO_Honest_Header_Reconstruction"\<close>

context soundness
begin
definition shadow_header
  :: "'f staged_adversary \<Rightarrow> 'f \<Rightarrow>
    ('f \<times> 'f list \<times> 'f list \<times> 'f \<times> 'f list, 'f protocol_channel) state_monad"
where
  "shadow_header A cursor =
    (trace_root_stage A \<bind> (\<lambda>fr.
     hash (TranscriptAbsorb cursor fr) \<bind> (\<lambda>c.
     shadow_trace A 0 (ceil_log clength) [] c \<bind> (\<lambda>(rs,bs,c').
     trace_final_stage A bs \<bind> (\<lambda>final.
     hash (TranscriptAbsorb c' final) \<bind> (\<lambda>c''.
     shadow_alphas 0 (length spec) c'' \<bind> (\<lambda>(as,_).
     return (fr,rs,bs,final,as))))))))"

lemma shadow_header_hash_only:
  assumes root: "hash_only_ro qr (trace_root_stage A)"
    and roots: "\<And>i bs. hash_only_ro qt (trace_fri_root_stage A i bs)"
    and final: "\<And>bs. hash_only_ro qf (trace_final_stage A bs)"
  shows "hash_only_ro (qr+1+((qt+2)*ceil_log clength)+qf+1+2*length spec)
    (shadow_header A cursor)"
proof -
  have step: "hash_only_ro (qr + Suc (((qt+2)*ceil_log clength) + (qf + Suc (2*length spec))))
      (shadow_header A cursor)"
    unfolding shadow_header_def
    apply (rule hash_only_ro_bind[OF root])
    apply (rule hash_only_ro.Ask)
    apply (rule hash_only_ro_bind[OF shadow_trace_hash_only[OF roots]])
    apply (simp only: case_prod_unfold)
    apply (rule hash_only_ro_bind[OF final])
    apply (rule hash_only_ro.Ask)
    apply (rule hash_only_ro_map)
    apply (rule shadow_alphas_hash_only)
    done
  show ?thesis using step by (simp add: algebra_simps)
qed

lemma shadow_header_replay:
  assumes root: "hash_only_ro qr (trace_root_stage A)"
    and roots: "\<And>i bs. hash_only_ro qt (trace_fri_root_stage A i bs)"
    and final: "\<And>bs. hash_only_ro qf (trace_final_stage A bs)"
    and out: "Some (data,t) \<in> set_pmf ((ro_header_prefix A) s)"
    and counters: "PTraceFriCounter s=0" "PAlphaCounter s=0"
    and ext: "t \<le> u"
  shows "wp (shadow_header A (PState s)) Q u = Q (Some (data,u))"
proof -
  obtain fr s1 s2 rs bs s3 ffinal s4 s5 as where
    root_out: "Some (fr,s1) \<in> set_pmf ((trace_root_stage A) s)"
    and root_rec: "Some ((),s2) \<in> set_pmf ((ro_record_staged_message fr) s1)"
    and trace_out: "Some ((rs,bs),s3) \<in> set_pmf
      ((ro_staged_trace_fri_program A 0 (ceil_log clength) []) s2)"
    and final_out: "Some (ffinal,s4) \<in> set_pmf ((trace_final_stage A bs) s3)"
    and final_rec: "Some ((),s5) \<in> set_pmf ((ro_record_staged_message ffinal) s4)"
    and alphas: "Some (as,t) \<in> set_pmf ((ro_staged_alpha_program (length spec)) s5)"
    and data: "data=(fr,rs,bs,ffinal,as)"
    using out unfolding ro_header_prefix_def
    by (auto elim!: set_pmf_bindE split: prod.splits)
  note rfields = hash_only_ro_fields[OF root root_out]
  note rr = ro_record_staged_message_absorb_lookup_state[OF root_rec]
  note rrc = ro_record_staged_message_counter_preserves[OF root_rec]
  note tp = trace_prefix_properties[OF roots trace_out]
  note ffields = hash_only_ro_fields[OF final final_out]
  note frp = ro_record_staged_message_absorb_lookup_state[OF final_rec]
  note frc = ro_record_staged_message_counter_preserves[OF final_rec]
  have s3s4: "s3 \<le> s4" using hash_only_ro_extends[OF final] final_out
    unfolding hash_extension_preserving_def by blast
  have s5t: "s5 \<le> t" using ro_staged_alpha_program_absorb_lookup_chain[OF alphas] by simp
  have s5u: "s5 \<le> u" by (rule hash_ext_trans[OF s5t ext])
  have s4u: "s4 \<le> u" using frp s5u by (meson hash_ext_trans)
  have s3u: "s3 \<le> u" by (rule hash_ext_trans[OF s3s4 s4u])
  have s2u: "s2 \<le> u" using tp s3u by (meson hash_ext_trans)
  have s1u: "s1 \<le> u" using rr s2u by (meson hash_ext_trans)
  have rw: "wp (trace_root_stage A) F u=F (Some (fr,u))" for F
    using hash_only_ro_replayable[OF root] root_out s1u unfolding replayable_ro_def by blast
  have rk: "fmlookup (HashMap u) (TranscriptAbsorb (PState s) fr)=Some (PState s2)"
    using hash_extension_lookup[OF conjunct1[OF rr] s2u] rfields by simp
  have trctr: "PTraceFriCounter s2=0" using counters rfields rrc by simp
  have tw: "wp (shadow_trace A 0 (ceil_log clength) [] (PState s2)) F u =
      F (Some ((rs,bs,PState s3),u))" for F
    by (rule shadow_trace_replay[OF roots trace_out trctr s3u])
  have fw: "wp (trace_final_stage A bs) F u=F (Some (ffinal,u))" for F
    using hash_only_ro_replayable[OF final] final_out s4u unfolding replayable_ro_def by blast
  have fk: "fmlookup (HashMap u) (TranscriptAbsorb (PState s3) ffinal)=Some (PState s5)"
    using hash_extension_lookup[OF conjunct1[OF frp] s5u] ffields by simp
  have actr: "PAlphaCounter s5=0" using counters rfields rrc tp ffields frc by simp
  have aw: "wp (shadow_alphas 0 (length spec) (PState s5)) F u =
      F (Some ((as,PState t),u))" for F
    using shadow_alphas_replay[OF alphas ext, of F] actr by simp
  show ?thesis unfolding shadow_header_def
    by (simp add: wp_bind wp_return rw hash_known_wp[OF rk] tw fw hash_known_wp[OF fk] aw data)
qed

lemma ro_record_no_failure:
  "None \<notin> set_pmf ((ro_record_staged_message x) s)"
  unfolding ro_record_staged_message_def
  by (simp add: no_failure_bindI protocol_hash_no_failure)

lemma ro_alphas_no_failure:
  "None \<notin> set_pmf ((ro_staged_alpha_program n) s)"
  by (induction n arbitrary: s)
    (simp_all add: no_failure_bindI receive_alpha_challenge_no_failure ro_record_no_failure)

lemma ro_trace_no_failure:
  assumes roots: "\<And>i bs. hash_only_ro q (trace_fri_root_stage A i bs)"
  shows "None \<notin> set_pmf ((ro_staged_trace_fri_program A i n bs) s)"
  by (induction n arbitrary: i bs s)
    (simp_all add: no_failure_bindI hash_only_ro_no_failure[OF roots]
      receive_trace_fri_challenge_no_failure ro_record_no_failure split: prod.splits)

lemma ro_header_no_failure:
  assumes root: "hash_only_ro qr (trace_root_stage A)"
    and roots: "\<And>i bs. hash_only_ro qt (trace_fri_root_stage A i bs)"
    and final: "\<And>bs. hash_only_ro qf (trace_final_stage A bs)"
  shows "None \<notin> set_pmf ((ro_header_prefix A) s)"
  unfolding ro_header_prefix_def
  by (simp add: no_failure_bindI hash_only_ro_no_failure[OF root]
    hash_only_ro_no_failure[OF final] ro_trace_no_failure[OF roots]
    ro_record_no_failure ro_alphas_no_failure split: prod.splits)

lemma ro_header_prefix_cong:
  assumes "trace_root_stage A=trace_root_stage B"
    "trace_fri_root_stage A=trace_fri_root_stage B"
    "trace_final_stage A=trace_final_stage B"
  shows "ro_header_prefix A=ro_header_prefix B"
proof -
  have trace: "ro_staged_trace_fri_program A i n bs=ro_staged_trace_fri_program B i n bs"
    for i n bs using assms(2) by (induction n arbitrary: i bs) simp_all
  show ?thesis unfolding ro_header_prefix_def using assms trace by simp
qed

definition ro_composition_frontier
where
  "ro_composition_frontier A =
    (ro_header_prefix A \<bind> (\<lambda>data.
     case data of (fr,rs,bs,ffinal,as) \<Rightarrow>
     degree_stage A as \<bind> (\<lambda>dg.
     ro_record_staged_message dg \<bind> (\<lambda>_.
     assert (ceil_log (to_nat dg+1) \<le> ceil_log (maxDegree+1)) \<bind> (\<lambda>_.
     (if ceil_log (to_nat dg+1)=0
      then composition_final_stage A dg []
      else composition_fri_root_stage A dg 0 []) \<bind> (\<lambda>v.
     ro_record_staged_message v \<bind> (\<lambda>_.
     return (data,dg,v))))))))"

definition ro_finish_composition_frontier
where
  "ro_finish_composition_frontier A frontier =
    (case frontier of ((fr,rs,bs,ffinal,as),dg,v) \<Rightarrow>
     (if ceil_log (to_nat dg+1)=0
      then return ([],[],v)
      else receive_composition_fri_challenge \<bind> (\<lambda>b.
       ro_staged_composition_fri_program A dg 1 (ceil_log (to_nat dg+1)-1) [b] \<bind> (\<lambda>(crs,cbs).
       composition_final_stage A dg cbs \<bind> (\<lambda>cv.
       ro_record_staged_message cv \<bind> (\<lambda>_.
       return (v#crs,cbs,cv)))))) \<bind> (\<lambda>(crs,cbs,cv).
     ro_checked_staged_query_program A rs crs 0 rounds \<bind> (\<lambda>chunks.
     return \<lparr>staged_trace_root=fr,staged_trace_fri_roots=rs,
       staged_trace_fri_challenges=bs,staged_trace_final=ffinal,
       staged_alphas=as,staged_degree=dg,staged_composition_fri_roots=crs,
       staged_composition_fri_challenges=cbs,staged_composition_final=cv,
       staged_query_chunks=chunks\<rparr>)))"

lemma ro_bind_cont_cong:
  fixes m :: "('a, 'f protocol_channel) state_monad"
    and k1 k2 :: "'a \<Rightarrow> ('b, 'f protocol_channel) state_monad"
  assumes "\<And>x. k1 x=k2 x"
  shows "(m \<bind> k1)=(m \<bind> k2)"
  by (rule arg_cong[where f="\<lambda>k. m \<bind> k"]) (rule ext, rule assms)

lemma ro_composition_frontier_decomposition:
  "ro_checked_staged_transcript_program A =
    ro_composition_frontier A \<bind> ro_finish_composition_frontier A"
proof -
  have after: "ro_after_header A data =
     ((case data of (fr,rs,bs,ffinal,as) \<Rightarrow>
     degree_stage A as \<bind> (\<lambda>dg.
     ro_record_staged_message dg \<bind> (\<lambda>_.
     assert (ceil_log (to_nat dg+1) \<le> ceil_log (maxDegree+1)) \<bind> (\<lambda>_.
     (if ceil_log (to_nat dg+1)=0 then composition_final_stage A dg []
       else composition_fri_root_stage A dg 0 []) \<bind> (\<lambda>v.
     ro_record_staged_message v \<bind> (\<lambda>_.
     return (data,dg,v))))))) \<bind> ro_finish_composition_frontier A)" for data
    unfolding ro_after_header_def ro_finish_composition_frontier_def
    apply (simp add: sm_bind_assoc case_prod_unfold Let_def)
    apply (rule ro_bind_cont_cong)
    subgoal for dg
      by (cases "ceil_log (to_nat dg+1)")
        (simp_all add: sm_bind_assoc case_prod_unfold)
    done
  show ?thesis
    unfolding ro_checked_program_header_decomposition ro_composition_frontier_def sm_bind_assoc
    by (rule ro_bind_cont_cong, rule after)
qed

lemma ro_header_output_lengths:
  assumes roots: "\<And>i bs. hash_only_ro qt (trace_fri_root_stage A i bs)"
    and out: "Some ((fr,rs,bs,ffinal,as),t) \<in> set_pmf ((ro_header_prefix A) s)"
  shows "length bs=ceil_log clength \<and> length as=length spec"
proof -
  obtain s2 s3 s5 where
    trace: "Some ((rs,bs),s3) \<in> set_pmf
      ((ro_staged_trace_fri_program A 0 (ceil_log clength) []) s2)"
    and alpha: "Some (as,t) \<in> set_pmf ((ro_staged_alpha_program (length spec)) s5)"
    using out unfolding ro_header_prefix_def by (auto elim!: set_pmf_bindE)
  show ?thesis using trace_prefix_properties[OF roots trace]
    ro_staged_alpha_program_output_length[OF alpha] by simp
qed

end

setup \<open>Sign.root_path #> Sign.add_path "RO_Honest_Composition_Reconstruction"\<close>

context soundness
begin
primrec shadow_composition
  :: "'f staged_adversary \<Rightarrow> 'f \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'f list \<Rightarrow> 'f \<Rightarrow>
     ('f list \<times> 'f list \<times> 'f, 'f protocol_channel) state_monad"
where
  "shadow_composition A dg i 0 bs cursor = return ([],bs,cursor)"
| "shadow_composition A dg i (Suc n) bs cursor =
    (composition_fri_root_stage A dg i bs \<bind> (\<lambda>r.
     hash (TranscriptAbsorb cursor r) \<bind> (\<lambda>c.
     hash (CompositionFriChallenge i c) \<bind> (\<lambda>b.
     shadow_composition A dg (Suc i) n (bs@[b]) c \<bind> (\<lambda>(rs,bs',final).
     return (r#rs,bs',final))))))"

lemma shadow_composition_hash_only:
  assumes roots: "\<And>j bs. hash_only_ro q (composition_fri_root_stage A dg j bs)"
  shows "hash_only_ro ((q+2)*n) (shadow_composition A dg i n bs cursor)"
proof (induction n arbitrary: i bs cursor)
  case 0
  show ?case by auto
next
  case (Suc n)
  have step: "hash_only_ro (q + Suc (Suc ((q+2)*n)))
      (shadow_composition A dg i (Suc n) bs cursor)"
    unfolding shadow_composition.simps
    apply (rule hash_only_ro_bind[OF roots])
    apply (intro hash_only_ro.Ask)
    apply (simp only: case_prod_unfold)
    apply (rule hash_only_ro_map)
    using Suc.IH by (simp add: algebra_simps)
  show ?case using step by (simp add: algebra_simps)
qed

lemma shadow_composition_replay:
  assumes roots: "\<And>j bs. hash_only_ro q (composition_fri_root_stage A dg j bs)"
    and out: "Some ((rs,bs'),t) \<in> set_pmf ((ro_staged_composition_fri_program A dg i n bs) s)"
    and ctr: "PCompositionFriCounter s=i"
    and ext: "t \<le> u"
  shows "wp (shadow_composition A dg i n bs (PState s)) Q u =
    Q (Some ((rs,bs',PState t),u))"
  using out ctr ext
proof (induction n arbitrary: i bs s rs bs' t u Q)
  case 0
  then show ?case by (simp add: wp_return)
next
  case (Suc n)
  obtain r s1 s2 b s3 tail where
    rout: "Some (r,s1) \<in> set_pmf ((composition_fri_root_stage A dg i bs) s)"
    and rec: "Some ((),s2) \<in> set_pmf ((ro_record_staged_message r) s1)"
    and recv: "Some (b,s3) \<in> set_pmf (receive_composition_fri_challenge s2)"
    and tout: "Some ((tail,bs'),t) \<in> set_pmf
      ((ro_staged_composition_fri_program A dg (Suc i) n (bs@[b])) s3)"
    and rs: "rs=r#tail"
    using Suc.prems(1) by (auto elim!: set_pmf_bindE split: prod.splits)
  note root_fields = hash_only_ro_fields[OF roots rout]
  note rec_props = ro_record_staged_message_absorb_lookup_state[OF rec]
  note rec_fields = ro_record_staged_message_counter_preserves[OF rec]
  note recv_props = receive_composition_fri_challenge_outcome[OF recv]
  note recv_fields = receive_composition_fri_challenge_counter_outcome[OF recv]
  have s3t: "s3 \<le> t" using composition_prefix_properties[OF roots tout] by simp
  have s3u: "s3 \<le> u" by (rule hash_ext_trans[OF s3t Suc.prems(3)])
  have s2u: "s2 \<le> u" using recv_props s3u by (meson hash_ext_trans)
  have s1u: "s1 \<le> u" using rec_props s2u by (meson hash_ext_trans)
  have root_wp: "wp (composition_fri_root_stage A dg i bs) F u = F (Some (r,u))" for F
    using hash_only_ro_replayable[OF roots] rout s1u
    unfolding replayable_ro_def by blast
  have absorb: "fmlookup (HashMap u) (TranscriptAbsorb (PState s) r) = Some (PState s2)"
    using hash_extension_lookup[OF conjunct1[OF rec_props] s2u] root_fields by simp
  have challenge: "fmlookup (HashMap u) (CompositionFriChallenge i (PState s2)) = Some b"
    using hash_extension_lookup[OF conjunct2[OF conjunct2[OF conjunct2[OF recv_props]]] s3u]
      root_fields rec_fields Suc.prems(2) by simp
  have next_ctr: "PCompositionFriCounter s3=Suc i"
    using root_fields rec_fields recv_fields Suc.prems(2) by simp
  have next_cursor: "PState s3=PState s2" using recv_props by simp
  have rest_wp:
    "wp (shadow_composition A dg (Suc i) n (bs@[b]) (PState s2)) F u =
       F (Some ((tail,bs',PState t),u))" for F
    using Suc.IH[OF tout next_ctr Suc.prems(3), of F] next_cursor by simp
  show ?case
    by (simp add: wp_bind wp_return root_wp hash_known_wp[OF absorb]
      hash_known_wp[OF challenge] rest_wp rs)
qed

lemma ro_composition_no_failure:
  assumes roots: "\<And>i bs. hash_only_ro q (composition_fri_root_stage A dg i bs)"
  shows "None \<notin> set_pmf ((ro_staged_composition_fri_program A dg i n bs) s)"
  by (induction n arbitrary: i bs s)
    (simp_all add: no_failure_bindI hash_only_ro_no_failure[OF roots]
      receive_composition_fri_challenge_no_failure ro_record_no_failure split: prod.splits)

lemma wp_equality_support:
  fixes m n :: "('x, 'f protocol_channel) state_monad"
  assumes eq: "\<And>Q. wp m Q s=wp n Q s"
    and out: "out \<in> set_pmf (m s)"
  shows "out \<in> set_pmf (n s)"
proof -
  have zero_iff: "wp m (\<lambda>x. if x=out then 1 else 0) s = 0 \<longleftrightarrow>
      wp n (\<lambda>x. if x=out then 1 else 0) s = 0"
    using eq by simp
  show ?thesis using zero_iff out by (auto simp: wp_zero_iff)
qed

end

end
