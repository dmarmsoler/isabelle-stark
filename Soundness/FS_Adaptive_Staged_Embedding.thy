(*  Title:      FS_Adaptive_Staged_Embedding.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory FS_Adaptive_Staged_Embedding
  imports
  "Stark.FS_Staged_Replay_Composition" "Stark.FS_Full_Transcript_Reconstruction"
begin

context soundness
begin

lemma fs_fixed_callbacks_extend:
  "fs_callbacks_extend(fs_fixed_transcript_staged_adversary A source)"
  unfolding fs_callbacks_extend_def
  by (auto intro: controlled_ro_program_extension[OF fs_fixed_transcript_callbacks_controlled(1)]
    controlled_ro_program_extension[OF fs_fixed_transcript_callbacks_controlled(2)]
    controlled_ro_program_extension[OF fs_fixed_transcript_callbacks_controlled(3)]
    controlled_ro_program_extension[OF fs_fixed_transcript_callbacks_controlled(4)]
    controlled_ro_program_extension[OF fs_fixed_transcript_callbacks_controlled(5)]
    controlled_ro_program_extension[OF fs_fixed_transcript_callbacks_controlled(6)]
    controlled_ro_program_extension[OF fs_fixed_transcript_callbacks_controlled(7)])

text \<open>The adversary transformation replays a fixed producer at the staged
callbacks and serves its returned transcript through the existing sliced
adversary. Private sampling is handled by the normalization mixture below;
oracle queries and adaptive continuations remain in the fixed strategy.\<close>

definition fs_compile_replay ::
  "'f staged_adversary \<Rightarrow> ('f,'f list) fs_program \<Rightarrow> 'f staged_adversary" where
  "fs_compile_replay A P = fs_replay_staged P (fs_fixed_transcript_staged_adversary A)"


lemma fs_compile_replay_elimination_native:
 assumes fixed: "fs_fixed P"
 shows "ro_absorb_checked_staged_security_experiment(fs_compile_replay A P) =
   (fs_run P \<bind> (\<lambda>source. ro_absorb_checked_staged_security_experiment
     (fs_fixed_transcript_staged_adversary A source)))"
 unfolding fs_compile_replay_def
 by (rule fs_replay_staged_elimination_native[OF fixed])
    (rule fs_fixed_callbacks_extend)


lemma fs_producer_initial_fields:
  assumes bound: "fs_query_bound q P"
    and out: "Some(source,t)\<in>set_pmf((fs_run P)(verifier_state_from_adversary base []))"
  shows "t=verifier_state_from_adversary t []"
  using controlled_ro_program_preserves_protocol_fields[OF fs_run_controlled[OF bound],
    unfolded protocol_fields_preserving_def, rule_format, OF out]
  by (cases t) (simp add: verifier_state_from_adversary_def)


lemma fs_compile_replay_kernel_observation:
 assumes bound: "fs_query_bound q P"
   and observe: "\<And>x s xs. observe (Some(x,s\<lparr>PTranscript:=xs\<rparr>))=observe (Some(x,s))"
   and out: "Some(source,t)\<in>set_pmf
     ((fs_run P)(verifier_state_from_adversary base []))"
 shows "map_pmf observe (ro_absorb_checked_staged_security_experiment
     (fs_fixed_transcript_staged_adversary A source) t) =
   map_pmf observe ((verifier_state_transfer source \<bind> (\<lambda>_. ro_verify_monad)) t)"
proof (rule pmf_nn_integral_ext)
 fix G :: "_ \<Rightarrow> ennreal"
 have obs: "fs_ignores_transcript (\<lambda>out. G (observe out))"
   using observe by (simp add: fs_ignores_transcript_def)
 have fields: "t=verifier_state_from_adversary t []"
   by (rule fs_producer_initial_fields[OF bound out])
 note replay = fs_fixed_transcript_full_reconstruction_wp[OF obs, where A=A
   and source=source and base=t]
 have point: "wp (ro_absorb_checked_staged_security_experiment
     (fs_fixed_transcript_staged_adversary A source)) (\<lambda>out. G (observe out)) t =
   wp (verifier_state_transfer source \<bind> (\<lambda>_. ro_verify_monad)) (\<lambda>out. G (observe out)) t"
   using replay
   by (subst (1) fields)
      (simp add: verifier_state_transfer_def wp_bind wp_get wp_put)
 show "nn_integral (measure_pmf (map_pmf observe
     (ro_absorb_checked_staged_security_experiment
       (fs_fixed_transcript_staged_adversary A source) t))) G =
   nn_integral (measure_pmf (map_pmf observe
     ((verifier_state_transfer source \<bind> (\<lambda>_. ro_verify_monad)) t))) G"
   using point by (simp add: wp_def)
qed

lemma fs_compile_replay_observation:
 assumes fixed: "fs_fixed P" and bound: "fs_query_bound q P"
   and observe: "\<And>x s xs. observe (Some(x,s\<lparr>PTranscript:=xs\<rparr>))=observe (Some(x,s))"
 shows "map_pmf observe (ro_absorb_checked_staged_security_experiment
     (fs_compile_replay A P) (verifier_state_from_adversary base [])) =
   map_pmf observe (fs_security_experiment P (verifier_state_from_adversary base []))"
 unfolding fs_compile_replay_elimination_native[OF fixed] fs_security_experiment_def
   Prob_Monad.sm_bind_def
 by (rule Replay_Mixtures.spmf_observed_bind_cong)
    (rule fs_compile_replay_kernel_observation[unfolded Prob_Monad.sm_bind_def, where ?observe=observe, OF bound observe], simp add: in_set_spmf)

lemma fs_compile_replay_event:
 assumes fixed: "fs_fixed P" and bound: "fs_query_bound q P"
   and event: "\<And>x s xs. E(Some(x,s\<lparr>PTranscript:=xs\<rparr>))=E(Some(x,s))"
 shows "wp_event (ro_absorb_checked_staged_security_experiment(fs_compile_replay A P)) E
     (verifier_state_from_adversary base []) =
   wp_event (fs_security_experiment P) E (verifier_state_from_adversary base [])"
 using arg_cong[OF fs_compile_replay_observation[where ?observe=E, OF fixed bound event],
   where f="\<lambda>p. Sigma_Algebra.measure(measure_pmf p){True}"]
 by (simp add: wp_event_def vimage_def)



text \<open>The compiled experiment is mixed over fixed strategies drawn from
fs_normalize. Its observation correspondence retains failure and returned data;
the observation must ignore the final residual transcript.\<close>

definition fs_compiled_mixture where
  "fs_compiled_mixture A P = lift(\<lambda>_. fs_normalize P) \<bind>
    (\<lambda>T. ro_absorb_checked_staged_security_experiment(fs_compile_replay A T))"


lemma fs_compiled_mixture_observation:
 assumes bound: "fs_query_bound q P"
   and observe: "\<And>x s xs. observe (Some(x,s\<lparr>PTranscript:=xs\<rparr>))=observe (Some(x,s))"
 shows "map_pmf observe (fs_compiled_mixture A P (verifier_state_from_adversary base [])) =
   map_pmf observe (fs_security_experiment P (verifier_state_from_adversary base []))"
proof -
 let ?s = "verifier_state_from_adversary base []"
 let ?D = "fs_normalize P"
 let ?compiled = "\<lambda>T. ro_absorb_checked_staged_security_experiment (fs_compile_replay A T) ?s"
 have point: "map_pmf observe (?compiled T) =
     map_pmf observe (fs_security_experiment T ?s)"
   if T: "T\<in>set_pmf ?D" for T
   by (rule fs_compile_replay_observation[
       where ?observe=observe and A=A and base=base,
       OF fs_normalize_fixed[OF T] fs_normalize_bound[OF bound T] observe])
 have normalize: "bind_pmf ?D (\<lambda>T. fs_security_experiment T ?s) =
     fs_security_experiment P ?s"
   using fun_cong[OF fs_normalize_security[of P], of ?s]
   by (simp only: lift_bind_apply)
 have "map_pmf observe (bind_pmf ?D ?compiled) =
     map_pmf observe (bind_pmf ?D (\<lambda>T. fs_security_experiment T ?s))"
   unfolding map_bind_pmf
   by (rule bind_pmf_cong[OF refl]) (rule point)
 then show ?thesis
   by (simp only: fs_compiled_mixture_def lift_bind_apply normalize)
qed

theorem fs_compiled_mixture_wp:
 assumes bound: "fs_query_bound q P" and obs: "fs_ignores_transcript F"
 shows "wp(fs_compiled_mixture A P) F (verifier_state_from_adversary base []) =
   wp(fs_security_experiment P) F (verifier_state_from_adversary base [])"
proof -
 have eq: "map_pmf F (fs_compiled_mixture A P (verifier_state_from_adversary base [])) =
   map_pmf F (fs_security_experiment P (verifier_state_from_adversary base []))"
   by (rule fs_compiled_mixture_observation[OF bound])
      (use obs in \<open>simp add: fs_ignores_transcript_def\<close>)
 show ?thesis using arg_cong[OF eq, where f="\<lambda>p. nn_integral (measure_pmf p) id"]
   by (simp add: wp_def)
qed


corollary fs_compiled_mixture_acceptance:
  assumes "fs_query_bound q P"
  shows "wp_event(fs_compiled_mixture A P) accepted adversary_initial_state =
    fs_acceptance_probability P"
  using fs_compiled_mixture_wp[OF assms, where A=A and base=adversary_initial_state
    and F="\<lambda>out. if accepted out then 1 else 0"]
  by (simp add: fs_ignores_transcript_def accepted_def[abs_def] fs_acceptance_probability_def
    wp_event_expectation[symmetric] verifier_state_from_adversary_def adversary_initial_state_def)

corollary fs_compiled_staged_acceptance_mixture:
  assumes "fs_query_bound q P"
  shows "measure_pmf.expectation (fs_normalize P)
    (\<lambda>T. wp_event(ro_absorb_checked_staged_security_experiment(fs_compile_replay A T))
      accepted adversary_initial_state) = fs_acceptance_probability P"
  using fs_compiled_mixture_acceptance[OF assms, where A=A]
  by (simp add: fs_compiled_mixture_def wp_event_lift_bind)

lemma fs_compile_replay_callbacks_controlled:
  assumes bound: "fs_query_bound q P" and fixed: "fs_fixed P"
  shows "controlled_ro_program q (trace_root_stage(fs_compile_replay A P))"
    and "controlled_ro_program q (trace_fri_root_stage(fs_compile_replay A P) i bs)"
    and "controlled_ro_program q (trace_final_stage(fs_compile_replay A P) bs)"
    and "controlled_ro_program q (degree_stage(fs_compile_replay A P) as)"
    and "controlled_ro_program q (composition_fri_root_stage(fs_compile_replay A P) dg i bs)"
    and "controlled_ro_program q (composition_final_stage(fs_compile_replay A P) dg bs)"
    and "controlled_ro_program q (query_opening_stage(fs_compile_replay A P) i raw)"
  unfolding fs_compile_replay_def fs_replay_staged_def
  by (auto intro!: fs_fixed_controlled_cont[OF bound fixed, where r=0, simplified]
    intro: fs_fixed_transcript_callbacks_controlled)

text \<open>This is the FS-to-staged reduction boundary. Clients prove the staged
bound for every fixed strategy with the original syntactic query restriction.
Normalization support and the acceptance-distribution correspondence are proved
here from the actual normalization and compiler contracts.\<close>

lemma fs_compiled_staged_bound_suffices:
 assumes bound: "fs_query_bound q P"
   and staged: "\<And>T. fs_fixed T \<Longrightarrow> fs_query_bound q T \<Longrightarrow>
     wp_event(ro_absorb_checked_staged_security_experiment(fs_compile_replay A T))
       accepted adversary_initial_state\<le>epsilon"
 shows "fs_acceptance_probability P\<le>epsilon"
proof -
 let ?D = "fs_normalize P"
 let ?prob = "\<lambda>T. wp_event
   (ro_absorb_checked_staged_security_experiment (fs_compile_replay A T))
   accepted adversary_initial_state"
 have point: "?prob T\<le>epsilon" if T: "T\<in>set_pmf ?D" for T
   by (rule staged[OF fs_normalize_fixed[OF T] fs_normalize_bound[OF bound T]])
 have "measure_pmf.expectation ?D ?prob\<le>epsilon"
 proof (rule measure_pmf.integral_le_const)
   show "integrable (measure_pmf ?D) ?prob"
     by (rule integrable_measure_pmf_finite[OF finite_fs_normalize[OF bound]])
   show "AE T in measure_pmf ?D. ?prob T\<le>epsilon"
     by (simp add: AE_measure_pmf_iff point)
 qed
 then show ?thesis
   by (simp only: fs_compiled_staged_acceptance_mixture[OF bound])
qed

end

end
