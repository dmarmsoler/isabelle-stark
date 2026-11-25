(*  Title:      FS_Challenge_Accounting.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory FS_Challenge_Accounting
 imports
  "Stark.FS_Builder_Witness_Accounting" "Stark.Soundness_RO_Drift_Per_Key" "Stark.Soundness_FRI_Correlated_Agreement_Adaptive_Charging" "Stark.Soundness_FRI_Robust_Decoded_Alpha_Pivot"
begin

context soundness
begin

lemma fs_per_key_bounded_transition:
 assumes fresh: "fmlookup M x=None"
   and direct: "card {y. hash_state_relation_direct_activation R M x y}\<le>b"
   and subset: "{y. hash_state_relation_drift_activation R M x y}\<subseteq>T"
   and finite: "finite T" and cap: "card T\<le>2*card(fmdom' M)+2"
 shows "card {y. hash_state_relation_transition (conditioned_fri_relation_bounded L R)
   M (fmupd x y M)} \<le> b+(2*L+2)"
unfolding hash_relation_transition_fmap conditioned_fri_relation_bounded_fmap
proof (rule fmap_guarded_transition_target_card[where U=UNIV and T=T, simplified])
 show "\<And>v. card (fmdom' (fmupd x v M)) \<le> L \<Longrightarrow> card (fmdom' M) \<le> L"
   by (rule fmap_domain_cap_update)
 show "card (fmdom' M) \<le> L \<Longrightarrow> card {v. fmap_relation_direct R M x v} \<le> b"
   using direct by (simp add: hash_relation_direct_fmap)
 show "card (fmdom' M) \<le> L \<Longrightarrow> {v. fmap_relation_drift R M x v} \<subseteq> T"
   using subset by (simp add: hash_relation_drift_fmap)
 show "card (fmdom' M) \<le> L \<Longrightarrow> card T \<le> 2*L+2"
   using cap by linarith
qed


lemma fs_trace_per_key_transition:
 assumes fresh: "fmlookup M x=None" and ep: "clength*scale=2^N"
   and fit: "Suc(ceil_log clength)\<le>N"
   and rate: "4*fri_padded_degree_bound(clength-1)\<le>clength*scale"
 shows "card {y. hash_state_relation_transition
   (conditioned_fri_relation_bounded L mca_conditioned_trace_fri_bad_challenge_relation)
   M (fmupd x y M)} \<le> fri_mca_direct_cap+(2*L+2)"
 by (rule fs_per_key_bounded_transition[OF fresh
   mca_conditioned_trace_fri_bad_challenge_relation_direct_fiber_card_bound[OF ep fit rate]
   _ finite_conditioned_fri_relation_drift_targets conditioned_drift_card])
   (use mca_conditioned_trace_fri_bad_challenge_relation_drift_activation_imp_target[OF fresh]
     in blast)

lemma fs_composition_per_key_transition:
 assumes fresh: "fmlookup M x=None" and ep: "clength*scale=2^N"
   and fit: "Suc(ceil_log(Suc maxDegree))\<le>N"
   and rate: "4*fri_padded_degree_bound maxDegree\<le>clength*scale"
 shows "card {y. hash_state_relation_transition
   (conditioned_fri_relation_bounded L mca_conditioned_composition_fri_bad_challenge_relation)
   M (fmupd x y M)} \<le> fri_mca_direct_cap+(2*L+2)"
 by (rule fs_per_key_bounded_transition[OF fresh
   mca_conditioned_composition_fri_bad_challenge_relation_direct_fiber_card_bound[OF ep fit rate]
   _ finite_conditioned_fri_relation_drift_targets conditioned_drift_card])
   (use mca_conditioned_composition_fri_bad_challenge_relation_drift_activation_imp_target[OF fresh]
     in blast)

lemma fs_alpha_per_key_transition:
 assumes fresh: "fmlookup M x=None"
 shows "card {y. hash_state_relation_transition
   (conditioned_fri_relation_bounded L robust_alpha_pivot_absorbed_query_relation)
   M (fmupd x y M)} \<le> 1+(2*L+2)"
 by (rule fs_per_key_bounded_transition[OF fresh
   robust_alpha_pivot_absorbed_query_relation_direct_fiber_card_bound
   _ finite_alpha_pivot_relation_drift_targets alpha_drift_card])
   (use robust_alpha_pivot_absorbed_query_relation_drift_activation_imp_target[OF fresh]
     in blast)

lemma fs_builder_bounded_recap:
 assumes fixed: "fs_fixed P" and bound: "fs_query_bound Q P"
   and outcome: "Some (((prefix,prefix_state),data,query_start,raws,query_states),t)
     \<in>set_pmf((ro_checked_staged_transcript_program_with_first_root_and_query_witnesses
       (fs_compile_replay A P)) adversary_initial_state)"
   and clean: "\<not>hash_map_output_collision t"
   and old: "hash_state_relation_transition (conditioned_fri_relation_bounded L R)
     (HashMap adversary_initial_state) (HashMap t)"
 shows "hash_state_relation_transition
   (conditioned_fri_relation_bounded (fs_builder_fresh_budget Q) R)
   (HashMap adversary_initial_state) (HashMap t)"
proof (rule conditioned_relation_active_imp_bounded_initial_transition)
 show "\<exists>x y. hash_state_relation_active R (HashMap t) x y"
   using old unfolding hash_state_relation_transition_def
     hash_state_relation_active_def conditioned_fri_relation_bounded_def by blast
 show "card(fmdom'(HashMap t))\<le>fs_builder_fresh_budget Q"
   by (rule fs_builder_witness_domain[OF fixed bound outcome clean])
qed

lemma fs_compiled_trace_relation:
 assumes fixed: "fs_fixed P" and bound: "fs_query_bound Q P"
   and ep: "clength*scale=2^N" and fit: "Suc(ceil_log clength)\<le>N"
   and rate: "4*fri_padded_degree_bound(clength-1)\<le>clength*scale"
 shows "wp_event
   (ro_checked_staged_transcript_program_with_first_root_and_query_witnesses(fs_compile_replay A P))
   (hash_state_relation_transition_event
     (conditioned_fri_relation_bounded (fs_builder_fresh_budget Q)
       mca_conditioned_trace_fri_bad_challenge_relation)
     (HashMap adversary_initial_state))
   adversary_initial_state \<le>
     real(fs_builder_fresh_budget Q*(fri_mca_direct_cap+(2*fs_builder_fresh_budget Q+2)))/real size"
 by (rule fs_builder_witness_relation[OF fixed bound])
   (rule fs_trace_per_key_transition[OF _ ep fit rate])

lemma fs_compiled_composition_relation:
 assumes fixed: "fs_fixed P" and bound: "fs_query_bound Q P"
   and ep: "clength*scale=2^N" and fit: "Suc(ceil_log(Suc maxDegree))\<le>N"
   and rate: "4*fri_padded_degree_bound maxDegree\<le>clength*scale"
 shows "wp_event
   (ro_checked_staged_transcript_program_with_first_root_and_query_witnesses(fs_compile_replay A P))
   (hash_state_relation_transition_event
     (conditioned_fri_relation_bounded (fs_builder_fresh_budget Q)
       mca_conditioned_composition_fri_bad_challenge_relation)
     (HashMap adversary_initial_state))
   adversary_initial_state \<le>
     real(fs_builder_fresh_budget Q*(fri_mca_direct_cap+(2*fs_builder_fresh_budget Q+2)))/real size"
 by (rule fs_builder_witness_relation[OF fixed bound])
   (rule fs_composition_per_key_transition[OF _ ep fit rate])

lemma fs_compiled_alpha_relation:
 assumes fixed: "fs_fixed P" and bound: "fs_query_bound Q P"
 shows "wp_event
   (ro_checked_staged_transcript_program_with_first_root_and_query_witnesses(fs_compile_replay A P))
   (hash_state_relation_transition_event
     (conditioned_fri_relation_bounded (fs_builder_fresh_budget Q)
       robust_alpha_pivot_absorbed_query_relation)
     (HashMap adversary_initial_state))
   adversary_initial_state \<le>
     real(fs_builder_fresh_budget Q*(1+(2*fs_builder_fresh_budget Q+2)))/real size"
 by (rule fs_builder_witness_relation[OF fixed bound])
   (rule fs_alpha_per_key_transition)

lemma fs_compiled_trace_mca_bad:
  assumes fixed: "fs_fixed P" and bound: "fs_query_bound Q P"
    and ep: "clength * scale = 2 ^ N"
    and fit: "Suc (ceil_log clength) \<le> N"
    and rate: "4 * fri_padded_degree_bound (clength - 1) \<le> clength * scale"
  defines "q \<equiv> fs_builder_fresh_budget Q"
  shows "wp_event
    (ro_checked_staged_transcript_program_with_first_root_and_query_witnesses (fs_compile_replay A P))
    (\<lambda>out. case out of None \<Rightarrow> False
      | Some ((prefix_with_state, data, query_start, raws, query_states), state) \<Rightarrow>
        fri_mca_trace_builder_bad data state)
    adversary_initial_state \<le>
      real (q * (fri_mca_direct_cap + (2*q+2))) / real size"
proof -
  have wf: "staged_budget_wellformed (fs_replay_budgets Q)"
    by (rule fs_replay_budgets_wellformed)
  have controlled: "staged_adversary_controlled (fs_replay_budgets Q) (fs_compile_replay A P)"
    by (rule fs_compile_replay_controlled[OF bound fixed])
  show ?thesis
    unfolding q_def
    apply (rule checked_builder_bad_relation_bound[
      where R=mca_conditioned_trace_fri_bad_challenge_relation
        and L="fs_builder_fresh_budget Q"])
      apply (erule trace_mca_bad_evidence[OF wf controlled])
      apply assumption
     apply (erule fs_builder_witness_domain[OF fixed bound])
     apply (simp add: fri_mca_trace_builder_bad_def)
    by (rule fs_compiled_trace_relation[OF fixed bound ep fit rate])
qed

lemma fs_compiled_composition_mca_bad:
  assumes fixed: "fs_fixed P" and bound: "fs_query_bound Q P"
    and ep: "clength * scale = 2 ^ N"
    and fit: "Suc (ceil_log (Suc maxDegree)) \<le> N"
    and rate: "4 * fri_padded_degree_bound maxDegree \<le> clength * scale"
  defines "q \<equiv> fs_builder_fresh_budget Q"
  shows "wp_event
    (ro_checked_staged_transcript_program_with_first_root_and_query_witnesses (fs_compile_replay A P))
    (\<lambda>out. case out of None \<Rightarrow> False
      | Some ((prefix_with_state, data, query_start, raws, query_states), state) \<Rightarrow>
        fri_mca_composition_builder_bad data state)
    adversary_initial_state \<le>
      real (q * (fri_mca_direct_cap + (2*q+2))) / real size"
proof -
  have wf: "staged_budget_wellformed (fs_replay_budgets Q)"
    by (rule fs_replay_budgets_wellformed)
  have controlled: "staged_adversary_controlled (fs_replay_budgets Q) (fs_compile_replay A P)"
    by (rule fs_compile_replay_controlled[OF bound fixed])
  show ?thesis
    unfolding q_def
    apply (rule checked_builder_bad_relation_bound[
      where R=mca_conditioned_composition_fri_bad_challenge_relation
        and L="fs_builder_fresh_budget Q"])
      apply (erule composition_mca_bad_evidence[OF wf controlled])
      apply assumption
     apply (erule fs_builder_witness_domain[OF fixed bound])
     apply (simp add: fri_mca_composition_builder_bad_def)
    by (rule fs_compiled_composition_relation[OF fixed bound ep fit rate])
qed

end

end
