(*  Title:      Stark_Soundness_Composition.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Stark_Soundness_Composition
imports "Stark.Soundness_FRI_Weighted_Residual_Union"
  "Stark.Soundness_FRI_Correlated_Agreement_Parameter_Bound"
begin

text \<open>Concrete composition connects supported execution and prefix evidence to
the independent Merkle/FRI interfaces and native probability transport. Oracle
target events retain their original chronology; every charged event is explicit.\<close>

context soundness
begin

lemma stark_execution_extension:
 assumes wf: "staged_budget_wellformed budgets"
   and controlled: "staged_adversary_controlled budgets A"
   and nonempty: "0<ceil_log clength"
   and supported: "Some(((((prefix,prefix_state),data,query_start,raws,query_states),attacker_state),results),u)
     \<in>set_pmf ((ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses A)
       adversary_initial_state)"
 shows "attacker_state\<le>u"
proof (rule ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses_outcomeE[OF supported])
 assume builder: "Some (((prefix,prefix_state),data,query_start,raws,query_states),attacker_state)
     \<in>set_pmf ((ro_checked_staged_transcript_program_with_first_root_and_query_witnesses A)
       adversary_initial_state)"
   and verifier: "Some(results,u)\<in>set_pmf (ro_verify_monad
     (verifier_state_from_adversary attacker_state (staged_proof_transcript data)))"
 show ?thesis by (rule cee_builder_final_extension(1)[OF wf controlled nonempty builder verifier])
qed

lemma stark_initial_target_preserved:
 assumes ext: "attacker_state\<le>u"
   and hit: "ro_absorb_checked_staged_security_builder_initial_target_hit
     (Some(((((prefix,prefix_state),data,query_start,raws,query_states),attacker_state),results),u))"
 shows "hash_new_output_hit_event {PState adversary_initial_state} adversary_initial_state
     (Some(((((prefix,prefix_state),data,query_start,raws,query_states),attacker_state),results),u))"
proof -
 obtain k where lookup: "fmlookup (HashMap attacker_state) k=Some(PState adversary_initial_state)"
   using hit unfolding ro_absorb_checked_staged_security_builder_initial_target_hit_def
     ro_absorb_checked_staged_security_builder_head_event_def hash_new_output_hit_event_def
     hash_map_new_output_hit_def by auto
 have final: "fmlookup (HashMap u) k=Some(PState adversary_initial_state)"
   by (rule hash_extension_lookup[OF lookup ext])
 show ?thesis using final unfolding hash_new_output_hit_event_def hash_map_new_output_hit_def
   adversary_initial_state_def by auto
qed

lemma stark_fri_residual_or_bad:
 assumes ext: "attacker_state\<le>u"
   and hit: "ro_absorb_checked_staged_security_query_head_dependent_actual_query_index_list_hit
     (fri_mca_combined_query_lists N rT rC)
     (Some(((((prefix,prefix_state),data,query_start,raws,query_states),attacker_state),results),u))"
 shows "final_hash_collision_event
     (Some(((((prefix,prefix_state),data,query_start,raws,query_states),attacker_state),results),u)) \<or>
   hash_new_output_hit_event {PState adversary_initial_state} adversary_initial_state
     (Some(((((prefix,prefix_state),data,query_start,raws,query_states),attacker_state),results),u)) \<or>
   ro_absorb_checked_staged_security_clean_builder_merkle_target_hit
     (Some(((((prefix,prefix_state),data,query_start,raws,query_states),attacker_state),results),u)) \<or>
   ro_absorb_checked_staged_security_query_phase_builder_merkle_target_hit
     (Some(((((prefix,prefix_state),data,query_start,raws,query_states),attacker_state),results),u)) \<or>
   cre_event N rT rC
     (Some(((((prefix,prefix_state),data,query_start,raws,query_states),attacker_state),results),u))"
proof -
 have collision: "hash_map_output_collision attacker_state \<Longrightarrow> hash_map_output_collision u"
   by (rule hash_map_output_collision_mono[OF _ ext])
 have targets: "fri_checked_builder_merkle_targets (ro_query_head_data data) query_start =
     fri_checked_builder_merkle_targets data query_start"
   by (simp add: ro_query_head_data_def fri_checked_builder_merkle_targets_def)
 show ?thesis using hit collision cita_initial_guard_exact[of _ u]
   unfolding cre_original_guarded_iff
     ro_absorb_checked_staged_security_query_head_dependent_actual_query_index_list_hit_def
     ro_absorb_checked_staged_security_clean_builder_merkle_target_hit_def
     ro_absorb_checked_staged_security_query_phase_builder_merkle_target_hit_def
     ro_absorb_checked_staged_security_builder_head_event_def
     ro_query_head_dependent_fri_builder_merkle_target_hit_def
     final_hash_collision_event_def
   by (force simp: targets)
qed

lemma stark_acceptance_components:
 assumes wf: "staged_budget_wellformed budgets"
   and controlled: "staged_adversary_controlled budgets A"
   and nonempty: "0<ceil_log clength" and ep: "clength*scale=2^N"
   and tf: "Suc (ceil_log clength)\<le>N" and cf: "Suc (ceil_log (Suc maxDegree))\<le>N"
   and acc: "accepted out"
   and support: "out\<in>set_pmf ((ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses A)
       adversary_initial_state)"
 shows "final_hash_collision_event out \<or>
  jre_event N rT rC out \<or>
  ro_absorb_checked_staged_security_with_first_root_prefix_merkle_target_hit out \<or>
  ro_absorb_checked_staged_security_with_first_root_clean_composition_prefix_target_hit out \<or>
  ro_absorb_checked_staged_security_clean_builder_merkle_target_hit out \<or>
  hash_new_output_hit_event {PState adversary_initial_state} adversary_initial_state out \<or>
  ro_mca_security_bad True out \<or> ro_mca_security_bad False out \<or>
  ro_absorb_checked_staged_security_query_phase_builder_merkle_target_hit out \<or>
  ro_absorb_checked_staged_security_robust_decoded_all_queries_consistent out"
proof -
 obtain prefix prefix_state data query_start raws query_states attacker_state results u where
   out: "out=Some(((((prefix,prefix_state),data,query_start,raws,query_states),attacker_state),results),u)"
   using acc unfolding accepted_def by (cases out) (auto split: prod.splits)
 have ext: "attacker_state\<le>u"
   by (rule stark_execution_extension[OF wf controlled nonempty]) (use support out in simp)
 have old: "ro_mca_obstruction_union N rT rC out"
   by (rule ro_mca_acceptance_classification[OF wf controlled nonempty ep tf cf acc support])
 show ?thesis using old cita_semantic_guard_split[where rT=rT and rC=rC and out=out]
   stark_initial_target_preserved[OF ext, where prefix=prefix and prefix_state=prefix_state and data=data
     and query_start=query_start and raws=raws and query_states=query_states and results=results]
   stark_fri_residual_or_bad[OF ext, where prefix=prefix and prefix_state=prefix_state and data=data
     and query_start=query_start and raws=raws and query_states=query_states and results=results
     and N=N and rT=rT and rC=rC]
   unfolding ro_mca_obstruction_union_def jre_event_def out by blast
qed

lemma stark_component_bound:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
    and nonempty: "0<ceil_log clength" and eval_power: "clength*scale=2^N"
    and trace_fit: "Suc(ceil_log clength)\<le>N"
    and composition_fit: "Suc(ceil_log(Suc maxDegree))\<le>N"
    and collision: "wp_event (ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses A) final_hash_collision_event adversary_initial_state \<le> c_collision"
    and trace_target: "wp_event (ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses A)
      ro_absorb_checked_staged_security_with_first_root_prefix_merkle_target_hit adversary_initial_state \<le> c_trace"
    and composition_target: "wp_event (ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses A)
      ro_absorb_checked_staged_security_with_first_root_clean_composition_prefix_target_hit adversary_initial_state \<le> c_composition"
    and builder: "wp_event (ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses A)
      ro_absorb_checked_staged_security_clean_builder_merkle_target_hit adversary_initial_state \<le> c_builder"
    and trace_challenge: "wp_event (ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses A) (ro_mca_security_bad True) adversary_initial_state \<le> c_trace_challenge"
    and composition_challenge: "wp_event (ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses A) (ro_mca_security_bad False) adversary_initial_state \<le> c_composition_challenge"
    and query_phase: "wp_event (ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses A)
      ro_absorb_checked_staged_security_query_phase_builder_merkle_target_hit adversary_initial_state \<le> c_query"
    and alpha: "wp_event (ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses A)
      ro_absorb_checked_staged_security_robust_decoded_all_queries_consistent adversary_initial_state \<le> c_alpha"
    and initial: "wp_event (ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses A)
      (hash_new_output_hit_event {PState adversary_initial_state} adversary_initial_state) adversary_initial_state \<le> c_initial"
    and residual: "wp_event (ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses A) (jre_event N rT rC) adversary_initial_state \<le> c_residual"
  shows "wp_event (ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses A) accepted adversary_initial_state \<le>
    c_collision+c_trace+c_composition+c_builder+c_trace_challenge+
    c_composition_challenge+c_query+c_alpha+c_initial+c_residual"
proof -
 let ?M="ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses
   A"
 let ?ledger="[(final_hash_collision_event,c_collision),
   (ro_absorb_checked_staged_security_with_first_root_prefix_merkle_target_hit,c_trace),
   (ro_absorb_checked_staged_security_with_first_root_clean_composition_prefix_target_hit,c_composition),
   (ro_absorb_checked_staged_security_clean_builder_merkle_target_hit,c_builder),
   (ro_mca_security_bad True,c_trace_challenge),(ro_mca_security_bad False,c_composition_challenge),
   (ro_absorb_checked_staged_security_query_phase_builder_merkle_target_hit,c_query),
   (ro_absorb_checked_staged_security_robust_decoded_all_queries_consistent,c_alpha),
   (hash_new_output_hit_event {PState adversary_initial_state} adversary_initial_state,c_initial),
   (jre_event N rT rC,c_residual)]"
 have cover: "\<exists>(E,c)\<in>set ?ledger. E out"
   if support: "out\<in>set_pmf(?M adversary_initial_state)" and acc: "accepted out" for out
   using stark_acceptance_components[OF wf controlled nonempty eval_power
     trace_fit composition_fit acc support]
   by auto
 note bounded = Replay_Reduction.experiment_ledger_bound[where p="?M adversary_initial_state"
       and A=accepted and ledger="?ledger", OF cover]
 show ?thesis
   using bounded collision trace_target composition_target builder trace_challenge
     composition_challenge query_phase alpha initial residual
   by (auto simp: wp_event_def add.assoc)
qed

end

end
