(*  Title:      Soundness_FRI_Weighted_FRI_Endpoint.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_Weighted_FRI_Endpoint
  imports
  "Stark.Soundness_FRI_Weighted_Verifier_Replay" "Stark.Soundness_FRI_Weighted_Challenge_Portfolio"
begin

context soundness
begin

lemma cqr_ntimes_path:
  fixes s t :: "'f protocol_channel"
  assumes power: "clength*scale=2^N"
    and lenf: "length ffs\<le>N" and lenc: "length cfs\<le>N"
    and clean: "\<not>hash_map_output_collision (channel_for_hash_map U)"
    and out: "Some(results,t)\<in>set_pmf
      ((ntimes (ro_verifier_query_round_program rt ffs fv alphas cfs cv) n) s)"
    and ext: "t\<le>channel_for_hash_map U"
    and len: "length raws=n" "length chunks=n"
    and shapes: "\<forall>k<n. verifier_query_round_chunk (index(to_nat(raws!k))) (map snd ffs) (map snd cfs) (chunks!k)"
    and tr: "PTranscript s=List.concat chunks@rest"
    and header: "as_header U (PState s) data"
    and members: "\<forall>raw\<in>set raws. raw\<in>S"
    and lookups: "\<And>k v. k<n \<Longrightarrow>
      ro_absorb_lookup_chain (channel_for_hash_map U) (PState s) (List.concat(take k chunks)) v \<Longrightarrow>
      fmlookup U (QueryIndexChallenge (PQueryCounter s+k) v)=Some(raws!k)"
  shows "lpw_accept S (lpa_route rt ffs cfs U) (lpa_samples U) n (PQueryCounter s) (PState s)"
  by (rule lpq_ntimes_path_rule[OF power lenf lenc clean out ext len shapes tr header members lookups]) auto

end

context soundness
begin

lemma cir_initial_path:
 fixes final_state :: "'f protocol_channel"
 assumes wf: "staged_budget_wellformed budgets"
   and controlled: "staged_adversary_controlled budgets A"
   and nonempty: "0<ceil_log clength"
   and builder_out: "Some (((prefix,prefix_state),data,query_start,raws,query_states),attacker_state)
     \<in>set_pmf ((ro_checked_staged_transcript_program_with_first_root_and_query_witnesses A)
       adversary_initial_state)"
   and verifier_out: "Some (results,final_state)\<in>set_pmf (ro_verify_monad
     (verifier_state_from_adversary attacker_state (staged_proof_transcript data)))"
   and clean: "\<not>hash_map_output_collision final_state"
   and initial: "PState adversary_initial_state\<notin>hash_map_output_values final_state"
   and positive: "0<rounds"
    and power: "clength*scale=2^N"
   and lenf: "ceil_log clength\<le>N" and lenc: "ceil_log (maxDegree+1)\<le>N"
   and members: "\<forall>raw\<in>set raws. raw\<in>S"
 shows "\<exists>start. as_header (HashMap final_state) start data \<and>
   lpw_accept S
     (lpa_route (staged_trace_root data)
       (map (\<lambda>root.((0::'f),root)) (staged_trace_fri_roots data))
       (map (\<lambda>root.((0::'f),root)) (staged_composition_fri_roots data)) (HashMap final_state))
     (lpa_samples (HashMap final_state)) rounds 0 start"
proof (cases rule: lpr_witnessed_verifier_replayE[OF wf controlled nonempty builder_out verifier_out
    clean initial positive lenf lenc, case_names replay])
  case (replay f_fl fl verifier_query_state verifier_fr f_final alphas final)
  have path: "lpw_accept S (lpa_route verifier_fr f_fl fl (HashMap final_state)) (lpa_samples (HashMap final_state))
      rounds (PQueryCounter verifier_query_state) (PState verifier_query_state)"
    by (rule cqr_ntimes_path[where N=N and raws=raws and chunks="staged_query_chunks data"
      and rest="[]" and data=data]) (use replay power members in auto)
  have verifier_fr_eq: "verifier_fr=staged_trace_root data"
    and trace_roots_eq: "map snd f_fl=staged_trace_fri_roots data"
    and composition_roots_eq: "map snd fl=staged_composition_fri_roots data"
    and header: "as_header (HashMap final_state) (PState verifier_query_state) data"
    and verifier_counter: "PQueryCounter verifier_query_state=0"
    using replay by blast+
  have roots: "map snd f_fl=map snd (map (\<lambda>root.((0::'f),root)) (staged_trace_fri_roots data))"
      "map snd fl=map snd (map (\<lambda>root.((0::'f),root)) (staged_composition_fri_roots data))"
    using trace_roots_eq composition_roots_eq by (simp_all add: comp_def)
  have route: "lpa_route verifier_fr f_fl fl (HashMap final_state)=
    lpa_route (staged_trace_root data)
      (map (\<lambda>root.((0::'f),root)) (staged_trace_fri_roots data))
      (map (\<lambda>root.((0::'f),root)) (staged_composition_fri_roots data)) (HashMap final_state)"
    unfolding verifier_fr_eq by (rule lps_routes_roots_cong[OF roots])
  show ?thesis
    apply (rule exI[of _ "PState verifier_query_state"], intro conjI header)
    using path by (simp only: route verifier_counter)
qed

end

context soundness
begin

lemma cee_builder_evidence:
 fixes u :: "'f protocol_channel"
 assumes wf: "staged_budget_wellformed budgets"
   and controlled: "staged_adversary_controlled budgets A"
   and outcome: "Some(data,t)\<in>set_pmf((ro_checked_staged_transcript_program A) adversary_initial_state)"
   and ext: "t\<le>u"
 shows "cvr_evidence (HashMap u) data"
proof -
  note trace=ro_checked_staged_transcript_trace_challenge_evidence[OF wf controlled outcome]
  note composition=ro_checked_staged_transcript_composition_challenge_evidence[OF wf controlled outcome]
  have maps: "channel_for_hash_map (HashMap t)\<le>channel_for_hash_map (HashMap u)"
    using ext by (simp add: less_eq_hash_ext_def channel_for_hash_map_def)
  have chain: "ro_absorb_lookup_chain (channel_for_hash_map (HashMap u))
      (PState adversary_initial_state) xs v"
    if old: "ro_absorb_lookup_chain (channel_for_hash_map (HashMap t))
      (PState adversary_initial_state) xs v" for xs v
    by (rule ro_absorb_lookup_chain_mono[OF old maps])
  have lookup: "fmlookup (HashMap u) k=Some z" if old: "fmlookup (HashMap t) k=Some z" for k z
    by (rule hash_extension_lookup[OF old ext])
  show ?thesis using trace composition chain lookup
    unfolding cvr_evidence_def ro_conditioned_trace_challenge_evidence_def
      ro_conditioned_composition_challenge_evidence_def
    by blast
qed

lemma cee_builder_final_extension:
 fixes u :: "'f protocol_channel"
 assumes wf: "staged_budget_wellformed budgets"
   and controlled: "staged_adversary_controlled budgets A"
   and nonempty: "0<ceil_log clength"
   and builder: "Some (((prefix,prefix_state),data,query_start,raws,query_states),attacker_state)
     \<in>set_pmf ((ro_checked_staged_transcript_program_with_first_root_and_query_witnesses A)
       adversary_initial_state)"
   and verifier: "Some (results,u)\<in>set_pmf (ro_verify_monad
     (verifier_state_from_adversary attacker_state (staged_proof_transcript data)))"
 shows "attacker_state\<le>u" "cvr_evidence (HashMap u) data"
proof -
 have original: "Some(data,attacker_state)\<in>set_pmf
     ((ro_checked_staged_transcript_program A) adversary_initial_state)"
   by (rule ro_checked_staged_transcript_program_with_first_root_projection_outcome_all_rounds[OF builder])
 have transfer: "attacker_state\<le>verifier_state_from_adversary attacker_state (staged_proof_transcript data)"
   by (rule hash_extends_verifier_state_from_adversary_right) (rule hash_ext_refl)
 have replay: "verifier_state_from_adversary attacker_state (staged_proof_transcript data)\<le>u"
   using ro_checked_staged_transcript_program_ro_verify_monad_sync[OF wf controlled original verifier] by blast
 show ext: "attacker_state\<le>u" by (rule hash_ext_trans[OF transfer replay])
 show "cvr_evidence (HashMap u) data" by (rule cee_builder_evidence[OF wf controlled original ext])
qed

end

context soundness
begin

lemma cre_lists_map:
 "fri_mca_residual_query_lists N r b prefix prefix_state data
     (channel_for_hash_map (HashMap u)) =
  fri_mca_residual_query_lists N r b prefix prefix_state data u"
proof (rule fri_mca_residual_query_lists_stable)
 show "u\<le>channel_for_hash_map (HashMap u)"
   by (simp add: less_eq_hash_ext_def less_eq_fmap_def channel_for_hash_map_def)
 show "\<not>hash_map_new_output_hit (fri_checked_builder_merkle_targets data u)
     u (channel_for_hash_map (HashMap u))"
   by (auto simp: hash_map_new_output_hit_def channel_for_hash_map_def)
qed

lemma cre_branch_path:
 fixes u :: "'f protocol_channel"
 assumes wf: "staged_budget_wellformed budgets"
   and controlled: "staged_adversary_controlled budgets A"
   and nonempty: "0<ceil_log clength"
   and builder: "Some (((prefix,prefix_state),data,query_start,raws,query_states),attacker_state)
     \<in>set_pmf ((ro_checked_staged_transcript_program_with_first_root_and_query_witnesses A)
       adversary_initial_state)"
   and verifier: "Some (results,u)\<in>set_pmf (ro_verify_monad
     (verifier_state_from_adversary attacker_state (staged_proof_transcript data)))"
   and clean: "\<not>hash_map_output_collision u"
   and initial: "PState adversary_initial_state\<notin>hash_map_output_values u"
   and positive: "0<rounds" and power: "clength*scale=2^N"
   and lenf: "ceil_log clength\<le>N" and lenc: "ceil_log(maxDegree+1)\<le>N"
   and no_query: "\<not>hash_map_new_output_hit (fri_checked_builder_merkle_targets data query_start)
      query_start attacker_state"
   and no_builder: "\<not>fri_checked_builder_merkle_target_hit data attacker_state u"
   and hit: "map (\<lambda>raw. index(to_nat raw)) raws\<in>
     fri_mca_residual_query_lists N r b prefix prefix_state data query_start"
 shows "\<exists>start. as_header (HashMap u) start data \<and> cff_accept N r b rounds 0 data (HashMap u) start"
proof -
 have qa: "query_start\<le>attacker_state"
   using ro_checked_staged_transcript_program_with_first_root_and_query_witnesses_outcome[
     OF wf controlled builder] by blast
 have af: "attacker_state\<le>u"
   by (rule cee_builder_final_extension(1)[OF wf controlled nonempty builder verifier])
 have first: "fri_mca_residual_query_lists N r b prefix prefix_state data attacker_state=
     fri_mca_residual_query_lists N r b prefix prefix_state data query_start"
   by (rule fri_mca_residual_query_lists_stable[OF qa no_query])
 have second: "fri_mca_residual_query_lists N r b prefix prefix_state data u=
     fri_mca_residual_query_lists N r b prefix prefix_state data attacker_state"
   by (rule fri_mca_residual_query_lists_stable[OF af]) (use no_builder in \<open>simp add: fri_checked_builder_merkle_target_hit_def\<close>)
 have final_hit: "map (\<lambda>raw. index(to_nat raw)) raws\<in>
     fri_mca_residual_query_lists N r b prefix prefix_state data (channel_for_hash_map (HashMap u))"
   using hit by (simp only: cre_lists_map second first)
 have members: "\<forall>raw\<in>set raws. raw\<in>cff_raw N r b data (HashMap u)"
   using final_hit unfolding cff_raw_def fri_mca_residual_query_lists_def
     fri_conditioned_query_lists_def query_index_raw_preimage_def fri_mca_residual_query_indices_def
   by auto
 show ?thesis unfolding cff_accept_def
   by (rule cir_initial_path[OF wf controlled nonempty builder verifier clean initial positive power lenf lenc members])
qed

definition cre_event where
 "cre_event N rT rC out \<longleftrightarrow>
  (case out of None \<Rightarrow> False |
    Some(((((prefix,prefix_state),data,query_start,raws,query_states),attacker_state),results),u) \<Rightarrow>
      \<not>hash_map_output_collision u \<and>
      PState adversary_initial_state\<notin>hash_map_output_values u \<and>
      \<not>hash_map_new_output_hit (fri_checked_builder_merkle_targets data query_start) query_start attacker_state \<and>
      \<not>fri_checked_builder_merkle_target_hit data attacker_state u \<and>
      map (\<lambda>raw. index(to_nat raw)) raws\<in>
        fri_mca_combined_query_lists N rT rC prefix prefix_state data query_start)"

lemma cre_original_guarded_iff:
 "cre_event N rT rC (Some(((((prefix,prefix_state),data,query_start,raws,query_states),attacker_state),results),u)) =
   (\<not>hash_map_output_collision u \<and>
    PState adversary_initial_state\<notin>hash_map_output_values u \<and>
    \<not>hash_map_new_output_hit (fri_checked_builder_merkle_targets data query_start) query_start attacker_state \<and>
    \<not>fri_checked_builder_merkle_target_hit data attacker_state u \<and>
    ro_query_head_dependent_actual_query_index_list_hit (fri_mca_combined_query_lists N rT rC)
      (Some (((prefix,prefix_state),data,query_start,raws,query_states),attacker_state)))"
 unfolding cre_event_def ro_query_head_dependent_actual_query_index_list_hit_def
   fri_mca_combined_query_lists_def
 by (simp add: fri_mca_residual_query_lists_head)

end

context soundness
begin

lemma cob_on_support:
 assumes wf: "staged_budget_wellformed budgets"
   and controlled: "staged_adversary_controlled budgets A"
   and nonempty: "0<ceil_log clength" and positive: "0<rounds"
   and power: "clength*scale=2^N"
   and lenf: "ceil_log clength\<le>N" and lenc: "ceil_log(maxDegree+1)\<le>N"
   and supported: "out\<in>set_pmf ((ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses A)
       adversary_initial_state)"
   and event: "cre_event N rT rC out"
 shows "cau_event N rT rC rounds 0 out"
proof -
 obtain prefix prefix_state data query_start raws query_states attacker_state results u where
   out: "out=Some (((((prefix,prefix_state),data,query_start,raws,query_states),attacker_state),results),u)"
   and clean: "\<not>hash_map_output_collision u"
   and initial: "PState adversary_initial_state\<notin>hash_map_output_values u"
   and no_query: "\<not>hash_map_new_output_hit (fri_checked_builder_merkle_targets data query_start)
     query_start attacker_state"
   and no_builder: "\<not>fri_checked_builder_merkle_target_hit data attacker_state u"
   and hit: "map (\<lambda>raw. index(to_nat raw)) raws\<in>
     fri_mca_combined_query_lists N rT rC prefix prefix_state data query_start"
   using event unfolding cre_event_def by (auto split: option.splits prod.splits)
 have support': "Some (((((prefix,prefix_state),data,query_start,raws,query_states),attacker_state),results),u)
     \<in>set_pmf ((ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses A)
       adversary_initial_state)" using supported out by simp
 have claim: "cau_event N rT rC rounds 0
     (Some (((((prefix,prefix_state),data,query_start,raws,query_states),attacker_state),results),u))"
 proof (rule ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses_outcomeE[OF support'])
   assume builder: "Some (((prefix,prefix_state),data,query_start,raws,query_states),attacker_state)
     \<in>set_pmf ((ro_checked_staged_transcript_program_with_first_root_and_query_witnesses A)
       adversary_initial_state)"
     and verifier: "Some(results,u)\<in>set_pmf (ro_verify_monad
       (verifier_state_from_adversary attacker_state (staged_proof_transcript data)))"
   have ev: "cvr_evidence (HashMap u) data"
     by (rule cee_builder_final_extension(2)[OF wf controlled nonempty builder verifier])
   have either: "(\<exists>start. as_header (HashMap u) start data \<and> cff_accept N rT True rounds 0 data (HashMap u) start) \<or>
     (\<exists>start. as_header (HashMap u) start data \<and> cff_accept N rC False rounds 0 data (HashMap u) start)"
     using hit cre_branch_path[OF wf controlled nonempty builder verifier clean initial
       positive power lenf lenc no_query no_builder]
     unfolding fri_mca_combined_query_lists_def by blast
   show ?thesis using either ev clean initial
     unfolding cau_event_def
     by (auto simp: hash_map_output_collision_def hash_map_output_values_def channel_for_hash_map_def)
 qed
 show ?thesis using claim out by simp
qed

end

end
