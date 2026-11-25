(*  Title:      Soundness_FRI_Weighted_Semantic_Endpoint.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_Weighted_Semantic_Endpoint
  imports
  "Stark.Soundness_FRI_Weighted_Verifier_Replay" "Stark.Soundness_FRI_Weighted_Semantic_Portfolio"
begin

context soundness
begin

lemma lpq_ntimes_path:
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
    and members: "\<forall>raw\<in>set raws. index(to_nat raw)\<in>weighted_semantic_indices rT rC U data"
    and lookups: "\<And>k v. k<n \<Longrightarrow>
      ro_absorb_lookup_chain (channel_for_hash_map U) (PState s) (List.concat(take k chunks)) v \<Longrightarrow>
      fmlookup U (QueryIndexChallenge (PQueryCounter s+k) v)=Some(raws!k)"
  shows "lps_semantic_path rT rC rt ffs cfs U n (PQueryCounter s) (PState s)"
proof (rule lpq_ntimes_path_rule[OF power lenf lenc clean out ext len shapes tr header members lookups])
  show "\<And>i v. lps_semantic_path rT rC rt ffs cfs U 0 i v" by simp
next
  fix n i v raw w
  assume header: "as_header U v data"
    and member: "index(to_nat raw)\<in>weighted_semantic_indices rT rC U data"
    and sample: "lpa_samples U (i,v)=Some raw"
    and edge: "lpa_route rt ffs cfs U (i,v) raw=Some w"
    and tail: "lps_semantic_path rT rC rt ffs cfs U n (Suc i) w"
  have ready: "weighted_semantic_ready rT rC U v (weighted_semantic_indices rT rC U data)"
    by (rule lps_header_ready[OF header])
  have hit: "weighted_semantic_hit rT rC U v raw"
    using ready member unfolding weighted_semantic_hit_def query_index_raw_preimage_def by blast
  show "lps_semantic_path rT rC rt ffs cfs U (Suc n) i v"
    using sample hit edge tail by auto
qed

end

context soundness
begin

lemma lpr_initial_decoded_path:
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
   and members: "\<forall>raw\<in>set raws. index(to_nat raw)\<in>weighted_semantic_indices rT rC (HashMap final_state) data"
 shows "lpu_event rT rC rounds 0 (Some (result,final_state))"
proof (cases rule: lpr_witnessed_verifier_replayE[OF wf controlled nonempty builder_out verifier_out
    clean initial positive lenf lenc, case_names replay])
  case (replay f_fl fl verifier_query_state verifier_fr f_final alphas final)
  have path: "lps_semantic_path rT rC verifier_fr f_fl fl (HashMap final_state)
      rounds (PQueryCounter verifier_query_state) (PState verifier_query_state)"
    by (rule lpq_ntimes_path[where N=N and raws=raws and chunks="staged_query_chunks data"
      and rest="[]" and data=data]) (use replay power members in auto)
  show ?thesis using replay path unfolding lpu_event_def by auto
qed

end

context soundness
begin

lemma lpr_original_semantic_list_path:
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

   and no_trace: "\<not>hash_map_new_output_hit
     (first_trace_fri_root_prefix_merkle_targets prefix prefix_state) prefix_state final_state"
   and no_comp: "\<not>hash_map_new_output_hit
     (ro_actual_query_composition_prefix_targets data query_start) query_start final_state"
   and list_hit: "map (\<lambda>raw. index (to_nat raw)) raws\<in>
     ro_mca_decoded_semantic_query_lists rT rC prefix prefix_state data query_start"
 shows "lpu_event rT rC rounds 0 (Some (result,final_state))"
proof -
 have original_out: "Some (data,attacker_state)\<in>set_pmf
     ((ro_checked_staged_transcript_program A) adversary_initial_state)"
   by (rule ro_checked_staged_transcript_program_with_first_root_projection_outcome_all_rounds[OF builder_out])
 have transfer: "attacker_state\<le>verifier_state_from_adversary attacker_state (staged_proof_transcript data)"
   by (rule hash_extends_verifier_state_from_adversary_right) (rule hash_ext_refl)
 have replay: "verifier_state_from_adversary attacker_state (staged_proof_transcript data)\<le>final_state"
   using ro_checked_staged_transcript_program_ro_verify_monad_sync[OF wf controlled original_out verifier_out] by blast
 have af: "attacker_state\<le>final_state" by (rule hash_ext_trans[OF transfer replay])
 have ac: "\<not>hash_map_output_collision attacker_state"
   using hash_map_output_collision_mono[OF _ af] clean by blast
 have pa: "prefix_state\<le>attacker_state"
   using ro_checked_staged_transcript_program_with_first_root_good_fields[OF wf controlled nonempty builder_out] by blast
 have qa: "query_start\<le>attacker_state"
   using ro_checked_staged_transcript_program_with_first_root_and_query_witnesses_outcome[OF wf controlled builder_out] by blast
 have j0: "0<rounds" using positive by simp
 have pref: "prefix=(staged_trace_root data,[],hd (staged_trace_fri_roots data))"
   using ro_checked_staged_transcript_program_with_first_root_header_query_prefix_chain[
     OF wf controlled nonempty builder_out ac j0] by blast
 note facts=af ac pa qa pref
 have su: "prefix_state\<le>final_state" by (rule hash_ext_trans[OF facts(3) facts(1)])
 have qu: "query_start\<le>final_state" by (rule hash_ext_trans[OF facts(4) facts(1)])
 have prefix_clean: "\<not>hash_map_output_collision prefix_state"
   using hash_map_output_collision_mono[OF _ su] clean by blast
 have transport: "ro_mca_decoded_semantic_query_indices rT rC prefix prefix_state data query_start=
     weighted_semantic_indices rT rC (HashMap final_state) data"
   by (rule weighted_semantic_transport[OF facts(5) su qu prefix_clean no_trace no_comp])
 have len: "length raws=rounds" and members:
   "\<forall>raw\<in>set raws. index (to_nat raw)\<in>ro_mca_decoded_semantic_query_indices rT rC prefix prefix_state data query_start"
   using list_hit unfolding ro_mca_decoded_semantic_query_lists_def fri_conditioned_query_lists_def by auto
  have final_members: "\<forall>raw\<in>set raws. index(to_nat raw)\<in>weighted_semantic_indices rT rC (HashMap final_state) data"
    using members transport by simp
  show ?thesis
    by (rule lpr_initial_decoded_path[OF wf controlled nonempty builder_out verifier_out clean initial
      positive power lenf lenc final_members])
qed

lemma lpr_clean_semantic_on_support:
 assumes wf: "staged_budget_wellformed budgets"
   and controlled: "staged_adversary_controlled budgets A"
   and nonempty: "0<ceil_log clength"
   and positive: "0<rounds"
   and power: "clength*scale=2^N"
   and lenf: "ceil_log clength\<le>N" and lenc: "ceil_log (maxDegree+1)\<le>N"
   and supported: "out\<in>set_pmf ((ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses A)
       adversary_initial_state)"
   and event: "vr_clean_semantic_event rT rC out"
 shows "lpu_event rT rC rounds 0 out"
proof -
 obtain prefix prefix_state data query_start raws query_states attacker_state results u where
   out: "out=Some (((((prefix,prefix_state),data,query_start,raws,query_states),attacker_state),results),u)"
   and clean: "\<not>hash_map_output_collision u"
   and initial: "PState adversary_initial_state\<notin>hash_map_output_values u"
   and no_trace: "\<not>hash_map_new_output_hit
      (first_trace_fri_root_prefix_merkle_targets prefix prefix_state) prefix_state u"
   and no_comp: "\<not>hash_map_new_output_hit
      (ro_actual_query_composition_prefix_targets data query_start) query_start u"
   and hit: "map (\<lambda>raw. index (to_nat raw)) raws\<in>
      ro_mca_decoded_semantic_query_lists rT rC prefix prefix_state data query_start"
   using event unfolding vr_clean_semantic_event_def by (auto split: option.splits prod.splits)
 have support': "Some (((((prefix,prefix_state),data,query_start,raws,query_states),attacker_state),results),u)
   \<in>set_pmf ((ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses A)
       adversary_initial_state)" using supported out by simp
 have pair: "lpu_event rT rC rounds 0
     (Some (((((prefix,prefix_state),data,query_start,raws,query_states),attacker_state),results),u))"
 proof (rule ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses_outcomeE[OF support'])
  assume builder: "Some (((prefix,prefix_state),data,query_start,raws,query_states),attacker_state)
     \<in>set_pmf ((ro_checked_staged_transcript_program_with_first_root_and_query_witnesses A)
       adversary_initial_state)"
   and verifier: "Some (results,u)\<in>set_pmf (ro_verify_monad
     (verifier_state_from_adversary attacker_state (staged_proof_transcript data)))"
  show ?thesis
    by (rule lpr_original_semantic_list_path[OF wf controlled nonempty builder verifier clean initial positive power
        lenf lenc no_trace no_comp hit])
 qed
 show ?thesis using pair out by simp
qed

end

end
