(*  Title:      Soundness_FRI_Weighted_Execution_Replay.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_Weighted_Execution_Replay
  imports
  "Stark.Soundness_FRI_RO_Actual_Query_Trace_Composition_Security_Query_Bound" "Stark.Soundness_FRI_Weighted_Adaptive_Families"
begin

context soundness
begin

lemma vc_first_insertion:
 assumes history: "fc_history M es U"
   and absent: "fmlookup M k=None"
   and final: "fmlookup U k=Some z"
 shows "\<exists>pre V post. es=pre@(V,k,z)#post \<and> fc_history M pre V \<and>
   fmlookup V k=None \<and> fc_history (fmupd k z V) post U"
  unfolding fc_history_generic
  by (rule fmap_consistent_history_first_insertion)
    (use history absent final in \<open>simp_all add: fc_history_generic\<close>)

lemma vc_header_last:
 assumes header: "as_header U start data"
 shows "\<exists>pred msg. fmlookup U (TranscriptAbsorb pred msg)=Some start"
proof -
 obtain rest where chain: "ro_absorb_lookup_chain (channel_for_hash_map U)
   (PState adversary_initial_state) (weighted_semantic_header data@rest) start"
   using header unfolding as_header_def by blast
 have nonempty: "weighted_semantic_header data@rest\<noteq>[]"
   by (simp add: weighted_semantic_header_def verifier_header_messages_def)
 obtain xs x where xs: "weighted_semantic_header data@rest=xs@[x]"
   using nonempty by (cases "weighted_semantic_header data@rest" rule: rev_cases) auto
 obtain mid where "fmlookup (HashMap (channel_for_hash_map U)) (TranscriptAbsorb mid x)=Some start"
   using ro_absorb_lookup_chain_snoc[OF chain[unfolded xs]] by blast
 then show ?thesis by (auto simp: channel_for_hash_map_def)
qed

lemma vc_birth_witness:
 assumes history: "fc_history fmempty hist U"
   and nob: "fc_no_bad {} hist"
   and clean: "\<not>hash_map_output_collision (channel_for_hash_map U)"
   and initial: "PState adversary_initial_state\<notin>hash_map_output_values (channel_for_hash_map U)"
   and header: "as_header U start data"
 obtains pre M pred msg post where
   "hist=pre@(M,TranscriptAbsorb pred msg,start)#post"
   "fmlookup M (TranscriptAbsorb pred msg)=None"
   "fc_history M ((M,TranscriptAbsorb pred msg,start)#post) U"
   "fc_no_bad {} ((M,TranscriptAbsorb pred msg,start)#post)"
   "as_header (fmupd (TranscriptAbsorb pred msg) start M) start data"
   "as_birth rT rC j (M,TranscriptAbsorb pred msg,start)=
     Some (as_family rT rC (fmupd (TranscriptAbsorb pred msg) start M) start j)"
proof -
 obtain pred msg where stored: "fmlookup U (TranscriptAbsorb pred msg)=Some start"
   using vc_header_last[OF header] by blast
 obtain pre M post where split: "hist=pre@(M,TranscriptAbsorb pred msg,start)#post"
   and fresh: "fmlookup M (TranscriptAbsorb pred msg)=None"
   and tail: "fc_history (fmupd (TranscriptAbsorb pred msg) start M) post U"
   using vc_first_insertion[OF history _ stored] by auto
 have history': "fc_history M ((M,TranscriptAbsorb pred msg,start)#post) U"
   using fresh tail by simp
 have nob': "fc_no_bad {} ((M,TranscriptAbsorb pred msg,start)#post)"
   using nob by (simp add: split fc_no_bad_def)
 note birth=as_birth_from_final_header[OF history' nob' fresh clean initial header]
 show ?thesis by (rule that[OF split fresh history' nob' birth])
qed

end

context soundness
begin

lemma vr_ntimes_extends:
 assumes out: "Some (results,t)\<in>set_pmf
   ((ntimes (ro_verifier_query_round_program rt ffs fv alphas cfs cv) n) s)"
 shows "s\<le>t"
 using out
proof (induction n arbitrary: s results)
 case 0
 then show ?case by (simp add: hash_ext_refl)
next
 case (Suc n)
 obtain mid rest where first: "Some ((),mid)\<in>set_pmf
    ((ro_verifier_query_round_program rt ffs fv alphas cfs cv) s)"
   and tail: "Some (rest,t)\<in>set_pmf
    ((ntimes (ro_verifier_query_round_program rt ffs fv alphas cfs cv) n) mid)"
   using Suc.prems by (auto elim!: set_pmf_bindE)
 have first_ext: "s\<le>mid"
   using ro_verifier_query_round_program_outcome_extends_counter[OF first] by simp
 show ?case by (rule hash_ext_trans[OF first_ext Suc.IH[OF tail]])
qed

definition vr_clean_semantic_event where
 "vr_clean_semantic_event rT rC out \<longleftrightarrow>
  (case out of None\<Rightarrow>False |
   Some (((((prefix,prefix_state),data,query_start,raws,query_states),attacker_state),results),u)\<Rightarrow>
    \<not>hash_map_output_collision u \<and>
    PState adversary_initial_state\<notin>hash_map_output_values u \<and>
    \<not>hash_map_new_output_hit
      (first_trace_fri_root_prefix_merkle_targets prefix prefix_state) prefix_state u \<and>
    \<not>hash_map_new_output_hit
      (ro_actual_query_composition_prefix_targets data query_start) query_start u \<and>
    map (\<lambda>raw. index (to_nat raw)) raws\<in>
      ro_mca_decoded_semantic_query_lists rT rC prefix prefix_state data query_start)"

lemma vr_head_data_lists:
 "ro_mca_decoded_semantic_query_lists rT rC prefix prefix_state (ro_query_head_data data) query_start=
  ro_mca_decoded_semantic_query_lists rT rC prefix prefix_state data query_start"
proof -
 have candidate: "ro_actual_query_composition_candidate (ro_query_head_data data) query_start=
     ro_actual_query_composition_candidate data query_start"
   by (simp add: ro_query_head_data_def ro_actual_query_composition_candidate_def)
 have degree: "to_nat (staged_degree (ro_query_head_data data))=to_nat (staged_degree data)"
   by (simp add: ro_query_head_data_def)
 have alphas: "staged_alphas (ro_query_head_data data)=staged_alphas data"
   by (simp add: ro_query_head_data_def)
 have indices: "ro_actual_query_trace_composition_accepted_indices prefix prefix_state (ro_query_head_data data) query_start=
     ro_actual_query_trace_composition_accepted_indices prefix prefix_state data query_start"
   by (simp add: ro_actual_query_trace_composition_accepted_indices_def
      ro_query_head_data_def ro_actual_query_composition_candidate_def)
 show ?thesis unfolding ro_mca_decoded_semantic_query_lists_def ro_mca_decoded_semantic_query_indices_def
   by (simp only: candidate degree alphas indices)
qed

lemma vr_original_event_guarded_iff:
 "vr_clean_semantic_event rT rC
    (Some (((((prefix,prefix_state),data,query_start,raws,query_states),attacker_state),results),u)) \<longleftrightarrow>
  \<not>hash_map_output_collision u \<and>
  PState adversary_initial_state\<notin>hash_map_output_values u \<and>
  \<not>hash_map_new_output_hit
    (first_trace_fri_root_prefix_merkle_targets prefix prefix_state) prefix_state u \<and>
  \<not>hash_map_new_output_hit
    (ro_actual_query_composition_prefix_targets data query_start) query_start u \<and>
  ro_absorb_checked_staged_security_query_head_dependent_actual_query_index_list_hit
    (ro_mca_decoded_semantic_query_lists rT rC)
    (Some (((((prefix,prefix_state),data,query_start,raws,query_states),attacker_state),results),u))"
 unfolding vr_clean_semantic_event_def
   ro_absorb_checked_staged_security_query_head_dependent_actual_query_index_list_hit_def
   ro_query_head_dependent_actual_query_index_list_hit_def
 by (simp only: option.simps prod.case vr_head_data_lists)

end

end
