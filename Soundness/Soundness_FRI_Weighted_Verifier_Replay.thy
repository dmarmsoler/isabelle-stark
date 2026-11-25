(*  Title:      Soundness_FRI_Weighted_Verifier_Replay.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_Weighted_Verifier_Replay
  imports
  "Stark.Soundness_FRI_Weighted_Execution_Replay" "Stark.Soundness_FRI_Weighted_Long_Paths" "Stark.Soundness_FRI_First_Root_RO_Actual_Query_Route"
begin

text \<open>Shared supported verifier execution and round-path contracts. Semantic
and FRI endpoints supply their own membership predicates and path interpretations.\<close>

context soundness
begin

lemma lpq_header_step:
  assumes header: "as_header U start data"
    and route: "ro_absorb_lookup_chain (channel_for_hash_map U) start xs v"
  shows "as_header U v data"
proof -
  obtain rest where shape: "weighted_semantic_header_shape data" and active: "staged_trace_fri_roots data\<noteq>[]"
    and chain: "ro_absorb_lookup_chain (channel_for_hash_map U) (PState adversary_initial_state)
      (weighted_semantic_header data@rest) start"
    using header unfolding as_header_def by blast
  have "ro_absorb_lookup_chain (channel_for_hash_map U) (PState adversary_initial_state)
      (weighted_semantic_header data@(rest@xs)) v"
    using ro_absorb_lookup_chain_append[OF chain route] by simp
  then show ?thesis unfolding as_header_def using shape active by blast
qed

lemma lpq_ntimes_path_rule:
  fixes s t :: "'f protocol_channel"
    and P :: "nat \<Rightarrow> nat \<Rightarrow> 'f \<Rightarrow> bool"
    and R :: "'f \<Rightarrow> bool"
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
    and members: "\<forall>raw\<in>set raws. R raw"
    and lookups: "\<And>k v. k<n \<Longrightarrow>
      ro_absorb_lookup_chain (channel_for_hash_map U) (PState s) (List.concat(take k chunks)) v \<Longrightarrow>
      fmlookup U (QueryIndexChallenge (PQueryCounter s+k) v)=Some(raws!k)"
    and zero: "\<And>i v. P 0 i v"
    and step: "\<And>n i v raw w. as_header U v data \<Longrightarrow> R raw \<Longrightarrow>
      lpa_samples U (i,v)=Some raw \<Longrightarrow> lpa_route rt ffs cfs U (i,v) raw=Some w \<Longrightarrow>
      P n (Suc i) w \<Longrightarrow> P (Suc n) i v"
  shows "P n (PQueryCounter s) (PState s)"
  using out len shapes tr header members lookups
proof (induction n arbitrary: s raws chunks results rest)
  case 0 show ?case by (rule zero)
next
  case (Suc n)
  obtain raw rs where raws: "raws=raw#rs" and rlen: "length rs=n"
    using Suc.prems(2) by (cases raws) auto
  obtain chunk cs where chunks: "chunks=chunk#cs" and clen: "length cs=n"
    using Suc.prems(3) by (cases chunks) auto
  obtain mid results' where first: "Some((),mid)\<in>set_pmf
      ((ro_verifier_query_round_program rt ffs fv alphas cfs cv) s)"
    and tail: "Some(results',t)\<in>set_pmf
      ((ntimes (ro_verifier_query_round_program rt ffs fv alphas cfs cv) n) mid)"
    using Suc.prems(1) by (auto elim!: set_pmf_bindE)
  have mt: "mid\<le>t" by (rule vr_ntimes_extends[OF tail])
  have mU: "mid\<le>channel_for_hash_map U" by (rule hash_ext_trans[OF mt ext])
  have headshape: "verifier_query_round_chunk (index(to_nat raw)) (map snd ffs) (map snd cfs) chunk"
    using Suc.prems(4)[rule_format, of 0] by (simp add: raws chunks)
  have trhead: "PTranscript s=chunk@(List.concat cs@rest)" using Suc.prems(5) by (simp add: chunks)
  have aligned: "PTranscript mid=List.concat cs@rest \<and>
      ro_absorb_lookup_chain mid (PState s) chunk (PState mid) \<and> s\<le>mid \<and>
      PQueryCounter mid=Suc(PQueryCounter s)"
    by (rule ro_verifier_query_round_program_aligns_expected_chunk[OF headshape trhead refl refl first])
  have chain: "ro_absorb_lookup_chain (channel_for_hash_map U) (PState s) chunk (PState mid)"
    by (rule ro_absorb_lookup_chain_mono[OF _ mU]) (use aligned in simp)
  have lookup: "fmlookup U (QueryIndexChallenge (PQueryCounter s) (PState s))=Some raw"
    using Suc.prems(8)[of 0 "PState s"] by (simp add: raws)
  obtain actual_raw where stored: "fmlookup (HashMap mid)
      (QueryIndexChallenge (PQueryCounter s) (PState s))=Some actual_raw"
    and fiber: "actual_raw\<in>pair_route_fiber UNIV rt ffs cfs (PState s) mid (PState mid)"
    by (rule pair_route_from_success[OF power lenf lenc first]) blast
  have storedU: "fmlookup U (QueryIndexChallenge (PQueryCounter s) (PState s))=Some actual_raw"
    using hash_extension_lookup[OF stored mU] by (simp add: channel_for_hash_map_def)
  have raw_eq: "actual_raw=raw" using storedU lookup by simp
  have fiberU: "raw\<in>pair_route_fiber UNIV rt ffs cfs (PState s) (channel_for_hash_map U) (PState mid)"
    by (rule subsetD[OF causal_route_mono[OF mU]]) (use fiber in \<open>simp only: raw_eq\<close>)
  have edge: "lpa_route rt ffs cfs U (PQueryCounter s,PState s) raw=Some(PState mid)"
    by (rule lpa_route_someI[OF clean]) (simp add: fiberU)
  have hit: "R raw" using Suc.prems(7) by (simp add: raws)
  have shapes': "\<forall>k<n. verifier_query_round_chunk (index(to_nat(rs!k))) (map snd ffs) (map snd cfs) (cs!k)"
    using Suc.prems(4) by (auto simp: raws chunks dest: spec[where x="Suc _"])
  have header': "as_header U (PState mid) data" by (rule lpq_header_step[OF Suc.prems(6) chain])
  have members': "\<forall>raw\<in>set rs. R raw"
    using Suc.prems(7) by (simp add: raws)
  have lookup': "fmlookup U (QueryIndexChallenge (PQueryCounter mid+k) v)=Some(rs!k)"
    if k: "k<n" and path: "ro_absorb_lookup_chain (channel_for_hash_map U)
      (PState mid) (List.concat(take k cs)) v" for k v
  proof -
    have full: "ro_absorb_lookup_chain (channel_for_hash_map U) (PState s)
        (List.concat(take (Suc k) chunks)) v"
      using ro_absorb_lookup_chain_append[OF chain path] by (simp add: chunks)
    show ?thesis using Suc.prems(8)[OF _ full] k aligned by (simp add: raws)
  qed
  have tailpath: "P n (PQueryCounter mid) (PState mid)"
    by (rule Suc.IH[OF tail rlen clen shapes' _ header' members' lookup']) (use aligned in simp)
  have sample: "lpa_samples U (PQueryCounter s,PState s)=Some raw"
    by (simp only: lpa_samples_def prod.sel lookup)
  have counter: "PQueryCounter mid=Suc(PQueryCounter s)" using aligned by simp
  show ?case by (rule step[OF Suc.prems(6) hit sample edge])
    (use tailpath counter in simp)
qed

lemma lpr_witnessed_verifier_replayE:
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
   and lenf: "ceil_log clength\<le>N" and lenc: "ceil_log (maxDegree+1)\<le>N"
 obtains (replay) f_fl fl verifier_query_state verifier_fr f_final alphas final where
   "verifier_fr = staged_trace_root data"
   and "map snd f_fl = staged_trace_fri_roots data"
   and "map snd fl = staged_composition_fri_roots data"
   and "Some (results,final_state)\<in>set_pmf
      ((ntimes (ro_verifier_query_round_program verifier_fr f_fl f_final alphas fl final) rounds)
        verifier_query_state)"
   and "PTranscript verifier_query_state = List.concat (staged_query_chunks data)"
   and "PQueryCounter verifier_query_state = 0"
   and "length f_fl\<le>N"
   and "length fl\<le>N"
   and "as_header (HashMap final_state) (PState verifier_query_state) data"
   and "length raws=rounds"
   and "length (staged_query_chunks data)=rounds"
   and "\<forall>k<rounds. verifier_query_round_chunk (index(to_nat(raws!k)))
      (map snd f_fl) (map snd fl) (staged_query_chunks data!k)"
   and "final_state\<le>channel_for_hash_map (HashMap final_state)"
   and "\<not>hash_map_output_collision (channel_for_hash_map (HashMap final_state))"
   and "PState adversary_initial_state\<notin>hash_map_output_values
      (channel_for_hash_map (HashMap final_state))"
   and "attacker_state\<le>final_state"
   and "verifier_query_state\<le>final_state"
   and "\<And>k v. k<rounds \<Longrightarrow>
      ro_absorb_lookup_chain (channel_for_hash_map (HashMap final_state)) (PState verifier_query_state)
        (List.concat(take k (staged_query_chunks data))) v \<Longrightarrow>
      fmlookup (HashMap final_state) (QueryIndexChallenge (PQueryCounter verifier_query_state+k) v)=Some(raws!k)"
proof -
  have good_fields:
      "prefix_state \<le> attacker_state \<and> PQueryCounter query_start = 0"
    by (rule
        ro_checked_staged_transcript_program_with_first_root_good_fields[
          OF wf controlled nonempty builder_out])
  have counter_zero: "PQueryCounter query_start = 0"
    by (rule conjunct2[OF good_fields])

  obtain head_data query_chunks f_fl fl verifier_query_state
      verifier_fr f_final alphas final where
    query_out:
      "Some ((raws, query_states, query_chunks), attacker_state) \<in>
        set_pmf
          ((ro_checked_staged_query_program_with_witnesses A
              (staged_trace_fri_roots head_data)
              (staged_composition_fri_roots head_data)
              query_start 0 rounds)
            query_start)"
    and data_eq:
      "data = head_data\<lparr>staged_query_chunks := query_chunks\<rparr>"
    and verifier_fr_eq: "verifier_fr = staged_trace_root data"
    and trace_roots_eq: "map snd f_fl = staged_trace_fri_roots data"
    and composition_roots_eq:
      "map snd fl = staged_composition_fri_roots data"
    and verifier_query_out:
      "Some (results, final_state) \<in>
        set_pmf
          ((ntimes
              (ro_verifier_query_round_program verifier_fr f_fl f_final
                alphas fl final)
              rounds)
            verifier_query_state)"
    and attacker_verifier_ext: "attacker_state \<le> verifier_query_state"
    and verifier_builder_state: "PState verifier_query_state = PState query_start"
    and counter_eq: "PQueryCounter verifier_query_state = PQueryCounter query_start"
    and boundary_transcript:
      "PTranscript verifier_query_state = List.concat query_chunks @ []"
    by (rule ro_absorb_checked_staged_actual_query_boundary_syncE_all_rounds[
          OF wf controlled builder_out verifier_out clean counter_zero])
      (rule that; assumption)

  have original_out:
      "Some (data, attacker_state) \<in>
        set_pmf
          ((ro_checked_staged_transcript_program A)
            adversary_initial_state)"
    by (rule
        ro_checked_staged_transcript_program_with_first_root_projection_outcome_all_rounds[
          OF builder_out])
  note shape = ro_checked_staged_transcript_program_outcome_shape[OF original_out]
  have query_bound:
      "0 + rounds \<le> length (query_opening_budgets budgets)"
    using wf unfolding staged_budget_wellformed_def by simp
  note query_props = ro_checked_staged_query_program_with_witnesses_outcome[
    OF controlled query_bound query_out]
  have boundary_chunk_shapes:
      "\<forall>j < rounds.
        verifier_query_round_chunk
          (map (\<lambda>raw. index (to_nat raw)) raws ! j)
          (staged_trace_fri_roots data)
          (staged_composition_fri_roots data)
          (staged_query_chunks data ! j)"
    using query_props data_eq by simp
  have verifier_transcript:
      "PTranscript verifier_query_state = List.concat (staged_query_chunks data)"
    using boundary_transcript data_eq by simp
  have verifier_counter: "PQueryCounter verifier_query_state = 0"
    using counter_eq counter_zero by simp
  have verifier_ext: "verifier_query_state \<le> final_state"
    by (rule vr_ntimes_extends[OF verifier_query_out])
  have attacker_final_ext: "attacker_state \<le> final_state"
    by (rule hash_ext_trans[OF attacker_verifier_ext verifier_ext])

  have j0: "0<rounds" by (rule positive)
  have clean_sent: "\<not>hash_map_output_collision attacker_state"
    using hash_map_output_collision_mono[OF _ attacker_final_ext] clean by blast
  note chain0=ro_checked_staged_transcript_program_with_first_root_header_query_prefix_chain[
    OF wf controlled nonempty builder_out clean_sent j0]
  have header_sent: "ro_absorb_lookup_chain attacker_state (PState adversary_initial_state)
      (weighted_semantic_header data) (PState query_start)"
    using chain0 by (simp add: weighted_semantic_header_def)
  have header_final: "ro_absorb_lookup_chain final_state (PState adversary_initial_state)
      (weighted_semantic_header data) (PState query_start)"
    by (rule ro_absorb_lookup_chain_mono[OF header_sent attacker_final_ext])
  have header_map: "ro_absorb_lookup_chain (channel_for_hash_map (HashMap final_state))
      (PState adversary_initial_state) (weighted_semantic_header data) (PState verifier_query_state)"
  proof -
    have maps: "HashMap (channel_for_hash_map (HashMap final_state))=HashMap final_state"
      by (simp add: channel_for_hash_map_def)
    show ?thesis
      using header_final by (simp only: ro_absorb_lookup_chain_cong_hash_map[OF maps] verifier_builder_state)
  qed
  have header: "as_header (HashMap final_state) (PState verifier_query_state) data"
    unfolding as_header_def
    using shape nonempty header_map
    by (auto simp: weighted_semantic_header_shape_def intro!: exI[of _ "[]"])
  have lenff: "length f_fl\<le>N" using trace_roots_eq shape lenf by (metis length_map)
  have lenfl: "length fl\<le>N" using composition_roots_eq shape lenc by (metis length_map order_trans)
  have mapclean: "\<not>hash_map_output_collision (channel_for_hash_map (HashMap final_state))"
    using clean by (simp add: hash_map_output_collision_def channel_for_hash_map_def)
  have mapinitial: "PState adversary_initial_state\<notin>hash_map_output_values
      (channel_for_hash_map (HashMap final_state))"
    using initial by (simp add: hash_map_output_values_def channel_for_hash_map_def)
  have lookups: "fmlookup (HashMap final_state) (QueryIndexChallenge (PQueryCounter verifier_query_state+k) v)=
      Some(raws!k)"
    if k: "k<rounds" and chain: "ro_absorb_lookup_chain
      (channel_for_hash_map (HashMap final_state)) (PState verifier_query_state)
      (List.concat(take k (staged_query_chunks data))) v" for k v
  proof -
    note bk=ro_checked_staged_transcript_program_with_first_root_header_query_prefix_chain[
      OF wf controlled nonempty builder_out clean_sent k]
    have bchain: "ro_absorb_lookup_chain attacker_state (PState query_start)
      (List.concat(take k (staged_query_chunks data))) (PState(query_states!k))"
      using bk by blast
    have finalchain: "ro_absorb_lookup_chain final_state (PState query_start)
      (List.concat(take k (staged_query_chunks data))) (PState(query_states!k))"
      by (rule ro_absorb_lookup_chain_mono[OF bchain attacker_final_ext])
    have chain': "ro_absorb_lookup_chain final_state (PState query_start)
      (List.concat(take k (staged_query_chunks data))) v"
    proof -
      have maps: "HashMap(channel_for_hash_map (HashMap final_state))=HashMap final_state"
        by (simp add: channel_for_hash_map_def)
      show ?thesis using chain
        by (simp only: ro_absorb_lookup_chain_cong_hash_map[OF maps] verifier_builder_state)
    qed
    have eq: "v=PState(query_states!k)"
      by (rule ro_absorb_lookup_chain_functional[OF chain' finalchain])
    have stored: "fmlookup (HashMap attacker_state) (QueryIndexChallenge k (PState(query_states!k)))=Some(raws!k)"
      using query_props good_fields k
      apply simp
      by metis
    show ?thesis using hash_extension_lookup[OF stored attacker_final_ext]
      by (simp add: verifier_counter eq)
  qed
  have map_ext: "final_state\<le>channel_for_hash_map (HashMap final_state)"
    by (simp add: less_eq_hash_ext_def less_eq_fmap_def channel_for_hash_map_def)
  show thesis
    by (rule replay[OF verifier_fr_eq trace_roots_eq composition_roots_eq verifier_query_out
      verifier_transcript verifier_counter lenff lenfl header _ _ _ map_ext mapclean mapinitial
      attacker_final_ext verifier_ext lookups])
      (use query_props shape boundary_chunk_shapes trace_roots_eq composition_roots_eq in auto)
qed

end

end
