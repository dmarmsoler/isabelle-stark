(*  Title:      RO_Honest_Header_Reconstruction.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory RO_Honest_Header_Reconstruction
  imports
  "Stark.Staged_Security_Experiment_Core"
begin

context soundness
begin

definition ro_header_prefix
  :: "'f staged_adversary \<Rightarrow>
    ('f \<times> 'f list \<times> 'f list \<times> 'f \<times> 'f list, 'f protocol_channel) state_monad"
where
  "ro_header_prefix A =
    (trace_root_stage A \<bind> (\<lambda>fr.
     ro_record_staged_message fr \<bind> (\<lambda>_.
     ro_staged_trace_fri_program A 0 (ceil_log clength) [] \<bind> (\<lambda>(rs,bs).
     trace_final_stage A bs \<bind> (\<lambda>final.
     ro_record_staged_message final \<bind> (\<lambda>_.
     ro_staged_alpha_program (length spec) \<bind> (\<lambda>as.
     return (fr,rs,bs,final,as))))))))"

definition ro_after_header
where
  "ro_after_header A data =
    (case data of (fr,rs,bs,ffinal,as) \<Rightarrow>
     degree_stage A as \<bind> (\<lambda>dg.
     ro_record_staged_message dg \<bind> (\<lambda>_.
     assert (ceil_log (to_nat dg+1) \<le> ceil_log (maxDegree+1)) \<bind> (\<lambda>_.
     ro_staged_composition_fri_program A dg 0 (ceil_log (to_nat dg+1)) [] \<bind> (\<lambda>(crs,cbs).
     composition_final_stage A dg cbs \<bind> (\<lambda>cfinal.
     ro_record_staged_message cfinal \<bind> (\<lambda>_.
     ro_checked_staged_query_program A rs crs 0 rounds \<bind> (\<lambda>chunks.
     return \<lparr>staged_trace_root=fr,staged_trace_fri_roots=rs,
       staged_trace_fri_challenges=bs,staged_trace_final=ffinal,
       staged_alphas=as,staged_degree=dg,staged_composition_fri_roots=crs,
       staged_composition_fri_challenges=cbs,staged_composition_final=cfinal,
       staged_query_chunks=chunks\<rparr>))))))))"

lemma ro_checked_program_header_decomposition:
  "ro_checked_staged_transcript_program A = ro_header_prefix A \<bind> ro_after_header A"
  unfolding ro_checked_staged_transcript_program_def ro_header_prefix_def ro_after_header_def
  by (simp add: sm_bind_assoc case_prod_unfold Let_def)

end

end
