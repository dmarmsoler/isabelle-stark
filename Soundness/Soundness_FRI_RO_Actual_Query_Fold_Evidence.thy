(*  Title:      Soundness_FRI_RO_Actual_Query_Fold_Evidence.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_RO_Actual_Query_Fold_Evidence
  imports
  "Stark.Soundness_FRI_RO_Actual_Query_Accepted_Evidence"
begin

context soundness
begin

lemma ro_fri_layer_opening_step_outcome_evidence:
  fixes s t :: "'f protocol_channel"
  assumes outcome:
    "Some ((next_idx, next_value, next_len, next_pow), t) \<in>
      set_pmf
        ((ro_fri_layer_opening_step (b, rt) (idx, x, len, pw)) s)"
  obtains xp xp_path xn xn_path chunk where
    "xp = x"
    "next_idx = idx mod (len div 2)"
    "next_len = len div 2"
    "next_pow = pw + pw"
    "fri_layer_step_evidence rt b len idx pw
      (fri_sibling_index len idx) xp xp_path xn xn_path
      next_idx next_value chunk"
    "PTranscript s = chunk @ PTranscript t"
proof -
  obtain xp xp_path xn xn_path folded chunk where
    fields:
      "(next_idx, next_value, next_len, next_pow) =
        (idx mod (len div 2), folded, len div 2, pw + pw)"
    and xp: "xp = x"
    and folded:
      "folded = fri_fold_value b xp xn
        (fri_fold_denominator ((h ^ idx) * shift) pw)"
    and chunk: "fri_layer_opening_chunk len xp xp_path xn xn_path chunk"
    and transcript: "PTranscript s = chunk @ PTranscript t"
    by (rule ro_fri_layer_opening_step_outcome_with_lookup_chain[OF outcome]) blast
  show ?thesis
    by (rule that[of xp xp_path xn xn_path chunk])
      (use fields xp folded chunk transcript in
        \<open>auto intro: fri_layer_step_evidenceI\<close>)
qed

definition ro_fri_fold_recorded_chain_evidence
  :: "('f \<times> 'f) list \<Rightarrow> nat \<Rightarrow> 'f \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow>
      'f list list \<Rightarrow> 'f \<Rightarrow> bool"
where
  "ro_fri_fold_recorded_chain_evidence bfs idx x len pw layer_chunks
      out_value \<longleftrightarrow>
    (\<exists>values.
      length values = Suc (length bfs) \<and>
      values ! 0 = x \<and>
      values ! length bfs = out_value \<and>
      (\<forall>j < length bfs.
        \<exists>xp_path xn xn_path.
          fri_layer_step_evidence
            (snd (bfs ! j))
            (fst (bfs ! j))
            (fri_layer_lengths (length bfs) len ! j)
            (fri_layer_indices (length bfs) idx len ! j)
            (pw * 2 ^ j)
            (fri_sibling_index
              (fri_layer_lengths (length bfs) len ! j)
              (fri_layer_indices (length bfs) idx len ! j))
            (values ! j) xp_path xn xn_path
            ((fri_layer_indices (length bfs) idx len ! j) mod
              ((fri_layer_lengths (length bfs) len ! j) div 2))
            (values ! Suc j)
            (layer_chunks ! j)))"

lemma mfold_ro_fri_layer_opening_steps_recorded_chain_evidence_exists:
  fixes s t :: "'f protocol_channel"
  assumes outcome:
    "Some ((out_idx, out_value, out_len, out_pow), t) \<in>
      set_pmf
        ((mfold (idx, x, len, pw)
            (map ro_fri_layer_opening_step bfs))
          s)"
  shows
    "\<exists>layer_chunks chunk.
      fri_layers_transcript (length bfs) len layer_chunks chunk \<and>
      PTranscript s = chunk @ PTranscript t \<and>
      ro_fri_fold_recorded_chain_evidence bfs idx x len pw layer_chunks
        out_value"
proof -
  obtain path where first: "path 0=((idx,x,len,pw),s)"
    and last: "path (length bfs)=((out_idx,out_value,out_len,out_pow),t)"
    and edges: "\<And>j. j<length bfs \<Longrightarrow>
      Some (path (Suc j))\<in>set_pmf
        ((ro_fri_layer_opening_step (bfs!j) (fst (path j))) (snd (path j)))"
    by (rule supported_mfold_trajectory[OF outcome]) (rule that; assumption)
  let ?I="\<lambda>j. fst (fst (path j))"
  let ?V="\<lambda>j. fst (snd (fst (path j)))"
  let ?L="\<lambda>j. fst (snd (snd (fst (path j))))"
  let ?P="\<lambda>j. snd (snd (snd (fst (path j))))"
  let ?S="\<lambda>j. snd (path j)"
  let ?Q="\<lambda>j chunk. ?I (Suc j)=?I j mod (?L j div 2) \<and> ?L (Suc j)=?L j div 2 \<and>
    ?P (Suc j)=?P j+?P j \<and>
    (\<exists>xp_path xn xn_path. fri_layer_step_evidence (snd (bfs!j)) (fst (bfs!j))
      (?L j) (?I j) (?P j) (fri_sibling_index (?L j) (?I j)) (?V j) xp_path xn xn_path
      (?I (Suc j)) (?V (Suc j)) chunk) \<and>
    PTranscript (?S j)=chunk@PTranscript (?S (Suc j))"
  have one: "\<exists>chunk. ?Q j chunk" if j: "j<length bfs" for j
  proof -
    have head: "Some ((?I (Suc j),?V (Suc j),?L (Suc j),?P (Suc j)),?S (Suc j))\<in>set_pmf
      ((ro_fri_layer_opening_step (fst (bfs!j),snd (bfs!j)) (?I j,?V j,?L j,?P j)) (?S j))"
      using edges[OF j] by simp
    obtain xp xp_path xn xn_path chunk where
      "xp=?V j" "?I (Suc j)=?I j mod (?L j div 2)" "?L (Suc j)=?L j div 2"
      "?P (Suc j)=?P j+?P j"
      "fri_layer_step_evidence (snd (bfs!j)) (fst (bfs!j)) (?L j) (?I j) (?P j)
        (fri_sibling_index (?L j) (?I j)) xp xp_path xn xn_path (?I (Suc j)) (?V (Suc j)) chunk"
      "PTranscript (?S j)=chunk@PTranscript (?S (Suc j))"
      by (rule ro_fri_layer_opening_step_outcome_evidence[OF head])
    then show ?thesis by blast
  qed
  have "\<forall>j. \<exists>chunk. j<length bfs \<longrightarrow> ?Q j chunk" using one by metis
  then obtain chunk_of where selected: "\<forall>j. j<length bfs \<longrightarrow> ?Q j (chunk_of j)" by (metis choice)
  have facts: "?Q j (chunk_of j)" if "j<length bfs" for j using selected that by blast
  have geometry: "?I j=fri_layer_indices (length bfs) idx len!j \<and>
      ?L j=fri_layer_lengths (length bfs) len!j \<and> ?P j=pw*2^j"
    if "j<length bfs" for j
    using that
  proof (induction j)
    case 0
    then obtain bf rest where bfs: "bfs=bf#rest" by (cases bfs) auto
    show ?case by (simp add: first bfs)
  next
    case (Suc j)
    have j: "j<length bfs" using Suc.prems by simp
    have len_step: "fri_layer_lengths (length bfs) len!Suc j =
      fri_layer_lengths (length bfs) len!j div 2"
      using dyadic_layer_lengths_nth_div[OF Suc.prems, of len]
        dyadic_layer_lengths_nth_div[OF j, of len]
      by (simp add: fri_layer_lengths_dyadic power_Suc div_mult2_eq[symmetric] mult.commute)
    have idx_step: "fri_layer_indices (length bfs) idx len!Suc j =
      fri_layer_indices (length bfs) idx len!j mod (fri_layer_lengths (length bfs) len!j div 2)"
      unfolding fri_layer_indices_dyadic fri_layer_lengths_dyadic
      by (rule dyadic_layer_indices_Suc_nth[OF Suc.prems])
    show ?case using Suc.IH[OF j] facts[OF j] len_step idx_step
      by (simp add: power_Suc algebra_simps)
  qed
  let ?chunks="map chunk_of [0..<length bfs]"
  let ?values="map ?V [0..<Suc (length bfs)]"
  have layer: "\<exists>xp xp_path xn xn_path.
      fri_layer_opening_chunk (fri_layer_lengths (length bfs) len!j) xp xp_path xn xn_path (chunk_of j)"
    if "j<length bfs" for j
    using facts[OF that] geometry[OF that]
    by (metis fri_layer_step_evidenceD(4))
  have layers: "fri_layers_transcript (length bfs) len ?chunks (List.concat ?chunks)"
    unfolding fri_layers_transcript_def
    using layer by (auto simp: in_set_zip fri_layer_lengths_dyadic)
  have transcript: "PTranscript s=List.concat ?chunks@PTranscript t"
    using finite_concat_chain[where F="\<lambda>j. PTranscript (?S j)" and piece="chunk_of" and n="length bfs"]
      facts first last by auto
  have layer_step: "\<exists>xp_path xn xn_path. fri_layer_step_evidence
      (snd (bfs!j)) (fst (bfs!j)) (fri_layer_lengths (length bfs) len!j)
      (fri_layer_indices (length bfs) idx len!j) (pw*2^j)
      (fri_sibling_index (fri_layer_lengths (length bfs) len!j) (fri_layer_indices (length bfs) idx len!j))
      (?V j) xp_path xn xn_path
      (fri_layer_indices (length bfs) idx len!j mod (fri_layer_lengths (length bfs) len!j div 2))
      (?V (Suc j)) (chunk_of j)" if "j<length bfs" for j
    using facts[OF that] geometry[OF that] by metis
  have chain: "ro_fri_fold_recorded_chain_evidence bfs idx x len pw ?chunks out_value"
    unfolding ro_fri_fold_recorded_chain_evidence_def
    by (intro exI[of _ "?values"] conjI)
      (use first last layer_step in \<open>auto simp del: upt_Suc\<close>)
  show ?thesis by (intro exI[of _ "?chunks"] exI[of _ "List.concat ?chunks"])
    (use layers transcript chain in blast)
qed

lemma mfold_ro_fri_layer_opening_steps_recorded_chain_evidence:
  fixes s t :: "'f protocol_channel"
  assumes outcome:
    "Some ((out_idx, out_value, out_len, out_pow), t) \<in>
      set_pmf
        ((mfold (idx, x, len, pw)
            (map ro_fri_layer_opening_step bfs))
          s)"
  obtains layer_chunks chunk where
    "fri_layers_transcript (length bfs) len layer_chunks chunk"
    "PTranscript s = chunk @ PTranscript t"
    "ro_fri_fold_recorded_chain_evidence bfs idx x len pw layer_chunks
      out_value"
  using
    mfold_ro_fri_layer_opening_steps_recorded_chain_evidence_exists[OF outcome]
  by blast

lemma mfold_ro_fri_layer_opening_steps_recorded_chain_evidence_fixed_chunks:
  fixes s t :: "'f protocol_channel"
  assumes outcome:
    "Some ((out_idx, out_value, out_len, out_pow), t) \<in>
      set_pmf
        ((mfold (idx, x, len, pw)
            (map ro_fri_layer_opening_step bfs)) s)"
    and shape: "fri_layers_transcript (length bfs) len layer_chunks chunk"
    and transcript: "PTranscript s = chunk @ PTranscript t"
  shows
    "ro_fri_fold_recorded_chain_evidence bfs idx x len pw layer_chunks
      out_value"
proof -
  from mfold_ro_fri_layer_opening_steps_recorded_chain_evidence[OF outcome]
  obtain actual_layers actual_chunk where
    actual_shape:
      "fri_layers_transcript (length bfs) len actual_layers actual_chunk"
    and actual_transcript:
      "PTranscript s = actual_chunk @ PTranscript t"
    and chain:
      "ro_fri_fold_recorded_chain_evidence bfs idx x len pw actual_layers
        out_value"
    .
  have chunk_eq: "actual_chunk = chunk"
    using actual_transcript transcript by simp
  have layers_eq: "actual_layers = layer_chunks"
    by (rule fri_layers_transcript_unique[
          OF actual_shape[unfolded chunk_eq] shape])
  show ?thesis
    using chain layers_eq by simp
qed

lemma ro_recorded_query_fri_accepted_evidence_recorded_chains:
  assumes accepted:
    "ro_recorded_query_fri_accepted_evidence
      fr f_fl f_final as fl final raw
      trace_layers composition_layers final_state"
  obtains fv where
    "ro_fri_fold_recorded_chain_evidence
      f_fl (index (to_nat raw)) (hd fv) (clength * scale) 1
      trace_layers f_final"
    "ro_fri_fold_recorded_chain_evidence
      fl (index (to_nat raw))
      (cp_eval as fv (h ^ index (to_nat raw) * shift))
      (clength * scale) 1 composition_layers final"
proof -
  from accepted obtain round_final fv s1 s2 trace_chunk
      f_i f_len f_pow composition_chunk c_i c_len c_pow where
    trace_shape:
      "fri_layers_transcript (length f_fl) (clength * scale)
        trace_layers trace_chunk"
    and trace_transcript:
      "PTranscript s1 = trace_chunk @ PTranscript s2"
    and composition_shape:
      "fri_layers_transcript (length fl) (clength * scale)
        composition_layers composition_chunk"
    and composition_transcript:
      "PTranscript s2 = composition_chunk @ PTranscript round_final"
    and trace_fri:
      "Some ((f_i, f_final, f_len, f_pow), s2) \<in>
        set_pmf
          ((mfold
              (index (to_nat raw), hd fv, clength * scale, 1)
              (ro_receive_query_commits f_fl))
            s1)"
    and composition_fri:
      "Some ((c_i, final, c_len, c_pow), round_final) \<in>
        set_pmf
          ((mfold
              (index (to_nat raw),
                cp_eval as fv (h ^ index (to_nat raw) * shift),
                clength * scale, 1)
              (ro_receive_query_commits fl))
            s2)"
    unfolding ro_recorded_query_fri_accepted_evidence_def
    by blast
  show ?thesis
    by (rule that[
          OF mfold_ro_fri_layer_opening_steps_recorded_chain_evidence_fixed_chunks[
              OF trace_fri[unfolded ro_receive_query_commits_def]
                trace_shape trace_transcript]
            mfold_ro_fri_layer_opening_steps_recorded_chain_evidence_fixed_chunks[
              OF composition_fri[unfolded ro_receive_query_commits_def]
                composition_shape composition_transcript]])
qed

end

end
