(*  Title:      Soundness_FRI_RO_Actual_Query_Accepted_Evidence.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_RO_Actual_Query_Accepted_Evidence
  imports
  "Stark.Soundness_FRI_Layer_Merkle" "Stark.Soundness_FRI_Authenticated_Route" "Stark.Soundness_FRI_First_Root_RO_Actual_Agreement"
begin

context soundness
begin

lemma ro_fri_layer_opening_step_authenticated_consumed_chunk:
  fixes s t :: "'f protocol_channel"
  assumes len_pos: "0 < len"
    and idx_bound: "idx < len"
    and outcome:
      "Some (out, t) \<in>
        set_pmf
          ((ro_fri_layer_opening_step (b, rt) (idx, x, len, pw)) s)"
  obtains xp xp_path xn xn_path chunk where
    "fri_layer_opening_chunk len xp xp_path xn xn_path chunk"
    "fri_layer_chunk_authenticated rt len idx chunk t"
    "PTranscript s = chunk @ PTranscript t"
proof -
  obtain xp_path xn xn_path chunk where
    chunk: "fri_layer_opening_chunk len x xp_path xn xn_path chunk"
    and first: "authenticated_opening_in t
      \<lparr>opening_root=rt, opening_length=len, opening_index=idx,
        opening_value=x, opening_path=xp_path\<rparr>"
    and second: "authenticated_opening_in t
      \<lparr>opening_root=rt, opening_length=len,
        opening_index=(idx+len div 2) mod len,
        opening_value=xn, opening_path=xn_path\<rparr>"
    and transcript: "PTranscript s=chunk@PTranscript t"
    by (rule ro_fri_layer_opening_step_authenticated_phase
      [OF len_pos idx_bound outcome])
  have auth: "fri_layer_chunk_authenticated rt len idx chunk t"
    by (rule fri_layer_chunk_authenticatedI[OF chunk first])
      (use second in \<open>simp add: fri_sibling_index_def\<close>)
  show thesis by (rule that[OF chunk auth transcript])
qed

lemma mfold_ro_fri_layer_opening_steps_authenticated_consumed_chunks_exists:
  fixes s t :: "'f protocol_channel"
  assumes outcome:
      "Some (out, t) \<in>
        set_pmf
          ((mfold (idx, x, len, pw)
              (map ro_fri_layer_opening_step bfs))
            s)"
    and layer_bounds:
      "\<forall>j < length bfs.
        0 < fri_layer_lengths (length bfs) len ! j \<and>
        fri_layer_indices (length bfs) idx len ! j <
          fri_layer_lengths (length bfs) len ! j"
  shows
    "\<exists>layer_chunks chunk.
      fri_layers_transcript (length bfs) len layer_chunks chunk \<and>
      PTranscript s = chunk @ PTranscript t \<and>
      length layer_chunks = length bfs \<and>
      (\<forall>j < length bfs.
        fri_layer_chunk_authenticated (snd (bfs ! j))
          (fri_layer_lengths (length bfs) len ! j)
          (fri_layer_indices (length bfs) idx len ! j)
          (layer_chunks ! j) t)"
  using outcome layer_bounds
proof (induction bfs arbitrary: idx x len pw s out t)
 case Nil
 then show ?case by (intro exI[of _ "[]"] exI[of _ "[]"])
   (simp add: fri_layers_transcript_def)
next
 case (Cons bf bfs)
 obtain b rt where bf: "bf=(b,rt)" by (cases bf)
 have bounds: "0<len" "idx<len" using Cons.prems(2)[rule_format, of 0] by simp_all
 let ?P = "\<lambda>out1 s1 chunk.
   (\<exists>folded xp xp_path xn xn_path.
     out1=(idx mod (len div 2),folded,len div 2,pw+pw) \<and>
     fri_layer_opening_chunk len xp xp_path xn xn_path chunk) \<and>
   PTranscript s = chunk @ PTranscript s1"
 have one: "\<And>out1 s1. Some (out1,s1) \<in> set_pmf
     ((ro_fri_layer_opening_step (b,rt) (idx,x,len,pw)) s) \<Longrightarrow>
     \<exists>w. ?P out1 s1 w \<and> fri_layer_chunk_authenticated rt len idx w s1"
 proof -
   fix out1 s1
   assume head: "Some (out1,s1) \<in> set_pmf
     ((ro_fri_layer_opening_step (b,rt) (idx,x,len,pw)) s)"
   from ro_fri_layer_opening_step_outcome_with_lookup_chain[OF head]
   obtain folded where out1: "out1=(idx mod (len div 2),folded,len div 2,pw+pw)" by blast
   from ro_fri_layer_opening_step_authenticated_consumed_chunk[OF bounds head]
   obtain xp xp_path xn xn_path chunk where
     shape: "fri_layer_opening_chunk len xp xp_path xn xn_path chunk"
     and auth: "fri_layer_chunk_authenticated rt len idx chunk s1"
     and transcript: "PTranscript s=chunk@PTranscript s1" .
   show "\<exists>w. ?P out1 s1 w \<and> fri_layer_chunk_authenticated rt len idx w s1"
     apply (rule exI[of _ chunk], intro conjI)
     subgoal by (intro exI[of _ folded] exI[of _ xp] exI[of _ xp_path]
       exI[of _ xn] exI[of _ xn_path] conjI) (rule out1, rule shape)
     subgoal by (rule transcript)
     subgoal by (rule auth)
     done
 qed
 have persist: "\<And>bf a b s t w. bf \<in> set bfs \<Longrightarrow>
     Some (b,t) \<in> set_pmf ((ro_fri_layer_opening_step bf a) s) \<Longrightarrow>
     fri_layer_chunk_authenticated rt len idx w s \<Longrightarrow>
     fri_layer_chunk_authenticated rt len idx w t"
   by (meson fri_layer_chunk_authenticated_mono
     ro_fri_layer_opening_step_outcome_extends_counter)
 obtain head_chunk out1 s1 where
   tail: "Some (out,t) \<in> set_pmf
     ((mfold out1 (map ro_fri_layer_opening_step bfs)) s1)"
   and p: "?P out1 s1 head_chunk"
   and auth: "fri_layer_chunk_authenticated rt len idx head_chunk t"
   apply (rule supported_mfold_first_evidence[
     OF Cons.prems(1)[unfolded bf], where P="?P"
     and valid="\<lambda>w. fri_layer_chunk_authenticated rt len idx w"])
   subgoal premises prems for c u by (rule one[OF prems(2)])
   subgoal premises prems for bf a b s t w by (rule persist[OF prems(2,3,4)])
   subgoal premises prems for w c u by (rule prems(1)[OF prems(3,4,5)])
   done
 from p obtain folded where out1:
   "out1=(idx mod (len div 2),folded,len div 2,pw+pw)" by blast
 have tail_bounds: "\<forall>j<length bfs.
   0 < fri_layer_lengths (length bfs) (len div 2) ! j \<and>
   fri_layer_indices (length bfs) (idx mod (len div 2)) (len div 2) ! j <
     fri_layer_lengths (length bfs) (len div 2) ! j"
   using Cons.prems(2)[rule_format, of "Suc _"] by simp
 from Cons.IH[OF tail[unfolded out1] tail_bounds]
 obtain chunks chunk where tail_facts:
   "fri_layers_transcript (length bfs) (len div 2) chunks chunk"
   "PTranscript s1=chunk@PTranscript t" "length chunks=length bfs"
   "\<forall>j<length bfs. fri_layer_chunk_authenticated (snd (bfs!j))
     (fri_layer_lengths (length bfs) (len div 2)!j)
     (fri_layer_indices (length bfs) (idx mod (len div 2)) (len div 2)!j)
     (chunks!j) t" by blast
 show ?case
   by (intro exI[of _ "head_chunk#chunks"] exI[of _ "head_chunk@chunk"] conjI)
     (use p auth tail_facts bf in
       \<open>auto simp: fri_layers_transcript_def nth_Cons split: nat.splits\<close>)
qed

lemma mfold_ro_fri_layer_opening_steps_authenticated_consumed_chunks:
  fixes s t :: "'f protocol_channel"
  assumes outcome:
      "Some (out, t) \<in>
        set_pmf
          ((mfold (idx, x, len, pw)
              (map ro_fri_layer_opening_step bfs))
            s)"
    and layer_bounds:
      "\<forall>j < length bfs.
        0 < fri_layer_lengths (length bfs) len ! j \<and>
        fri_layer_indices (length bfs) idx len ! j <
          fri_layer_lengths (length bfs) len ! j"
  obtains layer_chunks chunk where
    "fri_layers_transcript (length bfs) len layer_chunks chunk"
    "PTranscript s = chunk @ PTranscript t"
    "length layer_chunks = length bfs"
    "\<forall>j < length bfs.
      fri_layer_chunk_authenticated (snd (bfs ! j))
        (fri_layer_lengths (length bfs) len ! j)
        (fri_layer_indices (length bfs) idx len ! j)
        (layer_chunks ! j) t"
  using
    mfold_ro_fri_layer_opening_steps_authenticated_consumed_chunks_exists
      [OF outcome layer_bounds]
  by blast

lemma ro_verifier_query_round_program_authenticated_consumed_fri_chunks:
  fixes s t :: "'f protocol_channel"
  assumes eval_power: "clength * scale = 2 ^ N"
    and trace_count: "length f_fl \<le> N"
    and composition_count: "length fl \<le> N"
    and outcome:
      "Some ((), t) \<in>
        set_pmf
          ((ro_verifier_query_round_program fr f_fl f_final as fl final) s)"
  obtains raw idx fv s0 s1
      query_paths query_chunk
      trace_layers trace_chunk
      composition_layers composition_chunk
      f_i f_len f_pow s2 c_i c_len c_pow
  where
    "Some (raw, s0) \<in> set_pmf (receive_query_index_challenge s)"
    "idx = index (to_nat raw)"
    "fmlookup (HashMap t)
      (QueryIndexChallenge (PQueryCounter s) (PState s)) = Some raw"
    "Some (fv, s1) \<in>
      set_pmf ((mmap (ro_check_decommit_on_query fr idx)) s0)"
    "query_decommitment_transcript idx fv query_paths query_chunk"
    "fri_layers_transcript (length f_fl) (clength * scale)
      trace_layers trace_chunk"
    "PTranscript s1 = trace_chunk @ PTranscript s2"
    "fri_layers_transcript (length fl) (clength * scale)
      composition_layers composition_chunk"
    "PTranscript s2 = composition_chunk @ PTranscript t"
    "query_round_fri_layer_transcripts idx (map snd f_fl) (map snd fl)
      (query_chunk @ trace_chunk @ composition_chunk)
      trace_layers composition_layers"
    "PTranscript s =
      (query_chunk @ trace_chunk @ composition_chunk) @ PTranscript t"
    "length trace_layers = length f_fl"
    "\<forall>j < length f_fl.
      fri_layer_chunk_authenticated (snd (f_fl ! j))
        (fri_layer_lengths (length f_fl) (clength * scale) ! j)
        (fri_layer_indices (length f_fl) idx (clength * scale) ! j)
        (trace_layers ! j) t"
    "length composition_layers = length fl"
    "\<forall>j < length fl.
      fri_layer_chunk_authenticated (snd (fl ! j))
        (fri_layer_lengths (length fl) (clength * scale) ! j)
        (fri_layer_indices (length fl) idx (clength * scale) ! j)
        (composition_layers ! j) t"
    "Some ((f_i, f_final, f_len, f_pow), s2) \<in>
      set_pmf
        ((mfold (idx, hd fv, clength * scale, 1)
            (ro_receive_query_commits f_fl)) s1)"
    "Some ((c_i, final, c_len, c_pow), t) \<in>
      set_pmf
        ((mfold (idx, cp_eval as fv (h ^ idx * shift),
              clength * scale, 1)
            (ro_receive_query_commits fl)) s2)"
proof -
  from ro_verifier_query_round_program_final_checks[OF outcome]
  obtain raw idx fv s0 s1 f_i f_len f_pow s2 c_i c_len c_pow s4 where
    raw:
      "Some (raw, s0) \<in> set_pmf (receive_query_index_challenge s)"
    and idx_eq: "idx = index (to_nat raw)"
    and query_decommit:
      "Some (fv, s1) \<in>
        set_pmf ((mmap (ro_check_decommit_on_query fr idx)) s0)"
    and trace_fri:
      "Some ((f_i, f_final, f_len, f_pow), s2) \<in>
        set_pmf
          ((mfold (idx, hd fv, clength * scale, 1)
              (ro_receive_query_commits f_fl)) s1)"
    and composition_fri:
      "Some ((c_i, final, c_len, c_pow), s4) \<in>
        set_pmf
          ((mfold (idx, cp_eval as fv (h ^ idx * shift),
                clength * scale, 1)
              (ro_receive_query_commits fl)) s2)"
    and t_eq: "t = s4"
    .
  from ro_check_decommit_on_query_outcome_with_lookup_chain[OF query_decommit]
  obtain query_paths query_chunk where
    query_shape:
      "query_decommitment_transcript idx fv query_paths query_chunk"
    and query_transcript:
      "PTranscript s0 = query_chunk @ PTranscript s1"
    and query_ext: "s0 \<le> s1"
    by blast
  have challenge_transcript: "PTranscript s0 = PTranscript s"
    using receive_query_index_challenge_outcome[OF raw] by simp
  have trace_bounds:
      "\<forall>j < length f_fl.
        0 < fri_layer_lengths (length f_fl) (clength * scale) ! j \<and>
        fri_layer_indices (length f_fl) idx (clength * scale) ! j <
          fri_layer_lengths (length f_fl) (clength * scale) ! j"
    using idx_eq fri_layer_raw_bound[OF _ eval_power trace_count, where raw=raw]
    by blast
  from mfold_ro_fri_layer_opening_steps_authenticated_consumed_chunks[
      OF trace_fri[unfolded ro_receive_query_commits_def] trace_bounds]
  obtain trace_layers trace_chunk where
    trace_shape:
      "fri_layers_transcript (length f_fl) (clength * scale)
        trace_layers trace_chunk"
    and trace_transcript:
      "PTranscript s1 = trace_chunk @ PTranscript s2"
    and trace_layers_len: "length trace_layers = length f_fl"
    and trace_auth_s2:
      "\<forall>j < length f_fl.
        fri_layer_chunk_authenticated (snd (f_fl ! j))
          (fri_layer_lengths (length f_fl) (clength * scale) ! j)
          (fri_layer_indices (length f_fl) idx (clength * scale) ! j)
          (trace_layers ! j) s2"
    by blast
  have composition_bounds:
      "\<forall>j < length fl.
        0 < fri_layer_lengths (length fl) (clength * scale) ! j \<and>
        fri_layer_indices (length fl) idx (clength * scale) ! j <
          fri_layer_lengths (length fl) (clength * scale) ! j"
    using idx_eq fri_layer_raw_bound[OF _ eval_power composition_count, where raw=raw]
    by blast
  from mfold_ro_fri_layer_opening_steps_authenticated_consumed_chunks[
      OF composition_fri[unfolded ro_receive_query_commits_def]
        composition_bounds]
  obtain composition_layers composition_chunk where
    composition_shape:
      "fri_layers_transcript (length fl) (clength * scale)
        composition_layers composition_chunk"
    and composition_transcript:
      "PTranscript s2 = composition_chunk @ PTranscript s4"
    and composition_layers_len: "length composition_layers = length fl"
    and composition_auth_s4:
      "\<forall>j < length fl.
        fri_layer_chunk_authenticated (snd (fl ! j))
          (fri_layer_lengths (length fl) (clength * scale) ! j)
          (fri_layer_indices (length fl) idx (clength * scale) ! j)
          (composition_layers ! j) s4"
    by blast
  have s1_s2: "s1 \<le> s2"
    using mfold_ro_fri_layer_opening_steps_outcome_extends_counter[
      OF trace_fri[unfolded ro_receive_query_commits_def]]
    by simp
  have s2_s4: "s2 \<le> s4"
    using mfold_ro_fri_layer_opening_steps_outcome_extends_counter[
      OF composition_fri[unfolded ro_receive_query_commits_def]]
    by simp
  have s0_s4: "s0 \<le> s4"
    by (rule hash_ext_trans[OF query_ext])
      (rule hash_ext_trans[OF s1_s2 s2_s4])
  have raw_lookup_s0:
      "fmlookup (HashMap s0)
        (QueryIndexChallenge (PQueryCounter s) (PState s)) = Some raw"
    using receive_query_index_challenge_outcome[OF raw] by simp
  have raw_lookup_s4:
      "fmlookup (HashMap s4)
        (QueryIndexChallenge (PQueryCounter s) (PState s)) = Some raw"
    by (rule hash_extension_lookup[OF raw_lookup_s0 s0_s4])
  have raw_lookup_t:
      "fmlookup (HashMap t)
        (QueryIndexChallenge (PQueryCounter s) (PState s)) = Some raw"
    using raw_lookup_s4 t_eq by simp
  have trace_auth_s4:
      "\<forall>j < length f_fl.
        fri_layer_chunk_authenticated (snd (f_fl ! j))
          (fri_layer_lengths (length f_fl) (clength * scale) ! j)
          (fri_layer_indices (length f_fl) idx (clength * scale) ! j)
          (trace_layers ! j) s4"
    using trace_auth_s2 s2_s4 by (auto intro: fri_layer_chunk_authenticated_mono)
  have round_layers:
      "query_round_fri_layer_transcripts idx (map snd f_fl) (map snd fl)
        (query_chunk @ trace_chunk @ composition_chunk)
        trace_layers composition_layers"
    unfolding query_round_fri_layer_transcripts_def
    by (intro exI[of _ query_chunk] exI[of _ trace_chunk]
          exI[of _ composition_chunk] exI[of _ fv]
          exI[of _ query_paths])
      (use query_shape trace_shape composition_shape in simp)
  have transcript:
      "PTranscript s =
        (query_chunk @ trace_chunk @ composition_chunk) @ PTranscript t"
    using challenge_transcript query_transcript trace_transcript
      composition_transcript t_eq
    by simp
  have composition_fri_t:
      "Some ((c_i, final, c_len, c_pow), t) \<in>
        set_pmf
          ((mfold (idx, cp_eval as fv (h ^ idx * shift),
                clength * scale, 1)
              (ro_receive_query_commits fl)) s2)"
    using composition_fri t_eq by simp
  have trace_auth_t:
      "\<forall>j < length f_fl.
        fri_layer_chunk_authenticated (snd (f_fl ! j))
          (fri_layer_lengths (length f_fl) (clength * scale) ! j)
          (fri_layer_indices (length f_fl) idx (clength * scale) ! j)
          (trace_layers ! j) t"
    using trace_auth_s4 t_eq by simp
  have composition_auth_t:
      "\<forall>j < length fl.
        fri_layer_chunk_authenticated (snd (fl ! j))
          (fri_layer_lengths (length fl) (clength * scale) ! j)
          (fri_layer_indices (length fl) idx (clength * scale) ! j)
          (composition_layers ! j) t"
    using composition_auth_s4 t_eq by simp
  show ?thesis
    by (rule that[OF raw idx_eq raw_lookup_t query_decommit query_shape
          trace_shape trace_transcript composition_shape
          composition_transcript[unfolded t_eq[symmetric]] round_layers transcript
          trace_layers_len trace_auth_t composition_layers_len
          composition_auth_t trace_fri composition_fri_t])
qed

lemma ro_verifier_query_round_program_recorded_fri_chunks_authenticated:
  fixes s t :: "'f protocol_channel"
  assumes eval_power: "clength * scale = 2 ^ N"
    and trace_count: "length f_fl \<le> N"
    and composition_count: "length fl \<le> N"
    and outcome:
      "Some ((), t) \<in>
        set_pmf
          ((ro_verifier_query_round_program fr f_fl f_final as fl final) s)"
    and recorded_lookup:
      "fmlookup (HashMap t)
        (QueryIndexChallenge (PQueryCounter s) (PState s)) =
        Some recorded_raw"
    and recorded_layers:
      "query_round_fri_layer_transcripts (index (to_nat recorded_raw))
        (map snd f_fl) (map snd fl) chunk
        trace_layers composition_layers"
    and recorded_transcript:
      "PTranscript s = chunk @ PTranscript t"
  obtains fv s0 s1 trace_chunk f_i f_len f_pow s2
      composition_chunk c_i c_len c_pow
  where
    "\<forall>j < length f_fl.
      fri_layer_chunk_authenticated ((map snd f_fl) ! j)
        (fri_layer_lengths (length f_fl) (clength * scale) ! j)
        (fri_layer_indices (length f_fl) (index (to_nat recorded_raw))
          (clength * scale) ! j)
        (trace_layers ! j) t"
    "fri_layers_transcript (length f_fl) (clength * scale)
      trace_layers trace_chunk"
    "PTranscript s1 = trace_chunk @ PTranscript s2"
    "\<forall>j < length fl.
      fri_layer_chunk_authenticated ((map snd fl) ! j)
        (fri_layer_lengths (length fl) (clength * scale) ! j)
        (fri_layer_indices (length fl) (index (to_nat recorded_raw))
          (clength * scale) ! j)
        (composition_layers ! j) t"
    "fri_layers_transcript (length fl) (clength * scale)
      composition_layers composition_chunk"
    "PTranscript s2 = composition_chunk @ PTranscript t"
    "Some (recorded_raw, s0) \<in>
      set_pmf (receive_query_index_challenge s)"
    "Some (fv, s1) \<in>
      set_pmf
        ((mmap
            (ro_check_decommit_on_query fr (index (to_nat recorded_raw))))
          s0)"
    "Some ((f_i, f_final, f_len, f_pow), s2) \<in>
      set_pmf
        ((mfold
            (index (to_nat recorded_raw), hd fv, clength * scale, 1)
            (ro_receive_query_commits f_fl))
          s1)"
    "Some ((c_i, final, c_len, c_pow), t) \<in>
      set_pmf
        ((mfold
            (index (to_nat recorded_raw),
              cp_eval as fv
                (h ^ index (to_nat recorded_raw) * shift),
              clength * scale, 1)
            (ro_receive_query_commits fl))
          s2)"
proof -
  from ro_verifier_query_round_program_authenticated_consumed_fri_chunks[
      OF eval_power trace_count composition_count outcome]
  obtain raw idx fv s0 s1 query_paths query_chunk
      actual_trace_layers trace_chunk
      actual_composition_layers composition_chunk
      f_i f_len f_pow s2 c_i c_len c_pow where
    raw:
      "Some (raw, s0) \<in> set_pmf (receive_query_index_challenge s)"
    and idx_eq: "idx = index (to_nat raw)"
    and actual_lookup:
      "fmlookup (HashMap t)
        (QueryIndexChallenge (PQueryCounter s) (PState s)) = Some raw"
    and query_decommit:
      "Some (fv, s1) \<in>
        set_pmf ((mmap (ro_check_decommit_on_query fr idx)) s0)"
    and query_shape:
      "query_decommitment_transcript idx fv query_paths query_chunk"
    and trace_shape:
      "fri_layers_transcript (length f_fl) (clength * scale)
        actual_trace_layers trace_chunk"
    and trace_transcript:
      "PTranscript s1 = trace_chunk @ PTranscript s2"
    and composition_shape:
      "fri_layers_transcript (length fl) (clength * scale)
        actual_composition_layers composition_chunk"
    and composition_transcript:
      "PTranscript s2 = composition_chunk @ PTranscript t"
    and actual_layers:
      "query_round_fri_layer_transcripts idx (map snd f_fl) (map snd fl)
        (query_chunk @ trace_chunk @ composition_chunk)
        actual_trace_layers actual_composition_layers"
    and actual_transcript:
      "PTranscript s =
        (query_chunk @ trace_chunk @ composition_chunk) @ PTranscript t"
    and actual_trace_len:
      "length actual_trace_layers = length f_fl"
    and actual_trace_auth:
      "\<forall>j < length f_fl.
        fri_layer_chunk_authenticated (snd (f_fl ! j))
          (fri_layer_lengths (length f_fl) (clength * scale) ! j)
          (fri_layer_indices (length f_fl) idx (clength * scale) ! j)
          (actual_trace_layers ! j) t"
    and actual_composition_len:
      "length actual_composition_layers = length fl"
    and actual_composition_auth:
      "\<forall>j < length fl.
        fri_layer_chunk_authenticated (snd (fl ! j))
          (fri_layer_lengths (length fl) (clength * scale) ! j)
          (fri_layer_indices (length fl) idx (clength * scale) ! j)
          (actual_composition_layers ! j) t"
    and trace_fri:
      "Some ((f_i, f_final, f_len, f_pow), s2) \<in>
        set_pmf
          ((mfold (idx, hd fv, clength * scale, 1)
              (ro_receive_query_commits f_fl)) s1)"
    and composition_fri:
      "Some ((c_i, final, c_len, c_pow), t) \<in>
        set_pmf
          ((mfold (idx, cp_eval as fv (h ^ idx * shift),
                clength * scale, 1)
              (ro_receive_query_commits fl)) s2)"
    .
  have raw_eq: "raw = recorded_raw"
    using actual_lookup recorded_lookup by simp
  have idx_recorded: "idx = index (to_nat recorded_raw)"
    using idx_eq raw_eq by simp
  have chunk_eq:
      "query_chunk @ trace_chunk @ composition_chunk = chunk"
    using actual_transcript recorded_transcript by simp
  have actual_layers_recorded_chunk:
      "query_round_fri_layer_transcripts (index (to_nat recorded_raw))
        (map snd f_fl) (map snd fl) chunk
        actual_trace_layers actual_composition_layers"
    using actual_layers idx_recorded chunk_eq by simp
  have trace_layers_eq: "trace_layers = actual_trace_layers"
    by (rule query_round_fri_layer_transcripts_unique(1)[
          OF recorded_layers actual_layers_recorded_chunk])
  have composition_layers_eq:
      "composition_layers = actual_composition_layers"
    by (rule query_round_fri_layer_transcripts_unique(2)[
          OF recorded_layers actual_layers_recorded_chunk])
  show ?thesis
    using that actual_trace_auth trace_shape trace_transcript
      actual_composition_auth composition_shape composition_transcript
      raw query_decommit trace_fri composition_fri
    by (simp add: raw_eq idx_recorded trace_layers_eq composition_layers_eq)
qed

definition ro_recorded_query_fri_accepted_evidence
  where
    "ro_recorded_query_fri_accepted_evidence fr f_fl f_final as fl final
        raw trace_layers composition_layers final_state \<longleftrightarrow>
      (\<exists>round_state round_final fv s0 s1 trace_chunk
          f_i f_len f_pow s2 composition_chunk c_i c_len c_pow.
        Some ((), round_final) \<in>
          set_pmf
            ((ro_verifier_query_round_program
                fr f_fl f_final as fl final)
              round_state) \<and>
        round_final \<le> final_state \<and>
        (\<forall>j < length f_fl.
          fri_layer_chunk_authenticated ((map snd f_fl) ! j)
            (fri_layer_lengths (length f_fl) (clength * scale) ! j)
            (fri_layer_indices (length f_fl) (index (to_nat raw))
              (clength * scale) ! j)
            (trace_layers ! j) final_state) \<and>
        fri_layers_transcript (length f_fl) (clength * scale)
          trace_layers trace_chunk \<and>
        PTranscript s1 = trace_chunk @ PTranscript s2 \<and>
        (\<forall>j < length fl.
          fri_layer_chunk_authenticated ((map snd fl) ! j)
            (fri_layer_lengths (length fl) (clength * scale) ! j)
            (fri_layer_indices (length fl) (index (to_nat raw))
              (clength * scale) ! j)
            (composition_layers ! j) final_state) \<and>
        fri_layers_transcript (length fl) (clength * scale)
          composition_layers composition_chunk \<and>
        PTranscript s2 = composition_chunk @ PTranscript round_final \<and>
        Some (raw, s0) \<in>
          set_pmf (receive_query_index_challenge round_state) \<and>
        Some (fv, s1) \<in>
          set_pmf
            ((mmap
                (ro_check_decommit_on_query fr (index (to_nat raw))))
              s0) \<and>
        Some ((f_i, f_final, f_len, f_pow), s2) \<in>
          set_pmf
            ((mfold
                (index (to_nat raw), hd fv, clength * scale, 1)
                (ro_receive_query_commits f_fl))
              s1) \<and>
        Some ((c_i, final, c_len, c_pow), round_final) \<in>
          set_pmf
            ((mfold
                (index (to_nat raw),
                  cp_eval as fv (h ^ index (to_nat raw) * shift),
                  clength * scale, 1)
                (ro_receive_query_commits fl))
              s2))"

lemma ro_verifier_query_round_program_recorded_fri_accepted_evidence:
  fixes s t final_state :: "'f protocol_channel"
  assumes eval_power: "clength * scale = 2 ^ N"
    and trace_count: "length f_fl \<le> N"
    and composition_count: "length fl \<le> N"
    and outcome:
      "Some ((), t) \<in>
        set_pmf
          ((ro_verifier_query_round_program fr f_fl f_final as fl final) s)"
    and recorded_lookup:
      "fmlookup (HashMap t)
        (QueryIndexChallenge (PQueryCounter s) (PState s)) =
        Some recorded_raw"
    and recorded_layers:
      "query_round_fri_layer_transcripts (index (to_nat recorded_raw))
        (map snd f_fl) (map snd fl) chunk
        trace_layers composition_layers"
    and recorded_transcript:
      "PTranscript s = chunk @ PTranscript t"
    and final_ext: "t \<le> final_state"
  shows
    "ro_recorded_query_fri_accepted_evidence
      fr f_fl f_final as fl final recorded_raw
      trace_layers composition_layers final_state"
proof -
  from ro_verifier_query_round_program_recorded_fri_chunks_authenticated[
      OF eval_power trace_count composition_count outcome recorded_lookup
        recorded_layers recorded_transcript]
  obtain fv s0 s1 trace_chunk f_i f_len f_pow s2
      composition_chunk c_i c_len c_pow where
    trace_auth_t:
      "\<forall>j < length f_fl.
        fri_layer_chunk_authenticated ((map snd f_fl) ! j)
          (fri_layer_lengths (length f_fl) (clength * scale) ! j)
          (fri_layer_indices (length f_fl) (index (to_nat recorded_raw))
            (clength * scale) ! j)
          (trace_layers ! j) t"
    and trace_shape:
      "fri_layers_transcript (length f_fl) (clength * scale)
        trace_layers trace_chunk"
    and trace_transcript:
      "PTranscript s1 = trace_chunk @ PTranscript s2"
    and composition_auth_t:
      "\<forall>j < length fl.
        fri_layer_chunk_authenticated ((map snd fl) ! j)
          (fri_layer_lengths (length fl) (clength * scale) ! j)
          (fri_layer_indices (length fl) (index (to_nat recorded_raw))
            (clength * scale) ! j)
          (composition_layers ! j) t"
    and composition_shape:
      "fri_layers_transcript (length fl) (clength * scale)
        composition_layers composition_chunk"
    and composition_transcript:
      "PTranscript s2 = composition_chunk @ PTranscript t"
    and raw:
      "Some (recorded_raw, s0) \<in>
        set_pmf (receive_query_index_challenge s)"
    and query_decommit:
      "Some (fv, s1) \<in>
        set_pmf
          ((mmap
              (ro_check_decommit_on_query fr (index (to_nat recorded_raw))))
            s0)"
    and trace_fri:
      "Some ((f_i, f_final, f_len, f_pow), s2) \<in>
        set_pmf
          ((mfold
              (index (to_nat recorded_raw), hd fv, clength * scale, 1)
              (ro_receive_query_commits f_fl))
            s1)"
    and composition_fri:
      "Some ((c_i, final, c_len, c_pow), t) \<in>
        set_pmf
          ((mfold
              (index (to_nat recorded_raw),
                cp_eval as fv
                  (h ^ index (to_nat recorded_raw) * shift),
                clength * scale, 1)
              (ro_receive_query_commits fl))
            s2)"
    .
  have trace_auth_final:
      "\<forall>j < length f_fl.
        fri_layer_chunk_authenticated ((map snd f_fl) ! j)
          (fri_layer_lengths (length f_fl) (clength * scale) ! j)
          (fri_layer_indices (length f_fl) (index (to_nat recorded_raw))
            (clength * scale) ! j)
          (trace_layers ! j) final_state"
    using trace_auth_t final_ext
    by (auto intro: fri_layer_chunk_authenticated_mono)
  have composition_auth_final:
      "\<forall>j < length fl.
        fri_layer_chunk_authenticated ((map snd fl) ! j)
          (fri_layer_lengths (length fl) (clength * scale) ! j)
          (fri_layer_indices (length fl) (index (to_nat recorded_raw))
            (clength * scale) ! j)
          (composition_layers ! j) final_state"
    using composition_auth_t final_ext
    by (auto intro: fri_layer_chunk_authenticated_mono)
  show ?thesis
    unfolding ro_recorded_query_fri_accepted_evidence_def
    apply (rule exI[of _ s])
    apply (rule exI[of _ t])
    using outcome final_ext trace_auth_final trace_shape trace_transcript
      composition_auth_final composition_shape composition_transcript raw
      query_decommit trace_fri composition_fri
    by blast
qed

lemma
  ro_checked_staged_query_program_with_witnesses_recorded_fri_accepted_evidence:
  fixes builder sent verifier_state verifier_final :: "'f protocol_channel"
    and rest :: "'f list"
  assumes eval_power: "clength * scale = 2 ^ N"
    and trace_count: "length f_fl \<le> N"
    and composition_count: "length fl \<le> N"
    and controlled: "staged_adversary_controlled budgets A"
    and bound: "i + n \<le> length (query_opening_budgets budgets)"
    and builder_out:
      "Some ((raws, query_states, chunks), sent) \<in>
        set_pmf
          ((ro_checked_staged_query_program_with_witnesses A trace_roots
              composition_roots builder i n)
            builder)"
    and sent_ext: "sent \<le> verifier_state"
    and state_eq: "PState verifier_state = PState builder"
    and counter_eq:
      "PQueryCounter verifier_state = PQueryCounter builder"
    and transcript_prefix:
      "PTranscript verifier_state = List.concat chunks @ rest"
    and trace_roots_eq: "trace_roots = map snd f_fl"
    and composition_roots_eq: "composition_roots = map snd fl"
    and verifier_out:
      "Some (results, verifier_final) \<in>
        set_pmf
          ((ntimes
              (ro_verifier_query_round_program
                fr f_fl f_final as fl final)
              n)
            verifier_state)"
    and trace_round_layers_len: "length trace_round_layers = n"
    and composition_round_layers_len:
      "length composition_round_layers = n"
    and round_layers:
      "\<forall>j < n.
        query_round_fri_layer_transcripts
          (index (to_nat (raws ! j)))
          trace_roots composition_roots (chunks ! j)
          (trace_round_layers ! j) (composition_round_layers ! j)"
  shows
    "verifier_state \<le> verifier_final \<and>
     length raws = n \<and>
     length query_states = n \<and>
     length chunks = n \<and>
     (\<forall>j < n.
       ro_recorded_query_fri_accepted_evidence
         fr f_fl f_final as fl final (raws ! j)
         (trace_round_layers ! j) (composition_round_layers ! j)
         verifier_final)"
proof -
  note execution = ro_checked_staged_query_program_with_witnesses_verifier_round_evidence[
    OF controlled bound builder_out sent_ext state_eq counter_eq transcript_prefix
      trace_roots_eq composition_roots_eq verifier_out]
  have accepted:
    "\<forall>j < n. ro_recorded_query_fri_accepted_evidence
      fr f_fl f_final as fl final (raws ! j)
      (trace_round_layers ! j) (composition_round_layers ! j) verifier_final"
  proof (intro allI impI)
    fix j assume j: "j < n"
    from execution j obtain u v where
      run: "Some ((), v) \<in> set_pmf
        ((ro_verifier_query_round_program fr f_fl f_final as fl final) u)"
      and lookup:
        "fmlookup (HashMap v)
          (QueryIndexChallenge (PQueryCounter u) (PState u)) = Some (raws ! j)"
      and transcript: "PTranscript u = chunks ! j @ PTranscript v"
      and final_ext: "v \<le> verifier_final"
      by blast
    have layers:
      "query_round_fri_layer_transcripts (index (to_nat (raws ! j)))
        (map snd f_fl) (map snd fl) (chunks ! j)
        (trace_round_layers ! j) (composition_round_layers ! j)"
      using round_layers[rule_format, OF j] trace_roots_eq composition_roots_eq by simp
    show "ro_recorded_query_fri_accepted_evidence
      fr f_fl f_final as fl final (raws ! j)
      (trace_round_layers ! j) (composition_round_layers ! j) verifier_final"
      by (rule ro_verifier_query_round_program_recorded_fri_accepted_evidence[
        OF eval_power trace_count composition_count run lookup layers transcript final_ext])
  qed
  show ?thesis using execution accepted by blast
qed

end

end
