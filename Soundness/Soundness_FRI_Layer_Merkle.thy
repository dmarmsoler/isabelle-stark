(*  Title:      Soundness_FRI_Layer_Merkle.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_Layer_Merkle
  imports
  "Stark.Soundness_FRI_Layer_Evidence" "Stark.Soundness_Partial_Merkle"
begin

context soundness
begin

definition fri_layer_chunk_authenticated
  :: "'f \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'f list \<Rightarrow>
      ('f, 'a) protocol_channel_scheme \<Rightarrow> bool"
where
  "fri_layer_chunk_authenticated rt len idx chunk s \<longleftrightarrow>
    (\<exists>xp xp_path xn xn_path.
      fri_layer_opening_chunk len xp xp_path xn xn_path chunk \<and>
      authenticated_opening_in s
        \<lparr>opening_root = rt,
         opening_length = len,
         opening_index = idx,
         opening_value = xp,
         opening_path = xp_path\<rparr> \<and>
      authenticated_opening_in s
        \<lparr>opening_root = rt,
         opening_length = len,
         opening_index = fri_sibling_index len idx,
         opening_value = xn,
         opening_path = xn_path\<rparr>)"

definition fri_mfold_chunks_authenticated
  :: "('f \<times> 'f) list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'f list list \<Rightarrow>
      ('f, 'a) protocol_channel_scheme \<Rightarrow> bool"
where
  "fri_mfold_chunks_authenticated bfs len idx chunks s \<longleftrightarrow>
    length chunks = length bfs \<and>
    (\<forall>j < length bfs.
      fri_layer_chunk_authenticated (snd (bfs ! j))
        (fri_layer_lengths (length bfs) len ! j)
        (fri_layer_indices (length bfs) idx len ! j)
        (chunks ! j) s)"

lemma fri_layers_transcript_nth_length:
  assumes layers: "fri_layers_transcript n len layer_chunks chunk"
    and j_bound: "j < n"
  shows
    "length (layer_chunks ! j) =
      2 + 2 * floor_log (fri_layer_lengths n len ! j)"
proof -
  from fri_layers_transcript_nth_opening[OF layers j_bound]
  obtain xp xp_path xn xn_path where
    layer_open:
      "fri_layer_opening_chunk (fri_layer_lengths n len ! j)
        xp xp_path xn xn_path (layer_chunks ! j)"
    by blast
  show ?thesis
    using fri_layer_opening_chunk_length[OF layer_open] .
qed

lemma fri_layers_transcript_unique:
  assumes left: "fri_layers_transcript n len layer_chunks chunk"
    and right: "fri_layers_transcript n len layer_chunks' chunk"
  shows "layer_chunks = layer_chunks'"
proof -
  have len_left: "length layer_chunks = n"
    using left unfolding fri_layers_transcript_def by simp
  have len_right: "length layer_chunks' = n"
    using right unfolding fri_layers_transcript_def by simp
  have concat_eq:
    "List.concat layer_chunks @ [] = List.concat layer_chunks'"
    using left right unfolding fri_layers_transcript_def by simp
  have same_lens:
    "\<And>j. j < length layer_chunks \<Longrightarrow>
      length (layer_chunks ! j) = length (layer_chunks' ! j)"
    using fri_layers_transcript_nth_length[OF left]
      fri_layers_transcript_nth_length[OF right]
      len_left len_right
    by simp
  have "layer_chunks = layer_chunks' \<and> ([] :: 'f list) = []"
    by (rule concat_append_eq_concat_same_chunk_lengths
        [OF _ same_lens concat_eq])
      (use len_left len_right in simp)
  then show ?thesis
    by simp
qed

lemma query_round_fri_layer_transcripts_unique:
  assumes left:
      "query_round_fri_layer_transcripts idx trace_roots composition_roots
        chunk trace_layers composition_layers"
    and right:
      "query_round_fri_layer_transcripts idx trace_roots composition_roots
        chunk trace_layers' composition_layers'"
  shows "trace_layers = trace_layers'"
    and "composition_layers = composition_layers'"
proof -
  from left obtain query_chunk trace_fri_chunk composition_fri_chunk
      leaves paths where
    chunk_left:
      "chunk = query_chunk @ trace_fri_chunk @ composition_fri_chunk"
    and query_left:
      "query_decommitment_transcript idx leaves paths query_chunk"
    and trace_left:
      "fri_layers_transcript (length trace_roots) (clength * scale)
        trace_layers trace_fri_chunk"
    and composition_left:
      "fri_layers_transcript (length composition_roots) (clength * scale)
        composition_layers composition_fri_chunk"
    unfolding query_round_fri_layer_transcripts_def by blast
  from right obtain query_chunk' trace_fri_chunk' composition_fri_chunk'
      leaves' paths' where
    chunk_right:
      "chunk = query_chunk' @ trace_fri_chunk' @ composition_fri_chunk'"
    and query_right:
      "query_decommitment_transcript idx leaves' paths' query_chunk'"
    and trace_right:
      "fri_layers_transcript (length trace_roots) (clength * scale)
        trace_layers' trace_fri_chunk'"
    and composition_right:
      "fri_layers_transcript (length composition_roots) (clength * scale)
        composition_layers' composition_fri_chunk'"
    unfolding query_round_fri_layer_transcripts_def by blast
  have len_query:
    "length query_chunk = length query_chunk'"
    using query_decommitment_transcript_length[OF query_left]
      query_decommitment_transcript_length[OF query_right]
    by simp
  have len_trace:
    "length trace_fri_chunk = length trace_fri_chunk'"
    using fri_layers_transcript_length[OF trace_left]
      fri_layers_transcript_length[OF trace_right]
    by simp
  have trace_chunk_eq: "trace_fri_chunk = trace_fri_chunk'"
  proof -
    have left_drop:
      "drop (length query_chunk) chunk =
        trace_fri_chunk @ composition_fri_chunk"
      using chunk_left by simp
    have right_drop:
      "drop (length query_chunk) chunk =
        trace_fri_chunk' @ composition_fri_chunk'"
      using chunk_right len_query by simp
    have left_take:
      "trace_fri_chunk =
        take (length trace_fri_chunk) (drop (length query_chunk) chunk)"
      using left_drop by simp
    have right_take:
      "trace_fri_chunk' =
        take (length trace_fri_chunk') (drop (length query_chunk) chunk)"
      using right_drop by simp
    show ?thesis
      using left_take right_take len_trace by simp
  qed
  have composition_chunk_eq:
    "composition_fri_chunk = composition_fri_chunk'"
  proof -
    have left_drop:
      "drop (length query_chunk + length trace_fri_chunk) chunk =
        composition_fri_chunk"
      using chunk_left by simp
    have right_drop:
      "drop (length query_chunk + length trace_fri_chunk) chunk =
        composition_fri_chunk'"
      using chunk_right len_query len_trace by simp
    show ?thesis
      using left_drop right_drop by simp
  qed
  have trace_right':
    "fri_layers_transcript (length trace_roots) (clength * scale)
      trace_layers' trace_fri_chunk"
    using trace_right trace_chunk_eq by simp
  have composition_right':
    "fri_layers_transcript (length composition_roots) (clength * scale)
      composition_layers' composition_fri_chunk"
    using composition_right composition_chunk_eq by simp
  show "trace_layers = trace_layers'"
    by (rule fri_layers_transcript_unique[OF trace_left trace_right'])
  show "composition_layers = composition_layers'"
    by (rule fri_layers_transcript_unique
        [OF composition_left composition_right'])
qed

lemma fri_layer_chunk_authenticatedI:
  assumes "fri_layer_opening_chunk len xp xp_path xn xn_path chunk"
    and "authenticated_opening_in s
      \<lparr>opening_root = rt,
       opening_length = len,
       opening_index = idx,
       opening_value = xp,
       opening_path = xp_path\<rparr>"
    and "authenticated_opening_in s
      \<lparr>opening_root = rt,
       opening_length = len,
       opening_index = fri_sibling_index len idx,
       opening_value = xn,
       opening_path = xn_path\<rparr>"
  shows "fri_layer_chunk_authenticated rt len idx chunk s"
  using assms unfolding fri_layer_chunk_authenticated_def by blast

lemma fri_layer_chunk_authenticatedE:
  assumes "fri_layer_chunk_authenticated rt len idx chunk s"
  obtains xp xp_path xn xn_path where
    "fri_layer_opening_chunk len xp xp_path xn xn_path chunk"
    "authenticated_opening_in s
      \<lparr>opening_root = rt,
       opening_length = len,
       opening_index = idx,
       opening_value = xp,
       opening_path = xp_path\<rparr>"
    "authenticated_opening_in s
      \<lparr>opening_root = rt,
       opening_length = len,
       opening_index = fri_sibling_index len idx,
       opening_value = xn,
       opening_path = xn_path\<rparr>"
  using assms unfolding fri_layer_chunk_authenticated_def by blast

lemma fri_layer_chunk_authenticated_matching_values:
  assumes auth: "fri_layer_chunk_authenticated rt len idx chunk s"
    and chunk:
      "fri_layer_opening_chunk len yp yp_path yn yn_path chunk"
  obtains xp_path xn_path where
    "fri_layer_opening_chunk len yp xp_path yn xn_path chunk"
    "authenticated_opening_in s
      \<lparr>opening_root = rt,
       opening_length = len,
       opening_index = idx,
       opening_value = yp,
       opening_path = xp_path\<rparr>"
    "authenticated_opening_in s
      \<lparr>opening_root = rt,
       opening_length = len,
       opening_index = fri_sibling_index len idx,
       opening_value = yn,
       opening_path = xn_path\<rparr>"
proof -
  from auth obtain xp xp_path xn xn_path where
    chunk': "fri_layer_opening_chunk len xp xp_path xn xn_path chunk"
    and xp_auth:
      "authenticated_opening_in s
        \<lparr>opening_root = rt,
         opening_length = len,
         opening_index = idx,
         opening_value = xp,
         opening_path = xp_path\<rparr>"
    and xn_auth:
      "authenticated_opening_in s
        \<lparr>opening_root = rt,
         opening_length = len,
         opening_index = fri_sibling_index len idx,
         opening_value = xn,
         opening_path = xn_path\<rparr>"
    by (rule fri_layer_chunk_authenticatedE)
  have xp_eq: "xp = yp"
    by (rule fri_layer_opening_chunk_values_unique(1)[OF chunk' chunk])
  have xn_eq: "xn = yn"
    by (rule fri_layer_opening_chunk_values_unique(2)[OF chunk' chunk])
  have chunk_y:
    "fri_layer_opening_chunk len yp xp_path yn xn_path chunk"
    using chunk' xp_eq xn_eq by simp
  show ?thesis
    by (rule that[OF chunk_y])
      (use xp_auth xn_auth xp_eq xn_eq in simp_all)
qed

lemma fri_layer_chunk_authenticated_mono:
  assumes auth: "fri_layer_chunk_authenticated rt len idx chunk s"
    and ext: "s \<le> t"
  shows "fri_layer_chunk_authenticated rt len idx chunk t"
  using auth
  unfolding fri_layer_chunk_authenticated_def
  by (meson authenticated_opening_in_mono ext)

lemma fri_mfold_chunks_authenticated_mono:
  assumes auth: "fri_mfold_chunks_authenticated bfs len idx chunks s"
    and ext: "s \<le> t"
  shows "fri_mfold_chunks_authenticated bfs len idx chunks t"
  using auth
  unfolding fri_mfold_chunks_authenticated_def
  by (meson fri_layer_chunk_authenticated_mono ext)

end

end
