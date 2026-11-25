(*  Title:      Soundness_FRI_Weighted_Semantic_Recovery.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_Weighted_Semantic_Recovery
  imports
  "Stark.Soundness_FRI_Weighted_Program_Logging"
  "Evidence_Probability.Guarded_Potential_Accounting"
  "Stark.Soundness_FRI_Correlated_Agreement_Guarded_Rectangles"
begin

setup \<open>Native_Probability_Visibility.restore\<close>

context soundness
begin

definition weighted_semantic_header :: "'f staged_proof_data \<Rightarrow> 'f list" where
  "weighted_semantic_header data = verifier_header_messages
    (staged_trace_root data) (staged_trace_fri_roots data) (staged_trace_final data)
    (staged_alphas data) (staged_degree data) (staged_composition_fri_roots data)
    (staged_composition_final data)"

definition weighted_semantic_header_shape :: "'f staged_proof_data \<Rightarrow> bool" where
  "weighted_semantic_header_shape data \<longleftrightarrow>
    length (staged_trace_fri_roots data) = ceil_log clength \<and>
    length (staged_alphas data) = length spec \<and>
    length (staged_composition_fri_roots data) =
      ceil_log (to_nat (staged_degree data) + 1)"

definition weighted_semantic_indices ::
  "nat \<Rightarrow> nat \<Rightarrow> ('f protocol_hash_input, 'f) fmap \<Rightarrow> 'f staged_proof_data \<Rightarrow> nat set" where
  "weighted_semantic_indices rT rC M data =
    ro_mca_decoded_semantic_query_indices rT rC
      (staged_trace_root data, [], hd (staged_trace_fri_roots data))
      (channel_for_hash_map M) data (channel_for_hash_map M)"

lemma weighted_semantic_header_parse:
  assumes a: "weighted_semantic_header_shape a" and b: "weighted_semantic_header_shape b"
    and eq: "weighted_semantic_header a @ rest = weighted_semantic_header b @ rest'"
  shows "staged_trace_root b = staged_trace_root a \<and>
    staged_trace_fri_roots b = staged_trace_fri_roots a \<and>
    staged_trace_final b = staged_trace_final a \<and>
    staged_alphas b = staged_alphas a \<and>
    staged_degree b = staged_degree a \<and>
    staged_composition_fri_roots b = staged_composition_fri_roots a \<and>
    staged_composition_final b = staged_composition_final a \<and> rest' = rest"
proof -
  let ?s = "adversary_initial_state\<lparr>PTranscript := weighted_semantic_header a @ rest\<rparr>"
  have ha: "verifier_header_transcript ?s (staged_trace_root a)
    (staged_trace_fri_roots a) (staged_trace_final a) (staged_alphas a)
    (staged_degree a) (staged_composition_fri_roots a) (staged_composition_final a) rest"
    using a unfolding weighted_semantic_header_shape_def weighted_semantic_header_def verifier_header_transcript_def
    by simp
  have hb: "verifier_header_transcript ?s (staged_trace_root b)
    (staged_trace_fri_roots b) (staged_trace_final b) (staged_alphas b)
    (staged_degree b) (staged_composition_fri_roots b) (staged_composition_final b) rest'"
    using b eq unfolding weighted_semantic_header_shape_def weighted_semantic_header_def verifier_header_transcript_def
    by simp
  show ?thesis by (rule verifier_header_transcript_unique[OF ha hb])
qed

lemma weighted_semantic_indices_card:
  "card (weighted_semantic_indices rT rC M data) \<le> mca_decoded_semantic_query_index_bound rT rC"
  unfolding weighted_semantic_indices_def by (rule card_ro_mca_decoded_semantic_query_indices)

lemma weighted_semantic_indices_subset:
  "weighted_semantic_indices rT rC M data \<subseteq> query_sample_space"
  unfolding weighted_semantic_indices_def by (rule ro_mca_decoded_semantic_query_indices_subset)

lemma weighted_semantic_indices_header_cong:
  assumes "staged_trace_root a = staged_trace_root b"
    "staged_trace_fri_roots a = staged_trace_fri_roots b"
    "staged_alphas a = staged_alphas b"
    "staged_degree a = staged_degree b"
    "staged_composition_fri_roots a = staged_composition_fri_roots b"
    "staged_composition_final a = staged_composition_final b"
  shows "weighted_semantic_indices rT rC M a = weighted_semantic_indices rT rC M b"
  using assms
  unfolding weighted_semantic_indices_def ro_mca_decoded_semantic_query_indices_def
    ro_actual_query_trace_composition_accepted_indices_def
    first_trace_fri_root_prefix_first_table_def ro_actual_query_composition_candidate_def
  by (auto simp: Let_def)

definition weighted_semantic_ready ::
  "nat \<Rightarrow> nat \<Rightarrow> ('f protocol_hash_input, 'f) fmap \<Rightarrow> 'f \<Rightarrow> nat set \<Rightarrow> bool" where
  "weighted_semantic_ready rT rC M st I \<longleftrightarrow>
    (\<exists>data rest. weighted_semantic_header_shape data \<and> staged_trace_fri_roots data \<noteq> [] \<and>
      ro_absorb_lookup_chain (channel_for_hash_map M) (PState adversary_initial_state)
        (weighted_semantic_header data @ rest) st \<and> I = weighted_semantic_indices rT rC M data)"

lemma weighted_semantic_ready_unique:
  assumes clean: "\<not> hash_map_output_collision (channel_for_hash_map M)"
    and initial: "PState adversary_initial_state \<notin> hash_map_output_values (channel_for_hash_map M)"
    and left: "weighted_semantic_ready rT rC M st I"
    and right: "weighted_semantic_ready rT rC M st J"
  shows "I = J"
proof -
  obtain a ar b br where a: "weighted_semantic_header_shape a" and b: "weighted_semantic_header_shape b"
    and ca: "ro_absorb_lookup_chain (channel_for_hash_map M) (PState adversary_initial_state)
      (weighted_semantic_header a @ ar) st"
    and cb: "ro_absorb_lookup_chain (channel_for_hash_map M) (PState adversary_initial_state)
      (weighted_semantic_header b @ br) st"
    and I: "I = weighted_semantic_indices rT rC M a"
    and J: "J = weighted_semantic_indices rT rC M b"
    using left right unfolding weighted_semantic_ready_def by blast
  have eq: "weighted_semantic_header a @ ar = weighted_semantic_header b @ br"
    by (rule ro_absorb_lookup_chain_injective_if_clean_and_no_initial_target[OF clean initial ca cb])
  note fields = weighted_semantic_header_parse[OF a b eq]
  have "weighted_semantic_indices rT rC M b = weighted_semantic_indices rT rC M a"
    by (rule weighted_semantic_indices_header_cong) (use fields in auto)
  then show ?thesis using I J by simp
qed

lemma weighted_semantic_transport:
  assumes prefix: "prefix = (staged_trace_root data, [], hd (staged_trace_fri_roots data))"
    and su: "s \<le> u" and tu: "t \<le> u"
    and clean: "\<not> hash_map_output_collision s"
    and no_trace: "\<not> hash_map_new_output_hit
      (first_trace_fri_root_prefix_merkle_targets prefix s) s u"
    and no_comp: "\<not> hash_map_new_output_hit
      (ro_actual_query_composition_prefix_targets data t) t u"
  shows "ro_mca_decoded_semantic_query_indices rT rC prefix s data t =
    weighted_semantic_indices rT rC (HashMap u) data"
proof -
  have no_original: "\<not> hash_map_new_output_hit
    (merkle_prefix_path_targets {staged_trace_root data} s) s u"
    and no_first: "\<not> hash_map_new_output_hit
    (merkle_prefix_path_targets {hd (staged_trace_fri_roots data)} s) s u"
    using no_trace clean unfolding prefix first_trace_fri_root_prefix_merkle_targets_def
      merkle_prefix_path_targets_def hash_map_new_output_hit_def by auto
  have same: "\<And>rt n. conceptual_table (channel_for_hash_map (HashMap u)) rt n =
    conceptual_table u rt n"
    by (rule conceptual_table_cong_hash_map) (simp add: channel_for_hash_map_def)
  have original: "conceptual_table s (staged_trace_root data) (scale*clength) =
    conceptual_table (channel_for_hash_map (HashMap u)) (staged_trace_root data) (scale*clength)"
    using conceptual_table_prefix_stable_if_no_target[OF su no_original] same by simp
  have first: "conceptual_table s (hd (staged_trace_fri_roots data)) (scale*clength) =
    conceptual_table (channel_for_hash_map (HashMap u)) (hd (staged_trace_fri_roots data)) (scale*clength)"
    using conceptual_table_prefix_stable_if_no_target[OF su no_first] same by simp
  have comp: "ro_actual_query_composition_candidate data t =
    ro_actual_query_composition_candidate data (channel_for_hash_map (HashMap u))"
  proof (cases "staged_composition_fri_roots data = []")
    case True
    then show ?thesis by (simp add: ro_actual_query_composition_candidate_def)
  next
    case False
    have nt: "\<not> hash_map_new_output_hit
      (merkle_prefix_path_targets {hd (staged_composition_fri_roots data)} t) t u"
      using no_comp False by (simp add: ro_actual_query_composition_prefix_targets_def)
    show ?thesis using conceptual_table_prefix_stable_if_no_target[OF tu nt] same False
      unfolding ro_actual_query_composition_candidate_def by simp
  qed
  show ?thesis
    unfolding weighted_semantic_indices_def ro_mca_decoded_semantic_query_indices_def prefix
      ro_actual_query_trace_composition_accepted_indices_def first_trace_fri_root_prefix_first_table_def
    using original first comp by (auto simp: Let_def)
qed

definition weighted_semantic_hit ::
  "nat \<Rightarrow> nat \<Rightarrow> ('f protocol_hash_input, 'f) fmap \<Rightarrow> 'f \<Rightarrow> 'f \<Rightarrow> bool" where
  "weighted_semantic_hit rT rC M st raw \<longleftrightarrow>
    (\<exists>I. weighted_semantic_ready rT rC M st I \<and> raw \<in> query_index_raw_preimage I)"

lemma weighted_semantic_ready_bounds:
  assumes "weighted_semantic_ready rT rC M st I"
  shows "I \<subseteq> query_sample_space" and "card I \<le> mca_decoded_semantic_query_index_bound rT rC"
  using assms weighted_semantic_indices_subset weighted_semantic_indices_card
  unfolding weighted_semantic_ready_def by blast+

lemma weighted_semantic_hit_fiber:
  assumes clean: "\<not> hash_map_output_collision (channel_for_hash_map M)"
    and initial: "PState adversary_initial_state \<notin> hash_map_output_values (channel_for_hash_map M)"
  shows "card {y. weighted_semantic_hit rT rC M st y} \<le>
    query_raw_preimage_card_envelope (mca_decoded_semantic_query_index_bound rT rC)"
proof (cases "\<exists>I. weighted_semantic_ready rT rC M st I")
  case False
  then show ?thesis unfolding weighted_semantic_hit_def by simp
next
  case True
  then obtain I where ready: "weighted_semantic_ready rT rC M st I" by blast
  have eq: "{y. weighted_semantic_hit rT rC M st y} = query_index_raw_preimage I"
    unfolding weighted_semantic_hit_def using weighted_semantic_ready_unique[OF clean initial ready] ready
    by blast
  have "card (query_index_raw_preimage I) \<le> query_raw_preimage_card_envelope (card I)"
    by (rule card_query_index_raw_preimage_le_query_envelope[OF weighted_semantic_ready_bounds(1)[OF ready]])
  also have "... \<le> query_raw_preimage_card_envelope (mca_decoded_semantic_query_index_bound rT rC)"
    by (rule query_raw_preimage_card_envelope_mono[OF weighted_semantic_ready_bounds(2)[OF ready]])
  finally show ?thesis unfolding eq .
qed

end

context soundness
begin

definition weighted_semantic_interval_targets :: "('f protocol_hash_input, 'f) fmap \<Rightarrow> 'f set" where
  "weighted_semantic_interval_targets M =
    transcript_absorb_input_values M \<union> transcript_absorb_message_values M \<union>
    query_index_state_values M \<union> hash_map_merkle_child_values (channel_for_hash_map M)"

lemma weighted_semantic_interval_targets_card:
  "card (weighted_semantic_interval_targets M) \<le> 5 * card (fmdom' M)"
proof -
  let ?A = "transcript_absorb_input_values M"
  let ?B = "transcript_absorb_message_values M"
  let ?C = "query_index_state_values M"
  let ?D = "hash_map_merkle_child_values (channel_for_hash_map M)"
  have d: "card ?D \<le> 2 * card (fmdom' M)"
    using card_hash_map_merkle_child_values_le[of "channel_for_hash_map M"]
    by (simp add: channel_for_hash_map_def)
  show ?thesis
    using card_Un_le[of ?A ?B] card_Un_le[of "?A \<union> ?B" ?C]
      card_Un_le[of "?A \<union> ?B \<union> ?C" ?D]
      card_transcript_absorb_input_values_le[of M]
      card_transcript_absorb_message_values_le[of M]
      card_query_index_state_values_le[of M] d
    unfolding weighted_semantic_interval_targets_def by linarith
qed

lemma weighted_semantic_absorb_interval_pullback:
  fixes s u :: "'f protocol_channel"
  assumes ext: "s \<le> u"
    and inputs: "transcript_absorb_input_values (HashMap s) \<subseteq> T"
    and no_hit: "\<not> hash_map_new_output_hit T s u"
    and chain: "ro_absorb_lookup_chain u start messages final"
    and target: "final \<in> T"
  shows "ro_absorb_lookup_chain s start messages final"
  using chain target
proof (induction messages arbitrary: final rule: rev_induct)
  case Nil
  then show ?case by simp
next
  case (snoc msg messages)
  obtain mid where prefix: "ro_absorb_lookup_chain u start messages mid"
    and last: "fmlookup (HashMap u) (TranscriptAbsorb mid msg) = Some final"
    using ro_absorb_lookup_chain_snoc[OF snoc.prems(1)] by blast
  have old: "fmlookup (HashMap s) (TranscriptAbsorb mid msg) = Some final"
  proof (cases "fmlookup (HashMap s) (TranscriptAbsorb mid msg)")
    case None
    then have "hash_map_new_output_hit T s u"
      using last snoc.prems(2) unfolding hash_map_new_output_hit_def by blast
    then show ?thesis using no_hit by contradiction
  next
    case (Some z)
    have "fmlookup (HashMap u) (TranscriptAbsorb mid msg) = Some z"
      by (rule hash_extension_lookup[OF Some ext])
    then show ?thesis using last Some by simp
  qed
  have mid: "mid \<in> T"
    using old inputs unfolding transcript_absorb_input_values_def by blast
  have prefix_old: "ro_absorb_lookup_chain s start messages mid"
    by (rule snoc.IH[OF prefix mid])
  have last_old: "ro_absorb_lookup_chain s mid [msg] final" using old by auto
  show ?case by (rule ro_absorb_lookup_chain_append[OF prefix_old last_old])
qed

lemma weighted_semantic_map_cong:
  assumes active: "staged_trace_fri_roots data \<noteq> []"
    and tables: "\<And>rt. rt \<in> set (weighted_semantic_header data) \<Longrightarrow>
      conceptual_table (channel_for_hash_map M) rt (scale*clength) =
      conceptual_table (channel_for_hash_map U) rt (scale*clength)"
  shows "weighted_semantic_indices rT rC M data = weighted_semantic_indices rT rC U data"
proof -
  have original: "conceptual_table (channel_for_hash_map M) (staged_trace_root data) (scale*clength) =
    conceptual_table (channel_for_hash_map U) (staged_trace_root data) (scale*clength)"
    by (rule tables) (simp add: weighted_semantic_header_def verifier_header_messages_def)
  have first: "conceptual_table (channel_for_hash_map M) (hd (staged_trace_fri_roots data)) (scale*clength) =
    conceptual_table (channel_for_hash_map U) (hd (staged_trace_fri_roots data)) (scale*clength)"
    by (rule tables) (use active in \<open>auto simp: weighted_semantic_header_def verifier_header_messages_def\<close>)
  have comp: "ro_actual_query_composition_candidate data (channel_for_hash_map M) =
    ro_actual_query_composition_candidate data (channel_for_hash_map U)"
  proof (cases "staged_composition_fri_roots data = []")
    case True
    then show ?thesis by (simp add: ro_actual_query_composition_candidate_def)
  next
    case False
    have "conceptual_table (channel_for_hash_map M) (hd (staged_composition_fri_roots data)) (scale*clength) =
      conceptual_table (channel_for_hash_map U) (hd (staged_composition_fri_roots data)) (scale*clength)"
      by (rule tables) (use False in \<open>auto simp: weighted_semantic_header_def verifier_header_messages_def\<close>)
    then show ?thesis using False unfolding ro_actual_query_composition_candidate_def by simp
  qed
  show ?thesis
    unfolding weighted_semantic_indices_def ro_mca_decoded_semantic_query_indices_def
      ro_actual_query_trace_composition_accepted_indices_def first_trace_fri_root_prefix_first_table_def
    using original first comp by (auto simp: Let_def)
qed

end

end
