(*  Title:      Soundness_Core_Events.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_Core_Events
  imports
  "FRI_Mathematics.Modulo_Arithmetic"
  "Stark.Soundness_Core_Base" "Deterministic_Evidence.Finite_Map_Evidence"
begin

context soundness
begin

definition verifier_header_messages
  :: "'f \<Rightarrow> 'f list \<Rightarrow> 'f \<Rightarrow> 'f list \<Rightarrow> 'f \<Rightarrow>
      'f list \<Rightarrow> 'f \<Rightarrow> 'f list"
  where
    "verifier_header_messages fr f_fri_roots f_final as dg composition_fri_roots final =
      [fr] @ f_fri_roots @ [f_final] @ as @ [dg] @
      composition_fri_roots @ [final]"

definition verifier_header_transcript
  :: "('f, 'a) protocol_channel_scheme \<Rightarrow> 'f \<Rightarrow> 'f list \<Rightarrow> 'f \<Rightarrow>
      'f list \<Rightarrow> 'f \<Rightarrow> 'f list \<Rightarrow> 'f \<Rightarrow> 'f list \<Rightarrow> bool"
  where
    "verifier_header_transcript s fr f_fri_roots f_final as dg
      composition_fri_roots final rest \<longleftrightarrow>
      PTranscript s =
        verifier_header_messages fr f_fri_roots f_final as dg
          composition_fri_roots final @ rest \<and>
      length f_fri_roots = ceil_log clength \<and>
      length as = length spec \<and>
      length composition_fri_roots = ceil_log (to_nat dg + 1)"

definition hash_map_output_collision
  :: "('f, 'a) protocol_channel_scheme \<Rightarrow> bool"
  where
    "hash_map_output_collision s \<longleftrightarrow>
      (\<exists>(x :: 'f protocol_hash_input) (y :: 'f protocol_hash_input) z.
        x \<noteq> y \<and>
        fmlookup (HashMap s) x = Some z \<and>
        fmlookup (HashMap s) y = Some z)"

definition hash_map_output_values
  :: "('f, 'a) protocol_channel_scheme \<Rightarrow> 'f set"
  where
    "hash_map_output_values s =
      {z. \<exists>x :: 'f protocol_hash_input. fmlookup (HashMap s) x = Some z}"

lemma hash_map_output_values_verifier_initial_state[simp]:
  "hash_map_output_values (verifier_initial_state tr) = {}"
  unfolding hash_map_output_values_def by simp

lemma hash_map_output_collisionI:
  fixes x y :: "'f protocol_hash_input"
  assumes "x \<noteq> y"
    and "fmlookup (HashMap s) x = Some z"
    and "fmlookup (HashMap s) y = Some z"
  shows "hash_map_output_collision s"
  using assms unfolding hash_map_output_collision_def by blast

lemma hash_map_output_valuesI:
  fixes x :: "'f protocol_hash_input"
  assumes "fmlookup (HashMap s) x = Some z"
  shows "z \<in> hash_map_output_values s"
  using assms unfolding hash_map_output_values_def by blast

lemma hash_map_output_values_fmran:
  "hash_map_output_values s = fmran' (HashMap s)"
  by (auto simp: hash_map_output_values_def fmlookup_ran'_iff)

lemma hash_map_output_values_alt_def:
  "hash_map_output_values s =
    (\<lambda>x. the (fmlookup (HashMap s) x)) ` fmdom' (HashMap s)"
  unfolding hash_map_output_values_fmran
  by (rule fmap_range_image)

lemma card_hash_map_output_values_le_fmdom:
  "card (hash_map_output_values s) \<le> card (fmdom' (HashMap s))"
  unfolding hash_map_output_values_alt_def
  by (rule card_image_le) simp

lemma card_hash_map_output_values_after_update_le:
  fixes x :: "'f protocol_hash_input"
  shows
    "card (hash_map_output_values
      (s\<lparr>HashMap := fmupd x y (HashMap s)\<rparr>)) \<le>
      Suc (card (hash_map_output_values s))"
  using fmap_range_update_card_le[of x y "HashMap s"]
  by (simp add: hash_map_output_values_fmran)

lemma hash_map_output_collision_after_fresh_updateD:
  fixes x :: "'f protocol_hash_input"
  assumes clean: "\<not> hash_map_output_collision s"
    and fresh: "fmlookup (HashMap s) x = None"
    and collision:
      "hash_map_output_collision
        (s\<lparr>HashMap := fmupd x y (HashMap s)\<rparr>)"
  shows "y \<in> hash_map_output_values s"
  using clean collision
  unfolding hash_map_output_collision_def hash_map_output_values_def
  by (force split: if_splits)

lemma no_hash_map_output_collision_after_known_update:
  fixes x :: "'f protocol_hash_input"
  assumes clean: "\<not> hash_map_output_collision s"
    and known: "fmlookup (HashMap s) x = Some y"
  shows "\<not> hash_map_output_collision
    (s\<lparr>HashMap := fmupd x y (HashMap s)\<rparr>)"
proof -
  have same: "fmupd x y (HashMap s) = HashMap s"
    by (rule fmap_ext) (use known in auto)
  show ?thesis using clean
    by (simp add: hash_map_output_collision_def same)
qed

lemma hash_default_event:
  fixes B :: "'f set"
  shows "Sigma_Algebra.measure (measure_pmf (hash_default :: 'f pmf)) B = real (card B) / real size"
  by (simp add: hash_default_def measure_pmf_of_set size_card)

lemma hash_dist_fresh_event:
  fixes x :: "'f protocol_hash_input" and s :: "('f,'a) protocol_channel_scheme"
  assumes fresh: "fmlookup (HashMap s) x = None"
  shows "Sigma_Algebra.measure (measure_pmf (hash_dist x s)) B = real (card B) / real size"
  using fresh by (simp add: hash_dist_def option_default_dist_def hash_default_event)

lemma hash_dist_fresh_indicator:
  fixes x :: "'f protocol_hash_input" and s :: "('f,'a) protocol_channel_scheme"
  assumes fresh: "fmlookup (HashMap s) x = None"
  shows "nn_integral (measure_pmf (hash_dist x s)) (\<lambda>y. if y\<in>B then 1 else 0) =
    ennreal (real (card B) / real size)"
proof -
  have eq: "(\<lambda>y. if y\<in>B then (1::ennreal) else 0) = indicator B"
    by (auto simp: fun_eq_iff indicator_def)
  show ?thesis unfolding eq
    by (simp add: measure_pmf.emeasure_eq_measure hash_dist_fresh_event[OF fresh])
qed





lemma wp_receive_counted_tagged_random_field_element_fresh_set:
  fixes s :: "('f, 'a) protocol_channel_scheme"
  assumes fresh: "fmlookup (HashMap s) (tag (counter s) (PState s)) = None"
  shows "wp_event (protocol_receive_counted_tagged_random_field_element counter bump tag)
    (\<lambda>out. case out of None \<Rightarrow> False | Some (y,_) \<Rightarrow> y\<in>B) s =
    real (card B) / real size"
proof -
  have "ennreal (wp_event (protocol_receive_counted_tagged_random_field_element counter bump tag)
      (\<lambda>out. case out of None \<Rightarrow> False | Some (y,_) \<Rightarrow> y\<in>B) s) =
      ennreal (real (card B) / real size)"
    unfolding wp_event_expectation protocol_receive_counted_tagged_random_field_element_def
    by (simp add: wpsimps hash_dist_fresh_indicator[OF fresh])
  then show ?thesis by simp
qed

lemma wp_receive_query_index_challenge_fresh_set:
  fixes s :: "('f, 'a) protocol_channel_scheme"
  assumes fresh:
    "fmlookup (HashMap s) (QueryIndexChallenge (PQueryCounter s) (PState s)) = None"
  shows
    "wp_event receive_query_index_challenge
      (\<lambda>out. case out of None \<Rightarrow> False | Some (y, _) \<Rightarrow> y \<in> B) s =
      real (card B) / real size"
  unfolding receive_query_index_challenge_def
  by (rule wp_receive_counted_tagged_random_field_element_fresh_set
      [where counter=PQueryCounter
        and bump="\<lambda>s. s\<lparr>PQueryCounter := Suc (PQueryCounter s)\<rparr>"
        and tag=QueryIndexChallenge and B=B and s=s, OF fresh])

definition query_index_raw_preimage :: "nat set \<Rightarrow> 'f set"
  where
    "query_index_raw_preimage B =
      {raw. index (to_nat raw) \<in> B}"

definition query_index_nat_preimage :: "nat set \<Rightarrow> nat set"
  where
    "query_index_nat_preimage B =
      {n \<in> range to_nat. n mod query_sample_space_size \<in> B}"

lemma query_index_raw_preimage_image_to_nat:
  "to_nat ` query_index_raw_preimage B = query_index_nat_preimage B"
  unfolding query_index_raw_preimage_def query_index_nat_preimage_def
    index_def query_sample_space_size_def
  by auto

lemma card_query_index_raw_preimage_eq_nat_preimage:
  "card (query_index_raw_preimage B) = card (query_index_nat_preimage B)"
proof -
  have inj: "inj_on to_nat (query_index_raw_preimage B)"
    using to_nat_inj by (rule inj_on_subset) simp
  have "card (query_index_raw_preimage B) =
      card (to_nat ` query_index_raw_preimage B)"
    by (rule card_image[symmetric, OF inj])
  also have "... = card (query_index_nat_preimage B)"
    unfolding query_index_raw_preimage_image_to_nat ..
  finally show ?thesis .
qed

definition query_decommitment_transcript_length :: "nat \<Rightarrow> nat"
  where
    "query_decommitment_transcript_length idx =
      length (powers_scaled idx) * (1 + floor_log (clength * scale))"

definition query_decommitment_transcript
  :: "nat \<Rightarrow> 'f list \<Rightarrow> 'f list list \<Rightarrow> 'f list \<Rightarrow> bool"
  where
    "query_decommitment_transcript idx leaves paths chunk \<longleftrightarrow>
      length leaves = length (powers_scaled idx) \<and>
      length paths = length (powers_scaled idx) \<and>
      chunk = List.concat
        (map (\<lambda>(leaf, path).
        [leaf] @ path) (zip leaves paths)) \<and>
      (\<forall>path \<in> set paths. length path = floor_log (clength * scale))"

lemma query_decommitment_transcript_length:
  assumes "query_decommitment_transcript idx leaves paths chunk"
  shows "length chunk = query_decommitment_transcript_length idx"
proof -
  have singleton_append: "(\<lambda>leaf path. [leaf] @ path) = ((#) :: 'f \<Rightarrow> 'f list \<Rightarrow> 'f list)"
    by (intro ext) simp
  from assms have leaves_len: "length leaves = length (powers_scaled idx)"
    and paths_len: "length paths = length (powers_scaled idx)"
    and chunk: "chunk = List.concat
      (map (\<lambda>(leaf,path). [leaf] @ path) (zip leaves paths))"
    and path_lens: "\<forall>path \<in> set paths. length path = floor_log (clength * scale)"
    unfolding query_decommitment_transcript_def by (auto simp: singleton_append)
  have block_lengths:
      "map (length \<circ> (\<lambda>(leaf,path). [leaf] @ path)) (zip leaves paths) =
       map (\<lambda>_. 1 + floor_log (clength * scale)) (zip leaves paths)"
    by (rule map_cong)
      (use path_lens in \<open>auto simp: o_def dest: set_zip_rightD split: prod.splits\<close>)
  show ?thesis
    using leaves_len paths_len
    unfolding chunk query_decommitment_transcript_length_def
    by (simp add: length_concat block_lengths
      map_replicate_const sum_list_replicate)
qed

definition fri_layer_opening_chunk
  :: "nat \<Rightarrow> 'f \<Rightarrow> 'f list \<Rightarrow> 'f \<Rightarrow> 'f list \<Rightarrow> 'f list \<Rightarrow> bool"
  where
    "fri_layer_opening_chunk len xp xp_path xn xn_path chunk \<longleftrightarrow>
      length xp_path = floor_log len \<and>
      length xn_path = floor_log len \<and>
      chunk = [xp] @ xp_path @ [xn] @ xn_path"

lemma fri_layer_opening_chunk_length:
  assumes "fri_layer_opening_chunk len xp xp_path xn xn_path chunk"
  shows "length chunk = 2 + 2 * floor_log len"
  using assms unfolding fri_layer_opening_chunk_def by simp

fun fri_layers_transcript_length :: "nat \<Rightarrow> nat \<Rightarrow> nat"
  where
    "fri_layers_transcript_length 0 len = 0"
  | "fri_layers_transcript_length (Suc n) len =
      2 + 2 * floor_log len + fri_layers_transcript_length n (len div 2)"

fun fri_layer_lengths :: "nat \<Rightarrow> nat \<Rightarrow> nat list"
  where
    "fri_layer_lengths 0 len = []"
  | "fri_layer_lengths (Suc n) len = len # fri_layer_lengths n (len div 2)"

fun fri_layer_indices :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list"
  where
    "fri_layer_indices 0 idx len = []"
  | "fri_layer_indices (Suc n) idx len =
      idx # fri_layer_indices n (idx mod (len div 2)) (len div 2)"

lemma fri_layer_lengths_dyadic:
  "fri_layer_lengths n len = dyadic_layer_lengths n len"
  by (induction n arbitrary: len) simp_all

lemma fri_layer_indices_dyadic:
  "fri_layer_indices n idx len = dyadic_layer_indices n idx len"
  by (induction n arbitrary: idx len) simp_all

definition fri_sibling_index :: "nat \<Rightarrow> nat \<Rightarrow> nat"
  where "fri_sibling_index len idx = (idx + len div 2) mod len"

definition fri_fold_denominator :: "'f \<Rightarrow> nat \<Rightarrow> 'f"
  where "fri_fold_denominator x pw = 2 * x ^ pw"

definition fri_fold_value :: "'f \<Rightarrow> 'f \<Rightarrow> 'f \<Rightarrow> 'f \<Rightarrow> 'f"
  where
    "fri_fold_value b xp xn denom =
      (xp + xn) div 2 + b * ((xp - xn) div denom)"

lemma length_fri_layer_lengths[simp]:
  "length (fri_layer_lengths n len) = n"
  unfolding fri_layer_lengths_dyadic fri_layer_indices_dyadic
  by (rule length_dyadic_layer_lengths)

definition fri_layers_transcript
  :: "nat \<Rightarrow> nat \<Rightarrow> 'f list list \<Rightarrow> 'f list \<Rightarrow> bool"
  where
    "fri_layers_transcript n len layer_chunks chunk \<longleftrightarrow>
      length layer_chunks = n \<and>
      chunk = List.concat layer_chunks \<and>
      (\<forall>(layer_len, layer_chunk) \<in> set (zip (fri_layer_lengths n len) layer_chunks).
        \<exists>xp xp_path xn xn_path.
          fri_layer_opening_chunk layer_len xp xp_path xn xn_path layer_chunk)"

lemma fri_layers_transcript_length:
  assumes "fri_layers_transcript n len layer_chunks chunk"
  shows "length chunk = fri_layers_transcript_length n len"
  using assms
proof (induction n arbitrary: len layer_chunks chunk)
  case 0
  then show ?case
    unfolding fri_layers_transcript_def by simp
next
  case (Suc n)
  from Suc.prems have len_chunks:
    "length layer_chunks = Suc n"
    and chunk_eq: "chunk = List.concat layer_chunks"
    and openings:
      "\<forall>(layer_len, layer_chunk) \<in>
        set (zip (fri_layer_lengths (Suc n) len) layer_chunks).
        \<exists>xp xp_path xn xn_path.
          fri_layer_opening_chunk layer_len xp xp_path xn xn_path
            layer_chunk"
    unfolding fri_layers_transcript_def by simp_all
  obtain first rest where chunks_eq: "layer_chunks = first # rest"
    using len_chunks by (cases layer_chunks) auto
  from openings obtain xp xp_path xn xn_path where first_open:
    "fri_layer_opening_chunk len xp xp_path xn xn_path first"
    unfolding chunks_eq by auto
  have rest_layers:
    "fri_layers_transcript n (len div 2) rest (List.concat rest)"
    unfolding fri_layers_transcript_def
  proof (intro conjI)
    show "length rest = n"
      using len_chunks unfolding chunks_eq by simp
  next
    show "List.concat rest = List.concat rest"
      by simp
  next
    show "\<forall>(layer_len, layer_chunk) \<in>
        set (zip (fri_layer_lengths n (len div 2)) rest).
        \<exists>xp xp_path xn xn_path.
          fri_layer_opening_chunk layer_len xp xp_path xn xn_path
            layer_chunk"
      using openings unfolding chunks_eq by auto
  qed
  have "length chunk = length first + length (List.concat rest)"
    unfolding chunk_eq chunks_eq by simp
  also have "... =
      (2 + 2 * floor_log len) +
        fri_layers_transcript_length n (len div 2)"
    using fri_layer_opening_chunk_length[OF first_open]
      Suc.IH[OF rest_layers] by simp
  finally show ?case
    by simp
qed

lemma fri_layers_transcript_nth_opening:
  assumes layers: "fri_layers_transcript n len layer_chunks chunk"
    and j_bound: "j < n"
  obtains xp xp_path xn xn_path
  where "fri_layer_opening_chunk (fri_layer_lengths n len ! j)
    xp xp_path xn xn_path (layer_chunks ! j)"
proof -
  have len_chunks: "length layer_chunks = n"
    using layers unfolding fri_layers_transcript_def by simp
  have pair_in:
    "(fri_layer_lengths n len ! j, layer_chunks ! j) \<in>
      set (zip (fri_layer_lengths n len) layer_chunks)"
  proof -
    have j_zip:
      "j < length (zip (fri_layer_lengths n len) layer_chunks)"
      using j_bound len_chunks by simp
    have "zip (fri_layer_lengths n len) layer_chunks ! j =
        (fri_layer_lengths n len ! j, layer_chunks ! j)"
      using j_bound len_chunks by simp
    then show ?thesis
      using nth_mem[OF j_zip] by metis
  qed
  then obtain xp xp_path xn xn_path where
    "fri_layer_opening_chunk (fri_layer_lengths n len ! j)
      xp xp_path xn xn_path (layer_chunks ! j)"
    using layers unfolding fri_layers_transcript_def by blast
  then show ?thesis
    by (rule that)
qed

definition verifier_query_round_transcript_length
  :: "nat \<Rightarrow> 'f list \<Rightarrow> 'f list \<Rightarrow> nat"
  where
    "verifier_query_round_transcript_length idx f_fri_roots composition_fri_roots =
      query_decommitment_transcript_length idx +
      fri_layers_transcript_length (length f_fri_roots) (clength * scale) +
      fri_layers_transcript_length (length composition_fri_roots) (clength * scale)"

definition verifier_query_round_chunk
  :: "nat \<Rightarrow> 'f list \<Rightarrow> 'f list \<Rightarrow> 'f list \<Rightarrow> bool"
  where
    "verifier_query_round_chunk idx f_fri_roots composition_fri_roots chunk \<longleftrightarrow>
      (\<exists>query_chunk trace_fri_chunk composition_fri_chunk
          leaves paths trace_layer_chunks composition_layer_chunks.
        chunk = query_chunk @ trace_fri_chunk @ composition_fri_chunk \<and>
        query_decommitment_transcript idx leaves paths query_chunk \<and>
        fri_layers_transcript (length f_fri_roots) (clength * scale)
          trace_layer_chunks trace_fri_chunk \<and>
        fri_layers_transcript (length composition_fri_roots) (clength * scale)
          composition_layer_chunks composition_fri_chunk)"

lemma verifier_query_round_chunk_length:
  assumes "verifier_query_round_chunk idx f_fri_roots composition_fri_roots chunk"
  shows
    "length chunk =
      verifier_query_round_transcript_length idx f_fri_roots
        composition_fri_roots"
proof -
  from assms obtain query_chunk trace_fri_chunk composition_fri_chunk
      leaves paths trace_layer_chunks composition_layer_chunks where
    chunk_eq: "chunk = query_chunk @ trace_fri_chunk @ composition_fri_chunk"
    and query:
      "query_decommitment_transcript idx leaves paths query_chunk"
    and trace:
      "fri_layers_transcript (length f_fri_roots) (clength * scale)
        trace_layer_chunks trace_fri_chunk"
    and composition:
      "fri_layers_transcript (length composition_fri_roots) (clength * scale)
        composition_layer_chunks composition_fri_chunk"
    unfolding verifier_query_round_chunk_def by blast
  show ?thesis
    unfolding chunk_eq verifier_query_round_transcript_length_def
    using query_decommitment_transcript_length[OF query]
      fri_layers_transcript_length[OF trace]
      fri_layers_transcript_length[OF composition]
    by simp
qed

definition query_round_fri_layer_transcripts
  :: "nat \<Rightarrow> 'f list \<Rightarrow> 'f list \<Rightarrow> 'f list \<Rightarrow>
      'f list list \<Rightarrow> 'f list list \<Rightarrow> bool"
  where
    "query_round_fri_layer_transcripts idx trace_roots composition_roots
      chunk trace_layer_chunks composition_layer_chunks \<longleftrightarrow>
      (\<exists>query_chunk trace_fri_chunk composition_fri_chunk leaves paths.
        chunk = query_chunk @ trace_fri_chunk @ composition_fri_chunk \<and>
        query_decommitment_transcript idx leaves paths query_chunk \<and>
        fri_layers_transcript (length trace_roots) (clength * scale)
          trace_layer_chunks trace_fri_chunk \<and>
        fri_layers_transcript (length composition_roots) (clength * scale)
          composition_layer_chunks composition_fri_chunk)"

lemma verifier_query_round_chunk_fri_layer_transcriptsE:
  assumes "verifier_query_round_chunk idx trace_roots composition_roots chunk"
  obtains trace_layer_chunks composition_layer_chunks
  where "query_round_fri_layer_transcripts idx trace_roots composition_roots
    chunk trace_layer_chunks composition_layer_chunks"
  using assms
  unfolding verifier_query_round_chunk_def query_round_fri_layer_transcripts_def
  by blast

end

end
