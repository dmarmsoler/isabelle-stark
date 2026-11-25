(*  Title:      Soundness_FRI_Weighted_Adaptive_Families.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_Weighted_Adaptive_Families
  imports
  "Stark.Soundness_FRI_Weighted_Finite_Candidates"
begin

context soundness
begin

lemma ea_header_fields_at_prefix_unique:
  assumes clean: "\<not>hash_map_output_collision (channel_for_hash_map M)"
    and initial: "PState adversary_initial_state \<notin> hash_map_output_values (channel_for_hash_map M)"
    and shape: "weighted_semantic_header_shape a" "weighted_semantic_header_shape b"
    and chains:
      "ro_absorb_lookup_chain (channel_for_hash_map M) (PState adversary_initial_state)
        (weighted_semantic_header a @ ar) st"
      "ro_absorb_lookup_chain (channel_for_hash_map M) (PState adversary_initial_state)
        (weighted_semantic_header b @ br) st"
  shows "staged_trace_root b=staged_trace_root a \<and>
    staged_trace_fri_roots b=staged_trace_fri_roots a \<and>
    staged_trace_final b=staged_trace_final a \<and>
    staged_alphas b=staged_alphas a \<and> staged_degree b=staged_degree a \<and>
    staged_composition_fri_roots b=staged_composition_fri_roots a \<and>
    staged_composition_final b=staged_composition_final a \<and> br=ar"
proof -
  have eq: "weighted_semantic_header a @ ar=weighted_semantic_header b @ br"
    by (rule ro_absorb_lookup_chain_injective_if_clean_and_no_initial_target[OF clean initial chains])
  show ?thesis by (rule weighted_semantic_header_parse[OF shape eq])
qed

lemma ea_route_roots_cong:
  assumes roots: "map snd ffs=map snd ffs'" "map snd cfs=map snd cfs'"
  shows "pair_route_fiber S rt ffs cfs start u v =
    pair_route_fiber S rt ffs' cfs' start u v"
  unfolding pair_route_fiber_def
  by (simp only: serial_round_roots_cong[OF roots])

end

context soundness
begin

lemma ab_old_query_target:
  assumes "fmlookup M (QueryIndexChallenge j v)=Some x"
  shows "v\<in>weighted_semantic_interval_targets M"
  using assms unfolding weighted_semantic_interval_targets_def query_index_state_values_def by blast

lemma ab_chain_start_target:
  assumes "ro_absorb_lookup_chain (channel_for_hash_map M) start xs v"
    and "v\<in>weighted_semantic_interval_targets M"
  shows "start\<in>weighted_semantic_interval_targets M"
  using assms
  by (cases xs) (auto simp: channel_for_hash_map_def
    weighted_semantic_interval_targets_def transcript_absorb_input_values_def)

lemma ab_no_old_child_connection:
  assumes ext: "channel_for_hash_map M\<le>channel_for_hash_map U"
    and nt: "\<not>hash_map_new_output_hit (weighted_semantic_interval_targets M)
      (channel_for_hash_map M) (channel_for_hash_map U)"
    and new: "start\<notin>weighted_semantic_interval_targets M"
    and route: "ro_absorb_lookup_chain (channel_for_hash_map U) start xs v"
  shows "fmlookup M (QueryIndexChallenge j v)=None"
proof (rule ccontr)
  assume "fmlookup M (QueryIndexChallenge j v)\<noteq>None"
  then obtain x where cached: "fmlookup M (QueryIndexChallenge j v)=Some x" by auto
  have target: "v\<in>weighted_semantic_interval_targets M" by (rule ab_old_query_target[OF cached])
  have inputs: "transcript_absorb_input_values (HashMap (channel_for_hash_map M))
    \<subseteq>weighted_semantic_interval_targets M"
    unfolding weighted_semantic_interval_targets_def channel_for_hash_map_def by auto
  have old: "ro_absorb_lookup_chain (channel_for_hash_map M) start xs v"
    by (rule weighted_semantic_absorb_interval_pullback[OF ext inputs nt route target])
  show False using ab_chain_start_target[OF old target] new by contradiction
qed

lemma ab_stored_endpoint_chain_recovery:
  assumes ext: "channel_for_hash_map M\<le>channel_for_hash_map U"
    and clean: "\<not>hash_map_output_collision (channel_for_hash_map U)"
    and stored: "fmlookup M k=Some start"
    and nt: "\<not>hash_map_new_output_hit (weighted_semantic_interval_targets M)
      (channel_for_hash_map M) (channel_for_hash_map U)"
    and chain: "ro_absorb_lookup_chain (channel_for_hash_map U) initial xs start"
  shows "ro_absorb_lookup_chain (channel_for_hash_map M) initial xs start"
proof (cases xs rule: rev_cases)
  case Nil
  then show ?thesis using chain by simp
next
  case (snoc ys msg)
  obtain mid where before: "ro_absorb_lookup_chain (channel_for_hash_map U) initial ys mid"
    and last: "fmlookup U (TranscriptAbsorb mid msg)=Some start"
    using ro_absorb_lookup_chain_snoc[OF chain[unfolded snoc]]
    by (auto simp: channel_for_hash_map_def)
  have oldlookup: "fmlookup (HashMap (channel_for_hash_map M)) k=Some start"
    using stored by (simp add: channel_for_hash_map_def)
  have keep: "fmlookup U k=Some start"
    using hash_extension_lookup[OF oldlookup ext] by (simp add: channel_for_hash_map_def)
  have key: "k=TranscriptAbsorb mid msg"
    using clean keep last unfolding hash_map_output_collision_def channel_for_hash_map_def
    by auto
  have oldlast: "fmlookup M (TranscriptAbsorb mid msg)=Some start" using stored key by simp
  have target: "mid\<in>weighted_semantic_interval_targets M"
    using oldlast unfolding weighted_semantic_interval_targets_def transcript_absorb_input_values_def by blast
  have inputs: "transcript_absorb_input_values (HashMap (channel_for_hash_map M))
    \<subseteq>weighted_semantic_interval_targets M"
    unfolding weighted_semantic_interval_targets_def channel_for_hash_map_def by auto
  have oldbefore: "ro_absorb_lookup_chain (channel_for_hash_map M) initial ys mid"
    by (rule weighted_semantic_absorb_interval_pullback[OF ext inputs nt before target])
  show ?thesis unfolding snoc
    using ro_absorb_lookup_chain_append[OF oldbefore, of "[msg]" start] oldlast
    by (simp add: channel_for_hash_map_def)
qed

end

datatype 'a ap_family = AP_Family "'a set" 'a "('a\<times>'a) list" "('a\<times>'a) list" 'a nat

context soundness
begin

fun ap_valid where
  "ap_valid rT rC (AP_Family S rt ffs cfs start j,acc) =
    (ep_mass S\<le>ro_mca_weighted_semantic_base rT rC \<and> fc_valid S acc)"

end

context soundness
begin

definition as_header where
  "as_header M start data \<longleftrightarrow> weighted_semantic_header_shape data \<and> staged_trace_fri_roots data\<noteq>[] \<and>
    (\<exists>rest. ro_absorb_lookup_chain (channel_for_hash_map M) (PState adversary_initial_state)
      (weighted_semantic_header data@rest) start)"

definition as_data where
  "as_data M start = (SOME data. as_header M start data)"

lemma as_data_header:
  "(\<exists>data. as_header M start data) \<Longrightarrow> as_header M start (as_data M start)"
  unfolding as_data_def by (rule someI_ex)

text \<open>The canonical header fields have one earlier owner. Historical names
remain available to the portfolio clients.\<close>

end

setup \<open>Sign.root_path #> Sign.add_path "Soundness_FRI_Weighted_Challenge_Portfolio"\<close>
context soundness
begin

definition cch_fields where
 "cch_fields data=(staged_trace_root data, staged_trace_fri_roots data,
   staged_trace_final data, staged_alphas data, staged_degree data,
   staged_composition_fri_roots data, staged_composition_final data)"

lemma cch_canonical_fields:
 assumes clean: "\<not>hash_map_output_collision (channel_for_hash_map M)"
   and initial: "PState adversary_initial_state\<notin>hash_map_output_values(channel_for_hash_map M)"
   and header: "as_header M start data"
 shows "cch_fields (as_data M start)=cch_fields data"
proof -
 have chosen: "as_header M start (as_data M start)"
   by (rule as_data_header) (use header in blast)
 obtain ar br where ashape: "weighted_semantic_header_shape data"
   and bshape: "weighted_semantic_header_shape(as_data M start)"
   and a: "ro_absorb_lookup_chain (channel_for_hash_map M) (PState adversary_initial_state)
     (weighted_semantic_header data@ar) start"
   and b: "ro_absorb_lookup_chain (channel_for_hash_map M) (PState adversary_initial_state)
     (weighted_semantic_header(as_data M start)@br) start"
   using header chosen unfolding as_header_def by blast
 show ?thesis using ea_header_fields_at_prefix_unique[OF clean initial ashape bshape a b]
   by (simp add: cch_fields_def)
qed

end

setup \<open>Sign.root_path #> Sign.add_path "Soundness_FRI_Weighted_Adaptive_Families"\<close>
context soundness
begin

lemma as_header_no_merkle_target_hit:
  assumes nt: "\<not>hash_map_new_output_hit (weighted_semantic_interval_targets M)
      (channel_for_hash_map M) (channel_for_hash_map U)"
    and header: "as_header M start data"
    and roots: "R\<subseteq>set(weighted_semantic_header data)"
  shows "\<not>hash_map_new_output_hit (merkle_prefix_path_targets R (channel_for_hash_map M))
    (channel_for_hash_map M) (channel_for_hash_map U)"
proof -
  obtain rest where chain: "ro_absorb_lookup_chain (channel_for_hash_map M)
    (PState adversary_initial_state) (weighted_semantic_header data@rest) start"
    using header unfolding as_header_def by blast
  have messages: "set(weighted_semantic_header data)\<subseteq>transcript_absorb_message_values M"
    using ro_absorb_lookup_chain_messages_subset[OF chain] by auto
  have sub: "merkle_prefix_path_targets R (channel_for_hash_map M)\<subseteq>weighted_semantic_interval_targets M"
    using messages roots unfolding merkle_prefix_path_targets_def weighted_semantic_interval_targets_def by blast
  show ?thesis using hash_map_new_output_hit_subset[OF sub] nt by blast
qed

definition as_family where
  "as_family rT rC M start j =
    AP_Family {raw. weighted_semantic_hit rT rC M start raw}
      (staged_trace_root (as_data M start))
      (map (\<lambda>root. ((0::'f),root)) (staged_trace_fri_roots (as_data M start)))
      (map (\<lambda>root. ((0::'f),root)) (staged_composition_fri_roots (as_data M start))) start j"

definition as_birth where
  "as_birth rT rC j e = (case e of (M,k,start) \<Rightarrow> (case k of TranscriptAbsorb pred msg \<Rightarrow>
    let V=fmupd k start M in
    if fmlookup M k=None \<and> \<not>hash_map_output_collision (channel_for_hash_map V) \<and>
      PState adversary_initial_state\<notin>hash_map_output_values (channel_for_hash_map V) \<and>
      (\<exists>data. as_header V start data)
    then Some (as_family rT rC V start j) else None
    | _ \<Rightarrow> None))"

lemma as_family_valid:
  assumes clean: "\<not>hash_map_output_collision (channel_for_hash_map M)"
    and initial: "PState adversary_initial_state\<notin>hash_map_output_values (channel_for_hash_map M)"
  shows "ap_valid rT rC (as_family rT rC M start j,FC_Pre {} {})"
proof -
  have mass: "ep_mass {raw. weighted_semantic_hit rT rC M start raw}\<le>ro_mca_weighted_semantic_base rT rC"
    unfolding ep_mass_def by (rule real_nat_divide_right_mono[OF weighted_semantic_hit_fiber[OF clean initial]])
  show ?thesis using mass by (simp add: as_family_def fc_valid_def)
qed

lemma as_birth_valid:
  "as_birth rT rC j e=Some f \<Longrightarrow> ap_valid rT rC (f,FC_Pre {} {})"
  unfolding as_birth_def using as_family_valid
  by (auto simp: Let_def split: prod.splits protocol_hash_input.splits if_splits)

lemma as_header_recovery:
  assumes ext: "channel_for_hash_map M\<le>channel_for_hash_map U"
    and clean: "\<not>hash_map_output_collision (channel_for_hash_map U)"
    and stored: "fmlookup M k=Some start"
    and nt: "\<not>hash_map_new_output_hit (weighted_semantic_interval_targets M)
      (channel_for_hash_map M) (channel_for_hash_map U)"
    and header: "as_header U start data"
  shows "as_header M start data"
  using header ab_stored_endpoint_chain_recovery[OF ext clean stored nt]
  unfolding as_header_def by blast

lemma as_header_roots_targets:
  assumes header: "as_header M start data"
  shows "causal_route_roots (staged_trace_root data)
    (map (\<lambda>root. ((0::'f),root)) (staged_trace_fri_roots data))
    (map (\<lambda>root. ((0::'f),root)) (staged_composition_fri_roots data)) \<subseteq>weighted_semantic_interval_targets M"
proof -
  obtain rest where chain: "ro_absorb_lookup_chain (channel_for_hash_map M)
    (PState adversary_initial_state) (weighted_semantic_header data@rest) start"
    using header unfolding as_header_def by blast
  have messages: "set (weighted_semantic_header data)\<subseteq>transcript_absorb_message_values M"
    using ro_absorb_lookup_chain_messages_subset[OF chain] by auto
  show ?thesis using messages
    unfolding causal_route_roots_def weighted_semantic_header_def verifier_header_messages_def
      weighted_semantic_interval_targets_def by auto
qed

lemma as_clean_prefix:
  assumes ext: "channel_for_hash_map M\<le>channel_for_hash_map U"
    and clean: "\<not>hash_map_output_collision (channel_for_hash_map U)"
    and initial: "PState adversary_initial_state\<notin>hash_map_output_values (channel_for_hash_map U)"
  shows "\<not>hash_map_output_collision (channel_for_hash_map M)"
    "PState adversary_initial_state\<notin>hash_map_output_values (channel_for_hash_map M)"
proof -
  have keep: "\<And>k x. fmlookup M k=Some x \<Longrightarrow> fmlookup U k=Some x"
  proof -
    fix k x
    assume lookup: "fmlookup M k=Some x"
    have old: "fmlookup (HashMap (channel_for_hash_map M)) k=Some x"
      using lookup by (simp add: channel_for_hash_map_def)
    show "fmlookup U k=Some x" using hash_extension_lookup[OF old ext]
      by (simp add: channel_for_hash_map_def)
  qed
  show "\<not>hash_map_output_collision (channel_for_hash_map M)"
    using clean keep unfolding hash_map_output_collision_def channel_for_hash_map_def by (auto; blast)
  show "PState adversary_initial_state\<notin>hash_map_output_values (channel_for_hash_map M)"
    using initial keep unfolding hash_map_output_values_def channel_for_hash_map_def by (auto; blast)
qed

lemma as_birth_from_final_header:
  assumes history: "fc_history M ((M,TranscriptAbsorb pred msg,start)#es) U"
    and nob: "fc_no_bad {} ((M,TranscriptAbsorb pred msg,start)#es)"
    and fresh: "fmlookup M (TranscriptAbsorb pred msg)=None"
    and clean: "\<not>hash_map_output_collision (channel_for_hash_map U)"
    and initial: "PState adversary_initial_state\<notin>hash_map_output_values (channel_for_hash_map U)"
    and header: "as_header U start data"
  shows "as_header (fmupd (TranscriptAbsorb pred msg) start M) start data"
    "as_birth rT rC j (M,TranscriptAbsorb pred msg,start)=
      Some (as_family rT rC (fmupd (TranscriptAbsorb pred msg) start M) start j)"
proof -
  let ?V="fmupd (TranscriptAbsorb pred msg) start M"
  have suffix: "fc_history ?V es U" using history by simp
  have ext: "channel_for_hash_map ?V\<le>channel_for_hash_map U"
    by (rule fc_history_extension[OF suffix])
  have cleanV: "\<not>hash_map_output_collision (channel_for_hash_map ?V)"
    and initialV: "PState adversary_initial_state\<notin>hash_map_output_values (channel_for_hash_map ?V)"
    by (rule as_clean_prefix[OF ext clean initial])+
  have nobp: "fc_no_bad {} es" using nob by (simp add: fc_no_bad_def)
  have nt: "\<not>hash_map_new_output_hit (weighted_semantic_interval_targets ?V)
      (channel_for_hash_map ?V) (channel_for_hash_map U)"
    using fc_history_no_target_hit[OF suffix nobp] by (simp add: fc_target_def)
  have stored: "fmlookup ?V (TranscriptAbsorb pred msg)=Some start" by simp
  show oldheader: "as_header ?V start data"
    by (rule as_header_recovery[OF ext clean stored nt header])
  show "as_birth rT rC j (M,TranscriptAbsorb pred msg,start)=Some (as_family rT rC ?V start j)"
    using fresh cleanV initialV oldheader by (auto simp: as_birth_def Let_def)
qed

lemma as_canonical_root_fields:
  assumes clean: "\<not>hash_map_output_collision (channel_for_hash_map M)"
    and initial: "PState adversary_initial_state\<notin>hash_map_output_values (channel_for_hash_map M)"
    and header: "as_header M start data"
  shows "staged_trace_root (as_data M start)=staged_trace_root data"
    "staged_trace_fri_roots (as_data M start)=staged_trace_fri_roots data"
    "staged_composition_fri_roots (as_data M start)=staged_composition_fri_roots data"
  using cch_canonical_fields[OF clean initial header]
  unfolding cch_fields_def by auto

end

end
