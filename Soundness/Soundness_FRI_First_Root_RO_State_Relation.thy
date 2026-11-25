(*  Title:      Soundness_FRI_First_Root_RO_State_Relation.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_First_Root_RO_State_Relation
  imports
  "Stark.Soundness_Merkle_Prefix_Target" "Stark.Staged_Security_Experiment_RO_Checked_Replay"
begin

context soundness
begin

definition channel_for_hash_map
  :: "('f protocol_hash_input, 'f) fmap \<Rightarrow> 'f protocol_channel"
where
  "channel_for_hash_map M = adversary_initial_state\<lparr>HashMap := M\<rparr>"

end

text \<open>Nonempty transcript walks use the independent lookup-certificate interface.
Empty walks are handled separately by their clients.\<close>

setup \<open>Sign.root_path #> Sign.add_path "Soundness_FRI_Conditioned_Challenge_Relation"\<close>

context soundness
begin

lemma ro_absorb_lookup_chain_path_certificate:
  "ro_absorb_lookup_chain (channel_for_hash_map M) start (a#rest) final \<longleftrightarrow>
    lookup_path_certificate (\<lambda>(st,msg). TranscriptAbsorb st msg)
      (\<lambda>(_::unit) child msg. TranscriptAbsorb child msg) id
      M final () (start,a) (rev rest)"
proof (induction rest arbitrary: final rule: rev_induct)
  case Nil
  then show ?case by (simp add: channel_for_hash_map_def)
next
  case (snoc msg rest)
  have split: "ro_absorb_lookup_chain (channel_for_hash_map M) start (a#(rest@[msg])) final \<longleftrightarrow>
    (\<exists>mid. ro_absorb_lookup_chain (channel_for_hash_map M) start (a#rest) mid \<and>
      fmlookup M (TranscriptAbsorb mid msg)=Some final)"
    using ro_absorb_lookup_chain_snoc[of "channel_for_hash_map M" start "a#rest" msg final]
      ro_absorb_lookup_chain_append[of "channel_for_hash_map M" start "a#rest"]
    by (auto simp: channel_for_hash_map_def)
  show ?case
    by (simp only: split rev_append rev.simps append_Nil append_Cons
      lookup_path_certificate.simps id_apply snoc.IH)
qed

end

setup \<open>Sign.root_path #> Sign.add_path "Soundness_FRI_First_Root_RO_State_Relation"\<close>

context soundness
begin

lemma ro_absorb_lookup_chain_query_index_update[simp]:
  "ro_absorb_lookup_chain
      (channel_for_hash_map (fmupd (QueryIndexChallenge c st) y M))
      start messages final =
    ro_absorb_lookup_chain (channel_for_hash_map M)
      start messages final"
  unfolding channel_for_hash_map_def
  by (induction messages arbitrary: start) auto

lemma merkle_path_bound_query_index_update[simp]:
  "merkle_path_bound rt len idx v path
      (channel_for_hash_map (fmupd (QueryIndexChallenge c st) y M)) =
    merkle_path_bound rt len idx v path (channel_for_hash_map M)"
  unfolding channel_for_hash_map_def
  by (induction path arbitrary: rt len idx v) auto

lemma authenticated_opening_in_query_index_update[simp]:
  "authenticated_opening_in
      (channel_for_hash_map (fmupd (QueryIndexChallenge c st) y M)) opening =
    authenticated_opening_in (channel_for_hash_map M) opening"
  unfolding authenticated_opening_in_def by simp

lemma authenticated_value_at_query_index_update[simp]:
  "authenticated_value_at
      (channel_for_hash_map (fmupd (QueryIndexChallenge c st) y M))
      r len i v =
    authenticated_value_at (channel_for_hash_map M) r len i v"
  unfolding authenticated_value_at_def by simp

lemma conceptual_opening_value_query_index_update[simp]:
  "conceptual_opening_value
      (channel_for_hash_map (fmupd (QueryIndexChallenge c st) y M))
      r len i =
    conceptual_opening_value (channel_for_hash_map M) r len i"
  unfolding conceptual_opening_value_def
  by (rule arg_cong[where f=The])
    (rule ext, simp)

lemma conceptual_table_query_index_update[simp]:
  "conceptual_table
      (channel_for_hash_map (fmupd (QueryIndexChallenge c st) y M))
      r len =
    conceptual_table (channel_for_hash_map M) r len"
  unfolding conceptual_table_def by simp

definition transcript_absorb_input_values
  :: "(('f protocol_hash_input, 'f) fmap) \<Rightarrow> 'f set"
where
  "transcript_absorb_input_values M =
    {p. \<exists>msg out. fmlookup M (TranscriptAbsorb p msg) = Some out}"

definition transcript_absorb_message_values
  :: "(('f protocol_hash_input, 'f) fmap) \<Rightarrow> 'f set"
where
  "transcript_absorb_message_values M =
    {msg. \<exists>p out. fmlookup M (TranscriptAbsorb p msg) = Some out}"

definition query_index_state_values
  :: "(('f protocol_hash_input, 'f) fmap) \<Rightarrow> 'f set"
where
  "query_index_state_values M =
    {st. \<exists>c out. fmlookup M (QueryIndexChallenge c st) = Some out}"

definition hash_input_component_values
  :: "'f protocol_hash_input \<Rightarrow> 'f set"
where
  "hash_input_component_values x =
    (case x of
      TranscriptAbsorb p msg \<Rightarrow> {p, msg}
    | MerkleNode l r \<Rightarrow> {l, r}
    | _ \<Rightarrow> {})"

definition first_root_relation_drift_targets
  :: "(('f protocol_hash_input, 'f) fmap) \<Rightarrow>
      'f protocol_hash_input \<Rightarrow> 'f set"
where
  "first_root_relation_drift_targets M x =
    transcript_absorb_input_values M \<union>
    transcript_absorb_message_values M \<union>
    query_index_state_values M \<union>
    hash_map_merkle_child_values (channel_for_hash_map M) \<union>
    hash_input_component_values x"

lemma transcript_absorb_input_values_subset_image:
  "transcript_absorb_input_values M \<subseteq>
    Set.image
      (\<lambda>k. case k of TranscriptAbsorb p msg \<Rightarrow> p | _ \<Rightarrow> 0)
      (fmdom' M)"
  unfolding transcript_absorb_input_values_def
  by (force intro!: image_eqI[where x="TranscriptAbsorb _ _"]
      simp: fmlookup_dom'_iff)

lemma transcript_absorb_message_values_subset_image:
  "transcript_absorb_message_values M \<subseteq>
    Set.image
      (\<lambda>k. case k of TranscriptAbsorb p msg \<Rightarrow> msg | _ \<Rightarrow> 0)
      (fmdom' M)"
  unfolding transcript_absorb_message_values_def
  by (force intro!: image_eqI[where x="TranscriptAbsorb _ _"]
      simp: fmlookup_dom'_iff)

lemma query_index_state_values_subset_image:
  "query_index_state_values M \<subseteq>
    Set.image
      (\<lambda>k. case k of QueryIndexChallenge c st \<Rightarrow> st | _ \<Rightarrow> 0)
      (fmdom' M)"
  unfolding query_index_state_values_def
  by (force intro!: image_eqI[where x="QueryIndexChallenge _ _"]
      simp: fmlookup_dom'_iff)

lemma card_transcript_absorb_input_values_le:
  "card (transcript_absorb_input_values M) \<le> card (fmdom' M)"
by (rule surj_card_le[OF _ transcript_absorb_input_values_subset_image]) simp

lemma card_transcript_absorb_message_values_le:
  "card (transcript_absorb_message_values M) \<le> card (fmdom' M)"
by (rule surj_card_le[OF _ transcript_absorb_message_values_subset_image]) simp

lemma card_query_index_state_values_le:
  "card (query_index_state_values M) \<le> card (fmdom' M)"
by (rule surj_card_le[OF _ query_index_state_values_subset_image]) simp

lemma card_hash_input_component_values_le:
  "card (hash_input_component_values x) \<le> 2"
  unfolding hash_input_component_values_def
  by (cases x) (simp_all add: card_insert_if)

lemma finite_first_root_relation_drift_targets[simp]:
  "finite (first_root_relation_drift_targets M x)"
  unfolding first_root_relation_drift_targets_def by simp

lemma card_first_root_relation_drift_targets_le:
  "card (first_root_relation_drift_targets M x)
    \<le> 5 * card (fmdom' M) + 2"
proof -
  let ?A = "transcript_absorb_input_values M"
  let ?B = "transcript_absorb_message_values M"
  let ?C = "query_index_state_values M"
  let ?D = "hash_map_merkle_child_values (channel_for_hash_map M)"
  let ?E = "hash_input_component_values x"
  have ab: "card (?A \<union> ?B) \<le> card ?A + card ?B"
    by (rule card_Un_le)
  have abc: "card (?A \<union> ?B \<union> ?C) \<le>
      card ?A + card ?B + card ?C"
    by (rule order_trans[OF card_Un_le])
      (use ab in simp)
  have abcd: "card (?A \<union> ?B \<union> ?C \<union> ?D) \<le>
      card ?A + card ?B + card ?C + card ?D"
    by (rule order_trans[OF card_Un_le])
      (use abc in simp)
  have union_le:
    "card (first_root_relation_drift_targets M x) \<le>
      card ?A + card ?B + card ?C + card ?D + card ?E"
    unfolding first_root_relation_drift_targets_def
    by (rule order_trans[OF card_Un_le])
      (use abcd in simp)
  have child_le: "card ?D \<le> 2 * card (fmdom' M)"
    using card_hash_map_merkle_child_values_le[
      of "channel_for_hash_map M"]
    unfolding channel_for_hash_map_def by simp
  show ?thesis
    by (rule order_trans[OF union_le])
      (use card_transcript_absorb_input_values_le[of M]
        card_transcript_absorb_message_values_le[of M]
        card_query_index_state_values_le[of M]
        child_le card_hash_input_component_values_le[of x]
        in linarith)
qed

lemma transcript_absorb_lookup_input_value:
  assumes "fmlookup M (TranscriptAbsorb p msg) = Some out"
  shows "p \<in> transcript_absorb_input_values M"
  using assms unfolding transcript_absorb_input_values_def by blast

lemma transcript_absorb_lookup_message_value:
  assumes "fmlookup M (TranscriptAbsorb p msg) = Some out"
  shows "msg \<in> transcript_absorb_message_values M"
  using assms unfolding transcript_absorb_message_values_def by blast

lemma query_index_lookup_state_value:
  assumes "fmlookup M (QueryIndexChallenge c st) = Some out"
  shows "st \<in> query_index_state_values M"
  using assms unfolding query_index_state_values_def by blast

lemma channel_for_hash_map_fresh_update_extends:
  assumes fresh: "fmlookup M x = None"
  shows "channel_for_hash_map M \<le>
    channel_for_hash_map (fmupd x y M)"
  using fresh
  unfolding channel_for_hash_map_def less_eq_hash_ext_def less_eq_fmap_def
  by simp

lemma ro_absorb_lookup_chain_fresh_update_pullback:
  assumes fresh: "fmlookup M x = None"
    and chain:
      "ro_absorb_lookup_chain
        (channel_for_hash_map (fmupd x y M))
        start messages final"
    and final_target: "final \<in> query_index_state_values M"
    and no_target: "y \<notin> first_root_relation_drift_targets M x"
  shows
    "ro_absorb_lookup_chain (channel_for_hash_map M)
      start messages final"
  using chain
proof (induction messages arbitrary: start)
  case Nil
  then show ?case by simp
next
  case (Cons msg messages)
  from Cons.prems obtain nxt where
    lookup:
      "fmlookup (fmupd x y M)
        (TranscriptAbsorb start msg) = Some nxt"
    and tail:
      "ro_absorb_lookup_chain
        (channel_for_hash_map (fmupd x y M))
        nxt messages final"
    unfolding channel_for_hash_map_def by auto
  have key_neq: "TranscriptAbsorb start msg \<noteq> x"
  proof
    assume key_eq: "TranscriptAbsorb start msg = x"
    have nxt_eq: "nxt = y"
      using lookup key_eq by simp
    show False
    proof (cases messages)
      case Nil
      have final_eq: "final = y"
        using tail nxt_eq Nil by simp
      have "y \<in> first_root_relation_drift_targets M x"
        using final_target final_eq
        unfolding first_root_relation_drift_targets_def by blast
      then show False using no_target by contradiction
    next
      case (Cons next_msg rest)
      from tail[unfolded Cons] obtain after where
        next_lookup:
          "fmlookup (fmupd x y M)
            (TranscriptAbsorb nxt next_msg) = Some after"
        unfolding channel_for_hash_map_def by auto
      show False
      proof (cases "TranscriptAbsorb nxt next_msg = x")
        case True
        have x_eq: "x = TranscriptAbsorb nxt next_msg"
          using True by simp
        have "y \<in> hash_input_component_values x"
          using x_eq nxt_eq
          unfolding hash_input_component_values_def by simp
        then have "y \<in> first_root_relation_drift_targets M x"
          unfolding first_root_relation_drift_targets_def by blast
        then show False using no_target by contradiction
      next
        case False
        have old_lookup:
          "fmlookup M (TranscriptAbsorb nxt next_msg) = Some after"
          using next_lookup False by simp
        have "y \<in> transcript_absorb_input_values M"
          using transcript_absorb_lookup_input_value[OF old_lookup]
            nxt_eq by simp
        then have "y \<in> first_root_relation_drift_targets M x"
          unfolding first_root_relation_drift_targets_def by blast
        then show False using no_target by contradiction
      qed
    qed
  qed
  have lookup_old:
    "fmlookup M (TranscriptAbsorb start msg) = Some nxt"
    using lookup key_neq by simp
  have tail_old:
    "ro_absorb_lookup_chain (channel_for_hash_map M)
      nxt messages final"
    by (rule Cons.IH[OF tail])
  show ?case
    using lookup_old tail_old
    unfolding channel_for_hash_map_def by auto
qed

lemma ro_absorb_lookup_chain_messages_subset:
  assumes chain:
    "ro_absorb_lookup_chain (channel_for_hash_map M)
      start messages final"
  shows "set messages \<subseteq> transcript_absorb_message_values M"
  using chain
proof (induction messages arbitrary: start)
  case Nil
  then show ?case by simp
next
  case (Cons msg messages)
  from Cons.prems obtain nxt where
    lookup: "fmlookup M (TranscriptAbsorb start msg) = Some nxt"
    and tail:
      "ro_absorb_lookup_chain (channel_for_hash_map M)
        nxt messages final"
    unfolding channel_for_hash_map_def by auto
  have msg_in: "msg \<in> transcript_absorb_message_values M"
    by (rule transcript_absorb_lookup_message_value[OF lookup])
  have tail_in:
    "set messages \<subseteq> transcript_absorb_message_values M"
    by (rule Cons.IH[OF tail])
  show ?case using msg_in tail_in by simp
qed

lemma first_root_no_merkle_prefix_target_hit:
  assumes fresh: "fmlookup M x = None"
    and root_target: "rt \<in> transcript_absorb_message_values M"
    and no_target: "y \<notin> first_root_relation_drift_targets M x"
  shows "\<not> hash_map_new_output_hit
    (merkle_prefix_path_targets {rt} (channel_for_hash_map M))
    (channel_for_hash_map M) (channel_for_hash_map (fmupd x y M))"
proof -
  have update_eq: "channel_for_hash_map (fmupd x y M) =
    (channel_for_hash_map M)\<lparr>HashMap := fmupd x y (HashMap (channel_for_hash_map M))\<rparr>"
    unfolding channel_for_hash_map_def by simp
  have fresh': "fmlookup (HashMap (channel_for_hash_map M)) x = None"
    using fresh unfolding channel_for_hash_map_def by simp
  have excluded: "y \<notin> merkle_prefix_path_targets {rt} (channel_for_hash_map M)"
    using root_target no_target
    unfolding merkle_prefix_path_targets_def first_root_relation_drift_targets_def by blast
  show ?thesis using excluded fresh'
    by (simp add: update_eq hash_map_new_output_hit_after_update)
qed

lemma conceptual_table_fresh_update:
  assumes fresh: "fmlookup M x = None"
    and root_target: "r \<in> transcript_absorb_message_values M"
    and no_target: "y \<notin> first_root_relation_drift_targets M x"
  shows
    "conceptual_table
        (channel_for_hash_map (fmupd x y M)) r len =
      conceptual_table (channel_for_hash_map M) r len"
  by (rule conceptual_table_prefix_stable_if_no_target[
      OF channel_for_hash_map_fresh_update_extends[OF fresh]
        first_root_no_merkle_prefix_target_hit[OF fresh root_target no_target]])

lemma ro_absorb_lookup_chain_append_split:
  assumes
    "ro_absorb_lookup_chain s start (xs @ ys) final"
  shows
    "\<exists>mid.
      ro_absorb_lookup_chain s start xs mid \<and>
      ro_absorb_lookup_chain s mid ys final"
  using assms
proof (induction xs arbitrary: start)
  case Nil
  then show ?case by auto
next
  case (Cons msg messages)
  from Cons.prems obtain nxt where
    lookup:
      "fmlookup (HashMap s) (TranscriptAbsorb start msg) = Some nxt"
    and tail:
      "ro_absorb_lookup_chain s nxt (messages @ ys) final"
    by auto
  from Cons.IH[OF tail] obtain mid where
    first: "ro_absorb_lookup_chain s nxt messages mid"
    and second: "ro_absorb_lookup_chain s mid ys final"
    by blast
  have head:
    "ro_absorb_lookup_chain s start (msg # messages) mid"
    using lookup first by auto
  show ?case using head second by blast
qed


lemma channel_for_hash_map_fresh_update_backward:
  assumes fresh: "fmlookup M x = None"
  shows "\<not> hash_map_output_collision (channel_for_hash_map (fmupd x y M)) \<Longrightarrow>
      \<not> hash_map_output_collision (channel_for_hash_map M)"
    and "c \<notin> hash_map_output_values (channel_for_hash_map (fmupd x y M)) \<Longrightarrow>
      c \<notin> hash_map_output_values (channel_for_hash_map M)"
proof -
  have ext: "channel_for_hash_map M \<le> channel_for_hash_map (fmupd x y M)"
    by (rule channel_for_hash_map_fresh_update_extends[OF fresh])
  show "\<not> hash_map_output_collision (channel_for_hash_map (fmupd x y M)) \<Longrightarrow>
      \<not> hash_map_output_collision (channel_for_hash_map M)"
    using hash_extension_lookup[OF _ ext]
      unfolding hash_map_output_collision_def by blast
  have outputs: "hash_map_output_values (channel_for_hash_map M) \<subseteq>
      hash_map_output_values (channel_for_hash_map (fmupd x y M))"
    using hash_extension_lookup[OF _ ext] unfolding hash_map_output_values_def by blast
  show "c \<notin> hash_map_output_values (channel_for_hash_map (fmupd x y M)) \<Longrightarrow>
      c \<notin> hash_map_output_values (channel_for_hash_map M)"
    using outputs by blast
qed

lemma ro_absorb_query_certificate_fresh_update_pullback:
  assumes fresh: "fmlookup M x = None"
    and key_neq: "k \<noteq> x"
    and active_lookup: "fmlookup (fmupd x y M) k = Some z"
    and clean_new: "\<not> hash_map_output_collision (channel_for_hash_map (fmupd x y M))"
    and no_initial_new: "PState adversary_initial_state \<notin>
      hash_map_output_values (channel_for_hash_map (fmupd x y M))"
    and header_chain: "ro_absorb_lookup_chain (channel_for_hash_map (fmupd x y M))
      (PState adversary_initial_state) messages query_start"
    and query_chain: "ro_absorb_lookup_chain (channel_for_hash_map (fmupd x y M))
      query_start query_messages final"
    and key: "k = QueryIndexChallenge j final"
    and no_target: "y \<notin> first_root_relation_drift_targets M x"
  obtains query_start_old where
    "\<not> hash_map_output_collision (channel_for_hash_map M)"
    "PState adversary_initial_state \<notin> hash_map_output_values (channel_for_hash_map M)"
    "ro_absorb_lookup_chain (channel_for_hash_map M)
      (PState adversary_initial_state) messages query_start_old"
    "ro_absorb_lookup_chain (channel_for_hash_map M) query_start_old query_messages final"
    "set messages \<subseteq> transcript_absorb_message_values M"
proof -
  have old_lookup: "fmlookup M (QueryIndexChallenge j final) = Some z"
    using active_lookup key_neq key by simp
  have final_target: "final \<in> query_index_state_values M"
    by (rule query_index_lookup_state_value[OF old_lookup])
  have full_new: "ro_absorb_lookup_chain (channel_for_hash_map (fmupd x y M))
      (PState adversary_initial_state) (messages @ query_messages) final"
    by (rule ro_absorb_lookup_chain_append[OF header_chain query_chain])
  have full_old: "ro_absorb_lookup_chain (channel_for_hash_map M)
      (PState adversary_initial_state) (messages @ query_messages) final"
    by (rule ro_absorb_lookup_chain_fresh_update_pullback[OF fresh full_new final_target no_target])
  from ro_absorb_lookup_chain_append_split[OF full_old]
  obtain query_start_old where chains:
    "ro_absorb_lookup_chain (channel_for_hash_map M)
      (PState adversary_initial_state) messages query_start_old"
    "ro_absorb_lookup_chain (channel_for_hash_map M) query_start_old query_messages final"
    by blast
  have targets: "set messages \<subseteq> transcript_absorb_message_values M"
    using ro_absorb_lookup_chain_messages_subset[OF full_old] by simp
  show thesis
    by (rule that[OF channel_for_hash_map_fresh_update_backward(1)[OF fresh clean_new]
      channel_for_hash_map_fresh_update_backward(2)[OF fresh no_initial_new] chains targets])
qed

lemma verifier_header_query_certificate_pullback:
  assumes fresh: "fmlookup M x = None"
    and key_neq: "k \<noteq> x"
    and active_lookup: "fmlookup (fmupd x y M) k = Some z"
    and no_target: "y \<notin> first_root_relation_drift_targets M x"
    and stable: "\<And>fr trs tf as dg crs cf.
      set (verifier_header_messages fr trs tf as dg crs cf) \<subseteq> transcript_absorb_message_values M \<Longrightarrow>
      Q (fmupd x y M) fr trs tf as dg crs cf = Q M fr trs tf as dg crs cf"
  shows "let C = (\<lambda>T. \<not> hash_map_output_collision (channel_for_hash_map T) \<and>
      PState adversary_initial_state \<notin> hash_map_output_values (channel_for_hash_map T) \<and>
      (\<exists>fr trace_roots trace_final as dg composition_roots composition_final
          query_chunks raws query_start final j.
        length trace_roots = ceil_log clength \<and> length as = length spec \<and>
        length composition_roots = ceil_log (to_nat dg + 1) \<and>
        header_ok fr trace_roots trace_final as dg composition_roots composition_final \<and>
        ro_absorb_lookup_chain (channel_for_hash_map T) (PState adversary_initial_state)
          (verifier_header_messages fr trace_roots trace_final as dg composition_roots composition_final) query_start \<and>
        ro_absorb_lookup_chain (channel_for_hash_map T) query_start (List.concat (take j query_chunks)) final \<and>
        length raws = rounds \<and>
        map (\<lambda>raw. index (to_nat raw)) raws \<in>
          Q T fr trace_roots trace_final as dg composition_roots composition_final \<and>
        j < rounds \<and> k = QueryIndexChallenge j final \<and> z = raws ! j))
    in C (fmupd x y M) \<longrightarrow> C M"
  unfolding Let_def
proof
  assume certificate: "\<not> hash_map_output_collision (channel_for_hash_map (fmupd x y M)) \<and>
      PState adversary_initial_state \<notin> hash_map_output_values (channel_for_hash_map (fmupd x y M)) \<and>
      (\<exists>fr trace_roots trace_final as dg composition_roots composition_final
          query_chunks raws query_start final j.
        length trace_roots = ceil_log clength \<and> length as = length spec \<and>
        length composition_roots = ceil_log (to_nat dg + 1) \<and>
        header_ok fr trace_roots trace_final as dg composition_roots composition_final \<and>
        ro_absorb_lookup_chain (channel_for_hash_map (fmupd x y M)) (PState adversary_initial_state)
          (verifier_header_messages fr trace_roots trace_final as dg composition_roots composition_final) query_start \<and>
        ro_absorb_lookup_chain (channel_for_hash_map (fmupd x y M)) query_start (List.concat (take j query_chunks)) final \<and>
        length raws = rounds \<and>
        map (\<lambda>raw. index (to_nat raw)) raws \<in>
          Q (fmupd x y M) fr trace_roots trace_final as dg composition_roots composition_final \<and>
        j < rounds \<and> k = QueryIndexChallenge j final \<and> z = raws ! j)"
  from certificate obtain fr trace_roots trace_final as dg composition_roots
      composition_final query_chunks raws query_start final j where
    clean_new:
      "\<not> hash_map_output_collision
        (channel_for_hash_map (fmupd x y M))"
    and no_initial_new:
      "PState adversary_initial_state \<notin>
        hash_map_output_values (channel_for_hash_map (fmupd x y M))"
    and trace_len: "length trace_roots = ceil_log clength"
    and alpha_len: "length as = length spec"
    and composition_len:
      "length composition_roots = ceil_log (to_nat dg + 1)"
    and allowed: "header_ok fr trace_roots trace_final as dg composition_roots composition_final"
    and header_chain_new:
      "ro_absorb_lookup_chain
        (channel_for_hash_map (fmupd x y M))
        (PState adversary_initial_state)
        (verifier_header_messages fr trace_roots trace_final as dg
          composition_roots composition_final)
        query_start"
    and query_chain_new:
      "ro_absorb_lookup_chain
        (channel_for_hash_map (fmupd x y M))
        query_start (List.concat (take j query_chunks)) final"
    and raws_len: "length raws = rounds"
    and raws_in_new:
      "map (\<lambda>raw. index (to_nat raw)) raws \<in>
        Q (fmupd x y M)
          fr trace_roots trace_final as dg composition_roots
          composition_final"
    and j_bound: "j < rounds"
    and k_eq: "k = QueryIndexChallenge j final"
    and z_eq: "z = raws ! j"
    by blast
  from ro_absorb_query_certificate_fresh_update_pullback[
    OF fresh key_neq active_lookup clean_new no_initial_new
      header_chain_new query_chain_new k_eq no_target]
  obtain query_start_old where
    clean_old:
      "\<not> hash_map_output_collision (channel_for_hash_map M)"
    and no_initial_old:
      "PState adversary_initial_state \<notin>
        hash_map_output_values (channel_for_hash_map M)"
    and header_chain_old:
      "ro_absorb_lookup_chain (channel_for_hash_map M)
        (PState adversary_initial_state)
        (verifier_header_messages fr trace_roots trace_final as dg
          composition_roots composition_final)
        query_start_old"
    and query_chain_old:
      "ro_absorb_lookup_chain (channel_for_hash_map M)
        query_start_old (List.concat (take j query_chunks)) final"
    and messages_target:
      "set
        (verifier_header_messages fr trace_roots trace_final as dg
          composition_roots composition_final)
        \<subseteq> transcript_absorb_message_values M"
    .
  have query_lists_eq:
      "Q (fmupd x y M) fr trace_roots trace_final as dg composition_roots composition_final =
       Q M fr trace_roots trace_final as dg composition_roots composition_final"
    by (rule stable[OF messages_target])
  have raws_in_old:
      "map (\<lambda>raw. index (to_nat raw)) raws \<in>
        Q M
          fr trace_roots trace_final as dg composition_roots
          composition_final"
    using raws_in_new query_lists_eq by simp
  show "\<not> hash_map_output_collision (channel_for_hash_map M) \<and>
      PState adversary_initial_state \<notin> hash_map_output_values (channel_for_hash_map M) \<and>
      (\<exists>fr trace_roots trace_final as dg composition_roots composition_final
          query_chunks raws query_start final j.
        length trace_roots = ceil_log clength \<and> length as = length spec \<and>
        length composition_roots = ceil_log (to_nat dg + 1) \<and>
        header_ok fr trace_roots trace_final as dg composition_roots composition_final \<and>
        ro_absorb_lookup_chain (channel_for_hash_map M) (PState adversary_initial_state)
          (verifier_header_messages fr trace_roots trace_final as dg composition_roots composition_final) query_start \<and>
        ro_absorb_lookup_chain (channel_for_hash_map M) query_start (List.concat (take j query_chunks)) final \<and>
        length raws = rounds \<and>
        map (\<lambda>raw. index (to_nat raw)) raws \<in>
          Q M fr trace_roots trace_final as dg composition_roots composition_final \<and>
        j < rounds \<and> k = QueryIndexChallenge j final \<and> z = raws ! j)"
    apply (intro conjI)
    subgoal by (rule clean_old)
    subgoal by (rule no_initial_old)
    apply (rule exI[where x=fr], rule exI[where x=trace_roots], rule exI[where x=trace_final],
      rule exI[where x=as], rule exI[where x=dg], rule exI[where x=composition_roots],
      rule exI[where x=composition_final], rule exI[where x=query_chunks], rule exI[where x=raws],
      rule exI[where x=query_start_old], rule exI[where x=final], rule exI[where x=j])
    using allowed trace_len alpha_len composition_len header_chain_old query_chain_old
      raws_len raws_in_old j_bound k_eq z_eq by simp
qed

end

end
