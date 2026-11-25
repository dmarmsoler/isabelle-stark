(*  Title:      FRI_Challenge_Prefix_Facts.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory FRI_Challenge_Prefix_Facts
  imports
  "Stark.Soundness_FRI_Conditioned_Prequery" "Stark.Staged_Security_Experiment_RO_Query_Round_Replay" "Stark.Soundness_Staged_Query" "Stark.Soundness_FRI_First_Root_RO_State_Relation"
begin

setup \<open>Sign.root_path #> Sign.add_path "Soundness_FRI_Conditioned_Challenge_Relation"\<close>

context soundness
begin

lemma ro_absorb_lookup_chain_trace_fri_challenge_update[simp]:
  "ro_absorb_lookup_chain
      (channel_for_hash_map (fmupd (TraceFriChallenge c ast) y M))
      st xs final \<longleftrightarrow>
    ro_absorb_lookup_chain (channel_for_hash_map M) st xs final"
  unfolding channel_for_hash_map_def
proof (induction xs arbitrary: st)
  case Nil
  then show ?case by simp
next
  case (Cons a as)
  show ?case
    by (simp add: Cons.IH)
qed

lemma merkle_path_bound_trace_fri_challenge_update[simp]:
  "merkle_path_bound rt len idx v path
      (channel_for_hash_map (fmupd (TraceFriChallenge c st) y M)) =
    merkle_path_bound rt len idx v path (channel_for_hash_map M)"
  unfolding channel_for_hash_map_def
  by (induction path arbitrary: rt len idx v) auto

lemma authenticated_opening_in_trace_fri_challenge_update[simp]:
  "authenticated_opening_in
      (channel_for_hash_map (fmupd (TraceFriChallenge c st) y M)) opening =
    authenticated_opening_in (channel_for_hash_map M) opening"
  unfolding authenticated_opening_in_def by simp

lemma authenticated_value_at_trace_fri_challenge_update[simp]:
  "authenticated_value_at
      (channel_for_hash_map (fmupd (TraceFriChallenge c st) y M))
      r len i v =
    authenticated_value_at (channel_for_hash_map M) r len i v"
  unfolding authenticated_value_at_def by simp

lemma conceptual_opening_value_trace_fri_challenge_update[simp]:
  "conceptual_opening_value
      (channel_for_hash_map (fmupd (TraceFriChallenge c ast) y M))
      r len i =
    conceptual_opening_value (channel_for_hash_map M) r len i"
  unfolding conceptual_opening_value_def
  by (rule arg_cong[where f=The])
    (rule ext, simp)

lemma conceptual_table_trace_fri_challenge_update[simp]:
  fixes fri_root :: 'f
    and len :: nat
  shows
    "conceptual_table
        (channel_for_hash_map (fmupd (TraceFriChallenge c ast) y M))
        fri_root len =
      conceptual_table (channel_for_hash_map M) fri_root len"
  unfolding conceptual_table_def by simp

lemma fri_online_bad_challenges_trace_fri_challenge_update[simp]:
  fixes fri_root :: 'f
  shows
    "fri_online_bad_challenges d i
        (channel_for_hash_map (fmupd (TraceFriChallenge c ast) y M))
        fri_root =
      fri_online_bad_challenges d i (channel_for_hash_map M) fri_root"
  unfolding fri_online_bad_challenges_def fri_online_conceptual_layer_def
  by simp

lemma ro_absorb_lookup_chain_composition_fri_challenge_update[simp]:
  "ro_absorb_lookup_chain
      (channel_for_hash_map (fmupd (CompositionFriChallenge c ast) y M))
      st xs final \<longleftrightarrow>
    ro_absorb_lookup_chain (channel_for_hash_map M) st xs final"
  unfolding channel_for_hash_map_def
proof (induction xs arbitrary: st)
  case Nil
  then show ?case by simp
next
  case (Cons a as)
  show ?case
    by (simp add: Cons.IH)
qed

lemma merkle_path_bound_composition_fri_challenge_update[simp]:
  "merkle_path_bound rt len idx v path
      (channel_for_hash_map (fmupd (CompositionFriChallenge c st) y M)) =
    merkle_path_bound rt len idx v path (channel_for_hash_map M)"
  unfolding channel_for_hash_map_def
  by (induction path arbitrary: rt len idx v) auto

lemma authenticated_opening_in_composition_fri_challenge_update[simp]:
  "authenticated_opening_in
      (channel_for_hash_map
        (fmupd (CompositionFriChallenge c st) y M)) opening =
    authenticated_opening_in (channel_for_hash_map M) opening"
  unfolding authenticated_opening_in_def by simp

lemma authenticated_value_at_composition_fri_challenge_update[simp]:
  "authenticated_value_at
      (channel_for_hash_map
        (fmupd (CompositionFriChallenge c st) y M))
      r len i v =
    authenticated_value_at (channel_for_hash_map M) r len i v"
  unfolding authenticated_value_at_def by simp

lemma conceptual_opening_value_composition_fri_challenge_update[simp]:
  "conceptual_opening_value
      (channel_for_hash_map
        (fmupd (CompositionFriChallenge c ast) y M))
      r len i =
    conceptual_opening_value (channel_for_hash_map M) r len i"
  unfolding conceptual_opening_value_def
  by (rule arg_cong[where f=The])
    (rule ext, simp)

lemma conceptual_table_composition_fri_challenge_update[simp]:
  fixes fri_root :: 'f
    and len :: nat
  shows
    "conceptual_table
        (channel_for_hash_map
          (fmupd (CompositionFriChallenge c ast) y M))
        fri_root len =
      conceptual_table (channel_for_hash_map M) fri_root len"
  unfolding conceptual_table_def by simp

lemma fri_online_bad_challenges_composition_fri_challenge_update[simp]:
  fixes fri_root :: 'f
  shows
    "fri_online_bad_challenges d i
        (channel_for_hash_map
          (fmupd (CompositionFriChallenge c ast) y M))
        fri_root =
      fri_online_bad_challenges d i (channel_for_hash_map M) fri_root"
  unfolding fri_online_bad_challenges_def fri_online_conceptual_layer_def
  by simp

definition composition_fri_challenge_prefix_messages
  :: "'f \<Rightarrow> 'f list \<Rightarrow> 'f \<Rightarrow> 'f list \<Rightarrow> 'f \<Rightarrow> 'f list \<Rightarrow> nat \<Rightarrow> 'f list"
where
  "composition_fri_challenge_prefix_messages
      fr trace_roots trace_final as dg roots j =
    fr # trace_roots @ [trace_final] @ as @ [dg] @ take (Suc j) roots"

lemma composition_fri_challenge_prefix_messages_degree_roots_eq:
  assumes trace_len:
      "length trace_roots = ceil_log clength"
      "length trace_roots' = ceil_log clength"
    and alpha_len:
      "length as = length spec"
      "length as' = length spec"
    and messages_eq:
      "composition_fri_challenge_prefix_messages
          fr trace_roots trace_final as dg roots j =
        composition_fri_challenge_prefix_messages
          fr' trace_roots' trace_final' as' dg' roots' j"
  shows "dg = dg' \<and> take (Suc j) roots = take (Suc j) roots'"
proof -
  let ?k = "2 + ceil_log clength + length spec"
  have suffix:
      "drop ?k
        (composition_fri_challenge_prefix_messages
          fr trace_roots trace_final as dg roots j) =
       dg # take (Suc j) roots"
    unfolding composition_fri_challenge_prefix_messages_def
    using trace_len alpha_len by simp
  have suffix':
      "drop ?k
        (composition_fri_challenge_prefix_messages
          fr' trace_roots' trace_final' as' dg' roots' j) =
       dg' # take (Suc j) roots'"
    unfolding composition_fri_challenge_prefix_messages_def
    using trace_len alpha_len by simp
  have suffix_eq:
      "drop ?k
        (composition_fri_challenge_prefix_messages
          fr trace_roots trace_final as dg roots j) =
       drop ?k
        (composition_fri_challenge_prefix_messages
          fr' trace_roots' trace_final' as' dg' roots' j)"
    using messages_eq by simp
  show ?thesis
    using suffix suffix' suffix_eq by simp
qed

definition trace_fri_challenge_state_values
  :: "(('f protocol_hash_input, 'f) fmap) \<Rightarrow> 'f set"
where
  "trace_fri_challenge_state_values M =
    {st. \<exists>c out. fmlookup M (TraceFriChallenge c st) = Some out}"

definition composition_fri_challenge_state_values
  :: "(('f protocol_hash_input, 'f) fmap) \<Rightarrow> 'f set"
where
  "composition_fri_challenge_state_values M =
    {st. \<exists>c out. fmlookup M (CompositionFriChallenge c st) = Some out}"

definition conditioned_fri_relation_drift_targets
  :: "(('f protocol_hash_input, 'f) fmap) \<Rightarrow>
      'f protocol_hash_input \<Rightarrow> 'f set"
where
  "conditioned_fri_relation_drift_targets M x =
    first_root_relation_drift_targets M x \<union>
    trace_fri_challenge_state_values M \<union>
    composition_fri_challenge_state_values M"

lemma trace_fri_challenge_state_values_subset_image:
  "trace_fri_challenge_state_values M \<subseteq>
    Set.image
      (\<lambda>k. case k of TraceFriChallenge c st \<Rightarrow> st | _ \<Rightarrow> 0)
      (fmdom' M)"
  unfolding trace_fri_challenge_state_values_def
  by (force intro!: image_eqI[where x="TraceFriChallenge _ _"]
      simp: fmlookup_dom'_iff)

lemma composition_fri_challenge_state_values_subset_image:
  "composition_fri_challenge_state_values M \<subseteq>
    Set.image
      (\<lambda>k. case k of CompositionFriChallenge c st \<Rightarrow> st | _ \<Rightarrow> 0)
      (fmdom' M)"
  unfolding composition_fri_challenge_state_values_def
  by (force intro!: image_eqI[where x="CompositionFriChallenge _ _"]
      simp: fmlookup_dom'_iff)

lemma card_trace_fri_challenge_state_values_le:
  "card (trace_fri_challenge_state_values M) \<le> card (fmdom' M)"
by (rule surj_card_le[OF _ trace_fri_challenge_state_values_subset_image]) simp

lemma card_composition_fri_challenge_state_values_le:
  "card (composition_fri_challenge_state_values M) \<le> card (fmdom' M)"
by (rule surj_card_le[OF _ composition_fri_challenge_state_values_subset_image]) simp

lemma finite_conditioned_fri_relation_drift_targets[simp]:
  "finite (conditioned_fri_relation_drift_targets M x)"
  unfolding conditioned_fri_relation_drift_targets_def by simp

lemma card_conditioned_fri_relation_drift_targets_le:
  "card (conditioned_fri_relation_drift_targets M x)
    \<le> 7 * card (fmdom' M) + 2"
proof -
  let ?A = "first_root_relation_drift_targets M x"
  let ?B = "trace_fri_challenge_state_values M"
  let ?C = "composition_fri_challenge_state_values M"
  have union_le:
      "card (conditioned_fri_relation_drift_targets M x)
        \<le> card ?A + card ?B + card ?C"
    unfolding conditioned_fri_relation_drift_targets_def
    by (rule order_trans[OF card_Un_le])
      (use card_Un_le[of ?A ?B] in linarith)
  show ?thesis
    by (rule order_trans[OF union_le])
      (use card_first_root_relation_drift_targets_le[of M x]
        card_trace_fri_challenge_state_values_le[of M]
        card_composition_fri_challenge_state_values_le[of M]
        in linarith)
qed

lemma trace_fri_challenge_lookup_state_value:
  assumes "fmlookup M (TraceFriChallenge c st) = Some out"
  shows "st \<in> trace_fri_challenge_state_values M"
  using assms unfolding trace_fri_challenge_state_values_def by blast

lemma composition_fri_challenge_lookup_state_value:
  assumes "fmlookup M (CompositionFriChallenge c st) = Some out"
  shows "st \<in> composition_fri_challenge_state_values M"
  using assms unfolding composition_fri_challenge_state_values_def by blast

lemma ro_absorb_lookup_chain_conditioned_fri_fresh_update_pullback:
  assumes fresh: "fmlookup M x = None"
    and chain:
      "ro_absorb_lookup_chain
        (channel_for_hash_map (fmupd x y M))
        start messages final"
    and final_target:
      "final \<in> trace_fri_challenge_state_values M \<union>
        composition_fri_challenge_state_values M"
    and no_target: "y \<notin> conditioned_fri_relation_drift_targets M x"
  shows
    "ro_absorb_lookup_chain (channel_for_hash_map M)
      start messages final"
proof (cases messages)
  case Nil
  then show ?thesis using chain by simp
next
  case (Cons a rest)
  let ?B = "conditioned_fri_relation_drift_targets M x"
  have ext: "M \<subseteq>\<^sub>f fmupd x y M"
    using fresh by (auto simp: fmsubset_alt_def fmpred_iff)
  have no_hit: "\<not>fmap_new_output_hit ?B M (fmupd x y M)"
    using no_target unfolding fmap_new_output_hit_def by auto
  have cert: "lookup_path_certificate (\<lambda>(st,msg). TranscriptAbsorb st msg)
      (\<lambda>(_::unit) child msg. TranscriptAbsorb child msg) id
      (fmupd x y M) final () (start,a) (rev rest)"
    using chain unfolding Cons ro_absorb_lookup_chain_path_certificate .
  have target: "final\<in>?B"
    using final_target unfolding conditioned_fri_relation_drift_targets_def by blast
  have closed: "\<And>i child msg parent.
      fmlookup M ((\<lambda>(_::unit) child msg. TranscriptAbsorb child msg) i child msg)
        =Some parent \<Longrightarrow> child\<in>?B"
    using transcript_absorb_lookup_input_value
    unfolding conditioned_fri_relation_drift_targets_def first_root_relation_drift_targets_def
    by fastforce
  have pulled: "lookup_path_certificate (\<lambda>(st,msg). TranscriptAbsorb st msg)
      (\<lambda>(_::unit) child msg. TranscriptAbsorb child msg) id
      M final () (start,a) (rev rest) \<or> fmap_new_output_hit ?B M (fmupd x y M)"
    apply (rule lookup_path_pullback_or_target_hit[OF ext cert target])
    apply (rule closed)
    apply assumption
    done
  have "lookup_path_certificate (\<lambda>(st,msg). TranscriptAbsorb st msg)
      (\<lambda>(_::unit) child msg. TranscriptAbsorb child msg) id
      M final () (start,a) (rev rest)"
    using pulled no_hit by blast
  then show ?thesis unfolding Cons ro_absorb_lookup_chain_path_certificate .
qed

lemma conditioned_fri_certificate_prefix_transport:
  assumes fresh: "fmlookup M x=None"
    and clean_new: "\<not>hash_map_output_collision(channel_for_hash_map(fmupd x y M))"
    and no_initial_new: "PState adversary_initial_state\<notin>
      hash_map_output_values(channel_for_hash_map(fmupd x y M))"
    and chain_new: "ro_absorb_lookup_chain(channel_for_hash_map(fmupd x y M))
      (PState adversary_initial_state) messages final"
    and final_target: "final\<in>trace_fri_challenge_state_values M \<union>
      composition_fri_challenge_state_values M"
    and root_in_messages: "rt\<in>set messages"
    and no_target: "y\<notin>conditioned_fri_relation_drift_targets M x"
  shows "\<not>hash_map_output_collision(channel_for_hash_map M)"
    "PState adversary_initial_state\<notin>hash_map_output_values(channel_for_hash_map M)"
    "ro_absorb_lookup_chain(channel_for_hash_map M)
      (PState adversary_initial_state) messages final"
    "conceptual_table(channel_for_hash_map(fmupd x y M))rt len =
      conceptual_table(channel_for_hash_map M)rt len"
proof -
  have ext: "channel_for_hash_map M \<le> channel_for_hash_map(fmupd x y M)"
    by (rule channel_for_hash_map_fresh_update_extends[OF fresh])
  show "\<not>hash_map_output_collision(channel_for_hash_map M)"
    using clean_new hash_map_output_collision_mono[OF _ ext] by blast
  have outputs: "hash_map_output_values(channel_for_hash_map M) \<subseteq>
      hash_map_output_values(channel_for_hash_map(fmupd x y M))"
    using hash_extension_lookup[OF _ ext] unfolding hash_map_output_values_def by blast
  show "PState adversary_initial_state\<notin>hash_map_output_values(channel_for_hash_map M)"
    using outputs no_initial_new by blast
  have chain_old: "ro_absorb_lookup_chain(channel_for_hash_map M)
      (PState adversary_initial_state) messages final"
    by (rule ro_absorb_lookup_chain_conditioned_fri_fresh_update_pullback[
      OF fresh chain_new final_target no_target])
  then show "ro_absorb_lookup_chain(channel_for_hash_map M)
      (PState adversary_initial_state) messages final" .
  have root_target: "rt\<in>transcript_absorb_message_values M"
    using ro_absorb_lookup_chain_messages_subset[OF chain_old] root_in_messages by blast
  have old_no_target: "y\<notin>first_root_relation_drift_targets M x"
    using no_target unfolding conditioned_fri_relation_drift_targets_def by blast
  show "conceptual_table(channel_for_hash_map(fmupd x y M))rt len =
      conceptual_table(channel_for_hash_map M)rt len"
    by (rule conceptual_table_fresh_update[OF fresh root_target old_no_target])
qed

end

end
