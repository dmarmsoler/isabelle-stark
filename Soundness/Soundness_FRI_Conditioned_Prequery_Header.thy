(*  Title:      Soundness_FRI_Conditioned_Prequery_Header.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_Conditioned_Prequery_Header
  imports
  "Stark.FRI_Challenge_Prefix_Facts" "Stark.Soundness_FRI_Conditioned_Builder_Split"
begin

context soundness
begin

lemma fri_builder_conceptual_layers_fresh_update:
  assumes fresh: "fmlookup M x = None"
    and roots_target: "set roots \<subseteq> transcript_absorb_message_values M"
    and no_target: "y \<notin> conditioned_fri_relation_drift_targets M x"
  shows
    "fri_builder_conceptual_layers roots
        (channel_for_hash_map (fmupd x y M)) final_value =
      fri_builder_conceptual_layers roots
        (channel_for_hash_map M) final_value"
proof -
  have no_first: "y \<notin> first_root_relation_drift_targets M x"
    using no_target
    unfolding conditioned_fri_relation_drift_targets_def by blast
  have tables:
      "map
        (\<lambda>j. conceptual_table
          (channel_for_hash_map (fmupd x y M)) (roots ! j)
          (length (fri_canonical_domain_at j)))
        [0..<length roots] =
       map
        (\<lambda>j. conceptual_table
          (channel_for_hash_map M) (roots ! j)
          (length (fri_canonical_domain_at j)))
        [0..<length roots]"
  proof (rule map_cong)
    show "[0..<length roots] = [0..<length roots]" by simp
    fix j
    assume "j \<in> set [0..<length roots]"
    then have j_bound: "j < length roots"
      by simp
    have root_target:
        "roots ! j \<in> transcript_absorb_message_values M"
      by (rule set_mp[OF roots_target]) (rule nth_mem[OF j_bound])
    show
      "conceptual_table
          (channel_for_hash_map (fmupd x y M)) (roots ! j)
          (length (fri_canonical_domain_at j)) =
       conceptual_table
          (channel_for_hash_map M) (roots ! j)
          (length (fri_canonical_domain_at j))"
      by (rule conceptual_table_fresh_update[
          OF fresh root_target no_first])
  qed
  show ?thesis
    unfolding fri_builder_conceptual_layers_def
    using tables by simp
qed

definition ro_conditioned_trace_challenge_evidence
where
  "ro_conditioned_trace_challenge_evidence M fr roots challenges \<longleftrightarrow>
    length challenges = length roots \<and>
    (\<forall>j < length roots. \<exists>final.
      ro_absorb_lookup_chain (channel_for_hash_map M)
        (PState adversary_initial_state) (fr # take (Suc j) roots) final \<and>
      fmlookup M (TraceFriChallenge j final) = Some (challenges ! j))"

definition ro_conditioned_composition_challenge_evidence
where
  "ro_conditioned_composition_challenge_evidence M
      fr trace_roots trace_final as dg roots challenges \<longleftrightarrow>
    length challenges = length roots \<and>
    (\<forall>j < length roots. \<exists>final.
      ro_absorb_lookup_chain (channel_for_hash_map M)
        (PState adversary_initial_state)
        (composition_fri_challenge_prefix_messages
          fr trace_roots trace_final as dg roots j)
        final \<and>
      fmlookup M (CompositionFriChallenge j final) =
        Some (challenges ! j))"

end

end
