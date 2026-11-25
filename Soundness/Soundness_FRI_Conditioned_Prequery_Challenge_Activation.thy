(*  Title:      Soundness_FRI_Conditioned_Prequery_Challenge_Activation.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_Conditioned_Prequery_Challenge_Activation
  imports
  "Stark.Soundness_FRI_Conditioned_Prequery_Drift_Base" "Stark.Soundness_FRI_Conditioned_Prequery_Challenge_Fibers"
begin

context soundness
begin

lemma ro_conditioned_augmented_absorbed_query_relation_challenge_drift_subset:
  assumes fresh: "fmlookup M x = None"
    and drift:
      "hash_state_relation_drift_activation
        ro_conditioned_augmented_absorbed_query_relation M x y"
  shows
    "y \<in> conditioned_fri_relation_drift_targets M x \<union>
      ro_conditioned_trace_nondegenerate_challenge_drift_values M x \<union>
      ro_conditioned_composition_nondegenerate_challenge_drift_values M x"
proof (cases "y \<in> conditioned_fri_relation_drift_targets M x")
  case True
  then show ?thesis by blast
next
  case False
  then have no_target:
      "y \<notin> conditioned_fri_relation_drift_targets M x" .
  from drift obtain k z where
    key_neq: "k \<noteq> x"
    and active_new:
      "hash_state_relation_active
        ro_conditioned_augmented_absorbed_query_relation
        (fmupd x y M) k z"
    and inactive_old:
      "\<not> hash_state_relation_active
        ro_conditioned_augmented_absorbed_query_relation M k z"
    unfolding hash_state_relation_drift_activation_def by blast
  have lookup_new: "fmlookup (fmupd x y M) k = Some z"
    and rel_new:
      "ro_conditioned_augmented_absorbed_query_relation
        (fmupd x y M) k z"
    using active_new
    unfolding hash_state_relation_active_def by blast+
  have lookup_old: "fmlookup M k = Some z"
    using lookup_new key_neq by simp
  from rel_new show ?thesis
    unfolding ro_conditioned_augmented_absorbed_query_relation_def
  proof
    assume residual_new:
      "ro_conditioned_residual_absorbed_query_relation
        (fmupd x y M) k z"
    from ro_conditioned_residual_absorbed_query_relationD[
      OF residual_new]
    obtain fr trace_roots trace_final as dg
        composition_roots composition_final
        query_chunks raws query_start final j where
      clean_new:
        "\<not> hash_map_output_collision
          (channel_for_hash_map (fmupd x y M))"
      and no_initial_new:
        "PState adversary_initial_state \<notin>
          hash_map_output_values (channel_for_hash_map (fmupd x y M))"
      and trace_len: "length trace_roots = ceil_log clength"
      and alpha_len: "length as = length spec"
      and composition_len:
        "length composition_roots = ceil_log (Suc (to_nat dg))"
      and degree_bound: "to_nat dg \<le> maxDegree"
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
          ro_conditioned_combined_residual_query_lists (fmupd x y M)
            fr trace_roots trace_final as dg composition_roots
            composition_final"
      and j_bound: "j < rounds"
      and k_eq: "k = QueryIndexChallenge j final"
      and z_eq: "z = raws ! j"
      .
    from ro_conditioned_absorbed_query_header_fresh_update_pullback[
      OF fresh key_neq lookup_new clean_new no_initial_new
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
    have trace_target:
        "set trace_roots \<subseteq> transcript_absorb_message_values M"
      and composition_target:
        "set composition_roots \<subseteq> transcript_absorb_message_values M"
      using messages_target
      unfolding verifier_header_messages_def by simp_all
    have contradiction_from_old:
      "map (\<lambda>raw. index (to_nat raw)) raws \<in>
          ro_conditioned_combined_residual_query_lists M
            fr trace_roots trace_final as dg composition_roots
            composition_final
        \<Longrightarrow> False"
    proof -
      assume raws_in_old:
        "map (\<lambda>raw. index (to_nat raw)) raws \<in>
          ro_conditioned_combined_residual_query_lists M
            fr trace_roots trace_final as dg composition_roots
            composition_final"
      have rel_old:
          "ro_conditioned_residual_absorbed_query_relation M k z"
        unfolding ro_conditioned_residual_absorbed_query_relation_def Let_def
        using clean_old no_initial_old trace_len alpha_len composition_len
          degree_bound header_chain_old query_chain_old raws_len raws_in_old
          j_bound k_eq z_eq
        by blast
      show False
        using inactive_old lookup_old rel_old
        unfolding hash_state_relation_active_def ro_conditioned_augmented_absorbed_query_relation_def
        by blast
    qed
    have trace_or_composition:
        "map (\<lambda>raw. index (to_nat raw)) raws \<in>
            ro_conditioned_trace_residual_query_lists
              (fmupd x y M) fr trace_roots trace_final \<or>
         map (\<lambda>raw. index (to_nat raw)) raws \<in>
            ro_conditioned_composition_residual_query_lists
              (fmupd x y M) fr trace_roots trace_final as dg
              composition_roots composition_final"
      using raws_in_new
      unfolding ro_conditioned_combined_residual_query_lists_def
      by blast
    from trace_or_composition show ?thesis
    proof
      assume trace_residual_new:
          "map (\<lambda>raw. index (to_nat raw)) raws \<in>
            ro_conditioned_trace_residual_query_lists
              (fmupd x y M) fr trace_roots trace_final"
      from trace_residual_new obtain i where
        i_bound: "i < length trace_roots"
        and at_new:
          "map (\<lambda>raw. index (to_nat raw)) raws \<in>
            ro_conditioned_trace_residual_query_lists_at
              (fmupd x y M) fr trace_roots trace_final i"
        unfolding ro_conditioned_trace_residual_query_lists_def
        by blast
      from at_new obtain b where
        evidence_new:
          "ro_conditioned_trace_challenge_evidence_at
            (fmupd x y M) fr trace_roots i b"
        and value_new:
          "map (\<lambda>raw. index (to_nat raw)) raws \<in>
            ro_conditioned_trace_residual_query_lists_at_value
              (fmupd x y M) trace_roots b trace_final i"
        unfolding ro_conditioned_trace_residual_query_lists_at_def
          ro_conditioned_trace_challenge_values_at_def
        by blast
      have value_stable:
          "ro_conditioned_trace_residual_query_lists_at_value
              (fmupd x y M) trace_roots b trace_final i =
            ro_conditioned_trace_residual_query_lists_at_value
              M trace_roots b trace_final i"
        unfolding ro_conditioned_trace_residual_query_lists_at_value_def
        by (rule
          fri_conditioned_quantitative_residual_query_lists_at_value_fresh_update[
            OF fresh trace_target no_target])
      have value_old:
          "map (\<lambda>raw. index (to_nat raw)) raws \<in>
            ro_conditioned_trace_residual_query_lists_at_value
              M trace_roots b trace_final i"
        using value_new value_stable by simp
      from evidence_new obtain challenge_state where
        challenge_chain_new:
          "ro_absorb_lookup_chain
            (channel_for_hash_map (fmupd x y M))
            (PState adversary_initial_state)
            (fr # take (Suc i) trace_roots) challenge_state"
        and challenge_lookup_new:
          "fmlookup (fmupd x y M)
            (TraceFriChallenge i challenge_state) = Some b"
        unfolding ro_conditioned_trace_challenge_evidence_at_def
        by blast
      show ?thesis
      proof (cases "TraceFriChallenge i challenge_state = x")
        case False
        have challenge_lookup_old:
            "fmlookup M (TraceFriChallenge i challenge_state) = Some b"
          using challenge_lookup_new False by simp
        have challenge_state_target:
            "challenge_state \<in>
              trace_fri_challenge_state_values M \<union>
                composition_fri_challenge_state_values M"
          using trace_fri_challenge_lookup_state_value[
            OF challenge_lookup_old]
          by blast
        have challenge_chain_old:
            "ro_absorb_lookup_chain (channel_for_hash_map M)
              (PState adversary_initial_state)
              (fr # take (Suc i) trace_roots) challenge_state"
          by (rule
            ro_absorb_lookup_chain_conditioned_fri_fresh_update_pullback[
              OF fresh challenge_chain_new challenge_state_target no_target])
        have evidence_old:
            "ro_conditioned_trace_challenge_evidence_at
              M fr trace_roots i b"
          unfolding ro_conditioned_trace_challenge_evidence_at_def
          using i_bound challenge_chain_old challenge_lookup_old by blast
        have at_old:
            "map (\<lambda>raw. index (to_nat raw)) raws \<in>
              ro_conditioned_trace_residual_query_lists_at
                M fr trace_roots trace_final i"
          unfolding ro_conditioned_trace_residual_query_lists_at_def
            ro_conditioned_trace_challenge_values_at_def
          using evidence_old value_old by blast
        have raws_in_old:
            "map (\<lambda>raw. index (to_nat raw)) raws \<in>
              ro_conditioned_combined_residual_query_lists M
                fr trace_roots trace_final as dg composition_roots
                composition_final"
          unfolding ro_conditioned_combined_residual_query_lists_def
            ro_conditioned_trace_residual_query_lists_def
          using i_bound at_old by blast
        show ?thesis
          using contradiction_from_old[OF raws_in_old] by blast
      next
        case True
        have b_eq: "b = y"
          using challenge_lookup_new True by simp
        have challenge_chain_old:
            "ro_absorb_lookup_chain (channel_for_hash_map M)
              (PState adversary_initial_state)
              (fr # take (Suc i) trace_roots) challenge_state"
          using challenge_chain_new
          by (simp only: True[symmetric]
            ro_absorb_lookup_chain_trace_fri_challenge_update)
        let ?qs = "map (\<lambda>raw. index (to_nat raw)) raws"
        have quantitative_old:
            "?qs \<in>
              fri_conditioned_quantitative_residual_query_lists_at_value
                (clength - 1) trace_roots b trace_final
                (channel_for_hash_map M) i"
          using value_old
          unfolding ro_conditioned_trace_residual_query_lists_at_value_def .
        have round_list_bound: "j < length ?qs"
          using raws_len j_bound by simp
        have query_entry: "?qs ! j = index (to_nat z)"
          using raws_len j_bound z_eq by simp
        have not_degenerate:
            "?qs \<notin> fri_conditioned_quantitative_degenerate_query_lists_at (clength - 1) trace_roots trace_final
              (channel_for_hash_map M) i j"
        proof
          assume degenerate_list:
              "?qs \<in> fri_conditioned_quantitative_degenerate_query_lists_at (clength - 1) trace_roots trace_final
              (channel_for_hash_map M) i j"
          have trace_degenerate_old:
              "?qs \<in>
                ro_conditioned_trace_degenerate_query_lists_at
                  M trace_roots trace_final i j"
            using degenerate_list
            unfolding ro_conditioned_trace_degenerate_query_lists_at_def .
          have degenerate_rel_old:
              "ro_conditioned_degenerate_absorbed_query_relation M k z"
            unfolding
              ro_conditioned_degenerate_absorbed_query_relation_def Let_def
            using clean_old no_initial_old trace_len alpha_len
              composition_len degree_bound header_chain_old query_chain_old
              raws_len i_bound trace_degenerate_old j_bound k_eq z_eq
            by blast
          show False
            using inactive_old lookup_old degenerate_rel_old
            unfolding hash_state_relation_active_def ro_conditioned_augmented_absorbed_query_relation_def
            by blast
        qed
        have singleton:
            "fri_evidence_next_idx trace_roots
                [index (to_nat z)] 0 i \<in>
              fri_conditioned_agreement_indices i
                (fri_builder_conceptual_layers trace_roots
                  (channel_for_hash_map M) trace_final ! i)
                (fri_builder_conceptual_layers trace_roots
                  (channel_for_hash_map M) trace_final ! Suc i) b \<and>
              fri_evidence_next_idx trace_roots
                [index (to_nat z)] 0 i \<notin>
              fri_conditioned_degenerate_agreement_indices i
                (fri_builder_conceptual_layers trace_roots
                  (channel_for_hash_map M) trace_final ! i)
                (fri_builder_conceptual_layers trace_roots
                  (channel_for_hash_map M) trace_final ! Suc i)"
          by (rule quantitative_residual_singleton_nondegenerate[
            OF quantitative_old round_list_bound query_entry not_degenerate])
        have trace_final_target:
            "trace_final \<in> transcript_absorb_message_values M"
          using messages_target
          unfolding verifier_header_messages_def by simp
        let ?u =
          "if Suc i < length trace_roots
           then trace_roots ! Suc i else trace_final"
        have successor_target:
            "?u \<in> transcript_absorb_message_values M"
          using trace_target trace_final_target by auto
        have z_target:
            "z \<in> hash_map_output_values (channel_for_hash_map M)"
          by (rule hash_map_output_valuesI)
            (use lookup_old in \<open>simp add: channel_for_hash_map_def\<close>)
        have candidate:
            "y \<in>
              ro_conditioned_trace_nondegenerate_challenge_candidates
                M x ?u z"
          unfolding
            ro_conditioned_trace_nondegenerate_challenge_candidates_def
            Let_def
          using trace_len i_bound challenge_chain_old True b_eq
            singleton
          by blast
        have
            "y \<in>
              ro_conditioned_trace_nondegenerate_challenge_drift_values M x"
          unfolding
            ro_conditioned_trace_nondegenerate_challenge_drift_values_def
          using successor_target z_target candidate by blast
        then show ?thesis by simp
      qed
    next
      assume composition_residual_new:
          "map (\<lambda>raw. index (to_nat raw)) raws \<in>
            ro_conditioned_composition_residual_query_lists
              (fmupd x y M) fr trace_roots trace_final as dg
              composition_roots composition_final"
      from composition_residual_new obtain i where
        i_bound: "i < length composition_roots"
        and at_new:
          "map (\<lambda>raw. index (to_nat raw)) raws \<in>
            ro_conditioned_composition_residual_query_lists_at
              (fmupd x y M) fr trace_roots trace_final as dg
              composition_roots composition_final i"
        unfolding ro_conditioned_composition_residual_query_lists_def
        by blast
      from at_new obtain b where
        evidence_new:
          "ro_conditioned_composition_challenge_evidence_at
            (fmupd x y M) fr trace_roots trace_final as dg
            composition_roots i b"
        and value_new:
          "map (\<lambda>raw. index (to_nat raw)) raws \<in>
            ro_conditioned_composition_residual_query_lists_at_value
              (fmupd x y M) dg composition_roots b composition_final i"
        unfolding ro_conditioned_composition_residual_query_lists_at_def
          ro_conditioned_composition_challenge_values_at_def
        by blast
      let ?qs = "map (\<lambda>raw. index (to_nat raw)) raws"
      have quantitative_new:
          "?qs \<in>
            fri_conditioned_quantitative_residual_query_lists_at_value
              (to_nat dg) composition_roots b composition_final
              (channel_for_hash_map (fmupd x y M)) i"
        using value_new degree_bound
        unfolding
          ro_conditioned_composition_residual_query_lists_at_value_def
        by simp
      have quantitative_stable:
          "fri_conditioned_quantitative_residual_query_lists_at_value
              (to_nat dg) composition_roots b composition_final
              (channel_for_hash_map (fmupd x y M)) i =
            fri_conditioned_quantitative_residual_query_lists_at_value
              (to_nat dg) composition_roots b composition_final
              (channel_for_hash_map M) i"
        by (rule
          fri_conditioned_quantitative_residual_query_lists_at_value_fresh_update[
            OF fresh composition_target no_target])
      have quantitative_old:
          "?qs \<in>
            fri_conditioned_quantitative_residual_query_lists_at_value
              (to_nat dg) composition_roots b composition_final
              (channel_for_hash_map M) i"
        using quantitative_new quantitative_stable by simp
      from evidence_new obtain challenge_state where
        challenge_chain_new:
          "ro_absorb_lookup_chain
            (channel_for_hash_map (fmupd x y M))
            (PState adversary_initial_state)
            (composition_fri_challenge_prefix_messages
              fr trace_roots trace_final as dg composition_roots i)
            challenge_state"
        and challenge_lookup_new:
          "fmlookup (fmupd x y M)
            (CompositionFriChallenge i challenge_state) = Some b"
        unfolding ro_conditioned_composition_challenge_evidence_at_def
        by blast
      show ?thesis
      proof (cases "CompositionFriChallenge i challenge_state = x")
        case False
        have challenge_lookup_old:
            "fmlookup M (CompositionFriChallenge i challenge_state) = Some b"
          using challenge_lookup_new False by simp
        have challenge_state_target:
            "challenge_state \<in>
              trace_fri_challenge_state_values M \<union>
                composition_fri_challenge_state_values M"
          using composition_fri_challenge_lookup_state_value[
            OF challenge_lookup_old]
          by blast
        have challenge_chain_old:
            "ro_absorb_lookup_chain (channel_for_hash_map M)
              (PState adversary_initial_state)
              (composition_fri_challenge_prefix_messages
                fr trace_roots trace_final as dg composition_roots i)
              challenge_state"
          by (rule
            ro_absorb_lookup_chain_conditioned_fri_fresh_update_pullback[
              OF fresh challenge_chain_new challenge_state_target no_target])
        have evidence_old:
            "ro_conditioned_composition_challenge_evidence_at
              M fr trace_roots trace_final as dg composition_roots i b"
          unfolding ro_conditioned_composition_challenge_evidence_at_def
          using i_bound challenge_chain_old challenge_lookup_old by blast
        have value_old:
            "?qs \<in>
              ro_conditioned_composition_residual_query_lists_at_value
                M dg composition_roots b composition_final i"
          using quantitative_old degree_bound
          unfolding
            ro_conditioned_composition_residual_query_lists_at_value_def
          by simp
        have at_old:
            "?qs \<in>
              ro_conditioned_composition_residual_query_lists_at
                M fr trace_roots trace_final as dg
                composition_roots composition_final i"
          unfolding ro_conditioned_composition_residual_query_lists_at_def
            ro_conditioned_composition_challenge_values_at_def
          using evidence_old value_old by blast
        have raws_in_old:
            "?qs \<in>
              ro_conditioned_combined_residual_query_lists M
                fr trace_roots trace_final as dg composition_roots
                composition_final"
          unfolding ro_conditioned_combined_residual_query_lists_def
            ro_conditioned_composition_residual_query_lists_def
          using i_bound at_old by blast
        show ?thesis
          using contradiction_from_old[OF raws_in_old] by blast
      next
        case True
        have b_eq: "b = y"
          using challenge_lookup_new True by simp
        have challenge_chain_old:
            "ro_absorb_lookup_chain (channel_for_hash_map M)
              (PState adversary_initial_state)
              (composition_fri_challenge_prefix_messages
                fr trace_roots trace_final as dg composition_roots i)
              challenge_state"
          using challenge_chain_new
          by (simp only: True[symmetric]
            ro_absorb_lookup_chain_composition_fri_challenge_update)
        have round_list_bound: "j < length ?qs"
          using raws_len j_bound by simp
        have query_entry: "?qs ! j = index (to_nat z)"
          using raws_len j_bound z_eq by simp
        have not_degenerate:
            "?qs \<notin> fri_conditioned_quantitative_degenerate_query_lists_at (to_nat dg) composition_roots composition_final
              (channel_for_hash_map M) i j"
        proof
          assume degenerate_list:
              "?qs \<in> fri_conditioned_quantitative_degenerate_query_lists_at (to_nat dg) composition_roots composition_final
              (channel_for_hash_map M) i j"
          have composition_degenerate_old:
              "?qs \<in>
                ro_conditioned_composition_degenerate_query_lists_at
                  M dg composition_roots composition_final i j"
            using degenerate_list degree_bound
            unfolding
              ro_conditioned_composition_degenerate_query_lists_at_def
            by simp
          have degenerate_rel_old:
              "ro_conditioned_degenerate_absorbed_query_relation M k z"
            unfolding
              ro_conditioned_degenerate_absorbed_query_relation_def Let_def
            using clean_old no_initial_old trace_len alpha_len
              composition_len degree_bound header_chain_old query_chain_old
              raws_len i_bound composition_degenerate_old j_bound k_eq z_eq
            by blast
          show False
            using inactive_old lookup_old degenerate_rel_old
            unfolding hash_state_relation_active_def ro_conditioned_augmented_absorbed_query_relation_def
            by blast
        qed
        have singleton:
            "fri_evidence_next_idx composition_roots
                [index (to_nat z)] 0 i \<in>
              fri_conditioned_agreement_indices i
                (fri_builder_conceptual_layers composition_roots
                  (channel_for_hash_map M) composition_final ! i)
                (fri_builder_conceptual_layers composition_roots
                  (channel_for_hash_map M) composition_final ! Suc i) b \<and>
              fri_evidence_next_idx composition_roots
                [index (to_nat z)] 0 i \<notin>
              fri_conditioned_degenerate_agreement_indices i
                (fri_builder_conceptual_layers composition_roots
                  (channel_for_hash_map M) composition_final ! i)
                (fri_builder_conceptual_layers composition_roots
                  (channel_for_hash_map M) composition_final ! Suc i)"
          by (rule quantitative_residual_singleton_nondegenerate[
            OF quantitative_old round_list_bound query_entry not_degenerate])
        have composition_final_target:
            "composition_final \<in> transcript_absorb_message_values M"
          using messages_target
          unfolding verifier_header_messages_def by simp
        let ?u =
          "if Suc i < length composition_roots
           then composition_roots ! Suc i else composition_final"
        have successor_target:
            "?u \<in> transcript_absorb_message_values M"
          using composition_target composition_final_target by auto
        have z_target:
            "z \<in> hash_map_output_values (channel_for_hash_map M)"
          by (rule hash_map_output_valuesI)
            (use lookup_old in \<open>simp add: channel_for_hash_map_def\<close>)
        have candidate:
            "y \<in>
              ro_conditioned_composition_nondegenerate_challenge_candidates
                M x ?u z"
          unfolding
            ro_conditioned_composition_nondegenerate_challenge_candidates_def
            Let_def
          using trace_len alpha_len degree_bound composition_len i_bound
            challenge_chain_old True b_eq singleton
          by blast
        have
            "y \<in>
              ro_conditioned_composition_nondegenerate_challenge_drift_values
                M x"
          unfolding
            ro_conditioned_composition_nondegenerate_challenge_drift_values_def
          using successor_target z_target candidate by blast
        then show ?thesis by simp
      qed
    qed
  next
    assume degenerate_new:
      "ro_conditioned_degenerate_absorbed_query_relation
        (fmupd x y M) k z"
    have degenerate_old:
        "ro_conditioned_degenerate_absorbed_query_relation M k z"
      by (rule
        ro_conditioned_degenerate_absorbed_query_relation_fresh_update_pullback[
          OF fresh key_neq lookup_new degenerate_new no_target])
    show ?thesis
      using inactive_old lookup_old degenerate_old
      unfolding hash_state_relation_active_def ro_conditioned_augmented_absorbed_query_relation_def
      by blast
  qed
qed
lemma ro_conditioned_augmented_absorbed_query_relation_trace_challenge_drift_subset:
  assumes fresh: "fmlookup M x = None"
    and x_trace: "x = TraceFriChallenge c ast"
    and drift:
      "hash_state_relation_drift_activation
        ro_conditioned_augmented_absorbed_query_relation M x y"
  shows
    "y \<in> conditioned_fri_relation_drift_targets M x \<union>
      ro_conditioned_trace_nondegenerate_challenge_drift_values M x"
proof -
  have other_empty: "ro_conditioned_composition_nondegenerate_challenge_drift_values M x = {}"
    using x_trace
    unfolding ro_conditioned_composition_nondegenerate_challenge_drift_values_def
      ro_conditioned_composition_nondegenerate_challenge_candidates_def Let_def by auto
  show ?thesis
    using ro_conditioned_augmented_absorbed_query_relation_challenge_drift_subset[OF fresh drift]
      other_empty by auto
qed

lemma ro_conditioned_augmented_absorbed_query_relation_composition_challenge_drift_subset:
  assumes fresh: "fmlookup M x = None"
    and x_composition: "x = CompositionFriChallenge c ast"
    and drift:
      "hash_state_relation_drift_activation
        ro_conditioned_augmented_absorbed_query_relation M x y"
  shows
    "y \<in> conditioned_fri_relation_drift_targets M x \<union>
      ro_conditioned_composition_nondegenerate_challenge_drift_values M x"
proof -
  have other_empty: "ro_conditioned_trace_nondegenerate_challenge_drift_values M x = {}"
    using x_composition
    unfolding ro_conditioned_trace_nondegenerate_challenge_drift_values_def
      ro_conditioned_trace_nondegenerate_challenge_candidates_def Let_def by auto
  show ?thesis
    using ro_conditioned_augmented_absorbed_query_relation_challenge_drift_subset[OF fresh drift]
      other_empty by auto
qed

end

end
