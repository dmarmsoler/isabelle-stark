(*  Title:      Soundness_FRI_Conditioned_Quantitative_Split.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_Conditioned_Quantitative_Split
  imports
  "Stark.Soundness_FRI_Conditioned_Authenticated_Bridge" "Stark.Soundness_FRI_Full_Cover_Reasons" "Stark.Soundness_FRI_Conditioned_Builder_Split"
  "FRI_Mathematics.Multiround_Fold_Soundness"
  "Stark.Soundness_FRI_Conditioned_Query_Head"
begin

setup \<open>Native_Probability_Visibility.restore\<close>

context soundness
begin

lemma conceptual_sampled_chain_conditioned_quantitative_split:
  assumes challenge_space:
      "challenges \<in> fri_challenge_space (length challenges)"
    and round_count: "length challenges = ceil_log (Suc d)"
    and eval_power: "clength * scale = 2 ^ N"
    and rounds_le: "ceil_log (Suc d) \<le> N"
    and layer_cover:
      "\<And>j. j \<le> length challenges \<Longrightarrow>
        length (fri_canonical_domain_at j) \<le> length (layers ! j)"
    and committed_path:
      "\<And>j. j < length challenges \<Longrightarrow>
        committed j (take j challenges) = layers ! j"
    and start_not_low:
      "\<not> fri_table_low_degree_on (fri_padded_degree_bound d)
        (fri_canonical_domain_at 0)
        (fri_conditioned_layer_table 0 (layers ! 0))"
    and final_low:
      "fri_table_low_degree_on
        (fri_degree_after (length challenges) (fri_padded_degree_bound d))
        (fri_canonical_domain_at (length challenges))
        (fri_conditioned_layer_table (length challenges)
          (layers ! length challenges))"
    and sampled:
      "\<And>round_idx i.
        round_idx < length query_idxs \<Longrightarrow>
        i < length challenges \<Longrightarrow>
        fri_evidence_next_idx roots query_idxs round_idx i <
            length (fri_canonical_domain_at i) div 2 \<and>
          fri_conditioned_layer_table (Suc i) (layers ! Suc i) !
              fri_evidence_next_idx roots query_idxs round_idx i =
            fri_table_fold_value (challenges ! i)
              (fri_conditioned_layer_table i (layers ! i))
              (fri_canonical_domain_at i)
              (length (fri_canonical_domain_at i))
              (2 ^ i)
              (fri_evidence_next_idx roots query_idxs round_idx i)"
  shows
    "challenges \<in> generic_fri_bad_challenge_lists
        (length challenges)
        (fri_conditioned_bad_challenges d committed) \<or>
      (\<exists>i < length challenges.
        challenges ! i \<notin>
          fri_conditioned_bad_challenges d committed i
            (take i challenges) \<and>
        \<not> fri_table_low_degree_on
          (fri_degree_after i (fri_padded_degree_bound d))
          (fri_canonical_domain_at i)
          (fri_conditioned_layer_table i (layers ! i)) \<and>
        fri_table_low_degree_on
          (fri_degree_after (Suc i) (fri_padded_degree_bound d))
          (fri_canonical_domain_at (Suc i))
          (fri_conditioned_layer_table (Suc i) (layers ! Suc i)) \<and>
        query_idxs \<in>
          fri_conditioned_residual_query_lists roots challenges layers i)"
proof -
  let ?low = "\<lambda>i. fri_table_low_degree_on
    (fri_degree_after i (fri_padded_degree_bound d))
    (fri_canonical_domain_at i)
    (fri_conditioned_layer_table i (layers ! i))"
  have initial: "\<not> ?low 0"
    using start_not_low by simp
  obtain i where active: "i < length challenges"
    and current_not_low: "\<not> ?low i"
    and next_low: "?low (Suc i)"
    using first_true_transition[OF initial final_low] by blast
  have agreement:
      "fri_evidence_next_idx roots query_idxs r i \<in>
        fri_conditioned_agreement_indices i
          (layers ! i) (layers ! Suc i) (challenges ! i)"
    if query: "r < length query_idxs" for r
    by (rule conditioned_sample_agreement[OF eval_power])
      (use active round_count rounds_le layer_cover
        sampled[OF query active] in simp_all)
  have residual_queries:
      "query_idxs \<in>
        fri_conditioned_residual_query_lists roots challenges layers i"
    using agreement unfolding fri_conditioned_residual_query_lists_def by simp
  show ?thesis
  proof (cases "challenges ! i \<in>
      fri_conditioned_bad_challenges d committed i (take i challenges)")
    case True
    have "challenges \<in> generic_fri_bad_challenge_lists
        (length challenges) (fri_conditioned_bad_challenges d committed)"
      using challenge_space active True
      unfolding generic_fri_bad_challenge_lists_def
        fri_multiround_bad_challenge_lists_def by blast
    then show ?thesis by simp
  next
    case False
    show ?thesis
      using active False current_not_low next_low residual_queries by blast
  qed
qed


lemma authenticated_recorded_chain_conditioned_quantitative_split:
  assumes chain:
      "generic_fri_recorded_value_chain_evidence roots challenges final_value
        query_idxs round_layers"
    and eval_power: "clength * scale = 2 ^ N"
    and round_count:
      "length challenges = ceil_log (Suc d)"
    and rounds_le: "ceil_log (Suc d) \<le> N"
    and prefix_ext:
      "\<And>j. j < length challenges \<Longrightarrow> prefix_state j \<le> final_state"
    and prefix_clean:
      "\<And>j. j < length challenges \<Longrightarrow>
        \<not> hash_map_output_collision (prefix_state j)"
    and no_prefix_target:
      "\<And>j. j < length challenges \<Longrightarrow>
        \<not> hash_map_new_output_hit
          (merkle_prefix_path_targets {roots ! j} (prefix_state j))
          (prefix_state j) final_state"
    and recorded_authenticated:
      "\<And>round_idx j.
        round_idx < length query_idxs \<Longrightarrow>
        j < length challenges \<Longrightarrow>
        generic_fri_recorded_layer_chunk_authenticated roots query_idxs
          round_layers final_state round_idx j"
    and layer_at:
      "\<And>j. j < length challenges \<Longrightarrow>
        layers ! j =
          conceptual_table (prefix_state j) (roots ! j)
            (length (fri_canonical_domain_at j))"
    and final_layer:
      "layers ! length challenges =
        replicate (length (fri_canonical_domain_at (length challenges)))
          final_value"
    and start_not_low:
      "\<not> fri_table_low_degree_on (fri_padded_degree_bound d)
        (fri_canonical_domain_at 0)
        (fri_conditioned_layer_table 0 (layers ! 0))"
  shows
    "challenges \<in> generic_fri_bad_challenge_lists
        (length challenges)
        (fri_conditioned_bad_challenges d (\<lambda>j _. layers ! j)) \<or>
      (\<exists>i < length challenges.
        challenges ! i \<notin>
          fri_conditioned_bad_challenges d (\<lambda>j _. layers ! j) i
            (take i challenges) \<and>
        \<not> fri_table_low_degree_on
          (fri_degree_after i (fri_padded_degree_bound d))
          (fri_canonical_domain_at i)
          (fri_conditioned_layer_table i (layers ! i)) \<and>
        fri_table_low_degree_on
          (fri_degree_after (Suc i) (fri_padded_degree_bound d))
          (fri_canonical_domain_at (Suc i))
          (fri_conditioned_layer_table (Suc i) (layers ! Suc i)) \<and>
        query_idxs \<in>
          fri_conditioned_residual_query_lists roots challenges layers i)"
proof -
  have challenges_len: "length challenges = length roots"
    using chain
    unfolding generic_fri_recorded_value_chain_evidence_def by simp
  have challenge_space:
      "challenges \<in> fri_challenge_space (length challenges)"
    unfolding fri_challenge_space_def by simp
  have layer_cover:
      "\<And>j. j \<le> length challenges \<Longrightarrow>
        length (fri_canonical_domain_at j) \<le> length (layers ! j)"
  proof -
    fix j
    assume j_bound: "j \<le> length challenges"
    show
      "length (fri_canonical_domain_at j) \<le> length (layers ! j)"
    proof (cases "j < length challenges")
      case True
      then show ?thesis
        unfolding layer_at[OF True] by simp
    next
      case False
      then have j_eq: "j = length challenges"
        using j_bound by simp
      show ?thesis
        unfolding j_eq final_layer by simp
    qed
  qed
  have final_consistent:
      "fri_final_constant_consistent
        (fri_conditioned_layer_table (length challenges)
          (layers ! length challenges)) final_value"
    unfolding final_layer fri_conditioned_layer_table_def
      fri_final_constant_consistent_def
    by simp
  have final_len:
      "length
        (fri_conditioned_layer_table (length challenges)
          (layers ! length challenges)) =
        length (fri_canonical_domain_at (length challenges))"
    by (rule length_fri_conditioned_layer_table)
      (rule layer_cover[OF order_refl])
  have final_low:
      "fri_table_low_degree_on
        (fri_degree_after (length challenges) (fri_padded_degree_bound d))
        (fri_canonical_domain_at (length challenges))
        (fri_conditioned_layer_table (length challenges)
          (layers ! length challenges))"
    by (rule fri_final_constant_consistent_low_degree_if_lengths[
        OF final_consistent final_len])
  have sampled:
      "\<And>round_idx i.
        round_idx < length query_idxs \<Longrightarrow>
        i < length challenges \<Longrightarrow>
        fri_evidence_next_idx roots query_idxs round_idx i <
            length (fri_canonical_domain_at i) div 2 \<and>
          fri_conditioned_layer_table (Suc i) (layers ! Suc i) !
              fri_evidence_next_idx roots query_idxs round_idx i =
            fri_table_fold_value (challenges ! i)
              (fri_conditioned_layer_table i (layers ! i))
              (fri_canonical_domain_at i)
              (length (fri_canonical_domain_at i))
              (2 ^ i)
              (fri_evidence_next_idx roots query_idxs round_idx i)"
  proof -
    fix round_idx i
    assume round_bound: "round_idx < length query_idxs"
      and i_bound: "i < length challenges"
    show
      "fri_evidence_next_idx roots query_idxs round_idx i <
          length (fri_canonical_domain_at i) div 2 \<and>
        fri_conditioned_layer_table (Suc i) (layers ! Suc i) !
            fri_evidence_next_idx roots query_idxs round_idx i =
          fri_table_fold_value (challenges ! i)
            (fri_conditioned_layer_table i (layers ! i))
            (fri_canonical_domain_at i)
            (length (fri_canonical_domain_at i))
            (2 ^ i)
            (fri_evidence_next_idx roots query_idxs round_idx i)"
      apply (rule recorded_chain_conceptual_sample[
          OF chain eval_power _ round_bound i_bound])
           apply (use round_count rounds_le in simp)
          apply (rule prefix_ext)
          apply assumption
         apply (rule prefix_clean)
         apply assumption
        apply (rule no_prefix_target)
        apply assumption
       apply (rule recorded_authenticated[OF round_bound])
       apply assumption
      apply (rule layer_at)
      apply assumption
     by (rule final_layer)
  qed
  show ?thesis
    apply (rule conceptual_sampled_chain_conditioned_quantitative_split[
        where N=N and d=d and committed="\<lambda>j _. layers ! j",
        OF challenge_space round_count eval_power rounds_le layer_cover _
          start_not_low final_low sampled])
    by simp_all
qed

lemma fri_builder_authenticated_chain_online_or_quantitative_residual:
  assumes chain:
      "generic_fri_recorded_value_chain_evidence roots challenges final_value
        query_idxs round_layers"
    and eval_power: "clength * scale = 2 ^ N"
    and round_count: "length challenges = ceil_log (Suc d)"
    and rounds_le: "ceil_log (Suc d) \<le> N"
    and builder_ext: "builder_state \<le> final_state"
    and builder_clean: "\<not> hash_map_output_collision builder_state"
    and no_builder_target:
      "\<not> hash_map_new_output_hit
        (merkle_prefix_path_targets (set roots) builder_state)
        builder_state final_state"
    and authenticated:
      "generic_fri_recorded_chunks_authenticated roots query_idxs
        round_layers final_state"
    and start_not_low:
      "\<not> fri_table_low_degree_on (fri_padded_degree_bound d)
        (fri_canonical_domain_at 0)
        (fri_conditioned_layer_table 0
          (fri_builder_conceptual_layers roots builder_state final_value ! 0))"
  shows
    "(\<exists>j < length challenges.
        challenges ! j \<in>
          fri_online_bad_challenges d j builder_state (roots ! j)) \<or>
      (\<exists>i < length challenges.
        challenges ! i \<notin>
          fri_conditioned_bad_challenges d
            (\<lambda>j _. fri_builder_conceptual_layers roots builder_state
              final_value ! j)
            i (take i challenges) \<and>
        \<not> fri_table_low_degree_on
          (fri_degree_after i (fri_padded_degree_bound d))
          (fri_canonical_domain_at i)
          (fri_conditioned_layer_table i
            (fri_builder_conceptual_layers roots builder_state
              final_value ! i)) \<and>
        fri_table_low_degree_on
          (fri_degree_after (Suc i) (fri_padded_degree_bound d))
          (fri_canonical_domain_at (Suc i))
          (fri_conditioned_layer_table (Suc i)
            (fri_builder_conceptual_layers roots builder_state
              final_value ! Suc i)) \<and>
        query_idxs \<in>
          fri_conditioned_residual_query_lists roots challenges
            (fri_builder_conceptual_layers roots builder_state final_value) i)"
proof -
  let ?layers =
    "fri_builder_conceptual_layers roots builder_state final_value"
  have lengths: "length challenges = length roots"
    using chain
    unfolding generic_fri_recorded_value_chain_evidence_def
    by simp
  have no_singleton:
      "\<And>j. j < length challenges \<Longrightarrow>
        \<not> hash_map_new_output_hit
          (merkle_prefix_path_targets {roots ! j} builder_state)
          builder_state final_state"
  proof -
    fix j
    assume j_bound: "j < length challenges"
    have root_bound: "j < length roots"
      using j_bound lengths by simp
    have root_mem: "roots ! j \<in> set roots"
      by (rule nth_mem[OF root_bound])
    have target_subset:
        "merkle_prefix_path_targets {roots ! j} builder_state \<subseteq>
          merkle_prefix_path_targets (set roots) builder_state"
      by (rule merkle_prefix_path_targets_mono)
        (use root_mem in auto)
    show
      "\<not> hash_map_new_output_hit
        (merkle_prefix_path_targets {roots ! j} builder_state)
        builder_state final_state"
    proof
      assume hit:
          "hash_map_new_output_hit
            (merkle_prefix_path_targets {roots ! j} builder_state)
            builder_state final_state"
      have
          "hash_map_new_output_hit
            (merkle_prefix_path_targets (set roots) builder_state)
            builder_state final_state"
        by (rule hash_map_new_output_hit_subset[OF target_subset hit])
      then show False
        using no_builder_target by contradiction
    qed
  qed
  have recorded_authenticated:
      "\<And>round_idx j.
        round_idx < length query_idxs \<Longrightarrow>
        j < length challenges \<Longrightarrow>
        generic_fri_recorded_layer_chunk_authenticated roots query_idxs
          round_layers final_state round_idx j"
  proof -
    fix round_idx j
    assume round_bound: "round_idx < length query_idxs"
      and layer_bound: "j < length challenges"
    have root_bound: "j < length roots"
      using layer_bound lengths by simp
    have authenticated_chunk:
        "fri_layer_chunk_authenticated
          (roots ! j)
          (fri_evidence_layer_len roots j)
          (fri_evidence_layer_idx roots query_idxs round_idx j)
          (round_layers ! round_idx ! j) final_state"
      using authenticated round_bound root_bound
      unfolding generic_fri_recorded_chunks_authenticated_def
      by auto
    then show
        "generic_fri_recorded_layer_chunk_authenticated roots query_idxs
          round_layers final_state round_idx j"
      unfolding generic_fri_recorded_layer_chunk_authenticated_def .
  qed
  have layer_at:
      "\<And>j. j < length challenges \<Longrightarrow>
        ?layers ! j =
          conceptual_table builder_state (roots ! j)
            (length (fri_canonical_domain_at j))"
    using lengths by (simp add: fri_builder_conceptual_layers_at)
  have final_layer:
      "?layers ! length challenges =
        replicate
          (length (fri_canonical_domain_at (length challenges)))
          final_value"
    using lengths
      fri_builder_conceptual_layers_final[
        of roots builder_state final_value]
    by simp
  have split:
      "challenges \<in>
          generic_fri_bad_challenge_lists (length challenges)
            (fri_conditioned_bad_challenges d (\<lambda>j _. ?layers ! j)) \<or>
        (\<exists>i < length challenges.
          challenges ! i \<notin>
            fri_conditioned_bad_challenges d (\<lambda>j _. ?layers ! j) i
              (take i challenges) \<and>
          \<not> fri_table_low_degree_on
            (fri_degree_after i (fri_padded_degree_bound d))
            (fri_canonical_domain_at i)
            (fri_conditioned_layer_table i (?layers ! i)) \<and>
          fri_table_low_degree_on
            (fri_degree_after (Suc i) (fri_padded_degree_bound d))
            (fri_canonical_domain_at (Suc i))
            (fri_conditioned_layer_table (Suc i) (?layers ! Suc i)) \<and>
          query_idxs \<in>
            fri_conditioned_residual_query_lists roots challenges ?layers i)"
    by (rule authenticated_recorded_chain_conditioned_quantitative_split[
        where prefix_state="\<lambda>_. builder_state" and layers="?layers",
        OF chain eval_power round_count rounds_le])
      (use builder_ext builder_clean no_singleton recorded_authenticated
        layer_at final_layer start_not_low in auto)
  from split show ?thesis
  proof
    assume cover:
        "challenges \<in>
          generic_fri_bad_challenge_lists (length challenges)
            (fri_conditioned_bad_challenges d (\<lambda>j _. ?layers ! j))"
    have online:
        "\<exists>j < length challenges.
          challenges ! j \<in>
            fri_online_bad_challenges d j builder_state (roots ! j)"
      by (rule fri_builder_bad_challenge_cover_imp_online_bad[
        OF cover lengths])
    then show ?thesis by simp
  next
    assume residual:
        "\<exists>i < length challenges.
          challenges ! i \<notin>
            fri_conditioned_bad_challenges d (\<lambda>j _. ?layers ! j) i
              (take i challenges) \<and>
          \<not> fri_table_low_degree_on
            (fri_degree_after i (fri_padded_degree_bound d))
            (fri_canonical_domain_at i)
            (fri_conditioned_layer_table i (?layers ! i)) \<and>
          fri_table_low_degree_on
            (fri_degree_after (Suc i) (fri_padded_degree_bound d))
            (fri_canonical_domain_at (Suc i))
            (fri_conditioned_layer_table (Suc i) (?layers ! Suc i)) \<and>
          query_idxs \<in>
            fri_conditioned_residual_query_lists roots challenges ?layers i"
    then show ?thesis by simp
  qed
qed


lemma fri_builder_authenticated_chain_online_or_quantitative_query:
  assumes chain:
      "generic_fri_recorded_value_chain_evidence roots challenges final_value
        query_idxs round_layers"
    and eval_power: "clength * scale = 2 ^ N"
    and round_count: "length challenges = ceil_log (Suc d)"
    and rounds_le: "ceil_log (Suc d) \<le> N"
    and builder_ext: "builder_state \<le> final_state"
    and builder_clean: "\<not> hash_map_output_collision builder_state"
    and no_builder_target:
      "\<not> hash_map_new_output_hit
        (merkle_prefix_path_targets (set roots) builder_state)
        builder_state final_state"
    and authenticated:
      "generic_fri_recorded_chunks_authenticated roots query_idxs
        round_layers final_state"
    and start_not_low:
      "\<not> fri_table_low_degree_on (fri_padded_degree_bound d)
        (fri_canonical_domain_at 0)
        (fri_conditioned_layer_table 0
          (fri_builder_conceptual_layers roots builder_state final_value ! 0))"
    and query_space: "query_idxs \<in> fri_query_index_list_space"
  shows "(\<exists>j < length challenges.
      challenges ! j \<in> fri_online_bad_challenges d j builder_state (roots ! j)) \<or>
    (\<exists>i < length challenges.
      query_idxs \<in> fri_conditioned_quantitative_residual_query_lists_at
        d roots challenges final_value builder_state i)"
  using fri_builder_authenticated_chain_online_or_quantitative_residual[
    OF chain eval_power round_count rounds_le builder_ext builder_clean
      no_builder_target authenticated start_not_low] query_space
  unfolding fri_conditioned_quantitative_residual_query_lists_at_def
  by blast

end

end
