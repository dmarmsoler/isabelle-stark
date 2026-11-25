(*  Title:      Soundness_FRI_Conditioned_Explicit_Residual_Complete_List_Classification.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_Conditioned_Explicit_Residual_Complete_List_Classification
  imports
  "Stark.Soundness_FRI_Conditioned_Security_Bridge" "Stark.Soundness_FRI_Conditioned_Builder_Split" "Stark.Soundness_FRI_First_Root_RO_Prequery_Bridge"
begin

context soundness
begin

lemma fri_builder_conceptual_layers_stable_if_no_target:
  assumes ext: "s \<le> t"
    and no_target:
      "\<not> hash_map_new_output_hit
        (merkle_prefix_path_targets (set roots) s) s t"
  shows
    "fri_builder_conceptual_layers roots t final_value =
      fri_builder_conceptual_layers roots s final_value"
proof -
  have table_eq:
      "\<And>j. j < length roots \<Longrightarrow>
        conceptual_table t (roots ! j)
            (length (fri_canonical_domain_at j)) =
          conceptual_table s (roots ! j)
            (length (fri_canonical_domain_at j))"
  proof -
    fix j
    assume j_bound: "j < length roots"
    have root_mem: "roots ! j \<in> set roots"
      by (rule nth_mem[OF j_bound])
    have singleton_subset:
        "merkle_prefix_path_targets {roots ! j} s \<subseteq>
          merkle_prefix_path_targets (set roots) s"
      by (rule merkle_prefix_path_targets_mono) (use root_mem in auto)
    have no_singleton:
        "\<not> hash_map_new_output_hit
          (merkle_prefix_path_targets {roots ! j} s) s t"
      using no_target
        hash_map_new_output_hit_subset[OF singleton_subset]
      by blast
    show
      "conceptual_table t (roots ! j)
          (length (fri_canonical_domain_at j)) =
        conceptual_table s (roots ! j)
          (length (fri_canonical_domain_at j))"
      by (rule conceptual_table_prefix_stable_if_no_target[
          OF ext no_singleton])
  qed
  show ?thesis
    unfolding fri_builder_conceptual_layers_def
    by (simp add: table_eq)
qed

lemma fri_checked_builder_merkle_targets_card_bound_from_head:
  assumes trace_len:
      "length (staged_trace_fri_roots data) = ceil_log clength"
    and composition_len:
      "length (staged_composition_fri_roots data) \<le>
        ceil_log (maxDegree + 1)"
    and domain:
      "card (fmdom' (HashMap s)) \<le> q"
  shows
    "card (fri_checked_builder_merkle_targets data s) \<le>
      ceil_log clength + ceil_log (maxDegree + 1) + 2 * q"
proof -
  have roots_card:
      "card
          (set (staged_trace_fri_roots data) \<union>
            set (staged_composition_fri_roots data)) \<le>
        ceil_log clength + ceil_log (maxDegree + 1)"
  proof -
    have "card
        (set (staged_trace_fri_roots data) \<union>
          set (staged_composition_fri_roots data)) \<le>
        card (set (staged_trace_fri_roots data)) +
          card (set (staged_composition_fri_roots data))"
      by (rule card_Un_le)
    also have "... \<le>
        length (staged_trace_fri_roots data) +
          length (staged_composition_fri_roots data)"
      by (rule add_mono; rule card_length)
    also have "... \<le>
        ceil_log clength + ceil_log (maxDegree + 1)"
      using trace_len composition_len by simp
    finally show ?thesis .
  qed
  have target_card:
      "card (fri_checked_builder_merkle_targets data s) \<le>
        card
          (set (staged_trace_fri_roots data) \<union>
            set (staged_composition_fri_roots data)) +
          2 * card (fmdom' (HashMap s))"
    unfolding fri_checked_builder_merkle_targets_def
    by (rule card_merkle_prefix_path_targets_le) simp
  show ?thesis
    using target_card roots_card domain by linarith
qed

end

end
