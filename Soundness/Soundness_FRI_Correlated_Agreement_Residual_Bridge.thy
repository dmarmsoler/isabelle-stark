(*  Title:      Soundness_FRI_Correlated_Agreement_Residual_Bridge.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_Correlated_Agreement_Residual_Bridge
 imports
  "Stark.Soundness_FRI_Correlated_Agreement_Query_Support"
begin

context soundness
begin

lemma fri_mca_mod_image_card_bound:
 fixes n k :: nat and Q :: "nat set"
 assumes Q: "Q \<subseteq> query_sample_space" and pos: "0<n"
   and image: "card ((\<lambda>q. q mod n) ` Q) \<le> k"
 shows "card Q \<le> modulo_preimage_card_envelope query_sample_space_size n k"
proof -
 let ?S = "(\<lambda>q. q mod n) ` Q"
 have S: "?S \<subseteq> {..<n}" using pos by auto
 have sub: "Q \<subseteq> {q. q < query_sample_space_size \<and> q mod n \<in> ?S}"
   using Q unfolding query_sample_space_def by auto
 have "card Q \<le> card {q. q < query_sample_space_size \<and> q mod n \<in> ?S}"
   by (rule card_mono) (use sub in auto)
 also have "... \<le> modulo_preimage_card_envelope query_sample_space_size n (card ?S)"
   by (rule card_modulo_set_preimage_le_envelope[OF pos S])
 also have "... \<le> modulo_preimage_card_envelope query_sample_space_size n k"
   by (rule modulo_preimage_card_envelope_mono[OF image])
 finally show ?thesis .
qed

definition fri_mca_support_threshold :: "nat \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> nat"
where "fri_mca_support_threshold m ts =
 Max (insert 0 ((\<lambda>i. modulo_preimage_card_envelope query_sample_space_size
    (length (fri_canonical_domain_at (Suc i)))
    (length (fri_canonical_domain_at (Suc i)) - Suc (ts i))) ` {..<m}))"

lemma fri_mca_support_threshold_ge:
 assumes "i<m"
 shows "modulo_preimage_card_envelope query_sample_space_size
    (length (fri_canonical_domain_at (Suc i)))
    (length (fri_canonical_domain_at (Suc i)) - Suc (ts i))
   \<le> fri_mca_support_threshold m ts"
 unfolding fri_mca_support_threshold_def
 by (rule Max_ge) (use assms in auto)

definition fri_mca_residual_index_bound :: "nat \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> nat"
where "fri_mca_residual_index_bound d ts r =
 max (length (fri_canonical_domain_at 0) - Suc r)
   (fri_mca_support_threshold (ceil_log (Suc d)) ts)"

lemma fri_mca_global_residual_card:
 assumes ep: "clength*scale=2^N"
   and count: "length challenges = ceil_log (Suc d)"
   and active: "0 < length challenges"
   and fit: "length challenges \<le> N"
   and terminal: "layers ! length challenges =
     replicate (length (fri_canonical_domain_at (length challenges))) final_value"
   and good: "\<And>j. j < length challenges \<Longrightarrow>
     challenges ! j \<notin> fri_mca_layer_bad_challenges d (ts j) j (layers ! j)"
   and far: "r < fri_rs_distance_to_code (fri_padded_degree_bound d)
     (fri_canonical_domain_at 0) (nth (fri_conditioned_layer_table 0 (layers ! 0)))"
 shows "card (fri_authenticated_global_residual_query_indices roots challenges layers)
   \<le> fri_mca_residual_index_bound d ts r"
proof -
 let ?Q = "fri_authenticated_global_residual_query_indices roots challenges layers"
 let ?degrees = "\<lambda>i. fri_degree_after i (fri_padded_degree_bound d)"
 let ?words = "\<lambda>i. fri_conditioned_layer_table i (layers ! i)"
 let ?supports = "\<lambda>i. fri_mca_query_support i ?Q"
 let ?envelope = "\<lambda>j k. modulo_preimage_card_envelope query_sample_space_size
   (length (fri_canonical_domain_at (Suc j))) k"
 have Q: "?Q \<subseteq> query_sample_space" by (rule fri_mca_global_subset_query_space[OF active])
 have evidence: "paired_chain_evidence ?degrees fri_canonical_domain_at ?words ?supports challenges"
   by (rule fri_mca_chain_evidence[OF ep count fit subset_refl])
 have terminal': "?words (length challenges) =
   replicate (length (fri_canonical_domain_at (length challenges))) final_value"
   by (simp add: fri_conditioned_layer_table_def terminal)
 have far': "r < evaluation_code_distance (?degrees 0) (fri_canonical_domain_at 0) (nth (?words 0))"
   using far by (simp add: evaluation_code_distance_def fri_rs_distance_to_code_eq_minimum_code_cost)
 have bound: "card ?Q \<le> max (length (fri_canonical_domain_at 0) - Suc r)
     (fri_mca_support_threshold (length challenges) ts)"
 proof (rule paired_chain_residual_card[OF evidence terminal' _
       fri_mca_query_support_zero[OF Q] _ _ _ far', where envelope="?envelope"])
   show "\<And>j. j < length challenges \<Longrightarrow> challenges ! j \<notin>
     paired_fold_bad_challenges (?degrees (Suc j)) (fri_canonical_domain_at (Suc j))
       (length (fri_canonical_domain_at (Suc j))) (fri_canonical_domain_at j) (?words j) (ts j)"
     by (rule fri_mca_chain_good[OF ep fit good])
 next
   fix j assume j: "j < length challenges"
   have jN: "Suc j \<le> N" using j fit by linarith
   show "card ?Q \<le> ?envelope j (card (?supports (Suc j)))"
     by (rule fri_mca_mod_image_card_bound[OF Q fri_canonical_domain_at_pos[OF ep jN]])
       (simp only: fri_mca_query_support_def)
 next
   show "\<And>j a b. j < length challenges \<Longrightarrow> a \<le> b \<Longrightarrow>
     ?envelope j a \<le> ?envelope j b"
     by (rule modulo_preimage_card_envelope_mono)
 next
   show "\<And>j. j < length challenges \<Longrightarrow>
     ?envelope j (length (fri_canonical_domain_at (Suc j)) - Suc (ts j)) \<le>
       fri_mca_support_threshold (length challenges) ts"
     by (rule fri_mca_support_threshold_ge)
 qed
 show ?thesis using bound by (simp only: count fri_mca_residual_index_bound_def)
qed

lemma fri_mca_builder_global_residual_card:
 assumes ep: "clength*scale=2^N"
   and count: "length challenges = ceil_log (Suc d)"
   and lengths: "length roots = length challenges"
   and active: "0 < length challenges"
   and fit: "length challenges \<le> N"
   and good: "\<not> fri_mca_chain_bad_event d ts roots challenges state"
   and far: "r < fri_rs_distance_to_code (fri_padded_degree_bound d)
     (fri_canonical_domain_at 0)
     (nth (conceptual_table state (roots ! 0) (length (fri_canonical_domain_at 0))))"
 shows "card (fri_authenticated_global_residual_query_indices roots challenges
   (fri_builder_conceptual_layers roots state final_value)) \<le> fri_mca_residual_index_bound d ts r"
proof (rule fri_mca_global_residual_card[OF ep count active fit])
 let ?layers = "fri_builder_conceptual_layers roots state final_value"
 show "?layers ! length challenges =
   replicate (length (fri_canonical_domain_at (length challenges))) final_value"
   using lengths fri_builder_conceptual_layers_final[of roots state final_value] by simp
 show "\<And>j. j<length challenges \<Longrightarrow> challenges ! j \<notin> fri_mca_layer_bad_challenges d (ts j) j (?layers ! j)"
   by (rule fri_mca_chain_not_badD[OF good lengths])
 have initial: "fri_conditioned_layer_table 0 (?layers ! 0) =
   conceptual_table state (roots ! 0) (length (fri_canonical_domain_at 0))"
   using lengths active
   by (simp add: fri_builder_conceptual_layers_at fri_conditioned_layer_table_def conceptual_table_def)
 show "r < fri_rs_distance_to_code (fri_padded_degree_bound d) (fri_canonical_domain_at 0)
     (nth (fri_conditioned_layer_table 0 (?layers ! 0)))"
   unfolding initial by (rule far)
qed

end

end
