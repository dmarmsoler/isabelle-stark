(*  Title:      Soundness_FRI_Correlated_Agreement_Query_Support.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_Correlated_Agreement_Query_Support
 imports
  "Stark.Soundness_FRI_Authenticated_Global_Chain_Audit" "Stark.Soundness_FRI_Correlated_Agreement_Fold" "FRI_Mathematics.Multiround_Fold_Soundness"
begin
setup \<open>Native_Probability_Visibility.restore\<close>

context soundness
begin

lemma fri_mca_mod_pair_cover:
 fixes Q :: "nat set"
 assumes pos: "0<n"
 shows "(\<lambda>q. q mod (2*n)) ` Q \<subseteq>
   fri_mca_pair_indices n ((\<lambda>q. q mod n) ` Q)"
 unfolding fri_mca_pair_indices_def paired_indices_def[symmetric]
 by (rule paired_mod_image_cover[OF pos])

definition fri_mca_query_support :: "nat \<Rightarrow> nat set \<Rightarrow> nat set"
where "fri_mca_query_support i Q =
 (\<lambda>q. q mod length (fri_canonical_domain_at i)) ` Q"

lemma fri_mca_query_support_subset:
 assumes ep: "clength*scale=2^N" and bound: "i\<le>N"
 shows "fri_mca_query_support i Q \<subseteq> {..<length (fri_canonical_domain_at i)}"
 using fri_canonical_domain_at_pos[OF ep bound]
 unfolding fri_mca_query_support_def by auto

lemma fri_mca_query_support_pair_cover:
 assumes ep: "clength*scale=2^N" and active: "i<N"
 shows "fri_mca_query_support i Q \<subseteq>
   fri_mca_pair_indices (length (fri_canonical_domain_at (Suc i)))
     (fri_mca_query_support (Suc i) Q)"
 unfolding fri_mca_query_support_def fri_mca_canonical_lengths[OF ep active]
 by (rule fri_mca_mod_pair_cover) (rule fri_canonical_domain_at_pos[OF ep Suc_leI[OF active]])

lemma fri_mca_global_support_folds:
 assumes Q: "Q \<subseteq> fri_authenticated_global_residual_query_indices roots challenges layers"
   and active: "i < length challenges"
   and j: "j \<in> fri_mca_query_support (Suc i) Q"
 shows "fri_conditioned_layer_table (Suc i) (layers ! Suc i) ! j =
   fri_table_fold_value (challenges ! i) (fri_conditioned_layer_table i (layers ! i))
     (fri_canonical_domain_at i) (length (fri_canonical_domain_at i)) 1 j"
proof -
 have sub: "Q \<subseteq> fri_conditioned_query_indices roots i
   (fri_robust_conditioned_agreement_indices challenges layers i)"
   using Q fri_authenticated_global_residual_query_indices_subset_layer[OF active] by blast
 have jA: "j \<in> fri_robust_conditioned_agreement_indices challenges layers i"
   using j sub unfolding fri_mca_query_support_def fri_conditioned_query_indices_def by auto
 show ?thesis using jA
   unfolding fri_robust_conditioned_agreement_indices_def
     fri_fold_next_agreement_indices_def code_agreement_indices_def fri_folded_received_def by auto
qed

lemma fri_mca_global_subset_query_space:
 assumes active: "0 < length challenges"
 shows "fri_authenticated_global_residual_query_indices roots challenges layers \<subseteq> query_sample_space"
 using fri_authenticated_global_residual_query_indices_subset_layer[OF active, of roots layers]
   fri_conditioned_query_indices_subset by blast

lemma fri_mca_query_support_zero:
 assumes Q: "Q \<subseteq> query_sample_space"
 shows "fri_mca_query_support 0 Q = Q"
proof -
 have bound: "\<And>q. q\<in>Q \<Longrightarrow> q < length (fri_canonical_domain_at 0)"
   using Q unfolding query_sample_space_def query_sample_space_size_def
     fri_canonical_domain_at_length by auto
 have eq: "\<And>q. q\<in>Q \<Longrightarrow> q mod length (fri_canonical_domain_at 0) = q"
   using bound by simp
 show ?thesis unfolding fri_mca_query_support_def using eq by auto
qed

lemma fri_mca_chain_evidence:
 assumes ep: "clength*scale=2^N" and count: "length challenges = ceil_log (Suc d)"
   and fit: "length challenges \<le> N"
   and Q: "Q \<subseteq> fri_authenticated_global_residual_query_indices roots challenges layers"
 shows "paired_chain_evidence
   (\<lambda>i. fri_degree_after i (fri_padded_degree_bound d)) fri_canonical_domain_at
   (\<lambda>i. fri_conditioned_layer_table i (layers ! i)) (\<lambda>i. fri_mca_query_support i Q) challenges"
 unfolding paired_chain_evidence_def
proof (intro conjI)
 show "\<forall>i\<le>length challenges. fri_mca_query_support i Q \<subseteq> {..<length (fri_canonical_domain_at i)}"
 proof (intro allI impI)
   fix i assume "i \<le> length challenges"
   then have "i \<le> N" using fit by linarith
   show "fri_mca_query_support i Q \<subseteq> {..<length (fri_canonical_domain_at i)}"
     by (rule fri_mca_query_support_subset[OF ep \<open>i \<le> N\<close>])
 qed
 show "\<forall>i<length challenges.
   fri_mca_query_support i Q \<subseteq> paired_indices (length (fri_canonical_domain_at (Suc i)))
     (fri_mca_query_support (Suc i) Q) \<and>
   2*fri_degree_after (Suc i) (fri_padded_degree_bound d)+1 \<le>
     fri_degree_after i (fri_padded_degree_bound d) \<and>
   (\<forall>j\<in>fri_mca_query_support (Suc i) Q.
     fri_conditioned_layer_table (Suc i) (layers ! Suc i) ! j =
       paired_fold_value (challenges ! i) (fri_conditioned_layer_table i (layers ! i))
         (fri_canonical_domain_at i) (length (fri_canonical_domain_at (Suc i))) j)"
 proof (intro allI impI)
   fix i assume active: "i < length challenges"
   have iN: "i<N" using active fit by linarith
   have id: "i < ceil_log (Suc d)" using active count by simp
   show "fri_mca_query_support i Q \<subseteq> paired_indices (length (fri_canonical_domain_at (Suc i)))
       (fri_mca_query_support (Suc i) Q) \<and>
     2*fri_degree_after (Suc i) (fri_padded_degree_bound d)+1 \<le>
       fri_degree_after i (fri_padded_degree_bound d) \<and>
     (\<forall>j\<in>fri_mca_query_support (Suc i) Q.
       fri_conditioned_layer_table (Suc i) (layers ! Suc i) ! j =
         paired_fold_value (challenges ! i) (fri_conditioned_layer_table i (layers ! i))
           (fri_canonical_domain_at i) (length (fri_canonical_domain_at (Suc i))) j)"
   proof (intro conjI)
     show "fri_mca_query_support i Q \<subseteq> paired_indices (length (fri_canonical_domain_at (Suc i)))
       (fri_mca_query_support (Suc i) Q)"
       using fri_mca_query_support_pair_cover[OF ep iN, of Q]
       unfolding fri_mca_pair_indices_def paired_indices_def .
     show "2*fri_degree_after (Suc i) (fri_padded_degree_bound d)+1 \<le>
       fri_degree_after i (fri_padded_degree_bound d)"
       by (simp only: fri_degree_after_padded_step[OF id])
     show "\<forall>j\<in>fri_mca_query_support (Suc i) Q.
       fri_conditioned_layer_table (Suc i) (layers ! Suc i) ! j =
         paired_fold_value (challenges ! i) (fri_conditioned_layer_table i (layers ! i))
           (fri_canonical_domain_at i) (length (fri_canonical_domain_at (Suc i))) j"
     proof (intro ballI)
       fix j assume j: "j \<in> fri_mca_query_support (Suc i) Q"
       have bound: "j < length (fri_canonical_domain_at (Suc i))"
         using fri_mca_query_support_subset[OF ep Suc_leI[OF iN], of Q] j by auto
       show "fri_conditioned_layer_table (Suc i) (layers ! Suc i) ! j =
         paired_fold_value (challenges ! i) (fri_conditioned_layer_table i (layers ! i))
           (fri_canonical_domain_at i) (length (fri_canonical_domain_at (Suc i))) j"
         using fri_mca_global_support_folds[OF Q active j]
         by (simp only: fri_mca_fold_value_eq[OF fri_mca_canonical_lengths[OF ep iN] bound])
     qed
   qed
 qed
qed

lemma fri_mca_chain_good:
 assumes ep: "clength*scale=2^N" and fit: "length challenges \<le> N"
   and good: "\<And>j. j < length challenges \<Longrightarrow>
     challenges ! j \<notin> fri_mca_layer_bad_challenges d (ts j) j (layers ! j)"
   and active: "j < length challenges"
 shows "challenges ! j \<notin> paired_fold_bad_challenges
   (fri_degree_after (Suc j) (fri_padded_degree_bound d)) (fri_canonical_domain_at (Suc j))
   (length (fri_canonical_domain_at (Suc j))) (fri_canonical_domain_at j)
   (fri_conditioned_layer_table j (layers ! j)) (ts j)"
proof -
 have jN: "j < N" using active fit by linarith
 show ?thesis using good[OF active]
   by (simp add: fri_mca_layer_bad_challenges_eq[OF ep jN])
qed

end

end
