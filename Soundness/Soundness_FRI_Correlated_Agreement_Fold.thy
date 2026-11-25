(*  Title:      Soundness_FRI_Correlated_Agreement_Fold.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_Correlated_Agreement_Fold
  imports
  "Stark.Soundness_FRI_Binary_Correlated_Agreement" "FRI_Mathematics.Paired_Fold_Soundness" "Stark.Soundness_FRI_Robust_RS_List" "Stark.Soundness_FRI_Conditioned_Builder_Split" "Stark.Soundness_Merkle_Prefix_Target"
begin
setup \<open>Native_Probability_Visibility.restore\<close>

context soundness
begin

definition fri_mca_pair_indices :: "nat \<Rightarrow> nat set \<Rightarrow> nat set"
where "fri_mca_pair_indices n S = S \<union> ((\<lambda>i. i+n) ` S)"

definition fri_mca_even_component :: "nat \<Rightarrow> 'f list \<Rightarrow> 'f list \<Rightarrow> nat \<Rightarrow> 'f"
where "fri_mca_even_component len xs current i =
  fst (fri_fold_coeff_pair (current ! i)
    (current ! fri_sibling_index len i) (fri_fold_denominator (xs ! i) 1))"

definition fri_mca_odd_component :: "nat \<Rightarrow> 'f list \<Rightarrow> 'f list \<Rightarrow> nat \<Rightarrow> 'f"
where "fri_mca_odd_component len xs current i =
  snd (fri_fold_coeff_pair (current ! i)
    (current ! fri_sibling_index len i) (fri_fold_denominator (xs ! i) 1))"

lemma fri_mca_actual_fold_affine:
 "fri_table_fold_value b current xs len pw i =
  fri_mca_even_component len xs current i +
    b * fri_mca_odd_component len xs current i"
 by (simp add: fri_table_fold_value_def fri_fold_value_def
   fri_mca_even_component_def fri_mca_odd_component_def fri_fold_coeff_pair_def)

definition fri_mca_parent_polynomial :: "'f poly \<Rightarrow> 'f poly \<Rightarrow> 'f poly"
where "fri_mca_parent_polynomial A C =
 pcompose A [:0,0,1:] + [:0,1:] * pcompose C [:0,0,1:]"

lemma fri_mca_sibling_half:
 assumes "i < n"
 shows "fri_sibling_index (2*n) i = i+n"
 using assms by (simp add: fri_sibling_index_def)

lemma fri_mca_components_eq:
 assumes lengths: "len = 2*n" and index: "i < n"
 shows "fri_mca_even_component len xs current i = paired_even_component n xs current i"
   and "fri_mca_odd_component len xs current i = paired_odd_component n xs current i"
 using fri_mca_sibling_half[OF index] lengths
 unfolding fri_mca_even_component_def fri_mca_odd_component_def
   paired_even_component_def paired_odd_component_def
   fri_fold_coeff_pair_eq_affine fri_fold_denominator_def
 by simp_all

lemma fri_mca_fold_value_eq:
 assumes lengths: "len = 2*n" and index: "i < n"
 shows "fri_table_fold_value b current xs len 1 i = paired_fold_value b current xs n i"
 unfolding fri_mca_actual_fold_affine paired_fold_value_def
 by (simp only: fri_mca_components_eq[OF lengths index])

definition fri_mca_fold_bad_challenges ::
 "nat \<Rightarrow> 'f list \<Rightarrow> nat \<Rightarrow> 'f list \<Rightarrow> 'f list \<Rightarrow> nat \<Rightarrow> 'f set"
where "fri_mca_fold_bad_challenges k next_xs len xs current t =
 {b. \<exists>S. S \<subseteq> {..<length next_xs} \<and> length next_xs \<le> card S + t \<and>
   (\<exists>q. degree q \<le> k \<and>
     (\<forall>i\<in>S. fri_table_fold_value b current xs len 1 i = poly q (next_xs ! i))) \<and>
   \<not>(\<exists>p. degree p \<le> 2*k+1 \<and>
     (\<forall>i\<in>fri_mca_pair_indices (length next_xs) S.
       current ! i = poly p (xs ! i)))}"

lemma fri_mca_fold_bad_challenges_eq:
 assumes lengths: "len = 2 * length next_xs"
 shows "fri_mca_fold_bad_challenges k next_xs len xs current t =
   paired_fold_bad_challenges k next_xs (length next_xs) xs current t"
proof -
 have agrees: "(\<forall>i\<in>S. fri_table_fold_value b current xs len 1 i = poly q (next_xs ! i)) =
   (\<forall>i\<in>S. paired_fold_value b current xs (length next_xs) i = poly q (next_xs ! i))"
   if sub: "S \<subseteq> {..<length next_xs}" for S b q
 proof (rule ball_cong[OF refl])
   fix i assume i: "i \<in> S"
   have bound: "i < length next_xs" using sub i by auto
   show "(fri_table_fold_value b current xs len 1 i = poly q (next_xs ! i)) =
     (paired_fold_value b current xs (length next_xs) i = poly q (next_xs ! i))"
     by (simp only: fri_mca_fold_value_eq[OF lengths bound])
 qed
 show ?thesis
   unfolding fri_mca_fold_bad_challenges_def paired_fold_bad_challenges_def
     fri_mca_pair_indices_def paired_indices_def
   by (intro Collect_cong ex_cong; simp only: agrees cong: conj_cong)
qed

lemma fri_mca_fold_bad_card:
 assumes distinct: "distinct next_xs" and radius: "3*t+k < length next_xs"
   and lengths: "len = 2 * length next_xs"
   and squares: "\<And>i. i < length next_xs \<Longrightarrow> next_xs ! i = (xs ! i)^2"
   and siblings: "\<And>i. i < length next_xs \<Longrightarrow> xs ! (i + length next_xs) = -(xs ! i)"
   and nonzero: "\<And>i. i < length next_xs \<Longrightarrow> xs ! i \<noteq> 0"
 shows "card (fri_mca_fold_bad_challenges k next_xs len xs current t) \<le> max 1 (2*t)"
 unfolding fri_mca_fold_bad_challenges_eq[OF lengths]
 by (rule paired_fold_bad_card[OF two_nonzero distinct radius refl squares siblings nonzero])

lemma fri_mca_canonical_lengths:
 assumes ep: "clength * scale = 2^N" and active: "i < N"
 shows "length (fri_canonical_domain_at i) =
   2 * length (fri_canonical_domain_at (Suc i))"
 using fri_canonical_domain_successor_length[OF ep active]
   fri_canonical_domain_at_even[OF ep active] by simp

lemma fri_mca_canonical_square:
 assumes ep: "clength * scale = 2^N" and active: "i < N"
   and j: "j < length (fri_canonical_domain_at (Suc i))"
 shows "fri_canonical_domain_at (Suc i) ! j = (fri_canonical_domain_at i ! j)^2"
 using fri_canonical_domain_successor_map_square[OF ep active] j
   fri_canonical_domain_successor_length[OF ep active] by simp

lemma fri_mca_canonical_nonzero:
 assumes j: "j < length (fri_canonical_domain_at i)"
 shows "fri_canonical_domain_at i ! j \<noteq> 0"
 using fri_canonical_domain_at_nth[OF j] h_nonzero shift_nonzero by simp

lemma fri_mca_canonical_sibling:
 assumes ep: "clength * scale = 2^N" and active: "i < N"
   and j: "j < length (fri_canonical_domain_at (Suc i))"
 shows "fri_canonical_domain_at i ! (j+length (fri_canonical_domain_at (Suc i))) =
   -(fri_canonical_domain_at i ! j)"
proof -
  let ?len = "length (fri_canonical_domain_at i)"
  let ?n = "length (fri_canonical_domain_at (Suc i))"
  have len: "?len = 2 * ?n" by (rule fri_mca_canonical_lengths[OF ep active])
  have bounds: "j < ?len" "j + ?n < ?len" using j len by auto
  have geometry: "0 < ?len" "2 dvd ?len" "?len * 2 ^ i = clength * scale"
    using fri_canonical_domain_at_pos[OF ep, of i] fri_canonical_domain_at_even[OF ep active]
      fri_canonical_domain_at_round_product[OF ep, of i] active by auto
  show ?thesis using fri_sibling_domain_round[where i=j, OF geometry(1,2,3)]
      fri_canonical_domain_at_nth[OF bounds(1)] fri_canonical_domain_at_nth[OF bounds(2)]
      len bounds j
    by simp
qed

definition fri_mca_layer_bad_challenges :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'f list \<Rightarrow> 'f set"
where "fri_mca_layer_bad_challenges d t i current =
 fri_mca_fold_bad_challenges
   (fri_degree_after (Suc i) (fri_padded_degree_bound d))
   (fri_canonical_domain_at (Suc i))
   (length (fri_canonical_domain_at i)) (fri_canonical_domain_at i)
   (fri_conditioned_layer_table i current) t"

lemma fri_mca_layer_bad_card:
 assumes ep: "clength * scale = 2^N" and active: "i < N"
   and radius: "3*t + fri_degree_after (Suc i) (fri_padded_degree_bound d)
     < length (fri_canonical_domain_at (Suc i))"
 shows "card (fri_mca_layer_bad_challenges d t i current) \<le> max 1 (2*t)"
  unfolding fri_mca_layer_bad_challenges_def
  apply (rule fri_mca_fold_bad_card[OF _ radius fri_mca_canonical_lengths[OF ep active]])
  subgoal by (rule distinct_fri_canonical_domain_at[OF ep]) (use active in simp)
  subgoal by (rule fri_mca_canonical_square[OF ep active])
  subgoal by (rule fri_mca_canonical_sibling[OF ep active])
  subgoal by (rule fri_mca_canonical_nonzero)
    (use fri_mca_canonical_lengths[OF ep active] in simp)
  done

lemma fri_mca_quarter_radius_arithmetic:
 fixes k n t :: nat
 assumes rate: "4*k < n" and t: "t \<le> n div 4"
 shows "3*t+k < n"
proof -
 have "4*(n div 4) \<le> n" by simp
 then have "4*t \<le> n" using t by linarith
 then show ?thesis using rate by linarith
qed

lemma fri_mca_canonical_quarter_radius:
 assumes ep: "clength * scale = 2^N"
   and active: "i < ceil_log (Suc d)"
   and fit: "ceil_log (Suc d) \<le> N"
   and rate: "4 * fri_padded_degree_bound d \<le> clength * scale"
   and t: "t \<le> length (fri_canonical_domain_at (Suc i)) div 4"
 shows "3*t + fri_degree_after (Suc i) (fri_padded_degree_bound d)
     < length (fri_canonical_domain_at (Suc i))"
proof (rule fri_mca_quarter_radius_arithmetic[OF _ t])
 have a: "i < N" using active fit by linarith
 have r: "4*fri_degree_after i (fri_padded_degree_bound d) \<le>
   length (fri_canonical_domain_at i)"
   by (rule fri_degree_after_rate_preserved[OF rate])
 show "4*fri_degree_after (Suc i) (fri_padded_degree_bound d) <
     length (fri_canonical_domain_at (Suc i))"
   using r fri_mca_canonical_lengths[OF ep a]
     fri_degree_after_padded_step[OF active] by linarith
qed

lemma fri_mca_layer_bad_challenges_eq:
 assumes ep: "clength * scale = 2^N" and active: "i < N"
 shows "fri_mca_layer_bad_challenges d t i current =
   paired_fold_bad_challenges
     (fri_degree_after (Suc i) (fri_padded_degree_bound d))
     (fri_canonical_domain_at (Suc i)) (length (fri_canonical_domain_at (Suc i)))
     (fri_canonical_domain_at i) (fri_conditioned_layer_table i current) t"
 unfolding fri_mca_layer_bad_challenges_def
 by (rule fri_mca_fold_bad_challenges_eq[OF fri_mca_canonical_lengths[OF ep active]])

text \<open>The conditioned table may depend on an arbitrary earlier prefix. Its
completion is fixed by that prefix before the next PMF challenge is sampled.
This probability statement alone does not establish prefix authentication.\<close>

definition fri_mca_online_bad_challenges ::
 "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'f protocol_channel \<Rightarrow> 'f \<Rightarrow> 'f set"
where "fri_mca_online_bad_challenges d t i state rt =
 fri_mca_layer_bad_challenges d t i
   (conceptual_table state rt (length (fri_canonical_domain_at i)))"

lemma fri_mca_online_bad_prefix_stable:
 assumes ext: "s \<le> u"
   and no_hit: "\<not> hash_map_new_output_hit (merkle_prefix_path_targets {rt} s) s u"
 shows "fri_mca_online_bad_challenges d t i u rt =
   fri_mca_online_bad_challenges d t i s rt"
 unfolding fri_mca_online_bad_challenges_def
 by (simp only: conceptual_table_prefix_stable_if_no_target[OF ext no_hit])

lemma fri_mca_online_bad_card:
 assumes ep: "clength * scale = 2^N" and active: "i < N"
   and radius: "3*t + fri_degree_after (Suc i) (fri_padded_degree_bound d)
     < length (fri_canonical_domain_at (Suc i))"
 shows "card (fri_mca_online_bad_challenges d t i state rt) \<le> max 1 (2*t)"
 unfolding fri_mca_online_bad_challenges_def
 by (rule fri_mca_layer_bad_card[OF ep active radius])

definition fri_mca_chain_bad_event ::
 "nat \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> 'f list \<Rightarrow> 'f list \<Rightarrow> 'f protocol_channel \<Rightarrow> bool"
where "fri_mca_chain_bad_event d ts roots challenges state \<longleftrightarrow>
 (\<exists>i<min (length roots) (length challenges).
   challenges ! i \<in> fri_mca_online_bad_challenges d (ts i) i state (roots ! i))"

lemma fri_mca_chain_not_badD:
 assumes good: "\<not> fri_mca_chain_bad_event d ts roots challenges state"
   and lengths: "length roots = length challenges"
   and active: "i < length challenges"
 shows "challenges ! i \<notin> fri_mca_layer_bad_challenges d (ts i) i
   (fri_builder_conceptual_layers roots state final_value ! i)"
 using good lengths active
 unfolding fri_mca_chain_bad_event_def fri_mca_online_bad_challenges_def
 by (simp add: fri_builder_conceptual_layers_at)

end

end
