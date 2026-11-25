(*  Title:      Paired_Fold_Soundness.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Paired_Fold_Soundness
imports "FRI_Mathematics.Binary_Correlated_Agreement"
begin

text \<open>A received word is paired at indices i and i+n. The next domain contains
the squares of the first half, and the second half contains their negatives.
The reconstruction and bad-challenge bounds depend only on these mathematical
conditions, not on commitments, hashing, or an execution state.\<close>

definition paired_indices :: "nat \<Rightarrow> nat set \<Rightarrow> nat set"
where "paired_indices n S = S \<union> ((\<lambda>i. i+n) ` S)"

definition paired_even_component :: "nat \<Rightarrow> 'f::field list \<Rightarrow> 'f list \<Rightarrow> nat \<Rightarrow> 'f"
where "paired_even_component n xs current i =
  fst (affine_fold_pair (current ! i)
    (current ! (i+n)) ((2*(xs ! i))))"

definition paired_odd_component :: "nat \<Rightarrow> 'f::field list \<Rightarrow> 'f list \<Rightarrow> nat \<Rightarrow> 'f"
where "paired_odd_component n xs current i =
  snd (affine_fold_pair (current ! i)
    (current ! (i+n)) ((2*(xs ! i))))"

definition paired_fold_value :: "'f::field \<Rightarrow> 'f list \<Rightarrow> 'f list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'f"
where "paired_fold_value b current xs n i =
  paired_even_component n xs current i + b * paired_odd_component n xs current i"

definition paired_parent_polynomial :: "'f::field poly \<Rightarrow> 'f poly \<Rightarrow> 'f poly"
where "paired_parent_polynomial A C =
 pcompose A [:0,0,1:] + [:0,1:] * pcompose C [:0,0,1:]"

lemma paired_parent_eval:
 "poly (paired_parent_polynomial A C) x = poly A (x^2) + x * poly C (x^2)"
 by (simp add: paired_parent_polynomial_def poly_pcompose power2_eq_square)

lemma paired_parent_degree:
 assumes "degree A \<le> k" "degree C \<le> k"
 shows "degree (paired_parent_polynomial A C) \<le> 2*k+1"
proof -
 have e: "degree (pcompose A [:0,0,1:]) \<le> 2*k"
   using degree_pcompose_le[of A "[:0,0,1:]"] assms(1) by simp
 have o: "degree ([:0,1:] * pcompose C [:0,0,1:]) \<le> 2*k+1"
   using degree_mult_le[of "[:0,1:]" "pcompose C [:0,0,1:]"]
     degree_pcompose_le[of C "[:0,0,1:]"] assms(2) by simp
 show ?thesis unfolding paired_parent_polynomial_def
   using degree_add_le_max[of "pcompose A [:0,0,1:]" "[:0,1:] * pcompose C [:0,0,1:]"]
     e o by linarith
qed

lemma paired_parent_coeff_pair:
 fixes x :: "'f::field"
 assumes two: "(2::'f) \<noteq> 0" and x: "x \<noteq> 0"
 shows "affine_fold_pair
   (poly (paired_parent_polynomial A C) x)
   (poly (paired_parent_polynomial A C) (-x)) (2*x)
   = (poly A (x^2), poly C (x^2))"
 using x two
 by (simp add: affine_fold_pair_def paired_parent_eval
   add_divide_distrib diff_divide_distrib)

lemma paired_components_reconstruct_pairs:
 fixes xs :: "'f::field list"
 assumes two: "(2::'f) \<noteq> 0" and lengths: "n = length next_xs"
   and sub: "S \<subseteq> {..<length next_xs}"
   and squares: "\<And>i. i \<in> S \<Longrightarrow> next_xs ! i = (xs ! i)^2"
   and siblings: "\<And>i. i \<in> S \<Longrightarrow> xs ! (i + length next_xs) = -(xs ! i)"
   and nonzero: "\<And>i. i \<in> S \<Longrightarrow> xs ! i \<noteq> 0"
   and agree: "\<And>i. i \<in> S \<Longrightarrow>
      paired_even_component n xs current i = poly A (next_xs ! i) \<and>
      paired_odd_component n xs current i = poly C (next_xs ! i)"
 shows "\<forall>j\<in>paired_indices (length next_xs) S.
    current ! j = poly (paired_parent_polynomial A C) (xs ! j)"
proof -
 have pair: "\<And>i. i\<in>S \<Longrightarrow>
     current ! i = poly (paired_parent_polynomial A C) (xs ! i) \<and>
     current ! (i+length next_xs) =
       poly (paired_parent_polynomial A C) (xs ! (i+length next_xs))"
 proof -
   fix i assume i: "i\<in>S"
   have bound: "i < length next_xs" using i sub by auto
   have coeff: "affine_fold_pair (current ! i)
      (current ! (i+n)) (2*(xs ! i)) =
      (poly A ((xs ! i)^2), poly C ((xs ! i)^2))"
     using agree[OF i] squares[OF i]
     by (simp add: paired_even_component_def paired_odd_component_def
       prod_eq_iff)
   have "current ! i = poly (paired_parent_polynomial A C) (xs ! i) \<and>
       current ! (i+n) =
         poly (paired_parent_polynomial A C) (-(xs ! i))"
     using nonzero[OF i] two coeff
       paired_parent_coeff_pair[OF two nonzero[OF i], of A C]
     by (metis affine_fold_pair_injective[OF two] mult_eq_0_iff)
   then show "current ! i = poly (paired_parent_polynomial A C) (xs ! i) \<and>
     current ! (i+length next_xs) =
       poly (paired_parent_polynomial A C) (xs ! (i+length next_xs))"
     using lengths siblings[OF i] by simp
 qed
 show ?thesis using pair unfolding paired_indices_def by blast
qed

definition paired_fold_bad_challenges ::
 "nat \<Rightarrow> 'f::{field,finite} list \<Rightarrow> nat \<Rightarrow> 'f list \<Rightarrow> 'f list \<Rightarrow> nat \<Rightarrow> 'f set"
where "paired_fold_bad_challenges k next_xs n xs current t =
 {b. \<exists>S. S \<subseteq> {..<length next_xs} \<and> length next_xs \<le> card S + t \<and>
   (\<exists>q. degree q \<le> k \<and>
     (\<forall>i\<in>S. paired_fold_value b current xs n i = poly q (next_xs ! i))) \<and>
   \<not>(\<exists>p. degree p \<le> 2*k+1 \<and>
     (\<forall>i\<in>paired_indices (length next_xs) S.
       current ! i = poly p (xs ! i)))}"

lemma paired_fold_bad_subset:
 fixes xs :: "'f::{field,finite} list"
 assumes two: "(2::'f) \<noteq> 0" and lengths: "n = length next_xs"
   and squares: "\<And>i. i < length next_xs \<Longrightarrow> next_xs ! i = (xs ! i)^2"
   and siblings: "\<And>i. i < length next_xs \<Longrightarrow> xs ! (i + length next_xs) = -(xs ! i)"
   and nonzero: "\<And>i. i < length next_xs \<Longrightarrow> xs ! i \<noteq> 0"
 shows "paired_fold_bad_challenges k next_xs n xs current t \<subseteq>
   binary_mca_bad_challenges next_xs k
     (paired_even_component n xs current)
     (paired_odd_component n xs current) t"
proof
 fix b assume b: "b \<in> paired_fold_bad_challenges k next_xs n xs current t"
 then obtain S q where S: "S \<subseteq> {..<length next_xs}"
   and large: "length next_xs \<le> card S+t" and dq: "degree q \<le> k"
   and agree: "\<forall>i\<in>S. paired_fold_value b current xs n i = poly q (next_xs ! i)"
   and no_parent: "\<not>(\<exists>p. degree p \<le> 2*k+1 \<and>
     (\<forall>i\<in>paired_indices (length next_xs) S. current ! i = poly p (xs ! i)))"
   unfolding paired_fold_bad_challenges_def by blast
 have no_pair: "\<not>(\<exists>A C. degree A \<le> k \<and> degree C \<le> k \<and>
   (\<forall>i\<in>S. paired_even_component n xs current i = poly A (next_xs ! i) \<and>
     paired_odd_component n xs current i = poly C (next_xs ! i)))"
 proof
   assume "\<exists>A C. degree A \<le> k \<and> degree C \<le> k \<and>
     (\<forall>i\<in>S. paired_even_component n xs current i = poly A (next_xs ! i) \<and>
       paired_odd_component n xs current i = poly C (next_xs ! i))"
   then obtain A C where dA: "degree A \<le> k" and dC: "degree C \<le> k"
     and ac: "\<And>i. i\<in>S \<Longrightarrow> paired_even_component n xs current i = poly A (next_xs ! i) \<and>
       paired_odd_component n xs current i = poly C (next_xs ! i)" by blast
   have dP: "degree (paired_parent_polynomial A C) \<le> 2*k+1"
     by (rule paired_parent_degree[OF dA dC])
   have ap: "\<forall>i\<in>paired_indices (length next_xs) S.
       current ! i = poly (paired_parent_polynomial A C) (xs ! i)"
     by (rule paired_components_reconstruct_pairs[OF two lengths S _ _ _ ac])
       (use S squares siblings nonzero in auto)
   show False using no_parent dP ap by blast
 qed
 show "b \<in> binary_mca_bad_challenges next_xs k
     (paired_even_component n xs current)
     (paired_odd_component n xs current) t"
   unfolding binary_mca_bad_challenges_def
   using S large dq no_pair agree[unfolded paired_fold_value_def] by blast
qed

lemma paired_fold_bad_card:
 fixes xs :: "'f::{field,finite} list"
 assumes two: "(2::'f) \<noteq> 0" and distinct: "distinct next_xs" and radius: "3*t+k < length next_xs"
   and lengths: "n = length next_xs"
   and squares: "\<And>i. i < length next_xs \<Longrightarrow> next_xs ! i = (xs ! i)^2"
   and siblings: "\<And>i. i < length next_xs \<Longrightarrow> xs ! (i + length next_xs) = -(xs ! i)"
   and nonzero: "\<And>i. i < length next_xs \<Longrightarrow> xs ! i \<noteq> 0"
 shows "card (paired_fold_bad_challenges k next_xs n xs current t) \<le> max 1 (2*t)"
proof -
 have "card (paired_fold_bad_challenges k next_xs n xs current t) \<le>
   card (binary_mca_bad_challenges next_xs k
     (paired_even_component n xs current) (paired_odd_component n xs current) t)"
   by (rule card_mono) (use paired_fold_bad_subset[OF two lengths squares siblings nonzero] in auto)
 also have "... \<le> max 1 (2*t)"
   by (rule binary_mca_bad_challenges_card[OF distinct radius])
 finally show ?thesis .
qed

lemma paired_fold_good_propagates:
 assumes good: "b \<notin> paired_fold_bad_challenges k next_xs n xs current t"
   and S: "S \<subseteq> {..<length next_xs}" and large: "length next_xs \<le> card S+t"
   and dq: "degree q \<le> k"
   and agree: "\<And>i. i\<in>S \<Longrightarrow> paired_fold_value b current xs n i = poly q (next_xs ! i)"
 obtains p where "degree p \<le> 2*k+1"
   "\<forall>i\<in>paired_indices (length next_xs) S. current ! i = poly p (xs ! i)"
 using good S large dq agree that unfolding paired_fold_bad_challenges_def by blast


lemma paired_fold_bad_probability:
  fixes xs :: "'f::{field,finite} list"
  assumes two: "(2::'f) \<noteq> 0" and distinct: "distinct next_xs"
    and radius: "3*t+k < length next_xs" and lengths: "n = length next_xs"
    and squares: "\<And>i. i < n \<Longrightarrow> next_xs ! i = (xs ! i)^2"
    and siblings: "\<And>i. i < n \<Longrightarrow> xs ! (i+n) = -(xs ! i)"
    and nonzero: "\<And>i. i < n \<Longrightarrow> xs ! i \<noteq> 0"
    and nonempty: "U \<noteq> {}"
  shows "measure (measure_pmf (pmf_of_set U))
      (paired_fold_bad_challenges k next_xs n xs current t)
    \<le> real (max 1 (2*t)) / real (card U)"
proof -
  have "measure (measure_pmf (pmf_of_set U))
      (paired_fold_bad_challenges k next_xs n xs current t) \<le>
      measure (measure_pmf (pmf_of_set U)) (binary_mca_bad_challenges next_xs k
        (paired_even_component n xs current) (paired_odd_component n xs current) t)"
    by (rule measure_pmf.finite_measure_mono)
       (use paired_fold_bad_subset[OF two lengths] squares siblings nonzero lengths in auto)
  also have "... \<le> real (max 1 (2*t)) / real (card U)"
    by (rule binary_mca_bad_probability[OF distinct radius nonempty])
  finally show ?thesis .
qed

lemma paired_fold_prefix_probability:
  fixes xs :: "'h \<Rightarrow> 'f::{field,finite} list"
  assumes two: "(2::'f) \<noteq> 0"
    and distinct: "\<And>h. h \<in> set_pmf H \<Longrightarrow> distinct (ys h)"
    and radius: "\<And>h. h \<in> set_pmf H \<Longrightarrow> 3*t h+k h < length (ys h)"
    and squares: "\<And>h i. h \<in> set_pmf H \<Longrightarrow> i < length (ys h) \<Longrightarrow>
      ys h ! i = (xs h ! i)^2"
    and siblings: "\<And>h i. h \<in> set_pmf H \<Longrightarrow> i < length (ys h) \<Longrightarrow>
      xs h ! (i+length (ys h)) = -(xs h ! i)"
    and nonzero: "\<And>h i. h \<in> set_pmf H \<Longrightarrow> i < length (ys h) \<Longrightarrow> xs h ! i \<noteq> 0"
    and nonempty: "\<And>h. h \<in> set_pmf H \<Longrightarrow> U h \<noteq> {}"
    and cap: "\<And>h. h \<in> set_pmf H \<Longrightarrow>
      real (max 1 (2*t h)) / real (card (U h)) \<le> epsilon"
  shows "pmf (bind_pmf H (\<lambda>h. map_pmf
    (\<lambda>b. b \<in> paired_fold_bad_challenges (k h) (ys h) (length (ys h)) (xs h) (word h) (t h))
    (pmf_of_set (U h)))) True \<le> epsilon"
proof (rule pmf_bind_bound_on_support)
  fix h assume h: "h \<in> set_pmf H"
  have "pmf (map_pmf
      (\<lambda>b. b \<in> paired_fold_bad_challenges (k h) (ys h) (length (ys h)) (xs h) (word h) (t h))
      (pmf_of_set (U h))) True = measure (measure_pmf (pmf_of_set (U h)))
        (paired_fold_bad_challenges (k h) (ys h) (length (ys h)) (xs h) (word h) (t h))"
    by (simp add: pmf_map vimage_def)
  also have "... \<le> real (max 1 (2*t h)) / real (card (U h))"
    by (rule paired_fold_bad_probability[OF two distinct[OF h] radius[OF h] refl
      squares[OF h] siblings[OF h] nonzero[OF h] nonempty[OF h]])
  also have "... \<le> epsilon" by (rule cap[OF h])
  finally show "pmf (map_pmf
      (\<lambda>b. b \<in> paired_fold_bad_challenges (k h) (ys h) (length (ys h)) (xs h) (word h) (t h))
      (pmf_of_set (U h))) True \<le> epsilon" .
qed

end
