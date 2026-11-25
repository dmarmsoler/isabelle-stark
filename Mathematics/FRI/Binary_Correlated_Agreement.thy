(*  Title:      Binary_Correlated_Agreement.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Binary_Correlated_Agreement
imports "FRI_Mathematics.Affine_Challenge_Bounds" "FRI_Mathematics.Polynomial_Evaluation_Codes"
begin

text \<open>Binary correlated agreement on a fixed evaluation domain. The coefficient
words are fixed before the fresh field challenge. Agreement is on a large subset;
no exact low-degree claim is made about the whole received word.\<close>

definition binary_mca_bad_challenges ::
  "'f::{field,finite} list \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> 'f) \<Rightarrow> (nat \<Rightarrow> 'f) \<Rightarrow> nat \<Rightarrow> 'f set"
where
  "binary_mca_bad_challenges xs k a c t =
   {b. \<exists>S. S \<subseteq> {..<length xs} \<and> length xs \<le> card S + t \<and>
     (\<exists>q. degree q \<le> k \<and> (\<forall>i\<in>S. a i + b * c i = poly q (xs ! i))) \<and>
     \<not>(\<exists>p0 p1. degree p0 \<le> k \<and> degree p1 \<le> k \<and>
       (\<forall>i\<in>S. a i = poly p0 (xs ! i) \<and> c i = poly p1 (xs ! i)))}"

lemma binary_mca_bad_challenges_cong:
 assumes a: "\<And>i. i < length xs \<Longrightarrow> a i = a' i"
   and c: "\<And>i. i < length xs \<Longrightarrow> c i = c' i"
 shows "binary_mca_bad_challenges xs k a c t = binary_mca_bad_challenges xs k a' c' t"
 proof -
 have fold: "(\<forall>i\<in>S. a i + b*c i = poly q (xs ! i)) =
   (\<forall>i\<in>S. a' i + b*c' i = poly q (xs ! i))"
   if sub: "S \<subseteq> {..<length xs}" for S b q
 proof (rule ball_cong[OF refl])
   fix i assume "i \<in> S"
   then have bound: "i < length xs" using sub by auto
   show "(a i + b*c i = poly q (xs ! i)) = (a' i + b*c' i = poly q (xs ! i))"
     by (simp only: a[OF bound] c[OF bound])
 qed
 have pair: "(\<forall>i\<in>S. a i = poly p0 (xs ! i) \<and> c i = poly p1 (xs ! i)) =
   (\<forall>i\<in>S. a' i = poly p0 (xs ! i) \<and> c' i = poly p1 (xs ! i))"
   if sub: "S \<subseteq> {..<length xs}" for S p0 p1
 proof (rule ball_cong[OF refl])
   fix i assume "i \<in> S"
   then have bound: "i < length xs" using sub by auto
   show "(a i = poly p0 (xs ! i) \<and> c i = poly p1 (xs ! i)) =
     (a' i = poly p0 (xs ! i) \<and> c' i = poly p1 (xs ! i))"
     by (simp only: a[OF bound] c[OF bound])
 qed
 show ?thesis unfolding binary_mca_bad_challenges_def
   by (intro Collect_cong ex_cong; simp only: fold pair cong: conj_cong)
qed

lemma mca_affine_two_points:
  fixes a c a' c' b0 b1 :: "'f::field"
  assumes different: "b0 \<noteq> b1"
    and eq0: "a + b0 * c = a' + b0 * c'"
    and eq1: "a + b1 * c = a' + b1 * c'"
  shows "(a,c) = (a',c')"
proof -
  have d0: "a - a' = b0 * (c' - c)"
    using eq0 by (simp add: algebra_simps)
  have d1: "a - a' = b1 * (c' - c)"
    using eq1 by (simp add: algebra_simps)
  have scaled: "b0 * (c' - c) = b1 * (c' - c)"
    by (rule trans[OF sym[OF d0] d1])
  have prod: "(b0 - b1) * (c - c') = 0"
    using scaled by (simp add: algebra_simps)
  have ceq: "c = c'" using prod different by auto
  show ?thesis using eq0 ceq by simp
qed

lemma mca_two_large_sets:
  assumes fin: "finite I" and S0: "S0 \<subseteq> I" and S1: "S1 \<subseteq> I"
    and large0: "card I \<le> card S0 + t"
    and large1: "card I \<le> card S1 + t"
    and sub: "E \<subseteq> I - S0 \<union> (I - S1)"
  shows "card E \<le> 2 * t"
proof -
  have f0: "finite S0" using fin S0 finite_subset by blast
  have f1: "finite S1" using fin S1 finite_subset by blast
  have c0: "card (I - S0) \<le> t"
    using large0 card_Diff_subset[OF f0 S0] by arith
  have c1: "card (I - S1) \<le> t"
    using large1 card_Diff_subset[OF f1 S1] by arith
  have "card E \<le> card (I - S0 \<union> (I - S1))"
    by (rule card_mono) (use fin sub in auto)
  also have "... \<le> card (I - S0) + card (I - S1)"
    by (rule card_Un_le)
  also have "... \<le> 2 * t" using c0 c1 by arith
  finally show ?thesis .
qed

lemma mca_poly_eq_on_large:
  fixes xs :: "'f::idom list"
  assumes distinct: "distinct xs" and sub: "S \<subseteq> {..<length xs}"
    and large: "k < card S"
    and dp: "degree p \<le> k" and dq: "degree q \<le> k"
    and agree: "\<And>i. i \<in> S \<Longrightarrow> poly p (xs ! i) = poly q (xs ! i)"
  shows "p = q"
proof (rule ccontr)
  assume ne: "p \<noteq> q"
  have subA: "S \<subseteq> {i. i < length xs \<and> poly p (xs ! i) = poly q (xs ! i)}"
    using sub agree  by auto
  have "card S \<le> card ({i. i < length xs \<and> poly p (xs ! i) = poly q (xs ! i)})"
    by (rule card_mono) (use subA in auto)
  also have "... \<le> max (degree p) (degree q)"
    by (rule polynomial_evaluation_agreement_bound[OF distinct ne])
  also have "... \<le> k" using dp dq by simp
  finally show False using large by arith
qed

lemma mca_two_anchor_bad_bound:
  assumes distinct: "distinct xs" and radius: "3 * t + k < length xs"
    and b0bad: "b0 \<in> binary_mca_bad_challenges xs k a c t"
    and b1bad: "b1 \<in> binary_mca_bad_challenges xs k a c t"
    and different: "b0 \<noteq> b1"
  shows "card (binary_mca_bad_challenges xs k a c t) \<le> 2 * t"
proof -
  let ?I = "{..<length xs}"
  obtain S0 q0 where S0: "S0 \<subseteq> ?I" and large0: "length xs \<le> card S0 + t"
    and dq0: "degree q0 \<le> k"
    and aq0: "\<And>i. i \<in> S0 \<Longrightarrow> a i + b0 * c i = poly q0 (xs ! i)"
    using b0bad unfolding binary_mca_bad_challenges_def by blast
  obtain S1 q1 where S1: "S1 \<subseteq> ?I" and large1: "length xs \<le> card S1 + t"
    and dq1: "degree q1 \<le> k"
    and aq1: "\<And>i. i \<in> S1 \<Longrightarrow> a i + b1 * c i = poly q1 (xs ! i)"
    using b1bad unfolding binary_mca_bad_challenges_def by blast
  let ?A = "two_fold_even_part b0 b1 q0 q1"
  let ?C = "two_fold_odd_part b0 b1 q0 q1"
  have dA: "degree ?A \<le> k"
    by (rule two_fold_even_part_degree[OF dq0 dq1])
  have dC: "degree ?C \<le> k"
    by (rule two_fold_odd_part_degree[OF dq0 dq1])
  let ?E = "{i \<in> ?I. (a i,c i) \<noteq> (poly ?A (xs ! i),poly ?C (xs ! i))}"
  have Esub: "?E \<subseteq> ?I - S0 \<union> (?I - S1)"
  proof
    fix i assume ei: "i \<in> ?E"
    have ni: "i \<in> ?I" using ei by simp
    have "\<not>(i \<in> S0 \<and> i \<in> S1)"
    proof
      assume both: "i \<in> S0 \<and> i \<in> S1"
      have eq0: "a i + b0 * c i = poly ?A (xs ! i) + b0 * poly ?C (xs ! i)"
        using aq0[OF both[THEN conjunct1]] by (simp add: two_fold_even_at_anchor)
      have eq1: "a i + b1 * c i = poly ?A (xs ! i) + b1 * poly ?C (xs ! i)"
        using aq1[OF both[THEN conjunct2]]
          two_fold_at_other[of b1 b0 q0 q1 "xs ! i"] different by simp
      have "(a i,c i) = (poly ?A (xs ! i),poly ?C (xs ! i))"
        by (rule mca_affine_two_points[OF different eq0 eq1])
      then show False using ei by simp
    qed
    then show "i \<in> ?I - S0 \<union> (?I - S1)" using ni by blast
  qed
  have ecard: "card ?E \<le> 2 * t"
    by (rule mca_two_large_sets[OF _ S0 S1 _ _ Esub])
      (use large0 large1 in auto)
  let ?H = "\<lambda>i. {b. poly ?A (xs ! i) + b * poly ?C (xs ! i) = a i + b * c i}"
  have hcard: "\<And>i. i \<in> ?E \<Longrightarrow> card (?H i) \<le> 1"
    by (rule affine_collision_challenges_card_le_one) auto
  have cover: "binary_mca_bad_challenges xs k a c t \<subseteq> (\<Union>i\<in>?E. ?H i)"
  proof
    fix b assume bad: "b \<in> binary_mca_bad_challenges xs k a c t"
    obtain S q where S: "S \<subseteq> ?I" and large: "length xs \<le> card S + t"
      and dq: "degree q \<le> k"
      and agree: "\<And>i. i \<in> S \<Longrightarrow> a i + b * c i = poly q (xs ! i)"
      and no_pair: "\<not>(\<exists>p0 p1. degree p0 \<le> k \<and> degree p1 \<le> k \<and>
        (\<forall>i\<in>S. a i = poly p0 (xs ! i) \<and> c i = poly p1 (xs ! i)))"
      using bad unfolding binary_mca_bad_challenges_def by blast
    let ?Q = "?A + [:b:] * ?C"
    have dQ: "degree ?Q \<le> k"
    proof -
      have mul: "degree ([:b:] * ?C) \<le> k"
        using degree_mult_le[of "[:b:]" ?C] dC
        by simp
      show ?thesis using degree_add_le_max[of ?A "[:b:] * ?C"] dA mul by linarith
    qed
    have evalQ: "\<And>x. poly ?Q x = poly ?A x + b * poly ?C x"
      by simp
    have finiteS: "finite S" using S finite_subset by blast
    have cardS: "card S \<le> card (S - ?E) + card ?E"
      using card_Un_le[of "S - ?E" "S \<inter> ?E"]
        card_mono[of ?E "S \<inter> ?E"]
      by (simp add: Un_Diff_Int)
    have large_diff: "k < card (S - ?E)"
      using cardS large ecard radius by arith
    have qeq: "q = ?Q"
    proof (rule mca_poly_eq_on_large[OF distinct _ large_diff dq dQ])
      show "S - ?E \<subseteq> ?I" using S by blast
      fix i assume i: "i \<in> S - ?E"
      have pair: "a i = poly ?A (xs ! i) \<and> c i = poly ?C (xs ! i)"
        using i S by auto
      show "poly q (xs ! i) = poly ?Q (xs ! i)"
        using agree[of i] i pair by simp
    qed
    obtain i where iS: "i \<in> S"
      and idiff: "a i \<noteq> poly ?A (xs ! i) \<or> c i \<noteq> poly ?C (xs ! i)"
      using no_pair dA dC by blast
    have iE: "i \<in> ?E" using iS S idiff by auto
    have bH: "b \<in> ?H i" using agree[OF iS] by (simp add: qeq )
    show "b \<in> (\<Union>i\<in>?E. ?H i)" using iE bH by blast
  qed
  have "card (binary_mca_bad_challenges xs k a c t) \<le> card (\<Union>i\<in>?E. ?H i)"
    by (rule card_mono) (use cover in auto)
  also have "... \<le> (\<Sum>i\<in>?E. card (?H i))" by (rule card_UN_le) simp
  also have "... \<le> (\<Sum>i\<in>?E. 1)" by (rule sum_mono) (rule hcard)
  also have "... = card ?E" by simp
  also have "... \<le> 2 * t" by (rule ecard)
  finally show ?thesis .
qed

lemma binary_mca_bad_challenges_card:
  assumes distinct: "distinct xs" and radius: "3 * t + k < length xs"
  shows "card (binary_mca_bad_challenges xs k a c t) \<le> max 1 (2 * t)"
proof (cases "\<exists>b0\<in>binary_mca_bad_challenges xs k a c t.
    \<exists>b1\<in>binary_mca_bad_challenges xs k a c t. b0 \<noteq> b1")
  case True
  then obtain b0 b1 where
    "b0 \<in> binary_mca_bad_challenges xs k a c t"
    "b1 \<in> binary_mca_bad_challenges xs k a c t" "b0 \<noteq> b1" by blast
  then have "card (binary_mca_bad_challenges xs k a c t) \<le> 2 * t"
    by (rule mca_two_anchor_bad_bound[OF distinct radius])
  then show ?thesis by simp
next
  case False
  have "card (binary_mca_bad_challenges xs k a c t) \<le> 1"
    using False by (simp add: card_le_Suc0_iff_eq)
  then show ?thesis by simp
qed


text \<open>The distribution is stated explicitly. These bounds allow words chosen
from an arbitrary earlier history, but not from the challenge sampled next.\<close>

lemma binary_mca_bad_probability:
  assumes distinct: "distinct xs" and radius: "3*t+k < length xs"
    and nonempty: "U \<noteq> {}"
  shows "measure (measure_pmf (pmf_of_set U)) (binary_mca_bad_challenges xs k a c t)
    \<le> real (max 1 (2*t)) / real (card U)"
proof -
  have "card (U \<inter> binary_mca_bad_challenges xs k a c t) \<le>
      card (binary_mca_bad_challenges xs k a c t)"
    by (rule card_mono) auto
  also have "... \<le> max 1 (2*t)"
    by (rule binary_mca_bad_challenges_card[OF distinct radius])
  finally show ?thesis
    unfolding measure_pmf_of_set[OF nonempty finite]
    by (intro divide_right_mono) auto
qed

lemma pmf_bind_bound_on_support:
  assumes point: "\<And>h. h \<in> set_pmf H \<Longrightarrow> pmf (K h) v \<le> epsilon"
  shows "pmf (bind_pmf H K) v \<le> epsilon"
proof -
  have integrable: "integrable (measure_pmf H) (\<lambda>h. pmf (K h) v)"
    by (rule measure_pmf.integrable_const_bound[where B=1]) (auto simp: pmf_le_1)
  have "(\<integral>h. pmf (K h) v \<partial>measure_pmf H) \<le>
      (\<integral>h. epsilon \<partial>measure_pmf H)"
    by (rule integral_mono_AE[OF integrable])
       (use point in \<open>auto simp: AE_measure_pmf_iff\<close>)
  then show ?thesis by (simp add: pmf_bind)
qed

lemma binary_mca_prefix_probability:
  assumes distinct: "\<And>h. h \<in> set_pmf H \<Longrightarrow> distinct (xs h)"
    and radius: "\<And>h. h \<in> set_pmf H \<Longrightarrow> 3*t h+k h < length (xs h)"
    and nonempty: "\<And>h. h \<in> set_pmf H \<Longrightarrow> U h \<noteq> {}"
    and cap: "\<And>h. h \<in> set_pmf H \<Longrightarrow>
      real (max 1 (2*t h)) / real (card (U h)) \<le> epsilon"
  shows "pmf (bind_pmf H (\<lambda>h. map_pmf
    (\<lambda>b. b \<in> binary_mca_bad_challenges (xs h) (k h) (a h) (c h) (t h))
    (pmf_of_set (U h)))) True \<le> epsilon"
proof (rule pmf_bind_bound_on_support)
  fix h assume h: "h \<in> set_pmf H"
  have "pmf (map_pmf
      (\<lambda>b. b \<in> binary_mca_bad_challenges (xs h) (k h) (a h) (c h) (t h))
      (pmf_of_set (U h))) True = measure (measure_pmf (pmf_of_set (U h)))
        (binary_mca_bad_challenges (xs h) (k h) (a h) (c h) (t h))"
    by (simp add: pmf_map vimage_def)
  also have "... \<le> real (max 1 (2*t h)) / real (card (U h))"
    by (rule binary_mca_bad_probability[OF distinct[OF h] radius[OF h] nonempty[OF h]])
  also have "... \<le> epsilon" by (rule cap[OF h])
  finally show "pmf (map_pmf
      (\<lambda>b. b \<in> binary_mca_bad_challenges (xs h) (k h) (a h) (c h) (t h))
      (pmf_of_set (U h))) True \<le> epsilon" .
qed

end
