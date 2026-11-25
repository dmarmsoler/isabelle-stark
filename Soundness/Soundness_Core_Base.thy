(*  Title:      Soundness_Core_Base.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_Core_Base
  imports
  "Stark_Polynomial_Compatibility.Polynomial_Root_Product_Bridge"
  "Polynomial_Products.Constraint_Composition_Algebra"
  "FRI_Mathematics.Polynomial_Evaluation_Codes"
begin

locale soundness =
  verifier concat omega shift scale clength powers to_nat of_nat size spec rounds spec2
  for concat :: "'f::proth_field \<Rightarrow> 'f \<Rightarrow> 'f"
    and omega :: 'f
    and shift :: 'f
    and scale :: nat
    and clength :: nat
    and powers :: nat
    and to_nat :: "'f \<Rightarrow> nat"
    and of_nat :: "nat \<Rightarrow> 'f"
    and size :: nat
    and spec :: "(('f poly list \<Rightarrow> 'f poly) \<times> nat list \<times> nat) list"
    and rounds :: nat
    and spec2 :: "(('f list \<Rightarrow> 'f) \<times> nat list) list"
  +
  fixes trace_fri_error :: real
    and composition_fri_error :: real
    and merkle_binding_error :: real
  assumes rounds_positive: "0 < rounds"
    and spec_query_margin:
      "Max (degrees clength spec) +
        sum_list (map (\<lambda>(_, roots, _). length roots) spec)
        < clength * scale - Max (set [0..<powers]) * scale"
begin

definition trace_satisfies_constraint
  :: "'f poly \<Rightarrow> ('f poly list \<Rightarrow> 'f poly) \<Rightarrow> nat list \<Rightarrow> bool"
  where
    "trace_satisfies_constraint f c roots \<longleftrightarrow>
      (\<forall>r \<in> set roots.
        poly (c (trace_powers_of f)) (g ^ r) = 0)"

definition exists_valid_trace :: bool
  where
    "exists_valid_trace \<longleftrightarrow>
      (\<exists>f.
        degree f < clength \<and>
        (\<forall>(c, roots, d) \<in> set spec.
          trace_satisfies_constraint f c roots))"

definition query_sample_space_size :: nat
  where
    "query_sample_space_size =
      clength * scale - Max (set [0..<powers]) * scale"

definition query_sample_space :: "nat set"
  where "query_sample_space = {idx. idx < query_sample_space_size}"

definition all_constraint_roots :: "'f list"
  where
    "all_constraint_roots =
      remdups (List.concat (map (\<lambda>(c, roots, d). g_map roots) spec))"

definition query_agreement_bound :: nat
  where "query_agreement_bound = maxDegree + length all_constraint_roots"

definition query_raw_preimage_card_envelope :: "nat \<Rightarrow> nat"
  where
    "query_raw_preimage_card_envelope k =
      (size div query_sample_space_size) * k +
        min k (size mod query_sample_space_size)"

definition verifier_initial_state :: "'f list \<Rightarrow> 'f protocol_channel"
  where
    "verifier_initial_state tr =
      \<lparr>HashMap = fmempty, PState = 0, PTranscript = tr,
       PTraceFriCounter = 0, PCompositionFriCounter = 0,
       PAlphaCounter = 0, PQueryCounter = 0\<rparr>"

lemma verifier_initial_state_simps[simp]:
  "HashMap (verifier_initial_state tr) = fmempty"
  "PState (verifier_initial_state tr) = 0"
  "PTranscript (verifier_initial_state tr) = tr"
  "PTraceFriCounter (verifier_initial_state tr) = 0"
  "PCompositionFriCounter (verifier_initial_state tr) = 0"
  "PAlphaCounter (verifier_initial_state tr) = 0"
  "PQueryCounter (verifier_initial_state tr) = 0"
  unfolding verifier_initial_state_def by simp_all

definition accepted :: "('x \<times> 's) option \<Rightarrow> bool"
  where "accepted out \<longleftrightarrow> \<not> Option.is_none out"

definition trace_table_low_degree :: "'f list \<Rightarrow> bool"
  where
    "trace_table_low_degree ys \<longleftrightarrow>
      (\<exists>f. degree f < clength \<and> ys = map (poly f) eval_domain)"

definition composition_table_low_degree :: "nat \<Rightarrow> 'f list \<Rightarrow> bool"
  where
    "composition_table_low_degree d ys \<longleftrightarrow>
      (\<exists>q. degree q \<le> d \<and> ys = map (poly q) eval_domain)"

definition query_consistent_at :: "'f list \<Rightarrow> 'f list \<Rightarrow> 'f list \<Rightarrow> nat \<Rightarrow> bool"
  where
    "query_consistent_at trace_table composition_table as idx \<longleftrightarrow>
      idx < clength * scale \<and>
      length trace_table = clength * scale \<and>
      length composition_table = clength * scale \<and>
      (\<forall>i \<in> set (powers_scaled idx). i < length trace_table) \<and>
      composition_table ! idx =
        cp_eval as (map ((!) trace_table) (powers_scaled idx)) (h ^ idx * shift)"

lemma query_consistent_at_cong_opened_values:
  assumes trace_len:
      "length trace_table = length trace_table'"
    and composition_len:
      "length composition_table = length composition_table'"
    and trace_values:
      "map ((!) trace_table) (powers_scaled idx) =
        map ((!) trace_table') (powers_scaled idx)"
    and composition_value:
      "composition_table ! idx = composition_table' ! idx"
  shows
    "query_consistent_at trace_table composition_table as idx \<longleftrightarrow>
      query_consistent_at trace_table' composition_table' as idx"
proof -
  have cp_eq:
    "cp_eval as (map ((!) trace_table) (powers_scaled idx))
        (h ^ idx * shift) =
      cp_eval as (map ((!) trace_table') (powers_scaled idx))
        (h ^ idx * shift)"
    by (rule arg_cong[where
          f="\<lambda>xs. cp_eval as xs (h ^ idx * shift)", OF trace_values])
  show ?thesis
    unfolding query_consistent_at_def
    using trace_len composition_len composition_value cp_eq by simp
qed

definition all_queries_consistent :: "'f list \<Rightarrow> 'f list \<Rightarrow> 'f list \<Rightarrow> bool"
  where
    "all_queries_consistent trace_table composition_table as \<longleftrightarrow>
      (\<forall>idx \<in> query_sample_space.
        query_consistent_at trace_table composition_table as idx)"

definition query_agreement_indices :: "'f list \<Rightarrow> 'f list \<Rightarrow> 'f list \<Rightarrow> nat set"
  where
    "query_agreement_indices trace_table composition_table as =
      {idx \<in> query_sample_space.
        query_consistent_at trace_table composition_table as idx}"

definition violated_constraints
  :: "'f poly \<Rightarrow> (('f poly list \<Rightarrow> 'f poly) \<times> nat list \<times> nat) set"
  where
    "violated_constraints f =
      {entry \<in> set spec.
        case entry of (c, roots, d) \<Rightarrow>
          \<not> trace_satisfies_constraint f c roots}"

definition constraint_remainder_bad
  :: "'f poly \<Rightarrow> (('f poly list \<Rightarrow> 'f poly) \<times> nat list \<times> nat) \<Rightarrow> bool"
  where
    "constraint_remainder_bad f entry \<longleftrightarrow>
      (case entry of (c, roots, d) \<Rightarrow>
        (\<exists>r \<in> set roots.
          poly (c (trace_powers_of f)) (g ^ r) \<noteq> 0))"

definition constraint_root_cofactor :: "nat list \<Rightarrow> 'f poly"
  where
    "constraint_root_cofactor roots =
      prod (filter (\<lambda>x. x \<notin> set (g_map roots)) all_constraint_roots)"

definition common_denominator_poly :: "'f poly"
  where "common_denominator_poly = prod all_constraint_roots"

definition common_denominator_numerator_term
  :: "'f poly \<Rightarrow>
      ('f \<times> (('f poly list \<Rightarrow> 'f poly) \<times> nat list \<times> nat)) \<Rightarrow>
      'f poly"
  where
    "common_denominator_numerator_term f weighted_entry =
      (case weighted_entry of (a, (c, roots, d)) \<Rightarrow>
        CP a * c (trace_powers_of f) * constraint_root_cofactor roots)"

definition common_denominator_numerator :: "'f poly \<Rightarrow> 'f list \<Rightarrow> 'f poly"
  where
    "common_denominator_numerator f as =
      sum_list
        (map (common_denominator_numerator_term f) (zip as spec))"

definition composition_spec_eval_term
  :: "'f poly \<Rightarrow> 'f \<Rightarrow>
      ('f \<times> (('f poly list \<Rightarrow> 'f poly) \<times> nat list \<times> nat)) \<Rightarrow>
      'f"
  where
    "composition_spec_eval_term f x weighted_entry =
      (case weighted_entry of (a, (c, roots, d)) \<Rightarrow>
        a * (poly (c (trace_powers_of f)) x /
          poly (prod (g_map roots)) x))"

definition composition_spec_eval :: "'f poly \<Rightarrow> 'f list \<Rightarrow> 'f \<Rightarrow> 'f"
  where
    "composition_spec_eval f as x =
      sum_list (map (composition_spec_eval_term f x) (zip as spec))"

definition common_denominator_constraint_root_residual
  :: "'f poly \<Rightarrow> nat \<Rightarrow>
      ('f \<times> (('f poly list \<Rightarrow> 'f poly) \<times> nat list \<times> nat)) \<Rightarrow> 'f"
  where
    "common_denominator_constraint_root_residual f r weighted_entry =
      (case weighted_entry of (a, (c, roots, d)) \<Rightarrow>
        if r \<in> set roots
        then
          a * poly (c (trace_powers_of f)) (g ^ r) *
            poly (constraint_root_cofactor roots) (g ^ r)
        else 0)"

definition common_denominator_composition_root_residual
  :: "'f poly \<Rightarrow> 'f list \<Rightarrow> nat \<Rightarrow> 'f"
  where
    "common_denominator_composition_root_residual f as r =
      sum_list
        (map (common_denominator_constraint_root_residual f r) (zip as spec))"

definition random_combination_common_denominator_hides_violations
  :: "'f poly \<Rightarrow> 'f list \<Rightarrow> bool"
  where
    "random_combination_common_denominator_hides_violations f as \<longleftrightarrow>
      violated_constraints f \<noteq> {} \<and>
      (\<forall>entry \<in> violated_constraints f.
        case entry of (c, roots, d) \<Rightarrow>
          (\<forall>r \<in> set roots.
            common_denominator_composition_root_residual f as r = 0))"

definition common_denominator_degree_bounds :: "'f poly \<Rightarrow> 'f list \<Rightarrow> bool"
  where
    "common_denominator_degree_bounds f as \<longleftrightarrow>
      degree (common_denominator_numerator f as) < query_sample_space_size \<and>
      (\<forall>q. degree q \<le> maxDegree \<longrightarrow>
        degree (common_denominator_poly * q) < query_sample_space_size)"

definition query_agreement_margin :: bool
  where
    "query_agreement_margin \<longleftrightarrow>
      query_agreement_bound < query_sample_space_size"

definition spec_degree_wellformed :: bool
  where
    "spec_degree_wellformed \<longleftrightarrow> query_agreement_margin"

lemma spec_degree_wellformed_query_agreement_margin:
  assumes "spec_degree_wellformed"
  shows "query_agreement_margin"
  using assms unfolding spec_degree_wellformed_def by simp

lemma query_agreement_marginD:
  assumes "query_agreement_margin"
  shows "query_agreement_bound < query_sample_space_size"
  using assms unfolding query_agreement_margin_def by simp

lemma spec_degree_wellformed_query_margin:
  assumes "spec_degree_wellformed"
  shows "query_agreement_bound < query_sample_space_size"
  by (rule query_agreement_marginD
      [OF spec_degree_wellformed_query_agreement_margin[OF assms]])

lemma all_constraint_roots_length_le_sum_roots:
  "length all_constraint_roots \<le>
    sum_list (map (\<lambda>(_, roots, _). length roots) spec)"
proof -
  have "length all_constraint_roots \<le>
      length (List.concat (map (\<lambda>(c, roots, d). g_map roots) spec))"
    unfolding all_constraint_roots_def
    by (rule length_remdups_leq)
  also have "... =
      sum_list (map (\<lambda>(_, roots, _). length roots) spec)"
    unfolding g_map_def
    by (induction spec) auto
  finally show ?thesis .
qed

lemma spec_degree_wellformed_from_spec_query_margin:
  "spec_degree_wellformed"
proof -
  have margin: "query_agreement_bound < query_sample_space_size"
    using spec_query_margin all_constraint_roots_length_le_sum_roots
    unfolding query_agreement_bound_def query_sample_space_size_def
      maxDegree_def
    by linarith
  then show ?thesis
    unfolding spec_degree_wellformed_def query_agreement_margin_def by simp
qed

lemma false_statement_violated_constraints:
  assumes false_statement: "\<not> exists_valid_trace"
    and low_degree: "degree f < clength"
  shows "violated_constraints f \<noteq> {}"
proof
  assume empty: "violated_constraints f = {}"
  have "\<And>c roots d. (c, roots, d) \<in> set spec \<Longrightarrow>
      trace_satisfies_constraint f c roots"
    using empty unfolding violated_constraints_def by force
  then have "exists_valid_trace"
    using low_degree unfolding exists_valid_trace_def by auto
  then show False
    using false_statement by contradiction
qed

lemma constraint_remainder_bad_iff_not_trace_satisfies:
  "constraint_remainder_bad f (c, roots, d) \<longleftrightarrow>
    \<not> trace_satisfies_constraint f c roots"
  unfolding constraint_remainder_bad_def trace_satisfies_constraint_def
  by auto

lemma violated_constraints_has_remainder_bad:
  assumes "violated_constraints f \<noteq> {}"
  shows "\<exists>entry \<in> violated_constraints f. constraint_remainder_bad f entry"
  using assms
  unfolding violated_constraints_def
  by (auto simp: constraint_remainder_bad_iff_not_trace_satisfies)


lemma index_less_domain:
  "index x < clength * scale"
proof -
  have max_lt: "Max (set [0..<powers]) < clength"
  proof -
    have "Max (set [0..<powers]) = powers - 1"
      using powers_pos by (intro Max_eqI) auto
    also have "... < clength"
      using powers_pos powers_le_clength by simp
    finally show ?thesis .
  qed
  have mod_pos: "0 < clength * scale - Max (set [0..<powers]) * scale"
    using max_lt scale_pos
    by (simp add: diff_mult_distrib2)
  have "index x < clength * scale - Max (set [0..<powers]) * scale"
    unfolding index_def using mod_pos by simp
  moreover have "clength * scale - Max (set [0..<powers]) * scale \<le> clength * scale"
    by simp
  ultimately show ?thesis
    by linarith
qed

lemma query_sample_space_size_pos:
  "0 < query_sample_space_size"
proof -
  have max_lt: "Max (set [0..<powers]) < clength"
  proof -
    have "Max (set [0..<powers]) = powers - 1"
      using powers_pos by (intro Max_eqI) auto
    also have "... < clength"
      using powers_pos powers_le_clength by simp
    finally show ?thesis .
  qed
  show ?thesis
    unfolding query_sample_space_size_def
    using max_lt scale_pos by (simp add: diff_mult_distrib2)
qed

lemma index_less_query_sample_space:
  "index x < query_sample_space_size"
  unfolding index_def query_sample_space_size_def
  using query_sample_space_size_pos[unfolded query_sample_space_size_def] by simp

lemma query_sample_space_size_le_domain:
  "query_sample_space_size \<le> clength * scale"
  unfolding query_sample_space_size_def by simp

lemma query_sample_spaceD:
  assumes "idx \<in> query_sample_space"
  shows "idx < query_sample_space_size"
  using assms unfolding query_sample_space_def by simp

lemma finite_query_sample_space[simp]:
  "finite query_sample_space"
  unfolding query_sample_space_def by simp

lemma card_query_sample_space[simp]:
  "card query_sample_space = query_sample_space_size"
  unfolding query_sample_space_def by simp

lemma query_sample_space_less_domain:
  assumes "idx \<in> query_sample_space"
  shows "idx < clength * scale"
  using query_sample_spaceD[OF assms] query_sample_space_size_le_domain
  by linarith

lemma query_sample_space_powers_scaled_bound:
  assumes idx_in: "idx \<in> query_sample_space"
    and i_in: "i \<in> set (powers_scaled idx)"
  shows "i < clength * scale"
proof -
  obtain k where k_bound: "k < powers" and i_eq: "i = idx + k * scale"
    using i_in unfolding powers_scaled_def by auto
  have max_eq: "Max (set [0..<powers]) = powers - 1"
    using powers_pos by (intro Max_eqI) auto
  have k_le_max: "k \<le> Max (set [0..<powers])"
    using k_bound unfolding max_eq by simp
  have idx_bound:
    "idx < clength * scale - Max (set [0..<powers]) * scale"
    using query_sample_spaceD[OF idx_in]
    unfolding query_sample_space_size_def .
  have "idx + k * scale \<le> idx + Max (set [0..<powers]) * scale"
    using k_le_max by simp
  also have "... < clength * scale"
    using idx_bound by simp
  finally show ?thesis
    unfolding i_eq .
qed

definition query_sample_domain :: "'f list"
  where "query_sample_domain = map (\<lambda>idx. h ^ idx * shift) [0..<query_sample_space_size]"

lemma eval_domain_length:
  "length eval_domain = clength * scale"
  unfolding eval_domain_def H_def by simp

lemma eval_domain_nth:
  assumes "i < clength * scale"
  shows "eval_domain ! i = h ^ i * shift"
  using assms
  unfolding eval_domain_def H_def
  by (simp add: mult.commute)

lemma h_nonzero:
  "h \<noteq> 0"
  unfolding h_def using omega_nonzero_derived by simp

lemma h_power_inj_on_eval_domain:
  assumes i_bound: "i < clength * scale"
    and j_bound: "j < clength * scale"
    and eq: "h ^ i = h ^ j"
  shows "i = j"
proof (rule inj_onD[OF powers_initial_segment_inj[OF h_nonzero, where n="clength * scale"]])
  show "\<And>k. 0 < k \<Longrightarrow> k < clength * scale \<Longrightarrow> h ^ k \<noteq> 1"
    using h_exact_order unfolding exact_order_def by blast
  show "h ^ i = h ^ j" by (rule eq)
  show "i \<in> {..<clength * scale}" "j \<in> {..<clength * scale}"
    using i_bound j_bound by auto
qed

lemma H_distinct:
  "distinct H"
unfolding H_def
  by (auto simp: distinct_map inj_on_def mult.commute
    intro: h_power_inj_on_eval_domain)

lemma eval_domain_distinct:
  "distinct eval_domain"
proof -
  have inj: "inj_on ((*) shift) (set H)"
    using shift_nonzero by (auto intro!: inj_onI)
  show ?thesis
    unfolding eval_domain_def
    using H_distinct inj by (simp add: distinct_map)
qed

lemma query_sample_domain_distinct:
  "distinct query_sample_domain"
proof -
  have injective: "inj_on (\<lambda>i. h ^ i * shift) {..<query_sample_space_size}"
    by (rule shifted_powers_initial_segment_inj[OF h_nonzero shift_nonzero, where n="clength * scale"])
      (use h_exact_order query_sample_space_size_le_domain in \<open>auto simp: exact_order_def\<close>)
  show ?thesis using injective
    by (simp add: query_sample_domain_def distinct_map atLeast0LessThan)
qed

lemma query_sample_evaluation_inj:
 "inj_on (\<lambda>i. h^i*shift) query_sample_space"
 using query_sample_domain_distinct
 unfolding query_sample_domain_def query_sample_space_def
 by (simp add: distinct_map atLeast0LessThan lessThan_def)

lemma degree_prod_le_length:
  fixes roots :: "'f list"
  shows "degree (prod roots :: 'f poly) \<le> length roots"
  by (simp add: stark_prod_roots)

lemma degree_sum_list_le:
  fixes ps :: "'f poly list"
  assumes "\<And>p. p \<in> set ps \<Longrightarrow> degree p \<le> n"
  shows "degree (sum_list ps) \<le> n"
  by (rule Polynomial.degree_sum_list_le[OF assms])

lemma prod_eval_nonzero:
  fixes roots :: "'f list"
  assumes "x \<notin> set roots"
  shows "poly (prod roots :: 'f poly) x \<noteq> 0"
  using assms by (simp add: stark_prod_roots)

lemma prod_eval_zero:
  fixes roots :: "'f list"
  assumes "x \<in> set roots"
  shows "poly (prod roots :: 'f poly) x = 0"
  using assms by (simp add: stark_prod_roots)

lemma query_denominator_nonzero:
  assumes spec_entry: "(c, roots, d) \<in> set spec"
    and idx_bound: "idx < clength * scale"
  shows "poly (prod (g_map roots)) (h ^ idx * shift) \<noteq> 0"
proof -
  have "h ^ idx * shift \<notin> set (g_map roots)"
    by (rule query_domain_disjoint[OF spec_entry idx_bound])
  then show ?thesis
    by (rule prod_eval_nonzero)
qed

lemma common_denominator_nonzero_on_eval_domain:
  assumes idx_bound: "idx < clength * scale"
  shows "poly common_denominator_poly (h ^ idx * shift) \<noteq> 0"
proof -
  have notin: "h ^ idx * shift \<notin> set all_constraint_roots"
  proof
    assume in_roots: "h ^ idx * shift \<in> set all_constraint_roots"
    then obtain c roots d where spec_entry: "(c, roots, d) \<in> set spec"
      and in_g_map: "h ^ idx * shift \<in> set (g_map roots)"
      unfolding all_constraint_roots_def by (auto split: prod.splits)
    have "h ^ idx * shift \<notin> set (g_map roots)"
      by (rule query_domain_disjoint[OF spec_entry idx_bound])
    then show False
      using in_g_map by simp
  qed
  then show ?thesis
    unfolding common_denominator_poly_def
    by (rule prod_eval_nonzero)
qed

lemma g_power_in_g_map:
  assumes "r \<in> set roots"
  shows "g ^ r \<in> set (g_map roots)"
  using assms unfolding g_map_def by simp

lemma all_constraint_roots_distinct[simp]:
  "distinct all_constraint_roots"
  unfolding all_constraint_roots_def by simp

lemma g_map_subset_all_constraint_roots:
  assumes spec_entry: "(c, roots, d) \<in> set spec"
  shows "set (g_map roots) \<subseteq> set all_constraint_roots"
  using spec_entry
  unfolding all_constraint_roots_def
  by (auto split: prod.splits)

lemma common_denominator_factor:
  assumes spec_entry: "(c, roots, d) \<in> set spec"
  shows
    "common_denominator_poly =
      prod (g_map roots) * constraint_root_cofactor roots"
unfolding common_denominator_poly_def constraint_root_cofactor_def stark_prod_roots
  by (rule Constraint_Composition_Algebra.root_product_subset_factor)
    (use g_map_distinct[OF spec_entry] g_map_subset_all_constraint_roots[OF spec_entry] in auto)


lemma declared_quotient_degree_le_maxDegree:
  assumes spec_entry: "(c, roots, d) \<in> set spec"
  shows "d * (clength - 1) - length roots \<le> maxDegree"
proof -
  have deg_set:
    "{d * (clength - 1) - length rs | a rs d. (a, rs, d) \<in> set spec} =
      (\<lambda>(a, rs, d). d * (clength - 1) - length rs) ` set spec"
    by force
  have finite_degrees: "finite (degrees clength spec)"
    unfolding degrees_def deg_set by simp
  have entry_degree:
    "d * (clength - 1) - length roots \<in> degrees clength spec"
    using spec_entry unfolding degrees_def by blast
  show ?thesis
    unfolding maxDegree_def
    by (rule Max_ge[OF finite_degrees entry_degree])
qed

lemma constraint_roots_length_le_all_constraint_roots:
  assumes spec_entry: "(c, roots, d) \<in> set spec"
  shows "length roots \<le> length all_constraint_roots"
proof -
  have subset: "set (g_map roots) \<subseteq> set all_constraint_roots"
    by (rule g_map_subset_all_constraint_roots[OF spec_entry])
  have distinct_roots: "distinct (g_map roots)"
    by (rule g_map_distinct[OF spec_entry])
  have card_le:
    "card (set (g_map roots)) \<le> card (set all_constraint_roots)"
    by (rule card_mono) (use subset in auto)
  have "length roots = length (g_map roots)"
    unfolding g_map_def by simp
  also have "... = card (set (g_map roots))"
    using distinct_roots by (simp add: distinct_card)
  also have "... \<le> card (set all_constraint_roots)"
    by (rule card_le)
  also have "... = length all_constraint_roots"
    by (simp add: distinct_card)
  finally show ?thesis .
qed

lemma constraint_root_cofactor_degree_le:
  assumes spec_entry: "(c, roots, d) \<in> set spec"
  shows
    "degree (constraint_root_cofactor roots) \<le>
      length all_constraint_roots - length roots"
proof -
 have exact: "degree (poly_root_product (filter (\<lambda>x. x\<notin>set(g_map roots)) all_constraint_roots)) =
   length all_constraint_roots - length(g_map roots)"
   by (rule Constraint_Composition_Algebra.root_product_complement_degree)
      (use g_map_distinct[OF spec_entry] g_map_subset_all_constraint_roots[OF spec_entry] in auto)
 show ?thesis using exact unfolding constraint_root_cofactor_def stark_prod_roots g_map_def by simp
qed


lemma common_denominator_poly_degree_le:
  "degree common_denominator_poly \<le> length all_constraint_roots"
  unfolding common_denominator_poly_def
  by (rule degree_prod_le_length)

lemma common_denominator_numerator_term_degree_le_bound:
  assumes deg_f: "degree f < clength"
    and spec_entry: "(c, roots, d) \<in> set spec"
  shows
    "degree (common_denominator_numerator_term f (a, (c, roots, d))) \<le>
      query_agreement_bound"
proof -
 have degree: "degree (common_denominator_numerator_term f (a,(c,roots,d)))\<le>
     maxDegree+length all_constraint_roots"
   unfolding common_denominator_numerator_term_def CP_def monom_0
   by (simp only: case_prod_conv; rule Constraint_Composition_Algebra.weighted_term_degree_le[
       OF constraint_degree_wellformed[OF deg_f spec_entry]
         constraint_root_cofactor_degree_le[OF spec_entry]
         constraint_roots_length_le_all_constraint_roots[OF spec_entry]
         declared_quotient_degree_le_maxDegree[OF spec_entry]])
 show ?thesis using degree unfolding query_agreement_bound_def .
qed

lemma common_denominator_numerator_degree_le_bound:
  assumes deg_f: "degree f < clength"
  shows "degree (common_denominator_numerator f as) \<le> query_agreement_bound"
proof -
  have term_bound: "degree (common_denominator_numerator_term f z) \<le> query_agreement_bound"
    if "z \<in> set (zip as spec)" for z
  proof -
    obtain a c roots d where z_eq: "z = (a, (c, roots, d))"
      by (cases z rule: prod_cases4) auto
    have entry: "(c, roots, d) \<in> set spec"
      using that unfolding z_eq by (rule set_zip_rightD)
    show ?thesis unfolding z_eq
      by (rule common_denominator_numerator_term_degree_le_bound[OF deg_f entry])
  qed
  show ?thesis unfolding common_denominator_numerator_def
    by (rule degree_sum_list_le) (auto intro: term_bound)
qed

lemma common_denominator_product_degree_le_bound:
  assumes deg_q: "degree q \<le> maxDegree"
  shows "degree (common_denominator_poly * q) \<le> query_agreement_bound"
  using degree_mult_le[of common_denominator_poly q]
    common_denominator_poly_degree_le deg_q
  unfolding query_agreement_bound_def by linarith


lemma common_denominator_numerator_degree_lt:
  assumes wf: "spec_degree_wellformed"
    and deg_f: "degree f < clength"
  shows "degree (common_denominator_numerator f as) < query_sample_space_size"
  using common_denominator_numerator_degree_le_bound[OF deg_f, where as=as]
    spec_degree_wellformed_query_margin[OF wf]
  unfolding query_agreement_bound_def
  by linarith

lemma common_denominator_product_degree_lt:
  assumes wf: "spec_degree_wellformed"
    and deg_q: "degree q \<le> maxDegree"
  shows "degree (common_denominator_poly * q) < query_sample_space_size"
  using common_denominator_product_degree_le_bound[OF deg_q]
    spec_degree_wellformed_query_margin[OF wf]
  unfolding query_agreement_bound_def
  by linarith


lemma common_denominator_residual_degree_le_bound:
  assumes deg_f: "degree f < clength"
    and deg_q: "degree q \<le> maxDegree"
  shows
    "degree (common_denominator_numerator f as - common_denominator_poly * q)
      \<le> query_agreement_bound"
  by (rule degree_diff_le[
    OF common_denominator_numerator_degree_le_bound[OF deg_f]
      common_denominator_product_degree_le_bound[OF deg_q]])

lemma common_denominator_degree_bounds_from_spec_degree_wellformed:
  assumes wf: "spec_degree_wellformed"
    and deg_f: "degree f < clength"
  shows "common_denominator_degree_bounds f as"
  unfolding common_denominator_degree_bounds_def
  using common_denominator_numerator_degree_lt[OF wf deg_f]
    common_denominator_product_degree_lt[OF wf]
  by simp

lemma common_denominator_vanishes_on_constraint_root:
  assumes spec_entry: "(c, roots, d) \<in> set spec"
    and r_in: "r \<in> set roots"
  shows "poly common_denominator_poly (g ^ r) = 0"
proof -
  have factor:
    "common_denominator_poly =
      prod (g_map roots) * constraint_root_cofactor roots"
    by (rule common_denominator_factor[OF spec_entry])
  have root_in: "g ^ r \<in> set (g_map roots)"
    by (rule g_power_in_g_map[OF r_in])
  have "poly (prod (g_map roots)) (g ^ r) = 0"
    by (rule prod_eval_zero[OF root_in])
  then show ?thesis
    using factor by simp
qed

lemma g_power_notin_g_map_if_root_notin:
  assumes spec_entry: "(c, roots, d) \<in> set spec"
    and r_bound: "r < clength"
    and r_notin: "r \<notin> set roots"
  shows "g ^ r \<notin> set (g_map roots)"
proof
  assume "g ^ r \<in> set (g_map roots)"
  then obtain r' where r'_in: "r' \<in> set roots"
    and eq: "g ^ r = g ^ r'"
    unfolding g_map_def by auto
  have r'_bound: "r' < clength"
    by (rule spec_roots_in_range[OF spec_entry r'_in])
  have "r = r'"
    by (rule g_power_inj_on_range[OF r_bound r'_bound eq])
  then show False
    using r_notin r'_in by simp
qed

lemma constraint_root_cofactor_eval_nonzero:
  assumes spec_entry: "(c, roots, d) \<in> set spec"
    and r_in: "r \<in> set roots"
  shows "poly (constraint_root_cofactor roots) (g ^ r) \<noteq> 0"
unfolding constraint_root_cofactor_def stark_prod_roots
 by (rule Constraint_Composition_Algebra.root_product_complement_nonzero)
    (rule g_power_in_g_map[OF r_in])


lemma constraint_root_cofactor_kills_other_root:
  assumes root_spec: "(c0, roots0, d0) \<in> set spec"
    and r_in0: "r \<in> set roots0"
    and spec_entry: "(c, roots, d) \<in> set spec"
    and r_notin: "r \<notin> set roots"
  shows "poly (constraint_root_cofactor roots) (g ^ r) = 0"
proof -
 have root_in_all: "g^r\<in>set all_constraint_roots"
   using g_map_subset_all_constraint_roots[OF root_spec] g_power_in_g_map[OF r_in0] by auto
 have root_notin: "g^r\<notin>set(g_map roots)"
   by (rule g_power_notin_g_map_if_root_notin[
       OF spec_entry spec_roots_in_range[OF root_spec r_in0] r_notin])
 show ?thesis unfolding constraint_root_cofactor_def stark_prod_roots
   by (rule Constraint_Composition_Algebra.root_product_complement_vanishes[OF root_in_all root_notin])
qed


lemma common_denominator_residual_coefficient_nonzero:
  assumes spec_entry: "(c, roots, d) \<in> set spec"
    and r_in: "r \<in> set roots"
    and nonzero:
      "poly (c (trace_powers_of f)) (g ^ r) \<noteq> 0"
  shows
    "poly (c (trace_powers_of f)) (g ^ r) *
      poly (constraint_root_cofactor roots) (g ^ r) \<noteq> 0"
  using nonzero constraint_root_cofactor_eval_nonzero[OF spec_entry r_in]
  by simp

lemma common_denominator_numerator_root_eval:
  assumes len: "length as = length spec"
    and root_spec: "(c0, roots0, d0) \<in> set spec"
    and r_in0: "r \<in> set roots0"
  shows
    "poly (common_denominator_numerator f as) (g ^ r) =
      common_denominator_composition_root_residual f as r"
proof -
 have kill: "poly(constraint_root_cofactor roots) (g^r)=0"
   if "(a,(c,roots,d))\<in>set(zip as spec)" "r\<notin>set roots" for a c roots d
   by (rule constraint_root_cofactor_kills_other_root[
       OF root_spec r_in0 set_zip_rightD[OF that(1)] that(2)])
 note equality=Constraint_Composition_Algebra.weighted_guarded_root_eval[
   where ws="zip as spec" and x="g^r" and num="\<lambda>entry. fst entry (trace_powers_of f)"
     and cofactor="\<lambda>entry. constraint_root_cofactor(fst(snd entry))"
     and active="\<lambda>entry. r\<in>set(fst(snd entry))"]
 show ?thesis using equality kill
   unfolding common_denominator_numerator_def common_denominator_numerator_term_def
     common_denominator_composition_root_residual_def common_denominator_constraint_root_residual_def
   by (auto simp: case_prod_unfold CP_def monom_0)
qed


lemma common_denominator_mult_composition_spec_eval:
  assumes denom_nonzero:
    "\<And>c roots d. (c, roots, d) \<in> set spec \<Longrightarrow>
      poly (prod (g_map roots)) x \<noteq> 0"
  shows
    "poly common_denominator_poly x * composition_spec_eval f as x =
      poly (common_denominator_numerator f as) x"
proof -
 have factor: "common_denominator_poly=prod(g_map roots)*constraint_root_cofactor roots"
   if "(a,(c,roots,d))\<in>set(zip as spec)" for a c roots d
   by (rule common_denominator_factor[OF set_zip_rightD[OF that]])
 have nonzero: "poly(prod(g_map roots)) x\<noteq>0"
   if "(a,(c,roots,d))\<in>set(zip as spec)" for a c roots d
   by (rule denom_nonzero[OF set_zip_rightD[OF that]])
 note equality=Constraint_Composition_Algebra.weighted_common_denominator_eval[
   where D=common_denominator_poly and ws="zip as spec" and x=x
     and num="\<lambda>(c,roots,d). c(trace_powers_of f)"
     and den="\<lambda>(c,roots,d). prod(g_map roots)"
     and cofactor="\<lambda>(c,roots,d). constraint_root_cofactor roots"]
 show ?thesis using equality factor nonzero
   unfolding composition_spec_eval_def composition_spec_eval_term_def
     common_denominator_numerator_def common_denominator_numerator_term_def
   by (auto simp: case_prod_unfold CP_def monom_0)
qed


lemma common_denominator_composition_root_residual_sum_nth:
  assumes len: "length as = length spec"
  shows
    "common_denominator_composition_root_residual f as r =
      (\<Sum>i \<in> {0..<length spec}.
        common_denominator_constraint_root_residual f r (as ! i, spec ! i))"
  unfolding common_denominator_composition_root_residual_def
  by (simp add: sum_list_sum_nth len)

lemma violated_constraints_has_common_denominator_coefficient:
  assumes violated: "violated_constraints f \<noteq> {}"
  obtains i c roots d r
  where "i < length spec"
    and "spec ! i = (c, roots, d)"
    and "(c, roots, d) \<in> violated_constraints f"
    and "r \<in> set roots"
    and
      "poly (c (trace_powers_of f)) (g ^ r) *
        poly (constraint_root_cofactor roots) (g ^ r) \<noteq> 0"
proof -
  from violated_constraints_has_remainder_bad[OF violated]
  obtain entry where entry0:
    "entry \<in> violated_constraints f"
    "constraint_remainder_bad f entry"
    by blast
  obtain c roots d where entry_eq: "entry = (c, roots, d)"
    by (cases entry) auto
  have entry:
    "(c, roots, d) \<in> violated_constraints f"
    "constraint_remainder_bad f (c, roots, d)"
    using entry0 unfolding entry_eq by simp_all
  then obtain r where r:
    "r \<in> set roots"
    "poly (c (trace_powers_of f)) (g ^ r) \<noteq> 0"
    unfolding constraint_remainder_bad_def by auto
  have spec_entry: "(c, roots, d) \<in> set spec"
    using entry(1) unfolding violated_constraints_def by auto
  then obtain i where i:
    "i < length spec"
    "spec ! i = (c, roots, d)"
    by (auto simp: in_set_conv_nth)
  have coeff:
    "poly (c (trace_powers_of f)) (g ^ r) *
      poly (constraint_root_cofactor roots) (g ^ r) \<noteq> 0"
    by (rule common_denominator_residual_coefficient_nonzero
        [OF spec_entry r(1) r(2)])
  show ?thesis
    by (rule that[OF i entry(1) r(1) coeff])
qed

definition alpha_space :: "'f list set"
  where "alpha_space = {as. length as = length spec}"

definition common_denominator_hiding_alpha_space :: "'f poly \<Rightarrow> 'f list set"
  where
    "common_denominator_hiding_alpha_space f =
      {as \<in> alpha_space.
        random_combination_common_denominator_hides_violations f as}"

definition fri_challenge_space :: "nat \<Rightarrow> 'f list set"
  where "fri_challenge_space n = {bs. length bs = n}"

lemma real_nat_divide_right_mono:
  assumes "a \<le> b"
  shows "real a / real c \<le> real b / real c"
  using assms by (intro divide_right_mono) auto

lemma real_nat_divide_self:
  assumes "k \<noteq> 0"
  shows "real k / real k = 1"
  using assms by simp

lemma low_degree_trace_table_unique:
  assumes deg_f: "degree f < clength"
    and deg_q: "degree q < clength"
    and table_eq: "map (poly f) eval_domain = map (poly q) eval_domain"
  shows "f = q"
proof (rule polynomial_eq_on_evaluation_list[OF eval_domain_distinct])
  have "clength \<le> clength * scale" using scale_pos by simp
  then show "degree f < length eval_domain" "degree q < length eval_domain"
    using deg_f deg_q eval_domain_length by linarith+
  show "map (poly f) eval_domain = map (poly q) eval_domain" by (rule table_eq)
qed

definition low_degree_trace_witness :: "'f list \<Rightarrow> 'f poly"
  where
    "low_degree_trace_witness trace_table =
      (SOME f. degree f < clength \<and>
        trace_table = map (poly f) eval_domain)"

lemma low_degree_trace_witness_eq:
  assumes deg_f: "degree f < clength"
    and trace_table: "trace_table = map (poly f) eval_domain"
  shows "low_degree_trace_witness trace_table = f"
  unfolding low_degree_trace_witness_def
proof (rule some_equality)
  show "degree f < clength \<and> trace_table = map (poly f) eval_domain"
    using deg_f trace_table by simp
next
  fix q
  assume q:
    "degree q < clength \<and> trace_table = map (poly q) eval_domain"
  then have table_eq: "map (poly f) eval_domain = map (poly q) eval_domain"
    using trace_table by simp
  show "q = f"
    using low_degree_trace_table_unique[OF deg_f conjunct1[OF q] table_eq]
    by simp
qed

definition composition_trace_bad_alpha_space :: "'f list \<Rightarrow> 'f list set"
  where
    "composition_trace_bad_alpha_space trace_table =
      (let f = low_degree_trace_witness trace_table in
        if degree f < clength \<and>
           trace_table = map (poly f) eval_domain \<and>
           violated_constraints f \<noteq> {}
        then
          {as \<in> common_denominator_hiding_alpha_space f.
            common_denominator_degree_bounds f as}
        else {})"

lemma common_denominator_hiding_alpha_space_subset_alpha_space:
  "common_denominator_hiding_alpha_space f \<subseteq> alpha_space"
  unfolding common_denominator_hiding_alpha_space_def by auto

lemma composition_trace_bad_alpha_space_subset_alpha_space:
  "composition_trace_bad_alpha_space trace_table \<subseteq> alpha_space"
proof -
  let ?f = "low_degree_trace_witness trace_table"
  have "composition_trace_bad_alpha_space trace_table \<subseteq>
      common_denominator_hiding_alpha_space ?f"
    unfolding composition_trace_bad_alpha_space_def Let_def by auto
  also have "... \<subseteq> alpha_space"
    by (rule common_denominator_hiding_alpha_space_subset_alpha_space)
  finally show ?thesis .
qed

lemma trace_powers_of_eval_nth:
  assumes "k < powers"
  shows "poly (trace_powers_of f ! k) x = poly f (g ^ k * x)"
  using assms
  unfolding trace_powers_of_def XP_def
  by (simp add: poly_pcompose poly_monom)

lemma query_trace_power_eval_nth:
  assumes k_bound: "k < powers"
    and idx_bound: "idx + k * scale < clength * scale"
  shows
    "map (poly f) eval_domain ! (idx + k * scale) =
      poly (trace_powers_of f ! k) (h ^ idx * shift)"
proof -
  have eval:
    "map (poly f) eval_domain ! (idx + k * scale) =
      poly f (h ^ (idx + k * scale) * shift)"
    using eval_domain_nth[OF idx_bound] idx_bound eval_domain_length by simp
  have arg:
    "g ^ k * (h ^ idx * shift) = h ^ (idx + k * scale) * shift"
  proof -
    have gpow: "g ^ k = h ^ (scale * k)"
      using domain_alignment by (simp add: power_mult)
    have "g ^ k * (h ^ idx * shift) =
        h ^ (scale * k) * h ^ idx * shift"
      using gpow by (simp add: algebra_simps)
    also have "... = h ^ (idx + k * scale) * shift"
      by (simp add: power_add algebra_simps mult.commute)
    finally show ?thesis .
  qed
  show ?thesis
    using eval trace_powers_of_eval_nth[OF k_bound, of f "h ^ idx * shift"] arg
    by simp
qed

lemma query_values_trace_powers:
  assumes trace_table: "trace_table = map (poly f) eval_domain"
    and scaled_bound:
      "\<And>i. i \<in> set (powers_scaled idx) \<Longrightarrow> i < clength * scale"
  shows
    "map ((!) trace_table) (powers_scaled idx) =
      map (\<lambda>q. poly q (h ^ idx * shift)) (trace_powers_of f)"
  apply (rule nth_equalityI)
   apply (simp add: powers_scaled_def)
  subgoal premises bound for k
  proof -
    have member: "idx + k * scale \<in> set (powers_scaled idx)"
      using bound by (auto simp: powers_scaled_def)
    show ?thesis
      using query_trace_power_eval_nth[where k=k and idx=idx and f=f,
        OF _ scaled_bound[OF member]] bound
      by (simp add: powers_scaled_def trace_table)
  qed
  done

lemma query_consistent_at_trace_powers:
  assumes qc: "query_consistent_at trace_table composition_table as idx"
    and trace_table: "trace_table = map (poly f) eval_domain"
  shows
    "composition_table ! idx =
      cp_eval as (map (\<lambda>q. poly q (h ^ idx * shift)) (trace_powers_of f))
        (h ^ idx * shift)"
proof -
  have trace_values: "map ((!) trace_table) (powers_scaled idx) =
      map (\<lambda>q. poly q (h ^ idx * shift)) (trace_powers_of f)"
    by (rule query_values_trace_powers[OF trace_table])
       (use qc in \<open>auto simp: query_consistent_at_def\<close>)
  show ?thesis using qc
    unfolding query_consistent_at_def trace_values by auto
qed

lemma fold_add_sum_list:
  fixes f :: "'x \<Rightarrow> 'b::comm_monoid_add"
  shows "fold (\<lambda>x acc. f x + acc) xs acc = sum_list (map f xs) + acc"
  using fold_plus_sum_list_rev[of "map f xs"]
  by (simp add: fold_map comp_def)

lemma cp_eval_agrees_with_spec_lists:
  fixes specs :: "(('f poly list \<Rightarrow> 'f poly) \<times> nat list \<times> nat) list"
    and spec2s :: "(('f list \<Rightarrow> 'f) \<times> nat list) list"
    and qs :: "'f poly list"
  assumes len: "length spec2s = length specs"
    and zip_subset: "set (zip specs spec2s) \<subseteq> set (zip spec spec2)"
    and qs_len: "powers \<le> length qs"
  shows
    "fold
      (\<lambda>(a, (c2, roots2)).
        (+) (a * (c2 (map (\<lambda>q. poly q x) qs) /
          poly (prod (g_map roots2)) x)))
      (zip as spec2s) vacc =
    sum_list
      (map
        (\<lambda>(a, (c, roots, d)).
          a * (poly (c qs) x / poly (prod (g_map roots)) x))
        (zip as specs)) + vacc"
proof -
  let ?V = "\<lambda>(c2, roots2). c2 (map (\<lambda>q. poly q x) qs) /
    poly (prod (g_map roots2)) x"
  let ?S = "\<lambda>(c, roots, d). poly (c qs) x / poly (prod (g_map roots)) x"
  have point: "?S u = ?V v"
    if pair: "(u,v) \<in> set (zip specs spec2s)" for u v
  proof -
    obtain c roots d where u: "u = (c,roots,d)" by (cases u) auto
    obtain c2 roots2 where v: "v = (c2,roots2)" by (cases v) auto
    have pair_in: "((c,roots,d),(c2,roots2)) \<in> set (zip spec spec2)"
      using pair zip_subset unfolding u v by blast
    show ?thesis
      using specs_agree[OF pair_in qs_len, of x] by (simp add: u v)
  qed
  have aligned: "list_all2 (\<lambda>u v. ?S u = ?V v) specs spec2s"
    using len point by (auto simp: list_all2_iff)
  have coefficients: "map ?S specs = map ?V spec2s"
    using aligned by (simp only: list_all2_eq list_all2_map1 list_all2_map2)
  have terms_eq:
    "map (\<lambda>(a,v). a * ?V v) (zip as spec2s) =
      map (\<lambda>(a,s). a * ?S s) (zip as specs)"
    using arg_cong[OF coefficients, where f="\<lambda>cs. map (\<lambda>(a,c). a*c) (zip as cs)"]
    by (simp add: map_zip_map2 split_def)
  have fold_eq:
    "fold
      (\<lambda>(a, (c2, roots2)).
        (+) (a * (c2 (map (\<lambda>q. poly q x) qs) /
          poly (prod (g_map roots2)) x)))
      (zip as spec2s) vacc =
      fold (\<lambda>z acc. (case z of (a,v) \<Rightarrow> a * ?V v) + acc)
        (zip as spec2s) vacc"
    by (rule fold_cong) (auto simp: fun_eq_iff split: prod.splits)
  show ?thesis
    unfolding fold_eq fold_add_sum_list
    using terms_eq by (simp add: split_def)
qed

lemma cp_eval_trace_powers_agrees_with_spec:
  "cp_eval as (map (\<lambda>q. poly q x) (trace_powers_of f)) x =
    composition_spec_eval f as x"
  using cp_eval_agrees_with_spec_lists[OF spec2_length subset_refl,
    where qs="trace_powers_of f" and as=as and x=x and vacc=0]
  unfolding cp_eval_def composition_spec_eval_def composition_spec_eval_term_def
  by (simp add: case_prod_unfold split_beta')

lemma common_denominator_mult_cp_eval_trace_powers:
  assumes idx_bound: "idx < clength * scale"
  shows
    "poly common_denominator_poly (h ^ idx * shift) *
      cp_eval as
        (map (\<lambda>q. poly q (h ^ idx * shift)) (trace_powers_of f))
        (h ^ idx * shift) =
      poly (common_denominator_numerator f as) (h ^ idx * shift)"
  unfolding cp_eval_trace_powers_agrees_with_spec
  by (rule common_denominator_mult_composition_spec_eval)
    (rule query_denominator_nonzero[OF _ idx_bound])

lemma common_denominator_numerator_identity_residual_zero:
  assumes len: "length as = length spec"
    and identity:
      "common_denominator_numerator f as = common_denominator_poly * q"
    and spec_entry: "(c, roots, d) \<in> set spec"
    and r_in: "r \<in> set roots"
  shows "common_denominator_composition_root_residual f as r = 0"
proof -
  have numerator_eval:
    "poly (common_denominator_numerator f as) (g ^ r) =
      common_denominator_composition_root_residual f as r"
    by (rule common_denominator_numerator_root_eval[OF len spec_entry r_in])
  have root_zero: "poly common_denominator_poly (g ^ r) = 0"
    by (rule common_denominator_vanishes_on_constraint_root
        [OF spec_entry r_in])
  have "poly (common_denominator_numerator f as) (g ^ r) = 0"
    using identity root_zero by simp
  then show ?thesis
    using numerator_eval by simp
qed

lemma common_denominator_numerator_identity_hides_violations:
  assumes len: "length as = length spec"
    and violated: "violated_constraints f \<noteq> {}"
    and identity:
      "common_denominator_numerator f as = common_denominator_poly * q"
  shows "random_combination_common_denominator_hides_violations f as"
  using common_denominator_numerator_identity_residual_zero[OF len identity]
    violated
  unfolding random_combination_common_denominator_hides_violations_def violated_constraints_def
  by auto

lemma composition_table_agrees_with_rational_expression:
  assumes composition_low:
      "composition_table_low_degree maxDegree composition_table"
    and trace_table: "trace_table = map (poly f) eval_domain"
    and all_queries: "all_queries_consistent trace_table composition_table as"
  obtains q where
    "degree q \<le> maxDegree"
    and "\<And>idx. idx \<in> query_sample_space \<Longrightarrow>
      poly q (h ^ idx * shift) =
        cp_eval as (map (\<lambda>p. poly p (h ^ idx * shift)) (trace_powers_of f))
          (h ^ idx * shift)"
proof -
  obtain q where degree: "degree q \<le> maxDegree"
    and table: "composition_table = map (poly q) eval_domain"
    using composition_low unfolding composition_table_low_degree_def by blast
  have agree: "\<And>idx. idx \<in> query_sample_space \<Longrightarrow>
      poly q (h ^ idx * shift) =
        cp_eval as (map (\<lambda>p. poly p (h ^ idx * shift)) (trace_powers_of f))
          (h ^ idx * shift)"
    using query_consistent_at_trace_powers[OF _ trace_table] all_queries table
      query_sample_space_less_domain eval_domain_nth eval_domain_length
    unfolding all_queries_consistent_def by fastforce
  show ?thesis by (rule that[OF degree agree])
qed

lemma common_denominator_numerator_identity_from_queries:
  assumes composition_low:
      "composition_table_low_degree maxDegree composition_table"
    and trace_table: "trace_table = map (poly f) eval_domain"
    and all_queries: "all_queries_consistent trace_table composition_table as"
    and num_deg:
      "degree (common_denominator_numerator f as) < query_sample_space_size"
    and prod_deg:
      "\<And>q. degree q \<le> maxDegree \<Longrightarrow>
        degree (common_denominator_poly * q) < query_sample_space_size"
  obtains q where
    "degree q \<le> maxDegree"
    and "common_denominator_numerator f as = common_denominator_poly * q"
proof -
 obtain q where degree: "degree q\<le>maxDegree" and agree:
   "\<And>idx. idx\<in>query_sample_space \<Longrightarrow> poly q (h^idx*shift)=
     cp_eval as (map(\<lambda>p. poly p (h^idx*shift))(trace_powers_of f)) (h^idx*shift)"
   using composition_table_agrees_with_rational_expression[OF composition_low trace_table all_queries] by blast
 have identity: "common_denominator_numerator f as=common_denominator_poly*q"
 proof (rule Constraint_Composition_Algebra.denominator_identity_from_samples[
     where I=query_sample_space and x="\<lambda>i. h^i*shift"
       and observe="\<lambda>i. cp_eval as (map(\<lambda>p. poly p (h^i*shift))(trace_powers_of f)) (h^i*shift)"])
   show "inj_on (\<lambda>i. h^i*shift) query_sample_space" by (rule query_sample_evaluation_inj)
   show "degree(common_denominator_numerator f as)<card query_sample_space" using num_deg by simp
   show "degree(common_denominator_poly*q)<card query_sample_space" using prod_deg[OF degree] by simp
   show "\<And>i. i\<in>query_sample_space \<Longrightarrow> poly common_denominator_poly (h^i*shift)*
       cp_eval as (map(\<lambda>p. poly p (h^i*shift))(trace_powers_of f)) (h^i*shift)=
       poly(common_denominator_numerator f as) (h^i*shift)"
     by (rule common_denominator_mult_cp_eval_trace_powers, rule query_sample_space_less_domain)
   show "\<And>i. i\<in>query_sample_space \<Longrightarrow> poly q (h^i*shift)=
       cp_eval as (map(\<lambda>p. poly p (h^i*shift))(trace_powers_of f)) (h^i*shift)" by (rule agree)
 qed
 show thesis by (rule that[OF degree identity])
qed


lemma common_denominator_numerator_identity_from_queries_bounds:
  assumes composition_low:
      "composition_table_low_degree maxDegree composition_table"
    and trace_table: "trace_table = map (poly f) eval_domain"
    and all_queries: "all_queries_consistent trace_table composition_table as"
    and bounds: "common_denominator_degree_bounds f as"
  obtains q where
    "degree q \<le> maxDegree"
    and "common_denominator_numerator f as = common_denominator_poly * q"
  using common_denominator_numerator_identity_from_queries[OF composition_low trace_table all_queries]
    bounds that
  unfolding common_denominator_degree_bounds_def
  by blast

lemma random_combination_common_denominator_hides_from_queries:
  assumes len_as: "length as = length spec"
    and false_statement: "\<not> exists_valid_trace"
    and deg_f: "degree f < clength"
    and trace_table: "trace_table = map (poly f) eval_domain"
    and composition_low:
      "composition_table_low_degree maxDegree composition_table"
    and all_queries: "all_queries_consistent trace_table composition_table as"
    and bounds: "common_denominator_degree_bounds f as"
  shows "random_combination_common_denominator_hides_violations f as"
proof -
  have violated: "violated_constraints f \<noteq> {}"
    by (rule false_statement_violated_constraints[OF false_statement deg_f])
  from common_denominator_numerator_identity_from_queries_bounds
      [OF composition_low trace_table all_queries bounds]
  obtain q where
    "degree q \<le> maxDegree"
    and identity:
      "common_denominator_numerator f as = common_denominator_poly * q"
    by blast
  show ?thesis
    by (rule common_denominator_numerator_identity_hides_violations
        [OF len_as violated identity])
qed

lemma query_consistent_at_from_common_denominator_residual_zero:
  assumes trace_table: "trace_table = map (poly f) eval_domain"
    and composition_table: "composition_table = map (poly q) eval_domain"
    and residual_zero:
      "common_denominator_numerator f as - common_denominator_poly * q = 0"
    and idx_in: "idx \<in> query_sample_space"
  shows "query_consistent_at trace_table composition_table as idx"
proof -
  have idx_bound: "idx < clength * scale"
    by (rule query_sample_space_less_domain[OF idx_in])
  have powers_bound: "\<forall>i \<in> set (powers_scaled idx). i < clength * scale"
    using query_sample_space_powers_scaled_bound[OF idx_in] by blast
  have trace_values:
    "map ((!) trace_table) (powers_scaled idx) =
      map (\<lambda>p. poly p (h ^ idx * shift)) (trace_powers_of f)"
    by (rule query_values_trace_powers[OF trace_table])
      (rule query_sample_space_powers_scaled_bound[OF idx_in])
  have residual_eval:
    "poly (common_denominator_numerator f as) (h ^ idx * shift) =
      poly common_denominator_poly (h ^ idx * shift) * poly q (h ^ idx * shift)"
    using residual_zero by simp
  have cp_value:
    "cp_eval as (map (\<lambda>p. poly p (h ^ idx * shift)) (trace_powers_of f))
        (h ^ idx * shift) = poly q (h ^ idx * shift)"
    using common_denominator_mult_cp_eval_trace_powers[OF idx_bound, of as f]
      common_denominator_nonzero_on_eval_domain[OF idx_bound] residual_eval by simp
  show ?thesis unfolding query_consistent_at_def
    using idx_bound powers_bound trace_values cp_value trace_table composition_table
      eval_domain_nth[OF idx_bound] eval_domain_length by auto
qed

lemma all_queries_consistent_from_common_denominator_residual_zero:
  assumes trace_table: "trace_table = map (poly f) eval_domain"
    and composition_table: "composition_table = map (poly q) eval_domain"
    and residual_zero:
      "common_denominator_numerator f as - common_denominator_poly * q = 0"
  shows "all_queries_consistent trace_table composition_table as"
  unfolding all_queries_consistent_def
  using query_consistent_at_from_common_denominator_residual_zero
    [OF trace_table composition_table residual_zero]
  by blast

lemma common_denominator_residual_nonzero_from_query_disagreement:
  assumes trace_table: "trace_table = map (poly f) eval_domain"
    and composition_table: "composition_table = map (poly q) eval_domain"
    and not_all: "\<not> all_queries_consistent trace_table composition_table as"
  shows "common_denominator_numerator f as - common_denominator_poly * q \<noteq> 0"
  using all_queries_consistent_from_common_denominator_residual_zero[
    OF trace_table composition_table] not_all by blast

lemma query_consistent_at_imp_residual_zero:
 assumes trace: "trace_table=map(poly f) eval_domain"
   and composition: "composition_table=map(poly q) eval_domain"
   and sample: "idx\<in>query_sample_space"
   and consistent: "query_consistent_at trace_table composition_table as idx"
 shows "poly(common_denominator_numerator f as-common_denominator_poly*q) (h^idx*shift)=0"
proof -
 have bound: "idx<clength*scale" by (rule query_sample_space_less_domain[OF sample])
 have equation: "cp_eval as (map(\<lambda>p. poly p (h^idx*shift))(trace_powers_of f)) (h^idx*shift)=
     poly q (h^idx*shift)"
   using query_consistent_at_trace_powers[OF consistent trace] composition
     eval_domain_nth[OF bound] bound eval_domain_length by simp
 show ?thesis using common_denominator_mult_cp_eval_trace_powers[OF bound, where as=as and f=f] equation by simp
qed

lemma query_agreement_indices_card_bound:
  assumes trace_low: "trace_table_low_degree trace_table"
    and composition_low:
      "composition_table_low_degree maxDegree composition_table"
    and not_all:
      "\<not> all_queries_consistent trace_table composition_table as"
  shows "card (query_agreement_indices trace_table composition_table as) \<le>
    query_agreement_bound"
proof -
 from trace_low obtain f where deg_f: "degree f<clength"
   and trace: "trace_table=map(poly f) eval_domain" unfolding trace_table_low_degree_def by blast
 from composition_low obtain q where deg_q: "degree q\<le>maxDegree"
   and composition: "composition_table=map(poly q) eval_domain" unfolding composition_table_low_degree_def by blast
 let ?A="query_agreement_indices trace_table composition_table as"
 have subset: "?A\<subseteq>query_sample_space" unfolding query_agreement_indices_def by auto
 have roots: "poly(common_denominator_numerator f as-common_denominator_poly*q) (h^i*shift)=0"
   if "i\<in>?A" for i
   by (rule query_consistent_at_imp_residual_zero[OF trace composition])
      (use that in \<open>auto simp: query_agreement_indices_def\<close>)
 have count: "card ?A\<le>degree(common_denominator_numerator f as-common_denominator_poly*q)"
   by (rule Constraint_Composition_Algebra.polynomial_index_roots_card[
       OF common_denominator_residual_nonzero_from_query_disagreement[OF trace composition not_all]
         inj_on_subset[OF query_sample_evaluation_inj subset] roots])
 show ?thesis using count common_denominator_residual_degree_le_bound[OF deg_f deg_q, where as=as] by linarith
qed


end

end
