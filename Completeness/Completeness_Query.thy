(*  Title:      Completeness_Query.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Completeness_Query
  imports
  "Stark_Completeness.Completeness_Algebra"
  "Polynomial_Products.Cyclic_Power_Domains"
begin

context verification
begin

lemma query_f_eval_nth:
  assumes "i < length p.eval_domain"
  shows "p.f_eval ! i = poly p.f (p.eval_domain ! i)"
  using assms unfolding p.f_eval_def by simp

lemma f_powers_nth:
  assumes "k < powers"
  shows "p.f_powers ! k = p.f \<circ>\<^sub>p XP (p.g ^ k)"
  using assms unfolding p.f_powers_def by simp

lemma f_powers_length:
  "length p.f_powers = powers"
  unfolding p.f_powers_def by simp

lemma f_powers_eval:
  assumes "k < powers"
  shows "poly (p.f_powers ! k) x = poly p.f (x * p.g ^ k)"
  using f_powers_nth[OF assms]
  unfolding XP_def
  by (simp add: poly_pcompose poly_monom algebra_simps)

lemma query_cp_eval_nth:
  assumes "i < length p.eval_domain"
  shows "p.cp_eval as ! i = poly (p.cp as p.f_powers) (p.eval_domain ! i)"
  using assms unfolding p.cp_eval_def by simp

lemma powers_scaled_setD:
  assumes "i \<in> set (p.powers_scaled idx)"
  obtains k where "k < powers" and "i = idx + k * scale"
  using assms unfolding p.powers_scaled_def by auto

lemma max_powers_less_clength:
  "Max (set [0..<powers]) < clength"
proof -
  have "Max (set [0..<powers]) = powers - 1"
    using p.powers_pos by (intro Max_eqI) auto
  also have "... < clength"
    using p.powers_pos p.powers_le_clength by simp
  finally show ?thesis .
qed

lemma index_less_domain:
  "p.index x < clength * scale"
proof -
  have max_le: "Max (set [0..<powers]) < clength"
    by (rule max_powers_less_clength)
  have mod_pos: "0 < clength * scale - Max (set [0..<powers]) * scale"
    using max_le p.scale_pos
    by (simp add: diff_mult_distrib2)
  have idx_lt:
    "p.index x < clength * scale - Max (set [0..<powers]) * scale"
    unfolding p.index_def
    using mod_pos by simp
  have "clength * scale - Max (set [0..<powers]) * scale \<le> clength * scale"
    by simp
  then show ?thesis
    using idx_lt by linarith
qed

lemma index_less_domain_tail:
  assumes "k < powers"
  shows "p.index x + k * scale < clength * scale"
proof -
  have max_le: "Max (set [0..<powers]) < clength"
    by (rule max_powers_less_clength)
  have mod_pos: "0 < clength * scale - Max (set [0..<powers]) * scale"
    using max_le p.scale_pos
    by (simp add: diff_mult_distrib2)
  have idx_lt:
    "p.index x < clength * scale - Max (set [0..<powers]) * scale"
    unfolding p.index_def
    using mod_pos by simp
  have k_le_max: "k * scale \<le> Max (set [0..<powers]) * scale"
  proof (cases "powers = 0")
    case True
    then show ?thesis using assms by simp
  next
    case False
    then have "k \<le> Max (set [0..<powers])"
      using assms by simp
    then show ?thesis by simp
  qed
  have "p.index x + k * scale <
    (clength * scale - Max (set [0..<powers]) * scale) +
      Max (set [0..<powers]) * scale"
    using idx_lt k_le_max by linarith
  also have "... = clength * scale"
    using max_le p.scale_pos
    by (simp add: diff_mult_distrib2)
  finally show ?thesis .
qed

lemma powers_scaled_index_bound:
  assumes "i \<in> set (p.powers_scaled (p.index x))"
  shows "i < clength * scale"
  using assms
  by (auto elim!: powers_scaled_setD intro!: index_less_domain_tail)

lemma f_eval_length:
  "length p.f_eval = clength * scale"
  unfolding p.f_eval_def p.eval_domain_def p.H_def by simp

lemma trace_polynomial_degree_lt_clength:
  "degree p.f < clength"
proof -
  have vals_len: "length vals = clength"
    using p.trace_length by simp
  have G_len: "length p.G = clength"
    unfolding p.G_def by simp
  have deg_le:
    "degree p.f \<le> length (zip p.G vals) - 1"
    unfolding p.f_def by (rule degree_lagrange_interpolation_poly)
  have zip_len: "length (zip p.G vals) = clength"
    using vals_len G_len by simp
  show ?thesis
    using deg_le zip_len p.clength_pos by simp
qed

lemma honest_initial_trace_fri_accumulator_value:
  assumes fv_eq: "fv = map (\<lambda>i. p.f_eval ! i) (p.powers_scaled (p.index x))"
    and l0_eq: "l0 = p.f_eval"
  shows "hd fv = l0 ! p.index x"
proof -
  have range: "[0..<powers] = 0 # [1..<powers]"
    using p.powers_pos by (simp add: upt_conv_Cons)
  have ps:
    "p.powers_scaled (p.index x) =
      p.index x # map (\<lambda>xa. p.index x + xa * scale) [1..<powers]"
    unfolding p.powers_scaled_def using range by simp
  show ?thesis
    using fv_eq l0_eq ps by simp
qed

lemma eval_domain_length:
  "length p.eval_domain = clength * scale"
  unfolding p.eval_domain_def p.H_def by simp

lemma eval_domain_nth:
  assumes "i < clength * scale"
  shows "p.eval_domain ! i = p.h ^ i * shift"
  using assms
  unfolding p.eval_domain_def p.H_def
  by (simp add: mult.commute)

lemma query_f_power_eval_nth:
  assumes k_bound: "k < powers"
    and idx_bound: "idx + k * scale < clength * scale"
  shows
    "p.f_eval ! (idx + k * scale) =
      poly (p.f_powers ! k) (p.h ^ idx * shift)"
proof -
  have eval:
    "p.f_eval ! (idx + k * scale) =
      poly p.f (p.h ^ (idx + k * scale) * shift)"
    using query_f_eval_nth[of "idx + k * scale"] eval_domain_nth[OF idx_bound]
      idx_bound eval_domain_length
    by simp
  have arg:
    "(p.h ^ idx * shift) * p.g ^ k = p.h ^ (idx + k * scale) * shift"
  proof -
    have gpow: "p.g ^ k = p.h ^ (scale * k)"
      using p.domain_alignment by (simp add: power_mult)
    have "(p.h ^ idx * shift) * p.g ^ k =
        p.h ^ idx * p.h ^ (scale * k) * shift"
      using gpow by (simp add: algebra_simps)
    also have "... = p.h ^ (idx + k * scale) * shift"
      by (simp add: power_add algebra_simps mult.commute)
    finally show ?thesis .
  qed
  show ?thesis
    using eval f_powers_eval[OF k_bound, of "p.h ^ idx * shift"] arg
    by simp
qed

lemma honest_query_values_f_powers:
  "map (\<lambda>i. p.f_eval ! i) (p.powers_scaled (p.index x)) =
    map (\<lambda>q. poly q (p.h ^ p.index x * shift)) p.f_powers"
proof (rule nth_equalityI)
  show "length (map (\<lambda>i. p.f_eval ! i) (p.powers_scaled (p.index x))) =
    length (map (\<lambda>q. poly q (p.h ^ p.index x * shift)) p.f_powers)"
    unfolding p.powers_scaled_def using f_powers_length by simp
next
  fix k
  assume k_bound:
    "k < length (map (\<lambda>i. p.f_eval ! i) (p.powers_scaled (p.index x)))"
  then have k_lt: "k < powers"
    unfolding p.powers_scaled_def by simp
  have idx_bound: "p.index x + k * scale < clength * scale"
    by (rule index_less_domain_tail[OF k_lt])
  have left:
    "map (\<lambda>i. p.f_eval ! i) (p.powers_scaled (p.index x)) ! k =
      p.f_eval ! (p.index x + k * scale)"
    using k_lt unfolding p.powers_scaled_def by simp
  have right:
    "map (\<lambda>q. poly q (p.h ^ p.index x * shift)) p.f_powers ! k =
      poly (p.f_powers ! k) (p.h ^ p.index x * shift)"
    using k_lt f_powers_length by simp
  show
    "map (\<lambda>i. p.f_eval ! i) (p.powers_scaled (p.index x)) ! k =
     map (\<lambda>q. poly q (p.h ^ p.index x * shift)) p.f_powers ! k"
    using query_f_power_eval_nth[OF k_lt idx_bound] left right by simp
qed

lemma honest_cp_eval_agrees_lists:
  fixes specs :: "(('f poly list \<Rightarrow> 'f poly) \<times> nat list \<times> nat) list"
    and spec2s :: "(('f list \<Rightarrow> 'f) \<times> nat list) list"
    and pacc :: "'f poly"
    and vacc :: "'f"
  assumes hta: "honest_trace_algebra"
    and idx_bound: "idx < clength * scale"
    and len: "length spec2s = length specs"
    and zip_subset: "set (zip specs spec2s) \<subseteq> set (zip spec spec2)"
    and specs_subset: "set specs \<subseteq> set spec"
    and acc_eq: "vacc = poly pacc (p.h ^ idx * shift)"
  shows
    "fold
      (\<lambda>(a, (c2, roots2)).
        (+) (a * (c2 (map (\<lambda>q. poly q (p.h ^ idx * shift)) p.f_powers) div
          poly (prod (p.g_map roots2)) (p.h ^ idx * shift))))
      (zip as spec2s) vacc =
    poly
      (fold
        (\<lambda>(a, (c, roots, _)).
          (+) (CP a * ((c p.f_powers) div prod (p.g_map roots))))
        (zip as specs) pacc)
      (p.h ^ idx * shift)"
  using len zip_subset specs_subset acc_eq
proof (induction specs arbitrary: as spec2s pacc vacc)
  case Nil
  then have "spec2s = []"
    by simp
  then show ?case
    using Nil.prems(4) by simp
next
  case (Cons s specs')
  obtain c roots d where s_eq: "s = (c, roots, d)"
    by (cases s) auto
  show ?case
  proof (cases spec2s)
    case Nil
    then show ?thesis
      using Cons.prems(1) by simp
  next
    case spec2_Cons: (Cons s2 spec2s')
    then obtain c2 roots2 where s2_eq: "s2 = (c2, roots2)"
      by (cases s2) auto
    have len_tail: "length spec2s' = length specs'"
      using Cons.prems(1) spec2_Cons by simp
    show ?thesis
    proof (cases as)
      case Nil
      then show ?thesis
        using Cons.prems(4) by simp
    next
      case as_Cons: (Cons a as')
      have pair_in:
        "((c, roots, d), (c2, roots2)) \<in> set (zip spec spec2)"
      proof -
        have "(s, s2) \<in> set (zip (s # specs') (s2 # spec2s'))"
          by simp
        moreover have "set (zip (s # specs') (s2 # spec2s')) \<subseteq> set (zip spec spec2)"
          using Cons.prems(2) spec2_Cons by simp
        ultimately have "(s, s2) \<in> set (zip spec spec2)"
          by blast
        then show ?thesis
          using s_eq s2_eq by simp
      qed
      have spec_entry: "(c, roots, d) \<in> set spec"
      proof -
        have "s \<in> set (s # specs')"
          by simp
        then have "s \<in> set spec"
          using Cons.prems(3) by blast
        then show ?thesis
          using s_eq by simp
      qed
      have roots_eq: "roots2 = roots"
        and raw_eq:
          "c2 (map (\<lambda>q. poly q (p.h ^ idx * shift)) p.f_powers) =
            poly (c p.f_powers) (p.h ^ idx * shift)"
        using v.specs_agree[OF pair_in, of p.f_powers "p.h ^ idx * shift"]
        unfolding p.f_powers_def by simp_all
      have quotient_eq:
        "poly ((c p.f_powers) div prod (p.g_map roots)) (p.h ^ idx * shift) =
          poly (c p.f_powers) (p.h ^ idx * shift) div
            poly (prod (p.g_map roots)) (p.h ^ idx * shift)"
        by (rule honest_trace_algebra_quotient_eval[OF hta spec_entry idx_bound])
      have cp_eval: "poly (CP a) (p.h ^ idx * shift) = a"
        by (simp add: CP_def poly_monom)
      have term_eq:
        "a * (c2 (map (\<lambda>q. poly q (p.h ^ idx * shift)) p.f_powers) div
            poly (prod (p.g_map roots2)) (p.h ^ idx * shift)) =
          poly (CP a * ((c p.f_powers) div prod (p.g_map roots)))
            (p.h ^ idx * shift)"
        using roots_eq raw_eq quotient_eq cp_eval by simp
      have acc_step:
        "a * (c2 (map (\<lambda>q. poly q (p.h ^ idx * shift)) p.f_powers) div
            poly (prod (p.g_map roots2)) (p.h ^ idx * shift)) + vacc =
          poly (CP a * ((c p.f_powers) div prod (p.g_map roots)) + pacc)
            (p.h ^ idx * shift)"
        using term_eq Cons.prems(4) by simp
      have tail:
        "fold
          (\<lambda>(a, (c2, roots2)).
            (+) (a * (c2 (map (\<lambda>q. poly q (p.h ^ idx * shift)) p.f_powers) div
              poly (prod (p.g_map roots2)) (p.h ^ idx * shift))))
          (zip as' spec2s')
          (a * (c2 (map (\<lambda>q. poly q (p.h ^ idx * shift)) p.f_powers) div
            poly (prod (p.g_map roots2)) (p.h ^ idx * shift)) + vacc) =
        poly
          (fold
            (\<lambda>(a, (c, roots, _)).
              (+) (CP a * ((c p.f_powers) div prod (p.g_map roots))))
            (zip as' specs')
            (CP a * ((c p.f_powers) div prod (p.g_map roots)) + pacc))
          (p.h ^ idx * shift)"
      proof (rule Cons.IH)
        show "length spec2s' = length specs'"
          using len_tail .
        show "set (zip specs' spec2s') \<subseteq> set (zip spec spec2)"
          using Cons.prems(2) spec2_Cons by auto
        show "set specs' \<subseteq> set spec"
          using Cons.prems(3) by auto
        show "a * (c2 (map (\<lambda>q. poly q (p.h ^ idx * shift)) p.f_powers) /
            poly (prod (p.g_map roots2)) (p.h ^ idx * shift)) + vacc =
          poly (CP a * ((c p.f_powers) div prod (p.g_map roots)) + pacc)
            (p.h ^ idx * shift)"
          using acc_step by simp
      qed
      show ?thesis
        using as_Cons spec2_Cons s_eq s2_eq tail by simp
    qed
  qed
qed

lemma honest_cp_eval_agrees:
  assumes hta: "honest_trace_algebra"
    and idx_bound: "idx < clength * scale"
  shows
    "v.cp_eval as (map (\<lambda>q. poly q (p.h ^ idx * shift)) p.f_powers)
        (p.h ^ idx * shift) =
      poly (p.cp as p.f_powers) (p.h ^ idx * shift)"
  unfolding v.cp_eval_def p.cp_def
  by (rule honest_cp_eval_agrees_lists[OF hta idx_bound])
    (use v.spec2_length in auto)

lemma honest_query_cp_value:
  assumes "honest_trace_valid"
  shows
    "v.cp_eval as (map (\<lambda>i. p.f_eval ! i) (p.powers_scaled (p.index x)))
        (p.h ^ p.index x * shift) =
      poly (p.cp as p.f_powers) (p.h ^ p.index x * shift)"
proof -
  have hta: "honest_trace_algebra"
    using assms unfolding honest_trace_valid_def by simp
  have idx_bound: "p.index x < clength * scale"
    by (rule index_less_domain)
  show ?thesis
    using honest_cp_eval_agrees[OF hta idx_bound, of as]
      honest_query_values_f_powers[of x]
    by simp
qed

lemma cp_eval_index_value:
  "p.cp_eval as ! p.index x =
    poly (p.cp as p.f_powers) (p.h ^ p.index x * shift)"
proof -
  have idx_bound: "p.index x < length p.eval_domain"
    using index_less_domain eval_domain_length by simp
  have "p.cp_eval as ! p.index x =
    poly (p.cp as p.f_powers) (p.eval_domain ! p.index x)"
    by (rule query_cp_eval_nth[OF idx_bound])
  also have "... = poly (p.cp as p.f_powers) (p.h ^ p.index x * shift)"
    using eval_domain_nth[OF index_less_domain[of x]] by simp
  finally show ?thesis .
qed

lemma honest_initial_fri_accumulator_value:
  assumes htv: "honest_trace_valid"
    and as_eq: "as' = as"
    and fv_eq: "fv = map (\<lambda>i. p.f_eval ! i) (p.powers_scaled (p.index x))"
    and l0_eq: "l0 = p.cp_eval as"
  shows
    "v.cp_eval as' fv (p.h ^ p.index x * shift) = l0 ! p.index x"
  using honest_query_cp_value[OF htv, of as x] cp_eval_index_value[of as x]
    as_eq fv_eq l0_eq
  by simp

lemma h_nonzero:
  "p.h \<noteq> 0"
  unfolding p.h_def using p.omega_nonzero_derived by simp

lemma verifier_domain_point_nonzero:
  "((p.h ^ i) * shift) ^ pw \<noteq> 0"
  using h_nonzero p.shift_nonzero by simp

lemma eval_domain_size_pos:
  "0 < clength * scale"
  using maxDegree_less_eval_domain by linarith

lemma h_power_mod_eval_domain:
  "p.h ^ (k mod (clength * scale)) = p.h ^ k"
  by (rule power_mod_period[OF p.h_order])

lemma h_half_shift:
  "p.h ^ (k + (clength * scale) div 2) = -(p.h ^ k)"
  using p.h_half_order
  by (simp add: power_add algebra_simps)

lemma mod_mult_right_factor_nat:
  fixes a b c :: nat
  assumes b_pos: "0 < b"
    and c_pos: "0 < c"
  shows "((a mod b) * c) mod (b * c) = (a * c) mod (b * c)"
  by (simp add: mult_mod_left)

lemma fri_sibling_domain_round:
  assumes len_pos: "0 < len"
    and even_len: "2 dvd len"
    and round: "len * pw = clength * scale"
  shows
    "((p.h ^ ((i + len div 2) mod len)) * shift) ^ pw =
      - (((p.h ^ i) * shift) ^ pw)"
  by (rule shifted_power_half_turn[OF even_len round p.h_order p.h_half_order])

lemma fri_sibling_domain_at:
  assumes len_pos: "0 < len"
    and even_len: "2 dvd len"
    and round: "len * pw = clength * scale"
    and z_eq: "z = ((p.h ^ i) * shift) ^ pw"
    and d_sib:
      "d ! ((i + len div 2) mod len) =
        ((p.h ^ ((i + len div 2) mod len)) * shift) ^ pw"
  shows "d ! ((i + len div 2) mod len) = - z"
  using fri_sibling_domain_round[OF len_pos even_len round, of i] z_eq d_sib
  by simp

lemma fri_next_domain_round:
  assumes half_pos: "0 < len div 2"
    and even_len: "2 dvd len"
    and round: "len * pw = clength * scale"
  shows
    "((p.h ^ i) * shift) ^ pw * ((p.h ^ i) * shift) ^ pw =
      ((p.h ^ (i mod (len div 2))) * shift) ^ (pw + pw)"
  using shifted_power_square_reindex[OF even_len round p.h_order, where c=shift and i=i]
  by (simp add: power2_eq_square)

lemma cp_eval_length:
  "length (p.cp_eval as) = clength * scale"
  unfolding p.cp_eval_def using eval_domain_length by simp

lemma f_eval_length_power:
  "\<exists>n. length p.f_eval = 2 ^ n"
  using p.eval_domain_length_power f_eval_length by simp

lemma cp_eval_length_power:
  "\<exists>n. length (p.cp_eval as) = 2 ^ n"
  using p.eval_domain_length_power cp_eval_length by simp

lemma ceil_log_Suc_le_power:
  assumes "d < 2 ^ N"
  shows "ceil_log (Suc d) \<le> N"
proof (cases "d = 0")
  case True
  then show ?thesis
    unfolding ceil_log_def by simp
next
  case False
  then have d_pos: "0 < d"
    by simp
  have "2 ^ floor_log d \<le> d"
    by (rule floor_log_exp2_le[OF d_pos])
  also have "... < 2 ^ N"
    using assms .
  finally have "floor_log d < N"
    by (subst (asm) power_strict_increasing_iff) simp_all
  then show ?thesis
    using False unfolding ceil_log_def by simp
qed

lemma ceil_log_mono:
  assumes "m \<le> n"
  shows "ceil_log m \<le> ceil_log n"
  using assms
  by (rule Soundness_Oracle_Verifier.soundness.ceil_log_mono)

lemma fri_rounds_le_eval_domain_log:
  assumes htv: "honest_trace_valid"
    and cp'_def: "cp' = p.cp as p.f_powers"
    and nrounds_def: "nrounds = ceil_log (degree cp' + 1)"
    and init_len: "length (p.cp_eval as) = 2 ^ N"
  shows "nrounds \<le> N"
proof -
  have "degree cp' \<le> p.maxDegree"
    using composition_degree_from_honest_trace_valid[OF htv, of as] cp'_def by simp
  also have "... < clength * scale"
    by (rule maxDegree_less_eval_domain)
  also have "... = 2 ^ N"
    using init_len cp_eval_length by simp
  finally have "degree cp' < 2 ^ N" .
  then show ?thesis
    using ceil_log_Suc_le_power[of "degree cp'" N]
    unfolding nrounds_def by simp
qed

lemma query_authentication_path_length:
  assumes create_f:
    "Some (f_merkle, s1) \<in> set_pmf ((p.create p.f_eval) init_state)"
    and i_in: "i \<in> set (p.powers_scaled (p.index x))"
  shows
    "length (get_authentication_path (length p.f_eval) i f_merkle) =
      floor_log (length p.f_eval)"
proof -
  have i_bound: "i < length p.f_eval"
    using i_in unfolding f_eval_length
    by (rule powers_scaled_index_bound)
  then have len_pos: "0 < length p.f_eval"
    by (cases p.f_eval) simp_all
  show ?thesis
    by (rule p.create_get_authentication_path_len[OF create_f len_pos])
      simp
qed

definition query_decommitment_transcript
  where
    "query_decommitment_transcript idx f_merkle \<equiv>
      List.concat (map
        (\<lambda>i. p.f_eval ! i #
          get_authentication_path (length p.f_eval) i f_merkle)
        (p.powers_scaled idx))"

lemma decommit_on_query_mmap_transcript:
  assumes outcome:
    "Some (qouts, t) \<in>
      set_pmf ((mmap (p.decommit_on_query idx f_merkle)) s)"
  shows
    "PTranscript t =
      rev (query_decommitment_transcript idx f_merkle) @ PTranscript s"
proof -
  have aux:
    "\<And>qs qouts t s. Some (qouts, t) \<in>
        set_pmf ((mmap
            (map
              (\<lambda>i. do {
                p.send (p.f_eval ! i);
                mfold2 p.send (get_authentication_path (length p.f_eval) i f_merkle)
              })
              qs)) s) \<Longrightarrow>
      PTranscript t =
        rev (List.concat (map
          (\<lambda>i. p.f_eval ! i #
            get_authentication_path (length p.f_eval) i f_merkle)
          qs)) @ PTranscript s"
  proof -
    fix qs qouts t s
    assume outcome_qs:
      "Some (qouts, t) \<in>
        set_pmf ((mmap
            (map
              (\<lambda>i. do {
                p.send (p.f_eval ! i);
                mfold2 p.send (get_authentication_path (length p.f_eval) i f_merkle)
              })
              qs)) s)"
    then show
      "PTranscript t =
        rev (List.concat (map
          (\<lambda>i. p.f_eval ! i #
            get_authentication_path (length p.f_eval) i f_merkle)
          qs)) @ PTranscript s"
    proof (induction qs arbitrary: qouts t s)
    case Nil
    then show ?case by simp
  next
    case (Cons i qs)
    from Cons.prems obtain u0 u qouts' where
      send_leaf:
        "Some ((), u0) \<in> set_pmf ((p.send (p.f_eval ! i)) s)"
      and send_path:
        "Some ((), u) \<in>
          set_pmf ((mfold2 p.send (get_authentication_path (length p.f_eval) i f_merkle))
            u0)"
      and tail:
        "Some (qouts', t) \<in>
          set_pmf ((mmap
              (map
                (\<lambda>i. do {
                  p.send (p.f_eval ! i);
                  mfold2 p.send (get_authentication_path (length p.f_eval) i f_merkle)
                })
                qs)) u)"
      by (auto elim!: set_pmf_bindE)
    have head_tr:
      "PTranscript u =
        rev (p.f_eval ! i #
          get_authentication_path (length p.f_eval) i f_merkle) @ PTranscript s"
    proof -
      have tr_u0: "PTranscript u0 = p.f_eval ! i # PTranscript s"
        using p.send_outcome[OF send_leaf] by simp
      have tr_u:
        "PTranscript u =
          rev (get_authentication_path (length p.f_eval) i f_merkle) @ PTranscript u0"
        using p.mfold2_send_outcome[OF send_path] by simp
      show ?thesis
        using tr_u0 tr_u by simp
    qed
    have tail_tr:
      "PTranscript t =
        rev (List.concat (map
          (\<lambda>i. p.f_eval ! i #
            get_authentication_path (length p.f_eval) i f_merkle)
          qs)) @ PTranscript u"
      using Cons.IH[OF tail] .
    show ?case
      using head_tr tail_tr by simp
    qed
  qed
  show ?thesis
    using aux[OF outcome[unfolded p.decommit_on_query_def]]
    unfolding query_decommitment_transcript_def .
qed

lemma decommit_on_query_mmap_state:
  assumes outcome:
    "Some (qouts, t) \<in>
      set_pmf ((mmap (p.decommit_on_query idx f_merkle)) s)"
  shows "PState t = foldl concat (PState s) (query_decommitment_transcript idx f_merkle)"
proof -
  have aux:
    "\<And>qs qouts t s. Some (qouts, t) \<in>
        set_pmf ((mmap
            (map
              (\<lambda>i. do {
                p.send (p.f_eval ! i);
                mfold2 p.send (get_authentication_path (length p.f_eval) i f_merkle)
              })
              qs)) s) \<Longrightarrow>
      PState t =
        foldl concat (PState s)
          (List.concat (map
            (\<lambda>i. p.f_eval ! i #
              get_authentication_path (length p.f_eval) i f_merkle)
            qs))"
  proof -
    fix qs qouts t s
    assume outcome_qs:
      "Some (qouts, t) \<in>
        set_pmf ((mmap
            (map
              (\<lambda>i. do {
                p.send (p.f_eval ! i);
                mfold2 p.send (get_authentication_path (length p.f_eval) i f_merkle)
              })
              qs)) s)"
    then show
      "PState t =
        foldl concat (PState s)
          (List.concat (map
            (\<lambda>i. p.f_eval ! i #
              get_authentication_path (length p.f_eval) i f_merkle)
            qs))"
    proof (induction qs arbitrary: qouts t s)
      case Nil
      then show ?case by simp
    next
      case (Cons i qs)
      from Cons.prems obtain u0 u qouts' where
        send_leaf:
          "Some ((), u0) \<in> set_pmf ((p.send (p.f_eval ! i)) s)"
        and send_path:
          "Some ((), u) \<in>
            set_pmf ((mfold2 p.send (get_authentication_path (length p.f_eval) i f_merkle))
              u0)"
        and tail:
          "Some (qouts', t) \<in>
            set_pmf ((mmap
                (map
                  (\<lambda>i. do {
                    p.send (p.f_eval ! i);
                    mfold2 p.send (get_authentication_path (length p.f_eval) i f_merkle)
                  })
                  qs)) u)"
        by (auto elim!: set_pmf_bindE)
      have head_state:
        "PState u =
          foldl concat (PState s)
            (p.f_eval ! i # get_authentication_path (length p.f_eval) i f_merkle)"
      proof -
        have st_u0: "PState u0 = concat (PState s) (p.f_eval ! i)"
          using p.send_outcome[OF send_leaf] by simp
        show ?thesis
          using p.mfold2_send_outcome[OF send_path] st_u0 by simp
      qed
      have tail_state:
        "PState t =
          foldl concat (PState u)
            (List.concat (map
              (\<lambda>i. p.f_eval ! i #
                get_authentication_path (length p.f_eval) i f_merkle)
              qs))"
        using Cons.IH[OF tail] .
      show ?case
        using head_state tail_state by simp
    qed
  qed
  show ?thesis
    using aux[OF outcome[unfolded p.decommit_on_query_def]]
    unfolding query_decommitment_transcript_def .
qed

lemma honest_query_decommitment_list_no_failure:
  assumes created: "p.created_tree p.f_eval f_merkle s0"
    and len_pow: "length p.f_eval = 2 ^ n"
    and ext: "s0 \<le> s"
    and paths:
      "\<And>i. i \<in> set (p.powers_scaled (p.index x)) \<Longrightarrow>
        length (get_authentication_path (length p.f_eval) i f_merkle) =
          floor_log (length p.f_eval)"
    and root: "fr = value f_merkle"
  shows
    "None \<notin> set_pmf (((mmap (v.check_decommit_on_query fr (p.index x)))
      (s\<lparr>
        PTranscript :=
          query_decommitment_transcript (p.index x) f_merkle @ rest
      \<rparr>)))"
proof -
  have check_eq:
    "v.check_decommit_on_query fr (p.index x) =
      map
        (\<lambda>i. do {
          qh \<leftarrow> p.read;
          let len = scale * clength;
          qh_path \<leftarrow> ntimes p.read (floor_log len);
          ap \<leftarrow> p.check_authentication_path len i qh qh_path;
          assert (ap = fr);
          return qh
        })
        (p.powers_scaled (p.index x))"
    unfolding v.check_decommit_on_query_def p.powers_scaled_def by simp
  define qs where "qs = p.powers_scaled (p.index x)"
  have list_nf:
    "\<And>qs rest s.
      set qs \<subseteq> set (p.powers_scaled (p.index x)) \<Longrightarrow>
      s0 \<le> s \<Longrightarrow>
      None \<notin> set_pmf (((mmap
          (map
            (\<lambda>i. do {
              qh \<leftarrow> p.read;
              let len = scale * clength;
              qh_path \<leftarrow> ntimes p.read (floor_log len);
              ap \<leftarrow> p.check_authentication_path len i qh qh_path;
              assert (ap = fr);
              return qh
            })
            qs))
        (s\<lparr>
          PTranscript :=
            List.concat (map
              (\<lambda>i. p.f_eval ! i #
                get_authentication_path (length p.f_eval) i f_merkle)
              qs) @ rest
        \<rparr>)))"
  proof -
    fix qs rest s
    assume qs_subset: "set qs \<subseteq> set (p.powers_scaled (p.index x))"
      and s0_s: "s0 \<le> s"
    then show
      "None \<notin> set_pmf (((mmap
          (map
            (\<lambda>i. do {
              qh \<leftarrow> p.read;
              let len = scale * clength;
              qh_path \<leftarrow> ntimes p.read (floor_log len);
              ap \<leftarrow> p.check_authentication_path len i qh qh_path;
              assert (ap = fr);
              return qh
            })
            qs))
        (s\<lparr>
          PTranscript :=
            List.concat (map
              (\<lambda>i. p.f_eval ! i #
                get_authentication_path (length p.f_eval) i f_merkle)
              qs) @ rest
        \<rparr>)))"
    proof (induction qs arbitrary: rest s)
      case Nil
      then show ?case by simp
    next
      case (Cons i qs)
    have i_in: "i \<in> set (p.powers_scaled (p.index x))"
      using Cons.prems(1) by simp
    let ?path = "get_authentication_path (length p.f_eval) i f_merkle"
    let ?msg = "p.f_eval ! i # ?path"
    let ?tail =
      "List.concat (map
        (\<lambda>i. p.f_eval ! i #
          get_authentication_path (length p.f_eval) i f_merkle)
        qs) @ rest"
    have i_bound: "i < length p.f_eval"
      using i_in unfolding f_eval_length
      by (rule powers_scaled_index_bound)
    have path_len:
      "length ?path = floor_log (length p.f_eval)"
      using paths[OF i_in] .
    have step_nf:
      "None \<notin> set_pmf (((do {
          qh \<leftarrow> p.read;
          let len = scale * clength;
          qh_path \<leftarrow> ntimes p.read (floor_log len);
          ap \<leftarrow> p.check_authentication_path len i qh qh_path;
          assert (ap = fr);
          return qh
        })
        (s\<lparr>PTranscript := ?msg @ ?tail\<rparr>)))"
      using p.honest_query_decommitment_no_failure[
        OF created len_pow i_bound refl Cons.prems(2) path_len root,
        of ?tail]
      unfolding f_eval_length by (simp add: mult.commute Let_def)
    let ?step =
      "do {
        qh \<leftarrow> p.read;
        let len = scale * clength;
        qh_path \<leftarrow> ntimes p.read (floor_log len);
        ap \<leftarrow> p.check_authentication_path len i qh qh_path;
        assert (ap = fr);
        return qh
      }"
    let ?tail_m =
      "mmap
        (map
          (\<lambda>i. do {
            qh \<leftarrow> p.read;
            let len = scale * clength;
            qh_path \<leftarrow> ntimes p.read (floor_log len);
            ap \<leftarrow> p.check_authentication_path len i qh qh_path;
            assert (ap = fr);
            return qh
          })
          qs)"
    have case_eq:
      "?case =
        (None \<notin> set_pmf (((?step \<bind> (\<lambda>qh. ?tail_m \<bind> (\<lambda>qhs. return (qh # qhs))))
          (s\<lparr>PTranscript := ?msg @ ?tail\<rparr>))))"
      by (simp add: Let_def)
    show ?case
      unfolding case_eq
    proof (rule no_failure_bindI, rule step_nf)
      fix qh t
      assume step:
        "Some (qh, t) \<in> set_pmf ((do {
            qh \<leftarrow> p.read;
            let len = scale * clength;
            qh_path \<leftarrow> ntimes p.read (floor_log len);
            ap \<leftarrow> p.check_authentication_path len i qh qh_path;
            assert (ap = fr);
            return qh
          })
          (s\<lparr>PTranscript := ?msg @ ?tail\<rparr>))"
      have head_state: "s0 \<le> t \<and> PTranscript t = ?tail"
      proof -
        from step obtain r u path u' ap u'' u''' where
          read_leaf:
            "Some (r, u) \<in> set_pmf (p.read (s\<lparr>PTranscript := ?msg @ ?tail\<rparr>))"
          and read_path:
            "Some (path, u') \<in>
              set_pmf ((ntimes p.read (floor_log (scale * clength))) u)"
          and check:
            "Some (ap, u'') \<in>
              set_pmf ((p.check_authentication_path (scale * clength) i r path) u')"
          and assert_ok:
            "Some ((), u''') \<in> set_pmf ((assert (ap = fr)) u'')"
          and ret:
            "Some (qh, t) \<in> set_pmf ((return r) u''')"
          by (auto simp: Let_def elim!: set_pmf_bindE)
        have read_start_eq:
          "s\<lparr>PTranscript := ?msg @ ?tail\<rparr> =
            s\<lparr>PTranscript := p.f_eval ! i # (?path @ ?tail)\<rparr>"
          by simp
        have read_leaf_replay:
          "r = p.f_eval ! i \<and>
           u = s\<lparr>
             PState := concat (PState s) (p.f_eval ! i),
             PTranscript := ?path @ ?tail\<rparr>"
          using p.read_cons_outcome[OF read_leaf[unfolded read_start_eq]] by simp
        have r_eq: "r = p.f_eval ! i"
          using read_leaf_replay by simp
        have read_leaf_res:
          "u = s\<lparr>
            PState := concat (PState s) (p.f_eval ! i),
            PTranscript := ?path @ ?tail\<rparr>"
          using read_leaf_replay by simp
        have u_base:
          "u =
            (s\<lparr>PState := concat (PState s) (p.f_eval ! i)\<rparr>)
              \<lparr>PTranscript := ?path @ ?tail\<rparr>"
          using read_leaf_res by simp
        have scale_len: "scale * clength = length p.f_eval"
          using f_eval_length by (simp add: mult.commute)
        have path_replay:
          "path = ?path \<and>
           u' =
             (s\<lparr>PState := concat (PState s) (p.f_eval ! i)\<rparr>)
               \<lparr>
                 PState :=
                   foldl concat
                     (concat (PState s) (p.f_eval ! i))
                     ?path,
                 PTranscript := ?tail
               \<rparr>"
          using p.ntimes_read_prefix_outcome[
            OF read_path[unfolded scale_len path_len[symmetric] u_base]]
          by simp
        have path_eq: "path = ?path"
          using path_replay by simp
        have path_res:
          "u' =
            (s\<lparr>PState := concat (PState s) (p.f_eval ! i)\<rparr>)
              \<lparr>
                PState :=
                  foldl concat
                    (concat (PState s) (p.f_eval ! i))
                    ?path,
                PTranscript := ?tail
              \<rparr>"
          using path_replay by simp
        have s0_u': "s0 \<le> u'"
          using Cons.prems path_res
          unfolding less_eq_hash_ext_def less_eq_fmap_def by simp
        have u'_u'': "u' \<le> u''"
          using p.check_created_tree_outcome[
            OF created len_pow i_bound refl s0_u'
              check[unfolded scale_len r_eq path_eq]]
          unfolding root by simp
        have check_transcript: "PTranscript u'' = PTranscript u'"
          using p.check_authentication_path_preserves_channel(2)[OF check] .
        have assert_state: "u''' = u''"
          using assert_ok unfolding assert_def
          by (cases "ap = fr")
            (auto simp: return_def throw_def)
        have ret_state: "t = u'''"
          using ret by simp
        have u''_t: "u'' \<le> t"
          unfolding assert_state[symmetric] ret_state
          unfolding less_eq_hash_ext_def less_eq_fmap_def by simp
        have t_transcript: "PTranscript t = ?tail"
          using path_res check_transcript assert_state ret_state by simp
        show ?thesis
        proof
          show "s0 \<le> t"
            using s0_u' u'_u'' u''_t
            unfolding less_eq_hash_ext_def less_eq_fmap_def
            by metis
          show "PTranscript t = ?tail"
            using t_transcript .
        qed
      qed
      have s0_t: "s0 \<le> t"
        using head_state by simp
      have t_transcript: "PTranscript t = ?tail"
        using head_state by simp
      have tail_nf_start:
        "None \<notin> set_pmf ((?tail_m (t\<lparr>PTranscript := ?tail\<rparr>)))"
        using Cons.IH[of t rest] Cons.prems(1) s0_t by simp
      have t_update: "t\<lparr>PTranscript := ?tail\<rparr> = t"
        using t_transcript by simp
      have tail_nf: "None \<notin> set_pmf ((?tail_m t))"
        using tail_nf_start unfolding t_update .
      show "None \<notin> set_pmf (((?tail_m \<bind> (\<lambda>qhs. return (qh # qhs))) t))"
        by (rule no_failure_bindI, rule tail_nf) simp
    qed
    qed
  qed
  show ?thesis
    using list_nf[of "p.powers_scaled (p.index x)" s rest] ext
    unfolding query_decommitment_transcript_def check_eq qs_def by simp
qed

lemma honest_query_decommitment_replay_no_failure:
  assumes create_f:
      "Some (f_merkle, s0) \<in>
        set_pmf ((p.create p.f_eval) init_state)"
    and ext: "s0 \<le> s"
    and root: "fr = value f_merkle"
    and transcript:
      "PTranscript s =
        query_decommitment_transcript (p.index x) f_merkle @ rest"
  shows
    "None \<notin> set_pmf (((mmap (v.check_decommit_on_query fr (p.index x))) s))"
proof -
  have created: "p.created_tree p.f_eval f_merkle s0"
    using p.create_outcome[OF create_f] by simp
  from f_eval_length_power obtain n where len_pow: "length p.f_eval = 2 ^ n"
    by blast
  have paths:
    "\<And>i. i \<in> set (p.powers_scaled (p.index x)) \<Longrightarrow>
      length (get_authentication_path (length p.f_eval) i f_merkle) =
        floor_log (length p.f_eval)"
    using query_authentication_path_length[OF create_f] by blast
  have nf:
    "None \<notin> set_pmf (((mmap (v.check_decommit_on_query fr (p.index x)))
      (s\<lparr>
        PTranscript :=
          query_decommitment_transcript (p.index x) f_merkle @ rest
      \<rparr>)))"
    by (rule honest_query_decommitment_list_no_failure[
        OF created len_pow ext paths root])
  have update:
    "s\<lparr>PTranscript :=
      query_decommitment_transcript (p.index x) f_merkle @ rest\<rparr> = s"
    using transcript by simp
  show ?thesis
    using nf unfolding update .
qed

lemma honest_query_decommitment_replay_outcome:
  assumes paths:
    "\<And>i. i \<in> set (p.powers_scaled idx) \<Longrightarrow>
      length (get_authentication_path (length p.f_eval) i f_merkle) =
        floor_log (length p.f_eval)"
    and outcome:
      "Some (fv, t) \<in>
        set_pmf ((mmap (v.check_decommit_on_query fr idx))
          (s\<lparr>PTranscript := query_decommitment_transcript idx f_merkle @ rest\<rparr>))"
	  shows
	    "fv = map (\<lambda>i. p.f_eval ! i) (p.powers_scaled idx) \<and>
	     PTranscript t = rest \<and>
	     PState t = foldl concat (PState s) (query_decommitment_transcript idx f_merkle) \<and>
	     s\<lparr>PTranscript := query_decommitment_transcript idx f_merkle @ rest\<rparr> \<le> t"
proof -
  have check_eq:
    "v.check_decommit_on_query fr idx =
      map
        (\<lambda>i. do {
          qh \<leftarrow> p.read;
          let len = scale * clength;
          qh_path \<leftarrow> ntimes p.read (floor_log len);
          ap \<leftarrow> p.check_authentication_path len i qh qh_path;
          assert (ap = fr);
          return qh
        })
        (p.powers_scaled idx)"
    unfolding v.check_decommit_on_query_def p.powers_scaled_def by simp
  have list_out:
    "\<And>qs fv t s rest.
      set qs \<subseteq> set (p.powers_scaled idx) \<Longrightarrow>
      Some (fv, t) \<in>
        set_pmf ((mmap
            (map
              (\<lambda>i. do {
                qh \<leftarrow> p.read;
                let len = scale * clength;
                qh_path \<leftarrow> ntimes p.read (floor_log len);
                ap \<leftarrow> p.check_authentication_path len i qh qh_path;
                assert (ap = fr);
                return qh
              })
              qs))
          (s\<lparr>
            PTranscript :=
              List.concat (map
                (\<lambda>i. p.f_eval ! i #
                  get_authentication_path (length p.f_eval) i f_merkle)
                qs) @ rest
          \<rparr>)) \<Longrightarrow>
		      fv = map (\<lambda>i. p.f_eval ! i) qs \<and>
		      PTranscript t = rest \<and>
		      PState t =
		        foldl concat (PState s)
		          (List.concat (map
		            (\<lambda>i. p.f_eval ! i #
		              get_authentication_path (length p.f_eval) i f_merkle)
		            qs)) \<and>
		      s\<lparr>
		        PTranscript :=
	          List.concat (map
            (\<lambda>i. p.f_eval ! i #
              get_authentication_path (length p.f_eval) i f_merkle)
            qs) @ rest
      \<rparr> \<le> t"
  proof -
    fix qs fv t s rest
    assume qs_subset: "set qs \<subseteq> set (p.powers_scaled idx)"
      and outcome_qs:
        "Some (fv, t) \<in>
          set_pmf ((mmap
              (map
                (\<lambda>i. do {
                  qh \<leftarrow> p.read;
                  let len = scale * clength;
                  qh_path \<leftarrow> ntimes p.read (floor_log len);
                  ap \<leftarrow> p.check_authentication_path len i qh qh_path;
                  assert (ap = fr);
                  return qh
                })
                qs))
            (s\<lparr>
              PTranscript :=
                List.concat (map
                  (\<lambda>i. p.f_eval ! i #
                    get_authentication_path (length p.f_eval) i f_merkle)
                  qs) @ rest
            \<rparr>))"
    then show
		      "fv = map (\<lambda>i. p.f_eval ! i) qs \<and>
		       PTranscript t = rest \<and>
		       PState t =
		         foldl concat (PState s)
		           (List.concat (map
		             (\<lambda>i. p.f_eval ! i #
		               get_authentication_path (length p.f_eval) i f_merkle)
		             qs)) \<and>
		       s\<lparr>
		         PTranscript :=
	           List.concat (map
             (\<lambda>i. p.f_eval ! i #
               get_authentication_path (length p.f_eval) i f_merkle)
             qs) @ rest
       \<rparr> \<le> t"
    proof (induction qs arbitrary: fv t s rest)
      case Nil
      then show ?case
        unfolding less_eq_hash_ext_def less_eq_fmap_def by simp
    next
      case (Cons i qs)
      let ?path = "get_authentication_path (length p.f_eval) i f_merkle"
      let ?msg = "p.f_eval ! i # ?path"
      let ?tail =
        "List.concat (map
          (\<lambda>i. p.f_eval ! i #
            get_authentication_path (length p.f_eval) i f_merkle)
          qs) @ rest"
      let ?start = "s\<lparr>PTranscript := ?msg @ ?tail\<rparr>"
      let ?step =
        "do {
          qh \<leftarrow> p.read;
          let len = scale * clength;
          qh_path \<leftarrow> ntimes p.read (floor_log len);
          ap \<leftarrow> p.check_authentication_path len i qh qh_path;
          assert (ap = fr);
          return qh
        }"
      let ?tail_m =
        "mmap
          (map
            (\<lambda>i. do {
              qh \<leftarrow> p.read;
              let len = scale * clength;
              qh_path \<leftarrow> ntimes p.read (floor_log len);
              ap \<leftarrow> p.check_authentication_path len i qh qh_path;
              assert (ap = fr);
              return qh
            })
            qs)"
      have cons_out:
        "Some (fv, t) \<in>
          set_pmf ((?step \<bind> (\<lambda>qh. ?tail_m \<bind> (\<lambda>fv_tail. return (qh # fv_tail))))
            ?start)"
        using Cons.prems(2) by simp
      from cons_out obtain qh u where
        head:
          "Some (qh, u) \<in> set_pmf (?step ?start)"
        and tail_bind:
          "Some (fv, t) \<in>
            set_pmf ((?tail_m \<bind> (\<lambda>fv_tail. return (qh # fv_tail))) u)"
      proof -
        show ?thesis
          using cons_out
        proof (rule set_pmf_bindE)
          fix qh u
          assume head:
            "Some (qh, u) \<in> set_pmf (?step ?start)"
            and tail_bind:
              "Some (fv, t) \<in>
                set_pmf ((?tail_m \<bind> (\<lambda>fv_tail. return (qh # fv_tail))) u)"
          show ?thesis
            by (rule that[OF head tail_bind])
        qed
      qed
      from tail_bind obtain fv_tail u_tail where
        tail0:
          "Some (fv_tail, u_tail) \<in> set_pmf (?tail_m u)"
        and ret_tail:
          "Some (fv, t) \<in> set_pmf ((return (qh # fv_tail)) u_tail)"
      proof -
        show ?thesis
          using tail_bind
        proof (rule set_pmf_bindE)
          fix fv_tail u_tail
          assume tail0:
            "Some (fv_tail, u_tail) \<in> set_pmf (?tail_m u)"
            and ret_tail:
              "Some (fv, t) \<in>
                set_pmf ((return (qh # fv_tail)) u_tail)"
          show ?thesis
            by (rule that[OF tail0 ret_tail])
        qed
      qed
      have ret_tail_res: "fv = qh # fv_tail \<and> t = u_tail"
        using ret_tail by simp
      have tail:
        "Some (fv_tail, t) \<in> set_pmf (?tail_m u)"
        using tail0 ret_tail_res by simp
      have fv_eq: "fv = qh # fv_tail"
        using ret_tail_res by simp
      have i_in: "i \<in> set (p.powers_scaled idx)"
        using Cons.prems(1) by simp
      have path_len:
        "length ?path = floor_log (scale * clength)"
        using paths[OF i_in] f_eval_length by (simp add: mult.commute)
      from head obtain qh_path ap s1 s2 s3 s4 where
        read_leaf: "Some (qh, s1) \<in> set_pmf (p.read ?start)"
        and read_path:
          "Some (qh_path, s2) \<in>
            set_pmf ((ntimes p.read (floor_log (scale * clength))) s1)"
        and check:
          "Some (ap, s3) \<in>
            set_pmf ((p.check_authentication_path (scale * clength) i qh qh_path) s2)"
        and assert_ok:
          "Some ((), s4) \<in> set_pmf ((assert (ap = fr)) s3)"
        and ret: "Some (qh, u) \<in> set_pmf ((return qh) s4)"
        by (auto simp: Let_def elim!: set_pmf_bindE)
      have leaf_res:
        "qh = p.f_eval ! i \<and>
         s1 = s\<lparr>
           PState := concat (PState s) (p.f_eval ! i),
           PTranscript := ?path @ ?tail\<rparr>"
      proof -
        have start_eq:
          "?start =
            s\<lparr>PTranscript := p.f_eval ! i # (?path @ ?tail)\<rparr>"
          by simp
        show ?thesis
          using p.read_cons_outcome[OF read_leaf[unfolded start_eq]] by simp
      qed
      let ?s_leaf = "s\<lparr>PState := concat (PState s) (p.f_eval ! i)\<rparr>"
      have s1_eq: "s1 = ?s_leaf\<lparr>PTranscript := ?path @ ?tail\<rparr>"
        using leaf_res by simp
      have path_res:
        "qh_path = ?path \<and>
         s2 = ?s_leaf\<lparr>
           PState := foldl concat (PState ?s_leaf) ?path,
           PTranscript := ?tail\<rparr>"
        using p.ntimes_read_prefix_outcome[
          OF read_path[unfolded path_len[symmetric] s1_eq]]
        by simp
      have s3_tr: "PTranscript s3 = ?tail"
        using p.check_authentication_path_preserves_channel(2)[OF check] path_res
        by simp
	      have s4_tr: "PTranscript s4 = ?tail"
	        using assert_outcomeD(2)[OF assert_ok] s3_tr by simp
		      have u_eq: "u = s4"
		        using ret by simp
		      have u_tr: "PTranscript u = ?tail"
		        using s4_tr u_eq by simp
	      have u_state:
	        "PState u = foldl concat (PState s) ?msg"
	      proof -
	        have s3_state: "PState s3 = PState s2"
	          using p.check_authentication_path_preserves_channel(1)[OF check] .
	        have s4_state: "PState s4 = PState s3"
	          using assert_outcomeD(2)[OF assert_ok] by simp
	        show ?thesis
	          using leaf_res path_res s3_state s4_state u_eq by simp
	      qed
      have start_u: "?start \<le> u"
      proof -
        have "?start \<le> s1"
          using read_leaf by (rule read_hash_extends)
        moreover have "s1 \<le> s2"
          using read_path by (rule ntimes_read_hash_extends)
        moreover have "s2 \<le> s3"
          using check by (rule check_authentication_path_hash_extends)
        moreover have "s3 \<le> s4"
          using assert_ok by (rule assert_hash_extends)
        moreover have "s4 \<le> u"
          using u_eq p.hash_ext_refl by simp
        ultimately show ?thesis
          by (meson p.hash_ext_trans)
      qed
      have u_update: "u\<lparr>PTranscript := ?tail\<rparr> = u"
        using u_tr by simp
      have tail_start:
        "Some (fv_tail, t) \<in>
          set_pmf (?tail_m (u\<lparr>PTranscript := ?tail\<rparr>))"
        using tail unfolding u_update .
		      have tail_out:
		        "fv_tail = map (\<lambda>i. p.f_eval ! i) qs \<and>
		         PTranscript t = rest \<and>
		         PState t =
		           foldl concat (PState u)
		             (List.concat (map
		               (\<lambda>i. p.f_eval ! i #
		                 get_authentication_path (length p.f_eval) i f_merkle)
		               qs)) \<and>
		         u\<lparr>PTranscript := ?tail\<rparr> \<le> t"
      proof (rule Cons.IH)
        show "set qs \<subseteq> set (p.powers_scaled idx)"
          using Cons.prems(1) by simp
        show "Some (fv_tail, t) \<in> set_pmf (?tail_m
          (u\<lparr>PTranscript := ?tail\<rparr>))"
          using tail_start .
      qed
	      have start_t: "?start \<le> t"
	        using start_u tail_out unfolding u_update by (meson p.hash_ext_trans)
		      show ?case
		        using fv_eq leaf_res tail_out start_t u_state by simp
    qed
  qed
  have outcome':
    "Some (fv, t) \<in>
      set_pmf ((mmap
          (map
            (\<lambda>i. do {
              qh \<leftarrow> p.read;
              let len = scale * clength;
              qh_path \<leftarrow> ntimes p.read (floor_log len);
              ap \<leftarrow> p.check_authentication_path len i qh qh_path;
              assert (ap = fr);
              return qh
            })
            (p.powers_scaled idx)))
        (s\<lparr>
          PTranscript :=
            List.concat (map
              (\<lambda>i. p.f_eval ! i #
                get_authentication_path (length p.f_eval) i f_merkle)
              (p.powers_scaled idx)) @ rest
        \<rparr>))"
    using outcome
    unfolding check_eq query_decommitment_transcript_def by simp
	  have result:
		    "fv = map (\<lambda>i. p.f_eval ! i) (p.powers_scaled idx) \<and>
		     PTranscript t = rest \<and>
		     PState t =
		       foldl concat (PState s)
		         (List.concat (map
		           (\<lambda>i. p.f_eval ! i #
		             get_authentication_path (length p.f_eval) i f_merkle)
		           (p.powers_scaled idx))) \<and>
		     s\<lparr>
	       PTranscript :=
	         List.concat (map
           (\<lambda>i. p.f_eval ! i #
             get_authentication_path (length p.f_eval) i f_merkle)
           (p.powers_scaled idx)) @ rest
     \<rparr> \<le> t"
    by (rule list_out[OF _ outcome']) simp
	  show ?thesis
	    using result unfolding query_decommitment_transcript_def by simp
	qed

lemma check_decommit_on_query_step_preserves_query_counter:
  assumes step_in: "m \<in> set (v.check_decommit_on_query fr idx)"
    and outcome: "Some (x, t) \<in> set_pmf (m s)"
  shows "PQueryCounter t = PQueryCounter s"
proof -
  from step_in obtain i where
    m_eq:
      "m = do {
        qh \<leftarrow> p.read;
        let len = scale * clength;
        qh_path \<leftarrow> ntimes p.read (floor_log len);
        ap \<leftarrow> p.check_authentication_path len i qh qh_path;
        assert (ap = fr);
        return qh
      }"
    unfolding v.check_decommit_on_query_def p.powers_scaled_def by auto
  from outcome[unfolded m_eq] obtain qh s1 qh_path s2 ap s3 s4 where
    read_qh: "Some (qh, s1) \<in> set_pmf (p.read s)"
    and read_path:
      "Some (qh_path, s2) \<in>
        set_pmf ((ntimes p.read (floor_log (scale * clength))) s1)"
    and check:
      "Some (ap, s3) \<in>
        set_pmf ((p.check_authentication_path (scale * clength) i qh qh_path) s2)"
    and assert_ok: "Some ((), s4) \<in> set_pmf ((assert (ap = fr)) s3)"
    and ret: "Some (x, t) \<in> set_pmf ((return qh) s4)"
    by (auto simp: Let_def elim!: set_pmf_bindE)
  have q_s1: "PQueryCounter s1 = PQueryCounter s"
    using read_preserves_counters[OF read_qh] by simp
  have q_s2: "PQueryCounter s2 = PQueryCounter s1"
    by (rule ntimes_read_preserves_query_counter[OF read_path])
  have q_s3: "PQueryCounter s3 = PQueryCounter s2"
    using p.check_authentication_path_preserves_channel(6)[OF check] .
  have s4_eq: "s4 = s3"
    using assert_outcomeD(2)[OF assert_ok] .
  have t_eq: "t = s4"
    using ret by simp
  show ?thesis
    using q_s1 q_s2 q_s3 unfolding s4_eq t_eq by simp
qed

end

end
