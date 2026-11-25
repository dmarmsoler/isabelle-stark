(*  Title:      FS_Square_Optimized.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory FS_Square_Optimized
  imports FS_Cutoff_Optimality FS_Square_192_137 FS_Square_First_Root_Comparison
begin

section \<open>Exact arithmetic certificate for optimal square cutoffs\<close>

lemma cutoff_discrete_power_slope:
  fixes x y h :: real
  assumes "0 \<le> x" "x \<le> y" "0 \<le> h"
  shows "(x+h)^n - x^n \<le> (y+h)^n - y^n"
  using assms
proof (induction n)
  case 0
  then show ?case by simp
next
  case (Suc n)
  have xh: "0 \<le> x+h" using Suc.prems by simp
  have yh: "0 \<le> y+h" using Suc.prems by simp
  have xp: "x^n \<le> y^n" using Suc.prems by (intro power_mono) auto
  have inc: "0 \<le> (x+h)^n-x^n" using Suc.prems
    by (simp add: power_mono)
  have step: "(x+h)*((x+h)^n-x^n) \<le> (y+h)*((y+h)^n-y^n)"
    by (rule mult_mono[OF _ Suc.IH[OF Suc.prems] yh inc])
      (use Suc.prems in auto)
  have "h*x^n \<le> h*y^n" by (rule mult_left_mono[OF xp Suc.prems(3)])
  then show ?case using step by (simp add: algebra_simps)
qed

lemma cutoff_discrete_interval_lower:
  fixes f :: "nat \<Rightarrow> real"
  assumes "\<And>i. i<n \<Longrightarrow> d \<le> f(Suc(a+i))-f(a+i)"
  shows "f a + real n*d \<le> f(a+n)"
  using assms
proof (induction n)
  case 0
  then show ?case by simp
next
  case (Suc n)
  have ih: "f a + real n*d \<le> f(a+n)"
    by (rule Suc.IH) (use Suc.prems in auto)
  have last: "d \<le> f(Suc(a+n))-f(a+n)"
    by (rule Suc.prems) simp
  show ?case using ih last by (simp add: algebra_simps)
qed

lemma cutoff_discrete_interval_upper:
  fixes f :: "nat \<Rightarrow> real"
  assumes "\<And>i. i<n \<Longrightarrow> f(Suc(a+i))-f(a+i) \<le> d"
  shows "f(a+n) \<le> f a + real n*d"
  using assms
proof (induction n)
  case 0
  then show ?case by simp
next
  case (Suc n)
  have ih: "f(a+n) \<le> f a + real n*d"
    by (rule Suc.IH) (use Suc.prems in auto)
  have last: "f(Suc(a+n))-f(a+n) \<le> d"
    by (rule Suc.prems) simp
  show ?case using ih last by (simp add: algebra_simps)
qed

lemma cutoff_discrete_support:
  fixes f :: "nat \<Rightarrow> real"
  assumes slopes: "\<And>i j. i\<le>j \<Longrightarrow>
    f(Suc i)-f i \<le> f(Suc j)-f j"
  shows "f a + (real k-real a)*(f(Suc a)-f a) \<le> f k"
proof (cases "a\<le>k")
  case True
  then obtain n where k: "k=a+n" by (auto simp: le_iff_add)
  have "f a + real n*(f(Suc a)-f a) \<le> f(a+n)"
    by (rule cutoff_discrete_interval_lower, rule slopes) simp
  then show ?thesis by (simp add: k)
next
  case False
  then have "k\<le>a" by arith
  then obtain n where a: "a=k+n" by (auto simp: le_iff_add)
  have "f(k+n) \<le> f k + real n*(f(Suc a)-f a)"
    by (rule cutoff_discrete_interval_upper, rule slopes) (use a in simp)
  then show ?thesis by (simp add: a; linarith)
qed

lemma cutoff_discrete_three_min:
  fixes f :: "nat \<Rightarrow> real"
  assumes slopes: "\<And>i j. i\<le>j \<Longrightarrow> f(Suc i)-f i \<le> f(Suc j)-f j"
    and nonneg: "0 \<le> f(Suc a)-f a"
    and total: "3*a+2 \<le> x+y+z"
  shows "f a+2*f(Suc a) \<le> f x+f y+f z"
proof -
  have sx: "f a+(real x-real a)*(f(Suc a)-f a) \<le> f x"
    by (rule cutoff_discrete_support[where f=f], rule slopes)
  have sy: "f a+(real y-real a)*(f(Suc a)-f a) \<le> f y"
    by (rule cutoff_discrete_support[where f=f], rule slopes)
  have sz: "f a+(real z-real a)*(f(Suc a)-f a) \<le> f z"
    by (rule cutoff_discrete_support[where f=f], rule slopes)
  have cast: "real(3*a+2) \<le> real(x+y+z)" using total by simp
  have sum: "3*real a+2 \<le> real x+real y+real z" using cast by simp
  have product: "2*(f(Suc a)-f a) \<le>
      (real x+real y+real z-3*real a)*(f(Suc a)-f a)"
    by (rule mult_right_mono[OF _ nonneg]) (use sum in linarith)
  show ?thesis using sx sy sz product by (simp add: algebra_simps; linarith)
qed

lemma cutoff_affine_power_slopes:
  fixes u v :: real
  assumes "0\<le>u" "0\<le>v" "i\<le>j"
  shows "(u*real(Suc i)+v)^n-(u*real i+v)^n \<le>
    (u*real(Suc j)+v)^n-(u*real j+v)^n"
proof -
  have nonneg: "0\<le>u*real i+v" using assms by (intro add_nonneg_nonneg mult_nonneg_nonneg) auto
  have le: "u*real i+v \<le> u*real j+v"
    using assms by (intro add_right_mono mult_left_mono) auto
  show ?thesis using cutoff_discrete_power_slope[OF nonneg le assms(1), of n]
    by (simp add: algebra_simps)
qed

lemma cutoff_discrete_power_slope_strict:
  fixes x y h :: real
  assumes "0 \<le> x" "x < y" "0 < h" "1 < n"
  shows "(x+h)^n-x^n < (y+h)^n-y^n"
proof -
  obtain m where n: "n=Suc m" and m: "0<m" using assms(4)
    by (cases n) auto
  have ih: "(x+h)^m-x^m \<le> (y+h)^m-y^m"
    by (rule cutoff_discrete_power_slope) (use assms in auto)
  have inc: "0 \<le> (x+h)^m-x^m" using assms
    by (simp add: power_mono)
  have yh: "0\<le>y+h" using assms by linarith
  have step: "(x+h)*((x+h)^m-x^m) \<le> (y+h)*((y+h)^m-y^m)"
    by (rule mult_mono[OF _ ih yh inc]) (use assms in auto)
  have xp: "x^m<y^m" by (rule power_strict_mono[OF assms(2,1) m])
  have hp: "h*x^m<h*y^m" by (rule mult_strict_left_mono[OF xp assms(3)])
  have ex: "(x+h)^Suc m-x^Suc m = (x+h)*((x+h)^m-x^m)+h*x^m"
    by (simp add: algebra_simps)
  have ey: "(y+h)^Suc m-y^Suc m = (y+h)*((y+h)^m-y^m)+h*y^m"
    by (simp add: algebra_simps)
  show ?thesis unfolding n ex ey using step hp by linarith
qed

lemma cutoff_discrete_support_strict:
  fixes f :: "nat \<Rightarrow> real"
  assumes slopes: "\<And>i j. i\<le>j \<Longrightarrow> f(Suc i)-f i \<le> f(Suc j)-f j"
    and strict: "f(Suc a)-f a < f(a+2)-f(Suc a)"
    and large: "a+2\<le>k"
  shows "f a+(real k-real a)*(f(Suc a)-f a) < f k"
proof -
  obtain n where k: "k=(a+2)+n" using large by (auto simp: le_iff_add)
  have base: "f a+2*(f(Suc a)-f a)<f(a+2)" using strict by (simp add: algebra_simps)
  have tail: "f(a+2)+real n*(f(Suc a)-f a)\<le>f((a+2)+n)"
    by (rule cutoff_discrete_interval_lower, rule slopes) simp
  show ?thesis using base tail by (simp add: k algebra_simps; linarith)
qed

lemma cutoff_discrete_three_strict:
  fixes f :: "nat \<Rightarrow> real"
  assumes slopes: "\<And>i j. i\<le>j \<Longrightarrow> f(Suc i)-f i \<le> f(Suc j)-f j"
    and nonneg: "0\<le>f(Suc a)-f a"
    and strict: "f(Suc a)-f a < f(a+2)-f(Suc a)"
    and total: "3*a+2\<le>x+y+z" and large: "a+2\<le>x"
  shows "f a+2*f(Suc a)<f x+f y+f z"
proof -
  have sx: "f a+(real x-real a)*(f(Suc a)-f a)<f x"
    by (rule cutoff_discrete_support_strict[where f=f and a=a and k=x]; fact)
  have sy: "f a+(real y-real a)*(f(Suc a)-f a)\<le>f y"
    by (rule cutoff_discrete_support[where f=f], rule slopes)
  have sz: "f a+(real z-real a)*(f(Suc a)-f a)\<le>f z"
    by (rule cutoff_discrete_support[where f=f], rule slopes)
  have cast: "real(3*a+2)\<le>real(x+y+z)" using total by simp
  have sum: "3*real a+2\<le>real x+real y+real z" using cast by simp
  have product: "2*(f(Suc a)-f a)\<le>
      (real x+real y+real z-3*real a)*(f(Suc a)-f a)"
    by (rule mult_right_mono[OF _ nonneg]) (use sum in linarith)
  show ?thesis using sx sy sz product by (simp add: algebra_simps; linarith)
qed


lemma cutoff_affine_three_min:
  fixes u v :: real
  assumes "0\<le>u" "0\<le>v" "3*a+2\<le>x+y+z"
  shows "(u*real a+v)^n+2*(u*real(Suc a)+v)^n \<le>
    (u*real x+v)^n+(u*real y+v)^n+(u*real z+v)^n"
proof -
  let ?f="\<lambda>k. (u*real k+v)^n"
  have slopes: "\<And>i j. i\<le>j \<Longrightarrow> ?f(Suc i)-?f i \<le> ?f(Suc j)-?f j"
    by (rule cutoff_affine_power_slopes[OF assms(1,2)])
  have le: "?f a\<le>?f(Suc a)"
    by (rule power_mono) (use assms in \<open>simp_all add: algebra_simps\<close>)
  have nonneg: "0\<le>?f(Suc a)-?f a" using le by simp
  show ?thesis
    by (rule cutoff_discrete_three_min[where f="?f" and a=a and x=x and y=y and z=z]; fact)
qed

lemma cutoff_square_index_total:
  fixes rT rC :: nat
  shows "3*54953+2\<le>(33791+rT+rC)+max(65535-rT)49150+max(65535-rC)49150"
proof -
  have t: "65535\<le>rT+(65535-rT)" by arith
  have c: "65535\<le>rC+(65535-rC)" by arith
  have tm: "65535-rT\<le>max(65535-rT)49150" by simp
  have cm: "65535-rC\<le>max(65535-rC)49150" by simp
  show ?thesis using t c tm cm by arith
qed

lemma cutoff_modulo_affine:
  fixes F k :: nat
  assumes "F mod 65472\<le>k"
  shows "square_modulo_base F k =
    (real(F div 65472)/real F)*real k + real(F mod 65472)/real F"
  using assms by (simp add: square_modulo_base_def
    add_divide_distrib algebra_simps)

lemma cutoff_modulo_square_min:
  assumes rem: "F mod 65472\<le>33791"
  shows "square_modulo_base F 54953^n+2*square_modulo_base F 54954^n \<le>
    square_modulo_base F (33791+rT+rC)^n+
    square_modulo_base F (max(65535-rT)49150)^n+
    square_modulo_base F (max(65535-rC)49150)^n"
proof -
  let ?u="real(F div 65472)/real F"
  let ?v="real(F mod 65472)/real F"
  have u: "0\<le>?u" by (intro divide_nonneg_nonneg) simp_all
  have v: "0\<le>?v" by (intro divide_nonneg_nonneg) simp_all
  have affine: "square_modulo_base F k=?u*real k+?v" if "33791\<le>k" for k
    by (rule cutoff_modulo_affine) (use rem that in arith)
  have eqs:
    "square_modulo_base F 54953=?u*real 54953+?v"
    "square_modulo_base F 54954=?u*real 54954+?v"
    "square_modulo_base F (33791+rT+rC)=?u*real(33791+rT+rC)+?v"
    "square_modulo_base F (max(65535-rT)49150)=?u*real(max(65535-rT)49150)+?v"
    "square_modulo_base F (max(65535-rC)49150)=?u*real(max(65535-rC)49150)+?v"
    by (rule affine, arith)+
  show ?thesis using cutoff_affine_three_min[OF u v
    cutoff_square_index_total[where rT=rT and rC=rC], where n=n]
    by (simp add: eqs)
qed

lemma cutoff_affine_three_strict:
  fixes u v :: real
  assumes u: "0<u" and v: "0\<le>v" and n: "1<n"
    and total: "3*a+2\<le>x+y+z" and large: "a+2\<le>x"
  shows "(u*real a+v)^n+2*(u*real(Suc a)+v)^n <
    (u*real x+v)^n+(u*real y+v)^n+(u*real z+v)^n"
proof -
  let ?f="\<lambda>k. (u*real k+v)^n"
  have un: "0\<le>u" using u by simp
  have slopes: "\<And>i j. i\<le>j \<Longrightarrow> ?f(Suc i)-?f i \<le> ?f(Suc j)-?f j"
    by (rule cutoff_affine_power_slopes[OF un v])
  have le: "?f a\<le>?f(Suc a)"
    by (rule power_mono) (use un v in \<open>simp_all add: algebra_simps\<close>)
  have nonneg: "0\<le>?f(Suc a)-?f a" using le by simp
  have raw: "(u*real a+v+u)^n-(u*real a+v)^n <
      (u*real(Suc a)+v+u)^n-(u*real(Suc a)+v)^n"
    by (rule cutoff_discrete_power_slope_strict)
      (use u v n in \<open>simp_all add: algebra_simps\<close>)
  have strict: "?f(Suc a)-?f a<?f(a+2)-?f(Suc a)"
    using raw by (simp add: algebra_simps)
  show ?thesis
    by (rule cutoff_discrete_three_strict[where f="?f" and a=a and x=x and y=y and z=z]; fact)
qed

lemma cutoff_modulo_square_strict:
  assumes rem: "F mod 65472\<le>33791" and field: "65472\<le>F"
    and n: "1<n" and small: "rT<10581 \<or> rC<10581"
  shows "square_modulo_base F 54953^n+2*square_modulo_base F 54954^n <
    square_modulo_base F (33791+rT+rC)^n+
    square_modulo_base F (max(65535-rT)49150)^n+
    square_modulo_base F (max(65535-rC)49150)^n"
proof -
  let ?u="real(F div 65472)/real F"
  let ?v="real(F mod 65472)/real F"
  let ?t="max(65535-rT)49150"
  let ?c="max(65535-rC)49150"
  let ?s="33791+rT+rC"
  have div: "1\<le>F div 65472" using div_le_mono[OF field, of 65472] by simp
  have fp: "0<F" using field by arith
  have dp: "0<F div 65472" using div by arith
  have u: "0<?u" using fp dp by simp
  have v: "0\<le>?v" by (intro divide_nonneg_nonneg) simp_all
  have affine: "square_modulo_base F k=?u*real k+?v" if "33791\<le>k" for k
    by (rule cutoff_modulo_affine) (use rem that in arith)
  have eqs:
    "square_modulo_base F 54953=?u*real 54953+?v"
    "square_modulo_base F 54954=?u*real 54954+?v"
    "square_modulo_base F ?s=?u*real ?s+?v"
    "square_modulo_base F ?t=?u*real ?t+?v"
    "square_modulo_base F ?c=?u*real ?c+?v"
    by (rule affine, arith)+
  have total: "3*54953+2\<le>?s+?t+?c" by (rule cutoff_square_index_total)
  show ?thesis
  proof (cases "rT<10581")
    case True
    have lt: "54955\<le>65535-rT" using True by arith
    have large: "54953+2\<le>?t" using lt by arith
    have sum: "3*54953+2\<le>?t+?s+?c" using total by arith
    have raw: "(?u*real 54953+?v)^n+2*(?u*real 54954+?v)^n <
        (?u*real ?t+?v)^n+(?u*real ?s+?v)^n+(?u*real ?c+?v)^n"
      using cutoff_affine_three_strict[OF u v n sum large] by simp
    show ?thesis using raw by (simp only: eqs; linarith)
  next
    case False
    have lt: "54955\<le>65535-rC" using small False by arith
    have large: "54953+2\<le>?c" using lt by arith
    have sum: "3*54953+2\<le>?c+?s+?t" using total by arith
    have raw: "(?u*real 54953+?v)^n+2*(?u*real 54954+?v)^n <
        (?u*real ?c+?v)^n+(?u*real ?s+?v)^n+(?u*real ?t+?v)^n"
      using cutoff_affine_three_strict[OF u v n sum large] by simp
    show ?thesis using raw by (simp only: eqs; linarith)
  qed
qed

context soundness
begin

lemma fs_square_cutoff_power_formula:
  assumes schema: "spec=square_workload_spec clength a z"
    and geometry: "clength=1024" "scale=64" "powers=2"
  shows "(ro_mca_weighted_residual_power_sum rT rC n) =
    square_modulo_base size (33791+rT+rC)^n+
    square_modulo_base size (max(65535-rT)49150)^n+
    square_modulo_base size (max(65535-rC)49150)^n"
proof -
  note md=square_workload_reference_metadata[OF schema geometry]
  have ep: "clength*scale=2^16" using geometry by simp
  have base: "trace_composition_padding_query_index_bound=33791"
    by (rule ro_mca_reference_semantic_base[OF geometry(3,2) md(3,1,2)])
  have threshold: "fri_mca_support_threshold 10 fri_mca_quarter_radii=49150"
    by (rule fri_mca_scale64_support_threshold[OF ep md(3)])
  have diff: "65536-Suc r=65535-r" for r by arith
  have logT: "ceil_log(Suc(clength-1))=10"
    using geometry(1) by (simp add: ceil_log_def floor_log_rec)
  have logC: "ceil_log(Suc maxDegree)=10"
    using md(1) by (simp add: ceil_log_def floor_log_rec)
  have trace: "fri_mca_residual_branch_bound rT True=max(65535-rT)49150"
    unfolding fri_mca_residual_branch_bound_def fri_mca_residual_index_bound_def
    apply (simp only: if_True)
    unfolding fri_canonical_domain_at_length logT threshold
    by (simp add: geometry diff)
  have composition: "fri_mca_residual_branch_bound rC False=max(65535-rC)49150"
    unfolding fri_mca_residual_branch_bound_def fri_mca_residual_index_bound_def
    apply (simp only: if_False)
    unfolding fri_canonical_domain_at_length logC threshold
    by (simp add: geometry diff)
  show ?thesis
    by (simp add: ro_mca_weighted_residual_power_sum_def cap_cost_def
      ro_mca_weighted_fri_base_def mca_decoded_semantic_query_index_bound_def
      query_raw_preimage_card_envelope_def base trace composition md(3)
      square_modulo_base_def   add.assoc)
qed

lemma fs_square_cutoff_power_min:
  assumes schema: "spec=square_workload_spec clength a z"
    and geometry: "clength=1024" "scale=64" "powers=2"
    and field: "size=field_cardinality_192"
  shows "ro_mca_weighted_residual_power_sum 10581 10581 n \<le>
    ro_mca_weighted_residual_power_sum rT rC n"
proof -
  have rem: "size mod 65472\<le>33791"
    using field by (simp add: field_cardinality_192_def certificate_prime_192_def)
  note raw=cutoff_modulo_square_min[OF rem, where n=n and rT=rT and rC=rC]
  have cast: "(ro_mca_weighted_residual_power_sum 10581 10581 n) \<le>
      (ro_mca_weighted_residual_power_sum rT rC n)"
    using raw by (simp add: fs_square_cutoff_power_formula[OF schema geometry] algebra_simps)
  show ?thesis using cast by simp
qed

lemma fs_square_cutoff_power_strict:
  assumes schema: "spec=square_workload_spec clength a z"
    and geometry: "clength=1024" "scale=64" "powers=2"
    and field: "size=field_cardinality_192"
    and n: "1<n" and small: "rT<10581 \<or> rC<10581"
  shows "ro_mca_weighted_residual_power_sum 10581 10581 n <
    ro_mca_weighted_residual_power_sum rT rC n"
proof -
  have rem: "size mod 65472\<le>33791"
    using field by (simp add: field_cardinality_192_def certificate_prime_192_def)
  have large: "65472\<le>size"
    using field by (simp add: field_cardinality_192_def certificate_prime_192_def)
  note raw=cutoff_modulo_square_strict[OF rem large n small]
  have cast: "(ro_mca_weighted_residual_power_sum 10581 10581 n) <
      (ro_mca_weighted_residual_power_sum rT rC n)"
    using raw by (simp add: fs_square_cutoff_power_formula[OF schema geometry] algebra_simps)
  show ?thesis using cast by simp
qed

lemma fs_square_cutoff_complete_min:
  assumes schema: "spec=square_workload_spec clength a z"
    and geometry: "clength=1024" "scale=64" "powers=2"
    and field: "size=field_cardinality_192"
  shows "fs_first_root_parameter_error N 10581 10581 Q \<le>
    fs_first_root_parameter_error N rT rC Q"
  by (rule fs_cutoff_error_compare,
    rule fs_square_cutoff_power_min[OF schema geometry field])

lemma fs_square_optimized_error:
  assumes schema: "spec=square_workload_spec clength a z"
    and geometry: "clength=1024" "scale=64" "powers=2"
    and field: "size=field_cardinality_192"
  shows "fs_optimized_parameter_error N Q =
    fs_first_root_parameter_error N 10581 10581 Q"
  by (rule antisym, rule fs_optimized_parameter_error_le,
    unfold fs_optimized_parameter_error_def,
    rule fs_square_cutoff_complete_min[OF schema geometry field])


lemma fs_square_cutoff_power_ties:
  assumes schema: "spec=square_workload_spec clength a z"
    and geometry: "clength=1024" "scale=64" "powers=2"
  shows "ro_mca_weighted_residual_power_sum 10581 10582 n =
      ro_mca_weighted_residual_power_sum 10581 10581 n"
    and "ro_mca_weighted_residual_power_sum 10582 10581 n =
      ro_mca_weighted_residual_power_sum 10581 10581 n"
  by (all \<open>simp only: 
    fs_square_cutoff_power_formula[OF schema geometry]; simp add: algebra_simps\<close>)

lemma fs_square_cutoff_complete_ties:
  assumes schema: "spec=square_workload_spec clength a z"
    and geometry: "clength=1024" "scale=64" "powers=2"
  shows "fs_first_root_parameter_error N 10581 10582 Q =
      fs_first_root_parameter_error N 10581 10581 Q"
    and "fs_first_root_parameter_error N 10582 10581 Q =
      fs_first_root_parameter_error N 10581 10581 Q"
  by (all \<open>rule antisym;
    rule fs_cutoff_error_compare;
    simp only: fs_square_cutoff_power_ties[OF schema geometry]\<close>)

lemma fs_cutoff_replay_collision_lower:
  assumes nonempty: "0<ceil_log clength"
  shows "hash_collision_budget_value 0
      (ro_absorb_checked_staged_security_hash_query_budget_for budgets) \<le>
    ro_mca_weighted_parameter_error N rT rC budgets"
  using nonempty
  by (simp add: ro_mca_weighted_parameter_error_def ro_mca_parameter_error_def
    ro_absorb_checked_staged_conditioned_explicit_parameter_error_def
    ro_absorb_checked_staged_conditioned_explicit_nonempty_parameter_error_def
    ro_mca_nonempty_parameter_error_def ro_mca_weighted_nonempty_parameter_error_def
    ro_mca_weighted_common_error_def
    ro_checked_staged_trace_composition_good_actual_query_error_def
    ro_checked_staged_trace_composition_good_prequery_error_def
    ro_absorb_checked_staged_first_root_prefix_merkle_target_error_def
    ro_absorb_checked_staged_trace_composition_prefix_target_error_def
    ro_absorb_checked_staged_fri_builder_merkle_target_error_def
    ro_checked_staged_conditioned_initial_target_error_def
    ro_checked_staged_conditioned_joint_sampled_error_def
    ro_checked_staged_conditioned_trace_challenge_error_def
    ro_checked_staged_conditioned_composition_challenge_error_def
    ro_checked_staged_conditioned_residual_query_error_def
    ro_checked_staged_conditioned_composition_padding_error_def
    ro_checked_staged_first_root_alpha_pivot_error_def
    ro_checked_staged_first_root_robust_alpha_pivot_error_def
    ro_checked_staged_first_root_prefix_merkle_target_error_def
    ro_checked_staged_trace_composition_prefix_target_error_def
    ro_absorb_checked_staged_local_composition_prefix_target_error_def
    ro_checked_staged_local_query_phase_target_error_def
    ro_mca_rectangle_error_def ro_mca_combined_rectangle_error_def
    ro_mca_challenge_error_def ro_mca_weighted_sampling_error_def
    ro_mca_weighted_residual_power_sum_def cap_cost_def
    ro_mca_weighted_fri_base_def hash_collision_budget_value_def
    hash_relation_budget_value_def Let_def add.assoc split: if_splits)

lemma fs_square_cutoff_fallback_separation:
  assumes schema: "spec=square_workload_spec clength a z"
    and geometry: "clength=1024" "scale=64" "powers=2"
    and repetitions: "rounds=640" and field: "size=field_cardinality_192"
  shows "(1/2^137::real) <
    (ro_mca_weighted_parameter_error 16 rT rC (fs_replay_budgets (2^20)))"
proof -
  have nonempty: "0<ceil_log clength" using geometry by (simp add: ceil_log_def floor_log_rec)
  have envelope: "ro_absorb_checked_staged_security_hash_query_budget_for
      (fs_replay_budgets (2^20))=697511524"
    using square_fs_replay_experiment_envelopes(2)[OF schema geometry, of "2^20"]
      repetitions by simp
  have arithmetic: "(1/2^137::real) <
      real(697511524^2)/real field_cardinality_192"
    by (simp add: field_cardinality_192_def certificate_prime_192_def)
  have cast: "(hash_collision_budget_value 0
      (ro_absorb_checked_staged_security_hash_query_budget_for (fs_replay_budgets (2^20)))) \<le>
      (ro_mca_weighted_parameter_error 16 rT rC (fs_replay_budgets (2^20)))"
    using fs_cutoff_replay_collision_lower[OF nonempty, where N=16 and rT=rT and rC=rC
      and budgets="fs_replay_budgets (2^20)"] by simp
  have collision: "(hash_collision_budget_value 0
      (ro_absorb_checked_staged_security_hash_query_budget_for (fs_replay_budgets (2^20)))) =
      real(697511524^2)/real field_cardinality_192"
    unfolding hash_collision_budget_value_def envelope
    by (simp add: field power2_eq_square )
  have lower: "real(697511524^2)/real field_cardinality_192 \<le>
      (ro_mca_weighted_parameter_error 16 rT rC (fs_replay_budgets (2^20)))"
    using cast by (simp only: collision)
  show ?thesis by (rule less_le_trans[OF arithmetic lower])
qed

lemma fs_square_cutoff_target:
  assumes schema: "spec=square_workload_spec clength a z"
    and geometry: "clength=1024" "scale=64" "powers=2"
    and repetitions: "rounds=640" and field: "size=field_cardinality_192"
  shows "(fs_first_root_nonempty_error 10581 10581 (2^20))\<le>(1/2^137::real)"
  unfolding square_fs_first_root_error_ledger[OF schema geometry repetitions]
  by (simp only: field;
    rule order_trans[OF square_fs_first_root_ledger_le_prefix square_fs_137_prefix_target])

lemma fs_square_cutoff_complete_ledger:
  assumes schema: "spec=square_workload_spec clength a z"
    and geometry: "clength=1024" "scale=64" "powers=2"
    and repetitions: "rounds=640" and field: "size=field_cardinality_192"
  shows "(fs_first_root_parameter_error 16 10581 10581 (2^20)) =
    square_fs_first_root_ledger field_cardinality_192 (2^20)"
proof -
  note sep=fs_square_cutoff_fallback_separation[OF schema geometry repetitions field,
    where rT=10581 and rC=10581]
  note target=fs_square_cutoff_target[OF schema geometry repetitions field]
  have direct: "fs_first_root_nonempty_error 10581 10581 (2^20) \<le>
      ro_mca_weighted_parameter_error 16 10581 10581 (fs_replay_budgets (2^20))"
    using sep target by linarith
  have eq: "fs_first_root_parameter_error 16 10581 10581 (2^20) =
      fs_first_root_nonempty_error 10581 10581 (2^20)"
    unfolding fs_first_root_parameter_error_regime
      [OF square_weighted_regime[OF schema geometry]]
    by (rule min_absorb2[OF direct])
  have "(fs_first_root_parameter_error 16 10581 10581 (2^20)) =
      (fs_first_root_nonempty_error 10581 10581 (2^20))" using eq by simp
  also have "...=square_fs_first_root_ledger size (2^20)"
    by (rule square_fs_first_root_error_ledger[OF schema geometry repetitions])
  also have "...=square_fs_first_root_ledger field_cardinality_192 (2^20)"
    by (simp only: field)
  finally show ?thesis .
qed

lemma fs_square_cutoff_complete_strict:
  assumes schema: "spec=square_workload_spec clength a z"
    and geometry: "clength=1024" "scale=64" "powers=2"
    and repetitions: "rounds=640" and field: "size=field_cardinality_192"
    and small: "rT<10581 \<or> rC<10581"
  shows "fs_first_root_parameter_error 16 10581 10581 (2^20) <
    fs_first_root_parameter_error 16 rT rC (2^20)"
proof -
  note strict=fs_square_cutoff_power_strict[OF schema geometry field _ small, where n=640]
  have direct: "fs_direct_hash_budget (2^20)=1963186"
    by (simp add: fs_direct_hash_budget_def
      square_fs_first_root_budgets[OF schema geometry repetitions])
  have sampling: "fs_first_root_nonempty_error 10581 10581 (2^20) <
      fs_first_root_nonempty_error rT rC (2^20)"
    unfolding fs_first_root_nonempty_error_def fs_accounted_sampling_error_def direct
    using strict by (simp add: repetitions; intro mult_strict_left_mono; simp)
  note sep=fs_square_cutoff_fallback_separation[OF schema geometry repetitions field,
    where rT=rT and rC=rC]
  note target=fs_square_cutoff_target[OF schema geometry repetitions field]
  have old: "fs_first_root_nonempty_error 10581 10581 (2^20) <
      ro_mca_weighted_parameter_error 16 rT rC (fs_replay_budgets (2^20))"
    using sep target by linarith
  have canonical: "fs_first_root_parameter_error 16 10581 10581 (2^20) \<le>
      fs_first_root_nonempty_error 10581 10581 (2^20)"
    by (simp add: fs_first_root_parameter_error_regime
      [OF square_weighted_regime[OF schema geometry]])
  have step: "fs_first_root_nonempty_error 10581 10581 (2^20) <
      fs_first_root_parameter_error 16 rT rC (2^20)"
    using sampling old
    by (simp add: fs_first_root_parameter_error_regime
      [OF square_weighted_regime[OF schema geometry]])
  show ?thesis by (rule le_less_trans[OF canonical step])
qed

lemma fs_square_optimal_cutoffs:
  assumes schema: "spec=square_workload_spec clength a z"
    and geometry: "clength=1024" "scale=64" "powers=2"
    and repetitions: "rounds=640" and field: "size=field_cardinality_192"
  shows "fs_optimal_cutoffs 16 (2^20)=(10581,10581)"
proof -
  let ?p="fs_optimal_cutoffs 16 (2^20)"
  have small: "\<not>(fst ?p<10581 \<or> snd ?p<10581)"
  proof
    assume smaller: "fst ?p<10581 \<or> snd ?p<10581"
    note strict=fs_square_cutoff_complete_strict[OF schema geometry repetitions field smaller]
    note minimal=fs_optimized_parameter_error_le[where N=16 and Q="2^20"
      and rT=10581 and rC=10581]
    show False using strict minimal unfolding fs_optimized_parameter_error_def by simp
  qed
  have minimum: "fs_first_root_parameter_error 16 10581 10581 (2^20) \<le>
      fs_optimized_parameter_error 16 (2^20)"
    unfolding fs_optimized_parameter_error_def
    by (rule fs_square_cutoff_complete_min[OF schema geometry field])
  have lex: "fst ?p<10581 \<or> (fst ?p=10581 \<and> snd ?p\<le>10581)"
    by (rule fs_optimal_cutoffs_lex_least[OF minimum])
  have "fst ?p=10581 \<and> snd ?p=10581" using small lex by arith
  then show ?thesis by (cases ?p) auto
qed

lemma fs_square_optimized_ledger:
  assumes schema: "spec=square_workload_spec clength a z"
    and geometry: "clength=1024" "scale=64" "powers=2"
    and repetitions: "rounds=640" and field: "size=field_cardinality_192"
  shows "(fs_optimized_parameter_error 16 (2^20)) =
    square_fs_first_root_ledger field_cardinality_192 (2^20)"
  unfolding fs_square_optimized_error[OF schema geometry field]
  by (rule fs_square_cutoff_complete_ledger[OF schema geometry repetitions field])


lemma fs_square_optimized_soundness:
  assumes schema: "spec=square_workload_spec clength a z"
    and geometry: "clength=1024" "scale=64" "powers=2"
    and repetitions: "rounds=640" and field: "size=field_cardinality_192"
    and bound: "fs_query_bound (2^20) P" and false_statement: "\<not>exists_valid_trace"
  shows "(fs_acceptance_probability P)\<le>(1/2^137::real)"
proof -
  have source: "(fs_acceptance_probability P)\<le>
      (fs_optimized_parameter_error 16 (2^20))"
    using fs_optimized_soundness[OF bound false_statement, where N=16] by simp
  have ledger: "(fs_optimized_parameter_error 16 (2^20))\<le>(1/2^137::real)"
    unfolding fs_square_optimized_ledger[OF schema geometry repetitions field]
    by (rule order_trans[OF square_fs_first_root_ledger_le_prefix square_fs_137_prefix_target])
  show ?thesis by (rule order_trans[OF source ledger])
qed

end

context fixes a z :: field_192
begin


interpretation square_opt: soundness "(+)" field_generator_192 field_generator_192
    64 1024 2 stark_mod_ring_decode stark_mod_ring_encode field_cardinality_192
    "square_workload_spec 1024 a z" 640 "square_workload_spec2 1024 a z" 0 0 0
  by (rule square_192_soundness) simp

definition square_192_optimized_cutoffs :: "nat\<times>nat" where
  "square_192_optimized_cutoffs = square_opt.fs_optimal_cutoffs 16 (2^20)"

definition square_192_optimized_error :: real where
  "square_192_optimized_error = (square_opt.fs_optimized_parameter_error 16 (2^20))"

lemma square_192_optimized_cutoffs_code [code]:
  "square_192_optimized_cutoffs=(10581,10581)"
  unfolding square_192_optimized_cutoffs_def
  by (rule square_opt.fs_square_optimal_cutoffs) simp_all

lemma square_192_optimized_error_code [code]:
  "square_192_optimized_error=square_fs_first_root_ledger field_cardinality_192 (2^20)"
  unfolding square_192_optimized_error_def
  by (rule square_opt.fs_square_optimized_ledger) simp_all

theorem square_192_fs_optimized_soundness:
  assumes false_statement:
    "\<not>soundness.exists_valid_trace field_generator_192 1024 2 field_cardinality_192
      (square_workload_spec 1024 a z)"
    and bound: "fs_query_bound (2^20) P"
  shows "(soundness.fs_acceptance_probability
    field_generator_192 field_generator_192 64 1024 2 stark_mod_ring_decode
    field_cardinality_192 (square_workload_spec 1024 a z) 640
    (square_workload_spec2 1024 a z) P)\<le>(1/2^137::real)"
proof -
  have concrete_locale: "soundness field_generator_192 field_generator_192 64 1024 2
      stark_mod_ring_decode stark_mod_ring_encode field_cardinality_192
      (square_workload_spec 1024 a z) 640 (square_workload_spec2 1024 a z)"
    by (rule square_192_soundness) simp
  show ?thesis
    by (rule soundness.fs_square_optimized_soundness
      [OF concrete_locale _ _ _ _ _ _ bound false_statement]) simp_all
qed

corollary square_192_fs_optimized_incorrect_endpoint:
  assumes incorrect: "z\<noteq>a^(2^1023)" and bound: "fs_query_bound (2^20) P"
  shows "(soundness.fs_acceptance_probability
    field_generator_192 field_generator_192 64 1024 2 stark_mod_ring_decode
    field_cardinality_192 (square_workload_spec 1024 a z) 640
    (square_workload_spec2 1024 a z) P)\<le>(1/2^137::real)"
proof -
  have false_statement:
    "\<not>soundness.exists_valid_trace field_generator_192 1024 2 field_cardinality_192
      (square_workload_spec 1024 a z)"
    using square_192_semantics(1)[of a z] incorrect by blast
  show ?thesis by (rule square_192_fs_optimized_soundness[OF false_statement bound])
qed

end

code_thms square_192_optimized_cutoffs

value [code] "square_192_optimized_cutoffs (0::field_192) 0"

ML \<open>
  val checked = @{thms soundness.fs_square_cutoff_power_min
    soundness.fs_square_cutoff_power_strict soundness.fs_square_cutoff_complete_min
    soundness.fs_square_cutoff_complete_ties soundness.fs_square_optimal_cutoffs
    soundness.fs_square_optimized_ledger square_192_optimized_cutoffs_code
    square_192_optimized_error_code square_192_fs_optimized_soundness
    square_192_fs_optimized_incorrect_endpoint};
  val _ = if forall (fn th => null(Thm.hyps_of th) andalso null(Thm.tpairs_of th)) checked
    andalso null(Thm_Deps.all_oracles checked) andalso not(Thm_Deps.has_skip_proof checked)
    then () else error "Unexpected square optimization proof dependency";
  val _ = if Thm.nprems_of @{thm square_192_fs_optimized_incorrect_endpoint}=2
    then () else error "Unexpected optimized concrete premises";
\<close>

end
