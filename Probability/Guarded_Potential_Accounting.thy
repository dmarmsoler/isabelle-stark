(*  Title:      Guarded_Potential_Accounting.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Guarded_Potential_Accounting
  imports "Evidence_Probability.Cached_Oracle"
begin

text \<open>These bounds use native SPMF integrals. Failure contributes zero to the
success score; positive observations of failure are outside that observation.
No losslessness premise is needed. Cached response projections transport the
potential, while guards may still inspect the full unprojected outcome.\<close>

lemma spmf_success_expectation:
  "nn_integral (measure_pmf p) (case_option 0 f) = nn_integral (measure_spmf p) f"
  apply (simp add: measure_spmf_def nn_integral_distr nn_integral_restrict_space indicator_def o_def)
  apply (rule nn_integral_cong)
  subgoal for x by (cases x) simp_all
  done

lemma spmf_potential_credit:
  assumes step: "nn_integral (measure_spmf p) F \<le> V + c"
  shows "nn_integral (measure_spmf p) (\<lambda>out. F out + of_nat fuel * c) \<le>
    V + of_nat (Suc fuel) * c"
proof -
  have "nn_integral (measure_spmf p) (\<lambda>out. F out + of_nat fuel * c) =
      nn_integral (measure_spmf p) F + nn_integral (measure_spmf p) (\<lambda>_. of_nat fuel * c)"
    by (simp add: nn_integral_add)
  also have "... \<le> (V + c) + of_nat fuel * c"
    by (intro add_mono step measure_spmf.nn_integral_le_const) simp_all
  also have "... = V + of_nat (Suc fuel) * c" by (simp add: algebra_simps)
  finally show ?thesis .
qed

lemma spmf_guarded_cached_potential:
  fixes averaged :: bool
  assumes projection: "map_spmf (\<lambda>out. (response_of out, cache out)) p =
      cached_oracle response M key"
    and average: "fmlookup M key = None \<Longrightarrow> averaged \<Longrightarrow>
      nn_integral (measure_spmf (response key)) (\<lambda>v. F (fmupd key v M)) \<le> F M"
    and update: "\<And>out. out \<in> set_spmf p \<Longrightarrow> fmlookup M key = None \<Longrightarrow> \<not> averaged \<Longrightarrow>
      guard out \<Longrightarrow> F (cache out) \<le> F M"
  shows "nn_integral (measure_spmf p) (\<lambda>out. if guard out then F (cache out) else 0) \<le> F M"
proof (cases "fmlookup M key = None \<and> averaged")
  case True
  have "nn_integral (measure_spmf p) (\<lambda>out. if guard out then F (cache out) else 0) \<le>
      nn_integral (measure_spmf p) (\<lambda>out. F (cache out))"
    by (rule nn_integral_mono) simp
  also have "... = nn_integral (measure_spmf (cached_oracle response M key)) (\<lambda>(v,N). F N)"
    unfolding projection[symmetric] by (simp add: o_def split_def)
  also have "... = nn_integral (measure_spmf (response key)) (\<lambda>v. F (fmupd key v M))"
    using True by (simp add: cached_oracle_def o_def)
  also have "... \<le> F M" by (rule average) (use True in auto)
  finally show ?thesis .
next
  case inactive: False
  have point: "(if guard out then F (cache out) else 0) \<le> F M"
    if mem: "out \<in> set_spmf p" for out
  proof (cases "guard out")
    case False then show ?thesis by simp
  next
    case good: True
    have bound: "F (cache out) \<le> F M"
    proof (cases "fmlookup M key = None")
      case True
      show ?thesis by (rule update[OF mem True _ good]) (use inactive True in auto)
    next
      case False
      obtain v where lookup: "fmlookup M key = Some v" using False by auto
      have supported: "(response_of out, cache out) \<in> set_spmf (cached_oracle response M key)"
        unfolding projection[symmetric] using mem by auto
      have "cache out = M" using supported lookup by (simp add: cached_oracle_def)
      then show ?thesis by simp
    qed
    show ?thesis using good bound by simp
  qed
  show ?thesis by (rule measure_spmf.nn_integral_le_const) (use point in auto)
qed

lemma spmf_guarded_score_birth:
  fixes total :: "'e list \<Rightarrow> 's \<Rightarrow> ennreal"
  assumes append: "\<And>e t. total (hist @ [e]) t = total hist t + score e t"
    and previous: "\<And>e t. (e,t) \<in> set_spmf p \<Longrightarrow> alive (hist @ [e]) t \<Longrightarrow> alive hist s"
    and guarded: "\<And>e t. (e,t) \<in> set_spmf p \<Longrightarrow> alive (hist @ [e]) t \<Longrightarrow> guard e t"
    and old_score: "alive hist s \<Longrightarrow> nn_integral (measure_spmf p)
      (\<lambda>(e,t). if guard e t then total hist t else 0) \<le> total hist s"
    and birth: "\<And>e t. (e,t) \<in> set_spmf p \<Longrightarrow> guard e t \<Longrightarrow> score e t \<le> c"
  shows "nn_integral (measure_spmf p)
      (\<lambda>(e,t). if alive (hist @ [e]) t then total (hist @ [e]) t else 0) \<le>
    (if alive hist s then total hist s else 0) + c"
proof (cases "alive hist s")
  case True
  have point: "(if alive (hist @ [e]) t then total (hist @ [e]) t else 0) \<le>
      (if guard e t then total hist t else 0) + c"
    if mem: "(e,t) \<in> set_spmf p" for e t
  proof (cases "alive (hist @ [e]) t")
    case False then show ?thesis by simp
  next
    case post: True
    have good: "guard e t" by (rule guarded[OF mem post])
    have "score e t \<le> c" by (rule birth[OF mem good])
    then show ?thesis by (simp add: post good append)
  qed
  have "nn_integral (measure_spmf p)
      (\<lambda>(e,t). if alive (hist @ [e]) t then total (hist @ [e]) t else 0) \<le>
      nn_integral (measure_spmf p) (\<lambda>(e,t). (if guard e t then total hist t else 0) + c)"
    by (rule nn_integral_mono_AE) (use point in auto)
  also have "... = nn_integral (measure_spmf p)
      (\<lambda>(e,t). if guard e t then total hist t else 0) + nn_integral (measure_spmf p) (\<lambda>_. c)"
    by (simp add: split_def nn_integral_add)
  also have "... \<le> total hist s + c"
    by (intro add_mono old_score[OF True] measure_spmf.nn_integral_le_const) simp_all
  finally show ?thesis by (simp add: True)
next
  case False
  have dead: "\<not> alive (hist @ [e]) t" if "(e,t) \<in> set_spmf p" for e t
    using previous[OF that] False by blast
  have "nn_integral (measure_spmf p)
      (\<lambda>(e,t). if alive (hist @ [e]) t then total (hist @ [e]) t else 0) \<le> 0"
    by (rule measure_spmf.nn_integral_le_const) (use dead in auto)
  then show ?thesis by (simp add: False)
qed

end
