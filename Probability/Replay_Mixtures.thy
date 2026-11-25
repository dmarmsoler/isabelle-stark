(*  Title:      Replay_Mixtures.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Replay_Mixtures
imports "HOL-Probability.Product_PMF" "HOL-Probability.SPMF"
begin
setup \<open>Sign.root_path #> Sign.add_path "FS_Private_Randomness_Normalization"\<close>
fun fs_dist_functions ::
  "'i list \<Rightarrow> ('i \<Rightarrow> 'a pmf) \<Rightarrow> ('i \<Rightarrow> 'a) pmf"
where
  "fs_dist_functions [] d = return_pmf (\<lambda>_. undefined)"
| "fs_dist_functions (x#xs) d =
    bind_pmf (d x) (\<lambda>a. map_pmf (\<lambda>f. f(x:=a)) (fs_dist_functions xs d))"

lemma fs_dist_functions_support:
  assumes "f \<in> set_pmf (fs_dist_functions xs d)" "x \<in> set xs"
  shows "f x \<in> set_pmf (d x)"
  using assms
  by (induction xs arbitrary: f)
    (auto simp: set_bind_pmf set_map_pmf split: if_splits)

lemma fs_dist_functions_Pi_pmf:
 assumes "distinct xs"
 shows "fs_dist_functions xs d = Pi_pmf (set xs) undefined d"
 using assms by (induction xs) (auto simp: Pi_pmf_insert' map_pmf_def)

lemma fs_dist_functions_component:
 assumes "distinct xs" "x\<in>set xs"
 shows "map_pmf (\<lambda>f. f x) (fs_dist_functions xs d) = d x"
 by (simp add: fs_dist_functions_Pi_pmf[OF assms(1)] Pi_pmf_component assms(2))

lemma fs_dist_functions_marginal:
 assumes "distinct xs" "x\<in>set xs"
 shows "nn_integral (measure_pmf (fs_dist_functions xs d)) (\<lambda>f. F (f x)) =
   nn_integral (measure_pmf (d x)) F"
 using arg_cong[OF fs_dist_functions_component[OF assms],
   where f="\<lambda>p. nn_integral (measure_pmf p) F"]
 by simp

definition fs_private_domain :: "'f::finite list" where
  "fs_private_domain = (SOME xs. distinct xs \<and> set xs = UNIV)"

lemma fs_private_domain:
  "distinct (fs_private_domain :: 'f::finite list)"
  "set (fs_private_domain :: 'f::finite list) = UNIV"
  unfolding fs_private_domain_def
  by (metis (mono_tags, lifting) finite_class.finite_UNIV
      finite_distinct_list verit_sko_ex')+

lemma finite_fs_dist_functions:
  assumes "\<And>x. x\<in>set xs \<Longrightarrow> finite(set_pmf(d x))"
  shows "finite(set_pmf(fs_dist_functions xs d))"
  using assms by (induction xs) (auto simp: set_bind_pmf Set.bind_def)

setup \<open>Sign.root_path #> Sign.add_path "Probability_WP_Bounds"\<close>
lemma bind_spmf_bind_pmf:
  "bind_spmf (bind_pmf p f) g=bind_pmf p (\<lambda>x. bind_spmf (f x) g)"
  by (simp add: bind_spmf_def bind_assoc_pmf)

lemma pmf_nn_integral_swap:
  "nn_integral (measure_pmf d) (\<lambda>a. nn_integral (measure_pmf e) (\<lambda>b. F a b)) =
   nn_integral (measure_pmf e) (\<lambda>b. nn_integral (measure_pmf d) (\<lambda>a. F a b))"
proof -
  have "nn_integral (measure_pmf (pair_pmf d e)) (\<lambda>(a,b). F a b) =
      nn_integral (measure_pmf (map_pmf (\<lambda>(b,a). (a,b)) (pair_pmf e d))) (\<lambda>(a,b). F a b)"
    by (simp only: pair_commute_pmf[symmetric])
  then show ?thesis by (simp add: nn_integral_pair_pmf' split_def)
qed

lemma pmf_nn_integral_ext:
  assumes "\<And>F. nn_integral (measure_pmf d) F = nn_integral (measure_pmf e) F"
  shows "d=e"
proof (rule pmf_eqI)
  fix x
  have "ennreal (pmf d x) = ennreal (pmf e x)"
    using assms[of "indicator {x}"] by (simp add: emeasure_pmf_single)
  then show "pmf d x = pmf e x" by simp
qed

setup \<open>Sign.root_path #> Sign.add_path "Replay_Mixtures"\<close>

lemma pmf_component_bind_exchange:
 fixes p :: "('i \<times> 's) spmf"
 assumes component: "\<And>i. i\<in>I \<Longrightarrow> map_pmf (\<lambda>f. f i) D = d i"
   and support: "\<And>i s. (i,s)\<in>set_spmf p \<Longrightarrow> i\<in>I"
 shows "bind_pmf D (\<lambda>f. bind_spmf p (\<lambda>(i,s). K (f i) s)) =
   bind_spmf p (\<lambda>(i,s). bind_pmf (d i) (\<lambda>x. K x s))"
proof -
 have swap: "bind_pmf D (\<lambda>f. bind_spmf p (\<lambda>(i,s). K (f i) s)) =
   bind_spmf p (\<lambda>(i,s). bind_pmf D (\<lambda>f. K (f i) s))"
   using bind_commute_spmf[of "spmf_of_pmf D" p "\<lambda>f (i,s). K (f i) s"]
   by (simp add: split_def)
 show ?thesis unfolding swap
 proof (rule bind_spmf_cong[OF refl])
  fix out assume out: "out\<in>set_spmf p"
  obtain i s where pair: "out=(i,s)" by (cases out) auto
  have marginal: "map_pmf (\<lambda>f. f i) D=d i"
    by (rule component[OF support[OF out[unfolded pair]]])
  have equation: "bind_pmf (map_pmf (\<lambda>f. f i) D) (\<lambda>x. K x s) =
      bind_pmf (d i) (\<lambda>x. K x s)"
    by (rule arg_cong[OF marginal])
  show "(case out of (i,s) \<Rightarrow> bind_pmf D (\<lambda>f. K (f i) s)) =
    (case out of (i,s) \<Rightarrow> bind_pmf (d i) (\<lambda>x. K x s))"
    using equation by (simp add: pair bind_map_pmf o_def)
 qed
qed

lemma spmf_state_extension_bind:
 assumes trans: "\<And>s t u. R s t \<Longrightarrow> R t u \<Longrightarrow> R s u"
   and head: "\<And>u. R t u \<Longrightarrow> m u=n u"
   and extends: "\<And>u x v. (x,v)\<in>set_spmf (n u) \<Longrightarrow> R u v"
   and tail: "\<And>x v. R t v \<Longrightarrow> k x v=l x v"
   and initial: "R t u"
 shows "bind_spmf (m u) (\<lambda>(x,v). k x v) = bind_spmf (n u) (\<lambda>(x,v). l x v)"
 unfolding head[OF initial]
 by (rule bind_spmf_cong[OF refl])
   (use trans[OF initial] extends tail in \<open>auto split: prod.splits\<close>)

lemma spmf_observed_bind_cong:
 assumes tail: "\<And>x t. (x,t)\<in>set_spmf p \<Longrightarrow> map_pmf observe (k x t) = map_pmf observe (l x t)"
 shows "map_pmf observe (bind_spmf p (\<lambda>(x,t). k x t)) =
   map_pmf observe (bind_spmf p (\<lambda>(x,t). l x t))"
 unfolding bind_spmf_def map_bind_pmf
 by (rule bind_pmf_cong[OF refl])
   (use tail in \<open>auto simp: in_set_spmf split: option.splits prod.splits\<close>)

lemma pmf_mixture_observed_follow:
 assumes mixture: "bind_pmf D run=p"
   and kernel: "\<And>T x t. T\<in>set_pmf D \<Longrightarrow> (x,t)\<in>set_spmf (run T) \<Longrightarrow>
     map_pmf observe (k T x t) = map_pmf observe (l x t)"
 shows "map_pmf observe (bind_pmf D (\<lambda>T. bind_spmf (run T) (\<lambda>(x,t). k T x t))) =
   map_pmf observe (bind_spmf p (\<lambda>(x,t). l x t))"
 unfolding mixture[symmetric] Probability_WP_Bounds.bind_spmf_bind_pmf map_bind_pmf
 by (rule bind_pmf_cong[OF refl])
   (rule spmf_observed_bind_cong, rule kernel, assumption+)

end
