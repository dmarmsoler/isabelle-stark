(*  Title:      SPMF_Cached_Oracle.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory SPMF_Cached_Oracle
  imports "Stark.Soundness_Core_Events" "Evidence_Probability.Cached_Oracle"
    "Evidence_Probability.Uniform_Oracle_Bounds"
begin

setup \<open>Sign.root_path #> Sign.add_path "Legacy_Cached_Oracle"\<close>

context soundness
begin

definition fs_native_oracle ::
  "('f,'a) protocol_channel_scheme \<Rightarrow> 'f protocol_hash_input \<Rightarrow>
    ('f \<times> ('f,'a) protocol_channel_scheme) spmf" where
  "fs_native_oracle s key =
    map_spmf (\<lambda>(y,c). (y,s\<lparr>HashMap := c\<rparr>))
      (cached_oracle (\<lambda>_. spmf_of_set UNIV) (HashMap s) key)"

lemma fs_native_oracle_eq_hash:
  "fs_native_oracle s key = hash key s"
  unfolding fs_native_oracle_def hash_def apply_hash_def modify_HashMap_def
    Prob_Monad.sm_bind_def Prob_Monad.get_def Prob_Monad.put_def
    Prob_Monad.modify_def Prob_Monad.return_def Prob_Monad.lift_def
    hash_dist_def option_default_dist_def hash_default_def cached_oracle_def
  by (cases "fmlookup (HashMap s) key")
     (simp_all add: map_spmf_conv_bind_spmf cache_update_existing split_def)

lemma fs_native_oracle_cache_projection:
  "map_spmf (\<lambda>(v,t). (v,HashMap t)) (fs_native_oracle s key) =
    cached_oracle (\<lambda>_. spmf_of_set UNIV) (HashMap s) key"
  by (simp add: fs_native_oracle_def spmf.map_comp o_def split_def)

lemma fs_native_oracle_state_relation_budget:
  assumes fibers: "\<And>M key. fmlookup M key = None \<Longrightarrow>
    card {v. fmap_relation_transition R M (fmupd key v M)} \<le> b"
  shows "spmf_state_relation_budget R HashMap (real b / real size)
    (\<lambda>s. fs_native_oracle s key)"
  unfolding size_card
  by (rule spmf_uniform_projected_relation_budget[where U=UNIV and cache=HashMap])
     (use fibers in \<open>auto simp: fs_native_oracle_cache_projection\<close>)

lemma fs_native_oracle_outcome:
  assumes "(y,t) \<in> set_spmf (fs_native_oracle s key)"
  shows "s \<le> t" "fmlookup (HashMap t) key = Some y"
proof -
  obtain c where out: "(y,c) \<in> set_spmf
      (cached_oracle (\<lambda>_. spmf_of_set UNIV) (HashMap s) key)"
    and state: "t = s\<lparr>HashMap := c\<rparr>"
    using assms by (auto simp: fs_native_oracle_def)
  show "s \<le> t"
    using cached_oracle_outcome(2)[OF out]
    unfolding state less_eq_hash_ext_def less_eq_fmap_def cache_extends_def
    by (auto; metis option.exhaust)
  show "fmlookup (HashMap t) key = Some y"
    using cached_oracle_outcome(1)[OF out] by (simp add: state)
qed

lemma fs_native_oracle_replay:
  assumes "(y,t) \<in> set_spmf (fs_native_oracle s key)" "t \<le> u"
  shows "fs_native_oracle u key = return_spmf (y,u)"
  using hash_extension_lookup[OF fs_native_oracle_outcome(2)[OF assms(1)] assms(2)]
  by (simp add: fs_native_oracle_def cached_oracle_cached)

end

hide_const (open) Euclidean_Space.euclidean_space_class.Basis
  Line_Segment.between Path_Connected.path Product_Vector.real_vector.scale
  Elementary_Topology.frontier Finite_Cartesian_Product.rows
  Lazy_Eval.cmp_result.LT Sigma_Algebra.measure Determinants.trace
  Giry_Monad.return Giry_Monad.bind Giry_Monad.join
  Topology_Euclidean_Space.One Measure_Space.additive
  Sigma_Algebra.algebra Sigma_Algebra.algebra_axioms
  Convex.cone BNF_Corec.cong Henstock_Kurzweil_Integration.content
  Countable_Set.countable Euclidean_Space.eucl.dimension
  Abstract_Topology.discrete_topology Finite_Product_Measure.merge
  Kronecker_Approximation_Theorem.part Sigma_Algebra.positive
  Abstract_Topological_Spaces.t0_space T1_Spaces.t1_space
  Finite_Cartesian_Product.transpose

no_notation vector_scalar_mult (infixl "*s" 70)
  and matrix_vector_mult (infixl "*v" 70)
  and vector_matrix_mult (infixl "v*" 70)
  and elt_set_plus (infixl "+o" 70)
  and elt_set_times (infixl "*o" 80)
  and elt_set_eq (infix "=o" 50)

end
