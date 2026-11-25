(*  Title:      FS_Native_Execution.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory FS_Native_Execution
imports "Stark.FS_Program" "Stark.SPMF_Cached_Oracle" "Oracle_Accounting.Oracle_Replay" "Evidence_Probability.Supported_State_Iteration"
begin
hide_type (open) Monomorphic_Monad.prob
hide_const (open) result results Resumption.result Monomorphic_Monad.result prefix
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

setup \<open>Sign.root_path #> Sign.add_path "FS_Cached_Execution"\<close>

primrec fs_count_gpv ::
  "('f,'a) fs_program \<Rightarrow> ('a\<times>nat,'f protocol_hash_input,'f) gpv"
where
  "fs_count_gpv (FS_Return x) = Done (x,0)"
| "fs_count_gpv FS_Fail = Fail"
| "fs_count_gpv (FS_Query key k) =
    Pause key (\<lambda>y. map_gpv (\<lambda>(x,n). (x,Suc n)) id (fs_count_gpv (k y)))"
| "fs_count_gpv (FS_Sample d k) =
    bind_gpv (lift_spmf (spmf_of_pmf d)) (\<lambda>i. fs_count_gpv (k i))"

definition fs_gpv where "fs_gpv P = map_gpv fst id (fs_count_gpv P)"

lemma fs_count_gpv_interaction_bound:
  assumes "fs_query_bound q P"
  shows "interaction_bounded_by' (\<lambda>_. True) (fs_count_gpv P) q"
  using assms by (induction rule: fs_query_bound.induct)
    (auto simp: eSuc_enat[symmetric] intro: interaction_bounded_by_map_gpv_id)

lemma fs_gpv_interaction_bound:
  assumes "fs_query_bound q P"
  shows "interaction_bounded_by' (\<lambda>_. True) (fs_gpv P) q"
  unfolding fs_gpv_def
  by (rule interaction_bounded_by_map_gpv_id[OF fs_count_gpv_interaction_bound[OF assms]])

setup \<open>Sign.root_path #> Sign.add_path "FS_Adversary_Model"\<close>
context soundness
begin

definition fs_count_run ::
  "('f,'a) fs_program \<Rightarrow> ('a\<times>nat,'f protocol_channel) state_monad"
where
  "fs_count_run P = exec_gpv fs_native_oracle (fs_count_gpv P)"

definition fs_run ::
  "('f,'a) fs_program \<Rightarrow> ('a,'f protocol_channel) state_monad"
where
  "fs_run P = exec_gpv fs_native_oracle (fs_gpv P)"

lemma fs_count_run_simps [simp]:
  "fs_count_run (FS_Return x) = Prob_Monad.return (x,0)"
  "fs_count_run FS_Fail = Prob_Monad.throw"
  "fs_count_run (FS_Query key k) =
    hash key \<bind> (\<lambda>y. fs_count_run (k y) \<bind> (\<lambda>(x,n). Prob_Monad.return (x,Suc n)))"
  "fs_count_run (FS_Sample d sample_cont) =
    Prob_Monad.lift (\<lambda>_. d) \<bind> (\<lambda>i. fs_count_run (sample_cont i))"
  by (all \<open>rule ext\<close>)
     (simp_all add: fs_count_run_def exec_gpv_map_gpv_id exec_gpv_bind_lift_spmf
       fs_native_oracle_eq_hash Prob_Monad.return_def Prob_Monad.throw_def
       Prob_Monad.sm_bind_def Prob_Monad.lift_def
       map_spmf_conv_bind_spmf
       bind_spmf_def spmf_of_pmf_def bind_assoc_pmf bind_map_pmf bind_return_pmf
       split_def apfst_def map_prod_def)

lemma fs_count_run_erases:
  "fs_count_run P \<bind> (\<lambda>(x,n). Prob_Monad.return x) = fs_run P"
  by (rule ext)
     (simp add: fs_count_run_def fs_run_def fs_gpv_def exec_gpv_map_gpv_id
       Prob_Monad.sm_bind_def Prob_Monad.return_def map_spmf_conv_bind_spmf
       split_def apfst_def map_prod_def)

lemma fs_run_simps [simp]:
  "fs_run (FS_Return x) = Prob_Monad.return x"
  "fs_run FS_Fail = Prob_Monad.throw"
  "fs_run (FS_Query key k) = hash key \<bind> (\<lambda>y. fs_run (k y))"
  "fs_run (FS_Sample d sample_cont) = Prob_Monad.lift (\<lambda>_. d) \<bind> (\<lambda>i. fs_run (sample_cont i))"
  unfolding fs_count_run_erases[symmetric]
  by (simp_all add: sm_bind_assoc split_def)

local_setup \<open>
  Local_Theory.note ((Binding.qualify true "fs_count_run" (Binding.name "simps"), []),
    @{thms fs_count_run_simps}) #> snd #>
  (Local_Theory.note ((Binding.qualify true "fs_run" (Binding.name "simps"), []),
    @{thms fs_run_simps}) #> snd)
\<close>

end

setup \<open>Sign.root_path #> Sign.add_path "FS_Cached_Execution"\<close>
context soundness
begin
lemma fs_native_gpv_replay:
  assumes "fixed_oracle_gpv program"
    "(x,t)\<in>set_spmf (exec_gpv fs_native_oracle program s)" "t\<le>u"
  shows "exec_gpv fs_native_oracle program u=return_spmf (x,u)"
  by (rule fixed_oracle_gpv_replay[OF assms(1) hash_ext_refl hash_ext_trans
    fs_native_oracle_outcome(1) fs_native_oracle_replay assms(2,3)])
end
end
