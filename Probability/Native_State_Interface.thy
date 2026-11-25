(*  Title:      Native_State_Interface.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Native_State_Interface
imports "HOL-Probability.SPMF" "HOL-Library.Monad_Syntax" "HOL-Library.FSet"
begin

text \<open>Native SPMF state interface. Existing qualified declarations remain stable for protocol and independent clients.\<close>

setup \<open>Sign.root_path #> Sign.add_path "Prob_Monad"\<close>


ML \<open>
structure Native_Probability_Visibility =
struct
  val constants =
    ["Euclidean_Space.euclidean_space_class.Basis", "Line_Segment.between",
     "Path_Connected.path", "Product_Vector.real_vector.scale",
     "Elementary_Topology.frontier", "Finite_Cartesian_Product.rows",
     "Lazy_Eval.cmp_result.LT", "Sigma_Algebra.measure", "Determinants.trace",
     "Giry_Monad.return", "Giry_Monad.bind", "Giry_Monad.join",
     "Topology_Euclidean_Space.One", "Measure_Space.additive",
     "Sigma_Algebra.algebra", "Sigma_Algebra.algebra_axioms", "Convex.cone",
     "BNF_Corec.cong", "Henstock_Kurzweil_Integration.content",
     "Countable_Set.countable", "Euclidean_Space.eucl.dimension",
     "Abstract_Topology.discrete_topology", "Finite_Product_Measure.merge",
     "Kronecker_Approximation_Theorem.part", "Sigma_Algebra.positive",
     "Abstract_Topological_Spaces.t0_space", "T1_Spaces.t1_space",
     "Finite_Cartesian_Product.transpose"];
  fun left symbol prec = Infixl (Input.string symbol,prec,Position.no_range);
  val notations =
    [(Const (@{const_name vector_scalar_mult},dummyT),left "*s" 70),
     (Const (@{const_name matrix_vector_mult},dummyT),left "*v" 70),
     (Const (@{const_name vector_matrix_mult},dummyT),left "v*" 70),
     (Const (@{const_name elt_set_plus},dummyT),left "+o" 70),
     (Const (@{const_name elt_set_times},dummyT),left "*o" 80),
     (Const ("Set_Algebras.elt_set_eq",dummyT),Infix (Input.string "=o",50,Position.no_range))];
  fun restore thy = thy
    |> fold (Sign.hide_const false) constants
    |> Global_Theory.hide_fact false "BNF_Corec.cong_def"
    |> Sign.notation_global false Syntax.mode_default notations;
end
\<close>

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
hide_fact (open) BNF_Corec.cong_def
no_notation vector_scalar_mult (infixl "*s" 70)
  and matrix_vector_mult (infixl "*v" 70)
  and vector_matrix_mult (infixl "v*" 70)
  and elt_set_plus (infixl "+o" 70)
  and elt_set_times (infixl "*o" 80)
  and elt_set_eq (infix "=o" 50)

type_synonym ('a,'s) state_monad = "'s \<Rightarrow> ('a \<times> 's) spmf"

definition return :: "'a \<Rightarrow> ('a,'s) state_monad"
  where "return x = (\<lambda>s. return_spmf (x,s))"

definition sm_bind :: "('a,'s) state_monad \<Rightarrow> ('a \<Rightarrow> ('b,'s) state_monad) \<Rightarrow> ('b,'s) state_monad"
  where "sm_bind m k = (\<lambda>s. bind_spmf (m s) (\<lambda>(x,t). k x t))"

definition throw :: "('a,'s) state_monad"
  where "throw = (\<lambda>_. return_pmf None)"

definition get :: "('s,'s) state_monad"
  where "get = (\<lambda>s. return_spmf (s,s))"

definition put :: "'s \<Rightarrow> (unit,'s) state_monad"
  where "put t = (\<lambda>_. return_spmf ((),t))"

definition lift :: "('s \<Rightarrow> 'a pmf) \<Rightarrow> ('a,'s) state_monad"
  where "lift d = (\<lambda>s. map_spmf (\<lambda>x. (x,s)) (spmf_of_pmf (d s)))"

definition modify :: "('s \<Rightarrow> 's) \<Rightarrow> (unit,'s) state_monad"
  where "modify f = (\<lambda>s. return_spmf ((),f s))"

definition assert :: "bool \<Rightarrow> (unit,'s) state_monad"
  where "assert b = (if b then return () else throw)"

definition finite_program :: "('a,'s) state_monad \<Rightarrow> bool"
  where "finite_program m \<longleftrightarrow> (\<forall>s. finite (set_spmf (m s)))"

definition wp :: "('a,'s) state_monad \<Rightarrow> (('a\<times>'s) option \<Rightarrow> ennreal) \<Rightarrow> 's \<Rightarrow> ennreal"
  where "wp m Q s = (\<integral>\<^sup>+out. Q out \<partial>measure_pmf (m s))"

definition wp_event :: "('a,'s) state_monad \<Rightarrow> (('a\<times>'s) option \<Rightarrow> bool) \<Rightarrow> 's \<Rightarrow> real"
  where "wp_event m P s = Sigma_Algebra.measure (measure_pmf (m s)) {out. P out}"

definition failure_prob :: "('a,'s) state_monad \<Rightarrow> 's \<Rightarrow> real"
  where "failure_prob m s = pmf (m s) None"

notation sm_bind (infixl ">>=" 60)

adhoc_overloading Monad_Syntax.bind \<rightleftharpoons> Prob_Monad.sm_bind

primrec ntimes :: "('a, 's) state_monad \<Rightarrow> nat \<Rightarrow> ('a list, 's) state_monad"
  where
    "ntimes m 0 = return []"
  | "ntimes m (Suc n) =
      do {
        x \<leftarrow> m;
        xs \<leftarrow> ntimes m n;
        return (x # xs)
      }"

primrec mfold2 :: "('a \<Rightarrow> (unit,'s) state_monad) \<Rightarrow> 'a list \<Rightarrow> (unit, 's) state_monad"
  where
    "mfold2 m [] = return ()"
  | "mfold2 m (x # xs) =
      do {
        m x;
        mfold2 m xs
      }"

primrec mmap :: "('a,'s) state_monad list \<Rightarrow> ('a list, 's) state_monad"
  where
    "mmap [] = return []"
  | "mmap (m # ms) =
      do {
        x \<leftarrow> m;
        xs \<leftarrow> mmap ms;
        return (x # xs)
      }"

text \<open>The two native state iterators agree as whole result/final-state
SPMFs, including missing mass. Budget clients reuse their canonical list rule.\<close>

lemma ntimes_mmap_replicate:
  "ntimes m n = mmap (replicate n m)"
  by (induction n) simp_all

primrec mfold :: "'a \<Rightarrow> ('a \<Rightarrow> ('a,'s) state_monad) list \<Rightarrow> ('a, 's) state_monad"
  where
    "mfold a [] = return a"
  | "mfold a (m # ms) =
      do {
        x \<leftarrow> m a;
        mfold x ms
      }"



lemma sm_bind_return_left [simp]: "sm_bind (return x) k = k x"
  by (simp add: sm_bind_def return_def fun_eq_iff)

lemma sm_bind_return_right [simp]: "sm_bind m return = m"
  by (simp add: sm_bind_def return_def fun_eq_iff split_def)

lemma sm_bind_assoc: "sm_bind (sm_bind m k) h = sm_bind m (\<lambda>x. sm_bind (k x) h)"
  by (simp add: sm_bind_def fun_eq_iff split_def)

lemma sm_bind_throw_left [simp]: "sm_bind throw k = throw"
  by (simp add: sm_bind_def throw_def fun_eq_iff)

lemma wp_return [simp]:
  "wp (return x) Q s = Q (Some (x,s))"
  by (simp add: wp_def return_def)

lemma wp_throw [simp]:
  "wp throw Q s = Q None"
  by (simp add: wp_def throw_def)

lemma wp_bind:
  "wp (sm_bind m k) Q s =
    wp m (\<lambda>out. case out of None \<Rightarrow> Q None
      | Some (x,t) \<Rightarrow> wp (k x) Q t) s"
  unfolding wp_def sm_bind_def bind_spmf_def
  apply (simp only: nn_integral_bind_pmf)
  apply (rule nn_integral_cong)
  by (auto split: option.splits prod.splits)

lemma wp_const [simp]: "wp m (\<lambda>_. c) s = c"
  by (simp add: wp_def)

lemma wp_event_nonneg [simp]: "0 \<le> wp_event m P s"
  by (simp add: wp_event_def)

lemma wp_event_le_one [simp]: "wp_event m P s \<le> 1"
  by (simp add: wp_event_def)

lemma wp_event_expectation:
  "ennreal (wp_event m P s) = wp m (\<lambda>out. if P out then 1 else 0) s"
proof -
  have point: "(\<lambda>out. if P out then (1::ennreal) else 0) = indicator {out. P out}"
    by (auto simp: indicator_def fun_eq_iff)
  show ?thesis unfolding wp_event_def wp_def point
    by (simp add: measure_pmf.emeasure_eq_measure)
qed

lemma wp_event_throw [simp]:
  "wp_event throw P s = (if P None then 1 else 0)"
  by (simp add: wp_event_def throw_def)

lemma failure_prob_as_event:
  "failure_prob m s = wp_event m (\<lambda>out. out = None) s"
  by (simp add: failure_prob_def wp_event_def pmf_def)


named_theorems wpsimps
named_theorems wp

declare wp_return[wpsimps] wp_bind[wpsimps]
  wp_throw[wpsimps]

lemma wp_get [wpsimps]: "wp get Q s = Q (Some (s,s))"
  by (simp add: wp_def get_def)

lemma wp_put [wpsimps]: "wp (put t) Q s = Q (Some ((),t))"
  by (simp add: wp_def put_def)

lemma wp_modify [wpsimps]: "wp (modify f) Q s = Q (Some ((),f s))"
  by (simp add: wp_def modify_def)

lemma wp_lift [wpsimps]:
  "wp (lift d) Q s = (\<integral>\<^sup>+x. Q (Some (x,s)) \<partial>measure_pmf (d s))"
  by (simp add: wp_def lift_def spmf_of_pmf_def)

lemma set_sm_bind:
  "set_spmf (sm_bind m k s) = (\<Union>(x,t)\<in>set_spmf (m s). set_spmf (k x t))"
  by (auto simp: sm_bind_def set_bind_spmf split_def)
     (metis fst_conv snd_conv)

lemma set_pmf_bindE:
  assumes "Some (y,t)\<in>set_pmf (sm_bind m k s)"
  obtains x u where "Some (x,u)\<in>set_pmf (m s)" "Some (y,t)\<in>set_pmf (k x u)"
  using assms by (auto simp: sm_bind_def set_bind_spmf bind_spmf_def set_bind_pmf
    split: option.splits prod.splits)

lemma set_pmf_bindI:
  assumes "Some (x,u)\<in>set_pmf (m s)" "Some (y,t)\<in>set_pmf (k x u)"
  shows "Some (y,t)\<in>set_pmf (sm_bind m k s)"
  using assms by (auto simp: sm_bind_def bind_spmf_def set_bind_pmf
    split: option.splits prod.splits intro!: bexI[where x="Some (x,u)"])

lemma set_pmf_return_iff [simp]:
  "Some (y,t)\<in>set_pmf (return x s) \<longleftrightarrow> y=x \<and> t=s"
  by (simp add: return_def)

lemma set_pmf_get_iff [simp]:
  "Some (y,t)\<in>set_pmf (get s) \<longleftrightarrow> y=s \<and> t=s"
  by (simp add: get_def)

lemma set_pmf_put_iff [simp]:
  "Some (y,t)\<in>set_pmf (put u s) \<longleftrightarrow> y=() \<and> t=u"
  by (simp add: put_def)

lemma set_pmf_lift_iff [simp]:
  "Some (y,t)\<in>set_pmf (lift d s) \<longleftrightarrow> y\<in>set_pmf (d s) \<and> t=s"
  by (auto simp: lift_def spmf_of_pmf_def)

lemma set_pmf_modify_iff [simp]:
  "Some (y,t)\<in>set_pmf (modify f s) \<longleftrightarrow> y=() \<and> t=f s"
  by (simp add: modify_def)

lemma throw_no_Some_set_pmf [simp]:
  "Some (x,t)\<notin>set_pmf (throw s)"
  by (simp add: throw_def)

lemma no_failure_bindI:
  assumes "None\<notin>set_pmf (m s)"
    and "\<And>x t. Some (x,t)\<in>set_pmf (m s) \<Longrightarrow> None\<notin>set_pmf (k x t)"
  shows "None\<notin>set_pmf (sm_bind m k s)"
  using assms by (auto simp: sm_bind_def bind_spmf_def set_bind_pmf split: option.splits prod.splits)
    (metis option.exhaust prod.exhaust)

lemma no_failure_return [simp]: "None\<notin>set_pmf (return x s)"
  by (simp add: return_def)

lemma no_failure_get [simp]: "None\<notin>set_pmf (get s)"
  by (simp add: get_def)

lemma no_failure_put [simp]: "None\<notin>set_pmf (put x s)"
  by (simp add: put_def)

lemma no_failure_modify [simp]: "None\<notin>set_pmf (modify f s)"
  by (simp add: modify_def)

lemma no_failure_lift [simp]: "None\<notin>set_pmf (lift d s)"
  by (auto simp: lift_def spmf_of_pmf_def)

lemma finite_program_return [simp]: "finite_program (return x)"
  by (simp add: finite_program_def return_def)

lemma finite_program_throw [simp]: "finite_program throw"
  by (simp add: finite_program_def throw_def)

lemma finite_program_get [simp]: "finite_program get"
  by (simp add: finite_program_def get_def)

lemma finite_program_put [simp]: "finite_program (put t)"
  by (simp add: finite_program_def put_def)

lemma finite_program_modify [simp]: "finite_program (modify f)"
  by (simp add: finite_program_def modify_def)

lemma finite_program_lift:
  assumes "\<And>s. finite (set_pmf (d s))"
  shows "finite_program (lift d)"
  using assms by (simp add: finite_program_def lift_def)

lemma finite_program_bind:
  assumes "finite_program m" "\<And>x. finite_program (k x)"
  shows "finite_program (sm_bind m k)"
  using assms by (auto simp: finite_program_def set_sm_bind)

lemma wp_mono_on_support:
  assumes "\<And>out. out\<in>set_pmf (m s) \<Longrightarrow> F out\<le>G out"
  shows "wp m F s\<le>wp m G s"
  unfolding wp_def
  by (rule nn_integral_mono_AE) (use assms in \<open>simp add: AE_measure_pmf_iff\<close>)


lemma wp_add:
  "wp m (\<lambda>out. F out+G out) s=wp m F s+wp m G s"
  by (simp add: wp_def nn_integral_add)

lemma wp_scale:
  "wp m (\<lambda>out. c*F out) s=c*wp m F s"
  by (simp add: wp_def nn_integral_cmult)

lemma wp_zero_iff:
  "wp m F s=0 \<longleftrightarrow> (\<forall>out\<in>set_pmf (m s). F out=0)"
  by (simp add: wp_def nn_integral_0_iff_AE AE_measure_pmf_iff)

lemma wp_event_zero_iff:
  "wp_event m P s=0 \<longleftrightarrow> (\<forall>out\<in>set_pmf (m s). \<not>P out)"
  using wp_zero_iff[of m "\<lambda>out. if P out then 1 else 0" s]
  by (simp add: wp_event_expectation[symmetric])

lemma wp_event_return [simp]:
  "wp_event (return x) P s=(if P (Some (x,s)) then 1 else 0)"
  by (simp add: wp_event_def return_def)

lemma wp_event_get [simp]:
  "wp_event get P s=(if P (Some (s,s)) then 1 else 0)"
  by (simp add: wp_event_def get_def)

lemma wp_event_put [simp]:
  "wp_event (put t) P s=(if P (Some ((),t)) then 1 else 0)"
  by (simp add: wp_event_def put_def)

lemma wp_event_modify [simp]:
  "wp_event (modify f) P s=(if P (Some ((),f s)) then 1 else 0)"
  by (simp add: wp_event_def modify_def)

lemma failure_zero_if_no_failure:
  "None\<notin>set_pmf (m s) \<Longrightarrow> failure_prob m s=0"
  by (simp add: failure_prob_def pmf_eq_0_set_pmf)



setup \<open>Sign.root_path #> Sign.add_path "Native_State_Interface"\<close>

end
