(*  Title:      Stark_Execution_Semantics.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Stark_Execution_Semantics
  imports Stark_Execution_Program
begin

section \<open>Native state and point-mass calculations\<close>

lemma execute_get_bind:
  "(get \<bind> k) s = k s s"
  by (simp add: sm_bind_def get_def)

lemma execute_put_bind:
  "(put t \<bind> k) s = k () t"
  by (simp add: sm_bind_def put_def)

lemma execute_modify_bind:
  "(modify f \<bind> k) s = k () (f s)"
  by (simp add: sm_bind_def modify_def)

lemma throw_bind: "throw \<bind> k = throw"
  by simp

lemma execute_return: "return x s = return_pmf (Some (x,s))"
  by (simp add: return_def)

lemma execute_throw: "throw s = return_pmf None"
  by (simp add: throw_def)

section \<open>A generic probabilistic interpretation\<close>

primrec run_prob ::
  "('q \<Rightarrow> ('v,'t) state_monad) \<Rightarrow> ('t \<Rightarrow> 's) \<Rightarrow>
   ('s \<Rightarrow> 't \<Rightarrow> 't) \<Rightarrow>
   ('q,'v,'s,'a) execution_program \<Rightarrow> ('a,'t) state_monad"
where
  "run_prob oracle project update (EReturn x) = return x"
| "run_prob oracle project update EFail = throw"
| "run_prob oracle project update (EQuery q k) =
    oracle q \<bind> (\<lambda>x. run_prob oracle project update (k x))"
| "run_prob oracle project update (EGet k) =
    get \<bind> (\<lambda>s. run_prob oracle project update (k (project s)))"
| "run_prob oracle project update (EPut t p) =
    modify (update t) \<bind> (\<lambda>_. run_prob oracle project update p)"

lemma run_prob_bind [simp]:
  "run_prob oracle project update (e_bind p k) =
    run_prob oracle project update p \<bind>
      (\<lambda>x. run_prob oracle project update (k x))"
  by (induction p) (simp_all add: sm_bind_assoc)

lemma run_prob_get [simp]:
  "run_prob oracle project update e_get = get \<bind> (\<lambda>s. return (project s))"
  by (simp add: e_get_def)

lemma run_prob_put [simp]:
  "run_prob oracle project update (e_put s) = modify (update s)"
  by (simp add: e_put_def)

lemma run_prob_query [simp]:
  "run_prob oracle project update (e_query q) = oracle q"
  by (simp add: e_query_def)

lemma run_prob_assert [simp]:
  "run_prob oracle project update (e_assert b) = assert b"
  by (simp add: e_assert_def assert_def)

lemma run_prob_modify:
  "run_prob oracle project update (e_modify f) =
    modify (\<lambda>s. update (f (project s)) s)"
  by (rule ext)
     (simp add: e_modify_def modify_def sm_bind_def get_def put_def)

lemma run_prob_ntimes [simp]:
  "run_prob oracle project update (e_ntimes p n) =
    ntimes (run_prob oracle project update p) n"
  by (induction n) simp_all

lemma run_prob_mmap [simp]:
  "run_prob oracle project update (e_mmap ps) =
    mmap (map (run_prob oracle project update) ps)"
  by (induction ps) simp_all

lemma run_prob_mfold:
  "run_prob oracle project update (e_mfold x ps) =
    mfold x (map (\<lambda>p x. run_prob oracle project update (p x)) ps)"
  by (induction ps arbitrary: x) simp_all

lemma run_prob_mfold2:
  "run_prob oracle project update (e_mfold2 f xs) =
    mfold2 (\<lambda>x. run_prob oracle project update (f x)) xs"
  by (induction xs) simp_all

end
