(*  Title:      Stark_Execution_Program.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Stark_Execution_Program
  imports Stark_Core.Stark
begin

section \<open>Explicit oracle and state programs\<close>

text \<open>The syntax retains the choice of oracle interpretation. It is not a
  translation on equivalence classes of probabilistic computations. In
  particular, two programs with equal random-oracle distributions need not
  have equal deterministic interpretations.\<close>

datatype ('q, 'v, 's, 'a) execution_program =
    EReturn 'a
  | EFail
  | EQuery 'q "'v \<Rightarrow> ('q, 'v, 's, 'a) execution_program"
  | EGet "'s \<Rightarrow> ('q, 'v, 's, 'a) execution_program"
  | EPut 's "('q, 'v, 's, 'a) execution_program"

primrec e_bind ::
  "('q, 'v, 's, 'a) execution_program \<Rightarrow>
   ('a \<Rightarrow> ('q, 'v, 's, 'b) execution_program) \<Rightarrow>
   ('q, 'v, 's, 'b) execution_program"
where
  "e_bind (EReturn x) k = k x"
| "e_bind EFail k = EFail"
| "e_bind (EQuery q f) k = EQuery q (\<lambda>x. e_bind (f x) k)"
| "e_bind (EGet f) k = EGet (\<lambda>s. e_bind (f s) k)"
| "e_bind (EPut s p) k = EPut s (e_bind p k)"

adhoc_overloading Monad_Syntax.bind \<rightleftharpoons> e_bind

lemma e_bind_return [simp]: "e_bind p EReturn = p"
  by (induction p) (auto simp: fun_eq_iff)

lemma e_bind_assoc:
  "e_bind (e_bind p k) f = e_bind p (\<lambda>x. e_bind (k x) f)"
  by (induction p) (auto simp: fun_eq_iff)

definition e_get :: "('q, 'v, 's, 's) execution_program"
  where "e_get = EGet EReturn"

definition e_put :: "'s \<Rightarrow> ('q, 'v, 's, unit) execution_program"
  where "e_put s = EPut s (EReturn ())"

definition e_query :: "'q \<Rightarrow> ('q, 'v, 's, 'v) execution_program"
  where "e_query q = EQuery q EReturn"

definition e_modify :: "('s \<Rightarrow> 's) \<Rightarrow> ('q, 'v, 's, unit) execution_program"
  where "e_modify f = EGet (\<lambda>s. e_put (f s))"

definition e_assert :: "bool \<Rightarrow> ('q, 'v, 's, unit) execution_program"
  where "e_assert b = (if b then EReturn () else EFail)"

primrec e_ntimes ::
  "('q, 'v, 's, 'a) execution_program \<Rightarrow> nat \<Rightarrow>
   ('q, 'v, 's, 'a list) execution_program"
where
  "e_ntimes p 0 = EReturn []"
| "e_ntimes p (Suc n) =
    e_bind p (\<lambda>x. e_bind (e_ntimes p n) (\<lambda>xs. EReturn (x # xs)))"

primrec e_mmap ::
  "('q, 'v, 's, 'a) execution_program list \<Rightarrow>
   ('q, 'v, 's, 'a list) execution_program"
where
  "e_mmap [] = EReturn []"
| "e_mmap (p # ps) =
    e_bind p (\<lambda>x. e_bind (e_mmap ps) (\<lambda>xs. EReturn (x # xs)))"

primrec e_mfold ::
  "'a \<Rightarrow> ('a \<Rightarrow> ('q, 'v, 's, 'a) execution_program) list \<Rightarrow>
   ('q, 'v, 's, 'a) execution_program"
where
  "e_mfold x [] = EReturn x"
| "e_mfold x (p # ps) = e_bind (p x) (\<lambda>y. e_mfold y ps)"

primrec e_mfold2 ::
  "('a \<Rightarrow> ('q, 'v, 's, unit) execution_program) \<Rightarrow> 'a list \<Rightarrow>
   ('q, 'v, 's, unit) execution_program"
where
  "e_mfold2 f [] = EReturn ()"
| "e_mfold2 f (x # xs) = e_bind (f x) (\<lambda>_. e_mfold2 f xs)"

section \<open>Deterministic state and failure semantics\<close>

type_synonym ('a, 's) det_monad = "'s \<Rightarrow> ('a \<times> 's) option"

definition d_bind :: "('a, 's) det_monad \<Rightarrow>
  ('a \<Rightarrow> ('b, 's) det_monad) \<Rightarrow> ('b, 's) det_monad"
  where "d_bind m k s = (case m s of None \<Rightarrow> None | Some (x,t) \<Rightarrow> k x t)"

primrec run_det ::
  "('q \<Rightarrow> 'v) \<Rightarrow> ('q, 'v, 's, 'a) execution_program \<Rightarrow> ('a, 's) det_monad"
where
  "run_det H (EReturn x) s = Some (x,s)"
| "run_det H EFail s = None"
| "run_det H (EQuery q k) s = run_det H (k (H q)) s"
| "run_det H (EGet k) s = run_det H (k s) s"
| "run_det H (EPut t p) s = run_det H p t"

lemma run_det_bind:
  "run_det H (e_bind p k) s =
    d_bind (run_det H p) (\<lambda>x. run_det H (k x)) s"
  by (induction p arbitrary: s)
     (auto simp: d_bind_def split: option.splits prod.splits)

lemma run_det_get [simp]: "run_det H e_get s = Some (s,s)"
  by (simp add: e_get_def)

lemma run_det_put [simp]: "run_det H (e_put t) s = Some ((),t)"
  by (simp add: e_put_def)

lemma run_det_query [simp]: "run_det H (e_query q) s = Some (H q,s)"
  by (simp add: e_query_def)

lemma run_det_modify [simp]: "run_det H (e_modify f) s = Some ((),f s)"
  by (simp add: e_modify_def)

lemma run_det_assert [simp]:
  "run_det H (e_assert b) s = (if b then Some ((),s) else None)"
  by (simp add: e_assert_def)

lemma failure_short_circuit:
  "run_det H (e_bind (e_assert False) k) s = None"
  by (simp add: e_assert_def)

lemma state_sequencing:
  "run_det H (e_bind (e_put t) (\<lambda>_. e_get)) s = Some (t,t)"
  by (simp add: e_put_def e_get_def)

lemma repeated_hash:
  "run_det H (e_bind (e_query q) (\<lambda>x.
    e_bind (e_query q) (\<lambda>y. EReturn (x,y)))) s = Some ((H q,H q),s)"
  by (simp add: e_query_def)

lemma run_det_ntimes_zero [simp]:
  "run_det H (e_ntimes p 0) s = Some ([],s)"
  by simp

lemma run_det_ntimes_Suc:
  "run_det H (e_ntimes p (Suc n)) =
    d_bind (run_det H p) (\<lambda>x.
      d_bind (run_det H (e_ntimes p n)) (\<lambda>xs s. Some (x#xs,s)))"
  by (rule ext) (simp add: run_det_bind d_bind_def split: option.splits prod.splits)

lemma run_det_mmap_Cons:
  "run_det H (e_mmap (p#ps)) =
    d_bind (run_det H p) (\<lambda>x.
      d_bind (run_det H (e_mmap ps)) (\<lambda>xs s. Some (x#xs,s)))"
  by (rule ext) (simp add: run_det_bind d_bind_def split: option.splits prod.splits)

lemma run_det_mfold_Cons:
  "run_det H (e_mfold x (p#ps)) =
    d_bind (run_det H (p x)) (\<lambda>y. run_det H (e_mfold y ps))"
  by (rule ext) (simp add: run_det_bind)

lemma run_det_mfold2_Cons:
  "run_det H (e_mfold2 p (x#xs)) =
    d_bind (run_det H (p x)) (\<lambda>_. run_det H (e_mfold2 p xs))"
  by (rule ext) (simp add: run_det_bind)

end
