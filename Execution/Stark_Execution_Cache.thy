(*  Title:      Stark_Execution_Cache.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Stark_Execution_Cache
  imports Stark_Execution_Semantics
begin

section \<open>Execution state without an oracle map\<close>

record 'f execution_channel =
  EState :: 'f
  ETranscript :: "'f list"
  ETraceFriCounter :: nat
  ECompositionFriCounter :: nat
  EAlphaCounter :: nat
  EQueryCounter :: nat

type_synonym ('f,'a) protocol_program =
  "('f protocol_hash_input, 'f, 'f execution_channel, 'a) execution_program"

definition erase_state :: "'f protocol_channel \<Rightarrow> 'f execution_channel"
  where "erase_state s =
    \<lparr>EState = PState s, ETranscript = PTranscript s,
     ETraceFriCounter = PTraceFriCounter s,
     ECompositionFriCounter = PCompositionFriCounter s,
     EAlphaCounter = PAlphaCounter s, EQueryCounter = PQueryCounter s\<rparr>"

definition with_cache ::
  "('f protocol_hash_input,'f) fmap \<Rightarrow> 'f execution_channel \<Rightarrow> 'f protocol_channel"
  where "with_cache cache s =
    \<lparr>HashMap = cache, PState = EState s, PTranscript = ETranscript s,
     PTraceFriCounter = ETraceFriCounter s,
     PCompositionFriCounter = ECompositionFriCounter s,
     PAlphaCounter = EAlphaCounter s, PQueryCounter = EQueryCounter s\<rparr>"

definition restore_state ::
  "'f execution_channel \<Rightarrow> 'f protocol_channel \<Rightarrow> 'f protocol_channel"
  where "restore_state t s = with_cache (HashMap s) t"

definition erase_result ::
  "('a \<times> 'f protocol_channel) option \<Rightarrow> ('a \<times> 'f execution_channel) option"
  where "erase_result = map_option (\<lambda>(x,s). (x,erase_state s))"

lemma erase_with_cache [simp]: "erase_state (with_cache cache s) = s"
  by (cases s) (simp add: erase_state_def with_cache_def)

lemma HashMap_with_cache [simp]: "HashMap (with_cache cache s) = cache"
  by (simp add: with_cache_def)

lemma with_cache_erase [simp]: "with_cache (HashMap s) (erase_state s) = s"
  by (cases s) (simp add: erase_state_def with_cache_def)

lemma erase_restore [simp]: "erase_state (restore_state t s) = t"
  by (simp add: restore_state_def)

lemma HashMap_restore [simp]: "HashMap (restore_state t s) = HashMap s"
  by (simp add: restore_state_def)

section \<open>Random-oracle and fixed-hash reference interpretations\<close>

definition run_ro :: "('f::finite,'a) protocol_program \<Rightarrow>
  ('a,'f protocol_channel) state_monad"
  where "run_ro p = run_prob hash erase_state restore_state p"

definition cache_answer ::
  "('f protocol_hash_input \<Rightarrow> 'f) \<Rightarrow> 'f protocol_hash_input \<Rightarrow>
   'f protocol_channel \<Rightarrow> 'f"
  where "cache_answer H q s = (case fmlookup (HashMap s) q of None \<Rightarrow> H q | Some x \<Rightarrow> x)"

definition cache_step ::
  "('f protocol_hash_input \<Rightarrow> 'f) \<Rightarrow> 'f protocol_hash_input \<Rightarrow>
   'f protocol_channel \<Rightarrow> 'f protocol_channel"
  where "cache_step H q s = s\<lparr>HashMap := fmupd q (cache_answer H q s) (HashMap s)\<rparr>"

definition cached_hash ::
  "('f protocol_hash_input \<Rightarrow> 'f) \<Rightarrow> 'f protocol_hash_input \<Rightarrow>
   ('f,'f protocol_channel) state_monad"
  where "cached_hash H q =
    get \<bind> (\<lambda>s. put (cache_step H q s) \<bind> (\<lambda>_. return (cache_answer H q s)))"

definition run_fixed ::
  "('f protocol_hash_input \<Rightarrow> 'f) \<Rightarrow> ('f,'a) protocol_program \<Rightarrow>
   ('a,'f protocol_channel) state_monad"
  where "run_fixed H p = run_prob (cached_hash H) erase_state restore_state p"

primrec run_cached ::
  "('f protocol_hash_input \<Rightarrow> 'f) \<Rightarrow> ('f,'a) protocol_program \<Rightarrow>
   ('a,'f protocol_channel) det_monad"
where
  "run_cached H (EReturn x) s = Some (x,s)"
| "run_cached H EFail s = None"
| "run_cached H (EQuery q k) s =
    run_cached H (k (cache_answer H q s)) (cache_step H q s)"
| "run_cached H (EGet k) s = run_cached H (k (erase_state s)) s"
| "run_cached H (EPut t p) s = run_cached H p (restore_state t s)"

lemma run_cached_bind:
  "run_cached H (e_bind p k) s =
    d_bind (run_cached H p) (\<lambda>x. run_cached H (k x)) s"
  by (induction p arbitrary: s)
     (auto simp: d_bind_def split: option.splits prod.splits)

lemma run_fixed_bind:
  "run_fixed H (e_bind p k) = run_fixed H p \<bind> (\<lambda>x. run_fixed H (k x))"
  by (simp add: run_fixed_def)

lemma run_cached_query:
  "run_cached H (e_query q) s = Some (cache_answer H q s,cache_step H q s)"
  by (simp add: e_query_def)

lemma cache_answer_after_step [simp]:
  "cache_answer H q (cache_step H q s) = cache_answer H q s"
  by (simp add: cache_answer_def cache_step_def)

lemma cache_step_idempotent [simp]:
  "cache_step H q (cache_step H q s) = cache_step H q s"
  by (simp add: cache_step_def cache_answer_def split: option.splits)

lemma cached_repeated_query:
  "run_cached H (e_query q \<bind> (\<lambda>x. e_query q \<bind> (\<lambda>y. EReturn (x = y)))) s =
    Some (True,cache_step H q s)"
  by (simp add: e_query_def)

lemma run_fixed_pointmass:
  "(run_fixed H p) s = return_pmf (run_cached H p s)"
  by (induction p arbitrary: s)
     (simp_all add: run_fixed_def cached_hash_def sm_bind_assoc
       sm_bind_def get_def put_def return_def throw_def modify_def)

section \<open>Erasing the reference cache\<close>

definition cache_consistent ::
  "('f protocol_hash_input \<Rightarrow> 'f) \<Rightarrow> 'f protocol_channel \<Rightarrow> bool"
  where "cache_consistent H s \<longleftrightarrow>
    (\<forall>q x. fmlookup (HashMap s) q = Some x \<longrightarrow> x = H q)"

lemma cache_consistent_empty [simp]: "cache_consistent H (with_cache fmempty t)"
  by (simp add: cache_consistent_def)

lemma cache_consistent_restore [simp]:
  "cache_consistent H (restore_state t s) = cache_consistent H s"
  by (simp add: cache_consistent_def)

lemma cache_answer_consistent:
  "cache_consistent H s \<Longrightarrow> cache_answer H q s = H q"
  by (auto simp: cache_consistent_def cache_answer_def split: option.splits)

lemma cache_step_consistent:
  "cache_consistent H s \<Longrightarrow> cache_consistent H (cache_step H q s)"
  by (auto simp: cache_consistent_def cache_step_def cache_answer_def
      split: option.splits)

lemma erase_cache_step [simp]: "erase_state (cache_step H q s) = erase_state s"
  by (simp add: erase_state_def cache_step_def)

lemma run_cached_invariant:
  assumes "cache_consistent H s"
  shows "erase_result (run_cached H p s) = run_det H p (erase_state s) \<and>
    (case run_cached H p s of None \<Rightarrow> True | Some (x,t) \<Rightarrow> cache_consistent H t)"
  using assms
proof (induction p arbitrary: s)
  case (EReturn x)
  then show ?case by (simp add: erase_result_def)
next
  case EFail
  then show ?case by (simp add: erase_result_def)
next
  case (EQuery q k)
  have cons: "cache_consistent H (cache_step H q s)"
    by (rule cache_step_consistent[OF EQuery.prems])
  show ?case
    using EQuery.IH[OF rangeI cons]
    by (simp add: cache_answer_consistent[OF EQuery.prems])
next
  case (EGet k)
  then show ?case by simp
next
  case (EPut t p)
  then show ?case by simp
qed

lemma run_cached_erases:
  "cache_consistent H s \<Longrightarrow>
   erase_result (run_cached H p s) = run_det H p (erase_state s)"
  using run_cached_invariant by blast

lemma run_cached_preserves_consistency:
  assumes cons: "cache_consistent H s" and result: "run_cached H p s = Some (x,t)"
  shows "cache_consistent H t"
  using run_cached_invariant[OF cons, of p] result by simp

lemma fixed_hash_erases:
  assumes "cache_consistent H s"
  shows "map_pmf erase_result ((run_fixed H p) s) =
    return_pmf (run_det H p (erase_state s))"
  by (simp add: run_fixed_pointmass run_cached_erases[OF assms])

lemma fixed_hash_empty_cache:
  "map_pmf erase_result ((run_fixed H p) (with_cache fmempty s)) =
    return_pmf (run_det H p s)"
  by (simp add: fixed_hash_erases)


text \<open>A preloaded answer that disagrees with the fixed hash is observable. This is
  why the cache-erasure theorem requires consistency, rather than arbitrary caches.\<close>

lemma inconsistent_cache_counterexample:
  "erase_result (run_cached (\<lambda>_. False) (e_query (MerkleLeaf False))
      (with_cache (fmupd (MerkleLeaf False) True fmempty) s)) \<noteq>
    run_det (\<lambda>_. False) (e_query (MerkleLeaf False)) s"
  by (simp add: e_query_def erase_result_def cache_answer_def cache_step_def
      erase_state_def with_cache_def)

lemma run_ro_return [simp]: "run_ro (EReturn x) = return x"
  by (simp add: run_ro_def)
lemma run_ro_fail [simp]: "run_ro EFail = throw"
  by (simp add: run_ro_def)
lemma run_ro_bind [simp]:
  "run_ro (e_bind p k) = run_ro p \<bind> (\<lambda>x. run_ro (k x))"
  by (simp add: run_ro_def)
lemma run_ro_get [simp]: "run_ro e_get = get \<bind> (\<lambda>s. return (erase_state s))"
  by (simp add: run_ro_def)
lemma run_ro_query [simp]: "run_ro (e_query q) = hash q"
  by (simp add: run_ro_def)
lemma run_ro_assert [simp]: "run_ro (e_assert b) = assert b"
  by (simp add: run_ro_def)
lemma run_ro_modify [simp]:
  "run_ro (e_modify f) = modify (\<lambda>s. restore_state (f (erase_state s)) s)"
  by (simp add: run_ro_def run_prob_modify)
lemma run_ro_ntimes [simp]: "run_ro (e_ntimes p n) = ntimes (run_ro p) n"
  by (simp add: run_ro_def)
lemma run_ro_mmap [simp]: "run_ro (e_mmap ps) = mmap (map (\<lambda>p. run_ro p) ps)"
  by (simp add: run_ro_def)
lemma run_ro_mfold [simp]:
  "run_ro (e_mfold x ps) = mfold x (map (\<lambda>p x. run_ro (p x)) ps)"
  by (simp add: run_ro_def run_prob_mfold)
lemma run_ro_mfold2 [simp]:
  "run_ro (e_mfold2 f xs) = mfold2 (\<lambda>x. run_ro (f x)) xs"
  by (simp add: run_ro_def run_prob_mfold2)

end
