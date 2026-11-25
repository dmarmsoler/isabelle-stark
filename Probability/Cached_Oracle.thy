(*  Title:      Cached_Oracle.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Cached_Oracle
  imports
  "HOL-Probability.SPMF" "Deterministic_Evidence.Finite_Map_Evidence"
begin

setup \<open>Sign.root_path #> Sign.add_path "SPMF_Cached_Oracle"\<close>

definition cache_extends :: "('k,'v) fmap \<Rightarrow> ('k,'v) fmap \<Rightarrow> bool" where
  "cache_extends c d \<longleftrightarrow>
    (\<forall>k v. fmlookup c k = Some v \<longrightarrow> fmlookup d k = Some v)"

definition cached_oracle ::
  "('k \<Rightarrow> 'v spmf) \<Rightarrow> ('k,'v) fmap \<Rightarrow> 'k \<Rightarrow> ('v \<times> ('k,'v) fmap) spmf"
where
  "cached_oracle response c k = (case fmlookup c k of
    Some v \<Rightarrow> return_spmf (v,c)
  | None \<Rightarrow> map_spmf (\<lambda>v. (v,fmupd k v c)) (response k))"

lemma cache_update_existing:
  "fmlookup c k = Some v \<Longrightarrow> fmupd k v c = c"
  by (rule fmap_ext) auto

lemma cached_oracle_cached:
  "fmlookup c k = Some v \<Longrightarrow> cached_oracle response c k = return_spmf (v,c)"
  by (simp add: cached_oracle_def)

lemma cached_oracle_outcome:
  assumes "(v,d) \<in> set_spmf (cached_oracle response c k)"
  shows "fmlookup d k = Some v" and "cache_extends c d"
  using assms unfolding cached_oracle_def cache_extends_def
  by (auto split: option.splits if_splits)


lemma cached_oracle_cache_step:
  assumes "(v,N) \<in> set_spmf (cached_oracle response M k)"
  shows "N=M \<or> N=fmupd k v M"
  using assms unfolding cached_oracle_def by (auto split: option.splits)

lemma cached_oracle_new_keys_step:
  assumes out: "(v,N) \<in> set_spmf (cached_oracle response M k)"
  shows "card (fmdom' N - B) \<le> Suc (card (fmdom' M - B))"
  using cached_oracle_cache_step[OF out]
  by (auto simp: insert_Diff_if card_insert_if)

lemma cached_oracle_range_step:
  assumes "(v,N) \<in> set_spmf (cached_oracle response M k)"
  shows "card (fmran' N) \<le> Suc (card (fmran' M))"
  using cached_oracle_cache_step[OF assms] fmap_range_update_card_le[of k v M]
  by auto

lemma cached_oracle_first_hit_bound:
  assumes good: "\<not> fmap_new_output B M N" and nonneg: "0 \<le> c"
    and response: "Sigma_Algebra.measure (measure_spmf (response k)) B \<le> c"
  shows "Sigma_Algebra.measure (measure_spmf (cached_oracle response N k))
    {out. fmap_new_output B M (snd out)} \<le> c"
proof (cases "fmlookup N k")
  case (Some v)
  then show ?thesis using good nonneg
    by (simp add: cached_oracle_def measure_spmf_return_spmf measure_return)
next
  case None
  have "Sigma_Algebra.measure (measure_spmf (response k))
      {v. fmap_new_output B M (fmupd k v N)} \<le>
      Sigma_Algebra.measure (measure_spmf (response k)) B"
    by (rule measure_spmf.finite_measure_mono_AE)
       (use fmap_new_output_update_from_good[OF good] in auto)
  also have "... \<le> c" by (rule response)
  finally show ?thesis
    by (simp add: cached_oracle_def None measure_map_spmf vimage_def split_def)
qed


definition cache_new_output_hit ::
  "'v set \<Rightarrow> ('k,'v) fmap \<Rightarrow> ('k,'v) fmap \<Rightarrow> bool" where
  cache_new_output_hit_shared_def: "cache_new_output_hit B c d \<longleftrightarrow> fmap_new_output B c d"

lemma cache_new_output_hit_refl [simp]: "\<not> cache_new_output_hit B c c"
  by (simp add: cache_new_output_hit_shared_def)

lemma cache_new_output_hit_update [simp]:
  "cache_new_output_hit B c (fmupd k v c) \<longleftrightarrow> fmlookup c k = None \<and> v \<in> B"
  by (simp add: cache_new_output_hit_shared_def)

lemma cached_oracle_new_output_hit:
  "measure (measure_spmf (cached_oracle response c k))
      {out. cache_new_output_hit B c (snd out)} =
    (if fmlookup c k = None then measure (measure_spmf (response k)) B else 0)"
  unfolding cached_oracle_def
  by (cases "fmlookup c k")
     (simp_all add: measure_map_spmf split_def vimage_def measure_spmf_return_spmf measure_return)

end
