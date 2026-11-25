(*  Title:      State_Relation_Bounds.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory State_Relation_Bounds
  imports
  "Evidence_Probability.Relation_Evidence"
begin

definition spmf_state_relation_budget where
  "spmf_state_relation_budget R cache c run \<longleftrightarrow>
    (\<forall>s. measure (measure_spmf (run s))
      {out. fmap_relation_transition R (cache s) (cache (snd out))} \<le> c)"

lemma spmf_state_relation_budget_zero:
  assumes same: "\<And>s x t. (x,t)\<in>set_spmf (run s) \<Longrightarrow> cache t = cache s"
  shows "spmf_state_relation_budget R cache 0 run"
  unfolding spmf_state_relation_budget_def
proof
  fix s
  have "measure (measure_spmf (run s))
      {out. fmap_relation_transition R (cache s) (cache(snd out))} = 0"
    using same by (auto simp: measure_spmf_zero_iff split: prod.splits)
  then show "measure (measure_spmf (run s))
      {out. fmap_relation_transition R (cache s) (cache(snd out))} \<le> 0" by simp
qed

lemma spmf_state_relation_budget_bind_on_outcomes:
  assumes nonneg: "0\<le>b"
    and head: "spmf_state_relation_budget R cache a m"
    and tail: "\<And>s x t. (x,t)\<in>set_spmf (m s) \<Longrightarrow>
      spmf_state_relation_budget R cache b (k x)"
  shows "spmf_state_relation_budget R cache (a+b)
    (\<lambda>s. bind_spmf (m s) (\<lambda>(x,t). k x t))"
  unfolding spmf_state_relation_budget_def
  by (intro allI; rule spmf_relation_bind_bound[
      where head_cache="\<lambda>out. cache(snd out)", OF nonneg])
    (use head tail in \<open>auto simp: spmf_state_relation_budget_def split: prod.splits\<close>)

lemma spmf_state_relation_budget_bind:
  assumes "0\<le>b" "spmf_state_relation_budget R cache a m"
    "\<And>x. spmf_state_relation_budget R cache b (k x)"
  shows "spmf_state_relation_budget R cache (a+b)
    (\<lambda>s. bind_spmf (m s) (\<lambda>(x,t). k x t))"
  by (rule spmf_state_relation_budget_bind_on_outcomes)
    (use assms in auto)

lemma spmf_state_relation_budget_mono:
  assumes "a\<le>b" "spmf_state_relation_budget R cache a run"
  shows "spmf_state_relation_budget R cache b run"
  using assms unfolding spmf_state_relation_budget_def by (meson order_trans)


end
