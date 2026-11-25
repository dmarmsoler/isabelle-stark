(*  Title:      Logged_Oracle_Execution.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Logged_Oracle_Execution
imports "Oracle_Accounting.Oracle_Replay"
begin

text \<open>Oracle answers are logged by native CryptHOL inlining. The execution
correspondence preserves returned values, final states and missing failure mass.\<close>

context includes lifting_syntax
begin
lemma exec_gpv_state_map:
  assumes project: "\<And>s k. oracle' (f s) k =
    map_spmf (\<lambda>(v,t). (v,f t)) (oracle s k)"
  shows "exec_gpv oracle' P (f s) =
    map_spmf (\<lambda>(x,t). (x,f t)) (exec_gpv oracle P s)"
proof -
  have step: "((\<lambda>u s. u=f s) ===> (=) ===>
    rel_spmf (rel_prod (=) (\<lambda>u s. u=f s))) oracle' oracle"
    by (auto simp: rel_fun_def project spmf_rel_map1 rel_prod_conv
        intro!: rel_spmf_reflI split: prod.splits)
  have related: "rel_spmf (rel_prod (=) (\<lambda>u s. u=f s))
    (exec_gpv oracle' P (f s)) (exec_gpv oracle P s)"
    by (rule exec_gpv_parametric[THEN rel_funD, THEN rel_funD,
        THEN rel_funD, OF step]) (simp_all add: gpv.rel_eq)
  show ?thesis
    using related by (simp add: spmf_rel_eq[symmetric] spmf_rel_map2 rel_prod_conv split_def prod_eq_iff)
qed
end

definition recording_oracle where
  "recording_oracle M k = Pause k (\<lambda>v. Done(v,fmupd k v M))"

lemma recording_oracle_queries:
  "interaction_bounded_by' (\<lambda>_. True) (recording_oracle M k) 1"
  by (simp add: recording_oracle_def)

lemma recording_queries:
  assumes "interaction_bounded_by' (\<lambda>_. True) P q"
  shows "interaction_bounded_by' (\<lambda>_. True) (inline recording_oracle P M) q"
  proof -
  have "interaction_bounded_by (\<lambda>_. True) (inline recording_oracle P M) (enat q * enat 1)"
    by (rule interaction_bounded_by_inline[OF assms])
       (simp_all add: recording_oracle_def)
  then show ?thesis by simp
qed

lemma recording_exec:
  assumes update: "\<And>s k v t. (v,t)\<in>set_spmf (oracle s k) \<Longrightarrow>
    cache t=fmupd k v (cache s)"
  shows "exec_gpv oracle (inline recording_oracle P (cache s)) s =
    map_spmf (\<lambda>(x,t). ((x,cache t),t)) (exec_gpv oracle P s)"
proof -
  let ?O = "\<lambda>(M,s) k. map_spmf (\<lambda>(v,t). (v,(fmupd k v M,t))) (oracle s k)"
  have project: "?O (cache s,s) k =
    map_spmf (\<lambda>(v,t). (v,(cache t,t))) (oracle s k)" for s k
    by (simp only: prod.case; rule map_spmf_cong[OF refl]) (use update in auto)
  have run: "exec_gpv ?O P (cache s,s) =
    map_spmf (\<lambda>(x,t). (x,(cache t,t))) (exec_gpv oracle P s)"
    by (rule exec_gpv_state_map[where f="\<lambda>t. (cache t,t)" and oracle'="?O", OF project])
  have inline: "exec_gpv oracle (inline recording_oracle P (cache s)) s =
    map_spmf (\<lambda>(x,M,t). ((x,M),t)) (exec_gpv ?O P (cache s,s))"
    unfolding exec_gpv_inline recording_oracle_def
    by (simp add: map_spmf_conv_bind_spmf[symmetric] spmf.map_comp split_def o_def)
  show ?thesis by (subst inline, subst run) (simp add: spmf.map_comp o_def split_def)
qed

lemma interaction_bounded_by_bind_nat:
  assumes head: "interaction_bounded_by' (\<lambda>_. True) P q"
    and tail: "\<And>x. x\<in>results'_gpv P \<Longrightarrow> interaction_bounded_by' (\<lambda>_. True) (k x) r"
  shows "interaction_bounded_by' (\<lambda>_. True) (bind_gpv P k) (q+r)"
proof -
  have raw: "interaction_bounded_by (\<lambda>_. True) (bind_gpv P k)
    (enat q + (SUP x\<in>results'_gpv P. enat r))"
    by (rule interaction_bounded_by_bindI[OF head tail])
  show ?thesis by (rule interaction_bounded_by_mono[OF raw])
    (simp only: plus_enat_simps(1)[symmetric]; rule add_left_mono; rule SUP_least; simp)
qed


lemma exec_gpv_keeps_cache:
  fixes answer :: "'v"
  assumes keep: "\<And>s k v t key answer. (v,t)\<in>set_spmf (oracle s k) \<Longrightarrow>
      fmlookup (cache s) key=Some answer \<Longrightarrow> fmlookup (cache t) key=Some answer"
    and out: "(x,t)\<in>set_spmf (exec_gpv oracle P s)"
    and old: "fmlookup (cache s) key=Some answer"
  shows "fmlookup (cache t) key=Some answer"
proof -
  have "\<forall>key answer. fmlookup (cache s) key=Some answer \<longrightarrow>
    fmlookup (cache t) key=Some answer"
    by (rule exec_gpv_preserves_relation[where R="\<lambda>s t. \<forall>key answer.
        fmlookup (cache s) key=Some answer \<longrightarrow> fmlookup (cache t) key=Some answer", OF _ _ _ out])
       (use keep in auto)
  then show ?thesis using old by blast
qed

lemma projected_cached_oracle_contract:
  assumes project: "\<And>s k. map_spmf (\<lambda>(v,t). (v,cache t)) (oracle s k) =
      cached_oracle response (cache s) k"
    and out: "(v,t)\<in>set_spmf (oracle s k)"
  shows "cache t=fmupd k v (cache s)"
    and "fmlookup (cache t) k=Some v"
    and "\<And>key answer. fmlookup (cache s) key=Some answer \<Longrightarrow>
      fmlookup (cache t) key=Some answer"
proof -
  have projected: "(v,cache t)\<in>set_spmf (cached_oracle response (cache s) k)"
    by (rule projected_cached_oracle_outcome[OF project out])
  show "cache t=fmupd k v (cache s)"
    using projected unfolding cached_oracle_def
    by (auto simp: cache_update_existing split: option.splits)
  show "fmlookup (cache t) k=Some v"
    by (rule cached_oracle_outcome(1)[OF projected])
  show "fmlookup (cache s) key=Some answer \<Longrightarrow> fmlookup (cache t) key=Some answer"
    for key answer
    using cached_oracle_outcome(2)[OF projected] unfolding cache_extends_def by blast
qed


end
