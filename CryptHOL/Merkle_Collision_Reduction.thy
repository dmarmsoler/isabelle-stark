(*  Title:      Merkle_Collision_Reduction.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Merkle_Collision_Reduction
imports "Deterministic_Evidence.Lookup_Path_Collision" "Oracle_Accounting.Logged_Oracle_Execution"
begin
hide_const (open) Path_Connected.path

fun merkle_path_gpv where
  "merkle_path_gpv leaf node next i d [] = Pause (leaf d) Done"
| "merkle_path_gpv leaf node next i d (sibling#path) =
    bind_gpv (merkle_path_gpv leaf node next (next i) d path)
      (\<lambda>child. Pause (node i child sibling) Done)"

lemma merkle_path_gpv_queries:
  "interaction_bounded_by' (\<lambda>_. True)
    (merkle_path_gpv leaf node next i d path) (Suc(length path))"
proof (induction path arbitrary: i)
  case Nil then show ?case by simp
next
  case (Cons sibling path)
  have step: "interaction_bounded_by' (\<lambda>_. True)
    (bind_gpv (merkle_path_gpv leaf node next (next i) d path)
      (\<lambda>child. Pause (node i child sibling) Done)) (Suc(length path)+1)"
    proof -
    have raw: "interaction_bounded_by (\<lambda>_. True)
      (bind_gpv (merkle_path_gpv leaf node next (next i) d path)
        (\<lambda>child. Pause (node i child sibling) Done))
      (enat(Suc(length path)) + (SUP x\<in>results'_gpv
        (merkle_path_gpv leaf node next (next i) d path). enat 1))"
      by (rule interaction_bounded_by_bindI[OF Cons.IH]) simp
    show ?thesis
      by (rule interaction_bounded_by_mono[OF raw])
         (simp only: plus_enat_simps(1)[symmetric]; rule add_left_mono; rule SUP_least; simp)
  qed
  show ?case using step by simp
qed

lemma merkle_two_paths_gpv_queries:
  "interaction_bounded_by' (\<lambda>_. True)
    (bind_gpv (merkle_path_gpv leaf node next i d p)
      (\<lambda>_. merkle_path_gpv leaf node next i d' p'))
    (Suc(length p)+Suc(length p'))"
  by (rule interaction_bounded_by_bind_nat[OF merkle_path_gpv_queries])
     (rule merkle_path_gpv_queries)

lemma collision_postprocess_queries:
  "interaction_bounded_by' (\<lambda>_. True)
    (Done (lookup_path_collision leaf node next M i d p d' p')) 0"
  by simp

text \<open>The reduction observes a cache maintained by the execution being reduced.
Postprocessing keeps execution failure as missing mass; the optional collision
result is a returned value, not another execution-failure layer.\<close>

lemma lookup_path_collision_probability:
  fixes E :: "'e spmf"
    and cache :: "'e \<Rightarrow> ('k,'v) fmap" and root :: "'e \<Rightarrow> 'v"
    and position :: "'e \<Rightarrow> 'i" and left right :: "'e \<Rightarrow> 'd"
    and lp rp :: "'e \<Rightarrow> 's list"
  assumes leaves: "inj leaf"
    and nodes: "\<And>i child sibling child' sibling'.
      node i child sibling=node i child' sibling' \<Longrightarrow> child=child'"
    and first: "\<And>z. z\<in>set_spmf E \<Longrightarrow> bad z \<Longrightarrow>
      lookup_path_certificate leaf node next (cache z) (root z) (position z) (left z) (lp z)"
    and second: "\<And>z. z\<in>set_spmf E \<Longrightarrow> bad z \<Longrightarrow>
      lookup_path_certificate leaf node next (cache z) (root z) (position z) (right z) (rp z)"
    and lengths: "\<And>z. z\<in>set_spmf E \<Longrightarrow> bad z \<Longrightarrow> length(lp z)=length(rp z)"
    and different: "\<And>z. z\<in>set_spmf E \<Longrightarrow> bad z \<Longrightarrow> left z\<noteq>right z"
  shows "measure (measure_spmf E) {z. bad z} \<le>
    measure (measure_spmf (map_spmf
      (\<lambda>z. lookup_path_collision leaf node next (cache z) (position z)
        (left z) (lp z) (right z) (rp z)) E)) {out. out\<noteq>None}"
proof -
  have found: "lookup_path_collision leaf node next (cache z) (position z)
      (left z) (lp z) (right z) (rp z)\<noteq>None"
    if z: "z\<in>set_spmf E" and b: "bad z" for z
    using lookup_path_collision_complete[OF first[OF z b] second[OF z b]
      lengths[OF z b] different[OF z b] leaves] nodes by blast
  show ?thesis
    unfolding measure_map_spmf
    by (rule measure_spmf.finite_measure_mono_AE)
       (use found in \<open>auto simp: vimage_def\<close>)
qed

lemma lookup_path_collision_hash:
  assumes found: "lookup_path_collision leaf node next M i d p d' p'=Some(x,y)"
    and cache_sound: "\<And>k v. fmlookup M k=Some v \<Longrightarrow> H k=v"
  shows "x\<noteq>y \<and> H x=H y"
  using lookup_path_collision_sound[OF found] cache_sound by blast

lemma merkle_path_exec_certificate:
  assumes keep: "\<And>s k v t key value. (v,t)\<in>set_spmf (oracle s k) \<Longrightarrow>
      fmlookup (cache s) key=Some value \<Longrightarrow> fmlookup (cache t) key=Some value"
    and lookup: "\<And>s k v t. (v,t)\<in>set_spmf (oracle s k) \<Longrightarrow>
      fmlookup (cache t) k=Some v"
    and out: "(r,t)\<in>set_spmf (exec_gpv oracle (merkle_path_gpv leaf node next i d p) s)"
  shows "lookup_path_certificate leaf node next (cache t) r i d p"
  using out
proof (induction p arbitrary: i r s t)
  case Nil then show ?case by (auto dest: lookup)
next
  case (Cons sibling p)
  obtain child u where child:
    "(child,u)\<in>set_spmf (exec_gpv oracle (merkle_path_gpv leaf node next (next i) d p) s)"
    and head: "(r,t)\<in>set_spmf (oracle u (node i child sibling))"
    using Cons.prems by (auto simp: exec_gpv_bind)
  have cert: "lookup_path_certificate leaf node next (cache u) child (next i) d p"
    by (rule Cons.IH[OF child])
  have final: "lookup_path_certificate leaf node next (cache t) child (next i) d p"
    by (rule lookup_path_certificate_preserve[OF cert]) (blast intro: keep[OF head])+ 
  show ?case using final lookup[OF head] by auto
qed

definition merkle_attack_gpv where
  "merkle_attack_gpv leaf node next position left lp right rp A =
    bind_gpv A (\<lambda>z.
      bind_gpv (merkle_path_gpv leaf node next (position z) (left z) (lp z))
        (\<lambda>a. bind_gpv (merkle_path_gpv leaf node next (position z) (right z) (rp z))
          (\<lambda>b. Done(z,a,b))))"

lemma merkle_attack_certificates:
  assumes keep: "\<And>s k v t key value. (v,t)\<in>set_spmf (oracle s k) \<Longrightarrow>
      fmlookup (cache s) key=Some value \<Longrightarrow> fmlookup (cache t) key=Some value"
    and lookup: "\<And>s k v t. (v,t)\<in>set_spmf (oracle s k) \<Longrightarrow>
      fmlookup (cache t) k=Some v"
    and out: "((z,a,b),t)\<in>set_spmf (exec_gpv oracle
      (merkle_attack_gpv leaf node next position left lp right rp A) s)"
  shows "lookup_path_certificate leaf node next (cache t) a (position z) (left z) (lp z)"
    and "lookup_path_certificate leaf node next (cache t) b (position z) (right z) (rp z)"
proof -
  obtain u v where first:
      "(a,v)\<in>set_spmf (exec_gpv oracle
        (merkle_path_gpv leaf node next (position z) (left z) (lp z)) u)"
    and second: "(b,t)\<in>set_spmf (exec_gpv oracle
        (merkle_path_gpv leaf node next (position z) (right z) (rp z)) v)"
    using out by (auto simp: merkle_attack_gpv_def exec_gpv_bind)
  have a: "lookup_path_certificate leaf node next (cache v) a (position z) (left z) (lp z)"
    by (rule merkle_path_exec_certificate[OF keep lookup first])
  show "lookup_path_certificate leaf node next (cache t) a (position z) (left z) (lp z)"
    by (rule lookup_path_certificate_preserve[OF a])
       (auto intro: exec_gpv_keeps_cache[where cache=cache] keep second) 
  show "lookup_path_certificate leaf node next (cache t) b (position z) (right z) (rp z)"
    by (rule merkle_path_exec_certificate[OF keep lookup second])
qed

lemma merkle_attack_gpv_queries:
  assumes adversary: "interaction_bounded_by' (\<lambda>_. True) A q"
    and left: "\<And>z. z\<in>results'_gpv A \<Longrightarrow> length(lp z)\<le>l"
    and right: "\<And>z. z\<in>results'_gpv A \<Longrightarrow> length(rp z)\<le>r"
  shows "interaction_bounded_by' (\<lambda>_. True)
    (merkle_attack_gpv leaf node next position payload lp payload' rp A) (q+(Suc l+Suc r))"
  unfolding merkle_attack_gpv_def
proof (rule interaction_bounded_by_bind_nat[OF adversary])
  fix z assume z: "z\<in>results'_gpv A"
  have a: "interaction_bounded_by' (\<lambda>_. True)
    (merkle_path_gpv leaf node next (position z) (payload z) (lp z)) (Suc l)"
    by (rule interaction_bounded_by_mono[OF merkle_path_gpv_queries]) (use left[OF z] in simp)
  have b: "interaction_bounded_by' (\<lambda>_. True)
    (merkle_path_gpv leaf node next (position z) (payload' z) (rp z)) (Suc r)"
    by (rule interaction_bounded_by_mono[OF merkle_path_gpv_queries]) (use right[OF z] in simp)
  have tail: "interaction_bounded_by' (\<lambda>_. True)
    (bind_gpv (merkle_path_gpv leaf node next (position z) (payload' z) (rp z))
      (\<lambda>b. Done(z,a,b))) (Suc r+0)" for a
    by (rule interaction_bounded_by_bind_nat[OF b]) simp
  show "interaction_bounded_by' (\<lambda>_. True)
    (bind_gpv (merkle_path_gpv leaf node next (position z) (payload z) (lp z))
      (\<lambda>a. bind_gpv (merkle_path_gpv leaf node next (position z) (payload' z) (rp z))
        (\<lambda>b. Done(z,a,b)))) (Suc l+Suc r)"
    by (rule interaction_bounded_by_bind_nat[OF a]) (use tail in simp)
qed

definition merkle_reduction_gpv where
  "merkle_reduction_gpv leaf node next position left lp right rp A M =
    map_gpv (\<lambda>((z,a,b),N).
      lookup_path_collision leaf node next N (position z) (left z) (lp z) (right z) (rp z)) id
      (inline recording_oracle
        (merkle_attack_gpv leaf node next position left lp right rp A) M)"

lemma merkle_reduction_queries:
  assumes adversary: "interaction_bounded_by' (\<lambda>_. True) A q"
    and left: "\<And>z. z\<in>results'_gpv A \<Longrightarrow> length(lp z)\<le>l"
    and right: "\<And>z. z\<in>results'_gpv A \<Longrightarrow> length(rp z)\<le>r"
  shows "interaction_bounded_by' (\<lambda>_. True)
    (merkle_reduction_gpv leaf node next position payload lp payload' rp A M) (q+(Suc l+Suc r))"
  unfolding merkle_reduction_gpv_def
  by (rule interaction_bounded_by_map_gpv_id, rule recording_queries,
      rule merkle_attack_gpv_queries[OF adversary left right])

lemma merkle_reduction_exec:
  assumes update: "\<And>s k v t. (v,t)\<in>set_spmf (oracle s k) \<Longrightarrow>
    cache t=fmupd k v (cache s)"
  shows "exec_gpv oracle
      (merkle_reduction_gpv leaf node next position left lp right rp A (cache s)) s =
    map_spmf (\<lambda>((z,a,b),t).
      (lookup_path_collision leaf node next (cache t) (position z)
        (left z) (lp z) (right z) (rp z),t))
      (exec_gpv oracle (merkle_attack_gpv leaf node next position left lp right rp A) s)"
  unfolding merkle_reduction_gpv_def exec_gpv_map_gpv_id
  by (subst recording_exec[where cache=cache])
     (use update in \<open>auto simp: spmf.map_comp o_def split_def apfst_def\<close>)

lemma merkle_attack_collision_reduction:
  fixes root :: "'e \<Rightarrow> 'v"
  assumes project: "\<And>s k. map_spmf (\<lambda>(v,t). (v,cache t)) (oracle s k) =
      cached_oracle response (cache s) k"
    and leaves: "inj leaf"
    and nodes: "\<And>i child sibling child' sibling'.
      node i child sibling=node i child' sibling' \<Longrightarrow> child=child'"
  shows "measure (measure_spmf (exec_gpv oracle
      (merkle_attack_gpv leaf node next position left lp right rp A) s))
      {((z,a,b),t). a=root z \<and> b=root z \<and> length(lp z)=length(rp z) \<and> left z\<noteq>right z}
    \<le> measure (measure_spmf (exec_gpv oracle
      (merkle_reduction_gpv leaf node next position left lp right rp A (cache s)) s))
      {out. fst out\<noteq>None}"
proof -
  have keep: "\<And>s k v t key answer. (v,t)\<in>set_spmf (oracle s k) \<Longrightarrow>
      fmlookup (cache s) key=Some answer \<Longrightarrow> fmlookup (cache t) key=Some answer"
    by (rule projected_cached_oracle_contract(3)[OF project])
  have lookup: "\<And>s k v t. (v,t)\<in>set_spmf (oracle s k) \<Longrightarrow>
      fmlookup (cache t) k=Some v"
    by (rule projected_cached_oracle_contract(2)[OF project])
  have found: "lookup_path_collision leaf node next (cache t) (position z)
      (left z) (lp z) (right z) (rp z)\<noteq>None"
    if out: "((z,a,b),t)\<in>set_spmf (exec_gpv oracle
        (merkle_attack_gpv leaf node next position left lp right rp A) s)"
      and good: "a=root z" "b=root z" "length(lp z)=length(rp z)" "left z\<noteq>right z"
    for z a b t
  proof -
    have first: "lookup_path_certificate leaf node next (cache t) (root z)
        (position z) (left z) (lp z)"
      using merkle_attack_certificates(1)[OF keep lookup out] good by simp
    have second: "lookup_path_certificate leaf node next (cache t) (root z)
        (position z) (right z) (rp z)"
      using merkle_attack_certificates(2)[OF keep lookup out] good by simp
    show ?thesis using lookup_path_collision_complete[OF first second good(3,4) leaves] nodes
      by blast
  qed
  have run: "exec_gpv oracle
      (merkle_reduction_gpv leaf node next position left lp right rp A (cache s)) s =
    map_spmf (\<lambda>((z,a,b),t).
      (lookup_path_collision leaf node next (cache t) (position z)
        (left z) (lp z) (right z) (rp z),t))
      (exec_gpv oracle (merkle_attack_gpv leaf node next position left lp right rp A) s)"
    by (rule merkle_reduction_exec) (rule projected_cached_oracle_contract(1)[OF project])
  show ?thesis unfolding run measure_map_spmf
  by (rule measure_spmf.finite_measure_mono_AE)
     (use found in \<open>auto simp: vimage_def split: prod.splits\<close>)
qed

lemma merkle_reduction_sound:
  assumes project: "\<And>s k. map_spmf (\<lambda>(v,t). (v,cache t)) (oracle s k) =
      cached_oracle response (cache s) k"
    and out: "(Some(x,y),t)\<in>set_spmf (exec_gpv oracle
      (merkle_reduction_gpv leaf node next position left lp right rp A (cache s)) s)"
  shows "x\<noteq>y \<and> (\<exists>v. fmlookup (cache t) x=Some v \<and> fmlookup (cache t) y=Some v)"
proof -
  have run: "exec_gpv oracle
      (merkle_reduction_gpv leaf node next position left lp right rp A (cache s)) s =
    map_spmf (\<lambda>((z,a,b),t).
      (lookup_path_collision leaf node next (cache t) (position z)
        (left z) (lp z) (right z) (rp z),t))
      (exec_gpv oracle (merkle_attack_gpv leaf node next position left lp right rp A) s)"
    by (rule merkle_reduction_exec) (rule projected_cached_oracle_contract(1)[OF project])
  obtain z where found: "lookup_path_collision leaf node next (cache t) (position z)
    (left z) (lp z) (right z) (rp z)=Some(x,y)"
    using out unfolding run by auto
  show ?thesis using lookup_path_collision_sound[OF found] by blast
qed

end
