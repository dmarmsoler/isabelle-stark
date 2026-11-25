(*  Title:      Oracle_Replay.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Oracle_Replay
  imports
  "CryptHOL.Generative_Probabilistic_Value" "Evidence_Probability.Uniform_Oracle_Bounds"
begin

setup \<open>Sign.root_path #> Sign.add_path "GPV_Deterministic_Replay"\<close>

inductive fixed_oracle_gpv :: "('a,'q,'r) gpv \<Rightarrow> bool" where
  Return: "fixed_oracle_gpv (Done x)"
| Fail: "fixed_oracle_gpv Fail"
| Query: "(\<And>y. fixed_oracle_gpv (k y)) \<Longrightarrow> fixed_oracle_gpv (Pause q k)"

lemma fixed_oracle_gpv_map:
  "fixed_oracle_gpv P \<Longrightarrow> fixed_oracle_gpv (map_gpv f id P)"
  by (induction rule: fixed_oracle_gpv.induct)
     (auto simp: o_def intro: fixed_oracle_gpv.intros)

lemma exec_gpv_preserves_relation:
  assumes refl: "\<And>s. R s s"
    and trans: "\<And>s t u. R s t \<Longrightarrow> R t u \<Longrightarrow> R s u"
    and step: "\<And>s q y t. (y,t) \<in> set_spmf (oracle s q) \<Longrightarrow> R s t"
    and out: "(x,t) \<in> set_spmf (exec_gpv oracle P s)"
  shows "R s t"
proof -
  interpret invariant: callee_invariant_on "oracle" "R s" "\<I>_full"
    by unfold_locales (auto intro: trans step)
  show ?thesis
    by (rule invariant.exec_gpv_invariant[OF out refl]) simp
qed

lemma fixed_oracle_gpv_replay:
  assumes fixed: "fixed_oracle_gpv P"
    and refl: "\<And>s. R s s"
    and trans: "\<And>s t u. R s t \<Longrightarrow> R t u \<Longrightarrow> R s u"
    and extends: "\<And>s q y t. (y,t) \<in> set_spmf (oracle s q) \<Longrightarrow> R s t"
    and replay: "\<And>s q y t u. (y,t) \<in> set_spmf (oracle s q) \<Longrightarrow>
      R t u \<Longrightarrow> oracle u q = return_spmf (y,u)"
    and out: "(x,t) \<in> set_spmf (exec_gpv oracle P s)"
    and extension: "R t u"
  shows "exec_gpv oracle P u = return_spmf (x,u)"
  using fixed out extension
proof (induction arbitrary: s x t u rule: fixed_oracle_gpv.induct)
  case (Return y)
  then show ?case by simp
next
  case Fail
  then show ?case by simp
next
  case (Query k q)
  obtain y v where head: "(y,v) \<in> set_spmf (oracle s q)"
    and tail: "(x,t) \<in> set_spmf (exec_gpv oracle (k y) v)"
    using Query.prems(1) by auto
  have vt: "R v t"
    by (rule exec_gpv_preserves_relation[OF refl trans extends tail])
  have vu: "R v u" by (rule trans[OF vt Query.prems(2)])
  show ?case
    by (simp add: replay[OF head vu] Query.IH[OF tail Query.prems(2)])
qed


section \<open>Cached-oracle execution bounds\<close>

text \<open>The projection preserves both the response and the cache. Other client state
  fields are unrestricted. Growth bounds concern supported successful executions;
  the probability bound counts a first new target output relative to the initial cache.\<close>

lemma projected_cached_oracle_outcome:
  assumes project: "\<And>s k. map_spmf (\<lambda>(v,t). (v,cache t)) (oracle s k) =
      cached_oracle response (cache s) k"
    and out: "(v,t) \<in> set_spmf (oracle s k)"
  shows "(v,cache t) \<in> set_spmf (cached_oracle response (cache s) k)"
  using imageI[OF out, of "\<lambda>(v,t). (v,cache t)"]
  by (simp only: set_map_spmf[symmetric] project split_conv)

lemma gpv_cached_oracle_new_keys_bound:
  assumes project: "\<And>s k. map_spmf (\<lambda>(v,t). (v,cache t)) (oracle s k) =
      cached_oracle response (cache s) k"
    and bound: "interaction_bounded_by' (\<lambda>_. True) P q"
    and out: "(x,t) \<in> set_spmf (exec_gpv oracle P s)"
  shows "card (fmdom' (cache t) - fmdom' (cache s)) \<le> q"
proof -
  have step: "\<And>u k v z. (v,z) \<in> set_spmf (oracle u k) \<Longrightarrow>
      card (fmdom' (cache z) - fmdom' (cache s))
      \<le> Suc (card (fmdom' (cache u) - fmdom' (cache s)))"
    by (rule cached_oracle_new_keys_step,
        rule projected_cached_oracle_outcome[OF project]) assumption
  have "card (fmdom' (cache t) - fmdom' (cache s))
      \<le> q + card (fmdom' (cache s) - fmdom' (cache s))"
    by (rule oi_True.interaction_bounded_by'_exec_gpv_count[OF bound out,
        where count="\<lambda>u. card (fmdom' (cache u) - fmdom' (cache s))"])
      (use step in auto)
  then show ?thesis by simp
qed

lemma gpv_cached_oracle_range_bound:
  assumes project: "\<And>s k. map_spmf (\<lambda>(v,t). (v,cache t)) (oracle s k) =
      cached_oracle response (cache s) k"
    and bound: "interaction_bounded_by' (\<lambda>_. True) P q"
    and out: "(x,t) \<in> set_spmf (exec_gpv oracle P s)"
  shows "card (fmran' (cache t)) \<le> card (fmran' (cache s)) + q"
proof -
  have step: "\<And>s k v t. (v,t) \<in> set_spmf (oracle s k) \<Longrightarrow>
      card (fmran' (cache t)) \<le> Suc (card (fmran' (cache s)))"
    by (rule cached_oracle_range_step,
        rule projected_cached_oracle_outcome[OF project]) assumption
  have "card (fmran' (cache t)) \<le> q + card (fmran' (cache s))"
    by (rule oi_True.interaction_bounded_by'_exec_gpv_count[OF bound out,
          where count="\<lambda>t. card (fmran' (cache t))"])
       (use step in auto)
  then show ?thesis by (simp add: add.commute)
qed

lemma projected_cached_oracle_first_hit_bound:
  assumes project: "\<And>s k. map_spmf (\<lambda>(v,t). (v,cache t)) (oracle s k) =
      cached_oracle response (cache s) k"
    and good: "\<not> fmap_new_output B M (cache s)" and nonneg: "0 \<le> c"
    and response: "Sigma_Algebra.measure (measure_spmf (response k)) B \<le> c"
  shows "Sigma_Algebra.measure (measure_spmf (oracle s k))
    {out. fmap_new_output B M (cache (snd out))} \<le> c"
proof -
  have eq: "Sigma_Algebra.measure (measure_spmf (cached_oracle response (cache s) k))
      {out. fmap_new_output B M (snd out)} =
      Sigma_Algebra.measure (measure_spmf (oracle s k))
      {out. fmap_new_output B M (cache (snd out))}"
    unfolding project[symmetric]
    by (simp add: measure_map_spmf vimage_def split_def)
  show ?thesis
    using cached_oracle_first_hit_bound[where response=response and k=k, OF good nonneg response] by (simp only: eq)
qed

lemma gpv_cached_oracle_target_bound:
  assumes project: "\<And>s k. map_spmf (\<lambda>(v,t). (v,cache t)) (oracle s k) =
      cached_oracle response (cache s) k"
    and bound: "interaction_bounded_by' (\<lambda>_. True) P q"
    and nonneg: "0 \<le> c"
    and response: "\<And>k. Sigma_Algebra.measure (measure_spmf (response k)) B \<le> c"
  shows "Sigma_Algebra.measure (measure_spmf (exec_gpv oracle P s))
    {out. fmap_new_output B (cache s) (cache (snd out))} \<le> c * q"
proof -
  have step: "\<And>t k. \<not> fmap_new_output B (cache s) (cache t) \<Longrightarrow>
      spmf (map_spmf (fmap_new_output B (cache s) \<circ> cache \<circ> snd) (oracle t k)) True \<le> c"
    using projected_cached_oracle_first_hit_bound[OF project _ nonneg response]
    by (simp add: spmf_map vimage_def o_def)
  have native: "ennreal (spmf (map_spmf (fmap_new_output B (cache s) \<circ> cache \<circ> snd)
      (exec_gpv oracle P s)) True) \<le> ennreal c * ennreal_of_enat (enat q)"
    by (rule Generative_Probabilistic_Value.interaction_bounded_by_exec_gpv_bad_count[
      where count="\<lambda>_. 0" and ?consider="\<lambda>_. True" and ?\<I>="\<I>_full"])
       (use bound nonneg step in \<open>auto simp: o_def\<close>)
  have "spmf (map_spmf (fmap_new_output B (cache s) \<circ> cache \<circ> snd)
      (exec_gpv oracle P s)) True \<le> c * q"
    using native nonneg
    by (simp add: ennreal_real_conv_ennreal_of_enat[symmetric] ennreal_mult[symmetric]
      del: ennreal_of_enat_enat)
  then show ?thesis by (simp add: spmf_map vimage_def o_def)
qed


subsection \<open>Accumulated relation events\<close>

lemma gpv_state_relation_budget:
  assumes bound: "interaction_bounded_by' (\<lambda>_. True) P q"
    and nonneg: "0 \<le> c"
    and calls: "\<And>key. spmf_state_relation_budget R cache c (\<lambda>s. oracle s key)"
  shows "spmf_state_relation_budget R cache (c * q) (exec_gpv oracle P)"
  unfolding spmf_state_relation_budget_def
proof
  fix s
  have step: "\<And>t key. \<not> fmap_relation_transition R (cache s) (cache t) \<Longrightarrow>
      spmf (map_spmf (fmap_relation_transition R (cache s) \<circ> cache \<circ> snd)
        (oracle t key)) True \<le> c"
  proof -
    fix t key
    assume good: "\<not> fmap_relation_transition R (cache s) (cache t)"
    have "Sigma_Algebra.measure (measure_spmf (oracle t key))
        {out. fmap_relation_transition R (cache s) (cache (snd out))} \<le>
      Sigma_Algebra.measure (measure_spmf (oracle t key))
        {out. fmap_relation_transition R (cache t) (cache (snd out))}"
      by (rule spmf_event_mono_on_support)
         (use good fmap_relation_transition_split in blast)
    also have "... \<le> c"
      using calls unfolding spmf_state_relation_budget_def by blast
    finally show "spmf (map_spmf
        (fmap_relation_transition R (cache s) \<circ> cache \<circ> snd) (oracle t key)) True \<le> c"
      by (simp add: spmf_map vimage_def o_def)
  qed
  have native: "ennreal (spmf (map_spmf
      (fmap_relation_transition R (cache s) \<circ> cache \<circ> snd)
      (exec_gpv oracle P s)) True) \<le> ennreal c * ennreal_of_enat (enat q)"
    by (rule Generative_Probabilistic_Value.interaction_bounded_by_exec_gpv_bad_count[
      where count="\<lambda>_. 0" and ?consider="\<lambda>_. True" and ?\<I>="\<I>_full"])
       (use bound nonneg step in \<open>auto simp: o_def\<close>)
  have "spmf (map_spmf (fmap_relation_transition R (cache s) \<circ> cache \<circ> snd)
      (exec_gpv oracle P s)) True \<le> c * q"
    using native nonneg
    by (simp add: ennreal_real_conv_ennreal_of_enat[symmetric] ennreal_mult[symmetric]
      del: ennreal_of_enat_enat)
  then show "Sigma_Algebra.measure (measure_spmf (exec_gpv oracle P s))
      {out. fmap_relation_transition R (cache s) (cache (snd out))} \<le> c * q"
    by (simp add: spmf_map vimage_def o_def)
qed

text \<open>Uniform fresh responses and cache-dependent evidence are combined through
native CryptHOL interaction accounting. Cached calls retain their observed
answer and cache; the program may use private sampling and failure.\<close>

lemma gpv_uniform_relation_budget:
 assumes finite: "finite U" and nonempty: "U \<noteq> {}"
   and projection: "\<And>s k. map_spmf (\<lambda>(v,t). (v,cache t)) (oracle s k) =
     cached_oracle (\<lambda>_. spmf_of_set U) (cache s) k"
   and bound: "interaction_bounded_by' (\<lambda>_. True) P q"
   and fibers: "\<And>M k. fmlookup M k=None \<Longrightarrow>
     card {v\<in>U. fmap_relation_transition R M (fmupd k v M)} \<le> b"
 shows "spmf_state_relation_budget R cache ((real b / real (card U)) * q) (exec_gpv oracle P)"
 by (rule gpv_state_relation_budget[OF bound])
    (auto intro: spmf_uniform_projected_relation_budget[OF finite nonempty projection fibers])
lemma gpv_guarded_relation_budget:
 fixes U :: "'v set" and cache :: "'s \<Rightarrow> ('k,'v) fmap"
 assumes finite: "finite U" and nonempty: "U \<noteq> {}"
   and projection: "\<And>s k. map_spmf (\<lambda>(v,t). (v,cache t)) (oracle s k) =
     cached_oracle (\<lambda>_. spmf_of_set U) (cache s) k"
   and bound: "interaction_bounded_by' (\<lambda>_. True) P q"
   and backward: "\<And>M k v. fmlookup M k=None \<Longrightarrow> v\<in>U \<Longrightarrow> G (fmupd k v M) \<Longrightarrow> G M"
   and direct: "\<And>M k. fmlookup M k=None \<Longrightarrow> G M \<Longrightarrow>
     card {v\<in>U. fmap_relation_direct R M k v} \<le> b"
   and drift: "\<And>M k. fmlookup M k=None \<Longrightarrow> G M \<Longrightarrow>
     {v\<in>U. fmap_relation_drift R M k v} \<subseteq> T M k"
   and targets: "\<And>M k. finite (T M k)"
   and cap: "\<And>M k. fmlookup M k=None \<Longrightarrow> G M \<Longrightarrow> card (T M k) \<le> d"
 shows "spmf_state_relation_budget (fmap_guarded_relation G R) cache
   ((real (b+d) / real (card U)) * q) (exec_gpv oracle P)"
proof (rule gpv_uniform_relation_budget[OF finite nonempty projection bound])
 fix M :: "('k,'v) fmap" and k :: "'k"
 assume fresh: "fmlookup M k=None"
 show "card {v\<in>U. fmap_relation_transition (fmap_guarded_relation G R) M (fmupd k v M)} \<le> b+d"
   by (rule fmap_guarded_transition_target_card[where G=G and R=R and U=U and M=M
     and k=k and T="T M k", OF finite backward[OF fresh] direct[OF fresh]
     drift[OF fresh] targets cap[OF fresh]])
qed

lemma interaction_bounded_by_bind_uniform:
 assumes head: "interaction_bounded_by' (\<lambda>_. True) P q"
   and tail: "\<And>x. interaction_bounded_by' (\<lambda>_. True) (G x) r"
 shows "interaction_bounded_by' (\<lambda>_. True) (bind_gpv P G) (q+r)"
proof -
 have "interaction_bounded_by (\<lambda>_. True) (bind_gpv P G)
     (enat q + (SUP x\<in>results'_gpv P. enat r))"
   by (rule interaction_bounded_by_bindI[OF head]) (rule tail)
 then show ?thesis
   by (rule interaction_bounded_by_mono)
      (simp only: plus_enat_simps(1)[symmetric]; rule add_left_mono; rule SUP_least; simp)
qed

lemma fixed_oracle_gpv_replay_collapse:
 assumes fixed: "fixed_oracle_gpv P"
   and refl: "\<And>s. R s s"
   and trans: "\<And>s t u. R s t \<Longrightarrow> R t u \<Longrightarrow> R s u"
   and extends: "\<And>s q y t. (y,t)\<in>set_spmf (oracle s q) \<Longrightarrow> R s t"
   and replay: "\<And>s q y t u. (y,t)\<in>set_spmf (oracle s q) \<Longrightarrow>
     R t u \<Longrightarrow> oracle u q = return_spmf (y,u)"
 shows "exec_gpv oracle (bind_gpv P (\<lambda>x. bind_gpv P (\<lambda>_. G x))) s =
   exec_gpv oracle (bind_gpv P G) s"
 unfolding exec_gpv_bind
proof (rule bind_spmf_cong[OF HOL.refl])
 fix out assume out: "out\<in>set_spmf (exec_gpv oracle P s)"
 obtain x t where pair: "out=(x,t)" by (cases out) auto
 have again: "exec_gpv oracle P t=return_spmf (x,t)"
   by (rule fixed_oracle_gpv_replay[OF fixed refl trans extends replay out[unfolded pair] refl])
 show "(case out of (x,t) \<Rightarrow> bind_spmf (exec_gpv oracle P t)
     (\<lambda>(_,u). exec_gpv oracle (G x) u)) =
   (case out of (x,t) \<Rightarrow> exec_gpv oracle (G x) t)"
   by (simp add: pair again)
qed

lemma fixed_oracle_gpv_replay_compiler:
 assumes fixed: "fixed_oracle_gpv P"
   and refl: "\<And>s. R s s"
   and trans: "\<And>s t u. R s t \<Longrightarrow> R t u \<Longrightarrow> R s u"
   and extends: "\<And>s q y t. (y,t)\<in>set_spmf (oracle s q) \<Longrightarrow> R s t"
   and replay: "\<And>s q y t u. (y,t)\<in>set_spmf (oracle s q) \<Longrightarrow>
     R t u \<Longrightarrow> oracle u q = return_spmf (y,u)"
   and head: "interaction_bounded_by' (\<lambda>_. True) P q"
   and tail: "\<And>x. interaction_bounded_by' (\<lambda>_. True) (G x) r"
 shows "exec_gpv oracle (bind_gpv P (\<lambda>x. bind_gpv P (\<lambda>_. G x))) s =
     exec_gpv oracle (bind_gpv P G) s"
   and "interaction_bounded_by' (\<lambda>_. True) (bind_gpv P G) (q+r)"
   and "interaction_bounded_by' (\<lambda>_. True)
     (bind_gpv P (\<lambda>x. bind_gpv P (\<lambda>_. G x))) (2*q+r)"
proof -
 show "exec_gpv oracle (bind_gpv P (\<lambda>x. bind_gpv P (\<lambda>_. G x))) s =
     exec_gpv oracle (bind_gpv P G) s"
   by (rule fixed_oracle_gpv_replay_collapse[OF fixed refl trans extends replay])
 show "interaction_bounded_by' (\<lambda>_. True) (bind_gpv P G) (q+r)"
   by (rule interaction_bounded_by_bind_uniform[OF head tail])
 have "interaction_bounded_by' (\<lambda>_. True)
     (bind_gpv P (\<lambda>x. bind_gpv P (\<lambda>_. G x))) (q+(q+r))"
   by (rule interaction_bounded_by_bind_uniform[OF head])
      (rule interaction_bounded_by_bind_uniform[OF head tail])
 then show "interaction_bounded_by' (\<lambda>_. True)
     (bind_gpv P (\<lambda>x. bind_gpv P (\<lambda>_. G x))) (2*q+r)" by (simp add: mult_2 add.assoc)
qed

end
