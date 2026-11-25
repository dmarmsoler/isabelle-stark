(*  Title:      Adaptive_Replay_Reduction.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Adaptive_Replay_Reduction
imports "Oracle_Accounting.Logged_Oracle_Execution" "Evidence_Probability.Replay_Reduction"
begin

text \<open>The literal replay compiler and its single-execution representative have equal
result/state distributions under the cached replay contract. Their interaction caps
are stated separately. The verifier may adapt, sample privately, fail or diverge.\<close>

context includes lifting_syntax
begin
lemma exec_gpv_cong_invariant:
 fixes f g :: "'s \<Rightarrow> 'call \<Rightarrow> ('ret\<times>'s)spmf"
 assumes initial: "I s"
   and equal: "\<And>s k. I s \<Longrightarrow> f s k=g s k"
   and invariant: "\<And>s k y t. I s \<Longrightarrow> (y,t)\<in>set_spmf(g s k) \<Longrightarrow> I t"
 shows "exec_gpv f V s=exec_gpv g V s"
proof -
 have step: "(eq_onp I ===> (=) ===> rel_spmf (rel_prod (=) (eq_onp I))) f g"
 proof (intro rel_funI)
  fix u v :: 's and k l :: 'call assume uv: "eq_onp I u v" and kl: "k=l"
  have same: "f u k=g v l" using equal uv kl by (auto simp: eq_onp_def)
  show "rel_spmf (rel_prod (=) (eq_onp I)) (f u k) (g v l)"
    unfolding same by (rule rel_spmf_reflI)
      (use invariant uv in \<open>auto simp: eq_onp_def rel_prod_conv\<close>)
 qed
 have related: "rel_spmf (rel_prod (=) (eq_onp I)) (exec_gpv f V s) (exec_gpv g V s)"
   by (rule exec_gpv_parametric[THEN rel_funD, THEN rel_funD, THEN rel_funD, OF step])
      (simp_all add: gpv.rel_eq eq_onp_def initial)
 have "rel_spmf (=) (exec_gpv f V s) (exec_gpv g V s)"
   by (rule rel_spmf_mono[OF related]) (auto simp: rel_prod_conv eq_onp_def)
 then show ?thesis by (simp add: spmf_rel_eq)
qed
end

lemma adaptive_replay_collapse:
 assumes refl: "\<And>s. R s s"
   and trans: "\<And>s t u. R s t \<Longrightarrow> R t u \<Longrightarrow> R s u"
   and replay: "\<And>s x t u. (x,t)\<in>set_spmf(m s) \<Longrightarrow> R t u \<Longrightarrow> m u=return_spmf(x,u)"
   and extension: "\<And>x u k y v. (y,v)\<in>set_spmf(stage x u k) \<Longrightarrow> R u v"
 shows "bind_spmf (m s) (\<lambda>(_,t). exec_gpv
     (\<lambda>u k. bind_spmf (m u) (\<lambda>(x,v). stage x v k)) V t) =
   bind_spmf (m s) (\<lambda>(x,t). exec_gpv (stage x) V t)"
proof (rule bind_spmf_cong[OF HOL.refl])
 fix out assume out: "out\<in>set_spmf(m s)"
 obtain x t where pair: "out=(x,t)" by (cases out) auto
 have point: "exec_gpv (\<lambda>u k. bind_spmf(m u)(\<lambda>(x,v). stage x v k)) V t =
   exec_gpv(stage x)V t"
 proof (rule exec_gpv_cong_invariant[where I="R t", OF refl])
  fix u k assume tu: "R t u"
  show "bind_spmf(m u)(\<lambda>(x,v). stage x v k)=stage x u k"
    by (simp add: replay[OF out[unfolded pair] tu])
 next
  fix u k y v assume tu: "R t u" and step: "(y,v)\<in>set_spmf(stage x u k)"
  show "R t v" by (rule trans[OF tu extension[OF step]])
 qed
 show "(case out of (_,t) \<Rightarrow> exec_gpv (\<lambda>u k. bind_spmf (m u) (\<lambda>(x,v). stage x v k)) V t) =
   (case out of (x,t) \<Rightarrow> exec_gpv(stage x)V t)" by (simp add: pair point)
qed

lemma exec_gpv_inline_unit:
 "exec_gpv oracle (map_gpv fst id
   (inline (\<lambda>(_::unit) k. map_gpv (\<lambda>y. (y,())) id (stage k)) V ())) s =
   exec_gpv (\<lambda>s k. exec_gpv oracle (stage k) s) V s"
proof -
 let ?O = "\<lambda>(_,s) k. map_spmf (\<lambda>(y,t). (y,(),t)) (exec_gpv oracle (stage k) s)"
 have run: "exec_gpv ?O V ((),s)=
     map_spmf (\<lambda>(y,t). (y,(),t)) (exec_gpv (\<lambda>s k. exec_gpv oracle (stage k)s) V s)"
   by (rule exec_gpv_state_map[where f="\<lambda>s. ((),s)"])
      (simp add: split_def)
 show ?thesis
   by (simp add: exec_gpv_map_gpv_id exec_gpv_inline run
       spmf.map_comp o_def split_def run[unfolded split_def])
qed

definition replay_gpv where
 "replay_gpv P stage V = bind_gpv P (\<lambda>_. map_gpv fst id
   (inline (\<lambda>(_::unit) k. map_gpv (\<lambda>y. (y,())) id (bind_gpv P (\<lambda>x. stage x k))) V ()))"

definition single_gpv where
 "single_gpv P stage V = bind_gpv P (\<lambda>x. map_gpv fst id
   (inline (\<lambda>(_::unit) k. map_gpv (\<lambda>y. (y,())) id (stage x k)) V ()))"

lemma replay_gpv_execution:
 assumes fixed: "fixed_oracle_gpv P"
   and refl: "\<And>s. R s s"
   and trans: "\<And>s t u. R s t \<Longrightarrow> R t u \<Longrightarrow> R s u"
   and extension: "\<And>s k y t. (y,t)\<in>set_spmf(oracle s k) \<Longrightarrow> R s t"
   and replay: "\<And>s k y t u. (y,t)\<in>set_spmf(oracle s k) \<Longrightarrow> R t u \<Longrightarrow> oracle u k=return_spmf(y,u)"
 shows "exec_gpv oracle (replay_gpv P stage V) s = exec_gpv oracle (single_gpv P stage V) s"
 unfolding replay_gpv_def single_gpv_def exec_gpv_bind
   exec_gpv_inline_unit
proof (rule adaptive_replay_collapse[OF refl trans])
 fix s x t u assume out: "(x,t)\<in>set_spmf(exec_gpv oracle P s)" and tu: "R t u"
 show "exec_gpv oracle P u=return_spmf(x,u)"
   by (rule fixed_oracle_gpv_replay[OF fixed refl trans extension replay out tu])
next
 fix x u k y v assume out: "(y,v)\<in>set_spmf(exec_gpv oracle(stage x k)u)"
 show "R u v" by (rule exec_gpv_preserves_relation[OF refl trans extension out])
qed

lemma inline_uniform_queries:
 assumes bound: "interaction_bounded_by' (\<lambda>_. True) V n"
   and stages: "\<And>u k. interaction_bounded_by' (\<lambda>_. True) (G u k) r"
 shows "interaction_bounded_by' (\<lambda>_. True) (inline G V u) (n*r)"
proof -
 have "interaction_bounded_by (\<lambda>_. True) (inline G V u) (enat n * enat r)"
   by (rule interaction_bounded_by_inline[OF bound]) (use stages in auto)
 then show ?thesis by simp
qed

lemma replay_gpv_queries:
 assumes producer: "interaction_bounded_by' (\<lambda>_. True) P q"
   and verifier: "interaction_bounded_by' (\<lambda>_. True) V n"
   and stages: "\<And>x k. interaction_bounded_by' (\<lambda>_. True) (stage x k) r"
 shows "interaction_bounded_by' (\<lambda>_. True) (replay_gpv P stage V) (q+n*(q+r))"
 unfolding replay_gpv_def
proof (rule interaction_bounded_by_bind_uniform[OF producer])
 fix x
 show "interaction_bounded_by' (\<lambda>_. True)
   (map_gpv fst id (inline (\<lambda>(_::unit) k. map_gpv (\<lambda>y. (y,())) id
     (bind_gpv P (\<lambda>x. stage x k))) V ())) (n*(q+r))"
   by (rule interaction_bounded_by_map_gpv_id)
      (rule inline_uniform_queries[OF verifier],
       rule interaction_bounded_by_map_gpv_id,
       rule interaction_bounded_by_bind_uniform[OF producer stages])
qed

lemma single_gpv_queries:
 assumes producer: "interaction_bounded_by' (\<lambda>_. True) P q"
   and verifier: "interaction_bounded_by' (\<lambda>_. True) V n"
   and stages: "\<And>x k. interaction_bounded_by' (\<lambda>_. True) (stage x k) r"
 shows "interaction_bounded_by' (\<lambda>_. True) (single_gpv P stage V) (q+n*r)"
 unfolding single_gpv_def
proof (rule interaction_bounded_by_bind_uniform[OF producer])
 fix x
 show "interaction_bounded_by' (\<lambda>_. True)
   (map_gpv fst id (inline (\<lambda>(_::unit) k. map_gpv (\<lambda>y. (y,())) id (stage x k)) V ())) (n*r)"
   by (rule interaction_bounded_by_map_gpv_id)
      (rule inline_uniform_queries[OF verifier],
       rule interaction_bounded_by_map_gpv_id, rule stages)
qed

text \<open>This reduction separates local classification and probability budgets from
adaptive replay and native query accounting. The normalization premise is a full
SPMF equality, including None, rather than success-event inclusion.\<close>

theorem private_replay_reduction:
 assumes normalize: "bind_pmf D (\<lambda>T. exec_gpv oracle (single_gpv T stage V) s)=attack"
   and fixed: "\<And>T. T\<in>set_pmf D \<Longrightarrow> fixed_oracle_gpv T"
   and producer: "\<And>T. T\<in>set_pmf D \<Longrightarrow> interaction_bounded_by' (\<lambda>_. True) T q"
   and verifier: "interaction_bounded_by' (\<lambda>_. True) V n"
   and stages: "\<And>x k. interaction_bounded_by' (\<lambda>_. True) (stage x k) r"
   and refl: "\<And>s. R s s"
   and trans: "\<And>s t u. R s t \<Longrightarrow> R t u \<Longrightarrow> R s u"
   and extension: "\<And>s k y t. (y,t)\<in>set_spmf(oracle s k) \<Longrightarrow> R s t"
   and replay: "\<And>s k y t u. (y,t)\<in>set_spmf(oracle s k) \<Longrightarrow> R t u \<Longrightarrow> oracle u k=return_spmf(y,u)"
   and cover: "\<And>T out. T\<in>set_pmf D \<Longrightarrow> out\<in>set_pmf(exec_gpv oracle(replay_gpv T stage V)s) \<Longrightarrow>
     accept out \<Longrightarrow> \<exists>(E,c)\<in>set(ledger T). E out"
   and bounds: "\<And>T E c. T\<in>set_pmf D \<Longrightarrow> (E,c)\<in>set(ledger T) \<Longrightarrow>
     measure(measure_pmf(exec_gpv oracle(replay_gpv T stage V)s)){out. E out}\<le>c"
   and cost: "\<And>T. T\<in>set_pmf D \<Longrightarrow> sum_list(map snd(ledger T))\<le>epsilon"
 shows "measure(measure_pmf attack){out. accept out}\<le>epsilon"
   and "interaction_bounded_by' (\<lambda>_. True)
     (bind_gpv (lift_spmf(spmf_of_pmf D)) (\<lambda>T. replay_gpv T stage V)) (q+n*(q+r))"
   and "interaction_bounded_by' (\<lambda>_. True)
     (bind_gpv (lift_spmf(spmf_of_pmf D)) (\<lambda>T. single_gpv T stage V)) (q+n*r)"
   and "exec_gpv oracle
     (bind_gpv (lift_spmf(spmf_of_pmf D)) (\<lambda>T. replay_gpv T stage V)) s=attack"
proof -
 have project: "exec_gpv oracle(replay_gpv T stage V)s=exec_gpv oracle(single_gpv T stage V)s"
   if T: "T\<in>set_pmf D" for T
   by (rule replay_gpv_execution[OF fixed[OF T] refl trans extension replay])
 show "measure(measure_pmf attack){out. accept out}\<le>epsilon"
 proof (rule Replay_Reduction.private_reduction_from_events[where good=fixed_oracle_gpv
   and compiled="\<lambda>T. exec_gpv oracle(replay_gpv T stage V)s" and observe="\<lambda>out. out",
   OF normalize fixed])
  show "\<And>T. T\<in>set_pmf D \<Longrightarrow> map_pmf (\<lambda>x. x)(exec_gpv oracle(replay_gpv T stage V)s)=
      map_pmf (\<lambda>x. x)(exec_gpv oracle(single_gpv T stage V)s)" by (simp add: project)
  show "\<And>T out. T\<in>set_pmf D \<Longrightarrow> fixed_oracle_gpv T \<Longrightarrow>
    out\<in>set_pmf(exec_gpv oracle(replay_gpv T stage V)s) \<Longrightarrow> accept out \<Longrightarrow>
    \<exists>(E,c)\<in>set(ledger T). E out" by (auto intro: cover)
  show "\<And>T E c. T\<in>set_pmf D \<Longrightarrow> fixed_oracle_gpv T \<Longrightarrow> (E,c)\<in>set(ledger T) \<Longrightarrow>
    measure(measure_pmf(exec_gpv oracle(replay_gpv T stage V)s)){out. E out}\<le>c"
    by (rule bounds)
  show "\<And>T. T\<in>set_pmf D \<Longrightarrow> fixed_oracle_gpv T \<Longrightarrow> sum_list(map snd(ledger T))\<le>epsilon"
    by (rule cost)
 qed
 show "interaction_bounded_by' (\<lambda>_. True)
     (bind_gpv (lift_spmf(spmf_of_pmf D)) (\<lambda>T. replay_gpv T stage V)) (q+n*(q+r))"
   by (simp only: interaction_bounded_by_bind_lift_spmf set_spmf_spmf_of_pmf)
      (auto intro: replay_gpv_queries[OF producer verifier stages])
 show "interaction_bounded_by' (\<lambda>_. True)
     (bind_gpv (lift_spmf(spmf_of_pmf D)) (\<lambda>T. single_gpv T stage V)) (q+n*r)"
   by (simp only: interaction_bounded_by_bind_lift_spmf set_spmf_spmf_of_pmf)
      (auto intro: single_gpv_queries[OF producer verifier stages])
 show "exec_gpv oracle
     (bind_gpv (lift_spmf(spmf_of_pmf D)) (\<lambda>T. replay_gpv T stage V)) s=attack"
   by (simp only: exec_gpv_bind_lift_spmf bind_spmf_of_pmf project normalize
     cong: bind_pmf_cong)
qed

end
