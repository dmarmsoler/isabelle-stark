(*  Title:      Replay_Reduction.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Replay_Reduction
imports "Evidence_Probability.Replay_Mixtures"
begin

text \<open>Private strategy mixtures and failure-sensitive observation reductions use native PMFs.
The local classification and event costs are supplied by the protocol.\<close>

lemma experiment_ledger_bound:
 assumes cover: "\<And>x. x\<in>set_pmf p \<Longrightarrow> A x \<Longrightarrow> \<exists>(E,c)\<in>set ledger. E x"
   and bounds: "\<And>E c. (E,c)\<in>set ledger \<Longrightarrow> measure (measure_pmf p) {x. E x}\<le>c"
 shows "measure (measure_pmf p) {x. A x}\<le>sum_list(map snd ledger)"
proof -
 have cover': "\<exists>i<length ledger. fst(ledger!i)x"
   if "x\<in>set_pmf p" "A x" for x
   using cover[OF that] by (fastforce simp: in_set_conv_nth)
 have "measure (measure_pmf p) {x. A x}\<le>
     measure (measure_pmf p) (\<Union>i<length ledger. {x. fst(ledger!i)x})"
   by (rule measure_pmf.finite_measure_mono_AE)
      (use cover' in \<open>auto simp: AE_measure_pmf_iff\<close>)
 also have "...\<le>(\<Sum>i<length ledger. measure (measure_pmf p) {x. fst(ledger!i)x})"
   by (rule measure_UNION_le) simp_all
 also have "...\<le>(\<Sum>i<length ledger. snd(ledger!i))"
   by (rule sum_mono) (auto intro: bounds)
 also have "...=sum_list(map snd ledger)"
   by (simp add: sum_list_sum_nth atLeast0LessThan)
 finally show ?thesis .
qed

lemma mixture_event_probability:
 "measure (measure_pmf(bind_pmf D f)) E =
   measure_pmf.expectation D (\<lambda>T. measure (measure_pmf(f T)) E)"
proof -
 have integrable: "integrable (measure_pmf D) (\<lambda>T. measure (measure_pmf(f T)) E)"
   by (rule measure_pmf.integrable_const_bound[where B=1])
      auto
 have eq: "ennreal(measure (measure_pmf(bind_pmf D f)) E)=
   nn_integral (measure_pmf D) (\<lambda>T. ennreal(measure (measure_pmf(f T)) E))"
   by (simp only: measure_pmf.emeasure_eq_measure[symmetric] emeasure_bind_pmf)
 show ?thesis
   using eq by (simp add: nn_integral_eq_integral integrable)
qed

lemma private_reduction_bound:
 assumes normalize: "bind_pmf D run=attack"
   and support: "\<And>T. T\<in>set_pmf D \<Longrightarrow> good T"
   and project: "\<And>T. T\<in>set_pmf D \<Longrightarrow> map_pmf observe(compiled T)=map_pmf observe(run T)"
   and bound: "\<And>T. T\<in>set_pmf D \<Longrightarrow> good T \<Longrightarrow>
     measure (measure_pmf(compiled T)) {out. accept(observe out)}\<le>epsilon"
 shows "measure (measure_pmf attack) {out. accept(observe out)}\<le>epsilon"
proof -
 have point: "measure (measure_pmf(run T)) {out. accept(observe out)}\<le>epsilon"
   if T: "T\<in>set_pmf D" for T
 proof -
  have "measure (measure_pmf(compiled T)) {out. accept(observe out)}=
      measure (measure_pmf(run T)) {out. accept(observe out)}"
    using arg_cong[OF project[OF T], where f="\<lambda>p. measure(measure_pmf p){out. accept out}"]
    by (simp add: vimage_def)
  then show ?thesis using bound[OF T support[OF T]] by simp
 qed
 show ?thesis unfolding normalize[symmetric] mixture_event_probability
   by (rule measure_pmf.integral_le_const)
      (auto simp: AE_measure_pmf_iff intro: point
       measure_pmf.integrable_const_bound[where B=1])
qed

lemma private_reduction_from_events:
 assumes normalize: "bind_pmf D run=attack"
   and support: "\<And>T. T\<in>set_pmf D \<Longrightarrow> good T"
   and project: "\<And>T. T\<in>set_pmf D \<Longrightarrow> map_pmf observe(compiled T)=map_pmf observe(run T)"
   and cover: "\<And>T out. T\<in>set_pmf D \<Longrightarrow> good T \<Longrightarrow> out\<in>set_pmf(compiled T) \<Longrightarrow>
     accept(observe out) \<Longrightarrow> \<exists>(E,c)\<in>set(ledger T). E out"
   and bounds: "\<And>T E c. T\<in>set_pmf D \<Longrightarrow> good T \<Longrightarrow> (E,c)\<in>set(ledger T) \<Longrightarrow>
     measure(measure_pmf(compiled T)){out. E out}\<le>c"
   and cost: "\<And>T. T\<in>set_pmf D \<Longrightarrow> good T \<Longrightarrow> sum_list(map snd(ledger T))\<le>epsilon"
 shows "measure(measure_pmf attack){out. accept(observe out)}\<le>epsilon"
proof (rule private_reduction_bound[OF normalize support project])
 fix T assume T: "T\<in>set_pmf D" and good: "good T"
 show "measure(measure_pmf(compiled T)){out. accept(observe out)}\<le>epsilon"
   by (rule order_trans[OF experiment_ledger_bound[OF cover[OF T good] bounds[OF T good]] cost[OF T good]])
qed

end
