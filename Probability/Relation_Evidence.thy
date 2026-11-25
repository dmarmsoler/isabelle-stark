(*  Title:      Relation_Evidence.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Relation_Evidence
  imports
  "Deterministic_Evidence.Finite_Map_Evidence" "Evidence_Probability.Cached_Oracle" "Evidence_Probability.Conditional_Probability"
begin

setup \<open>Sign.root_path #> Sign.add_path "SPMF_Relation_Evidence"\<close>

lemma cached_oracle_relation_transition:
  "measure (measure_spmf (cached_oracle response M k))
      {out. fmap_relation_transition R M (snd out)} =
    (if fmlookup M k=None then
      measure (measure_spmf (response k))
        {v. fmap_relation_transition R M (fmupd k v M)}
     else 0)"
  unfolding cached_oracle_def
  by (cases "fmlookup M k")
    (simp_all add: measure_map_spmf vimage_def split_def
      measure_spmf_return_spmf measure_return)

lemma spmf_relation_bind_bound:
  assumes nonneg: "0\<le>b"
    and head: "measure (measure_spmf p)
      {x. fmap_relation_transition R M (head_cache x)}\<le>a"
    and tail: "\<And>x. x\<in>set_spmf p \<Longrightarrow>
      measure (measure_spmf (k x))
        {y. fmap_relation_transition R (head_cache x) (final_cache y)}\<le>b"
  shows "measure (measure_spmf (bind_spmf p k))
    {y. fmap_relation_transition R M (final_cache y)}\<le>a+b"
  apply (rule spmf_event_bind_union_bound[
      where A="\<lambda>x. fmap_relation_transition R M (head_cache x)"
        and D="\<lambda>x y. fmap_relation_transition R (head_cache x) (final_cache y)",
      OF nonneg _ head])
  using fmap_relation_transition_split tail by auto

lemma spmf_relation_evidence_bound:
  assumes initially_inactive: "\<And>k v. \<not> fmap_relation_active R M k v"
    and evidence: "\<And>out. out\<in>set_spmf p \<Longrightarrow> E out \<Longrightarrow>
      \<exists>k v. fmap_relation_active R (cache out) k v"
    and accounting: "measure (measure_spmf p)
      {out. fmap_relation_transition R M (cache out)}\<le>C"
  shows "measure (measure_spmf p) {out. E out}\<le>C"
proof -
  have "measure (measure_spmf p) {out. E out}\<le>
      measure (measure_spmf p) {out. fmap_relation_transition R M (cache out)}"
    by (rule spmf_event_mono_on_support)
      (use evidence initially_inactive in \<open>auto simp: fmap_relation_transition_def\<close>)
  also have "...\<le>C" by (rule accounting)
  finally show ?thesis .
qed

text \<open>The full response/cache projection justifies value-sensitive observations.
An evidence event on a projected result retains its final-state guard.\<close>

lemma projected_cached_oracle_observation:
 assumes projection: "map_spmf (\<lambda>(v,t). (v,cache t)) (oracle s k) =
   cached_oracle response (cache s) k"
 shows "Sigma_Algebra.measure (measure_spmf (oracle s k))
     {out. P (fst out) (cache (snd out))} =
   (case fmlookup (cache s) k of
      None \<Rightarrow> Sigma_Algebra.measure (measure_spmf (response k)) {v. P v (fmupd k v (cache s))}
    | Some v \<Rightarrow> if P v (cache s) then 1 else 0)"
proof -
 have eq: "Sigma_Algebra.measure (measure_spmf (oracle s k))
     {out. P (fst out) (cache (snd out))} =
   Sigma_Algebra.measure (measure_spmf (cached_oracle response (cache s) k))
     {out. P (fst out) (snd out)}"
   unfolding projection[symmetric] by (simp add: measure_map_spmf vimage_def split_def)
 show ?thesis unfolding eq cached_oracle_def
   by (cases "fmlookup (cache s) k")
     (simp_all add: measure_map_spmf vimage_def split_def measure_spmf_return_spmf measure_return)
qed
lemma spmf_projected_guarded_evidence_bound:
 assumes projection: "map_spmf (map_prod f id) p = n"
   and evidence: "\<And>x t. (x,t)\<in>set_spmf n \<Longrightarrow> Bad x t \<Longrightarrow>
     \<exists>k v. fmap_relation_active R (cache t) k v"
   and guard: "\<And>x t. (x,t)\<in>set_spmf p \<Longrightarrow> Bad (f x) t \<Longrightarrow> G (cache t)"
   and initial: "\<And>k v. \<not> fmap_relation_active (fmap_guarded_relation G R) M k v"
   and accounting: "Sigma_Algebra.measure (measure_spmf p)
     {out. fmap_relation_transition (fmap_guarded_relation G R) M (cache (snd out))} \<le> C"
 shows "Sigma_Algebra.measure (measure_spmf p) {out. Bad (f (fst out)) (snd out)} \<le> C"
proof (rule spmf_relation_evidence_bound[OF initial _ accounting])
 fix out assume out: "out\<in>set_spmf p" and bad: "Bad (f (fst out)) (snd out)"
 have projected: "(f (fst out),snd out) \<in> set_spmf n"
   using imageI[OF out, where f="map_prod f id"]
   by (cases out) (simp add: projection[symmetric])
 obtain k v where "fmap_relation_active R (cache (snd out)) k v"
   using evidence[OF projected bad] by blast
 then show "\<exists>k v. fmap_relation_active (fmap_guarded_relation G R) (cache (snd out)) k v"
   using guard[of "fst out" "snd out"] out bad by (cases out) auto
qed

end
