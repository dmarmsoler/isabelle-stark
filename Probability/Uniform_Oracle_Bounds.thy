(*  Title:      Uniform_Oracle_Bounds.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Uniform_Oracle_Bounds
  imports
  "Evidence_Probability.State_Relation_Bounds"
begin

lemma spmf_uniform_projected_relation_budget:
 assumes finite: "finite U" and nonempty: "U \<noteq> {}"
   and projection: "\<And>s k. map_spmf (\<lambda>(v,t). (v,cache t)) (oracle s k) =
     cached_oracle (\<lambda>_. spmf_of_set U) (cache s) k"
   and fibers: "\<And>s k. fmlookup (cache s) k=None \<Longrightarrow>
     card {v\<in>U. fmap_relation_transition R (cache s) (fmupd k v (cache s))} \<le> b"
 shows "spmf_state_relation_budget R cache (real b / real (card U)) (\<lambda>s. oracle s k)"
 unfolding spmf_state_relation_budget_def
proof
 fix s
 have eq: "Sigma_Algebra.measure (measure_spmf (oracle s k))
     {out. fmap_relation_transition R (cache s) (cache (snd out))} =
   (if fmlookup (cache s) k=None then Sigma_Algebra.measure (measure_spmf (spmf_of_set U))
       {v. fmap_relation_transition R (cache s) (fmupd k v (cache s))} else 0)"
   using projected_cached_oracle_observation[where s=s and k=k and cache=cache and ?oracle="oracle"
     and response="\<lambda>_. spmf_of_set U"
     and P="\<lambda>v N. fmap_relation_transition R (cache s) N", OF projection[of s k]]
   by (auto split: option.splits)
 show "Sigma_Algebra.measure (measure_spmf (oracle s k))
     {out. fmap_relation_transition R (cache s) (cache (snd out))} \<le> real b / real (card U)"
 proof (cases "fmlookup (cache s) k=None")
   case True
   have card: "real (card (U \<inter> {v. fmap_relation_transition R (cache s) (fmupd k v (cache s))})) \<le> real b"
     using fibers[OF True] by (simp add: Int_def)
   show ?thesis unfolding eq if_P[OF True] measure_spmf_of_set
     by (rule divide_right_mono[OF card]) simp
 next
   case False
   show ?thesis by (simp only: eq if_not_P[OF False]) simp
 qed
qed


end
