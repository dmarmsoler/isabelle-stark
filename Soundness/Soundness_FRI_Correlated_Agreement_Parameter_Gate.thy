(*  Title:      Soundness_FRI_Correlated_Agreement_Parameter_Gate.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_Correlated_Agreement_Parameter_Gate
 imports
  "Stark.Soundness_FRI_Correlated_Agreement_Fold"
begin

context soundness
begin

definition fri_mca_quarter_radii :: "nat \<Rightarrow> nat"
where "fri_mca_quarter_radii i = length (fri_canonical_domain_at (Suc i)) div 4"

lemma fri_mca_quarter_layer_card:
 assumes ep: "clength*scale=2^N" and active: "i<ceil_log (Suc d)"
   and fit: "ceil_log (Suc d)\<le>N"
   and rate: "4*fri_padded_degree_bound d \<le> clength*scale"
 shows "card (fri_mca_online_bad_challenges d (fri_mca_quarter_radii i) i state rt)
     \<le> max 1 (2*fri_mca_quarter_radii i)"
proof -
 have iN: "i<N" using active fit by linarith
 have radius: "3*fri_mca_quarter_radii i +
   fri_degree_after (Suc i) (fri_padded_degree_bound d) <
     length (fri_canonical_domain_at (Suc i))"
   by (rule fri_mca_canonical_quarter_radius[OF ep active fit rate])
     (simp add: fri_mca_quarter_radii_def)
 show ?thesis by (rule fri_mca_online_bad_card[OF ep iN radius])
qed

end

end
