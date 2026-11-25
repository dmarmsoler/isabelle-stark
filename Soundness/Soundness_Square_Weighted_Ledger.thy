(*  Title:      Soundness_Square_Weighted_Ledger.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_Square_Weighted_Ledger
  imports Soundness_Square_Prefix_Budgets "Stark.FS_First_Root_Soundness"
begin

definition square_modulo_base :: "nat \<Rightarrow> nat \<Rightarrow> real" where
  "square_modulo_base F B = real ((F div 65472)*B + min B (F mod 65472)) / real F"

context soundness
begin

lemma fri_mca_scale64_log[simp]: "ceil_log 1024 = 10"
 by code_simp

lemma fri_mca_ten_indices: "{..<10::nat} = set [0,1,2,3,4,5,6,7,8,9]"
 by (auto simp: numeral_eq_Suc lessThan_Suc)

lemma fri_mca_scale64_support_threshold:
 assumes ep: "clength*scale=2^16" and qsize: "query_sample_space_size=65472"
 shows "fri_mca_support_threshold 10 fri_mca_quarter_radii = 49150"
 unfolding fri_mca_support_threshold_def fri_mca_ten_indices
   fri_mca_quarter_radii_def fri_canonical_domain_at_length ep qsize
   modulo_preimage_card_envelope_def
 by simp

lemma ro_mca_reference_semantic_base:
 assumes p: "powers=2" and sc: "scale=64" and m: "query_sample_space_size=65472"
   and dg: "maxDegree=1023" and roots: "length all_constraint_roots=1024"
 shows "trace_composition_padding_query_index_bound=33791"
proof -
 have interval: "{Suc 0..<2::nat} = {Suc 0}" by auto
 show ?thesis
   unfolding trace_composition_padding_query_index_bound_def
   unfolding trace_composition_query_index_bound_for_def
   unfolding query_agreement_bound_for_def
   unfolding fri_padded_degree_bound_def
   using p sc m dg roots by (simp add: interval)
qed

lemma ro_mca_reference_new_residual:
 assumes ep: "clength*scale=2^16" and qs: "query_sample_space_size=65472"
 shows "fri_mca_residual_index_bound 1023 fri_mca_quarter_radii 10581 = 54954"
 unfolding fri_mca_residual_index_bound_def fri_mca_scale64_log
   fri_mca_scale64_support_threshold[OF ep qs] fri_canonical_domain_at_length ep
 by (simp add: fri_mca_scale64_support_threshold[OF ep qs])

lemma square_weighted_residual_ledger:
  assumes schema: "spec=square_workload_spec clength a z"
    and geometry: "clength=1024" "scale=64" "powers=2"
  shows "(ro_mca_weighted_residual_power_sum 10581 10581 k) =
    square_modulo_base size 54953^k + 2*square_modulo_base size 54954^k"
proof -
  note md=square_workload_reference_metadata[OF schema geometry]
  have ep: "clength*scale=2^16" using geometry by simp
  have semantic: "mca_decoded_semantic_query_index_bound 10581 10581 = 54953"
    using ro_mca_reference_semantic_base[OF geometry(3,2) md(3,1,2)]
    by (simp add: mca_decoded_semantic_query_index_bound_def)
  note residual=ro_mca_reference_new_residual[OF ep md(3)]
  have branches: "fri_mca_residual_branch_bound 10581 True=54954"
    "fri_mca_residual_branch_bound 10581 False=54954"
    unfolding fri_mca_residual_branch_bound_def
    using geometry md residual by simp_all
  show ?thesis
    unfolding ro_mca_weighted_residual_power_sum_def cap_cost_def
      ro_mca_weighted_fri_base_def semantic branches
      query_raw_preimage_card_envelope_def md(3)
    by (simp add:  
      square_modulo_base_def algebra_simps)
qed

lemma square_fc_charge_closed:
  "fc_charge R n hcap = (5*real n*real hcap +
    5*real n*(real n-1)/2 + real n*real (card R)) / real size"
  proof (induction n arbitrary: hcap)
  case 0
  then show ?case by simp
next
  case (Suc n)
  show ?case
    unfolding fc_charge.simps Suc.IH
    apply (subst add_divide_distrib[symmetric])
    apply (rule arg_cong[where f="\<lambda>x::real. x / real size"])
    by (simp add: add_divide_distrib diff_divide_distrib algebra_simps)
qed

lemma square_weighted_regime:
  assumes schema: "spec=square_workload_spec clength a z"
    and geometry: "clength=1024" "scale=64" "powers=2"
  shows "ro_mca_weighted_parameter_regime 16"
  using square_budget_metadata[OF schema geometry] geometry rounds_positive
  unfolding ro_mca_weighted_parameter_regime_def ro_mca_parameter_regime_def
    fri_padded_degree_bound_def
  by (simp add: ceil_log_def floor_log_rec)

end

end
