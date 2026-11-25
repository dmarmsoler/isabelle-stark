(*  Title:      Soundness_FRI_Initial_Table_Transport.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_Initial_Table_Transport
  imports
  "Stark.Soundness_FRI_RO_Actual_Query_Composition_Candidate"
  "Stark.Soundness_FRI_Conditioned_Security_Bridge" "Stark.Soundness_FRI_Full_Cover_Domains"
begin

text \<open>Initial-table transport across supported cache extensions. The existing
qualified theorem names are retained for the conditioned and MCA clients.\<close>

setup \<open>Sign.root_path #> Sign.add_path "Soundness_FRI_Correlated_Agreement_Accepted_Chains"\<close>
context soundness
begin

lemma fri_mca_no_target_subset:
 assumes sub: "R \<subseteq> S"
   and none: "\<not> hash_map_new_output_hit (merkle_prefix_path_targets S s) s u"
 shows "\<not> hash_map_new_output_hit (merkle_prefix_path_targets R s) s u"
 using hash_map_new_output_hit_subset[OF merkle_prefix_path_targets_mono[OF sub]] none
 by blast

lemma fri_mca_builder_no_family_target:
 assumes roots: "set roots \<subseteq> set (staged_trace_fri_roots data) \<union> set (staged_composition_fri_roots data)"
   and none: "\<not> fri_checked_builder_merkle_target_hit data s u"
 shows "\<not> hash_map_new_output_hit (merkle_prefix_path_targets (set roots) s) s u"
 by (rule fri_mca_no_target_subset[OF roots])
    (use none in \<open>simp add: fri_checked_builder_merkle_target_hit_def fri_checked_builder_merkle_targets_def\<close>)

lemma fri_mca_table_common_extension:
 assumes su: "s \<le> u" and bu: "b \<le> u"
   and sno: "\<not> hash_map_new_output_hit (merkle_prefix_path_targets {rt} s) s u"
   and bno: "\<not> hash_map_new_output_hit (merkle_prefix_path_targets {rt} b) b u"
 shows "conceptual_table s rt n = conceptual_table b rt n"
 using conceptual_table_prefix_stable_if_no_target[OF su sno, of n]
       conceptual_table_prefix_stable_if_no_target[OF bu bno, of n] by simp

lemma fri_mca_trace_initial_table_transport:
 assumes pref: "prefix = (staged_trace_root data, [], hd (staged_trace_fri_roots data))"
   and active: "staged_trace_fri_roots data \<noteq> []"
   and pb: "prefix_state \<le> attacker_state" and bu: "attacker_state \<le> final_state"
   and clean: "\<not> hash_map_output_collision attacker_state"
   and no_prefix: "\<not> hash_map_new_output_hit
     (first_trace_fri_root_prefix_merkle_targets prefix prefix_state) prefix_state final_state"
   and no_builder: "\<not> fri_checked_builder_merkle_target_hit data attacker_state final_state"
 shows "first_trace_fri_root_prefix_first_table prefix prefix_state =
   conceptual_table attacker_state (staged_trace_fri_roots data ! 0)
     (length (fri_canonical_domain_at 0))"
proof -
 let ?rt = "hd (staged_trace_fri_roots data)"
 have pu: "prefix_state \<le> final_state" by (rule hash_ext_trans[OF pb bu])
 have pc: "\<not> hash_map_output_collision prefix_state"
   using hash_map_output_collision_mono[OF _ pb] clean by blast
 have pno: "\<not> hash_map_new_output_hit
     (merkle_prefix_path_targets {staged_trace_root data, ?rt} prefix_state)
     prefix_state final_state"
   using no_prefix unfolding pref first_trace_fri_root_prefix_merkle_targets_def
   by (simp add: pc)
 have pno1: "\<not> hash_map_new_output_hit (merkle_prefix_path_targets {?rt} prefix_state)
     prefix_state final_state"
   by (rule fri_mca_no_target_subset[OF _ pno]) auto
 have bno: "\<not> hash_map_new_output_hit
     (merkle_prefix_path_targets (set (staged_trace_fri_roots data)) attacker_state)
     attacker_state final_state"
   by (rule fri_mca_builder_no_family_target[OF _ no_builder]) auto
 have bno1: "\<not> hash_map_new_output_hit (merkle_prefix_path_targets {?rt} attacker_state)
     attacker_state final_state"
   by (rule fri_mca_no_target_subset[OF _ bno]) (use active in auto)
 have eq: "conceptual_table prefix_state ?rt (scale*clength) =
     conceptual_table attacker_state ?rt (scale*clength)"
   by (rule fri_mca_table_common_extension[OF pu bu pno1 bno1])
 show ?thesis
   unfolding pref first_trace_fri_root_prefix_first_table_def
   using eq active by (simp add: hd_conv_nth fri_canonical_domain_at_length mult.commute)
qed

lemma fri_mca_composition_initial_table_transport:
 assumes active: "staged_composition_fri_roots data \<noteq> []"
   and qb: "query_start \<le> attacker_state" and bu: "attacker_state \<le> final_state"
   and no_prefix: "\<not> hash_map_new_output_hit
     (ro_actual_query_composition_prefix_targets data query_start) query_start final_state"
   and no_builder: "\<not> fri_checked_builder_merkle_target_hit data attacker_state final_state"
 shows "ro_actual_query_composition_candidate data query_start =
   conceptual_table attacker_state (staged_composition_fri_roots data ! 0)
     (length (fri_canonical_domain_at 0))"
proof -
 let ?rt = "hd (staged_composition_fri_roots data)"
 have qu: "query_start \<le> final_state" by (rule hash_ext_trans[OF qb bu])
 have qno: "\<not> hash_map_new_output_hit (merkle_prefix_path_targets {?rt} query_start)
     query_start final_state"
   using no_prefix active unfolding ro_actual_query_composition_prefix_targets_def by simp
 have bno: "\<not> hash_map_new_output_hit
     (merkle_prefix_path_targets (set (staged_composition_fri_roots data)) attacker_state)
     attacker_state final_state"
   by (rule fri_mca_builder_no_family_target[OF _ no_builder]) auto
 have bno1: "\<not> hash_map_new_output_hit (merkle_prefix_path_targets {?rt} attacker_state)
     attacker_state final_state"
   by (rule fri_mca_no_target_subset[OF _ bno]) (use active in auto)
 have eq: "conceptual_table query_start ?rt (scale*clength) =
     conceptual_table attacker_state ?rt (scale*clength)"
   by (rule fri_mca_table_common_extension[OF qu bu qno bno1])
 show ?thesis unfolding ro_actual_query_composition_candidate_def
   using eq active by (simp add: hd_conv_nth fri_canonical_domain_at_length mult.commute)
qed
end
setup \<open>Sign.root_path #> Sign.add_path "Soundness_FRI_Initial_Table_Transport"\<close>
end
