(*  Title:      FS_Builder_Witness_Accounting.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory FS_Builder_Witness_Accounting
 imports
  "Stark.FS_Builder_Accounting" "Stark.Soundness_Merkle_Prefix_Target_Staged" "Stark.Soundness_FRI_First_Root_RO_Prequery_Bridge"
begin

context soundness
begin



lemma fs_builder_witness_adaptive:
 assumes "fs_fixed P" "fs_query_bound Q P"
 shows "adaptive_hash_query_budget (fs_builder_fresh_budget Q)
   (ro_checked_staged_transcript_program_with_first_root_and_query_witnesses
     (fs_compile_replay A P))"
 by (rule adaptive_hash_query_budget_of_projection[OF
   first_root_transcript_projection[unfolded split_def] fs_compiled_builder_adaptive[OF assms]])

lemma fs_builder_witness_range_target_collision_budget:
  assumes fixed: "fs_fixed P" and bound: "fs_query_bound Q P"
  shows "hash_range_budget (fs_builder_fresh_budget Q)
      (ro_checked_staged_transcript_program_with_first_root_and_query_witnesses(fs_compile_replay A P)) \<and>
    hash_target_program B (fs_builder_fresh_budget Q)
      (ro_checked_staged_transcript_program_with_first_root_and_query_witnesses(fs_compile_replay A P)) \<and>
    hash_collision_budget (fs_builder_fresh_budget Q)
      (ro_checked_staged_transcript_program_with_first_root_and_query_witnesses(fs_compile_replay A P))"
  by (rule hash_range_target_collision_budget_of_projection[OF
    first_root_transcript_projection[unfolded split_def]
    fs_compiled_builder_range_target_collision_budget[OF fixed bound]])

lemma fs_builder_witness_domain:
 assumes fixed: "fs_fixed P" and bound: "fs_query_bound Q P"
   and outcome: "Some (((prefix,prefix_state),data,query_start,raws,query_states),t)
     \<in>set_pmf((ro_checked_staged_transcript_program_with_first_root_and_query_witnesses
       (fs_compile_replay A P)) adversary_initial_state)"
   and clean: "\<not>hash_map_output_collision t"
 shows "card(fmdom'(HashMap t))\<le>fs_builder_fresh_budget Q"
proof -
  have range: "hash_range_budget (fs_builder_fresh_budget Q)
    (ro_checked_staged_transcript_program_with_first_root_and_query_witnesses(fs_compile_replay A P))"
    using fs_builder_witness_range_target_collision_budget[OF fixed bound, where B="{}"] by blast
  have outputs: "card(hash_map_output_values t) \<le> fs_builder_fresh_budget Q"
    using hash_range_budget_outcome[OF range outcome]
    unfolding adversary_initial_state_def hash_map_output_values_def by simp
  show ?thesis
    by (rule order_trans[OF card_fmdom_le_hash_map_output_values_if_no_collision[OF clean] outputs])
qed

lemma fs_builder_witness_relation:
 assumes "fs_fixed P" "fs_query_bound Q P"
   and steps: "\<And>M x. fmlookup M x=None \<Longrightarrow>
     card {y. hash_state_relation_transition R M (fmupd x y M)} \<le> b"
 shows "wp_event
   (ro_checked_staged_transcript_program_with_first_root_and_query_witnesses
     (fs_compile_replay A P))
   (hash_state_relation_transition_event R (HashMap adversary_initial_state))
   adversary_initial_state \<le> real(fs_builder_fresh_budget Q*b)/real size"
by (rule adaptive_hash_query_budget_relation_bound[
   OF fs_builder_witness_adaptive[OF assms(1,2)] steps])







lemma fs_builder_witness_collision:
 assumes fixed: "fs_fixed P" and bound: "fs_query_bound Q P"
 shows "wp_event
   (ro_checked_staged_transcript_program_with_first_root_and_query_witnesses
     (fs_compile_replay A P)) final_hash_collision_event adversary_initial_state \<le>
   hash_collision_budget_value 0 (fs_builder_fresh_budget Q)"
  using fs_builder_witness_range_target_collision_budget[OF fixed bound, where B="{}"]
    adversary_initial_state_no_output_collision
  unfolding hash_collision_budget_def hash_new_collision_event_def final_hash_collision_event_def
    hash_map_new_output_collision_def
  by fastforce

lemma fs_builder_witness_target:
 assumes fixed: "fs_fixed P" and bound: "fs_query_bound Q P"
 shows "wp_event
   (ro_checked_staged_transcript_program_with_first_root_and_query_witnesses
     (fs_compile_replay A P))
   (hash_new_output_hit_event B adversary_initial_state) adversary_initial_state \<le>
   hash_target_budget_value B (fs_builder_fresh_budget Q)"
  using fs_builder_witness_range_target_collision_budget[OF fixed bound]
  unfolding hash_target_program_def hash_target_budget_def by blast

end

end
