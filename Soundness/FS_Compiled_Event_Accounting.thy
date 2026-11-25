(*  Title:      FS_Compiled_Event_Accounting.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory FS_Compiled_Event_Accounting
  imports
  "Stark.FS_Adaptive_Staged_Embedding" "Stark.FS_Probability_Accounting" "Stark.Soundness_Merkle_Prefix_Target_Staged" "Stark.Soundness_FRI_First_Root_RO_State_Relation" "Stark.Soundness_FRI_First_Root_RO_Security_Query_Bound"
begin

context soundness
begin

definition fs_map_event where
  "fs_map_event E out \<longleftrightarrow>
    (case out of None \<Rightarrow> False | Some(x,s) \<Rightarrow> E (HashMap s))"

lemma fs_map_event_as_state_event:
  "fs_map_event E = outcome_state_event False (\<lambda>s. E (HashMap s))"
  by (rule ext) (simp add: fs_map_event_def outcome_state_event_def
    split: option.splits prod.splits)

lemma fs_map_event_compile:
  assumes "fs_fixed P" "fs_query_bound Q P"
  shows "wp_event (ro_absorb_checked_staged_security_experiment (fs_compile_replay A P))
      (fs_map_event E) adversary_initial_state =
    wp_event (fs_security_experiment P) (fs_map_event E) adversary_initial_state"
  using fs_compile_replay_event[OF assms, where A=A and base=adversary_initial_state
    and E="fs_map_event E"]
  by (simp add: fs_map_event_def[abs_def]
    verifier_state_from_adversary_def adversary_initial_state_def)

lemma fs_map_event_witness_erase:
  "wp_event (ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses A)
      (fs_map_event E) s =
    wp_event (ro_absorb_checked_staged_security_experiment A) (fs_map_event E) s"
  by (simp only: fs_map_event_as_state_event wp_ro_security_with_first_root_state_event)

lemma fs_final_collision_as_map:
  "final_hash_collision_event out =
    fs_map_event (\<lambda>M. hash_map_output_collision (channel_for_hash_map M)) out"
  by (auto simp: fs_map_event_def final_hash_collision_event_def
    hash_map_output_collision_def channel_for_hash_map_def
    split: option.splits prod.splits)

lemma fs_initial_target_as_map:
  "hash_new_output_hit_event B adversary_initial_state out =
    fs_map_event (\<lambda>M. hash_map_new_output_hit B adversary_initial_state
      (channel_for_hash_map M)) out"
  by (auto simp: fs_map_event_def hash_new_output_hit_event_def
    hash_map_new_output_hit_def hash_map_output_values_def channel_for_hash_map_def
    split: option.splits prod.splits)

lemma fs_direct_final_collision:
  assumes "fs_query_bound Q P"
  shows "wp_event (fs_security_experiment P) final_hash_collision_event adversary_initial_state \<le>
    hash_collision_budget_value 0 (fs_direct_hash_budget Q)"
proof -
  have event: "hash_new_collision_event adversary_initial_state = final_hash_collision_event"
    by (rule ext)
      (auto simp: hash_new_collision_event_def final_hash_collision_event_def
        hash_map_new_output_collision_def
        split: option.splits prod.splits)
  show ?thesis using fs_direct_new_collision[OF assms] by (simp only: event)
qed

lemma fs_compiled_final_collision:
  assumes "fs_fixed P" "fs_query_bound Q P"
  shows "wp_event
    (ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses
      (fs_compile_replay A P)) final_hash_collision_event adversary_initial_state \<le>
    hash_collision_budget_value 0 (fs_direct_hash_budget Q)"
proof -
  have transport: "wp_event
    (ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses
      (fs_compile_replay A P)) final_hash_collision_event adversary_initial_state =
    wp_event (fs_security_experiment P) final_hash_collision_event adversary_initial_state"
    by (simp add: fs_final_collision_as_map[abs_def] fs_map_event_witness_erase
      fs_map_event_compile[OF assms])
  show ?thesis unfolding transport by (rule fs_direct_final_collision[OF assms(2)])
qed

lemma fs_compiled_initial_target:
  assumes "fs_fixed P" "fs_query_bound Q P"
  shows "wp_event
    (ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses
      (fs_compile_replay A P))
    (hash_new_output_hit_event B adversary_initial_state) adversary_initial_state \<le>
    hash_target_budget_value B (fs_direct_hash_budget Q)"
proof -
  have transport: "wp_event
    (ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses
      (fs_compile_replay A P))
    (hash_new_output_hit_event B adversary_initial_state) adversary_initial_state =
    wp_event (fs_security_experiment P)
      (hash_new_output_hit_event B adversary_initial_state) adversary_initial_state"
    by (simp add: fs_initial_target_as_map[abs_def] fs_map_event_witness_erase
      fs_map_event_compile[OF assms])
  show ?thesis unfolding transport by (rule fs_direct_fixed_target[OF assms(2)])
qed

end

end
