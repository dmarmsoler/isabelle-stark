(*  Title:      Soundness_Oracle_Merkle.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_Oracle_Merkle
  imports
  "Stark.Soundness_Merkle" "Stark.Soundness_Oracle_Target"
begin

context soundness
begin

definition hash_map_new_output_collision_bad
  :: "('f, 'a) protocol_channel_scheme \<Rightarrow>
      (unit list \<times> ('f, 'a) protocol_channel_scheme) option \<Rightarrow> bool"
  where
    "hash_map_new_output_collision_bad s out \<longleftrightarrow>
      accepted out \<and>
      (\<exists>result final_state.
        out = Some (result, final_state) \<and>
        hash_map_new_output_collision s final_state)"

lemma hash_map_new_output_collision_bad_imp_hash_new_collision_event:
  assumes "hash_map_new_output_collision_bad s out"
  shows "hash_new_collision_event s out"
  using assms
  unfolding hash_map_new_output_collision_bad_def hash_new_collision_event_def
  by auto

lemma hash_map_output_collision_bad_imp_new_collision_bad_if_initial_clean:
  assumes clean: "\<not> hash_map_output_collision s"
    and bad: "hash_map_output_collision_bad s out"
  shows "hash_map_new_output_collision_bad s out"
  using assms
  unfolding hash_map_output_collision_bad_def
    hash_map_new_output_collision_bad_def
    hash_map_new_output_collision_def
  by auto

end

end
