(*  Title:      Soundness_FRI_Conditioned_Security_Bridge.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_Conditioned_Security_Bridge
  imports
  "Stark.Soundness_Merkle_Prefix_Target" "Stark.Staged_Security_Experiment_Core"
begin

context soundness
begin

definition fri_checked_builder_merkle_targets
  :: "'f staged_proof_data \<Rightarrow> 'f protocol_channel \<Rightarrow> 'f set"
where
  "fri_checked_builder_merkle_targets data attacker_state =
    merkle_prefix_path_targets
      (set (staged_trace_fri_roots data) \<union>
        set (staged_composition_fri_roots data))
      attacker_state"

definition fri_checked_builder_merkle_target_hit
  :: "'f staged_proof_data \<Rightarrow> 'f protocol_channel \<Rightarrow>
      'f protocol_channel \<Rightarrow> bool"
where
  "fri_checked_builder_merkle_target_hit data attacker_state final_state \<longleftrightarrow>
    hash_map_new_output_hit
      (fri_checked_builder_merkle_targets data attacker_state)
      attacker_state final_state"

end

end
