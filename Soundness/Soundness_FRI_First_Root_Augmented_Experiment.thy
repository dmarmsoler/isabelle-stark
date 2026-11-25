(*  Title:      Soundness_FRI_First_Root_Augmented_Experiment.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_First_Root_Augmented_Experiment
  imports
  "Stark.Soundness_Merkle_Prefix_Target"
begin

context soundness
begin



definition first_trace_fri_root_prefix_merkle_targets
  :: "('f \<times> 'f list \<times> 'f) \<Rightarrow> 'f protocol_channel \<Rightarrow> 'f set"
where
  "first_trace_fri_root_prefix_merkle_targets prefix prefix_state =
    (case prefix of (fr, _, first_root) \<Rightarrow>
      if hash_map_output_collision prefix_state then {}
      else merkle_prefix_path_targets {fr, first_root} prefix_state)"

end

end
