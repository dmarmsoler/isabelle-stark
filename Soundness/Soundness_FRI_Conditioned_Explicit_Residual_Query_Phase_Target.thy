(*  Title:      Soundness_FRI_Conditioned_Explicit_Residual_Query_Phase_Target.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_Conditioned_Explicit_Residual_Query_Phase_Target
  imports
  "Stark.Soundness_FRI_Conditioned_Security_Bridge" "Stark.Soundness_FRI_RO_Query_Head_Dependent_Product"
begin

context soundness
begin

definition ro_query_head_dependent_fri_builder_merkle_target_hit
where
  "ro_query_head_dependent_fri_builder_merkle_target_hit out \<longleftrightarrow>
    (case out of
      None \<Rightarrow> False
    | Some
        ((((prefix, prefix_state), data, query_start, raws, query_states),
          attacker_state)) \<Rightarrow>
        \<not> hash_map_output_collision attacker_state \<and>
        hash_map_new_output_hit
          (fri_checked_builder_merkle_targets
            (ro_query_head_data data) query_start)
          query_start attacker_state)"

end

end
