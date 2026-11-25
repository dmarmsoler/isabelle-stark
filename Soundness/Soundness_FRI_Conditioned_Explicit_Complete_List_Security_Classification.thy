(*  Title:      Soundness_FRI_Conditioned_Explicit_Complete_List_Security_Classification.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_Conditioned_Explicit_Complete_List_Security_Classification
  imports
  "Stark.Soundness_FRI_Conditioned_Explicit_Residual_Query_Phase_Target" "Stark.Soundness_FRI_Conditioned_Explicit_Security_Events"
begin

context soundness
begin

definition
  ro_absorb_checked_staged_security_query_phase_builder_merkle_target_hit
where
  "ro_absorb_checked_staged_security_query_phase_builder_merkle_target_hit out \<longleftrightarrow>
    ro_absorb_checked_staged_security_builder_head_event
      ro_query_head_dependent_fri_builder_merkle_target_hit out"

end

end
