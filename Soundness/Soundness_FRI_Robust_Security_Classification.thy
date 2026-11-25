(*  Title:      Soundness_FRI_Robust_Security_Classification.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_Robust_Security_Classification
  imports
  "Stark.Soundness_FRI_Robust_Decoded_Alpha_Pivot" "Stark.Soundness_FRI_Conditioned_Explicit_Security_Events"
begin

context soundness
begin

definition
  ro_absorb_checked_staged_security_robust_decoded_all_queries_consistent
where
  "ro_absorb_checked_staged_security_robust_decoded_all_queries_consistent out
    \<longleftrightarrow>
    ro_absorb_checked_staged_security_builder_head_event
      ro_checked_staged_first_root_robust_decoded_all_queries_consistent out"

end

end
