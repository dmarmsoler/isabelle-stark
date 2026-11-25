(*  Title:      Soundness_Core_WP.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_Core_WP
imports "Stark.Soundness_Core_Base" "Stark.Probability_WP_Bounds"
begin
context soundness
begin

lemma accepted_as_state_event:
  "accepted=outcome_state_event False (\<lambda>_. True)"
  by (rule ext) (simp add: accepted_def outcome_state_event_def split: option.splits)

end
end
