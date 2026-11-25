(*  Title:      Soundness_FRI_Layer_Replay.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_Layer_Replay
  imports
  "Stark.Soundness_Core_Events"
begin

context soundness
begin

lemma fri_layer_indices_prefix_nth:
  assumes "j < n"
  shows
    "fri_layer_indices n idx len ! j =
      fri_layer_indices (Suc j) idx len ! j"
  unfolding fri_layer_lengths_dyadic fri_layer_indices_dyadic
  by (rule dyadic_layer_indices_prefix_nth[OF assms])

end

end
