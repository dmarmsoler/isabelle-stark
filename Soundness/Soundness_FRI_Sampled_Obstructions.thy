(*  Title:      Soundness_FRI_Sampled_Obstructions.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_Sampled_Obstructions
  imports
  "Stark.Soundness_Core_Events"
begin

context soundness
begin

lemma fri_layer_indices_nth_bound:
  assumes query_bound: "query_idx < len"
    and layer_bound: "layer_idx < n"
    and eval_power: "len = 2 ^ N"
    and rounds_bound: "n \<le> N"
  shows
    "fri_layer_indices n query_idx len ! layer_idx <
      fri_layer_lengths n len ! layer_idx"
  unfolding fri_layer_lengths_dyadic fri_layer_indices_dyadic
  by (rule dyadic_layer_indices_nth_bound[OF assms])

end

end
