(*  Title:      Soundness_FRI_Composition_Replay_Gaps.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_Composition_Replay_Gaps
  imports
  "Stark.Soundness_FRI_Layer_Evidence" "Stark.Soundness_FRI_Layer_Replay"
begin

context soundness
begin

lemma fri_layer_indices_Suc_nth:
  assumes layer_bound: "Suc j < n"
  shows
    "fri_layer_indices n q len ! Suc j =
      fri_layer_indices n q len ! j mod
        (fri_layer_lengths n len ! j div 2)"
  unfolding fri_layer_lengths_dyadic fri_layer_indices_dyadic
  by (rule dyadic_layer_indices_Suc_nth[OF assms])

lemma fri_evidence_layer_idx_Suc:
  assumes layer_bound: "Suc layer_idx < length roots"
  shows
    "fri_evidence_layer_idx roots query_idxs round_idx (Suc layer_idx) =
      fri_evidence_next_idx roots query_idxs round_idx layer_idx"
  using fri_layer_indices_Suc_nth[OF layer_bound,
      of "query_idxs ! round_idx" "clength * scale"]
  unfolding fri_evidence_layer_idx_def fri_evidence_next_idx_def
    fri_evidence_layer_len_def
  by simp

end

end
