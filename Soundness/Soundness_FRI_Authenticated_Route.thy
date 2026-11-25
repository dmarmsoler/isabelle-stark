(*  Title:      Soundness_FRI_Authenticated_Route.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_Authenticated_Route
  imports
  "Stark.Soundness_FRI_Sampled_Obstructions"
begin

context soundness
begin

lemma fri_layer_raw_bound:
  assumes layer_bound: "j < length roots"
    and eval_power: "clength * scale = 2 ^ N"
    and roots_rounds: "length roots \<le> N"
  shows
    "0 < fri_layer_lengths (length roots) (clength * scale) ! j \<and>
     fri_layer_indices (length roots) (index (to_nat raw))
       (clength * scale) ! j <
     fri_layer_lengths (length roots) (clength * scale) ! j"
proof -
  have idx_bound: "index (to_nat raw) < clength * scale"
  proof -
    have "index (to_nat raw) < query_sample_space_size"
      by (rule index_less_query_sample_space)
    also have "... \<le> clength * scale"
      by (rule query_sample_space_size_le_domain)
    finally show ?thesis .
  qed
  have idx_layer:
    "fri_layer_indices (length roots) (index (to_nat raw))
       (clength * scale) ! j <
     fri_layer_lengths (length roots) (clength * scale) ! j"
    by (rule fri_layer_indices_nth_bound
        [OF idx_bound layer_bound eval_power roots_rounds])
  have len_pos:
    "0 < fri_layer_lengths (length roots) (clength * scale) ! j"
    using idx_layer by linarith
  show ?thesis
    using len_pos idx_layer by simp
qed

end

end
