(*  Title:      Soundness_FRI_Robust_Decoded_Rectangle.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_Robust_Decoded_Rectangle
  imports
  "Stark.Soundness_FRI_Conditioned_Trace_Composition_Padding_Relation"
begin

context soundness
begin

lemma trace_composition_query_index_bound_le_padding:
  "trace_composition_query_index_bound \<le>
    trace_composition_padding_query_index_bound"
proof -
  have exact:
      "trace_composition_query_index_bound =
        trace_composition_query_index_bound_for maxDegree"
    unfolding trace_composition_query_index_bound_def
      trace_composition_query_index_bound_for_def
      query_agreement_bound_def query_agreement_bound_for_def
    by simp
  have mono:
      "trace_composition_query_index_bound_for maxDegree \<le>
        trace_composition_query_index_bound_for
          (fri_padded_degree_bound maxDegree)"
    by (rule trace_composition_query_index_bound_for_mono)
      (rule fri_degree_le_padded_degree_bound)
  show ?thesis
    unfolding trace_composition_padding_query_index_bound_def exact
    by (rule mono)
qed

end

end
