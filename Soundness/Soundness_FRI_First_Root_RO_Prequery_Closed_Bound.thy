(*  Title:      Soundness_FRI_First_Root_RO_Prequery_Closed_Bound.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_First_Root_RO_Prequery_Closed_Bound
  imports
  "Stark.Soundness_FRI_First_Root_RO_Prefix_Target_Bound"
begin

context soundness
begin

lemma ro_checked_staged_first_root_query_head_program_output_lengths:
  assumes nonempty: "0 < ceil_log clength"
    and outcome:
      "Some (((prefix, prefix_state), data, query_start), t) \<in>
        set_pmf
          ((ro_checked_staged_first_root_query_head_program A) s)"
  shows
    "length (staged_trace_fri_roots data) = ceil_log clength \<and>
      length (staged_composition_fri_roots data) \<le>
        ceil_log (maxDegree + 1)"
proof -
  from outcome obtain prefix_final where
    after:
      "Some (data, query_start) \<in>
        set_pmf
          ((ro_checked_staged_after_first_trace_fri_root_prefix_program A
              prefix)
            prefix_final)"
    unfolding ro_checked_staged_first_root_query_head_program_def
    by (auto elim!: set_pmf_bindE split: prod.splits)
  obtain fr trace_bs first_root where prefix_eq:
    "prefix = (fr, trace_bs, first_root)"
    by (cases prefix) auto
  show ?thesis
    by (rule
      ro_checked_staged_after_first_trace_fri_root_prefix_program_output_lengths[
        OF nonempty])
      (use after prefix_eq in simp)
qed

end

end
