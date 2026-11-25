(*  Title:      Soundness_FRI_RO_Actual_Query_Trace_Composition_Obstruction_Classification.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_RO_Actual_Query_Trace_Composition_Obstruction_Classification
  imports
  "Stark.Soundness_FRI_RO_Actual_Query_Composition_Candidate"
begin

context soundness
begin

definition
  ro_absorb_checked_staged_security_with_first_root_trace_composition_all_queries_consistent
where
  "ro_absorb_checked_staged_security_with_first_root_trace_composition_all_queries_consistent
      out \<longleftrightarrow>
    (case out of
      None \<Rightarrow> False
    | Some
        (((((prefix, prefix_state), data, query_start, raws, query_states),
            attacker_state), result), final_state) \<Rightarrow>
        trace_table_low_degree
          (first_trace_fri_root_prefix_first_table prefix prefix_state) \<and>
        composition_table_low_degree maxDegree
          (ro_actual_query_composition_candidate data query_start) \<and>
        all_queries_consistent
          (first_trace_fri_root_prefix_first_table prefix prefix_state)
          (ro_actual_query_composition_candidate data query_start)
          (staged_alphas data))"

end

end
