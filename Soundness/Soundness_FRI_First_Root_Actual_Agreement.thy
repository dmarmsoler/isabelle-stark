(*  Title:      Soundness_FRI_First_Root_Actual_Agreement.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_First_Root_Actual_Agreement
  imports
  "Stark.Soundness_FRI_Prechallenge_Conceptual_Witness" "Stark.Soundness_Conceptual_Table"
begin

context soundness
begin

definition first_trace_fri_root_prefix_trace_table
  :: "('f \<times> 'f list \<times> 'f) \<Rightarrow> 'f protocol_channel \<Rightarrow> 'f list"
  where
  "first_trace_fri_root_prefix_trace_table prefix prefix_state =
    (case prefix of (fr, _, first_root) \<Rightarrow>
      conceptual_table prefix_state fr (scale * clength))"

definition first_trace_fri_root_prefix_first_table
  :: "('f \<times> 'f list \<times> 'f) \<Rightarrow> 'f protocol_channel \<Rightarrow> 'f list"
  where
  "first_trace_fri_root_prefix_first_table prefix prefix_state =
    (case prefix of (fr, _, first_root) \<Rightarrow>
      conceptual_table prefix_state first_root (scale * clength))"

definition first_trace_fri_root_prefix_base_agreement_query_lists
  :: "('f \<times> 'f list \<times> 'f) \<Rightarrow> 'f protocol_channel \<Rightarrow> nat list set"
  where
  "first_trace_fri_root_prefix_base_agreement_query_lists
      prefix prefix_state =
    trace_table_base_agreement_query_lists
      (first_trace_fri_root_prefix_trace_table prefix prefix_state)
      (first_trace_fri_root_prefix_first_table prefix prefix_state)"

end

end
