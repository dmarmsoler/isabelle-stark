(*  Title:      Soundness_FRI_Prechallenge_Conceptual_Witness.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_Prechallenge_Conceptual_Witness
  imports
  "Stark.Soundness_Core_Base"
begin

context soundness
begin

definition trace_table_base_agreement_indices ::
  "'f list \<Rightarrow> 'f list \<Rightarrow> nat set"
where
  "trace_table_base_agreement_indices trace_table trace_table' =
    {idx \<in> query_sample_space. trace_table ! idx = trace_table' ! idx}"

definition trace_table_base_agreement_query_lists ::
  "'f list \<Rightarrow> 'f list \<Rightarrow> nat list set"
where
  "trace_table_base_agreement_query_lists trace_table trace_table' =
    {query_idxs.
      length query_idxs = rounds \<and>
      set query_idxs \<subseteq> query_sample_space \<and>
      set query_idxs \<subseteq>
        trace_table_base_agreement_indices trace_table trace_table'}"

end

end
