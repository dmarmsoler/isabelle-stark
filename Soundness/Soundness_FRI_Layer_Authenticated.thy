(*  Title:      Soundness_FRI_Layer_Authenticated.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_Layer_Authenticated
  imports
  "Stark.Soundness_FRI_Layer_Merkle"
begin

context soundness
begin

definition generic_fri_recorded_layer_chunk_authenticated
  :: "'f list \<Rightarrow> nat list \<Rightarrow> 'f list list list \<Rightarrow>
      ('f, 'a) protocol_channel_scheme \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool"
where
  "generic_fri_recorded_layer_chunk_authenticated roots query_idxs
      round_layers final_state round_idx layer_idx \<longleftrightarrow>
    fri_layer_chunk_authenticated (roots ! layer_idx)
      (fri_evidence_layer_len roots layer_idx)
      (fri_evidence_layer_idx roots query_idxs round_idx layer_idx)
      (round_layers ! round_idx ! layer_idx) final_state"

end

end
