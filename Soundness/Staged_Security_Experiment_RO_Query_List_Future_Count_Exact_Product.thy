(*  Title:      Staged_Security_Experiment_RO_Query_List_Future_Count_Exact_Product.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Staged_Security_Experiment_RO_Query_List_Future_Count_Exact_Product
  imports
  "Stark.Soundness_Core_Base"
begin

context soundness
begin

definition ro_query_witnesses_index_list_eq_hit
  :: "nat list \<Rightarrow>
      (('f list \<times> 'f protocol_channel list \<times> 'f list list) \<times>
        'f protocol_channel) option \<Rightarrow> bool"
where
  "ro_query_witnesses_index_list_eq_hit xs out \<longleftrightarrow>
    (case out of
      None \<Rightarrow> False
    | Some ((raws, query_states, chunks), _) \<Rightarrow>
        length query_states = length raws \<and>
        length chunks = length raws \<and>
        map (\<lambda>raw. index (to_nat raw)) raws = xs)"

lemma ro_query_witnesses_index_list_eq_hit_None[simp]:
  "\<not> ro_query_witnesses_index_list_eq_hit xs None"
  unfolding ro_query_witnesses_index_list_eq_hit_def by simp

definition ro_query_witnesses_index_list_set_hit
  :: "nat list set \<Rightarrow>
      (('f list \<times> 'f protocol_channel list \<times> 'f list list) \<times>
        'f protocol_channel) option \<Rightarrow> bool"
where
  "ro_query_witnesses_index_list_set_hit Q out \<longleftrightarrow>
    (\<exists>xs \<in> Q. ro_query_witnesses_index_list_eq_hit xs out)"

end

end
