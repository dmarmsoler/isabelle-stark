(*  Title:      Soundness_FRI_Query_List_Prequery.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_Query_List_Prequery
  imports
  "Stark.Soundness_Core_WP" "Stark.Soundness_Core_Events"
begin

context soundness
begin

lemma wp_event_false [simp]:
  "wp_event m (\<lambda>_. False) s = 0"
  unfolding wp_event_def
  by simp

lemma list_length_SucE:
  assumes "length xs = Suc n"
  obtains x xs' where "xs = x # xs'"
  using assms by (cases xs) simp_all

end

context soundness
begin

definition query_index_raw_list_preimage :: "nat list set \<Rightarrow> 'f list set"
  where
    "query_index_raw_list_preimage Q =
      {raws. length raws = rounds \<and>
        map (\<lambda>raw. index (to_nat raw)) raws \<in> Q}"

definition query_index_raw_list_position_values
  :: "nat list set \<Rightarrow> nat \<Rightarrow> 'f set"
  where
    "query_index_raw_list_position_values Q i =
      {raw. \<exists>raws \<in> query_index_raw_list_preimage Q.
        i < rounds \<and> raw = raws ! i}"

definition query_index_raw_list_relation_fiber_bound
  :: "nat list set \<Rightarrow> nat"
  where
    "query_index_raw_list_relation_fiber_bound Q =
      (\<Sum>i < rounds. card (query_index_raw_list_position_values Q i))"

lemma query_index_raw_list_position_values_generic:
  "query_index_raw_list_position_values Q i =
    list_map_coordinate_values UNIV rounds (\<lambda>raw. index (to_nat raw)) Q i"
  unfolding query_index_raw_list_position_values_def query_index_raw_list_preimage_def
    list_map_coordinate_values_def by auto

lemma wp_receive_query_index_challenge_raw_set_le:
  assumes fresh:
    "fmlookup (HashMap s)
      (QueryIndexChallenge (PQueryCounter s) (PState s)) = None"
  shows
    "wp_event receive_query_index_challenge
      (\<lambda>out. case out of None \<Rightarrow> False | Some (raw, _) \<Rightarrow> raw \<in> B)
      s \<le> real (card B) / real size"
proof -
  have eq:
    "wp_event receive_query_index_challenge
      (\<lambda>out. case out of None \<Rightarrow> False | Some (raw, _) \<Rightarrow> raw \<in> B)
      s = real (card B) / real size"
    by (rule wp_receive_query_index_challenge_fresh_set[OF fresh])
  show ?thesis
    by (subst eq, rule order_refl)
qed

lemma finite_query_index_raw_list_preimage[simp]:
  "finite (query_index_raw_list_preimage Q)"
proof -
  have "query_index_raw_list_preimage Q \<subseteq> {xs. length xs = rounds}"
    unfolding query_index_raw_list_preimage_def by auto
  then show ?thesis
    apply (rule finite_subset) by (simp add: finite_list_length)
qed

end

end
