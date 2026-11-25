(*  Title:      Soundness_FRI_Robust_RS_List.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_Robust_RS_List
  imports
  "FRI_Mathematics.Finite_Code_Distance" "Stark.Soundness_FRI_Conditioned_Multiround" "Code_Proximity_Library.Code_Proximity"
begin

context soundness
begin

definition fri_rs_code_tables :: "nat \<Rightarrow> 'f list \<Rightarrow> 'f list set"
where
  "fri_rs_code_tables d fri_dom =
    {map (poly p) fri_dom | p. degree p \<le> d}"

definition fri_rs_code_functions ::
  "nat \<Rightarrow> 'f list \<Rightarrow> (nat \<Rightarrow> 'f) set"
where
  "fri_rs_code_functions d fri_dom =
    (\<lambda>table. nth table) ` fri_rs_code_tables d fri_dom"

lemma fri_rs_code_functions_eq_evaluation_code_words:
  "fri_rs_code_functions d fri_dom = evaluation_code_words d fri_dom"
  unfolding fri_rs_code_functions_def fri_rs_code_tables_def
    evaluation_code_words_def by auto

lemma fri_rs_code_tables_length:
  assumes "table \<in> fri_rs_code_tables d fri_dom"
  shows "length table = length fri_dom"
  using assms unfolding fri_rs_code_tables_def by auto

lemma fri_rs_code_tables_nonempty:
  "fri_rs_code_tables d fri_dom \<noteq> {}"
proof -
  have
    "map (poly (0 :: 'f poly)) fri_dom \<in>
      fri_rs_code_tables d fri_dom"
    unfolding fri_rs_code_tables_def setcompr_eq_image
    by (rule image_eqI[where x="0 :: 'f poly"]) simp_all
  then show ?thesis by blast
qed

lemma fri_rs_code_functions_nonempty:
  "fri_rs_code_functions d fri_dom \<noteq> {}"
  unfolding fri_rs_code_functions_def
  using fri_rs_code_tables_nonempty by blast

definition fri_rs_distance_to_code ::
  "nat \<Rightarrow> 'f list \<Rightarrow> (nat \<Rightarrow> 'f) \<Rightarrow> nat"
where
  "fri_rs_distance_to_code d fri_dom received =
    (LEAST n. \<exists>word \<in> fri_rs_code_functions d fri_dom.
      card (code_disagreement_indices
        {..<length fri_dom} received word) = n)"

lemma fri_rs_distance_to_code_eq_minimum_code_cost:
  "fri_rs_distance_to_code d fri_dom received =
    minimum_code_cost (evaluation_code_words d fri_dom)
      (\<lambda>word. card (code_disagreement_indices
        {..<length fri_dom} received word))"
  unfolding fri_rs_distance_to_code_def minimum_code_cost_def
    fri_rs_code_functions_eq_evaluation_code_words by (rule refl)

lemma fri_rs_distance_to_code_le:
  assumes word: "word \<in> fri_rs_code_functions d fri_dom"
  shows
    "fri_rs_distance_to_code d fri_dom received \<le>
      card (code_disagreement_indices
        {..<length fri_dom} received word)"
  unfolding fri_rs_distance_to_code_eq_minimum_code_cost
  by (rule minimum_code_cost_le)
    (use word in \<open>simp add: fri_rs_code_functions_eq_evaluation_code_words\<close>)

definition fri_rs_canonical_decoder ::
  "nat \<Rightarrow> 'f list \<Rightarrow> (nat \<Rightarrow> 'f) \<Rightarrow> (nat \<Rightarrow> 'f)"
where
  "fri_rs_canonical_decoder d fri_dom received =
    (SOME word. word \<in> fri_rs_code_functions d fri_dom \<and>
      card (code_disagreement_indices
        {..<length fri_dom} received word) =
        fri_rs_distance_to_code d fri_dom received)"

lemma fri_rs_canonical_decoder_eq_arg_min_on:
  "fri_rs_canonical_decoder d fri_dom received =
    arg_min_on (\<lambda>word. card (code_disagreement_indices
      {..<length fri_dom} received word)) (evaluation_code_words d fri_dom)"
  unfolding fri_rs_canonical_decoder_def arg_min_on_nat_choice
    fri_rs_code_functions_eq_evaluation_code_words
    fri_rs_distance_to_code_eq_minimum_code_cost by (rule refl)

lemma fri_rs_canonical_decoder_spec:
  "fri_rs_canonical_decoder d fri_dom received \<in>
      fri_rs_code_functions d fri_dom \<and>
    card (code_disagreement_indices {..<length fri_dom} received
      (fri_rs_canonical_decoder d fri_dom received)) =
      fri_rs_distance_to_code d fri_dom received"
proof -
  have nonempty: "evaluation_code_words d fri_dom \<noteq> {}"
    using fri_rs_code_functions_nonempty[of d fri_dom]
    by (simp add: fri_rs_code_functions_eq_evaluation_code_words)
  show ?thesis
    unfolding fri_rs_canonical_decoder_eq_arg_min_on
      fri_rs_distance_to_code_eq_minimum_code_cost
      fri_rs_code_functions_eq_evaluation_code_words
    by (rule arg_min_on_minimum_code_cost[OF nonempty])
qed

lemma fri_rs_canonical_decoder_code:
  "fri_rs_canonical_decoder d fri_dom received \<in>
    fri_rs_code_functions d fri_dom"
  using fri_rs_canonical_decoder_spec by blast

lemma fri_degree_after_rate_preserved:
  assumes rate: "c * d \<le> clength * scale"
  shows
    "c * fri_degree_after i d \<le>
      length (fri_canonical_domain_at i)"
  unfolding fri_degree_after_closed_form fri_canonical_domain_at_length
  by (rule scaled_div_rate_mono[OF rate]) simp

end

end
