(*  Title:      Soundness_FRI_Robust_Decoded_Semantics.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_Robust_Decoded_Semantics
  imports
  "Stark.Soundness_FRI_Robust_Multiround" "Stark.Soundness_FRI_Conditioned_Prequery_Outcome_Bridge" "Stark.Soundness_FRI_Conditioned_Trace_Composition_Padding_Agreement"
begin

context soundness
begin

definition decoded_trace_error_indices ::
  "'f list \<Rightarrow> 'f list \<Rightarrow> nat set"
where
  "decoded_trace_error_indices fri_table decoded =
    {idx \<in> query_sample_space. fri_table ! idx \<noteq> decoded ! idx}"

lemma finite_decoded_trace_error_indices[simp]:
  "finite (decoded_trace_error_indices fri_table decoded)"
  unfolding decoded_trace_error_indices_def query_sample_space_def by simp

lemma trace_composition_accepted_indices_two_decodes_subset:
  assumes composition_lengths:
    "length composition_table = length decoded_composition"
  shows
    "trace_composition_accepted_indices
        original fri_table composition_table as \<subseteq>
      trace_composition_accepted_indices
        original decoded_trace decoded_composition as \<union>
      decoded_trace_error_indices fri_table decoded_trace \<union>
      decoded_trace_error_indices composition_table decoded_composition"
unfolding decoded_trace_error_indices_def
proof (fold code_disagreement_indices_def, rule Decoded_Constraint_Agreement.two_decodes_subset[
     where I=query_sample_space and t="nth fri_table" and dt="nth decoded_trace"
       and c="nth composition_table" and dc="nth decoded_composition"])
 show "trace_composition_accepted_indices original fri_table composition_table as\<subseteq>query_sample_space"
   by (rule trace_composition_accepted_indices_subset_query_sample_space)
 fix i assume accepted: "i\<in>trace_composition_accepted_indices original fri_table composition_table as"
   and trace: "fri_table!i=decoded_trace!i" and composition: "composition_table!i=decoded_composition!i"
 have congruence: "query_consistent_at original composition_table as i =
   query_consistent_at original decoded_composition as i"
   by (rule query_consistent_at_cong_opened_values) (use composition_lengths composition in auto)
 show "i\<in>trace_composition_accepted_indices original decoded_trace decoded_composition as"
   using accepted trace congruence unfolding trace_composition_accepted_indices_def
     trace_table_base_agreement_indices_def by auto
qed


lemma trace_composition_accepted_indices_two_decodes_card_bound:
  assumes trace_lengths: "length original = length decoded_trace"
    and composition_lengths:
      "length composition_table = length decoded_composition"
    and trace_low: "trace_table_low_degree decoded_trace"
    and composition_low:
      "composition_table_low_degree maxDegree decoded_composition"
    and not_all:
      "\<not> all_queries_consistent decoded_trace decoded_composition as"
  shows
    "card (trace_composition_accepted_indices
        original fri_table composition_table as)
      \<le> trace_composition_query_index_bound +
        card (decoded_trace_error_indices fri_table decoded_trace) +
        card (decoded_trace_error_indices
          composition_table decoded_composition)"
proof -
  have base: "card (trace_composition_accepted_indices original decoded_trace decoded_composition as)
      \<le> trace_composition_query_index_bound"
    by (rule trace_composition_accepted_indices_card_bound[OF trace_lengths trace_low composition_low not_all])
  show ?thesis unfolding decoded_trace_error_indices_def
    by (fold code_disagreement_indices_def;
        rule Decoded_Constraint_Agreement.two_decodes_card_bound[
          where I=query_sample_space and B="trace_composition_accepted_indices original decoded_trace decoded_composition as"
            and t="nth fri_table" and dt="nth decoded_trace" and c="nth composition_table" and dc="nth decoded_composition"])
      (use base trace_composition_accepted_indices_two_decodes_subset[OF composition_lengths,
          where original=original and fri_table=fri_table and decoded_trace=decoded_trace and as=as]
        in \<open>auto simp: decoded_trace_error_indices_def code_disagreement_indices_def
          dest: subsetD[OF trace_composition_accepted_indices_subset_query_sample_space]\<close>)
qed


lemma trace_composition_accepted_indices_two_decodes_padded_card_bound:
  assumes trace_lengths: "length original = length decoded_trace"
    and composition_lengths:
      "length composition_table = length decoded_composition"
    and trace_low: "trace_table_low_degree decoded_trace"
    and composition_low:
      "composition_table_low_degree composition_degree_bound
        decoded_composition"
    and composition_bad:
      "\<not> composition_table_low_degree maxDegree decoded_composition"
  shows
    "card (trace_composition_accepted_indices
        original fri_table composition_table as)
      \<le> trace_composition_query_index_bound_for composition_degree_bound +
        card (decoded_trace_error_indices fri_table decoded_trace) +
        card (decoded_trace_error_indices
          composition_table decoded_composition)"
proof -
  have base: "card (trace_composition_accepted_indices original decoded_trace decoded_composition as)
      \<le> trace_composition_query_index_bound_for composition_degree_bound"
    by (rule trace_composition_accepted_indices_card_bound_for[OF trace_lengths trace_low composition_low composition_bad])
  show ?thesis unfolding decoded_trace_error_indices_def
    by (fold code_disagreement_indices_def;
        rule Decoded_Constraint_Agreement.two_decodes_card_bound[
          where I=query_sample_space and B="trace_composition_accepted_indices original decoded_trace decoded_composition as"
            and t="nth fri_table" and dt="nth decoded_trace" and c="nth composition_table" and dc="nth decoded_composition"])
      (use base trace_composition_accepted_indices_two_decodes_subset[OF composition_lengths,
          where original=original and fri_table=fri_table and decoded_trace=decoded_trace and as=as]
        in \<open>auto simp: decoded_trace_error_indices_def code_disagreement_indices_def
          dest: subsetD[OF trace_composition_accepted_indices_subset_query_sample_space]\<close>)
qed


definition fri_canonical_decoded_table :: "nat \<Rightarrow> 'f list \<Rightarrow> 'f list"
where
  "fri_canonical_decoded_table d table =
    map (fri_canonical_table_decoder d 0 table) [0..<length eval_domain]"

lemma length_fri_canonical_decoded_table[simp]:
  "length (fri_canonical_decoded_table d table) = length eval_domain"
  unfolding fri_canonical_decoded_table_def by simp

lemma fri_canonical_decoded_table_code:
  "fri_canonical_decoded_table d table \<in>
    fri_rs_code_tables (fri_padded_degree_bound d) eval_domain"
unfolding fri_canonical_decoded_table_def
 by (rule Decoded_Constraint_Agreement.decoded_list_member)
    (use fri_rs_canonical_decoder_code[of "fri_padded_degree_bound d" eval_domain "nth table"]
      in \<open>auto simp: fri_rs_code_functions_def fri_canonical_table_decoder_def fri_canonical_domain_at_0
        intro: fri_rs_code_tables_length\<close>)


lemma fri_canonical_decoded_table_composition_low_degree:
  "composition_table_low_degree (fri_padded_degree_bound d)
    (fri_canonical_decoded_table d table)"
proof -
  from fri_canonical_decoded_table_code[
      of d table]
  obtain p where
    degree: "degree p \<le> fri_padded_degree_bound d"
    and table:
      "fri_canonical_decoded_table d table = map (poly p) eval_domain"
    unfolding fri_rs_code_tables_def by blast
  show ?thesis
    unfolding composition_table_low_degree_def
    using degree table by blast
qed

lemma fri_canonical_decoded_trace_table_low_degree:
  "trace_table_low_degree
    (fri_canonical_decoded_table (clength - 1) table)"
proof -
  from fri_canonical_decoded_table_code[
      of "clength - 1" table]
  obtain p where
    degree: "degree p \<le> fri_padded_degree_bound (clength - 1)"
    and table:
      "fri_canonical_decoded_table (clength - 1) table =
        map (poly p) eval_domain"
    unfolding fri_rs_code_tables_def by blast
  have padded:
      "fri_padded_degree_bound (clength - 1) = clength - 1"
    by (rule fri_padded_degree_bound_clength_pred)
  have degree_lt: "degree p < clength"
    using degree clength_pos unfolding padded by linarith
  show ?thesis
    unfolding trace_table_low_degree_def
    using degree_lt table by blast
qed

lemma card_decoded_trace_error_indices_canonical_le_distance:
  "card (decoded_trace_error_indices
      table (fri_canonical_decoded_table d table))
    \<le> fri_rs_distance_to_code (fri_padded_degree_bound d)
        eval_domain (nth table)"
proof -
 have subset: "query_sample_space\<subseteq>{..<length eval_domain}"
   using query_sample_space_less_domain eval_domain_length by auto
 have radius: "card(code_disagreement_indices {..<length eval_domain} (nth table)
       (fri_canonical_table_decoder d 0 table))=
     fri_rs_distance_to_code (fri_padded_degree_bound d) eval_domain (nth table)"
   using fri_rs_canonical_decoder_spec[of "fri_padded_degree_bound d" eval_domain "nth table"]
   unfolding fri_canonical_table_decoder_def fri_canonical_domain_at_0 by simp
 show ?thesis unfolding decoded_trace_error_indices_def fri_canonical_decoded_table_def
   by (rule Decoded_Constraint_Agreement.decoded_list_error_radius[OF subset]) (simp add: radius)
qed


lemma card_decoded_trace_error_indices_canonical_le_radius:
  assumes close:
    "fri_rs_distance_to_code (fri_padded_degree_bound d)
      eval_domain (nth table) \<le> radius"
  shows
    "card (decoded_trace_error_indices
      table (fri_canonical_decoded_table d table)) \<le> radius"
  by (rule order_trans[
    OF card_decoded_trace_error_indices_canonical_le_distance close])

theorem robust_two_decodes_semantic_trichotomy:
  assumes original_length: "length original = length eval_domain"
    and composition_length: "length composition_table = length eval_domain"
    and trace_close:
      "fri_rs_distance_to_code (fri_padded_degree_bound (clength - 1))
        eval_domain (nth fri_table) \<le> trace_radius"
    and composition_close:
      "fri_rs_distance_to_code (fri_padded_degree_bound d)
        eval_domain (nth composition_table) \<le> composition_radius"
  defines
    "decoded_trace \<equiv>
      fri_canonical_decoded_table (clength - 1) fri_table"
    and
    "decoded_composition \<equiv>
      fri_canonical_decoded_table d composition_table"
  shows
    "(\<not> composition_table_low_degree maxDegree decoded_composition \<and>
       card (trace_composition_accepted_indices
          original fri_table composition_table as)
        \<le> trace_composition_query_index_bound_for
            (fri_padded_degree_bound d) +
          trace_radius + composition_radius) \<or>
     (composition_table_low_degree maxDegree decoded_composition \<and>
       \<not> all_queries_consistent decoded_trace decoded_composition as \<and>
       card (trace_composition_accepted_indices
          original fri_table composition_table as)
        \<le> trace_composition_query_index_bound +
          trace_radius + composition_radius) \<or>
     (composition_table_low_degree maxDegree decoded_composition \<and>
       all_queries_consistent decoded_trace decoded_composition as)"
proof -
  have trace_length:
      "length original = length decoded_trace"
    unfolding decoded_trace_def using original_length by simp
  have composition_lengths:
      "length composition_table = length decoded_composition"
    unfolding decoded_composition_def using composition_length by simp
  have trace_low: "trace_table_low_degree decoded_trace"
    unfolding decoded_trace_def
    by (rule fri_canonical_decoded_trace_table_low_degree)
  have composition_padded:
      "composition_table_low_degree (fri_padded_degree_bound d)
        decoded_composition"
    unfolding decoded_composition_def
    by (rule fri_canonical_decoded_table_composition_low_degree)
  have trace_errors:
      "card (decoded_trace_error_indices fri_table decoded_trace) \<le>
        trace_radius"
    unfolding decoded_trace_def
    by (rule card_decoded_trace_error_indices_canonical_le_radius[
      OF trace_close])
  have composition_errors:
      "card (decoded_trace_error_indices
        composition_table decoded_composition) \<le> composition_radius"
    unfolding decoded_composition_def
    by (rule card_decoded_trace_error_indices_canonical_le_radius[
      OF composition_close])
  have bad_degree_bound:
      "card (trace_composition_accepted_indices original fri_table composition_table as)
        \<le> trace_composition_query_index_bound_for (fri_padded_degree_bound d) +
          trace_radius + composition_radius"
    if "\<not> composition_table_low_degree maxDegree decoded_composition"
    using trace_composition_accepted_indices_two_decodes_padded_card_bound[
      OF trace_length composition_lengths trace_low composition_padded that,
      where fri_table=fri_table and as=as]
      trace_errors composition_errors by linarith
  have disagreement_bound:
      "card (trace_composition_accepted_indices original fri_table composition_table as)
        \<le> trace_composition_query_index_bound + trace_radius + composition_radius"
    if "composition_table_low_degree maxDegree decoded_composition"
      "\<not> all_queries_consistent decoded_trace decoded_composition as"
    using trace_composition_accepted_indices_two_decodes_card_bound[
      OF trace_length composition_lengths trace_low that(1) that(2),
      where fri_table=fri_table]
      trace_errors composition_errors by linarith
  show ?thesis using bad_degree_bound disagreement_bound by blast
qed

end

end
