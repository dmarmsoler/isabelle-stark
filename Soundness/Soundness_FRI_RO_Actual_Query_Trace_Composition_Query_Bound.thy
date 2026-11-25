(*  Title:      Soundness_FRI_RO_Actual_Query_Trace_Composition_Query_Bound.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_RO_Actual_Query_Trace_Composition_Query_Bound
  imports
  "Stark.Soundness_FRI_First_Root_RO_Prequery_Closed_Bound" "Stark.Soundness_FRI_RO_Actual_Query_Trace_Composition_Boundary" "Stark.Soundness_FRI_RO_Query_Head_Dependent_Product"
begin

context soundness
begin

lemma query_index_raw_list_position_values_query_index_lists_over_subset:
  assumes i_bound: "i < rounds"
  shows
    "query_index_raw_list_position_values (query_index_lists_over indices) i
      \<subseteq> query_index_raw_preimage indices"
  unfolding query_index_raw_list_position_values_generic query_index_raw_preimage_def
  using list_map_coordinate_values_subset_set[where U=UNIV and n=rounds
    and f="\<lambda>raw. index (to_nat raw)" and Q="query_index_lists_over indices" and I=indices and i=i]
  by (auto simp: query_index_lists_over_def)

lemma query_index_raw_list_position_values_guarded_card_bound:
  assumes i_bound: "i < rounds"
    and subset: "indices \<subseteq> query_sample_space"
    and cap: "condition \<Longrightarrow> card indices \<le> K"
  shows
    "card (query_index_raw_list_position_values
        (if condition then query_index_lists_over indices else {}) i)
      \<le> query_raw_preimage_card_envelope K"
proof (cases condition)
  case True
  have pos_subset:
      "query_index_raw_list_position_values (query_index_lists_over indices) i
        \<subseteq> query_index_raw_preimage indices"
    by (rule query_index_raw_list_position_values_query_index_lists_over_subset[
          OF i_bound])
  have position_card:
      "card (query_index_raw_list_position_values
          (query_index_lists_over indices) i)
        \<le> card (query_index_raw_preimage indices)"
    by (rule card_mono[OF _ pos_subset]) simp
  have raw_card:
      "card (query_index_raw_preimage indices)
        \<le> query_raw_preimage_card_envelope (card indices)"
    by (rule card_query_index_raw_preimage_le_query_envelope[OF subset])
  have envelope:
      "query_raw_preimage_card_envelope (card indices)
        \<le> query_raw_preimage_card_envelope K"
    by (rule query_raw_preimage_card_envelope_mono[OF cap[OF True]])
  show ?thesis
    using True order_trans[OF position_card order_trans[OF raw_card envelope]]
    by simp
next
  case False
  show ?thesis
    using False
    unfolding query_index_raw_list_position_values_def
      query_index_raw_list_preimage_def
    by simp
qed

lemma query_index_raw_list_relation_fiber_bound_query_index_lists_over:
  assumes subset: "indices \<subseteq> query_sample_space"
  shows
    "query_index_raw_list_relation_fiber_bound
        (query_index_lists_over indices)
      \<le> rounds * query_raw_preimage_card_envelope (card indices)"
  unfolding query_index_raw_list_relation_fiber_bound_def
    query_index_raw_list_position_values_generic
  by (rule sum_card_list_map_coordinate_values_le[where I=indices])
    (use card_query_index_raw_preimage_le_query_envelope[OF subset]
      in \<open>auto simp: query_index_lists_over_def query_index_raw_preimage_def\<close>)

definition
  ro_actual_query_trace_composition_good_query_lists
where
  "ro_actual_query_trace_composition_good_query_lists
      prefix prefix_state data query_start =
    (if
      trace_table_low_degree
        (first_trace_fri_root_prefix_first_table prefix prefix_state) \<and>
      composition_table_low_degree maxDegree
        (ro_actual_query_composition_candidate data query_start) \<and>
      \<not> all_queries_consistent
        (first_trace_fri_root_prefix_first_table prefix prefix_state)
        (ro_actual_query_composition_candidate data query_start)
        (staged_alphas data)
     then
       ro_actual_query_trace_composition_accepted_query_lists
         prefix prefix_state data query_start
     else {})"

lemma ro_actual_query_trace_composition_good_query_lists_subset:
  "ro_actual_query_trace_composition_good_query_lists
      prefix prefix_state data query_start
    \<subseteq> fri_query_index_list_space"
  unfolding ro_actual_query_trace_composition_good_query_lists_def
  using ro_actual_query_trace_composition_accepted_query_lists_subset[
    of prefix prefix_state data query_start]
  by auto

lemma ro_actual_query_trace_composition_good_query_lists_card_bound:
  "card
      (ro_actual_query_trace_composition_good_query_lists
        prefix prefix_state data query_start)
    \<le> trace_composition_query_index_bound ^ rounds"
  unfolding ro_actual_query_trace_composition_good_query_lists_def
  by (auto intro:
    ro_actual_query_trace_composition_accepted_query_lists_card_bound)

lemma ro_actual_query_trace_composition_accepted_indices_card_bound:
  assumes trace_low:
      "trace_table_low_degree
        (first_trace_fri_root_prefix_first_table prefix prefix_state)"
    and composition_low:
      "composition_table_low_degree maxDegree
        (ro_actual_query_composition_candidate data query_start)"
    and not_all:
      "\<not> all_queries_consistent
        (first_trace_fri_root_prefix_first_table prefix prefix_state)
        (ro_actual_query_composition_candidate data query_start)
        (staged_alphas data)"
  shows
    "card
      (ro_actual_query_trace_composition_accepted_indices
        prefix prefix_state data query_start)
      \<le> trace_composition_query_index_bound"
proof -
  let ?original =
    "conceptual_table prefix_state (staged_trace_root data)
      (scale * clength)"
  let ?candidate =
    "first_trace_fri_root_prefix_first_table prefix prefix_state"
  let ?composition =
    "ro_actual_query_composition_candidate data query_start"
  have original_len: "length ?original = scale * clength"
    by simp
  have candidate_len: "length ?candidate = scale * clength"
  proof -
    from trace_low obtain f where
      candidate: "?candidate = map (poly f) eval_domain"
      unfolding trace_table_low_degree_def by blast
    show ?thesis
      using candidate eval_domain_length by simp
  qed
  have lengths: "length ?original = length ?candidate"
    using original_len candidate_len by simp
  show ?thesis
    unfolding ro_actual_query_trace_composition_accepted_indices_def
    by (rule trace_composition_accepted_indices_card_bound[
          OF lengths trace_low composition_low not_all])
qed

lemma query_index_raw_list_relation_fiber_bound_guarded:
  assumes subset: "indices \<subseteq> query_sample_space"
    and cap: "condition \<Longrightarrow> card indices \<le> K"
  shows "query_index_raw_list_relation_fiber_bound
      (if condition then query_index_lists_over indices else {})
    \<le> rounds * query_raw_preimage_card_envelope K"
  unfolding query_index_raw_list_relation_fiber_bound_def
proof (rule order_trans[where y="\<Sum>i<rounds. query_raw_preimage_card_envelope K"])
  show "(\<Sum>i<rounds. card (query_index_raw_list_position_values
      (if condition then query_index_lists_over indices else {}) i))
    \<le> (\<Sum>i<rounds. query_raw_preimage_card_envelope K)"
    by (rule sum_mono)
      (use subset cap in \<open>blast intro:
        query_index_raw_list_position_values_guarded_card_bound\<close>)
  show "(\<Sum>i<rounds. query_raw_preimage_card_envelope K)
    \<le> rounds * query_raw_preimage_card_envelope K" by simp
qed

lemma ro_actual_query_trace_composition_good_query_lists_relation_fiber_bound:
  "query_index_raw_list_relation_fiber_bound
      (ro_actual_query_trace_composition_good_query_lists
        prefix prefix_state data query_start)
    \<le> rounds *
      query_raw_preimage_card_envelope
        trace_composition_query_index_bound"
  unfolding ro_actual_query_trace_composition_good_query_lists_def
    ro_actual_query_trace_composition_accepted_query_lists_def
  by (rule query_index_raw_list_relation_fiber_bound_guarded[
      OF ro_actual_query_trace_composition_accepted_indices_subset])
    (auto intro: ro_actual_query_trace_composition_accepted_indices_card_bound)

lemma wp_ro_actual_query_trace_composition_good_fresh_bound:
  "wp_event
      (ro_checked_staged_transcript_program_with_first_root_and_query_witnesses A)
      (ro_query_head_dependent_query_index_list_fresh_hit
        ro_actual_query_trace_composition_good_query_lists)
      s
    \<le> real (trace_composition_query_index_bound ^ rounds) *
      (real (query_raw_preimage_card_envelope 1) / real size) ^ rounds"
proof (rule
    wp_ro_checked_staged_transcript_query_head_dependent_fresh_bound)
  fix prefix prefix_state data query_start t
  assume
    "Some (((prefix, prefix_state), data, query_start), t) \<in>
      set_pmf
        ((ro_checked_staged_first_root_query_head_program A) s)"
  show
    "ro_actual_query_trace_composition_good_query_lists
        prefix prefix_state data query_start
      \<subseteq> fri_query_index_list_space"
    by (rule ro_actual_query_trace_composition_good_query_lists_subset)
next
  fix prefix prefix_state data query_start t
  assume
    "Some (((prefix, prefix_state), data, query_start), t) \<in>
      set_pmf
        ((ro_checked_staged_first_root_query_head_program A) s)"
  show
    "card
      (ro_actual_query_trace_composition_good_query_lists
        prefix prefix_state data query_start)
      \<le> trace_composition_query_index_bound ^ rounds"
    by (rule ro_actual_query_trace_composition_good_query_lists_card_bound)
qed

lemma wp_ro_actual_query_trace_composition_good_query_phase_relation_bound:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
    and nonempty: "0 < ceil_log clength"
  shows
    "wp_event
      (ro_checked_staged_transcript_program_with_first_root_and_query_witnesses A)
      (ro_query_head_dependent_query_phase_relation_hit A
        ro_actual_query_trace_composition_good_query_lists)
      adversary_initial_state
    \<le> hash_relation_budget_value
      (rounds *
        query_raw_preimage_card_envelope
          trace_composition_query_index_bound)
      (sum_list (query_opening_budgets budgets) + rounds +
        rounds * ro_checked_query_round_transcript_bound)"
proof (rule
    wp_ro_query_head_dependent_query_phase_relation_hit_bound[
      OF wf controlled])
  fix prefix prefix_state data query_start t
  assume
    "Some (((prefix, prefix_state), data, query_start), t) \<in>
      set_pmf
        ((ro_checked_staged_first_root_query_head_program A)
          adversary_initial_state)"
  show
    "query_index_raw_list_relation_fiber_bound
      (ro_actual_query_trace_composition_good_query_lists
        prefix prefix_state data query_start)
      \<le> rounds *
        query_raw_preimage_card_envelope
          trace_composition_query_index_bound"
    by (rule
        ro_actual_query_trace_composition_good_query_lists_relation_fiber_bound)
next
  fix prefix prefix_state data query_start t
  assume head:
    "Some (((prefix, prefix_state), data, query_start), t) \<in>
      set_pmf
        ((ro_checked_staged_first_root_query_head_program A)
          adversary_initial_state)"
  show "length (staged_trace_fri_roots data) = ceil_log clength"
    using ro_checked_staged_first_root_query_head_program_output_lengths[
      OF nonempty head]
    by blast
next
  fix prefix prefix_state data query_start t
  assume head:
    "Some (((prefix, prefix_state), data, query_start), t) \<in>
      set_pmf
        ((ro_checked_staged_first_root_query_head_program A)
          adversary_initial_state)"
  show
    "length (staged_composition_fri_roots data)
      \<le> ceil_log (maxDegree + 1)"
    using ro_checked_staged_first_root_query_head_program_output_lengths[
      OF nonempty head]
    by blast
qed

lemma wp_ro_actual_query_trace_composition_good_actual_query_split_bound:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
    and nonempty: "0 < ceil_log clength"
  shows
    "wp_event
      (ro_checked_staged_transcript_program_with_first_root_and_query_witnesses A)
      (ro_query_head_dependent_actual_query_index_list_hit
        ro_actual_query_trace_composition_good_query_lists)
      adversary_initial_state
    \<le>
      real (trace_composition_query_index_bound ^ rounds) *
        (real (query_raw_preimage_card_envelope 1) / real size) ^ rounds +
      wp_event
        (ro_checked_staged_transcript_program_with_first_root_and_query_witnesses
          A)
        (ro_query_head_dependent_query_start_prequery_hit
          ro_actual_query_trace_composition_good_query_lists)
        adversary_initial_state +
      hash_relation_budget_value
        (rounds *
          query_raw_preimage_card_envelope
            trace_composition_query_index_bound)
        (sum_list (query_opening_budgets budgets) + rounds +
          rounds * ro_checked_query_round_transcript_bound)"
  by (rule order_trans[OF
      wp_ro_query_head_dependent_actual_query_index_list_hit_split[OF wf controlled]],
      rule add_mono, rule add_mono,
      rule wp_ro_actual_query_trace_composition_good_fresh_bound,
      rule order_refl,
      rule wp_ro_actual_query_trace_composition_good_query_phase_relation_bound[
        OF wf controlled nonempty])

end

end
