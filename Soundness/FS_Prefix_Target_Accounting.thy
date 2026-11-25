(*  Title:      FS_Prefix_Target_Accounting.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory FS_Prefix_Target_Accounting
 imports
  "Stark.FS_Prefix_Head_Facts" "Stark.Soundness_FRI_Conditioned_Explicit_Residual_Complete_List_Classification" "Stark.Soundness_FRI_Conditioned_Explicit_Residual_Query_Phase_Target"
begin

context soundness
begin

definition fs_composition_prefix_error where
 "fs_composition_prefix_error Q =
   real((fs_prefix_tail_budget+ro_verifier_hash_query_budget)*
     (1+2*fs_prefix_head_budget Q))/real size"

definition fs_query_phase_error where
 "fs_query_phase_error Q =
   real(fs_prefix_tail_budget*(ceil_log clength+ceil_log(maxDegree+1)+
     2*fs_prefix_head_budget Q))/real size"

lemma fs_composition_prefix_error_nonneg [simp]:
  "0 \<le> fs_composition_prefix_error Q"
  by (simp add: fs_composition_prefix_error_def)

lemma fs_query_phase_error_nonneg [simp]:
  "0 \<le> fs_query_phase_error Q"
  by (simp add: fs_query_phase_error_def)

lemma fs_compiled_composition_prefix_bound:
  assumes fixed: "fs_fixed P" and bound: "fs_query_bound Q P"
    and nonempty: "0 < ceil_log clength"
  shows
    "wp_event
      (ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses
          (fs_compile_replay A P))
      ro_absorb_checked_staged_security_with_first_root_clean_composition_prefix_target_hit
      adversary_initial_state
    \<le> fs_composition_prefix_error Q"
proof -
  let ?M = "fs_source_query_head A P"
  let ?K = "fs_source_query_security_tail A"
  let ?E = "ro_absorb_checked_staged_security_with_first_root_clean_composition_prefix_target_hit"
  let ?B = "\<lambda>(source,prefix,data,qs) t. ro_actual_query_composition_prefix_targets (ro_query_head_data data) qs"
  let ?tail = "fs_prefix_tail_budget+ro_verifier_hash_query_budget"
  let ?q = "fs_prefix_head_budget Q"
  have none: "\<not>?E None" by (simp add: ro_absorb_checked_staged_security_with_first_root_clean_composition_prefix_target_hit_def
        ro_absorb_checked_staged_security_with_first_root_composition_prefix_target_hit_def
      final_hash_collision_event_def)
  show ?thesis unfolding fs_source_query_security_decomposition[OF fixed]
  proof (rule wp_event_bind_target_budget_bound_if_event[where E="?E" and B="?B" and n="?tail", OF none _ _ _ fs_composition_prefix_error_nonneg])
    fix x t out
    assume head: "Some (x,t) \<in> set_pmf (?M adversary_initial_state)"
      and support: "out \<in> set_pmf ((?K x) t)" and event: "?E out"
    obtain source prefix ps data qs where x_eq: "x=(source,(prefix,ps),data,qs)"
      and state_eq: "t=qs"
      by (rule fs_source_query_headE[OF fixed bound nonempty head]) blast
    show "hash_new_output_hit_event (?B x t) t out"
      using event support unfolding x_eq state_eq ro_absorb_checked_staged_security_with_first_root_clean_composition_prefix_target_hit_def
        ro_absorb_checked_staged_security_with_first_root_composition_prefix_target_hit_def
        hash_new_output_hit_event_def ro_query_head_data_def ro_actual_query_composition_prefix_targets_def
      by (cases out) (auto elim!: set_pmf_bindE split: prod.splits)
  next
    fix x t
    assume head: "Some (x,t) \<in> set_pmf (?M adversary_initial_state)"
    show "hash_target_budget (?B x t) ?tail (?K x)"
      by (rule hash_target_program_budget[OF fs_source_query_security_tail_target[OF fixed bound nonempty head]])
  next
    fix x t
    assume head: "Some (x,t) \<in> set_pmf (?M adversary_initial_state)"
      and witness: "\<exists>out\<in>set_pmf ((?K x) t). ?E out"
    obtain source prefix ps data query_start where x_eq: "x=(source,(prefix,ps),data,query_start)"
      and lengths: "length(staged_trace_fri_roots data)=ceil_log clength \<and>
        length(staged_composition_fri_roots data)\<le>ceil_log(maxDegree+1)"
      by (rule fs_source_query_headE[OF fixed bound nonempty head]) blast
    obtain tail_result later where support: "Some (tail_result,later) \<in> set_pmf ((?K x) t)"
      and event: "?E (Some (tail_result,later))"
      using witness none by (auto simp: Bex_def split_option_ex)
    have clean: "\<not>hash_map_output_collision later"
      using event unfolding ro_absorb_checked_staged_security_with_first_root_clean_composition_prefix_target_hit_def
        final_hash_collision_event_def by simp
    have program: "hash_target_program ({}::'f set) ?tail (?K x)"
      by (rule fs_source_query_security_tail_target[OF fixed bound nonempty head])
    have domain_start: "card(fmdom'(HashMap query_start))\<le>?q"
      by (rule fs_source_query_head_clean_tail_domain[OF fixed bound nonempty
        head[unfolded x_eq] program support clean])
      have target_card: "card (?B x t) \<le> 1 + 2*?q"
      proof -
        have "card (?B x t) \<le> 1 + 2 * card (fmdom' (HashMap query_start))"
          unfolding x_eq
          by (simp only: prod.case; rule ro_actual_query_composition_prefix_targets_card_bound)
        also have "... \<le> 1 + 2*?q" using domain_start by simp
        finally show ?thesis .
      qed
      show "hash_target_budget_value (?B x t) ?tail \<le> fs_composition_prefix_error Q"
        unfolding hash_target_budget_value_def fs_composition_prefix_error_def
        apply (rule real_nat_divide_right_mono)
        using target_card by (rule mult_left_mono) simp
  qed
qed

lemma fs_compiled_query_phase_bound:
  assumes fixed: "fs_fixed P" and bound: "fs_query_bound Q P"
    and nonempty: "0 < ceil_log clength"
  shows
    "wp_event
      (ro_checked_staged_transcript_program_with_first_root_and_query_witnesses
      (fs_compile_replay A P))
      ro_query_head_dependent_fri_builder_merkle_target_hit
      adversary_initial_state
    \<le> fs_query_phase_error Q"
proof -
  let ?M = "fs_source_query_head A P"
  let ?K = "fs_source_query_builder_tail A"
  let ?E = "ro_query_head_dependent_fri_builder_merkle_target_hit"
  let ?B = "\<lambda>(source,prefix,data,qs) t. fri_checked_builder_merkle_targets (ro_query_head_data data) qs"
  let ?tail = "fs_prefix_tail_budget"
  let ?q = "fs_prefix_head_budget Q"
  have none: "\<not>?E None" by (simp add: ro_query_head_dependent_fri_builder_merkle_target_hit_def)
  show ?thesis unfolding fs_source_query_builder_decomposition[OF fixed]
  proof (rule wp_event_bind_target_budget_bound_if_event[where E="?E" and B="?B" and n="?tail", OF none _ _ _ fs_query_phase_error_nonneg])
    fix x t out
    assume head: "Some (x,t) \<in> set_pmf (?M adversary_initial_state)"
      and support: "out \<in> set_pmf ((?K x) t)" and event: "?E out"
    obtain source prefix ps data qs where x_eq: "x=(source,(prefix,ps),data,qs)"
      and state_eq: "t=qs"
      by (rule fs_source_query_headE[OF fixed bound nonempty head]) blast
    show "hash_new_output_hit_event (?B x t) t out"
      using event support unfolding x_eq state_eq ro_query_head_dependent_fri_builder_merkle_target_hit_def
        hash_new_output_hit_event_def ro_query_head_data_def
      by (cases out) (auto elim!: set_pmf_bindE split: prod.splits)
  next
    fix x t
    assume head: "Some (x,t) \<in> set_pmf (?M adversary_initial_state)"
    show "hash_target_budget (?B x t) ?tail (?K x)"
      by (rule hash_target_program_budget[OF fs_source_query_builder_tail_target[OF fixed bound nonempty head]])
  next
    fix x t
    assume head: "Some (x,t) \<in> set_pmf (?M adversary_initial_state)"
      and witness: "\<exists>out\<in>set_pmf ((?K x) t). ?E out"
    obtain source prefix ps data query_start where x_eq: "x=(source,(prefix,ps),data,query_start)"
      and lengths: "length(staged_trace_fri_roots data)=ceil_log clength \<and>
        length(staged_composition_fri_roots data)\<le>ceil_log(maxDegree+1)"
      by (rule fs_source_query_headE[OF fixed bound nonempty head]) blast
    obtain tail_result later where support: "Some (tail_result,later) \<in> set_pmf ((?K x) t)"
      and event: "?E (Some (tail_result,later))"
      using witness none by (auto simp: Bex_def split_option_ex)
    have clean: "\<not>hash_map_output_collision later"
      using event unfolding ro_query_head_dependent_fri_builder_merkle_target_hit_def by (cases tail_result) (auto split: prod.splits)
    have program: "hash_target_program ({}::'f set) ?tail (?K x)"
      by (rule fs_source_query_builder_tail_target[OF fixed bound nonempty head])
    have domain_start: "card(fmdom'(HashMap query_start))\<le>?q"
      by (rule fs_source_query_head_clean_tail_domain[OF fixed bound nonempty
        head[unfolded x_eq] program support clean])
      have target_card: "card (?B x t) \<le>
          ceil_log clength + ceil_log (maxDegree+1) + 2*?q"
        unfolding x_eq
        apply (simp only: prod.case)
        apply (rule fri_checked_builder_merkle_targets_card_bound_from_head[
          where data="ro_query_head_data data" and s=query_start and q="?q"])
          using lengths apply (simp add: ro_query_head_data_def)
         using lengths apply (simp add: ro_query_head_data_def)
        using domain_start apply simp
        done
      show "hash_target_budget_value (?B x t) ?tail \<le> fs_query_phase_error Q"
        unfolding hash_target_budget_value_def fs_query_phase_error_def
        apply (rule real_nat_divide_right_mono)
        using target_card by (rule mult_left_mono) simp
  qed
qed

end

end
