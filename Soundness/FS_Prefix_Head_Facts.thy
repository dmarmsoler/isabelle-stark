(*  Title:      FS_Prefix_Head_Facts.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory FS_Prefix_Head_Facts
  imports
  "Stark.FS_Prefix_Witness_Replay"
begin

context soundness
begin

lemma fs_source_query_headE:
  assumes fixed: "fs_fixed P" and bound: "fs_query_bound Q P"
    and nonempty: "0 < ceil_log clength"
    and head: "Some (head_output,t) \<in> set_pmf ((fs_source_query_head A P) adversary_initial_state)"
  obtains source prefix prefix_state data query_start where
    "head_output = (source, (prefix,prefix_state), data, query_start)"
    "Some (((prefix,prefix_state),data,query_start),t) \<in>
      set_pmf ((ro_checked_staged_first_root_query_head_program
        (fs_compile_replay A P)) adversary_initial_state)"
    "t = query_start"
    "length (staged_trace_fri_roots data) = ceil_log clength \<and>
      length (staged_composition_fri_roots data) \<le> ceil_log (maxDegree+1)"
    "\<And>later. query_start \<le> later \<Longrightarrow> \<not> hash_map_output_collision later \<Longrightarrow>
      card (fmdom' (HashMap query_start)) \<le> fs_prefix_head_budget Q"
proof -
  obtain source prefix prefix_state data query_start where
    eq: "head_output = (source, (prefix,prefix_state), data, query_start)"
    by (cases head_output) (auto split: prod.splits)
  have projected: "Some (((prefix,prefix_state),data,query_start),t) \<in>
      set_pmf ((ro_checked_staged_first_root_query_head_program
        (fs_compile_replay A P)) adversary_initial_state)"
    using fs_source_query_head_projection[OF fixed head[unfolded eq]] by simp
  have state: "t = query_start"
    by (rule ro_checked_staged_first_root_query_head_program_state[OF projected])
  have lengths: "length (staged_trace_fri_roots data) = ceil_log clength \<and>
      length (staged_composition_fri_roots data) \<le> ceil_log (maxDegree+1)"
    by (rule ro_checked_staged_first_root_query_head_program_output_lengths[OF nonempty projected])
  have domain: "card (fmdom' (HashMap query_start)) \<le> fs_prefix_head_budget Q"
    if "query_start \<le> later" "\<not> hash_map_output_collision later" for later
    by (rule fs_prefix_head_domain[OF fixed bound nonempty projected that])
  show thesis by (rule that[OF eq projected state lengths domain])
qed

lemma fs_source_query_builder_tail_target:
  assumes fixed: "fs_fixed P" and bound: "fs_query_bound Q P" and nonempty: "0<ceil_log clength"
    and head: "Some (x,t) \<in> set_pmf ((fs_source_query_head A P) adversary_initial_state)"
  shows "hash_target_program B fs_prefix_tail_budget (fs_source_query_builder_tail A x)"
proof -
  obtain source prefix ps data qs where eq: "x=(source,(prefix,ps),data,qs)"
    and lengths: "length(staged_trace_fri_roots data)=ceil_log clength"
      "length(staged_composition_fri_roots data)\<le>ceil_log(maxDegree+1)"
    by (rule fs_source_query_headE[OF fixed bound nonempty head]) blast
  have "hash_target_program B (fs_prefix_tail_budget+0) (fs_source_query_builder_tail A x)"
    unfolding eq
    apply (simp only: prod.case)
    apply (rule hash_target_program_bind[OF fs_prefix_fixed_query_target[OF lengths]])
    by (auto simp: hash_target_program_return split: prod.splits)
  then show ?thesis by simp
qed

lemma fs_source_query_security_tail_target:
  assumes fixed: "fs_fixed P" and bound: "fs_query_bound Q P" and nonempty: "0<ceil_log clength"
    and head: "Some (x,t) \<in> set_pmf ((fs_source_query_head A P) adversary_initial_state)"
  shows "hash_target_program B (fs_prefix_tail_budget+ro_verifier_hash_query_budget)
    (fs_source_query_security_tail A x)"
proof -
  obtain source prefix ps data qs where eq: "x=(source,(prefix,ps),data,qs)"
    and lengths: "length(staged_trace_fri_roots data)=ceil_log clength"
      "length(staged_composition_fri_roots data)\<le>ceil_log(maxDegree+1)"
    by (rule fs_source_query_headE[OF fixed bound nonempty head]) blast
  show ?thesis unfolding eq
    by (simp only: prod.case; rule fs_prefix_fixed_query_verifier_target[OF lengths])
qed

lemma fs_source_query_head_clean_tail_domain:
  assumes fixed: "fs_fixed P" and bound: "fs_query_bound Q P" and nonempty: "0<ceil_log clength"
    and head: "Some ((source,prefix,data,qs),t) \<in>
      set_pmf ((fs_source_query_head A P) adversary_initial_state)"
    and program: "hash_target_program B n m"
    and tail: "Some (result,later) \<in> set_pmf (m t)"
    and clean: "\<not>hash_map_output_collision later"
  shows "card(fmdom'(HashMap qs))\<le>fs_prefix_head_budget Q"
proof -
  have ext: "t\<le>later"
    using program tail unfolding hash_target_program_def hash_extension_preserving_def by blast
  show ?thesis
    by (rule fs_source_query_headE[OF fixed bound nonempty head]) (use ext clean in auto)
qed

end

end
