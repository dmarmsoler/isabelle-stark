(*  Title:      FS_Alpha_Accounting.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory FS_Alpha_Accounting
 imports
  "Stark.FS_Challenge_Accounting"
begin

context soundness
begin

definition fs_alpha_side_event where
 "fs_alpha_side_event Q out \<longleftrightarrow>
   final_hash_collision_event out \<or>
   hash_new_output_hit_event {PState adversary_initial_state} adversary_initial_state out \<or>
   ro_checked_staged_first_root_prefix_merkle_target_hit out \<or>
   hash_state_relation_transition_event
     (conditioned_fri_relation_bounded (fs_builder_fresh_budget Q)
       robust_alpha_pivot_absorbed_query_relation)
     (HashMap adversary_initial_state) out"

definition fs_alpha_error where
 "fs_alpha_error Q =
   hash_collision_budget_value 0 (fs_builder_fresh_budget Q) +
   real(fs_builder_fresh_budget Q)/real size +
   ro_checked_staged_first_root_prefix_merkle_target_error (fs_replay_budgets Q) +
   real(fs_builder_fresh_budget Q*(1+(2*fs_builder_fresh_budget Q+2)))/real size"

lemma fs_alpha_side_recap:
 assumes fixed: "fs_fixed P" and bound: "fs_query_bound Q P"
   and support: "out\<in>set_pmf((ro_checked_staged_transcript_program_with_first_root_and_query_witnesses
       (fs_compile_replay A P)) adversary_initial_state)"
   and old: "ro_checked_staged_first_root_robust_alpha_pivot_side_event (fs_replay_budgets Q) out"
 shows "fs_alpha_side_event Q out"
proof (cases out)
 case None
 then show ?thesis using old
   unfolding ro_checked_staged_first_root_robust_alpha_pivot_side_event_def
     final_hash_collision_event_def hash_new_output_hit_event_def
     ro_checked_staged_first_root_prefix_merkle_target_hit_def
     hash_state_relation_transition_event_def by simp
next
 case (Some packed)
 obtain prefix prefix_state data query_start raws query_states t where packed:
   "packed=(((prefix,prefix_state),data,query_start,raws,query_states),t)"
   by (cases packed) (auto split: prod.splits)
 have outcome: "Some (((prefix,prefix_state),data,query_start,raws,query_states),t)
   \<in>set_pmf((ro_checked_staged_transcript_program_with_first_root_and_query_witnesses
       (fs_compile_replay A P)) adversary_initial_state)"
   using support unfolding Some packed .
 show ?thesis
 proof (cases "hash_map_output_collision t")
   case True
   then show ?thesis unfolding Some packed fs_alpha_side_event_def
     final_hash_collision_event_def by simp
 next
   case False
   have recap:
     "hash_state_relation_transition
       (conditioned_fri_relation_bounded (fs_builder_fresh_budget Q)
         robust_alpha_pivot_absorbed_query_relation)
       (HashMap adversary_initial_state) (HashMap t)"
     if rel: "hash_state_relation_transition
       (conditioned_fri_relation_bounded
         (ro_checked_staged_transcript_hash_query_budget_for (fs_replay_budgets Q))
         robust_alpha_pivot_absorbed_query_relation)
       (HashMap adversary_initial_state) (HashMap t)"
     by (rule fs_builder_bounded_recap[OF fixed bound outcome False rel])
   show ?thesis using old recap
     unfolding Some packed fs_alpha_side_event_def
       ro_checked_staged_first_root_robust_alpha_pivot_side_event_def
       robust_alpha_pivot_absorbed_query_relation_bounded_eq
       hash_state_relation_transition_event_def by auto
 qed
qed

lemma fs_compiled_alpha_bound_with_prefix_error:
  fixes prefix_cost :: real
  assumes false_statement: "\<not>exists_valid_trace"
    and fixed: "fs_fixed P" and bound: "fs_query_bound Q P"
    and nonempty: "0<ceil_log clength"
    and merkle: "wp_event
      (ro_checked_staged_transcript_program_with_first_root_and_query_witnesses (fs_compile_replay A P))
      ro_checked_staged_first_root_prefix_merkle_target_hit adversary_initial_state\<le>prefix_cost"
  shows "wp_event
      (ro_checked_staged_transcript_program_with_first_root_and_query_witnesses (fs_compile_replay A P))
      ro_checked_staged_first_root_robust_decoded_all_queries_consistent adversary_initial_state\<le>
    hash_collision_budget_value 0 (fs_builder_fresh_budget Q) +
    real (fs_builder_fresh_budget Q)/real size + prefix_cost +
    real (fs_builder_fresh_budget Q*(1+(2*fs_builder_fresh_budget Q+2)))/real size"
proof -
  let ?M = "ro_checked_staged_transcript_program_with_first_root_and_query_witnesses (fs_compile_replay A P)"
  let ?Collision = "final_hash_collision_event"
  let ?Initial = "hash_new_output_hit_event {PState adversary_initial_state} adversary_initial_state"
  let ?Merkle = "ro_checked_staged_first_root_prefix_merkle_target_hit"
  let ?Relation = "hash_state_relation_transition_event
    (conditioned_fri_relation_bounded (fs_builder_fresh_budget Q)
      robust_alpha_pivot_absorbed_query_relation) (HashMap adversary_initial_state)"
  let ?ledger = "[(?Collision,hash_collision_budget_value 0 (fs_builder_fresh_budget Q)),
    (?Initial,real (fs_builder_fresh_budget Q)/real size), (?Merkle,prefix_cost),
    (?Relation,real (fs_builder_fresh_budget Q*(1+(2*fs_builder_fresh_budget Q+2)))/real size)]"
  have wf: "staged_budget_wellformed (fs_replay_budgets Q)"
    by (rule fs_replay_budgets_wellformed)
  have controlled: "staged_adversary_controlled (fs_replay_budgets Q) (fs_compile_replay A P)"
    by (rule fs_compile_replay_controlled[OF bound fixed])
  have cover: "\<exists>(B,c)\<in>set ?ledger. B out"
    if support: "out\<in>set_pmf (?M adversary_initial_state)"
      and all: "ro_checked_staged_first_root_robust_decoded_all_queries_consistent out" for out
  proof -
    have "fs_alpha_side_event Q out"
      by (rule fs_alpha_side_recap[OF fixed bound support],
        rule ro_checked_staged_first_root_robust_decoded_all_queries_consistent_imp_alpha_pivot_side_event
          [OF false_statement wf controlled nonempty support all])
    then show ?thesis by (simp add: fs_alpha_side_event_def)
  qed
  have collision: "wp_event ?M ?Collision adversary_initial_state\<le>
    hash_collision_budget_value 0 (fs_builder_fresh_budget Q)"
    by (rule fs_builder_witness_collision[OF fixed bound])
  have initial: "wp_event ?M ?Initial adversary_initial_state\<le>
    real (fs_builder_fresh_budget Q)/real size"
    using fs_builder_witness_target[OF fixed bound, where A=A and B="{PState adversary_initial_state}"]
    by (simp add: hash_target_budget_value_def)
  have relation: "wp_event ?M ?Relation adversary_initial_state\<le>
    real (fs_builder_fresh_budget Q*(1+(2*fs_builder_fresh_budget Q+2)))/real size"
    by (rule fs_compiled_alpha_relation[OF fixed bound])
  have bounds: "wp_event ?M B adversary_initial_state\<le>c"
    if "(B,c)\<in>set ?ledger" for B c
    using that collision initial merkle relation by auto
  show ?thesis using native_event_ledger_bound[OF cover bounds]
    by (simp add: add.assoc)
qed

lemma fs_compiled_alpha_bound:
 assumes false_statement: "\<not>exists_valid_trace"
   and fixed: "fs_fixed P" and bound: "fs_query_bound Q P"
   and nonempty: "0<ceil_log clength"
 shows "wp_event
   (ro_checked_staged_transcript_program_with_first_root_and_query_witnesses
     (fs_compile_replay A P))
   ro_checked_staged_first_root_robust_decoded_all_queries_consistent
   adversary_initial_state \<le> fs_alpha_error Q"
proof -
 have wf: "staged_budget_wellformed (fs_replay_budgets Q)"
   by (rule fs_replay_budgets_wellformed)
 have controlled: "staged_adversary_controlled (fs_replay_budgets Q) (fs_compile_replay A P)"
   by (rule fs_compile_replay_controlled[OF bound fixed])
 show ?thesis
   unfolding fs_alpha_error_def
   by (rule fs_compiled_alpha_bound_with_prefix_error[OF false_statement fixed bound nonempty],
     rule wp_ro_checked_staged_first_root_prefix_merkle_target_hit_bound[OF nonempty wf controlled])
qed

end

end
