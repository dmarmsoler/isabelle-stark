(*  Title:      Soundness_FRI_Conditioned_Execution_Evidence.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_Conditioned_Execution_Evidence
imports "Stark.Soundness_FRI_Conditioned_Prequery_Outcome_Bridge"
  "Stark.Soundness_FRI_RO_Actual_Query_Zero_Round_Composition_Classification"
  "Stark.Soundness_FRI_RO_Actual_Query_Zero_Round_State_Relation"
begin

text \<open>Supported accepting-execution evidence and residual transitions cover
both zero and positive trace-FRI rounds. Each case uses its actual existing
provider; the protocol, observations and target predicates are unchanged.\<close>

setup \<open>Sign.root_path #> Sign.add_path "Soundness_FRI_Conditioned_Zero_Round_Outcome_Bridge"\<close>
context soundness
begin

lemma checked_builder_zero_round_conditioned_residual_imp_bounded_relation_transition:
  assumes zero: "ceil_log clength = 0"
    and wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
    and outcome:
      "Some ((((prefix, prefix_state), data, query_start, raws, query_states),
          attacker_state)) \<in>
        set_pmf
          ((ro_checked_staged_transcript_program_with_first_root_and_query_witnesses
              A)
            adversary_initial_state)"
    and clean: "\<not> hash_map_output_collision attacker_state"
    and no_initial:
      "PState adversary_initial_state \<notin>
        hash_map_output_values attacker_state"
    and degree_bound: "to_nat (staged_degree data) \<le> maxDegree"
    and residual:
      "map (\<lambda>raw. index (to_nat raw)) raws \<in>
        ro_conditioned_combined_residual_query_lists
          (HashMap attacker_state)
          (staged_trace_root data)
          (staged_trace_fri_roots data)
          (staged_trace_final data)
          (staged_alphas data)
          (staged_degree data)
          (staged_composition_fri_roots data)
          (staged_composition_final data)"
  shows
    "hash_state_relation_transition
      (conditioned_fri_relation_bounded
        (ro_checked_staged_transcript_hash_query_budget_for budgets)
        ro_conditioned_augmented_absorbed_query_relation)
      (HashMap adversary_initial_state)
      (HashMap attacker_state)"
proof -
  have counter_start: "PQueryCounter query_start = 0"
    using ro_checked_staged_transcript_program_with_first_root_zero_fields[
      OF zero wf controlled outcome] by blast
  note chains =
    ro_checked_staged_transcript_zero_round_header_query_prefix_chain[
      OF zero wf controlled outcome clean rounds_positive]
  show ?thesis
    by (rule checked_builder_conditioned_residual_chains_imp_bounded_relation_transition[
        OF wf controlled outcome clean no_initial degree_bound residual
          counter_start];
      use chains in blast)
qed

end
setup \<open>Sign.root_path #> Sign.add_path "Soundness_FRI_Conditioned_Execution_Evidence"\<close>
context soundness
begin

lemma checked_builder_conditioned_residual_imp_bounded_relation_transition_all_rounds:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
    and outcome:
      "Some ((((prefix, prefix_state), data, query_start, raws, query_states),
          attacker_state)) \<in>
        set_pmf
          ((ro_checked_staged_transcript_program_with_first_root_and_query_witnesses
              A)
            adversary_initial_state)"
    and clean: "\<not> hash_map_output_collision attacker_state"
    and no_initial:
      "PState adversary_initial_state \<notin>
        hash_map_output_values attacker_state"
    and degree_bound: "to_nat (staged_degree data) \<le> maxDegree"
    and residual:
      "map (\<lambda>raw. index (to_nat raw)) raws \<in>
        ro_conditioned_combined_residual_query_lists
          (HashMap attacker_state)
          (staged_trace_root data)
          (staged_trace_fri_roots data)
          (staged_trace_final data)
          (staged_alphas data)
          (staged_degree data)
          (staged_composition_fri_roots data)
          (staged_composition_final data)"
  shows
    "hash_state_relation_transition
      (conditioned_fri_relation_bounded
        (ro_checked_staged_transcript_hash_query_budget_for budgets)
        ro_conditioned_augmented_absorbed_query_relation)
      (HashMap adversary_initial_state)
      (HashMap attacker_state)"
proof (cases "ceil_log clength = 0")
  case True
  show ?thesis
    by (rule checked_builder_zero_round_conditioned_residual_imp_bounded_relation_transition[
      OF True wf controlled outcome clean no_initial degree_bound residual])
next
  case False
  then have nonempty: "0 < ceil_log clength" by simp
  show ?thesis
    by (rule checked_builder_conditioned_residual_imp_bounded_relation_transition[
      OF wf controlled nonempty outcome clean no_initial degree_bound residual])
qed

end
end
