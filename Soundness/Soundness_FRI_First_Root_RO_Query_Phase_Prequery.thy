(*  Title:      Soundness_FRI_First_Root_RO_Query_Phase_Prequery.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_First_Root_RO_Query_Phase_Prequery
  imports
  "Stark.Soundness_FRI_First_Root_RO_Actual_Query_Product" "Stark.Controlled_RO_State_Relation"
begin

context soundness
begin

lemma hash_relation_program_ro_checked_staged_query_program_with_witnesses_closed:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
    and fibers: "\<And>x. card {y. R x y} \<le> b"
    and trace_len: "length trace_roots = ceil_log clength"
    and composition_len:
      "length composition_roots \<le> ceil_log (maxDegree + 1)"
  shows
    "hash_relation_program R b
      (sum_list (query_opening_budgets budgets) + rounds +
        rounds * ro_checked_query_round_transcript_bound)
      (ro_checked_staged_query_program_with_witnesses A trace_roots
        composition_roots query_state 0 rounds)"
proof (rule hash_relation_program_of_projection[
    where project="\<lambda>(raws, query_states, chunks). chunks"
      and n="ro_checked_staged_query_program A trace_roots
        composition_roots 0 rounds"])
  show
    "ro_checked_staged_query_program_with_witnesses A trace_roots
        composition_roots query_state 0 rounds \<bind>
        (\<lambda>x. return (case x of
          (raws, query_states, chunks) \<Rightarrow> chunks)) =
      ro_checked_staged_query_program A trace_roots composition_roots 0 rounds"
    using ro_checked_staged_query_program_with_witnesses_projection[
      of A trace_roots composition_roots query_state 0 rounds]
    by (simp add: split_def)
  have len: "0 + rounds \<le> length (query_opening_budgets budgets)"
    using wf unfolding staged_budget_wellformed_def by simp
  have exact:
    "hash_relation_program R b
      (sum_list
          (take rounds (drop 0 (query_opening_budgets budgets))) +
        rounds + rounds * ro_checked_query_round_transcript_bound)
      (ro_checked_staged_query_program A trace_roots composition_roots
        0 rounds)"
    by (rule hash_relation_program_ro_checked_staged_query_program_closed[
          OF controlled len fibers trace_len composition_len])
  then show
    "hash_relation_program R b
      (sum_list (query_opening_budgets budgets) + rounds +
        rounds * ro_checked_query_round_transcript_bound)
      (ro_checked_staged_query_program A trace_roots composition_roots
        0 rounds)"
    using wf unfolding staged_budget_wellformed_def by simp
qed

lemma ro_checked_staged_transcript_program_with_first_root_and_query_witnesses_outcome:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
    and outcome:
      "Some ((((prefix, prefix_state), data, query_start, raws, query_states),
          attacker_state)) \<in>
        set_pmf
          ((ro_checked_staged_transcript_program_with_first_root_and_query_witnesses
              A)
            s)"
  shows
    "length raws = rounds \<and>
     length query_states = rounds \<and>
     length (staged_query_chunks data) = rounds \<and>
     query_start \<le> attacker_state \<and>
     (\<forall>j < rounds.
       fmlookup (HashMap attacker_state)
         (QueryIndexChallenge
           (PQueryCounter (query_states ! j))
           (PState (query_states ! j))) =
         Some (raws ! j))"
proof -
  obtain head_data head_state query_chunks where
    head:
      "Some (((prefix, prefix_state), head_data, query_start), head_state) \<in>
        set_pmf
          ((ro_checked_staged_first_root_query_head_program A) s)"
    and tail:
      "Some ((raws, query_states, query_chunks), attacker_state) \<in>
        set_pmf
          ((ro_checked_staged_query_program_with_witnesses A
              (staged_trace_fri_roots head_data)
              (staged_composition_fri_roots head_data)
              query_start 0 rounds)
            head_state)"
    and data_eq:
      "data = head_data\<lparr>staged_query_chunks := query_chunks\<rparr>"
    using outcome
    unfolding
      ro_checked_staged_transcript_program_with_first_root_and_query_witnesses_def
    by (auto elim!: set_pmf_bindE split: prod.splits)
  have head_state_eq: "head_state = query_start"
    by (rule ro_checked_staged_first_root_query_head_program_state[OF head])
  have bound: "0 + rounds \<le> length (query_opening_budgets budgets)"
    using wf unfolding staged_budget_wellformed_def by simp
  have props:
    "length raws = rounds \<and>
     length query_states = rounds \<and>
     length query_chunks = rounds \<and>
     query_start \<le> attacker_state \<and>
     PQueryCounter attacker_state = PQueryCounter query_start + rounds \<and>
     (\<forall>j < rounds.
       query_states ! j \<le> attacker_state \<and>
       PQueryCounter (query_states ! j) = PQueryCounter query_start + j \<and>
       fmlookup (HashMap attacker_state)
         (QueryIndexChallenge
           (PQueryCounter (query_states ! j))
           (PState (query_states ! j))) =
         Some (raws ! j) \<and>
       verifier_query_round_chunk (index (to_nat (raws ! j)))
         (staged_trace_fri_roots head_data)
         (staged_composition_fri_roots head_data)
         (query_chunks ! j)) \<and>
     (\<forall>raw \<in> set raws. index (to_nat raw) < clength * scale)"
    by (rule ro_checked_staged_query_program_with_witnesses_outcome[
          OF controlled bound])
      (use tail head_state_eq in simp)
  show ?thesis
    using props data_eq by auto
qed

end

end
