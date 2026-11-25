(*  Title:      Soundness_FRI_Weighted_Staged_Logging.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_Weighted_Staged_Logging
  imports
  "Stark.Soundness_FRI_Weighted_Program_Logging"
  "Stark.Staged_Security_Experiment_Core"
begin

context soundness
begin

lemma lo_bind_on_outcomes:
  fixes m :: "('a, 'f protocol_channel) state_monad"
    and k :: "'a \<Rightarrow> ('b, 'f protocol_channel) state_monad"
  assumes left: "lc_program q m"
    and right: "\<And>s x t. Some (x,t)\<in>set_pmf (m s) \<Longrightarrow> lc_program r (k x)"
  shows "lc_program (q+r) (m \<bind> k)"
  unfolding lc_program_generic
  by (rule oracle_program_bind_on_outcomes)
    (use left right in \<open>auto simp: lc_program_generic\<close>)

lemmas lc_program_zero = lc_preserving

lemmas lc_program_hash = lc_hash

lemmas lc_program_bind = lc_bind

lemmas lc_program_bind_on_outcomes = lo_bind_on_outcomes

lemmas controlled_ro_program_lc_program = lc_controlled

lemma lc_program_mono: "q \<le> r \<Longrightarrow> lc_program q m \<Longrightarrow> lc_program r m"
  by (rule lc_weaken)

lemma lc_program_get:
  "lc_program 0
    (get :: ('f protocol_channel, 'f protocol_channel) state_monad)"
  by (rule lc_program_zero)
    (rule hash_map_preserving_get)

lemma lc_program_assert:
  "lc_program 0
    (assert x :: (unit, 'f protocol_channel) state_monad)"
  by (rule lc_program_zero)
    (rule hash_map_preserving_assert)

lemma lc_program_modify:
  fixes f :: "'f protocol_channel \<Rightarrow> 'f protocol_channel"
  assumes "\<And>s. HashMap (f s) = HashMap s"
  shows "lc_program 0 (modify f)"
  by (rule lc_program_zero)
    (rule hash_map_preserving_modify[OF assms])

lemma lc_program_return:
  "lc_program 0
    (return x :: ('a, 'f protocol_channel) state_monad)"
  by (rule lc_program_zero)
    (rule hash_map_preserving_return)

lemma lc_program_ro_record_staged_message:
  "lc_program 1 (ro_record_staged_message x)"
proof -
  have "lc_program (0 + (1 + 0)) (ro_record_staged_message x)"
    unfolding ro_record_staged_message_def
    by (rule lc_program_bind[OF lc_program_get],
        rule lc_program_bind[OF lc_program_hash],
        rule lc_program_modify) simp
  then show ?thesis by simp
qed

lemma lc_program_ro_record_staged_messages:
  "lc_program (length xs) (ro_record_staged_messages xs)"
proof (induction xs)
  case Nil
  then show ?case
    unfolding ro_record_staged_messages_def
    by (simp add: lc_program_return)
next
  case (Cons x xs)
  have "lc_program (1 + length xs)
      (ro_record_staged_message x \<bind>
        (\<lambda>_. ro_record_staged_messages xs))"
    by (rule lc_program_bind)
      (rule lc_program_ro_record_staged_message,
        rule Cons.IH)
  then show ?case
    unfolding ro_record_staged_messages_def by simp
qed

lemma lc_program_receive_counted_tagged_random_field_element:
  assumes bump: "\<And>s. HashMap (bump s) = HashMap s"
  shows "lc_program 1
    (protocol_receive_counted_tagged_random_field_element counter bump tag ::
      ('f, 'f, unit) protocol_c_monad)"
proof -
  have "lc_program (0 + (1 + (0 + 0)))
      (protocol_receive_counted_tagged_random_field_element counter bump tag)"
    unfolding protocol_receive_counted_tagged_random_field_element_def
    by (rule lc_program_bind[OF lc_program_get],
        rule lc_program_bind[OF lc_program_hash],
        rule lc_program_bind[OF lc_program_modify[OF bump] lc_program_return])
  then show ?thesis by simp
qed

lemma lc_program_receive_query_index_challenge:
  "lc_program 1
    (receive_query_index_challenge :: ('f, 'f, unit) protocol_c_monad)"
  unfolding receive_query_index_challenge_def
  by (rule
    lc_program_receive_counted_tagged_random_field_element)
    simp

lemma lc_program_receive_trace_fri_challenge:
  "lc_program 1
    (receive_trace_fri_challenge :: ('f, 'f, unit) protocol_c_monad)"
  unfolding receive_trace_fri_challenge_def
  by (rule
    lc_program_receive_counted_tagged_random_field_element)
    simp

lemma lc_program_receive_composition_fri_challenge:
  "lc_program 1
    (receive_composition_fri_challenge :: ('f, 'f, unit) protocol_c_monad)"
  unfolding receive_composition_fri_challenge_def
  by (rule
    lc_program_receive_counted_tagged_random_field_element)
    simp

lemma lc_program_receive_alpha_challenge:
  "lc_program 1
    (receive_alpha_challenge :: ('f, 'f, unit) protocol_c_monad)"
  unfolding receive_alpha_challenge_def
  by (rule
    lc_program_receive_counted_tagged_random_field_element)
    simp

lemma lc_program_ro_staged_alpha_program:
  "lc_program (2 * n) (ro_staged_alpha_program n)"
proof (induction n)
  case 0
  then show ?case by (simp add: lc_program_return)
next
  case (Suc n)
  have "lc_program (1 + (1 + (2 * n + 0))) (ro_staged_alpha_program (Suc n))"
    unfolding ro_staged_alpha_program.simps
    by (rule lc_program_bind[OF lc_program_receive_alpha_challenge],
        rule lc_program_bind[OF lc_program_ro_record_staged_message],
        rule lc_program_bind[OF Suc.IH lc_program_return])
  then show ?case by simp
qed

lemma lc_program_ro_staged_trace_fri_program:
  assumes controlled: "staged_adversary_controlled budgets A"
    and bound: "i + n \<le> length (trace_fri_budgets budgets)"
  shows
    "lc_program
      (sum_list (take n (drop i (trace_fri_budgets budgets))) + 2 * n)
      (ro_staged_trace_fri_program A i n bs)"
  using bound
proof (induction n arbitrary: i bs)
  case 0
  then show ?case by (simp add: lc_program_return)
next
  case (Suc n)
  have i_bound: "i < length (trace_fri_budgets budgets)"
    using Suc.prems by simp
  have stage: "lc_program (trace_fri_budgets budgets ! i)
      (trace_fri_root_stage A i bs)"
    using controlled i_bound unfolding staged_adversary_controlled_def
    by (blast intro: controlled_ro_program_lc_program)
  have record_budget: "\<And>root. lc_program 1 (ro_record_staged_message root)"
    by (rule lc_program_ro_record_staged_message)
  have challenge: "lc_program 1
      (receive_trace_fri_challenge :: ('f, 'f protocol_channel) state_monad)"
    by (rule lc_program_receive_trace_fri_challenge)
  let ?tail = "sum_list (take n (drop (Suc i) (trace_fri_budgets budgets))) + 2 * n"
  have tail: "\<And>b'. lc_program ?tail
      (ro_staged_trace_fri_program A (Suc i) n (bs @ [b']))"
    by (rule Suc.IH) (use Suc.prems in simp)
  have whole: "lc_program (trace_fri_budgets budgets ! i + (1 + (1 + (?tail + 0))))
      (ro_staged_trace_fri_program A i (Suc n) bs)"
    unfolding ro_staged_trace_fri_program.simps
    by (rule lc_program_bind[OF stage], rule lc_program_bind[OF record_budget],
        rule lc_program_bind[OF challenge], rule lc_program_bind[OF tail])
       (simp add: lc_program_return split: prod.splits)
  have cost: "trace_fri_budgets budgets ! i + (1 + (1 + (?tail + 0))) =
      sum_list (take (Suc n) (drop i (trace_fri_budgets budgets))) + 2 * Suc n"
    using sum_list_take_Suc_drop[OF i_bound, of n] by simp
  show ?case using whole unfolding cost .
qed

lemma lc_program_ro_staged_composition_fri_program:
  assumes controlled: "staged_adversary_controlled budgets A"
    and bound: "i + n \<le> length (composition_fri_budgets budgets)"
  shows
    "lc_program
      (sum_list (take n (drop i (composition_fri_budgets budgets))) + 2 * n)
      (ro_staged_composition_fri_program A dg i n bs)"
  using bound
proof (induction n arbitrary: i bs)
  case 0
  then show ?case by (simp add: lc_program_return)
next
  case (Suc n)
  have i_bound: "i < length (composition_fri_budgets budgets)"
    using Suc.prems by simp
  have stage: "lc_program (composition_fri_budgets budgets ! i)
      (composition_fri_root_stage A dg i bs)"
    using controlled i_bound unfolding staged_adversary_controlled_def
    by (blast intro: controlled_ro_program_lc_program)
  have record_budget: "\<And>root. lc_program 1 (ro_record_staged_message root)"
    by (rule lc_program_ro_record_staged_message)
  have challenge: "lc_program 1
      (receive_composition_fri_challenge :: ('f, 'f protocol_channel) state_monad)"
    by (rule lc_program_receive_composition_fri_challenge)
  let ?tail = "sum_list (take n (drop (Suc i) (composition_fri_budgets budgets))) + 2 * n"
  have tail: "\<And>b'. lc_program ?tail
      (ro_staged_composition_fri_program A dg (Suc i) n (bs @ [b']))"
    by (rule Suc.IH) (use Suc.prems in simp)
  have whole: "lc_program (composition_fri_budgets budgets ! i + (1 + (1 + (?tail + 0))))
      (ro_staged_composition_fri_program A dg i (Suc n) bs)"
    unfolding ro_staged_composition_fri_program.simps
    by (rule lc_program_bind[OF stage], rule lc_program_bind[OF record_budget],
        rule lc_program_bind[OF challenge], rule lc_program_bind[OF tail])
       (simp add: lc_program_return split: prod.splits)
  have cost: "composition_fri_budgets budgets ! i + (1 + (1 + (?tail + 0))) =
      sum_list (take (Suc n) (drop i (composition_fri_budgets budgets))) + 2 * Suc n"
    using sum_list_take_Suc_drop[OF i_bound, of n] by simp
  show ?case using whole unfolding cost .
qed

lemma lc_program_guarded_ro_staged_composition_fri_program:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
  shows
    "lc_program
      (sum_list (composition_fri_budgets budgets) +
        2 * ceil_log (maxDegree + 1))
      (assert (ceil_log (to_nat dg + 1) \<le> ceil_log (maxDegree + 1)) \<bind>
        (\<lambda>_. ro_staged_composition_fri_program A dg 0
          (ceil_log (to_nat dg + 1)) []))"
proof (rule guarded_list_program_cost[where cost=lc_program
    and charges="composition_fri_budgets budgets" and overhead=2])
  show "lc_program (sum_list (composition_fri_budgets budgets) +
      2 * ceil_log (maxDegree+1)) throw"
    by (rule lc_program_mono[OF _ lc_program_zero[OF hash_map_preserving_throw]]) simp
next
  show "\<And>q r m. q \<le> r \<Longrightarrow> lc_program q m \<Longrightarrow> lc_program r m"
    by (rule lc_program_mono)
next
  assume bound: "ceil_log (to_nat dg+1) \<le> ceil_log (maxDegree+1)"
  have len: "0 + ceil_log (to_nat dg+1) \<le> length (composition_fri_budgets budgets)"
    using bound wf unfolding staged_budget_wellformed_def by simp
  show "lc_program (sum_list (take (ceil_log (to_nat dg+1))
      (composition_fri_budgets budgets)) + 2 * ceil_log (to_nat dg+1))
      (ro_staged_composition_fri_program A dg 0 (ceil_log (to_nat dg+1)) [])"
    using lc_program_ro_staged_composition_fri_program[OF controlled len] by simp
qed

lemma lc_program_ro_checked_staged_query_program:
  assumes controlled: "staged_adversary_controlled budgets A"
    and bound: "i + n \<le> length (query_opening_budgets budgets)"
  shows
    "lc_program
      (sum_list (take n (drop i (query_opening_budgets budgets))) +
        n +
        n * verifier_query_round_transcript_length 0 trace_roots
          composition_roots)
      (ro_checked_staged_query_program A trace_roots composition_roots i n)"
  using bound
proof (induction n arbitrary: i)
  case 0
  then show ?case by (simp add: lc_program_return)
next
  case (Suc n)
  let ?L = "verifier_query_round_transcript_length 0 trace_roots composition_roots"
  let ?tail = "sum_list (take n (drop (Suc i) (query_opening_budgets budgets))) +
    n + n * ?L"
  let ?tail_program =
    "ro_checked_staged_query_program A trace_roots composition_roots (Suc i) n"
  let ?continue = "\<lambda>chunk. ro_record_staged_messages chunk \<bind>
    (\<lambda>_. ?tail_program \<bind> (\<lambda>chunks. return (chunk # chunks)))"
  let ?valid = "\<lambda>raw chunk. verifier_query_round_chunk (index (to_nat raw))
    trace_roots composition_roots chunk"
  have i_bound: "i < length (query_opening_budgets budgets)"
    using Suc.prems by simp
  have stage: "\<And>raw. lc_program (query_opening_budgets budgets ! i)
      (query_opening_stage A i raw)"
  proof -
    fix raw
    have "controlled_ro_program (query_opening_budgets budgets ! i)
        (query_opening_stage A i raw)"
      using controlled i_bound unfolding staged_adversary_controlled_def by blast
    then show "lc_program (query_opening_budgets budgets ! i)
        (query_opening_stage A i raw)"
      by (rule controlled_ro_program_lc_program)
  qed
  have tail: "lc_program ?tail ?tail_program"
    by (rule Suc.IH) (use Suc.prems in simp)
  have after_check:
      "\<And>raw chunk. lc_program (0 + (?L + (?tail + 0)))
        (assert (?valid raw chunk) \<bind> (\<lambda>_. ?continue chunk))"
  proof (rule lc_program_bind_on_outcomes[OF lc_program_assert])
    fix raw chunk and s :: "'f protocol_channel" and x :: unit
      and t :: "'f protocol_channel"
    assume out: "Some (x,t) \<in> set_pmf ((assert (?valid raw chunk)) s)"
    have chunk_shape: "?valid raw chunk"
      using out unfolding assert_def
      by (cases "?valid raw chunk") auto
    have chunk_len: "length chunk = ?L"
      using verifier_query_round_chunk_length[OF chunk_shape]
        verifier_query_round_transcript_length_index_irrelevant
          [of "index (to_nat raw)" trace_roots composition_roots 0]
      by simp
    have recorded: "lc_program (length chunk + (?tail + 0)) (?continue chunk)"
      by (rule lc_program_bind[OF lc_program_ro_record_staged_messages])
        (rule lc_program_bind[OF tail], rule lc_program_return)
    show "lc_program (?L + (?tail + 0)) ((\<lambda>_. ?continue chunk) x)"
      using recorded chunk_len by simp
  qed
  have whole:
      "lc_program (1 + (query_opening_budgets budgets ! i +
          (0 + (?L + (?tail + 0)))))
        (ro_checked_staged_query_program A trace_roots composition_roots i (Suc n))"
    unfolding ro_checked_staged_query_program.simps Let_def
    by (rule lc_program_bind[OF lc_program_receive_query_index_challenge])
      (rule lc_program_bind[OF stage], rule after_check)
  have budget_eq:
      "1 + (query_opening_budgets budgets ! i + (0 + (?L + (?tail + 0)))) =
       sum_list (take (Suc n) (drop i (query_opening_budgets budgets))) +
         Suc n + Suc n * ?L"
    using sum_list_take_Suc_drop[OF i_bound, of n]
    by (simp add: algebra_simps)
  show ?case using whole unfolding budget_eq .
qed

lemma lc_program_ro_checked_staged_query_program_closed:
  assumes controlled: "staged_adversary_controlled budgets A"
    and bound: "i + n \<le> length (query_opening_budgets budgets)"
    and trace_len: "length trace_roots = ceil_log clength"
    and composition_len:
      "length composition_roots \<le> ceil_log (maxDegree + 1)"
  shows
    "lc_program
      (sum_list (take n (drop i (query_opening_budgets budgets))) + n +
        n * ro_checked_query_round_transcript_bound)
      (ro_checked_staged_query_program A trace_roots composition_roots i n)"
proof -
  let ?exact =
    "sum_list (take n (drop i (query_opening_budgets budgets))) + n +
      n * verifier_query_round_transcript_length 0 trace_roots composition_roots"
  let ?closed =
    "sum_list (take n (drop i (query_opening_budgets budgets))) + n +
      n * ro_checked_query_round_transcript_bound"
  have exact:
    "lc_program ?exact
      (ro_checked_staged_query_program A trace_roots composition_roots i n)"
    by (rule lc_program_ro_checked_staged_query_program[
      OF controlled bound])
  have len_le:
    "verifier_query_round_transcript_length 0 trace_roots composition_roots \<le>
      ro_checked_query_round_transcript_bound"
    by (rule
      verifier_query_round_transcript_length_le_ro_checked_query_round_transcript_bound[
        OF trace_len composition_len])
  have le: "?exact \<le> ?closed"
    using len_le by simp
  show ?thesis
    by (rule lc_program_mono[OF le exact])
qed

lemma lc_program_ro_checked_staged_transcript_program:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
  shows
    "lc_program
      (ro_checked_staged_transcript_hash_query_budget_for budgets)
      (ro_checked_staged_transcript_program A)"
proof -
  let ?T = "sum_list (trace_fri_budgets budgets) + 2 * ceil_log clength"
  let ?C = "sum_list (composition_fri_budgets budgets) + 2 * ceil_log (maxDegree + 1)"
  let ?Q = "sum_list (query_opening_budgets budgets) + rounds +
    rounds * ro_checked_query_round_transcript_bound"
  have stages:
    "lc_program (trace_root_budget budgets) (trace_root_stage A)"
    "\<And>bs. lc_program (trace_final_budget budgets) (trace_final_stage A bs)"
    "\<And>as. lc_program (degree_budget budgets) (degree_stage A as)"
    "\<And>dg bs. lc_program (composition_final_budget budgets) (composition_final_stage A dg bs)"
    using controlled unfolding staged_adversary_controlled_def
    by (blast intro: controlled_ro_program_lc_program)+
  have trace: "lc_program ?T (ro_staged_trace_fri_program A 0 (ceil_log clength) [])"
    using lc_program_ro_staged_trace_fri_program[
      where i=0 and n="ceil_log clength" and bs="[]", OF controlled] wf
    unfolding staged_budget_wellformed_def by simp
  have query: "lc_program ?Q (ro_checked_staged_query_program A tr cr 0 rounds)"
    if "length tr = ceil_log clength" "length cr \<le> ceil_log (maxDegree + 1)" for tr cr
    using lc_program_ro_checked_staged_query_program_closed[
      where i=0 and n=rounds and trace_roots=tr and composition_roots=cr,
      OF controlled _ that(1) that(2)] wf
    unfolding staged_budget_wellformed_def by simp
  let ?P = "(lc_program :: nat \<Rightarrow> ('f staged_proof_data,'f protocol_channel) state_monad \<Rightarrow> bool)"
  have whole: "lc_program
      ((trace_root_budget budgets) + (1 + (?T + ((trace_final_budget budgets) + (1 + ((2 * length
      spec) + ((degree_budget budgets) + (1 + (?C + ((composition_final_budget budgets) + (1 + (?Q +
      0))))))))))))
      (ro_checked_staged_transcript_program A)"
    apply (rule ro_checked_staged_transcript_cost_assembly[
      where P="?P" and q_root="trace_root_budget budgets" and q_record=1 and q_trace="?T"
        and q_trace_final="trace_final_budget budgets" and q_alpha="2 * length spec"
        and q_degree="degree_budget budgets" and q_composition="?C"
        and q_composition_final="composition_final_budget budgets" and q_query="?Q"])
    subgoal by (rule lc_program_return)
    subgoal by (rule lc_program_bind[OF stages(1)]; assumption)
    subgoal by (rule lc_program_bind[OF lc_program_ro_record_staged_message]; assumption)
    subgoal by (rule lc_program_bind_on_outcomes[OF trace]; assumption)
    subgoal by (rule lc_program_bind[OF stages(2)]; assumption)
    subgoal by (rule lc_program_bind[OF lc_program_ro_staged_alpha_program]; assumption)
    subgoal by (rule lc_program_bind[OF stages(3)]; assumption)
    subgoal by (rule lc_program_bind_on_outcomes[
      OF lc_program_guarded_ro_staged_composition_fri_program[OF wf controlled]]; assumption)
    subgoal by (rule lc_program_bind[OF stages(4)]; assumption)
    subgoal by (rule lc_program_bind) (rule query, assumption, assumption, assumption)
    done
  show ?thesis using whole
    unfolding ro_checked_staged_transcript_hash_query_budget_for_def
    by (simp add: algebra_simps)
qed

end

end
