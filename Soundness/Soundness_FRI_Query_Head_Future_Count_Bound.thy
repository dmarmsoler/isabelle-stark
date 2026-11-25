(*  Title:      Soundness_FRI_Query_Head_Future_Count_Bound.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_Query_Head_Future_Count_Bound
  imports
  "Stark.Soundness_FRI_First_Root_RO_Actual_Query_Product" "Stark.Soundness_FRI_Query_Future_Count"
begin

context soundness
begin

lemma query_future_keys_eqI:
  assumes counter: "PQueryCounter t = PQueryCounter s"
    and lookup:
      "\<And>i x. fmlookup (HashMap t) (QueryIndexChallenge i x) =
        fmlookup (HashMap s) (QueryIndexChallenge i x)"
  shows "query_future_keys t = query_future_keys s"
unfolding query_future_keys_def fmlookup_dom'_iff counter
  using lookup by auto

lemma receive_trace_fri_challenge_query_future_keys_eq:
  assumes outcome:
    "Some (b, t) \<in> set_pmf (receive_trace_fri_challenge s)"
  shows "query_future_keys t = query_future_keys s"
proof (rule query_future_keys_eqI)
  show "PQueryCounter t = PQueryCounter s"
    using receive_trace_fri_challenge_counter_outcome[OF outcome] by simp
  show "fmlookup (HashMap t) (QueryIndexChallenge i x) =
      fmlookup (HashMap s) (QueryIndexChallenge i x)" for i x
    by (rule receive_trace_fri_challenge_preserves_other_lookup[OF outcome]) simp
qed

lemma receive_composition_fri_challenge_query_future_keys_eq:
  assumes outcome:
    "Some (b, t) \<in>
      set_pmf (receive_composition_fri_challenge s)"
  shows "query_future_keys t = query_future_keys s"
proof (rule query_future_keys_eqI)
  show "PQueryCounter t = PQueryCounter s"
    using receive_composition_fri_challenge_counter_outcome[OF outcome] by simp
  show "fmlookup (HashMap t) (QueryIndexChallenge i x) =
      fmlookup (HashMap s) (QueryIndexChallenge i x)" for i x
    by (rule receive_composition_fri_challenge_preserves_other_lookup[OF outcome]) simp
qed

lemma receive_alpha_challenge_query_future_keys_eq:
  assumes outcome:
    "Some (a, t) \<in> set_pmf (receive_alpha_challenge s)"
  shows "query_future_keys t = query_future_keys s"
proof (rule query_future_keys_eqI)
  show "PQueryCounter t = PQueryCounter s"
    using receive_alpha_challenge_counter_outcome[OF outcome] by simp
  show "fmlookup (HashMap t) (QueryIndexChallenge i x) =
      fmlookup (HashMap s) (QueryIndexChallenge i x)" for i x
    by (rule receive_alpha_challenge_preserves_other_lookup[OF outcome]) simp
qed

lemma receive_trace_fri_challenge_query_future_prequery_count_eq:
  assumes outcome:
    "Some (b, t) \<in> set_pmf (receive_trace_fri_challenge s)"
  shows
    "query_future_prequery_count t = query_future_prequery_count s"
  unfolding query_future_prequery_count_def
  using receive_trace_fri_challenge_query_future_keys_eq[OF outcome]
  by simp

lemma receive_composition_fri_challenge_query_future_prequery_count_eq:
  assumes outcome:
    "Some (b, t) \<in>
      set_pmf (receive_composition_fri_challenge s)"
  shows
    "query_future_prequery_count t = query_future_prequery_count s"
  unfolding query_future_prequery_count_def
  using receive_composition_fri_challenge_query_future_keys_eq[OF outcome]
  by simp

lemma receive_alpha_challenge_query_future_prequery_count_eq:
  assumes outcome:
    "Some (a, t) \<in> set_pmf (receive_alpha_challenge s)"
  shows
    "query_future_prequery_count t = query_future_prequery_count s"
  unfolding query_future_prequery_count_def
  using receive_alpha_challenge_query_future_keys_eq[OF outcome]
  by simp

lemma ro_staged_alpha_program_query_future_prequery_count_eq:
  assumes outcome:
    "Some (as, t) \<in> set_pmf ((ro_staged_alpha_program n) s)"
  shows
    "query_future_prequery_count t = query_future_prequery_count s"
  using outcome
  by (induction n arbitrary: s as t)
    (auto elim!: set_pmf_bindE
      dest!: receive_alpha_challenge_query_future_prequery_count_eq
        ro_record_staged_message_query_future_prequery_count_eq)

lemma ro_staged_trace_fri_program_query_future_prequery_count_bound:
  assumes controlled:
      "\<forall>j cs. j < length qs \<longrightarrow>
        controlled_ro_program (qs ! j) (trace_fri_root_stage A j cs)"
    and bound: "i + n \<le> length qs"
    and outcome:
      "Some ((roots, bs'), sent) \<in>
        set_pmf
          ((ro_staged_trace_fri_program A i n bs) builder)"
  shows
    "query_future_prequery_count sent \<le>
      query_future_prequery_count builder +
        sum_list (take n (drop i qs))"
  using outcome bound
proof (induction n arbitrary: i bs roots bs' builder sent)
  case 0
  then show ?case by simp
next
  case (Suc n)
  from Suc.prems(1) obtain root s1 s2 b s3 roots_tail bs_tail where
    stage_out:
      "Some (root, s1) \<in>
        set_pmf ((trace_fri_root_stage A i bs) builder)"
    and record_out:
      "Some ((), s2) \<in>
        set_pmf ((ro_record_staged_message root) s1)"
    and challenge_out:
      "Some (b, s3) \<in>
        set_pmf (receive_trace_fri_challenge s2)"
    and tail_out:
      "Some ((roots_tail, bs_tail), sent) \<in>
        set_pmf
          ((ro_staged_trace_fri_program A (Suc i) n (bs @ [b])) s3)"
    unfolding ro_staged_trace_fri_program.simps
    by (auto elim!: set_pmf_bindE split: prod.splits)
  have i_bound: "i < length qs"
    using Suc.prems(2) by simp
  have tail_bound: "Suc i + n \<le> length qs"
    using Suc.prems(2) by simp
  note stage = controlled_ro_program_query_future_prequery_count_bound[
    OF controlled[rule_format, OF i_bound] stage_out]
  note record_count = ro_record_staged_message_query_future_prequery_count_eq[OF record_out]
  note challenge = receive_trace_fri_challenge_query_future_prequery_count_eq[OF challenge_out]
  note rest = Suc.IH[OF tail_out tail_bound]
  show ?case using stage record_count challenge rest
    unfolding sum_list_take_Suc_drop[OF i_bound] by linarith
qed

lemma ro_staged_composition_fri_program_query_future_prequery_count_bound:
  assumes controlled:
      "\<forall>dg j cs. j < length qs \<longrightarrow>
        controlled_ro_program (qs ! j)
          (composition_fri_root_stage A dg j cs)"
    and bound: "i + n \<le> length qs"
    and outcome:
      "Some ((roots, bs'), sent) \<in>
        set_pmf
          ((ro_staged_composition_fri_program A dg i n bs) builder)"
  shows
    "query_future_prequery_count sent \<le>
      query_future_prequery_count builder +
        sum_list (take n (drop i qs))"
  using outcome bound
proof (induction n arbitrary: i bs roots bs' builder sent)
  case 0
  then show ?case by simp
next
  case (Suc n)
  from Suc.prems(1) obtain root s1 s2 b s3 roots_tail bs_tail where
    stage_out:
      "Some (root, s1) \<in>
        set_pmf ((composition_fri_root_stage A dg i bs) builder)"
    and record_out:
      "Some ((), s2) \<in>
        set_pmf ((ro_record_staged_message root) s1)"
    and challenge_out:
      "Some (b, s3) \<in>
        set_pmf (receive_composition_fri_challenge s2)"
    and tail_out:
      "Some ((roots_tail, bs_tail), sent) \<in>
        set_pmf
          ((ro_staged_composition_fri_program A dg (Suc i) n
              (bs @ [b])) s3)"
    unfolding ro_staged_composition_fri_program.simps
    by (auto elim!: set_pmf_bindE split: prod.splits)
  have i_bound: "i < length qs"
    using Suc.prems(2) by simp
  have tail_bound: "Suc i + n \<le> length qs"
    using Suc.prems(2) by simp
  note stage = controlled_ro_program_query_future_prequery_count_bound[
    OF controlled[rule_format, OF i_bound] stage_out]
  note record_count = ro_record_staged_message_query_future_prequery_count_eq[OF record_out]
  note challenge = receive_composition_fri_challenge_query_future_prequery_count_eq[OF challenge_out]
  note rest = Suc.IH[OF tail_out tail_bound]
  show ?case using stage record_count challenge rest
    unfolding sum_list_take_Suc_drop[OF i_bound] by linarith
qed

lemma ro_staged_first_trace_fri_root_prefix_program_query_future_count_bound:
  assumes trace_root:
      "controlled_ro_program q0 (trace_root_stage A)"
    and trace_length: "length qs = ceil_log clength"
    and trace_fri:
      "\<forall>j < length qs. \<forall>bs.
        controlled_ro_program (qs ! j) (trace_fri_root_stage A j bs)"
    and outcome:
      "Some (result, t) \<in>
        set_pmf
          ((ro_staged_first_trace_fri_root_prefix_program A) s)"
  shows
    "query_future_prequery_count t \<le>
      query_future_prequery_count s + q0 + sum_list (take 1 qs)"
proof (cases "ceil_log clength")
  case 0
  from outcome obtain fr s1 s2 where
    stage_out:
      "Some (fr, s1) \<in> set_pmf ((trace_root_stage A) s)"
    and record_out:
      "Some ((), s2) \<in>
        set_pmf ((ro_record_staged_message fr) s1)"
    and t_eq: "t = s2"
    unfolding ro_staged_first_trace_fri_root_prefix_program_def 0
    by (auto elim!: set_pmf_bindE)
  note stage = controlled_ro_program_query_future_prequery_count_bound[OF trace_root stage_out]
  note record_count = ro_record_staged_message_query_future_prequery_count_eq[OF record_out]
  have empty: "qs = []" using trace_length 0 by simp
  show ?thesis using stage record_count t_eq unfolding empty by simp
next
  case (Suc n)
  from outcome obtain fr s1 s2 first_root s3 s4 where
    trace_stage_out:
      "Some (fr, s1) \<in> set_pmf ((trace_root_stage A) s)"
    and trace_record_out:
      "Some ((), s2) \<in>
        set_pmf ((ro_record_staged_message fr) s1)"
    and fri_stage_out:
      "Some (first_root, s3) \<in>
        set_pmf ((trace_fri_root_stage A 0 []) s2)"
    and fri_record_out:
      "Some ((), s4) \<in>
        set_pmf ((ro_record_staged_message first_root) s3)"
    and t_eq: "t = s4"
    unfolding ro_staged_first_trace_fri_root_prefix_program_def Suc
    by (auto elim!: set_pmf_bindE)
  have index: "0 < length qs" using trace_length Suc by simp
  note root = controlled_ro_program_query_future_prequery_count_bound[OF trace_root trace_stage_out]
  note root_record = ro_record_staged_message_query_future_prequery_count_eq[OF trace_record_out]
  note fri = controlled_ro_program_query_future_prequery_count_bound[
    OF trace_fri[rule_format, OF index] fri_stage_out]
  note fri_record = ro_record_staged_message_query_future_prequery_count_eq[OF fri_record_out]
  have take: "sum_list (take 1 qs) = qs ! 0" using index by (cases qs) simp_all
  show ?thesis using root root_record fri fri_record unfolding take t_eq by linarith
qed

text \<open>The post-trace suffix has one selective query cost in both round cases.
Transcript hashing and alpha sampling remain free; the supported degree guard
justifies the composition-round cap. The returned value is arbitrary.\<close>

lemma query_future_count_header_tail:
  assumes composition_length: "length composition_qs = ceil_log (maxDegree + 1)"
    and trace_final: "\<forall>bs. controlled_ro_program trace_final_q (trace_final_stage A bs)"
    and degree: "\<forall>as. controlled_ro_program degree_q (degree_stage A as)"
    and composition_fri: "\<forall>dg j bs. j < length composition_qs \<longrightarrow>
      controlled_ro_program (composition_qs ! j) (composition_fri_root_stage A dg j bs)"
    and composition_final: "\<forall>dg bs. controlled_ro_program composition_final_q (composition_final_stage A dg bs)"
    and outcome: "Some (result,t) \<in> set_pmf ((do {
      tf \<leftarrow> trace_final_stage A bs;
      ro_record_staged_message tf;
      as \<leftarrow> ro_staged_alpha_program (length spec);
      dg \<leftarrow> degree_stage A as;
      ro_record_staged_message dg;
      (cr,cb) \<leftarrow> (assert (ceil_log (to_nat dg + 1) \<le> ceil_log (maxDegree + 1))
        \<bind> (\<lambda>_. ro_staged_composition_fri_program A dg 0 (ceil_log (to_nat dg + 1)) []));
      cf \<leftarrow> composition_final_stage A dg cb;
      ro_record_staged_message cf;
      return (f tf as dg (cr,cb) cf) }) s)"
  shows "query_future_prequery_count t \<le> query_future_prequery_count s +
    (trace_final_q + degree_q + sum_list composition_qs + composition_final_q)"
proof -
  have count_record:
    "Some (u,t) \<in> set_pmf (ro_record_staged_message x s) \<Longrightarrow>
      query_future_prequery_count t \<le> query_future_prequery_count s + 0" for u t x s
    using ro_record_staged_message_query_future_prequery_count_eq
    by (cases u) simp
  note controlled = controlled_ro_program_query_future_prequery_count_bound
  have alpha: "query_future_prequery_count t \<le> query_future_prequery_count s + 0"
    if "Some (x,t) \<in> set_pmf (ro_staged_alpha_program n s)" for x t s n
    using ro_staged_alpha_program_query_future_prequery_count_eq[OF that] by simp
  have composition:
    "query_future_prequery_count t \<le> query_future_prequery_count s + sum_list composition_qs"
    if out: "Some (x,t) \<in> set_pmf ((assert (ceil_log (to_nat dg + 1) \<le> ceil_log (maxDegree + 1))
      \<bind> (\<lambda>_. ro_staged_composition_fri_program A dg 0 (ceil_log (to_nat dg + 1)) [])) s)"
    for dg x t s
  proof -
    from out obtain roots bs where out': "Some ((roots,bs),t) \<in> set_pmf
      (ro_staged_composition_fri_program A dg 0 (ceil_log (to_nat dg + 1)) [] s)"
      and cap: "0 + ceil_log (to_nat dg + 1) \<le> length composition_qs"
      using composition_length by (cases x) (auto simp: assert_def elim!: set_pmf_bindE split: if_splits)
    note growth = ro_staged_composition_fri_program_query_future_prequery_count_bound[
      OF composition_fri cap out']
    show ?thesis using growth sum_list_take_le[of "ceil_log (to_nat dg + 1)" composition_qs] by (simp only: drop_0)
  qed
  have growth: "query_future_prequery_count t \<le> query_future_prequery_count s +
      (trace_final_q + (0 + (0 + (degree_q + (0 +
        (sum_list composition_qs + (composition_final_q + (0 + 0))))))))"
    using outcome
    apply -
    apply (erule supported_state_growth_bind)
    apply (rule controlled[OF trace_final[rule_format]]; assumption)
    apply (erule supported_state_growth_bind)
    apply (rule count_record; assumption)
    apply (erule supported_state_growth_bind)
    apply (rule alpha; assumption)
    apply (erule supported_state_growth_bind)
    apply (rule controlled[OF degree[rule_format]]; assumption)
    apply (erule supported_state_growth_bind)
    apply (rule count_record; assumption)
    apply (erule supported_state_growth_bind)
    apply (rule composition; assumption)
    apply (simp only: split_def)
    apply (erule supported_state_growth_bind)
    apply (rule controlled[OF composition_final[rule_format]]; assumption)
    apply (erule supported_state_growth_bind)
    apply (rule count_record; assumption)
    by (auto split: prod.splits)
  show ?thesis using growth by (simp add: add.assoc)
qed

lemma
  ro_checked_staged_after_first_trace_fri_root_prefix_program_query_future_count_bound:
  assumes trace_length: "length trace_qs = ceil_log clength"
    and composition_length:
      "length composition_qs = ceil_log (maxDegree + 1)"
    and trace_fri:
      "\<forall>j bs. j < length trace_qs \<longrightarrow>
        controlled_ro_program (trace_qs ! j)
          (trace_fri_root_stage A j bs)"
    and trace_final:
      "\<forall>bs. controlled_ro_program trace_final_q
        (trace_final_stage A bs)"
    and degree:
      "\<forall>as. controlled_ro_program degree_q (degree_stage A as)"
    and composition_fri:
      "\<forall>dg j bs. j < length composition_qs \<longrightarrow>
        controlled_ro_program (composition_qs ! j)
          (composition_fri_root_stage A dg j bs)"
    and composition_final:
      "\<forall>dg bs. controlled_ro_program composition_final_q
        (composition_final_stage A dg bs)"
    and outcome:
      "Some (data, t) \<in>
        set_pmf
          ((ro_checked_staged_after_first_trace_fri_root_prefix_program
              A prefix)
            s)"
  shows
    "query_future_prequery_count t \<le>
      query_future_prequery_count s +
        (sum_list (drop 1 trace_qs) +
         trace_final_q +
         degree_q +
         sum_list composition_qs +
         composition_final_q)"
proof -
  obtain fr trace_bs first_root where prefix_eq: "prefix = (fr, trace_bs, first_root)"
    by (cases prefix) auto
  let ?q = "trace_final_q + degree_q + sum_list composition_qs + composition_final_q"
  note suffix = query_future_count_header_tail[OF composition_length trace_final degree
    composition_fri composition_final, unfolded sm_bind_assoc]
  show ?thesis
  proof (cases "ceil_log clength")
    case 0
    have empty: "trace_qs = []" using trace_length 0 by simp
    have "query_future_prequery_count t \<le> query_future_prequery_count s + ?q"
      by (rule suffix) (use outcome in \<open>simp add:
        ro_checked_staged_after_first_trace_fri_root_prefix_program_def prefix_eq 0 Let_def split_def\<close>)
    then show ?thesis unfolding empty by (simp add: add.assoc)
  next
    case (Suc n)
    have trace: "query_future_prequery_count t \<le>
        query_future_prequery_count s + sum_list (drop 1 trace_qs)"
      if "Some (x,t) \<in> set_pmf (ro_staged_trace_fri_program A 1 n bs s)"
      for x t s bs
    proof -
      obtain roots bs' where pair: "x = (roots,bs')" by (cases x) auto
      have bound: "1 + n \<le> length trace_qs" using trace_length Suc by simp
      note growth = ro_staged_trace_fri_program_query_future_prequery_count_bound[
        OF trace_fri bound that[unfolded pair]]
      show ?thesis using growth trace_length Suc by simp
    qed
    have "query_future_prequery_count t \<le>
        query_future_prequery_count s + (0 + (sum_list (drop 1 trace_qs) + ?q))"
      using outcome
      unfolding ro_checked_staged_after_first_trace_fri_root_prefix_program_def prefix_eq Suc Let_def
      apply -
      apply (simp only: case_prod_conv nat.case)
      apply (erule supported_state_growth_bind)
      apply (metis add_0_right eq_refl receive_trace_fri_challenge_query_future_prequery_count_eq)
      apply (erule supported_state_growth_bind)
      apply (rule trace; assumption)
      apply (clarsimp split: prod.splits)
      apply (rule suffix)
      by (simp add: split_def)
    then show ?thesis by (simp add: add.assoc)
  qed
qed

definition staged_prequery_attacker_query_budget :: "staged_budgets \<Rightarrow> nat"
  where
    "staged_prequery_attacker_query_budget budgets =
      trace_root_budget budgets +
      sum_list (trace_fri_budgets budgets) +
      trace_final_budget budgets +
      degree_budget budgets +
      sum_list (composition_fri_budgets budgets) +
      composition_final_budget budgets"

lemma ro_checked_staged_first_root_query_head_program_query_future_count_bound:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
    and outcome:
      "Some (result, t) \<in>
        set_pmf
          ((ro_checked_staged_first_root_query_head_program A) s)"
  shows
    "query_future_prequery_count t \<le>
      query_future_prequery_count s +
        staged_prequery_attacker_query_budget budgets"
proof -
  let ?trace = "trace_fri_budgets budgets"
  let ?tail = "sum_list (drop 1 ?trace) + trace_final_budget budgets +
    degree_budget budgets + sum_list (composition_fri_budgets budgets) + composition_final_budget budgets"
  have prefix: "query_future_prequery_count t \<le> query_future_prequery_count s +
      (trace_root_budget budgets + sum_list (take 1 ?trace))"
    if "Some (x,t) \<in> set_pmf (ro_staged_first_trace_fri_root_prefix_program A s)" for x t s
    by (rule ro_staged_first_trace_fri_root_prefix_program_query_future_count_bound[unfolded add.assoc])
      (use wf controlled that in \<open>auto simp: staged_budget_wellformed_def staged_adversary_controlled_def\<close>)
  have suffix: "query_future_prequery_count t \<le> query_future_prequery_count s + ?tail"
    if "Some (x,t) \<in> set_pmf
      (ro_checked_staged_after_first_trace_fri_root_prefix_program A prefix s)" for x t s prefix
    by (rule ro_checked_staged_after_first_trace_fri_root_prefix_program_query_future_count_bound)
      (use wf controlled that in \<open>auto simp: staged_budget_wellformed_def staged_adversary_controlled_def\<close>)
  have growth: "query_future_prequery_count t \<le> query_future_prequery_count s +
      ((trace_root_budget budgets + sum_list (take 1 ?trace)) + (?tail + 0))"
    using outcome unfolding ro_checked_staged_first_root_query_head_program_def
    apply -
    apply (erule supported_state_growth_bind)
    apply (rule prefix; assumption)
    apply (erule supported_state_growth_bind)
    apply (rule suffix; assumption)
    by (auto elim!: set_pmf_bindE)
  have split: "sum_list (take 1 ?trace) + sum_list (drop 1 ?trace) = sum_list ?trace"
    by (metis append_take_drop_id sum_list_append)
  show ?thesis using growth split
    unfolding staged_prequery_attacker_query_budget_def by linarith
qed

lemma staged_prequery_plus_opening_budget:
  "staged_prequery_attacker_query_budget budgets +
      sum_list (query_opening_budgets budgets) =
    staged_attacker_query_budget budgets"
  unfolding staged_prequery_attacker_query_budget_def
    staged_attacker_query_budget_def
  by simp

end

end
