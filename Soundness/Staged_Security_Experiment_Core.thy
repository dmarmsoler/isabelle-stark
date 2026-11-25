(*  Title:      Staged_Security_Experiment_Core.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Staged_Security_Experiment_Core
  imports
  "Stark.Controlled_RO"
begin

record staged_budgets =
  trace_root_budget :: nat
  trace_fri_budgets :: "nat list"
  trace_final_budget :: nat
  degree_budget :: nat
  composition_fri_budgets :: "nat list"
  composition_final_budget :: nat
  query_opening_budgets :: "nat list"

record 'f staged_adversary =
  trace_root_stage :: "('f, 'f protocol_channel) state_monad"
  trace_fri_root_stage ::
    "nat \<Rightarrow> 'f list \<Rightarrow> ('f, 'f protocol_channel) state_monad"
  trace_final_stage ::
    "'f list \<Rightarrow> ('f, 'f protocol_channel) state_monad"
  degree_stage ::
    "'f list \<Rightarrow> ('f, 'f protocol_channel) state_monad"
  composition_fri_root_stage ::
    "'f \<Rightarrow> nat \<Rightarrow> 'f list \<Rightarrow>
      ('f, 'f protocol_channel) state_monad"
  composition_final_stage ::
    "'f \<Rightarrow> 'f list \<Rightarrow> ('f, 'f protocol_channel) state_monad"
  query_opening_stage ::
    "nat \<Rightarrow> 'f \<Rightarrow> ('f list, 'f protocol_channel) state_monad"

record 'f staged_proof_data =
  staged_trace_root :: 'f
  staged_trace_fri_roots :: "'f list"
  staged_trace_fri_challenges :: "'f list"
  staged_trace_final :: 'f
  staged_alphas :: "'f list"
  staged_degree :: 'f
  staged_composition_fri_roots :: "'f list"
  staged_composition_fri_challenges :: "'f list"
  staged_composition_final :: 'f
  staged_query_chunks :: "'f list list"

context soundness
begin

lemma wp_event_bind_return_map:
  fixes m :: "('x, 'f protocol_channel) state_monad"
  shows
    "wp_event (m \<bind> (\<lambda>x. return (f x))) P s =
      wp_event m (\<lambda>out. case out of None \<Rightarrow> P None
        | Some (x, t) \<Rightarrow> P (Some (f x, t))) s"
  by (rule wp_event_bind_result_map)

definition staged_budget_wellformed :: "staged_budgets \<Rightarrow> bool"
  where
    "staged_budget_wellformed budgets \<longleftrightarrow>
      length (trace_fri_budgets budgets) = ceil_log clength \<and>
      length (composition_fri_budgets budgets) =
        ceil_log (maxDegree + 1) \<and>
      length (query_opening_budgets budgets) = rounds"

definition staged_adversary_controlled
  :: "staged_budgets \<Rightarrow> 'f staged_adversary \<Rightarrow> bool"
  where
    "staged_adversary_controlled budgets A \<longleftrightarrow>
      controlled_ro_program (trace_root_budget budgets)
        (trace_root_stage A) \<and>
      (\<forall>i bs.
        i < length (trace_fri_budgets budgets) \<longrightarrow>
        controlled_ro_program (trace_fri_budgets budgets ! i)
          (trace_fri_root_stage A i bs)) \<and>
      (\<forall>bs.
        controlled_ro_program (trace_final_budget budgets)
          (trace_final_stage A bs)) \<and>
      (\<forall>as.
        controlled_ro_program (degree_budget budgets)
          (degree_stage A as)) \<and>
      (\<forall>dg i bs.
        i < length (composition_fri_budgets budgets) \<longrightarrow>
        controlled_ro_program (composition_fri_budgets budgets ! i)
          (composition_fri_root_stage A dg i bs)) \<and>
      (\<forall>dg bs.
        controlled_ro_program (composition_final_budget budgets)
          (composition_final_stage A dg bs)) \<and>
      (\<forall>i raw.
        i < length (query_opening_budgets budgets) \<longrightarrow>
        controlled_ro_program (query_opening_budgets budgets ! i)
          (query_opening_stage A i raw))"

definition staged_attacker_query_budget :: "staged_budgets \<Rightarrow> nat"
  where
    "staged_attacker_query_budget budgets =
      trace_root_budget budgets +
      sum_list (trace_fri_budgets budgets) +
      trace_final_budget budgets +
      degree_budget budgets +
      sum_list (composition_fri_budgets budgets) +
      composition_final_budget budgets +
      sum_list (query_opening_budgets budgets)"

definition staged_trace_fri_search_queries
  :: "staged_budgets \<Rightarrow> nat \<Rightarrow> nat"
  where
    "staged_trace_fri_search_queries budgets i =
      trace_root_budget budgets +
      sum_list (take (Suc i) (trace_fri_budgets budgets)) + i"

definition ro_record_staged_message
  :: "'f \<Rightarrow> (unit, 'f protocol_channel) state_monad"
  where
    "ro_record_staged_message x =
      do {
        s \<leftarrow> get;
        h \<leftarrow> (hash (TranscriptAbsorb (PState s) x) ::
          ('f, 'f protocol_channel) state_monad);
        modify
          (\<lambda>s. s\<lparr>
            PState := h,
            PTranscript := PTranscript s @ [x]\<rparr>)
      }"

definition ro_record_staged_messages
  :: "'f list \<Rightarrow> (unit, 'f protocol_channel) state_monad"
  where
    "ro_record_staged_messages xs = mfold2 ro_record_staged_message xs"

primrec ro_staged_trace_fri_program
  :: "'f staged_adversary \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'f list \<Rightarrow>
      ('f list \<times> 'f list, 'f protocol_channel) state_monad"
where
  "ro_staged_trace_fri_program A i 0 bs = return ([], bs)"
| "ro_staged_trace_fri_program A i (Suc n) bs =
    do {
      root \<leftarrow> trace_fri_root_stage A i bs;
      ro_record_staged_message root;
      b \<leftarrow> receive_trace_fri_challenge;
      (roots, bs') \<leftarrow> ro_staged_trace_fri_program A (Suc i) n (bs @ [b]);
      return (root # roots, bs')
    }"

primrec ro_staged_alpha_program
  :: "nat \<Rightarrow> ('f list, 'f protocol_channel) state_monad"
where
  "ro_staged_alpha_program 0 = return []"
| "ro_staged_alpha_program (Suc n) =
    do {
      a \<leftarrow> receive_alpha_challenge;
      ro_record_staged_message a;
      as \<leftarrow> ro_staged_alpha_program n;
      return (a # as)
    }"

primrec ro_staged_composition_fri_program
  :: "'f staged_adversary \<Rightarrow> 'f \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow>
      'f list \<Rightarrow>
      ('f list \<times> 'f list, 'f protocol_channel) state_monad"
where
  "ro_staged_composition_fri_program A dg i 0 bs = return ([], bs)"
| "ro_staged_composition_fri_program A dg i (Suc n) bs =
    do {
      root \<leftarrow> composition_fri_root_stage A dg i bs;
      ro_record_staged_message root;
      b \<leftarrow> receive_composition_fri_challenge;
      (roots, bs') \<leftarrow>
        ro_staged_composition_fri_program A dg (Suc i) n (bs @ [b]);
      return (root # roots, bs')
    }"

primrec ro_checked_staged_query_program
  :: "'f staged_adversary \<Rightarrow> 'f list \<Rightarrow> 'f list \<Rightarrow>
      nat \<Rightarrow> nat \<Rightarrow> ('f list list, 'f protocol_channel) state_monad"
where
  "ro_checked_staged_query_program A trace_roots composition_roots i 0 =
    return []"
| "ro_checked_staged_query_program A trace_roots composition_roots i (Suc n) =
    do {
      raw \<leftarrow> receive_query_index_challenge;
      let idx = index (to_nat raw);
      chunk \<leftarrow> query_opening_stage A i raw;
      assert
        (verifier_query_round_chunk idx trace_roots composition_roots chunk);
      ro_record_staged_messages chunk;
      chunks \<leftarrow>
        ro_checked_staged_query_program A trace_roots composition_roots
          (Suc i) n;
      return (chunk # chunks)
    }"

definition ro_checked_staged_transcript_program
  :: "'f staged_adversary \<Rightarrow>
      ('f staged_proof_data, 'f protocol_channel) state_monad"
  where
    "ro_checked_staged_transcript_program A =
      do {
        fr \<leftarrow> trace_root_stage A;
        ro_record_staged_message fr;
        (trace_roots, trace_bs) \<leftarrow>
          ro_staged_trace_fri_program A 0 (ceil_log clength) [];
        trace_final \<leftarrow> trace_final_stage A trace_bs;
        ro_record_staged_message trace_final;
        as \<leftarrow> ro_staged_alpha_program (length spec);
        dg \<leftarrow> degree_stage A as;
        ro_record_staged_message dg;
        let composition_rounds = ceil_log (to_nat dg + 1);
        assert (composition_rounds \<le> ceil_log (maxDegree + 1));
        (composition_roots, composition_bs) \<leftarrow>
          ro_staged_composition_fri_program A dg 0 composition_rounds [];
        composition_final \<leftarrow>
          composition_final_stage A dg composition_bs;
        ro_record_staged_message composition_final;
        query_chunks \<leftarrow>
          ro_checked_staged_query_program A trace_roots composition_roots
            0 rounds;
        return
          \<lparr>staged_trace_root = fr,
           staged_trace_fri_roots = trace_roots,
           staged_trace_fri_challenges = trace_bs,
           staged_trace_final = trace_final,
           staged_alphas = as,
           staged_degree = dg,
           staged_composition_fri_roots = composition_roots,
           staged_composition_fri_challenges = composition_bs,
           staged_composition_final = composition_final,
           staged_query_chunks = query_chunks\<rparr>
      }"

definition staged_proof_transcript :: "'f staged_proof_data \<Rightarrow> 'f list"
  where
    "staged_proof_transcript data =
      verifier_header_messages
        (staged_trace_root data)
        (staged_trace_fri_roots data)
        (staged_trace_final data)
        (staged_alphas data)
        (staged_degree data)
        (staged_composition_fri_roots data)
        (staged_composition_final data) @
      List.concat (staged_query_chunks data)"

lemma verifier_query_round_transcript_length_index_irrelevant:
  "verifier_query_round_transcript_length idx trace_roots composition_roots =
   verifier_query_round_transcript_length idx' trace_roots composition_roots"
  unfolding verifier_query_round_transcript_length_def
    query_decommitment_transcript_length_def powers_scaled_def
  by simp

end

setup \<open>Sign.root_path #> Sign.add_path "Staged_Security_Experiment_RO_Budgets"\<close>

context soundness
begin

definition ro_checked_query_round_transcript_bound :: nat where
  "ro_checked_query_round_transcript_bound =
    query_decommitment_transcript_length 0 +
    fri_layers_transcript_length (ceil_log clength) (clength * scale) +
    fri_layers_transcript_length (ceil_log (maxDegree + 1))
      (clength * scale)"

lemma fri_layers_transcript_length_mono_layers:
  assumes "m \<le> n"
  shows "fri_layers_transcript_length m len \<le>
    fri_layers_transcript_length n len"
  using assms
proof (induction m arbitrary: n len)
  case 0
  then show ?case by simp
next
  case (Suc m)
  then obtain n' where n_eq: "n = Suc n'"
    by (cases n) simp_all
  have "m \<le> n'"
    using Suc.prems n_eq by simp
  then have tail:
    "fri_layers_transcript_length m (len div 2) \<le>
      fri_layers_transcript_length n' (len div 2)"
    by (rule Suc.IH)
  show ?case
    unfolding n_eq using tail by simp
qed

lemma verifier_query_round_transcript_length_le_ro_checked_query_round_transcript_bound:
  assumes trace_len: "length trace_roots = ceil_log clength"
    and composition_len:
      "length composition_roots \<le> ceil_log (maxDegree + 1)"
  shows
    "verifier_query_round_transcript_length 0 trace_roots
      composition_roots \<le> ro_checked_query_round_transcript_bound"
  unfolding verifier_query_round_transcript_length_def
    ro_checked_query_round_transcript_bound_def
  using trace_len
    fri_layers_transcript_length_mono_layers[OF composition_len,
      of "clength * scale"]
  by simp

end

setup \<open>Sign.root_path #> Sign.add_path "Staged_Security_Experiment_RO_Transcript_Budgets"\<close>

context soundness
begin

definition ro_checked_staged_transcript_hash_query_budget_for ::
  "staged_budgets \<Rightarrow> nat" where
  "ro_checked_staged_transcript_hash_query_budget_for budgets =
    trace_root_budget budgets + 1 +
    (sum_list (trace_fri_budgets budgets) + 2 * ceil_log clength) +
    trace_final_budget budgets + 1 +
    2 * length spec +
    degree_budget budgets + 1 +
    (sum_list (composition_fri_budgets budgets) +
      2 * ceil_log (maxDegree + 1)) +
    composition_final_budget budgets + 1 +
    (sum_list (query_opening_budgets budgets) + rounds +
      rounds * ro_checked_query_round_transcript_bound)"

lemma ro_staged_trace_fri_program_output_lengths:
  assumes out:
    "Some ((roots, bs'), t) \<in>
      set_pmf ((ro_staged_trace_fri_program A i n bs) s)"
  shows "length roots = n \<and> length bs' = length bs + n"
  using out
proof (induction n arbitrary: i bs s roots bs' t)
  case 0
  then show ?case by simp
next
  case (Suc n)
  then obtain root b roots' bs'' s1 s2 s3 where
    tail:
      "Some ((roots', bs''), s3) \<in>
        set_pmf
          ((ro_staged_trace_fri_program A (Suc i) n (bs @ [b])) s2)"
    and roots_eq: "roots = root # roots'"
    and bs_eq: "bs' = bs''"
    unfolding ro_staged_trace_fri_program.simps
    by (auto elim!: set_pmf_bindE split: prod.splits)
  from Suc.IH[OF tail] roots_eq bs_eq show ?case
    by simp
qed

lemma ro_staged_composition_fri_program_output_lengths:
  assumes out:
    "Some ((roots, bs'), t) \<in>
      set_pmf ((ro_staged_composition_fri_program A dg i n bs) s)"
  shows "length roots = n \<and> length bs' = length bs + n"
  using out
proof (induction n arbitrary: i bs s roots bs' t)
  case 0
  then show ?case by simp
next
  case (Suc n)
  then obtain root b roots' bs'' s1 s2 s3 where
    tail:
      "Some ((roots', bs''), s3) \<in>
        set_pmf
          ((ro_staged_composition_fri_program A dg (Suc i) n
              (bs @ [b])) s2)"
    and roots_eq: "roots = root # roots'"
    and bs_eq: "bs' = bs''"
    unfolding ro_staged_composition_fri_program.simps
    by (auto elim!: set_pmf_bindE split: prod.splits)
  from Suc.IH[OF tail] roots_eq bs_eq show ?case
    by simp
qed

lemma guarded_ro_staged_composition_fri_program_output_roots_length_le:
  assumes out:
    "Some ((roots, bs), t) \<in>
      set_pmf
        ((assert (ceil_log (to_nat dg + 1) \<le>
              ceil_log (maxDegree + 1)) \<bind>
            (\<lambda>_. ro_staged_composition_fri_program A dg 0
              (ceil_log (to_nat dg + 1)) [])) s)"
  shows "length roots \<le> ceil_log (maxDegree + 1)"
proof -
  obtain u s' where assert_out:
      "Some (u, s') \<in> set_pmf
        ((assert (ceil_log (to_nat dg + 1) \<le>
            ceil_log (maxDegree + 1))) s)"
    and fri_out:
      "Some ((roots, bs), t) \<in>
        set_pmf
          ((ro_staged_composition_fri_program A dg 0
              (ceil_log (to_nat dg + 1)) []) s')"
    using out by (auto elim!: set_pmf_bindE)
  have round_bound:
    "ceil_log (to_nat dg + 1) \<le> ceil_log (maxDegree + 1)"
    using assert_out unfolding assert_def
    by (cases "ceil_log (to_nat dg + 1) \<le> ceil_log (maxDegree + 1)")
      (auto simp: throw_no_outcome)
  have "length roots = ceil_log (to_nat dg + 1)"
    using ro_staged_composition_fri_program_output_lengths[OF fri_out]
    by simp
  then show ?thesis
    using round_bound by simp
qed

lemma ro_checked_staged_transcript_cost_assembly:
  fixes P :: "nat \<Rightarrow> ('f staged_proof_data,'f protocol_channel) state_monad \<Rightarrow>
    bool"
    and q_root q_record q_trace q_trace_final q_alpha q_degree q_composition q_composition_final q_query
      :: nat
  assumes terminal: "\<And>data. P 0 (return data)"
    and root_step: "\<And>q k. (\<And>fr. P q (k fr)) \<Longrightarrow>
      P (q_root + q) (trace_root_stage A \<bind> k)"
    and record_step: "\<And>x q k. (\<And>u. P q (k u)) \<Longrightarrow>
      P (q_record + q) (ro_record_staged_message x \<bind> k)"
    and trace_step: "\<And>q k.
      (\<And>s x t. Some (x,t) \<in> set_pmf
        ((ro_staged_trace_fri_program A 0 (ceil_log clength) []) s)
        \<Longrightarrow> P q (k x)) \<Longrightarrow>
      P (q_trace + q) (ro_staged_trace_fri_program A 0 (ceil_log clength) [] \<bind> k)"
    and trace_final_step: "\<And>bs q k. (\<And>x. P q (k x)) \<Longrightarrow>
      P (q_trace_final + q) (trace_final_stage A bs \<bind> k)"
    and alpha_step: "\<And>q k. (\<And>as. P q (k as)) \<Longrightarrow>
      P (q_alpha + q) (ro_staged_alpha_program (length spec) \<bind> k)"
    and degree_step: "\<And>as q k. (\<And>dg. P q (k dg)) \<Longrightarrow>
      P (q_degree + q) (degree_stage A as \<bind> k)"
    and composition_step: "\<And>dg q k.
      (\<And>s x t. Some (x,t) \<in> set_pmf
        ((assert (ceil_log (to_nat dg + 1) \<le> ceil_log (maxDegree + 1)) \<bind>
          (\<lambda>_. ro_staged_composition_fri_program A dg 0 (ceil_log (to_nat dg + 1)) [])) s)
        \<Longrightarrow> P q (k x)) \<Longrightarrow>
      P (q_composition + q)
        ((assert (ceil_log (to_nat dg + 1) \<le> ceil_log (maxDegree + 1)) \<bind>
          (\<lambda>_. ro_staged_composition_fri_program A dg 0 (ceil_log (to_nat dg + 1)) [])) \<bind>
            k)"
    and composition_final_step: "\<And>dg bs q k. (\<And>x. P q (k x)) \<Longrightarrow>
      P (q_composition_final + q) (composition_final_stage A dg bs \<bind> k)"
    and query_step: "\<And>trace_roots composition_roots q k.
      length trace_roots = ceil_log clength \<Longrightarrow>
      length composition_roots \<le> ceil_log (maxDegree + 1) \<Longrightarrow>
      (\<And>chunks. P q (k chunks)) \<Longrightarrow>
      P (q_query + q) (ro_checked_staged_query_program A trace_roots composition_roots 0 rounds \<bind>
        k)"
  shows "P (q_root + (q_record + (q_trace + (q_trace_final + (q_record +
      (q_alpha + (q_degree + (q_record + (q_composition +
        (q_composition_final + (q_record + (q_query + 0))))))))))))
    (ro_checked_staged_transcript_program A)"
proof -
  let ?query = "\<lambda>fr tr bs tf as dg cr cb cf.
    ro_checked_staged_query_program A tr cr 0 rounds \<bind> (\<lambda>chunks.
      return \<lparr>staged_trace_root=fr, staged_trace_fri_roots=tr,
        staged_trace_fri_challenges=bs, staged_trace_final=tf, staged_alphas=as,
        staged_degree=dg, staged_composition_fri_roots=cr,
        staged_composition_fri_challenges=cb, staged_composition_final=cf,
        staged_query_chunks=chunks\<rparr>)"
  let ?final = "\<lambda>fr tr bs tf as dg cr cb. composition_final_stage A dg cb \<bind> (\<lambda>cf.
    ro_record_staged_message cf \<bind> (\<lambda>_. ?query fr tr bs tf as dg cr cb cf))"
  let ?composition = "\<lambda>fr tr bs tf as dg.
    (assert (ceil_log (to_nat dg + 1) \<le> ceil_log (maxDegree + 1)) \<bind>
      (\<lambda>_. ro_staged_composition_fri_program A dg 0 (ceil_log (to_nat dg + 1)) [])) \<bind>
        (\<lambda>(cr,cb). ?final fr tr bs tf as dg cr cb)"
  let ?degree = "\<lambda>fr tr bs tf as. degree_stage A as \<bind> (\<lambda>dg.
    ro_record_staged_message dg \<bind> (\<lambda>_. ?composition fr tr bs tf as dg))"
  let ?alpha = "\<lambda>fr tr bs tf. ro_staged_alpha_program (length spec) \<bind>
    (\<lambda>as. ?degree fr tr bs tf as)"
  let ?trace_final = "\<lambda>fr tr bs. trace_final_stage A bs \<bind> (\<lambda>tf.
    ro_record_staged_message tf \<bind> (\<lambda>_. ?alpha fr tr bs tf))"
  let ?trace = "\<lambda>fr. ro_staged_trace_fri_program A 0 (ceil_log clength) [] \<bind>
    (\<lambda>(tr,bs). ?trace_final fr tr bs)"
  let ?c_query = "q_query + 0"
  let ?c_final = "q_composition_final + (q_record + ?c_query)"
  let ?c_composition = "q_composition + ?c_final"
  let ?c_degree = "q_degree + (q_record + ?c_composition)"
  let ?c_alpha = "q_alpha + ?c_degree"
  let ?c_trace_final = "q_trace_final + (q_record + ?c_alpha)"
  let ?c_trace = "q_trace + ?c_trace_final"
  have query: "\<And>fr tr bs tf as dg cr cb cf.
      length tr = ceil_log clength \<Longrightarrow> length cr \<le> ceil_log (maxDegree + 1)
        \<Longrightarrow>
      P ?c_query (?query fr tr bs tf as dg cr cb cf)"
    by (rule query_step) (assumption, assumption, rule terminal)
  have final: "\<And>fr tr bs tf as dg cr cb.
      length tr = ceil_log clength \<Longrightarrow> length cr \<le> ceil_log (maxDegree + 1)
        \<Longrightarrow>
      P ?c_final (?final fr tr bs tf as dg cr cb)"
    by (rule composition_final_step, rule record_step, rule query; assumption)
  have composition: "\<And>fr tr bs tf as dg.
      length tr = ceil_log clength \<Longrightarrow> P ?c_composition (?composition fr tr bs tf as dg)"
  proof -
    fix fr tf dg :: 'f
    fix tr bs as :: "'f list"
    assume trace_len: "length tr = ceil_log clength"
    show "P ?c_composition (?composition fr tr bs tf as dg)"
    proof (rule composition_step)
      fix s x t
      assume out: "Some (x,t) \<in> set_pmf
        ((assert (ceil_log (to_nat dg + 1) \<le> ceil_log (maxDegree + 1)) \<bind>
          (\<lambda>_. ro_staged_composition_fri_program A dg 0 (ceil_log (to_nat dg + 1)) [])) s)"
      obtain cr cb where pair: "x = (cr,cb)" by (cases x) auto
      have len: "length cr \<le> ceil_log (maxDegree + 1)"
        by (rule guarded_ro_staged_composition_fri_program_output_roots_length_le[OF out[unfolded pair]])
      show "P ?c_final (case x of (cr,cb) \<Rightarrow> ?final fr tr bs tf as dg cr cb)"
        unfolding pair by (simp only: case_prod_conv; rule final[OF trace_len len])
    qed
  qed
  have degree: "\<And>fr tr bs tf as. length tr = ceil_log clength \<Longrightarrow>
      P ?c_degree (?degree fr tr bs tf as)"
    by (rule degree_step, rule record_step, rule composition; assumption)
  have alpha: "\<And>fr tr bs tf. length tr = ceil_log clength \<Longrightarrow>
      P ?c_alpha (?alpha fr tr bs tf)"
    by (rule alpha_step, rule degree; assumption)
  have trace_final: "\<And>fr tr bs. length tr = ceil_log clength \<Longrightarrow>
      P ?c_trace_final (?trace_final fr tr bs)"
    by (rule trace_final_step, rule record_step, rule alpha; assumption)
  have trace: "\<And>fr. P ?c_trace (?trace fr)"
  proof -
    fix fr
    show "P ?c_trace (?trace fr)"
    proof (rule trace_step)
      fix s x t
      assume out: "Some (x,t) \<in> set_pmf
        ((ro_staged_trace_fri_program A 0 (ceil_log clength) []) s)"
      obtain tr bs where pair: "x = (tr,bs)" by (cases x) auto
      have len: "length tr = ceil_log clength"
        using ro_staged_trace_fri_program_output_lengths[OF out[unfolded pair]] by simp
      show "P ?c_trace_final (case x of (tr,bs) \<Rightarrow> ?trace_final fr tr bs)"
        unfolding pair by (simp only: case_prod_conv; rule trace_final[OF len])
    qed
  qed
  have whole: "P (q_root + (q_record + ?c_trace))
      (trace_root_stage A \<bind> (\<lambda>fr. ro_record_staged_message fr \<bind> (\<lambda>_. ?trace
        fr)))"
    by (rule root_step, rule record_step, rule trace)
  show ?thesis
    using whole unfolding ro_checked_staged_transcript_program_def Let_def
    by (simp add: sm_bind_assoc)
qed

end

setup \<open>Sign.root_path #> Sign.add_path "Staged_Security_Experiment_Core"\<close>


end
