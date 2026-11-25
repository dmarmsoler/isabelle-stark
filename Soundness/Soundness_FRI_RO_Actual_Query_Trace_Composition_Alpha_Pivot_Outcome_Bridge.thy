(*  Title:      Soundness_FRI_RO_Actual_Query_Trace_Composition_Alpha_Pivot_Outcome_Bridge.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_RO_Actual_Query_Trace_Composition_Alpha_Pivot_Outcome_Bridge
  imports
  "Stark.Soundness_FRI_First_Root_Augmented_Experiment" "Stark.Staged_Security_Experiment_RO_Verify_Header_Replay" "Stark.Soundness_FRI_First_Root_RO_Prequery_Bridge" "Stark.Soundness_FRI_RO_Actual_Query_Trace_Composition_Alpha_Pivot_Adaptive_Query_Budget"
begin

context soundness
begin

lemma ro_staged_alpha_program_lookup_prefix:
  assumes outcome:
    "Some (as, t) \<in> set_pmf ((ro_staged_alpha_program n) s)"
  shows
    "ro_alpha_lookup_prefix (HashMap t)
       (PAlphaCounter s) (PState s) as (PState t) \<and>
     s \<le> t"
  using outcome
proof (induction n arbitrary: s as t)
  case 0
  then show ?case
    by (simp add: hash_ext_refl)
next
  case (Suc n)
  from Suc.prems obtain a s1 s2 as_tail where
    challenge_out:
      "Some (a, s1) \<in> set_pmf (receive_alpha_challenge s)"
    and record_out:
      "Some ((), s2) \<in>
        set_pmf ((ro_record_staged_message a) s1)"
    and tail_out:
      "Some (as_tail, t) \<in>
        set_pmf ((ro_staged_alpha_program n) s2)"
    and as_eq: "as = a # as_tail"
    unfolding ro_staged_alpha_program.simps
    by (auto elim!: set_pmf_bindE)
  have challenge_props:
      "s \<le> s1 \<and>
       PState s1 = PState s \<and>
       fmlookup (HashMap s1)
         (AlphaChallenge (PAlphaCounter s) (PState s)) = Some a"
    using receive_alpha_challenge_outcome[OF challenge_out]
    by simp
  have challenge_counter:
      "PAlphaCounter s1 = Suc (PAlphaCounter s)"
    using receive_alpha_challenge_counter_outcome[OF challenge_out]
    by simp
  have record_props:
      "fmlookup (HashMap s2) (TranscriptAbsorb (PState s1) a) =
         Some (PState s2) \<and>
       s1 \<le> s2"
    by (rule ro_record_staged_message_absorb_lookup_state[OF record_out])
  have record_counter:
      "PAlphaCounter s2 = PAlphaCounter s1"
    using ro_record_staged_message_counter_preserves[OF record_out]
    by simp
  have tail_props:
      "ro_alpha_lookup_prefix (HashMap t)
         (PAlphaCounter s2) (PState s2) as_tail (PState t) \<and>
       s2 \<le> t"
    by (rule Suc.IH[OF tail_out])
  have challenge_lookup_s1:
      "fmlookup (HashMap s1)
         (AlphaChallenge (PAlphaCounter s) (PState s)) = Some a"
    using challenge_props by simp
  have challenge_lookup_s2:
      "fmlookup (HashMap s2)
         (AlphaChallenge (PAlphaCounter s) (PState s)) = Some a"
    by (rule hash_extension_lookup[
          OF challenge_lookup_s1 conjunct2[OF record_props]])
  have challenge_lookup_t:
      "fmlookup (HashMap t)
         (AlphaChallenge (PAlphaCounter s) (PState s)) = Some a"
    by (rule hash_extension_lookup[
          OF challenge_lookup_s2 conjunct2[OF tail_props]])
  have absorb_lookup_t:
      "fmlookup (HashMap t)
         (TranscriptAbsorb (PState s) a) = Some (PState s2)"
  proof -
    have "fmlookup (HashMap t)
        (TranscriptAbsorb (PState s1) a) = Some (PState s2)"
      by (rule hash_extension_lookup[
            OF conjunct1[OF record_props] conjunct2[OF tail_props]])
    then show ?thesis
      using challenge_props by simp
  qed
  have prefix:
      "ro_alpha_lookup_prefix (HashMap t)
         (PAlphaCounter s) (PState s) as (PState t)"
    unfolding as_eq
    using challenge_lookup_t absorb_lookup_t tail_props
      challenge_counter record_counter
    by auto
  have ext_s_s2: "s \<le> s2"
    by (rule hash_ext_trans[
          OF conjunct1[OF challenge_props] conjunct2[OF record_props]])
  have ext_s_t: "s \<le> t"
    by (rule hash_ext_trans[OF ext_s_s2 conjunct2[OF tail_props]])
  show ?case
    using prefix ext_s_t by simp
qed

lemma ro_alpha_lookup_prefix_mono:
  assumes chain:
      "ro_alpha_lookup_prefix (HashMap s) c st as final"
    and ext: "s \<le> t"
  shows "ro_alpha_lookup_prefix (HashMap t) c st as final"
  using chain
proof (induction as arbitrary: c st)
  case Nil
  then show ?case by simp
next
  case (Cons a as)
  then obtain st' where
    challenge:
      "fmlookup (HashMap s) (AlphaChallenge c st) = Some a"
    and absorb:
      "fmlookup (HashMap s) (TranscriptAbsorb st a) = Some st'"
    and tail:
      "ro_alpha_lookup_prefix (HashMap s) (Suc c) st' as final"
    by auto
  have challenge_t:
      "fmlookup (HashMap t) (AlphaChallenge c st) = Some a"
    by (rule hash_extension_lookup[OF challenge ext])
  have absorb_t:
      "fmlookup (HashMap t) (TranscriptAbsorb st a) = Some st'"
    by (rule hash_extension_lookup[OF absorb ext])
  have tail_t:
      "ro_alpha_lookup_prefix (HashMap t) (Suc c) st' as final"
    by (rule Cons.IH[OF tail])
  show ?case
    using challenge_t absorb_t tail_t by auto
qed

lemma ro_alpha_lookup_prefix_take_lookup:
  assumes chain: "ro_alpha_lookup_prefix M c st as final"
    and bound: "i < length as"
  shows
    "\<exists>pivot_state.
      ro_alpha_lookup_prefix M c st (take i as) pivot_state \<and>
      fmlookup M (AlphaChallenge (c + i) pivot_state) = Some (as ! i)"
  using chain bound
proof (induction i arbitrary: c st as)
  case 0
  then obtain a rest where
    as_eq: "as = a # rest"
    and challenge:
      "fmlookup M (AlphaChallenge c st) = Some a"
    by (cases as) auto
  show ?case
    using as_eq challenge by auto
next
  case (Suc i)
  from Suc.prems obtain a rest st' where
    as_eq: "as = a # rest"
    and challenge:
      "fmlookup M (AlphaChallenge c st) = Some a"
    and absorb:
      "fmlookup M (TranscriptAbsorb st a) = Some st'"
    and tail_chain:
      "ro_alpha_lookup_prefix M (Suc c) st' rest final"
    by (cases as) auto
  have tail_bound: "i < length rest"
    using Suc.prems(2) as_eq by simp
  from Suc.IH[OF tail_chain tail_bound]
  obtain pivot_state where
    prefix_tail:
      "ro_alpha_lookup_prefix M (Suc c) st' (take i rest) pivot_state"
    and lookup:
      "fmlookup M
        (AlphaChallenge (Suc c + i) pivot_state) = Some (rest ! i)"
    by blast
  have prefix:
      "ro_alpha_lookup_prefix M c st (take (Suc i) as) pivot_state"
    using as_eq challenge absorb prefix_tail by auto
  have lookup':
      "fmlookup M
        (AlphaChallenge (c + Suc i) pivot_state) = Some (as ! Suc i)"
    using lookup as_eq by simp
  show ?case
    using prefix lookup' by blast
qed

lemma ro_checked_staged_transcript_program_alpha_lookup_chain:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
    and outcome:
      "Some (data, t) \<in>
        set_pmf
          ((ro_checked_staged_transcript_program A) s)"
  shows
    "\<exists>alpha_start alpha_final.
      ro_absorb_lookup_chain t (PState s)
        ([staged_trace_root data] @
          staged_trace_fri_roots data @
          [staged_trace_final data])
        alpha_start \<and>
      ro_alpha_lookup_prefix (HashMap t)
        (PAlphaCounter s) alpha_start
        (staged_alphas data) alpha_final"
proof -
  obtain fr trace_roots trace_bs trace_final as dg composition_roots
      composition_bs composition_final query_chunks where
    data_eq:
      "data =
        \<lparr>staged_trace_root = fr,
         staged_trace_fri_roots = trace_roots,
         staged_trace_fri_challenges = trace_bs,
         staged_trace_final = trace_final,
         staged_alphas = as,
         staged_degree = dg,
         staged_composition_fri_roots = composition_roots,
         staged_composition_fri_challenges = composition_bs,
         staged_composition_final = composition_final,
         staged_query_chunks = query_chunks\<rparr>"
    by (cases data) auto
  obtain s2 s3 s5 s6 s8 s10 s12 where
    trace_out: "Some ((trace_roots,trace_bs),s3) \<in> set_pmf ((ro_staged_trace_fri_program A 0
      (ceil_log clength) []) s2)"
    and alpha_out: "Some (as,s6) \<in> set_pmf ((ro_staged_alpha_program (length spec)) s5)"
    and trace_bound: "0 + ceil_log clength \<le> length (trace_fri_budgets budgets)"
    and phase0: "ro_absorb_lookup_chain s2 (PState s) [fr] (PState s2) \<and> s \<le> s2"
    and phase1: "ro_absorb_lookup_chain s3 (PState s2) trace_roots (PState s3) \<and> s2 \<le> s3"
    and phase2: "ro_absorb_lookup_chain s5 (PState s3) [trace_final] (PState s5) \<and> s3 \<le> s5"
    and counter0: "(PTraceFriCounter s2, PCompositionFriCounter s2, PAlphaCounter s2, PQueryCounter s2) =
      (PTraceFriCounter s, PCompositionFriCounter s, PAlphaCounter s, PQueryCounter s)"
    and counter2: "(PTraceFriCounter s5, PCompositionFriCounter s5, PAlphaCounter s5, PQueryCounter s5) =
      (PTraceFriCounter s3, PCompositionFriCounter s3, PAlphaCounter s3, PQueryCounter s3)"
    and ext_s5: "s5 \<le> t"
    and ext_s6: "s6 \<le> t"
    by (rule ro_checked_staged_transcript_program_phase_evidenceE[OF wf controlled outcome])
      (use data_eq in auto)
  have trace_counters: "PAlphaCounter s3 = PAlphaCounter s2"
    using ro_staged_trace_fri_program_counters[OF controlled trace_bound trace_out] by simp
  have alpha_start_counter: "PAlphaCounter s5 = PAlphaCounter s"
    using counter0 counter2 trace_counters by auto
  note through_trace = ro_absorb_lookup_chain_compose[OF phase0 phase1]
  note through_trace_final = ro_absorb_lookup_chain_compose[OF through_trace phase2]
  have prealpha_chain_s5:
    "ro_absorb_lookup_chain s5 (PState s)
      ([fr] @ trace_roots @ [trace_final]) (PState s5)"
    using through_trace_final by simp
  have alpha_props:
      "ro_alpha_lookup_prefix (HashMap s6)
          (PAlphaCounter s5) (PState s5) as (PState s6) \<and>
       s5 \<le> s6"
    by (rule ro_staged_alpha_program_lookup_prefix[OF alpha_out])

  note s6_t = ext_s6
  note s5_t = ext_s5

  have prealpha_chain_t:
      "ro_absorb_lookup_chain t (PState s)
        ([fr] @ trace_roots @ [trace_final]) (PState s5)"
    by (rule ro_absorb_lookup_chain_mono[OF prealpha_chain_s5 s5_t])
  have alpha_chain_t:
      "ro_alpha_lookup_prefix (HashMap t)
        (PAlphaCounter s) (PState s5) as (PState s6)"
    using ro_alpha_lookup_prefix_mono[
      OF conjunct1[OF alpha_props] s6_t]
      alpha_start_counter
    by simp
  show ?thesis
    using prealpha_chain_t alpha_chain_t data_eq by auto
qed

lemma ro_checked_staged_transcript_program_with_first_root_prefix_canonical:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
    and nonempty: "0 < ceil_log clength"
    and outcome:
      "Some ((((prefix, prefix_state), data, query_start, raws, query_states),
          attacker_state)) \<in>
        set_pmf
          ((ro_checked_staged_transcript_program_with_first_root_and_query_witnesses
              A)
            adversary_initial_state)"
  shows
    "prefix =
        (staged_trace_root data, [],
          hd (staged_trace_fri_roots data)) \<and>
     prefix_state \<le> attacker_state"
proof -
  from ro_checked_staged_transcript_program_with_first_root_outcomeE[
    OF outcome]
  obtain head_data query_chunks prefix_final where
    prefix_out:
      "Some ((prefix, prefix_state), prefix_final) \<in>
        set_pmf
          ((ro_staged_first_trace_fri_root_prefix_program A)
            adversary_initial_state)"
    and after_out:
      "Some (head_data, query_start) \<in>
        set_pmf
          ((ro_checked_staged_after_first_trace_fri_root_prefix_program
              A prefix)
            prefix_final)"
    and data_eq:
      "data = head_data\<lparr>staged_query_chunks := query_chunks\<rparr>"
    by blast
  obtain fr trace_bs first_root where
    prefix_eq: "prefix = (fr, trace_bs, first_root)"
    by (cases prefix) auto
  have prefix_props:
      "trace_bs = [] \<and> prefix_state = prefix_final"
    using ro_staged_first_trace_fri_root_prefix_program_chain[
      OF wf controlled nonempty prefix_out[unfolded prefix_eq]]
    by blast
  have after_fields:
      "staged_trace_root head_data = fr \<and>
       (\<exists>roots. staged_trace_fri_roots head_data = first_root # roots)"
    by (rule
      ro_checked_staged_after_first_trace_fri_root_prefix_program_fields[
        OF nonempty])
      (use after_out prefix_eq in simp)
  obtain trace_roots where
    trace_root_eq: "staged_trace_root data = fr"
    and trace_roots_eq:
      "staged_trace_fri_roots data = first_root # trace_roots"
    using after_fields data_eq by auto
  have canonical:
      "prefix =
        (staged_trace_root data, [],
          hd (staged_trace_fri_roots data))"
    using prefix_eq prefix_props trace_root_eq trace_roots_eq by simp
  have good_fields:
      "prefix_state \<le> attacker_state \<and>
       PQueryCounter query_start = 0"
    by (rule
      ro_checked_staged_transcript_program_with_first_root_good_fields[
        OF wf controlled nonempty outcome])
  show ?thesis
    using canonical good_fields by blast
qed

lemma ro_checked_staged_first_root_alpha_table_stable:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
    and nonempty: "0 < ceil_log clength"
    and outcome:
      "Some ((((prefix, prefix_state), data, query_start, raws, query_states), attacker_state))
        \<in> set_pmf ((ro_checked_staged_transcript_program_with_first_root_and_query_witnesses A)
          adversary_initial_state)"
    and clean: "\<not> hash_map_output_collision attacker_state"
    and no_trace_merkle:
      "\<not> hash_map_new_output_hit
        (first_trace_fri_root_prefix_merkle_targets prefix prefix_state)
        prefix_state attacker_state"
  shows "alpha_pivot_trace_table (HashMap attacker_state)
      (staged_trace_root data) (staged_trace_fri_roots data) =
    first_trace_fri_root_prefix_first_table prefix prefix_state"
proof -
  have canonical_props:
      "prefix =
          (staged_trace_root data, [],
            hd (staged_trace_fri_roots data)) \<and>
       prefix_state \<le> attacker_state"
    by (rule
      ro_checked_staged_transcript_program_with_first_root_prefix_canonical[
        OF wf controlled nonempty outcome])
  then have prefix_eq:
      "prefix =
        (staged_trace_root data, [],
          hd (staged_trace_fri_roots data))"
    and prefix_ext: "prefix_state \<le> attacker_state"
    by blast+

  have original_out:
      "Some (data, attacker_state) \<in>
        set_pmf
          ((ro_checked_staged_transcript_program A)
            adversary_initial_state)"
    by (rule
      ro_checked_staged_transcript_program_with_first_root_projection_outcome_all_rounds[
        OF outcome])
  have shape:
      "length (staged_trace_fri_roots data) = ceil_log clength \<and>
       length (staged_alphas data) = length spec"
    using ro_checked_staged_transcript_program_outcome_shape[
      OF original_out]
    by blast
  have trace_len:
      "length (staged_trace_fri_roots data) = ceil_log clength"
    and alpha_len: "length (staged_alphas data) = length spec"
    using shape by blast+
  have trace_nonempty: "staged_trace_fri_roots data \<noteq> []"
    using trace_len nonempty by auto
  have prefix_clean: "\<not> hash_map_output_collision prefix_state"
  proof
    assume collision: "hash_map_output_collision prefix_state"
    have "hash_map_output_collision attacker_state"
      by (rule hash_map_output_collision_mono[OF collision prefix_ext])
    then show False using clean by contradiction
  qed
  have no_trace_merkle':
      "\<not> hash_map_new_output_hit
        (merkle_prefix_path_targets
          {staged_trace_root data, hd (staged_trace_fri_roots data)}
          prefix_state)
        prefix_state attacker_state"
    using no_trace_merkle prefix_clean
    unfolding prefix_eq first_trace_fri_root_prefix_merkle_targets_def
    by simp
  have first_targets:
      "merkle_prefix_path_targets
          {hd (staged_trace_fri_roots data)} prefix_state
        \<subseteq>
       merkle_prefix_path_targets
          {staged_trace_root data, hd (staged_trace_fri_roots data)}
          prefix_state"
    by (rule merkle_prefix_path_targets_mono) auto
  have no_first:
      "\<not> hash_map_new_output_hit
        (merkle_prefix_path_targets
          {hd (staged_trace_fri_roots data)} prefix_state)
        prefix_state attacker_state"
    using no_trace_merkle'
      hash_map_new_output_hit_subset[OF first_targets]
    by blast

  let ?final = "channel_for_hash_map (HashMap attacker_state)"
  have final_map: "HashMap ?final = HashMap attacker_state"
    unfolding channel_for_hash_map_def by simp
  have first_final:
      "first_trace_fri_root_prefix_first_table
          (staged_trace_root data, [],
            hd (staged_trace_fri_roots data))
          ?final =
       first_trace_fri_root_prefix_first_table
          (staged_trace_root data, [],
            hd (staged_trace_fri_roots data))
          prefix_state"
    unfolding first_trace_fri_root_prefix_first_table_def
    using conceptual_table_cong_extension_no_target[
      OF final_map prefix_ext no_first] by simp
  show ?thesis
    using alpha_pivot_trace_table_nonempty[OF trace_nonempty,
      of "HashMap attacker_state" "staged_trace_root data"] first_final prefix_eq
    by simp
qed

lemma ro_checked_staged_bad_alpha_pivot_certificate:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
    and outcome: "Some (data, attacker_state) \<in>
      set_pmf ((ro_checked_staged_transcript_program A) adversary_initial_state)"
    and bad: "staged_alphas data \<in> composition_trace_bad_alpha_space table"
  obtains alpha_start alpha_prefix pivot_state z where
    "length (staged_trace_fri_roots data) = ceil_log clength"
    "ro_absorb_lookup_chain (channel_for_hash_map (HashMap attacker_state))
      (PState adversary_initial_state)
      ([staged_trace_root data] @ staged_trace_fri_roots data @ [staged_trace_final data])
      alpha_start"
    "ro_alpha_lookup_prefix (HashMap attacker_state) (PAlphaCounter adversary_initial_state)
      alpha_start alpha_prefix pivot_state"
    "length alpha_prefix = composition_alpha_pivot (low_degree_trace_witness table)"
    "fmlookup (HashMap attacker_state)
      (AlphaChallenge (PAlphaCounter adversary_initial_state + length alpha_prefix) pivot_state) = Some z"
    "z \<in> composition_trace_bad_alpha_pivot_values table alpha_prefix"
proof -
  have shape: "length (staged_trace_fri_roots data) = ceil_log clength \<and>
      length (staged_alphas data) = length spec"
    using ro_checked_staged_transcript_program_outcome_shape[OF outcome] by blast
  from ro_checked_staged_transcript_program_alpha_lookup_chain[OF wf controlled outcome]
  obtain alpha_start alpha_final where
    header: "ro_absorb_lookup_chain attacker_state (PState adversary_initial_state)
      ([staged_trace_root data] @ staged_trace_fri_roots data @ [staged_trace_final data]) alpha_start"
    and chain: "ro_alpha_lookup_prefix (HashMap attacker_state) (PAlphaCounter adversary_initial_state)
      alpha_start (staged_alphas data) alpha_final" by blast
  let ?pivot = "composition_alpha_pivot (low_degree_trace_witness table)"
  have violated: "violated_constraints (low_degree_trace_witness table) \<noteq> {}"
    by (rule composition_trace_bad_alpha_space_violated[OF bad])
  have bound: "?pivot < length (staged_alphas data)"
    using composition_alpha_pivot_bound[OF violated] shape by simp
  from ro_alpha_lookup_prefix_take_lookup[OF chain bound]
  obtain pivot_state where prefix:
      "ro_alpha_lookup_prefix (HashMap attacker_state) (PAlphaCounter adversary_initial_state)
        alpha_start (take ?pivot (staged_alphas data)) pivot_state"
    and lookup: "fmlookup (HashMap attacker_state)
      (AlphaChallenge (PAlphaCounter adversary_initial_state + ?pivot) pivot_state) =
        Some (staged_alphas data ! ?pivot)" by blast
  have member: "staged_alphas data ! ?pivot \<in>
      composition_trace_bad_alpha_pivot_values table (take ?pivot (staged_alphas data))"
    by (rule composition_trace_bad_alpha_pivot_value_member[OF bad])
  have final_map: "HashMap (channel_for_hash_map (HashMap attacker_state)) = HashMap attacker_state"
    by (simp add: channel_for_hash_map_def)
  have header_final: "ro_absorb_lookup_chain (channel_for_hash_map (HashMap attacker_state))
      (PState adversary_initial_state)
      ([staged_trace_root data] @ staged_trace_fri_roots data @ [staged_trace_final data]) alpha_start"
    by (subst ro_absorb_lookup_chain_cong_hash_map[OF final_map]) (rule header)
  show thesis
    by (rule that[of alpha_start "take ?pivot (staged_alphas data)" pivot_state
          "staged_alphas data ! ?pivot"])
      (use shape header_final prefix lookup member bound in simp_all)
qed

lemma trace_composition_bad_alpha_imp_alpha_pivot_relation_transition:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
    and nonempty: "0 < ceil_log clength"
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
    and no_trace_merkle:
      "\<not> hash_map_new_output_hit
        (first_trace_fri_root_prefix_merkle_targets prefix prefix_state)
        prefix_state attacker_state"
    and as_bad:
      "staged_alphas data \<in>
        composition_trace_bad_alpha_space
          (first_trace_fri_root_prefix_first_table prefix prefix_state)"
  shows
    "hash_state_relation_transition
      (alpha_pivot_absorbed_query_relation_bounded
        (ro_checked_staged_transcript_hash_query_budget_for budgets))
      (HashMap adversary_initial_state)
      (HashMap attacker_state)"
proof -
  let ?table = "alpha_pivot_trace_table (HashMap attacker_state)
    (staged_trace_root data) (staged_trace_fri_roots data)"
  have stable: "?table = first_trace_fri_root_prefix_first_table prefix prefix_state"
    by (rule ro_checked_staged_first_root_alpha_table_stable[
      OF wf controlled nonempty outcome clean no_trace_merkle])
  have bad: "staged_alphas data \<in> composition_trace_bad_alpha_space ?table"
    using as_bad stable by simp
  have original_out: "Some (data, attacker_state) \<in>
      set_pmf ((ro_checked_staged_transcript_program A) adversary_initial_state)"
    by (rule ro_checked_staged_transcript_program_with_first_root_projection_outcome_all_rounds[OF outcome])
  from ro_checked_staged_bad_alpha_pivot_certificate[OF wf controlled original_out bad]
  obtain alpha_start alpha_prefix pivot_state z where cert:
    "length (staged_trace_fri_roots data) = ceil_log clength"
    "ro_absorb_lookup_chain (channel_for_hash_map (HashMap attacker_state))
      (PState adversary_initial_state)
      ([staged_trace_root data] @ staged_trace_fri_roots data @ [staged_trace_final data]) alpha_start"
    "ro_alpha_lookup_prefix (HashMap attacker_state) (PAlphaCounter adversary_initial_state)
      alpha_start alpha_prefix pivot_state"
    "length alpha_prefix = composition_alpha_pivot (low_degree_trace_witness ?table)"
    "fmlookup (HashMap attacker_state)
      (AlphaChallenge (PAlphaCounter adversary_initial_state + length alpha_prefix) pivot_state) = Some z"
    "z \<in> composition_trace_bad_alpha_pivot_values ?table alpha_prefix" .
  have final_map: "HashMap (channel_for_hash_map (HashMap attacker_state)) = HashMap attacker_state"
    by (simp add: channel_for_hash_map_def)
  have clean_final: "\<not> hash_map_output_collision (channel_for_hash_map (HashMap attacker_state))"
    using clean final_map unfolding hash_map_output_collision_def by simp
  have no_initial_final: "PState adversary_initial_state \<notin>
      hash_map_output_values (channel_for_hash_map (HashMap attacker_state))"
    using no_initial final_map unfolding hash_map_output_values_def by simp
  have relation: "alpha_pivot_absorbed_query_relation (HashMap attacker_state)
      (AlphaChallenge (PAlphaCounter adversary_initial_state + length alpha_prefix) pivot_state) z"
    unfolding alpha_pivot_absorbed_query_relation_def Let_def
    by (rule conjI[OF clean_final], rule conjI[OF no_initial_final],
        rule exI[of _ "staged_trace_root data"], rule exI[of _ "staged_trace_fri_roots data"],
        rule exI[of _ "staged_trace_final data"], rule exI[of _ alpha_start],
        rule exI[of _ alpha_prefix], rule exI[of _ pivot_state])
      (use cert in simp_all)
  have map_bound: "card (fmdom' (HashMap attacker_state)) \<le>
      ro_checked_staged_transcript_hash_query_budget_for budgets"
    by (rule ro_checked_staged_transcript_program_with_first_root_map_domain_bound_all_rounds[
      OF wf controlled outcome clean])
  have bounded: "alpha_pivot_absorbed_query_relation_bounded
      (ro_checked_staged_transcript_hash_query_budget_for budgets) (HashMap attacker_state)
      (AlphaChallenge (PAlphaCounter adversary_initial_state + length alpha_prefix) pivot_state) z"
    using relation map_bound unfolding alpha_pivot_absorbed_query_relation_bounded_def by simp
  have initial: "HashMap adversary_initial_state = fmempty" by (simp add: adversary_initial_state_def)
  show ?thesis
    unfolding hash_relation_transition_fmap initial fmap_relation_transition_empty fmap_relation_active_def
    using cert(5) bounded by blast
qed

end

end
