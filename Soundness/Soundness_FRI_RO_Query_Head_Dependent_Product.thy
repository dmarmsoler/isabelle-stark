(*  Title:      Soundness_FRI_RO_Query_Head_Dependent_Product.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_RO_Query_Head_Dependent_Product
  imports
  "Stark.Soundness_FRI_Query_List_Exact_Product" "Stark.Soundness_FRI_First_Root_RO_Prequery_Bridge"
begin

context soundness
begin

definition ro_query_head_data
where
  "ro_query_head_data data =
    data\<lparr>staged_query_chunks := []\<rparr>"

lemma ro_checked_staged_first_root_query_head_program_query_chunks:
  assumes outcome:
    "Some (((prefix, prefix_state), data, query_start), t) \<in>
      set_pmf
        ((ro_checked_staged_first_root_query_head_program A) s)"
  shows "staged_query_chunks data = []"
  using outcome
  unfolding ro_checked_staged_first_root_query_head_program_def
    ro_checked_staged_after_first_trace_fri_root_prefix_program_def
  by (auto simp: Let_def elim!: set_pmf_bindE
      split: prod.splits nat.splits)

lemma ro_query_head_data_of_query_head_outcome:
  assumes outcome:
    "Some (((prefix, prefix_state), data, query_start), t) \<in>
      set_pmf
        ((ro_checked_staged_first_root_query_head_program A) s)"
  shows "ro_query_head_data data = data"
  using ro_checked_staged_first_root_query_head_program_query_chunks[OF outcome]
  unfolding ro_query_head_data_def
  by simp

lemma ro_query_head_data_update_query_chunks[simp]:
  "ro_query_head_data (data\<lparr>staged_query_chunks := chunks\<rparr>) =
    ro_query_head_data data"
  unfolding ro_query_head_data_def by simp

definition
  ro_query_head_dependent_query_index_list_fresh_hit
where
  "ro_query_head_dependent_query_index_list_fresh_hit Q out \<longleftrightarrow>
    (case out of
      None \<Rightarrow> False
    | Some
        ((((prefix, prefix_state), data, query_start, raws, query_states),
          attacker_state)) \<Rightarrow>
        ro_query_witnesses_query_index_list_fresh_hit
          (Q prefix prefix_state (ro_query_head_data data) query_start)
          (Some ((raws, query_states, staged_query_chunks data),
            attacker_state)))"

lemma
  ro_query_head_dependent_query_index_list_fresh_hit_None[simp]:
  "\<not> ro_query_head_dependent_query_index_list_fresh_hit Q None"
  unfolding
    ro_query_head_dependent_query_index_list_fresh_hit_def
  by simp

lemma
  wp_ro_checked_staged_transcript_query_head_dependent_fresh_bound:
  assumes subset:
      "\<And>prefix prefix_state data query_start t.
        Some (((prefix, prefix_state), data, query_start), t) \<in>
          set_pmf
            ((ro_checked_staged_first_root_query_head_program A) s) \<Longrightarrow>
        Q prefix prefix_state data query_start \<subseteq> fri_query_index_list_space"
    and card_bound:
      "\<And>prefix prefix_state data query_start t.
        Some (((prefix, prefix_state), data, query_start), t) \<in>
          set_pmf
            ((ro_checked_staged_first_root_query_head_program A) s) \<Longrightarrow>
        card (Q prefix prefix_state data query_start) \<le> N"
  shows
    "wp_event
      (ro_checked_staged_transcript_program_with_first_root_and_query_witnesses A)
      (ro_query_head_dependent_query_index_list_fresh_hit Q)
      s \<le>
      real N *
        (real (query_raw_preimage_card_envelope 1) / real size) ^ rounds"
  unfolding
    ro_checked_staged_transcript_program_with_first_root_and_query_witnesses_def
proof (rule wp_event_bind_le_const)
  show
    "\<not> ro_query_head_dependent_query_index_list_fresh_hit Q None"
    by simp
next
  fix x t
  assume head:
    "Some (x, t) \<in>
      set_pmf
        ((ro_checked_staged_first_root_query_head_program A) s)"
  obtain prefix prefix_state data query_start where x_eq:
    "x = ((prefix, prefix_state), data, query_start)"
    by (cases x) (auto split: prod.splits)
  have head':
    "Some (((prefix, prefix_state), data, query_start), t) \<in>
      set_pmf
        ((ro_checked_staged_first_root_query_head_program A) s)"
    using head unfolding x_eq .
  have t_eq: "t = query_start"
    by (rule ro_checked_staged_first_root_query_head_program_state[OF head'])
  have head_norm: "ro_query_head_data data = data"
    by (rule ro_query_head_data_of_query_head_outcome[OF head'])
  let ?Q = "Q prefix prefix_state data query_start"
  let ?R = "(real (query_raw_preimage_card_envelope 1) / real size) ^ rounds"
  have exact:
    "wp_event
      (ro_checked_staged_query_program_with_witnesses A
          (staged_trace_fri_roots data)
          (staged_composition_fri_roots data)
          query_start 0 rounds)
      (ro_query_witnesses_query_index_list_fresh_hit ?Q)
      query_start \<le>
      real (card (query_index_raw_list_preimage ?Q)) *
        (1 / real size) ^ rounds"
    by (rule
        wp_ro_checked_staged_query_program_with_witnesses_query_index_list_fresh_bound)
  have product:
    "real (card (query_index_raw_list_preimage ?Q)) *
        (1 / real size) ^ rounds \<le>
      real (card ?Q) * ?R"
    by (rule query_index_raw_list_preimage_probability_bound[OF subset[OF head']])
  have local:
    "wp_event
      (ro_checked_staged_query_program_with_witnesses A
          (staged_trace_fri_roots data)
          (staged_composition_fri_roots data)
          query_start 0 rounds)
      (ro_query_witnesses_query_index_list_fresh_hit ?Q)
      query_start \<le>
      real (card ?Q) * ?R"
    by (rule order_trans[OF exact product])
  have event_eq:
    "(\<lambda>out. case out of
      None \<Rightarrow>
        ro_query_head_dependent_query_index_list_fresh_hit Q None
    | Some (p, u) \<Rightarrow>
        ro_query_head_dependent_query_index_list_fresh_hit Q
          (Some
            ((((prefix, prefix_state),
                data\<lparr>staged_query_chunks := snd (snd p)\<rparr>,
                query_start, fst p, fst (snd p)), u)))) =
      ro_query_witnesses_query_index_list_fresh_hit ?Q"
    unfolding
      ro_query_head_dependent_query_index_list_fresh_hit_def
    by (rule ext)
      (auto simp: head_norm
        ro_query_witnesses_query_index_list_fresh_hit_def
        ro_query_witnesses_raws_fresh_hit_def
        split: option.splits prod.splits)
  have card_cast: "real (card ?Q) \<le> real N"
    using card_bound[OF head'] by simp
  have uniform: "real (card ?Q) * ?R \<le> real N * ?R"
    by (rule mult_right_mono[OF card_cast]) simp
  show
    "wp_event
      (case x of
        (prefix_with_state, data, query_start) \<Rightarrow>
          ro_checked_staged_query_program_with_witnesses A
              (staged_trace_fri_roots data)
              (staged_composition_fri_roots data)
              query_start 0 rounds \<bind>
            (\<lambda>(raws, query_states, query_chunks).
              return
                (prefix_with_state,
                  data\<lparr>staged_query_chunks := query_chunks\<rparr>,
                  query_start, raws, query_states)))
      (ro_query_head_dependent_query_index_list_fresh_hit Q)
      t \<le> real N * ?R"
    using order_trans[OF local uniform]
    by (simp add: x_eq t_eq wp_event_bind_result_map split_def event_eq)
next
  show "0 \<le> real N * (real (query_raw_preimage_card_envelope 1) / real size) ^ rounds"
    by simp
qed

definition ro_query_head_query_phase_relation
  :: "'f staged_adversary \<Rightarrow> nat list set \<Rightarrow> 'f staged_proof_data \<Rightarrow>
      'f protocol_channel \<Rightarrow> 'f protocol_hash_input \<Rightarrow> 'f \<Rightarrow> bool"
where
  "ro_query_head_query_phase_relation A Q data query_start x y \<longleftrightarrow>
    (\<exists>raws query_states query_chunks attacker_state j.
      Some ((raws, query_states, query_chunks), attacker_state) \<in>
        set_pmf
          ((ro_checked_staged_query_program_with_witnesses A
              (staged_trace_fri_roots data)
              (staged_composition_fri_roots data)
              query_start 0 rounds)
            query_start) \<and>
      length raws = rounds \<and>
      length query_states = rounds \<and>
      map (\<lambda>raw. index (to_nat raw)) raws \<in> Q \<and>
      j < rounds \<and>
      fmlookup (HashMap (query_states ! j))
        (QueryIndexChallenge
          (PQueryCounter (query_states ! j))
          (PState (query_states ! j))) \<noteq> None \<and>
      x = QueryIndexChallenge
        (PQueryCounter (query_states ! j))
        (PState (query_states ! j)) \<and>
      y = raws ! j)"

lemma ro_query_head_query_phase_relation_fiber_card_bound:
  "card {y.
      ro_query_head_query_phase_relation A Q data query_start x y}
    \<le> query_index_raw_list_relation_fiber_bound Q"
proof -
  let ?values =
    "\<Union>i < rounds. query_index_raw_list_position_values Q i"
  have subset:
    "{y. ro_query_head_query_phase_relation A Q data query_start x y}
      \<subseteq> ?values"
    unfolding
      ro_query_head_query_phase_relation_def
      query_index_raw_list_position_values_def
      query_index_raw_list_preimage_def
    by blast
  have finite_values: "finite ?values"
    by simp
  have
    "card {y.
        ro_query_head_query_phase_relation A Q data query_start x y}
      \<le> card ?values"
    by (rule card_mono[OF finite_values subset])
  also have "... \<le>
      (\<Sum>i < rounds. card (query_index_raw_list_position_values Q i))"
    by (rule card_UN_le) simp
  also have "... = query_index_raw_list_relation_fiber_bound Q"
    unfolding query_index_raw_list_relation_fiber_bound_def
    by simp
  finally show ?thesis .
qed

definition ro_query_head_dependent_actual_query_index_list_hit
where
  "ro_query_head_dependent_actual_query_index_list_hit Q out \<longleftrightarrow>
    (case out of
      None \<Rightarrow> False
    | Some
        ((((prefix, prefix_state), data, query_start, raws, query_states),
          attacker_state)) \<Rightarrow>
        map (\<lambda>raw. index (to_nat raw)) raws \<in>
          Q prefix prefix_state (ro_query_head_data data) query_start)"

definition ro_query_head_dependent_query_start_prequery_hit
where
  "ro_query_head_dependent_query_start_prequery_hit Q out \<longleftrightarrow>
    (case out of
      None \<Rightarrow> False
    | Some
        ((((prefix, prefix_state), data, query_start, raws, query_states),
          attacker_state)) \<Rightarrow>
        map (\<lambda>raw. index (to_nat raw)) raws \<in>
          Q prefix prefix_state (ro_query_head_data data) query_start \<and>
        (\<exists>j < rounds.
          fmlookup (HashMap query_start)
            (QueryIndexChallenge
              (PQueryCounter (query_states ! j))
              (PState (query_states ! j))) =
            Some (raws ! j)))"

text \<open>A supported pre-query hit supplies a cached query position, its
persistent lookup and the checked transcript evidence. The caller proves the
round-specific zero counter; relation activation remains a client obligation.\<close>

lemma ro_checked_staged_prequery_executionE:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
    and outcome: "Some ((((prefix,prefix_state),data,query_start,raws,query_states),attacker_state))\<in>
      set_pmf ((ro_checked_staged_transcript_program_with_first_root_and_query_witnesses A) adversary_initial_state)"
    and prequery: "ro_query_head_dependent_query_start_prequery_hit Q
      (Some ((((prefix,prefix_state),data,query_start,raws,query_states),attacker_state)))"
    and clean: "\<not>hash_map_output_collision attacker_state"
    and counter: "PQueryCounter query_start=0"
  obtains j where "j<rounds"
    "map (\<lambda>raw. index (to_nat raw)) raws\<in>Q prefix prefix_state (ro_query_head_data data) query_start"

    "length raws = rounds \<and>
      length query_states = rounds \<and>
      length (staged_query_chunks data) = rounds \<and>
      query_start \<le> attacker_state \<and>
      PQueryCounter attacker_state = PQueryCounter query_start + rounds \<and>
      (\<forall>j < rounds.
        query_states ! j \<le> attacker_state \<and>
        PQueryCounter (query_states ! j) =
          PQueryCounter query_start + j \<and>
        fmlookup (HashMap attacker_state)
          (QueryIndexChallenge
            (PQueryCounter (query_states ! j))
            (PState (query_states ! j))) =
          Some (raws ! j) \<and>
        verifier_query_round_chunk
          (index (to_nat (raws ! j)))
          (staged_trace_fri_roots data)
          (staged_composition_fri_roots data)
          (staged_query_chunks data ! j)) \<and>
      (\<forall>raw \<in> set raws. index (to_nat raw) < clength * scale)"

    "length (staged_trace_fri_roots data) = ceil_log clength \<and>
      length (staged_trace_fri_challenges data) = ceil_log clength \<and>
      length (staged_alphas data) = length spec \<and>
      length (staged_composition_fri_roots data) =
        ceil_log (to_nat (staged_degree data) + 1) \<and>
      length (staged_composition_fri_challenges data) =
        ceil_log (to_nat (staged_degree data) + 1) \<and>
      ceil_log (to_nat (staged_degree data) + 1) \<le>
        ceil_log (maxDegree + 1) \<and>
      length (staged_query_chunks data) = rounds"
    "card (fmdom' (HashMap attacker_state))\<le>ro_checked_staged_transcript_hash_query_budget_for budgets"
    "PQueryCounter (query_states!j)=j"
    "fmlookup (HashMap query_start) (QueryIndexChallenge j (PState (query_states!j)))=Some(raws!j)"
    "fmlookup (HashMap attacker_state) (QueryIndexChallenge j (PState (query_states!j)))=Some(raws!j)"
    "\<And>R. \<not>hash_state_relation_active R (HashMap adversary_initial_state)
      (QueryIndexChallenge j (PState (query_states!j))) (raws!j)"
proof -
  have witness_out: "Some ((data,query_start,raws,query_states),attacker_state)\<in>
      set_pmf ((ro_checked_staged_transcript_program_with_query_witnesses A) adversary_initial_state)"
    by (rule ro_checked_staged_transcript_program_with_first_root_witnesses_projection_outcome_all_rounds[OF outcome])
  have witness_props:
    "length raws = rounds \<and>
      length query_states = rounds \<and>
      length (staged_query_chunks data) = rounds \<and>
      query_start \<le> attacker_state \<and>
      PQueryCounter attacker_state = PQueryCounter query_start + rounds \<and>
      (\<forall>j < rounds.
        query_states ! j \<le> attacker_state \<and>
        PQueryCounter (query_states ! j) =
          PQueryCounter query_start + j \<and>
        fmlookup (HashMap attacker_state)
          (QueryIndexChallenge
            (PQueryCounter (query_states ! j))
            (PState (query_states ! j))) =
          Some (raws ! j) \<and>
        verifier_query_round_chunk
          (index (to_nat (raws ! j)))
          (staged_trace_fri_roots data)
          (staged_composition_fri_roots data)
          (staged_query_chunks data ! j)) \<and>
      (\<forall>raw \<in> set raws. index (to_nat raw) < clength * scale)"
    by (rule
      ro_checked_staged_transcript_program_with_query_witnesses_outcome[
        OF wf controlled witness_out])
  have original_out: "Some (data,attacker_state)\<in>
      set_pmf ((ro_checked_staged_transcript_program A) adversary_initial_state)"
    by (rule ro_checked_staged_transcript_program_with_first_root_projection_outcome_all_rounds[OF outcome])
  have shape:
    "length (staged_trace_fri_roots data) = ceil_log clength \<and>
      length (staged_trace_fri_challenges data) = ceil_log clength \<and>
      length (staged_alphas data) = length spec \<and>
      length (staged_composition_fri_roots data) =
        ceil_log (to_nat (staged_degree data) + 1) \<and>
      length (staged_composition_fri_challenges data) =
        ceil_log (to_nat (staged_degree data) + 1) \<and>
      ceil_log (to_nat (staged_degree data) + 1) \<le>
        ceil_log (maxDegree + 1) \<and>
      length (staged_query_chunks data) = rounds"
    by (rule ro_checked_staged_transcript_program_outcome_shape[OF original_out])
  have map_bound: "card (fmdom' (HashMap attacker_state))\<le>ro_checked_staged_transcript_hash_query_budget_for budgets"
    by (rule ro_checked_staged_transcript_program_with_first_root_map_domain_bound_all_rounds[OF wf controlled outcome clean])
  obtain j where member: "map (\<lambda>raw. index (to_nat raw)) raws\<in>Q prefix prefix_state (ro_query_head_data data) query_start"
    and j: "j<rounds"
    and lookup: "fmlookup (HashMap query_start)
      (QueryIndexChallenge (PQueryCounter (query_states!j)) (PState (query_states!j)))=Some(raws!j)"
    using prequery unfolding ro_query_head_dependent_query_start_prequery_hit_def by auto
  have counter_j: "PQueryCounter (query_states!j)=j" using witness_props counter j by simp
  have cached: "fmlookup (HashMap query_start) (QueryIndexChallenge j (PState (query_states!j)))=Some(raws!j)"
    using lookup counter_j by simp
  have persisted: "fmlookup (HashMap attacker_state) (QueryIndexChallenge j (PState (query_states!j)))=Some(raws!j)"
    by (rule hash_extension_lookup[OF cached]) (use witness_props in simp)
  have inactive: "\<not>hash_state_relation_active R (HashMap adversary_initial_state)
      (QueryIndexChallenge j (PState (query_states!j))) (raws!j)" for R
    unfolding hash_state_relation_active_def adversary_initial_state_def by simp
  show thesis by (rule that[OF j member witness_props shape map_bound counter_j cached persisted inactive])
qed

definition ro_query_head_dependent_query_phase_relation_hit
where
  "ro_query_head_dependent_query_phase_relation_hit A Q out \<longleftrightarrow>
    (case out of
      None \<Rightarrow> False
    | Some
        ((((prefix, prefix_state), data, query_start, raws, query_states),
          attacker_state)) \<Rightarrow>
        hash_relation_hit
          (ro_query_head_query_phase_relation A
            (Q prefix prefix_state (ro_query_head_data data) query_start)
            (ro_query_head_data data) query_start)
          query_start attacker_state)"

lemma wp_ro_query_head_dependent_query_phase_relation_hit_bound:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
    and relation_fiber:
      "\<And>prefix prefix_state data query_start t.
        Some (((prefix, prefix_state), data, query_start), t) \<in>
          set_pmf
            ((ro_checked_staged_first_root_query_head_program A) s)
        \<Longrightarrow>
        query_index_raw_list_relation_fiber_bound
          (Q prefix prefix_state data query_start) \<le> N"
    and trace_len:
      "\<And>prefix prefix_state data query_start t.
        Some (((prefix, prefix_state), data, query_start), t) \<in>
          set_pmf
            ((ro_checked_staged_first_root_query_head_program A) s)
        \<Longrightarrow>
        length (staged_trace_fri_roots data) = ceil_log clength"
    and composition_len:
      "\<And>prefix prefix_state data query_start t.
        Some (((prefix, prefix_state), data, query_start), t) \<in>
          set_pmf
            ((ro_checked_staged_first_root_query_head_program A) s)
        \<Longrightarrow>
        length (staged_composition_fri_roots data)
          \<le> ceil_log (maxDegree + 1)"
  shows
    "wp_event
      (ro_checked_staged_transcript_program_with_first_root_and_query_witnesses
        A)
      (ro_query_head_dependent_query_phase_relation_hit A Q)
      s
    \<le> hash_relation_budget_value N
      (sum_list (query_opening_budgets budgets) + rounds +
        rounds * ro_checked_query_round_transcript_bound)"
  unfolding
    ro_checked_staged_transcript_program_with_first_root_and_query_witnesses_def
proof (rule wp_event_bind_output_state_dependent_relation_bound)
  show
    "\<not> ro_query_head_dependent_query_phase_relation_hit A Q None"
    unfolding ro_query_head_dependent_query_phase_relation_hit_def
    by simp
next
  fix x t out
  assume head:
    "Some (x, t) \<in>
      set_pmf
        ((ro_checked_staged_first_root_query_head_program A) s)"
    and tail:
      "out \<in>
        set_pmf
          ((case x of
              (prefix_with_state, data, query_start) \<Rightarrow>
                ro_checked_staged_query_program_with_witnesses A
                    (staged_trace_fri_roots data)
                    (staged_composition_fri_roots data)
                    query_start 0 rounds \<bind>
                  (\<lambda>(raws, query_states, query_chunks).
                    return
                      (prefix_with_state,
                        data\<lparr>staged_query_chunks := query_chunks\<rparr>,
                        query_start, raws, query_states)))
            t)"
    and event:
      "ro_query_head_dependent_query_phase_relation_hit A Q out"
  obtain prefix prefix_state data query_start where x_eq:
    "x = ((prefix, prefix_state), data, query_start)"
    by (cases x) (auto split: prod.splits)
  have head':
    "Some (((prefix, prefix_state), data, query_start), t) \<in>
      set_pmf
        ((ro_checked_staged_first_root_query_head_program A) s)"
    using head unfolding x_eq .
  have t_eq: "t = query_start"
    by (rule ro_checked_staged_first_root_query_head_program_state[OF head'])
  have head_norm: "ro_query_head_data data = data"
    by (rule ro_query_head_data_of_query_head_outcome[OF head'])
  have out_some: "out \<noteq> None"
    using event
    unfolding ro_query_head_dependent_query_phase_relation_hit_def
    by (cases out) auto
  obtain result attacker_state where out_pair:
    "out = Some (result, attacker_state)"
    using out_some by (cases out) auto
  obtain raws query_states query_chunks where out_eq:
    "out =
      Some
        (((prefix, prefix_state),
          data\<lparr>staged_query_chunks := query_chunks\<rparr>,
          query_start, raws, query_states),
        attacker_state)"
    using tail out_pair
    unfolding x_eq t_eq
    by (auto elim!: set_pmf_bindE split: prod.splits)
  show
    "hash_relation_hit_event
      (case x of
        (prefix_with_state, data, query_start) \<Rightarrow>
          case prefix_with_state of
            (prefix, prefix_state) \<Rightarrow>
              ro_query_head_query_phase_relation A
                (Q prefix prefix_state data query_start)
                data query_start)
      t out"
    using event head_norm
    unfolding x_eq t_eq out_eq
      ro_query_head_dependent_query_phase_relation_hit_def
      hash_relation_hit_event_def
    by simp
next
  fix x t
  assume head:
    "Some (x, t) \<in>
      set_pmf
        ((ro_checked_staged_first_root_query_head_program A) s)"
  obtain prefix prefix_state data query_start where x_eq:
    "x = ((prefix, prefix_state), data, query_start)"
    by (cases x) (auto split: prod.splits)
  have head':
    "Some (((prefix, prefix_state), data, query_start), t) \<in>
      set_pmf
        ((ro_checked_staged_first_root_query_head_program A) s)"
    using head unfolding x_eq .
  have fibers:
    "\<And>x. card {y.
      ro_query_head_query_phase_relation A
        (Q prefix prefix_state data query_start) data query_start x y} \<le> N"
    by (rule order_trans[OF ro_query_head_query_phase_relation_fiber_card_bound
          relation_fiber[OF head']])
  let ?R =
    "ro_query_head_query_phase_relation A
      (Q prefix prefix_state data query_start) data query_start"
  let ?q =
    "sum_list (query_opening_budgets budgets) + rounds +
      rounds * ro_checked_query_round_transcript_bound"
  have base:
    "hash_relation_program ?R N ?q
      (ro_checked_staged_query_program_with_witnesses A
        (staged_trace_fri_roots data)
        (staged_composition_fri_roots data)
        query_start 0 rounds)"
    by (rule
        hash_relation_program_ro_checked_staged_query_program_with_witnesses_closed[
          OF wf controlled fibers trace_len[OF head']
            composition_len[OF head']])
  let ?program =
    "ro_checked_staged_query_program_with_witnesses A
      (staged_trace_fri_roots data) (staged_composition_fri_roots data)
      query_start 0 rounds"
  let ?pack = "\<lambda>(raws, query_states, query_chunks).
    ((prefix, prefix_state), data\<lparr>staged_query_chunks := query_chunks\<rparr>,
      query_start, raws, query_states)"
  let ?unpack = "\<lambda>(_, updated, _, raws, query_states).
    (raws, query_states, staged_query_chunks updated)"
  have projection:
    "(?program \<bind> (\<lambda>x. return (?pack x))) \<bind>
      (\<lambda>x. return (?unpack x)) = ?program"
    by (simp add: sm_bind_assoc split_def)
  have mapped:
    "hash_relation_program ?R N ?q
      (?program \<bind> (\<lambda>x. return (?pack x)))"
    by (rule hash_relation_program_of_projection[OF projection base])
  show
    "hash_relation_program
      (case x of
        (prefix_with_state, data, query_start) \<Rightarrow>
          case prefix_with_state of
            (prefix, prefix_state) \<Rightarrow>
              ro_query_head_query_phase_relation A
                (Q prefix prefix_state data query_start)
                data query_start)
      N
      (sum_list (query_opening_budgets budgets) + rounds +
        rounds * ro_checked_query_round_transcript_bound)
      (case x of
        (prefix_with_state, data, query_start) \<Rightarrow>
          ro_checked_staged_query_program_with_witnesses A
              (staged_trace_fri_roots data)
              (staged_composition_fri_roots data)
              query_start 0 rounds \<bind>
            (\<lambda>(raws, query_states, query_chunks).
              return
                (prefix_with_state,
                  data\<lparr>staged_query_chunks := query_chunks\<rparr>,
                  query_start, raws, query_states)))"
    using mapped
    unfolding x_eq
    by (simp add: split_def)
qed

lemma
  ro_query_head_dependent_actual_query_index_list_hit_imp_fresh_or_prequery_or_relation:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
    and outcome:
      "Some ((((prefix, prefix_state), data, query_start, raws, query_states),
          attacker_state)) \<in>
        set_pmf
          ((ro_checked_staged_transcript_program_with_first_root_and_query_witnesses
              A)
            adversary_initial_state)"
    and actual:
      "ro_query_head_dependent_actual_query_index_list_hit Q
        (Some ((((prefix, prefix_state), data, query_start, raws, query_states),
          attacker_state)))"
  shows
    "ro_query_head_dependent_query_index_list_fresh_hit Q
        (Some ((((prefix, prefix_state), data, query_start, raws, query_states),
          attacker_state))) \<or>
     ro_query_head_dependent_query_start_prequery_hit Q
        (Some ((((prefix, prefix_state), data, query_start, raws, query_states),
          attacker_state))) \<or>
     ro_query_head_dependent_query_phase_relation_hit A Q
        (Some ((((prefix, prefix_state), data, query_start, raws, query_states),
          attacker_state)))"
proof -
  have props:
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
    by (rule
        ro_checked_staged_transcript_program_with_first_root_and_query_witnesses_outcome[
          OF wf controlled outcome])
  have len_raws: "length raws = rounds"
    using props by blast
  have len_states: "length query_states = rounds"
    using props by blast
  have len_chunks: "length (staged_query_chunks data) = rounds"
    using props by blast
  have extension: "query_start \<le> attacker_state"
    using props by blast
  have final_lookups:
    "\<And>j. j < rounds \<Longrightarrow>
      fmlookup (HashMap attacker_state)
        (QueryIndexChallenge
          (PQueryCounter (query_states ! j))
          (PState (query_states ! j))) =
        Some (raws ! j)"
    using props by blast
  let ?Q =
    "Q prefix prefix_state (ro_query_head_data data) query_start"
  have query_in: "map (\<lambda>raw. index (to_nat raw)) raws \<in> ?Q"
    using actual
    unfolding ro_query_head_dependent_actual_query_index_list_hit_def
    by simp
  from ro_checked_staged_transcript_program_with_first_root_outcomeE[
      OF outcome]
  obtain head_data query_chunks where
    tail:
      "Some ((raws, query_states, query_chunks), attacker_state) \<in>
        set_pmf
          ((ro_checked_staged_query_program_with_witnesses A
              (staged_trace_fri_roots head_data)
              (staged_composition_fri_roots head_data)
              query_start 0 rounds)
            query_start)"
    and data_eq:
      "data = head_data\<lparr>staged_query_chunks := query_chunks\<rparr>"
    by blast
  have head_roots:
      "staged_trace_fri_roots (ro_query_head_data data) =
          staged_trace_fri_roots head_data \<and>
       staged_composition_fri_roots (ro_query_head_data data) =
          staged_composition_fri_roots head_data"
    using data_eq unfolding ro_query_head_data_def by simp
  have tail':
      "Some ((raws, query_states, query_chunks), attacker_state) \<in>
        set_pmf
          ((ro_checked_staged_query_program_with_witnesses A
              (staged_trace_fri_roots (ro_query_head_data data))
              (staged_composition_fri_roots (ro_query_head_data data))
              query_start 0 rounds)
            query_start)"
    using tail head_roots by simp
  show ?thesis
  proof (cases
      "\<forall>j < rounds.
        fmlookup (HashMap (query_states ! j))
          (QueryIndexChallenge
            (PQueryCounter (query_states ! j))
            (PState (query_states ! j))) = None")
    case True
    have raw_in:
      "raws \<in> query_index_raw_list_preimage ?Q"
      unfolding query_index_raw_list_preimage_def
      using len_raws query_in by blast
    have raw_fresh:
      "ro_query_witnesses_raws_fresh_hit raws
        (Some ((raws, query_states, staged_query_chunks data),
          attacker_state))"
      unfolding ro_query_witnesses_raws_fresh_hit_def
      using len_raws len_states len_chunks True by simp
    have list_fresh:
      "ro_query_witnesses_query_index_list_fresh_hit ?Q
        (Some ((raws, query_states, staged_query_chunks data),
          attacker_state))"
      by (rule ro_query_witnesses_query_index_list_fresh_hitI[
            OF raw_in raw_fresh])
    show ?thesis
      unfolding ro_query_head_dependent_query_index_list_fresh_hit_def
      using list_fresh by simp
  next
    case False
    then obtain j where
      j_bound: "j < rounds"
      and nonfresh:
        "fmlookup (HashMap (query_states ! j))
          (QueryIndexChallenge
            (PQueryCounter (query_states ! j))
            (PState (query_states ! j))) \<noteq> None"
      by blast
    let ?key =
      "QueryIndexChallenge
        (PQueryCounter (query_states ! j))
        (PState (query_states ! j))"
    have final_lookup:
      "fmlookup (HashMap attacker_state) ?key = Some (raws ! j)"
      by (rule final_lookups[OF j_bound])
    show ?thesis
    proof (cases "fmlookup (HashMap query_start) ?key")
      case None
      have relation:
        "ro_query_head_query_phase_relation A ?Q
          (ro_query_head_data data) query_start ?key (raws ! j)"
        unfolding ro_query_head_query_phase_relation_def
        using tail' len_raws len_states query_in j_bound nonfresh
        by blast
      have relation_hit:
        "hash_relation_hit
          (ro_query_head_query_phase_relation A ?Q
            (ro_query_head_data data) query_start)
          query_start attacker_state"
        unfolding hash_relation_hit_def
        using None final_lookup relation by blast
      have event_hit:
        "ro_query_head_dependent_query_phase_relation_hit A Q
          (Some ((((prefix, prefix_state), data, query_start, raws,
            query_states), attacker_state)))"
        unfolding ro_query_head_dependent_query_phase_relation_hit_def
        using relation_hit by simp
      show ?thesis
        using event_hit by blast
    next
      case (Some old_raw)
      have old_final:
        "fmlookup (HashMap attacker_state) ?key = Some old_raw"
        by (rule hash_extension_lookup[OF Some extension])
      have old_eq: "old_raw = raws ! j"
        using old_final final_lookup by simp
      have prequery:
        "ro_query_head_dependent_query_start_prequery_hit Q
          (Some ((((prefix, prefix_state), data, query_start, raws,
            query_states), attacker_state)))"
        unfolding ro_query_head_dependent_query_start_prequery_hit_def
        using query_in j_bound Some old_eq by auto
      show ?thesis
        using prequery by blast
    qed
  qed
qed

lemma wp_ro_query_head_dependent_actual_query_index_list_hit_split:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
  shows
    "wp_event
        (ro_checked_staged_transcript_program_with_first_root_and_query_witnesses
          A)
        (ro_query_head_dependent_actual_query_index_list_hit Q)
        adversary_initial_state
      \<le>
      wp_event
          (ro_checked_staged_transcript_program_with_first_root_and_query_witnesses
            A)
          (ro_query_head_dependent_query_index_list_fresh_hit Q)
          adversary_initial_state +
        wp_event
          (ro_checked_staged_transcript_program_with_first_root_and_query_witnesses
            A)
          (ro_query_head_dependent_query_start_prequery_hit Q)
          adversary_initial_state +
        wp_event
          (ro_checked_staged_transcript_program_with_first_root_and_query_witnesses
            A)
          (ro_query_head_dependent_query_phase_relation_hit A Q)
          adversary_initial_state"
proof -
  let ?M =
    "ro_checked_staged_transcript_program_with_first_root_and_query_witnesses A"
  let ?Actual = "ro_query_head_dependent_actual_query_index_list_hit Q"
  let ?Fresh = "ro_query_head_dependent_query_index_list_fresh_hit Q"
  let ?Prequery = "ro_query_head_dependent_query_start_prequery_hit Q"
  let ?Relation = "ro_query_head_dependent_query_phase_relation_hit A Q"
  have "wp_event ?M ?Actual adversary_initial_state \<le>
      sum_list (map (\<lambda>E. wp_event ?M E adversary_initial_state)
        [?Fresh, ?Prequery, ?Relation])"
  proof (rule native_event_list_bound)
    fix out
    assume support: "out \<in> set_pmf (?M adversary_initial_state)"
      and actual: "?Actual out"
    obtain prefix prefix_state data query_start raws query_states
        attacker_state where out_eq:
      "out = Some
        ((((prefix, prefix_state), data, query_start, raws, query_states),
          attacker_state))"
      using actual
      unfolding ro_query_head_dependent_actual_query_index_list_hit_def
      by (cases out) (auto split: prod.splits)
    have "?Fresh out \<or> ?Prequery out \<or> ?Relation out"
      using
        ro_query_head_dependent_actual_query_index_list_hit_imp_fresh_or_prequery_or_relation[
          OF wf controlled] support actual
      unfolding out_eq by blast
    then show "\<exists>E\<in>set [?Fresh, ?Prequery, ?Relation]. E out"
      by simp
  qed
  then show ?thesis by (simp add: add.assoc)
qed

end

end
