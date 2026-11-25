(*  Title:      Soundness_FRI_RO_Actual_Query_Zero_Round_Prefix.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_RO_Actual_Query_Zero_Round_Prefix
  imports
  "Stark.Soundness_FRI_First_Root_RO_Prequery_Bridge" "Stark.Soundness_FRI_First_Root_RO_Actual_Agreement" "Stark.Soundness_FRI_First_Root_RO_Verifier_Query_Boundary"
begin

context soundness
begin

lemma ro_checked_staged_after_first_trace_fri_root_prefix_program_zero_facts:
  assumes zero: "ceil_log clength = 0"
    and wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
    and outcome:
      "Some (data, t) \<in>
        set_pmf
          ((ro_checked_staged_after_first_trace_fri_root_prefix_program A
              (fr, trace_bs, first_root))
            s)"
  shows "s \<le> t \<and> PQueryCounter t = PQueryCounter s"
  by (rule ro_checked_staged_after_first_trace_fri_root_prefix_program_facts_all_rounds[
    OF wf controlled outcome])

lemma ro_checked_staged_transcript_program_with_first_root_zero_fields:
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
  shows
    "\<exists>fr.
      prefix = (fr, [], fr) \<and>
      staged_trace_root data = fr \<and>
      staged_trace_fri_roots data = [] \<and>
      staged_trace_fri_challenges data = [] \<and>
      prefix_state \<le> query_start \<and>
      query_start \<le> attacker_state \<and>
      PQueryCounter query_start = 0"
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
          ((ro_checked_staged_after_first_trace_fri_root_prefix_program A
              prefix)
            prefix_final)"
    and data_eq:
      "data = head_data\<lparr>staged_query_chunks := query_chunks\<rparr>"
    by blast
  obtain fr trace_bs first_root where prefix_eq:
      "prefix = (fr, trace_bs, first_root)"
    by (cases prefix) auto
  have prefix_props:
      "trace_bs = [] \<and> first_root = fr \<and>
       prefix_state = prefix_final \<and>
       adversary_initial_state \<le> prefix_final \<and>
       ro_absorb_lookup_chain prefix_final
         (PState adversary_initial_state) [fr] (PState prefix_final) \<and>
       PQueryCounter prefix_final = PQueryCounter adversary_initial_state"
    by (rule ro_staged_first_trace_fri_root_prefix_program_zero_chain[
          OF controlled zero])
      (use prefix_out prefix_eq in simp)
  have after_fields:
      "staged_trace_root head_data = fr \<and>
       staged_trace_fri_roots head_data = [] \<and>
       staged_trace_fri_challenges head_data = []"
    by (rule
      ro_checked_staged_after_first_trace_fri_root_prefix_program_zero_fields[
        OF zero])
      (use after_out prefix_eq in simp)
  have after_facts:
      "prefix_final \<le> query_start \<and>
       PQueryCounter query_start = PQueryCounter prefix_final"
    by (rule
      ro_checked_staged_after_first_trace_fri_root_prefix_program_zero_facts[
        OF zero wf controlled])
      (use after_out prefix_eq in simp)
  have query_props:
      "query_start \<le> attacker_state"
    using
      ro_checked_staged_transcript_program_with_first_root_and_query_witnesses_outcome[
        OF wf controlled outcome]
    by blast
  show ?thesis
    using prefix_eq prefix_props after_fields after_facts query_props data_eq
    by (intro exI[of _ fr]) (simp add: adversary_initial_state_def)
qed

lemma ro_verifier_query_round_program_authenticated_trace_openings_zero:
  fixes s t :: "'f protocol_channel"
  assumes f_fl_zero: "f_fl = []"
    and outcome:
      "Some ((), t) \<in>
        set_pmf
          ((ro_verifier_query_round_program
              fr f_fl f_final as fl final) s)"
  obtains raw idx fv trace_openings where
    "idx = index (to_nat raw)"
    "fmlookup (HashMap t)
      (QueryIndexChallenge (PQueryCounter s) (PState s)) = Some raw"
    "length trace_openings = length (powers_scaled idx)"
    "map opening_value trace_openings = fv"
    "map opening_index trace_openings = powers_scaled idx"
    "partial_authenticated_table fr (scale * clength) trace_openings t"
    "opening_value (trace_openings ! 0) = f_final"
proof -
  obtain raw fv s1 s2 f_i f_len f_pow s3 i len pw where
    challenge:
      "Some (raw, s1) \<in> set_pmf (receive_query_index_challenge s)"
    and decommit:
      "Some (fv, s2) \<in>
        set_pmf
          ((mmap (ro_check_decommit_on_query fr (index (to_nat raw)))) s1)"
    and trace_fri:
      "Some ((f_i, f_final, f_len, f_pow), s3) \<in>
        set_pmf
          ((mfold (index (to_nat raw), hd fv, clength * scale, 1)
              (ro_receive_query_commits f_fl)) s2)"
    and composition_fri:
      "Some ((i, final, len, pw), t) \<in>
        set_pmf
          ((mfold
              (index (to_nat raw),
                cp_eval as fv (h ^ index (to_nat raw) * shift),
                clength * scale, 1)
              (ro_receive_query_commits fl)) s3)"
    by (rule ro_verifier_query_round_program_final_checks[OF outcome]) auto
  let ?idx = "index (to_nat raw)"
  have idx_sample: "?idx \<in> query_sample_space"
    using index_less_query_sample_space
    unfolding query_sample_space_def by simp
  from ro_check_decommit_on_query_authenticated_openings[
      OF idx_sample decommit]
  obtain trace_openings where
    trace_len:
      "length trace_openings = length (powers_scaled ?idx)"
    and trace_values: "map opening_value trace_openings = fv"
    and trace_indices:
      "map opening_index trace_openings = powers_scaled ?idx"
    and trace_table_s2:
      "partial_authenticated_table fr (scale * clength) trace_openings s2"
    by blast
  have s2_s3: "s2 \<le> s3"
    using ro_receive_query_commits_outcome_extends_counter[OF trace_fri]
    by blast
  have trace_value: "f_final = hd fv"
    using trace_fri f_fl_zero
    unfolding ro_receive_query_commits_def
    by simp
  have s3_t: "s3 \<le> t"
    using ro_receive_query_commits_outcome_extends_counter[OF composition_fri]
    by blast
  have s2_t: "s2 \<le> t"
    using s2_s3 s3_t
    by (meson hash_ext_trans)
  have trace_table_t:
      "partial_authenticated_table fr (scale * clength) trace_openings t"
    by (rule partial_authenticated_table_mono[OF trace_table_s2 s2_t])
  have trace_nonempty: "trace_openings \<noteq> []"
  proof
    assume "trace_openings = []"
    then have "length trace_openings = 0"
      by simp
    then show False
      using trace_len powers_pos
      unfolding powers_scaled_def by simp
  qed
  have trace_first:
      "opening_value (trace_openings ! 0) = hd fv"
    using trace_values trace_nonempty
    by (cases trace_openings) auto
  have trace_final:
      "opening_value (trace_openings ! 0) = f_final"
    using trace_first trace_value by simp
  have challenge_lookup_s1:
      "fmlookup (HashMap s1)
        (QueryIndexChallenge (PQueryCounter s) (PState s)) = Some raw"
    using receive_query_index_challenge_outcome[OF challenge] by simp
  have s1_s2: "s1 \<le> s2"
    using ro_check_decommit_on_query_outcome_with_lookup_chain[OF decommit]
    by blast
  have s1_t: "s1 \<le> t"
    by (rule hash_ext_trans[OF s1_s2 s2_t])
  have lookup_t:
      "fmlookup (HashMap t)
        (QueryIndexChallenge (PQueryCounter s) (PState s)) = Some raw"
    by (rule hash_extension_lookup[OF challenge_lookup_s1 s1_t])
  show ?thesis
    by (rule that[of ?idx raw trace_openings fv])
      (use lookup_t trace_len trace_values trace_indices trace_table_t
        trace_final in simp_all)
qed

lemma ro_absorb_checked_staged_zero_round_actual_query_boundary_syncE:
  fixes final_state :: "'f protocol_channel"
  assumes zero: "ceil_log clength = 0"
    and wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
    and builder_out:
      "Some ((((prefix, prefix_state), data, query_start, raws, query_states),
          attacker_state)) \<in>
        set_pmf
          ((ro_checked_staged_transcript_program_with_first_root_and_query_witnesses
              A)
            adversary_initial_state)"
    and verifier_out:
      "Some (results, final_state) \<in>
        set_pmf
          (ro_verify_monad
            (verifier_state_from_adversary attacker_state
              (staged_proof_transcript data)))"
    and clean: "\<not> hash_map_output_collision final_state"
  obtains head_data query_chunks f_fl fl verifier_query_state
      fr f_final as final where
    "Some ((raws, query_states, query_chunks), attacker_state) \<in>
      set_pmf
        ((ro_checked_staged_query_program_with_witnesses A
            (staged_trace_fri_roots head_data)
            (staged_composition_fri_roots head_data)
            query_start 0 rounds)
          query_start)"
    "data = head_data\<lparr>staged_query_chunks := query_chunks\<rparr>"
    "fr = staged_trace_root data"
    "map fst f_fl = staged_trace_fri_challenges data"
    "map snd f_fl = staged_trace_fri_roots data"
    "f_final = staged_trace_final data"
    "as = staged_alphas data"
    "map fst fl = staged_composition_fri_challenges data"
    "map snd fl = staged_composition_fri_roots data"
    "final = staged_composition_final data"
    "f_fl = []"
    "to_nat (staged_degree data) \<le> maxDegree"
    "Some (results, final_state) \<in>
      set_pmf
        ((ntimes
            (ro_verifier_query_round_program fr f_fl f_final as fl final)
            rounds)
          verifier_query_state)"
    "prefix_state \<le> query_start"
    "query_start \<le> attacker_state"
    "attacker_state \<le> verifier_query_state"
    "PState verifier_query_state = PState query_start"
    "PQueryCounter verifier_query_state = PQueryCounter query_start"
    "PQueryCounter query_start = 0"
    "PTranscript verifier_query_state = List.concat query_chunks @ []"
    "length raws = rounds"
    "length query_chunks = rounds"
    "\<forall>raw \<in> set raws. index (to_nat raw) < clength * scale"
proof -
  from ro_checked_staged_transcript_program_with_first_root_zero_fields[
      OF zero wf controlled builder_out]
  obtain prefix_fr where zero_fields:
      "prefix = (prefix_fr, [], prefix_fr) \<and>
       staged_trace_root data = prefix_fr \<and>
       staged_trace_fri_roots data = [] \<and>
       staged_trace_fri_challenges data = [] \<and>
       prefix_state \<le> query_start \<and>
       query_start \<le> attacker_state \<and>
       PQueryCounter query_start = 0"
    by blast
  have counter_zero: "PQueryCounter query_start = 0"
    using zero_fields by simp
  have zero_length: "\<And>xs :: ('f \<times> 'f) list. length xs = ceil_log clength \<Longrightarrow> xs = []"
    using zero by auto
  show thesis
    by (rule ro_absorb_checked_staged_actual_query_boundary_syncE_all_rounds[
        OF wf controlled builder_out verifier_out clean counter_zero])
      (use that zero_length zero_fields in blast)
qed

lemma
  ro_checked_staged_query_program_with_witnesses_verifier_authenticated_trace_openings_zero:
  fixes builder sent verifier_state verifier_final :: "'f protocol_channel"
    and rest :: "'f list"
  assumes controlled: "staged_adversary_controlled budgets A"
    and bound: "i + n \<le> length (query_opening_budgets budgets)"
    and builder_out:
      "Some ((raws, query_states, chunks), sent) \<in>
        set_pmf
          ((ro_checked_staged_query_program_with_witnesses A trace_roots
              composition_roots builder i n)
            builder)"
    and sent_ext: "sent \<le> verifier_state"
    and state_eq: "PState verifier_state = PState builder"
    and counter_eq: "PQueryCounter verifier_state = PQueryCounter builder"
    and transcript_prefix:
      "PTranscript verifier_state = List.concat chunks @ rest"
    and f_fl_zero: "f_fl = []"
    and trace_roots_eq: "trace_roots = map snd f_fl"
    and composition_roots_eq: "composition_roots = map snd fl"
    and verifier_out:
      "Some (results, verifier_final) \<in>
        set_pmf
          ((ntimes
              (ro_verifier_query_round_program fr f_fl f_final as fl final)
              n)
            verifier_state)"
  shows
    "\<exists>trace_openings_at.
      verifier_state \<le> verifier_final \<and>
      length raws = n \<and>
      length query_states = n \<and>
      length chunks = n \<and>
      (\<forall>j < n.
        map opening_index (trace_openings_at j) =
          powers_scaled (index (to_nat (raws ! j))) \<and>
        partial_authenticated_table fr (scale * clength)
          (trace_openings_at j) verifier_final \<and>
        opening_value (trace_openings_at j ! 0) = f_final)"
proof -
  note execution = ro_checked_staged_query_program_with_witnesses_verifier_round_evidence[
    OF controlled bound builder_out sent_ext state_eq counter_eq transcript_prefix
      trace_roots_eq composition_roots_eq verifier_out]
  let ?evidence = "\<lambda>j trace_openings.
    map opening_index trace_openings = powers_scaled (index (to_nat (raws ! j))) \<and>
    partial_authenticated_table fr (scale * clength) trace_openings verifier_final \<and>
    opening_value (trace_openings ! 0) = f_final"
  have each: "\<forall>j. \<exists>trace_openings. j < n \<longrightarrow> ?evidence j trace_openings"
  proof
    fix j
    show "\<exists>trace_openings. j < n \<longrightarrow> ?evidence j trace_openings"
    proof (cases "j < n")
      case True
      from execution True obtain u v where
        run: "Some ((), v) \<in> set_pmf
          ((ro_verifier_query_round_program fr f_fl f_final as fl final) u)"
        and lookup:
          "fmlookup (HashMap v)
            (QueryIndexChallenge (PQueryCounter u) (PState u)) = Some (raws ! j)"
        and transcript: "PTranscript u = chunks ! j @ PTranscript v"
        and final_ext: "v \<le> verifier_final"
        by blast
      from ro_verifier_query_round_program_authenticated_trace_openings_zero[
          OF f_fl_zero run]
      obtain auth_raw auth_idx trace_openings where
        auth_index: "auth_idx = index (to_nat auth_raw)"
        and auth_lookup:
          "fmlookup (HashMap v)
            (QueryIndexChallenge (PQueryCounter u) (PState u)) = Some auth_raw"
        and trace_indices: "map opening_index trace_openings = powers_scaled auth_idx"
        and trace_table: "partial_authenticated_table fr (scale * clength) trace_openings v"
        and trace_value: "opening_value (trace_openings ! 0) = f_final"
        by blast
      have auth_index_raw: "auth_idx = index (to_nat (raws ! j))"
        using auth_index auth_lookup lookup by auto
      have trace_table_final:
        "partial_authenticated_table fr (scale * clength) trace_openings verifier_final"
        by (rule partial_authenticated_table_mono[OF trace_table final_ext])
      show ?thesis
        by (intro exI[of _ trace_openings])
          (use auth_index_raw trace_indices trace_table_final trace_value in simp)
    next
      case False
      show ?thesis by (intro exI[of _ "[]"]) (use False in simp)
    qed
  qed
  from choice[OF each] obtain trace_at where trace_at:
    "\<forall>j. j < n \<longrightarrow> ?evidence j (trace_at j)"
    by blast
  have common: "verifier_state \<le> verifier_final \<and>
      length raws = n \<and> length query_states = n \<and> length chunks = n"
    using execution by blast
  show ?thesis by (intro exI[of _ trace_at]) (use common trace_at in auto)
qed

end

end
