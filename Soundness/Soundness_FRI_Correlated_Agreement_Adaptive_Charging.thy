(*  Title:      Soundness_FRI_Correlated_Agreement_Adaptive_Charging.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_Correlated_Agreement_Adaptive_Charging
  imports
  "Stark.Soundness_FRI_Correlated_Agreement_Challenge_Fibers" "Stark.Soundness_FRI_Correlated_Agreement_Challenge_Outcomes"
begin

context soundness
begin

lemma mca_conditioned_trace_fri_bounded_transition_fiber_card_bound:
  assumes fresh: "fmlookup M x = None"
    and eval_power: "clength * scale = 2 ^ N"
    and trace_rounds_fit: "Suc (ceil_log clength) \<le> N"
    and trace_rate: "4*fri_padded_degree_bound (clength - 1) \<le> clength*scale"
  shows
    "card {y.
      hash_state_relation_transition
        (conditioned_fri_relation_bounded L
          (mca_conditioned_trace_fri_bad_challenge_relation))
        M (fmupd x y M)}
      \<le> fri_mca_direct_cap +
        (7 * L + 2)"
unfolding hash_relation_transition_fmap conditioned_fri_relation_bounded_fmap
proof (rule fmap_guarded_transition_target_card[
    where U=UNIV and T="conditioned_fri_relation_drift_targets M x", simplified])
 show "\<And>v. card (fmdom' (fmupd x v M)) \<le> L \<Longrightarrow> card (fmdom' M) \<le> L"
   by (rule fmap_domain_cap_update)
 show "card (fmdom' M) \<le> L \<Longrightarrow> card {v. fmap_relation_direct mca_conditioned_trace_fri_bad_challenge_relation M x v} \<le> fri_mca_direct_cap"
   using mca_conditioned_trace_fri_bad_challenge_relation_direct_fiber_card_bound[OF eval_power trace_rounds_fit trace_rate]
   by (simp add: hash_relation_direct_fmap)
 show "card (fmdom' M) \<le> L \<Longrightarrow> {v. fmap_relation_drift mca_conditioned_trace_fri_bad_challenge_relation M x v}
     \<subseteq> conditioned_fri_relation_drift_targets M x"
   using mca_conditioned_trace_fri_bad_challenge_relation_drift_activation_imp_target[OF fresh]
   by (auto simp: hash_relation_drift_fmap)
 show "card (fmdom' M) \<le> L \<Longrightarrow> card (conditioned_fri_relation_drift_targets M x) \<le> 7*L+2"
   using card_conditioned_fri_relation_drift_targets_le[of M x] by linarith
qed


lemma
  wp_ro_checked_staged_transcript_with_query_witnesses_mca_conditioned_trace_fri_relation:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
    and eval_power: "clength * scale = 2 ^ N"
    and trace_rounds_fit: "Suc (ceil_log clength) \<le> N"
    and trace_rate: "4*fri_padded_degree_bound (clength - 1) \<le> clength*scale"
  defines "q \<equiv> ro_checked_staged_transcript_hash_query_budget_for budgets"
  shows
    "wp_event
      (ro_checked_staged_transcript_program_with_first_root_and_query_witnesses
        A)
      (hash_state_relation_transition_event
        (conditioned_fri_relation_bounded q
          (mca_conditioned_trace_fri_bad_challenge_relation))
        (HashMap adversary_initial_state))
      adversary_initial_state
      \<le> real
          (q *
            (fri_mca_direct_cap +
              (7 * q + 2))) /
        real size"
unfolding q_def
 by (rule adaptive_hash_query_budget_relation_bound[OF
   adaptive_hash_query_budget_ro_checked_staged_transcript_program_with_first_root_and_query_witnesses_all_rounds[
     OF wf controlled]])
   (rule mca_conditioned_trace_fri_bounded_transition_fiber_card_bound[
     OF _ eval_power trace_rounds_fit trace_rate])



lemma mca_conditioned_composition_fri_bounded_transition_fiber_card_bound:
  assumes fresh: "fmlookup M x = None"
    and eval_power: "clength * scale = 2 ^ N"
    and composition_rounds_fit:
      "Suc (ceil_log (Suc maxDegree)) \<le> N"
    and composition_rate: "4*fri_padded_degree_bound maxDegree \<le> clength*scale"
  shows
    "card {y.
      hash_state_relation_transition
        (conditioned_fri_relation_bounded L
          (mca_conditioned_composition_fri_bad_challenge_relation))
        M (fmupd x y M)}
      \<le> fri_mca_direct_cap +
        (7 * L + 2)"
unfolding hash_relation_transition_fmap conditioned_fri_relation_bounded_fmap
proof (rule fmap_guarded_transition_target_card[
    where U=UNIV and T="conditioned_fri_relation_drift_targets M x", simplified])
 show "\<And>v. card (fmdom' (fmupd x v M)) \<le> L \<Longrightarrow> card (fmdom' M) \<le> L"
   by (rule fmap_domain_cap_update)
 show "card (fmdom' M) \<le> L \<Longrightarrow> card {v. fmap_relation_direct mca_conditioned_composition_fri_bad_challenge_relation M x v} \<le> fri_mca_direct_cap"
   using mca_conditioned_composition_fri_bad_challenge_relation_direct_fiber_card_bound[OF eval_power composition_rounds_fit composition_rate]
   by (simp add: hash_relation_direct_fmap)
 show "card (fmdom' M) \<le> L \<Longrightarrow> {v. fmap_relation_drift mca_conditioned_composition_fri_bad_challenge_relation M x v}
     \<subseteq> conditioned_fri_relation_drift_targets M x"
   using mca_conditioned_composition_fri_bad_challenge_relation_drift_activation_imp_target[OF fresh]
   by (auto simp: hash_relation_drift_fmap)
 show "card (fmdom' M) \<le> L \<Longrightarrow> card (conditioned_fri_relation_drift_targets M x) \<le> 7*L+2"
   using card_conditioned_fri_relation_drift_targets_le[of M x] by linarith
qed


lemma
  wp_ro_checked_staged_transcript_with_query_witnesses_mca_conditioned_composition_fri_relation:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
    and eval_power: "clength * scale = 2 ^ N"
    and composition_rounds_fit:
      "Suc (ceil_log (Suc maxDegree)) \<le> N"
    and composition_rate: "4*fri_padded_degree_bound maxDegree \<le> clength*scale"
  defines "q \<equiv> ro_checked_staged_transcript_hash_query_budget_for budgets"
  shows
    "wp_event
      (ro_checked_staged_transcript_program_with_first_root_and_query_witnesses
        A)
      (hash_state_relation_transition_event
        (conditioned_fri_relation_bounded q
          (mca_conditioned_composition_fri_bad_challenge_relation))
        (HashMap adversary_initial_state))
      adversary_initial_state
      \<le> real
          (q *
            (fri_mca_direct_cap +
              (7 * q + 2))) /
        real size"
unfolding q_def
 by (rule adaptive_hash_query_budget_relation_bound[OF
   adaptive_hash_query_budget_ro_checked_staged_transcript_program_with_first_root_and_query_witnesses_all_rounds[
     OF wf controlled]])
   (rule mca_conditioned_composition_fri_bounded_transition_fiber_card_bound[
     OF _ eval_power composition_rounds_fit composition_rate])



definition fri_mca_trace_builder_bad ::
  "'f staged_proof_data \<Rightarrow> 'f protocol_channel \<Rightarrow> bool"
where "fri_mca_trace_builder_bad data state \<longleftrightarrow>
  \<not> hash_map_output_collision state \<and>
  PState adversary_initial_state \<notin> hash_map_output_values state \<and>
  fri_mca_chain_bad_event (clength - 1) fri_mca_quarter_radii
    (staged_trace_fri_roots data) (staged_trace_fri_challenges data) state"

definition fri_mca_composition_builder_bad ::
  "'f staged_proof_data \<Rightarrow> 'f protocol_channel \<Rightarrow> bool"
where "fri_mca_composition_builder_bad data state \<longleftrightarrow>
  \<not> hash_map_output_collision state \<and>
  PState adversary_initial_state \<notin> hash_map_output_values state \<and>
  to_nat (staged_degree data) \<le> maxDegree \<and>
  fri_mca_chain_bad_event (to_nat (staged_degree data)) fri_mca_quarter_radii
    (staged_composition_fri_roots data) (staged_composition_fri_challenges data) state"

lemma checked_builder_bad_relation_bound:
  assumes evidence: "\<And>data t. Some (data,t)\<in>set_pmf
      ((ro_checked_staged_transcript_program A) adversary_initial_state)
      \<Longrightarrow> Bad data t \<Longrightarrow> \<exists>k v. hash_state_relation_active R (HashMap t) k v"
    and domain: "\<And>prefix prefix_state data query_start raws query_states t.
      Some (((prefix,prefix_state),data,query_start,raws,query_states),t)\<in>set_pmf
        ((ro_checked_staged_transcript_program_with_first_root_and_query_witnesses A)
          adversary_initial_state) \<Longrightarrow> Bad data t \<Longrightarrow> card (fmdom' (HashMap t))\<le>L"
    and accounting: "wp_event
      (ro_checked_staged_transcript_program_with_first_root_and_query_witnesses A)
      (hash_state_relation_transition_event (conditioned_fri_relation_bounded L R)
        (HashMap adversary_initial_state)) adversary_initial_state\<le>C"
  shows "wp_event
    (ro_checked_staged_transcript_program_with_first_root_and_query_witnesses A)
    (\<lambda>out. case out of None \<Rightarrow> False
      | Some ((prefix_with_state,data,query_start,raws,query_states),t) \<Rightarrow> Bad data t)
    adversary_initial_state\<le>C"
proof -
 let ?run = "ro_checked_staged_transcript_program_with_first_root_and_query_witnesses A"
 let ?project = "\<lambda>(_,data,query_start,raws,query_states). data"
 have projection: "map_spmf (map_prod ?project id) (?run adversary_initial_state) =
     ro_checked_staged_transcript_program A adversary_initial_state"
   unfolding split_def
   by (rule sm_projection_spmf[OF first_root_transcript_projection[unfolded split_def]])
 have native: "Sigma_Algebra.measure (measure_spmf (?run adversary_initial_state))
     {out. Bad (?project (fst out)) (snd out)} \<le> C"
 proof (rule spmf_projected_guarded_evidence_bound[OF projection,
       where R=R and G="\<lambda>M. card (fmdom' M) \<le> L" and cache=HashMap
         and M="HashMap adversary_initial_state"])
   show "\<And>x t. (x,t)\<in>set_spmf (ro_checked_staged_transcript_program A adversary_initial_state)
     \<Longrightarrow> Bad x t \<Longrightarrow> \<exists>k v. fmap_relation_active R (HashMap t) k v"
     using evidence by (auto simp: in_set_spmf hash_state_relation_active_def fmap_relation_active_def)
   show "\<And>x t. (x,t)\<in>set_spmf (?run adversary_initial_state) \<Longrightarrow>
     Bad (?project x) t \<Longrightarrow> card (fmdom' (HashMap t)) \<le> L"
     using domain by (auto simp: in_set_spmf split: prod.splits)
   show "\<And>k v. \<not> fmap_relation_active
     (fmap_guarded_relation (\<lambda>M. card (fmdom' M) \<le> L) R)
     (HashMap adversary_initial_state) k v"
     by (simp add: fmap_relation_active_def adversary_initial_state_def)
   show "Sigma_Algebra.measure (measure_spmf (?run adversary_initial_state))
     {out. fmap_relation_transition (fmap_guarded_relation (\<lambda>M. card (fmdom' M) \<le> L) R)
       (HashMap adversary_initial_state) (HashMap (snd out))} \<le> C"
     using accounting by (simp only: native_relation_event conditioned_fri_relation_bounded_fmap)
 qed
 show ?thesis using native by (simp add: wp_event_success split_def)
qed


lemma trace_mca_bad_evidence:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
    and outcome: "Some (data,t)\<in>set_pmf
      ((ro_checked_staged_transcript_program A) adversary_initial_state)"
    and bad: "fri_mca_trace_builder_bad data t"
  shows "\<exists>k v. hash_state_relation_active
    mca_conditioned_trace_fri_bad_challenge_relation (HashMap t) k v"
  by (rule checked_builder_trace_mca_online_bad_imp_conditioned_relation_active[
      OF wf controlled outcome])
    (use bad in \<open>auto simp: fri_mca_trace_builder_bad_def fri_mca_chain_bad_event_def\<close>)

lemma composition_mca_bad_evidence:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
    and outcome: "Some (data,t)\<in>set_pmf
      ((ro_checked_staged_transcript_program A) adversary_initial_state)"
    and bad: "fri_mca_composition_builder_bad data t"
  shows "\<exists>k v. hash_state_relation_active
    mca_conditioned_composition_fri_bad_challenge_relation (HashMap t) k v"
  by (rule checked_builder_composition_mca_online_bad_imp_conditioned_relation_active[
      OF wf controlled outcome])
    (use bad in \<open>auto simp: fri_mca_composition_builder_bad_def fri_mca_chain_bad_event_def\<close>)

lemma wp_ro_checked_staged_transcript_trace_mca_bad:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
    and ep: "clength * scale = 2 ^ N"
    and fit: "Suc (ceil_log clength) \<le> N"
    and rate: "4 * fri_padded_degree_bound (clength - 1) \<le> clength * scale"
  defines "q \<equiv> ro_checked_staged_transcript_hash_query_budget_for budgets"
  shows "wp_event
    (ro_checked_staged_transcript_program_with_first_root_and_query_witnesses A)
    (\<lambda>out. case out of None \<Rightarrow> False
      | Some ((prefix_with_state, data, query_start, raws, query_states), state) \<Rightarrow>
        fri_mca_trace_builder_bad data state)
    adversary_initial_state \<le>
      real (q * (fri_mca_direct_cap + (7*q+2))) / real size"
  unfolding q_def
  apply (rule checked_builder_bad_relation_bound[
    where R=mca_conditioned_trace_fri_bad_challenge_relation
      and L="ro_checked_staged_transcript_hash_query_budget_for budgets"])
    apply (erule trace_mca_bad_evidence[OF wf controlled])
    apply assumption
   apply (erule ro_checked_staged_transcript_program_with_first_root_map_domain_bound_all_rounds[
     OF wf controlled])
   apply (simp add: fri_mca_trace_builder_bad_def)
  by (rule wp_ro_checked_staged_transcript_with_query_witnesses_mca_conditioned_trace_fri_relation[
    OF wf controlled ep fit rate])

lemma wp_ro_checked_staged_transcript_composition_mca_bad:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
    and ep: "clength * scale = 2 ^ N"
    and fit: "Suc (ceil_log (Suc maxDegree)) \<le> N"
    and rate: "4 * fri_padded_degree_bound maxDegree \<le> clength * scale"
  defines "q \<equiv> ro_checked_staged_transcript_hash_query_budget_for budgets"
  shows "wp_event
    (ro_checked_staged_transcript_program_with_first_root_and_query_witnesses A)
    (\<lambda>out. case out of None \<Rightarrow> False
      | Some ((prefix_with_state, data, query_start, raws, query_states), state) \<Rightarrow>
        fri_mca_composition_builder_bad data state)
    adversary_initial_state \<le>
      real (q * (fri_mca_direct_cap + (7*q+2))) / real size"
  unfolding q_def
  apply (rule checked_builder_bad_relation_bound[
    where R=mca_conditioned_composition_fri_bad_challenge_relation
      and L="ro_checked_staged_transcript_hash_query_budget_for budgets"])
    apply (erule composition_mca_bad_evidence[OF wf controlled])
    apply assumption
   apply (erule ro_checked_staged_transcript_program_with_first_root_map_domain_bound_all_rounds[
     OF wf controlled])
   apply (simp add: fri_mca_composition_builder_bad_def)
  by (rule wp_ro_checked_staged_transcript_with_query_witnesses_mca_conditioned_composition_fri_relation[
    OF wf controlled ep fit rate])

end

end
