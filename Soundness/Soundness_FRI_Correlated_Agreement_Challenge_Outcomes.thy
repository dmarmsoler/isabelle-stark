(*  Title:      Soundness_FRI_Correlated_Agreement_Challenge_Outcomes.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_Correlated_Agreement_Challenge_Outcomes
  imports
  "Stark.Soundness_FRI_Conditioned_Challenge_Outcome_Bridge" "Stark.Soundness_FRI_Correlated_Agreement_Challenge_Relations"
begin

context soundness
begin

lemma canonical_hash_map:
  "HashMap (channel_for_hash_map M)=M"
  by (simp add: channel_for_hash_map_def adversary_initial_state_def)

lemma canonical_collision:
  "hash_map_output_collision (channel_for_hash_map (HashMap s)) =
    hash_map_output_collision s"
  by (simp add: hash_map_output_collision_def canonical_hash_map)

lemma canonical_outputs:
  "hash_map_output_values (channel_for_hash_map (HashMap s)) =
    hash_map_output_values s"
  by (simp add: hash_map_output_values_def canonical_hash_map)

lemma canonical_absorb:
  "ro_absorb_lookup_chain (channel_for_hash_map (HashMap s)) initial messages final =
    ro_absorb_lookup_chain s initial messages final"
  by (rule ro_absorb_lookup_chain_cong_hash_map) (rule canonical_hash_map)

lemma canonical_mca_bad:
  "fri_mca_online_bad_challenges d radius i
      (channel_for_hash_map (HashMap s)) (rroot::'f) =
    fri_mca_online_bad_challenges d radius i s rroot"
proof -
  have tables: "conceptual_table (channel_for_hash_map (HashMap s)) = conceptual_table s"
    by (rule ext)+ (rule conceptual_table_cong_hash_map[OF canonical_hash_map])
  show ?thesis by (simp add: fri_mca_online_bad_challenges_def tables)
qed

lemma checked_builder_trace_mca_online_bad_imp_conditioned_relation_active:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
    and outcome:
      "Some (data, t) \<in>
        set_pmf
          ((ro_checked_staged_transcript_program A)
            adversary_initial_state)"
    and clean: "\<not> hash_map_output_collision t"
    and no_initial:
      "PState adversary_initial_state \<notin> hash_map_output_values t"
    and hit:
      "\<exists>j < length (staged_trace_fri_roots data).
        staged_trace_fri_challenges data ! j \<in>
          fri_mca_online_bad_challenges (clength - 1) (fri_mca_quarter_radii j) j t
            (staged_trace_fri_roots data ! j)"
  shows
    "\<exists>x y.
      hash_state_relation_active
        (mca_conditioned_trace_fri_bad_challenge_relation)
        (HashMap t) x y"
proof -
  let ?roots = "staged_trace_fri_roots data"
  let ?answers = "staged_trace_fri_challenges data"
  let ?certificate = "\<lambda>j final. ro_absorb_lookup_chain t
    (PState adversary_initial_state) (staged_trace_root data # take (Suc j) ?roots) final"
  have prefixes: "length ?roots=ceil_log clength \<and>
    (\<forall>j<length ?roots. \<exists>final. ?certificate j final \<and>
      fmlookup (HashMap t) (TraceFriChallenge j final)=Some (?answers!j))"
    using ro_checked_staged_transcript_program_conditioned_challenge_prefixes[
      OF wf controlled outcome] by blast
  have active: "\<exists>x y. fmap_relation_active
    mca_conditioned_trace_fri_bad_challenge_relation (HashMap t) x y"
  proof (rule fmap_bad_round_active[
      where answer="\<lambda>j. ?answers!j" and certificate="?certificate"
        and key=TraceFriChallenge and n="length ?roots"
        and bad="\<lambda>j. fri_mca_online_bad_challenges (clength-1)
          (fri_mca_quarter_radii j) j t (?roots!j)", OF hit])
    show "\<And>j. j<length ?roots \<Longrightarrow> \<exists>final.
      ?certificate j final \<and> fmlookup (HashMap t)
        (TraceFriChallenge j final)=Some (?answers!j)"
      using prefixes by blast
  next
    fix j final
    assume j: "j<length ?roots" and certificate: "?certificate j final"
      and bad: "?answers!j\<in>fri_mca_online_bad_challenges (clength-1)
        (fri_mca_quarter_radii j) j t (?roots!j)"
    show "mca_conditioned_trace_fri_bad_challenge_relation (HashMap t)
      (TraceFriChallenge j final) (?answers!j)"
      unfolding mca_conditioned_trace_fri_bad_challenge_relation_def Let_def
      apply (simp only: canonical_collision canonical_outputs canonical_absorb canonical_mca_bad)
      apply (intro conjI)
       apply (rule clean)
      apply (rule no_initial)
      apply (rule exI[where x="staged_trace_root data"])
      apply (rule exI[where x="?roots"])
      apply (rule exI[where x=final])
      apply (rule exI[where x=j])
      using prefixes j certificate bad by simp
  qed
  show ?thesis using active
    by (simp add: hash_state_relation_active_def fmap_relation_active_def)
qed

lemma checked_builder_composition_mca_online_bad_imp_conditioned_relation_active:
  assumes wf: "staged_budget_wellformed budgets"
    and controlled: "staged_adversary_controlled budgets A"
    and outcome:
      "Some (data, t) \<in>
        set_pmf
          ((ro_checked_staged_transcript_program A)
            adversary_initial_state)"
    and clean: "\<not> hash_map_output_collision t"
    and no_initial:
      "PState adversary_initial_state \<notin> hash_map_output_values t"
    and degree_bound: "to_nat (staged_degree data) \<le> maxDegree"
    and hit:
      "\<exists>j < length (staged_composition_fri_roots data).
        staged_composition_fri_challenges data ! j \<in>
          fri_mca_online_bad_challenges (to_nat (staged_degree data)) (fri_mca_quarter_radii j) j t
            (staged_composition_fri_roots data ! j)"
  shows
    "\<exists>x y.
      hash_state_relation_active
        (mca_conditioned_composition_fri_bad_challenge_relation)
        (HashMap t) x y"
proof -
  let ?roots = "staged_composition_fri_roots data"
  let ?answers = "staged_composition_fri_challenges data"
  let ?certificate = "\<lambda>j final. ro_absorb_lookup_chain t
    (PState adversary_initial_state) (composition_fri_challenge_prefix_messages
      (staged_trace_root data) (staged_trace_fri_roots data) (staged_trace_final data)
      (staged_alphas data) (staged_degree data) ?roots j) final"
  have prefixes: "length (staged_trace_fri_roots data)=ceil_log clength \<and>
    length (staged_alphas data)=length spec \<and>
    length ?roots=ceil_log (Suc (to_nat (staged_degree data))) \<and>
    (\<forall>j<length ?roots. \<exists>final. ?certificate j final \<and>
      fmlookup (HashMap t) (CompositionFriChallenge j final)=Some (?answers!j))"
    using ro_checked_staged_transcript_program_conditioned_challenge_prefixes[
      OF wf controlled outcome] by blast
  have active: "\<exists>x y. fmap_relation_active
    mca_conditioned_composition_fri_bad_challenge_relation (HashMap t) x y"
  proof (rule fmap_bad_round_active[
      where answer="\<lambda>j. ?answers!j" and certificate="?certificate"
        and key=CompositionFriChallenge and n="length ?roots"
        and M="HashMap t" and R=mca_conditioned_composition_fri_bad_challenge_relation
        and bad="\<lambda>j. fri_mca_online_bad_challenges (to_nat (staged_degree data))
          (fri_mca_quarter_radii j) j t (?roots!j)", OF hit])
    show "\<And>j. j<length ?roots \<Longrightarrow> \<exists>final.
      ?certificate j final \<and> fmlookup (HashMap t)
        (CompositionFriChallenge j final)=Some (?answers!j)"
      using prefixes by blast
  next
    fix j final
    assume j: "j<length ?roots" and certificate: "?certificate j final"
      and bad: "?answers!j\<in>fri_mca_online_bad_challenges (to_nat (staged_degree data))
        (fri_mca_quarter_radii j) j t (?roots!j)"
    show "mca_conditioned_composition_fri_bad_challenge_relation (HashMap t)
      (CompositionFriChallenge j final) (?answers!j)"
      unfolding mca_conditioned_composition_fri_bad_challenge_relation_def Let_def
      apply (simp only: canonical_collision canonical_outputs canonical_absorb canonical_mca_bad)
      apply (intro conjI)
       apply (rule clean)
      apply (rule no_initial)
      apply (rule exI[where x="staged_trace_root data"])
      apply (rule exI[where x="staged_trace_fri_roots data"])
      apply (rule exI[where x="staged_trace_final data"])
      apply (rule exI[where x="staged_alphas data"])
      apply (rule exI[where x="staged_degree data"])
      apply (rule exI[where x="?roots"])
      apply (rule exI[where x=final])
      apply (rule exI[where x=j])
      using prefixes degree_bound j certificate bad by simp
  qed
  show ?thesis using active
    by (simp add: hash_state_relation_active_def fmap_relation_active_def)
qed

end

end
