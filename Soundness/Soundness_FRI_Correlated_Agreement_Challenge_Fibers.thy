(*  Title:      Soundness_FRI_Correlated_Agreement_Challenge_Fibers.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_Correlated_Agreement_Challenge_Fibers
  imports
  "Stark.Soundness_FRI_Conditioned_Composition_Padding_Relation" "Stark.Soundness_FRI_Correlated_Agreement_Challenge_Relations"
begin

context soundness
begin

lemma mca_conditioned_trace_fri_bad_challenge_relation_direct_fiber_card_bound:
  assumes eval_power: "clength * scale = 2 ^ N"
    and trace_rounds_fit: "Suc (ceil_log clength) \<le> N"
    and trace_rate: "4*fri_padded_degree_bound (clength - 1) \<le> clength*scale"
  shows
    "card {y.
      hash_state_relation_direct_activation
        (mca_conditioned_trace_fri_bad_challenge_relation) M x y}
      \<le> fri_mca_direct_cap"
  apply (rule trace_fri_certificate_fiber_card_bound[
    where M=M and x=x and m="ceil_log clength" and bad="\<lambda>s j rt. fri_mca_online_bad_challenges (clength-1) (fri_mca_quarter_radii j) j s rt"])
  subgoal premises direct for y
  proof -
    have rel: "mca_conditioned_trace_fri_bad_challenge_relation (fmupd x y M) x y"
      using direct by (auto simp: hash_state_relation_direct_activation_def
        hash_state_relation_active_def)
    show ?thesis
      by (rule mca_conditioned_trace_fri_bad_challenge_relationD[OF rel]) metis
  qed
  subgoal by simp
  subgoal for s j rt
    by (rule fri_mca_online_uniform_card[
      OF eval_power _ trace_rounds_fit trace_rate])
      (use clength_pos in auto)
  done

lemma mca_conditioned_composition_fri_bad_challenge_relation_direct_fiber_card_bound:
  assumes eval_power: "clength * scale = 2 ^ N"
    and composition_rounds_fit:
      "Suc (ceil_log (Suc maxDegree)) \<le> N"
    and composition_rate: "4*fri_padded_degree_bound maxDegree \<le> clength*scale"
  shows
    "card {y.
      hash_state_relation_direct_activation
        (mca_conditioned_composition_fri_bad_challenge_relation)
        M x y}
      \<le> fri_mca_direct_cap"
  apply (rule composition_fri_certificate_fiber_card_bound[
    where M=M and x=x and bad="\<lambda>s dg j rt. fri_mca_online_bad_challenges (to_nat dg) (fri_mca_quarter_radii j) j s rt"])
  subgoal premises direct for y
  proof -
    have rel: "mca_conditioned_composition_fri_bad_challenge_relation (fmupd x y M) x y"
      using direct by (auto simp: hash_state_relation_direct_activation_def
        hash_state_relation_active_def)
    show ?thesis
      by (rule mca_conditioned_composition_fri_bad_challenge_relationD[OF rel]) metis
  qed
  subgoal by simp
  subgoal premises local for s dg j rt
  proof -
    have rounds: "ceil_log(Suc(to_nat dg)) \<le> ceil_log(Suc maxDegree)"
      by (rule ceil_log_mono) (use local(1) in simp)
    have fit: "Suc(ceil_log(Suc(to_nat dg))) \<le> N"
      using rounds composition_rounds_fit by linarith
    have padded: "fri_padded_degree_bound(to_nat dg) \<le> fri_padded_degree_bound maxDegree"
      by (rule fri_padded_degree_bound_mono[OF local(1)])
    have rate: "4*fri_padded_degree_bound(to_nat dg) \<le> clength*scale"
      using padded composition_rate by linarith
    show ?thesis
      by (rule fri_mca_online_uniform_card[OF eval_power refl fit rate local(2)])
  qed
  done

end

end
