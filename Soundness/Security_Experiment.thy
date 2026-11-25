(*  Title:      Security_Experiment.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Security_Experiment
  imports
  "Stark.Soundness_Oracle_Budgets" "Stark.Soundness_Oracle_Merkle"
begin

context soundness
begin

definition adversary_initial_state :: "'f protocol_channel"
  where
    "adversary_initial_state =
      \<lparr>HashMap = fmempty, PState = 0, PTranscript = [],
       PTraceFriCounter = 0, PCompositionFriCounter = 0,
       PAlphaCounter = 0, PQueryCounter = 0\<rparr>"

lemma adversary_initial_state_simps[simp]:
  "HashMap adversary_initial_state = fmempty"
  "PState adversary_initial_state = 0"
  "PTranscript adversary_initial_state = []"
  "PTraceFriCounter adversary_initial_state = 0"
  "PCompositionFriCounter adversary_initial_state = 0"
  "PAlphaCounter adversary_initial_state = 0"
  "PQueryCounter adversary_initial_state = 0"
  unfolding adversary_initial_state_def by simp_all

lemma adversary_initial_state_eq_verifier_initial_state:
  "adversary_initial_state = verifier_initial_state []"
  unfolding adversary_initial_state_def verifier_initial_state_def by simp

definition verifier_state_from_adversary
  :: "'f protocol_channel \<Rightarrow> 'f list \<Rightarrow> 'f protocol_channel"
  where
    "verifier_state_from_adversary s tr =
      \<lparr>HashMap = HashMap s, PState = 0, PTranscript = tr,
       PTraceFriCounter = 0, PCompositionFriCounter = 0,
       PAlphaCounter = 0, PQueryCounter = 0\<rparr>"

lemma verifier_state_from_adversary_simps[simp]:
  "HashMap (verifier_state_from_adversary s tr) = HashMap s"
  "PState (verifier_state_from_adversary s tr) = 0"
  "PTranscript (verifier_state_from_adversary s tr) = tr"
  "PTraceFriCounter (verifier_state_from_adversary s tr) = 0"
  "PCompositionFriCounter (verifier_state_from_adversary s tr) = 0"
  "PAlphaCounter (verifier_state_from_adversary s tr) = 0"
  "PQueryCounter (verifier_state_from_adversary s tr) = 0"
  unfolding verifier_state_from_adversary_def by simp_all

definition verifier_state_transfer
  :: "'f list \<Rightarrow> (unit, 'f protocol_channel) state_monad"
  where
    "verifier_state_transfer tr =
      get \<bind> (\<lambda>s. put (verifier_state_from_adversary s tr))"

lemma verifier_state_transfer_outcomeE:
  assumes
    "Some ((), t) \<in> set_pmf ((verifier_state_transfer tr) s)"
  shows "t = verifier_state_from_adversary s tr"
  using assms unfolding verifier_state_transfer_def
  by (auto elim!: set_pmf_bindE)

lemma hash_map_preserving_verifier_state_transfer:
  "hash_map_preserving (verifier_state_transfer tr)"
  unfolding hash_map_preserving_def
  using verifier_state_transfer_outcomeE by fastforce

lemma hash_map_preserving_imp_hash_range_budget_zero_semantic:
  fixes m :: "('r, 'f protocol_channel) state_monad"
  assumes preserving: "hash_map_preserving m"
  shows "hash_range_budget 0 m"
  using preserving
  unfolding hash_range_budget_def hash_map_preserving_def
    hash_map_output_values_def
  by auto


lemma hash_range_budget_verifier_state_transfer:
  "hash_range_budget 0 (verifier_state_transfer tr)"
  by (rule hash_map_preserving_imp_hash_range_budget_zero_semantic)
    (rule hash_map_preserving_verifier_state_transfer)

lemma hash_collision_budget_verifier_state_transfer:
  "hash_collision_budget 0 (verifier_state_transfer tr)"
  by (rule hash_map_preserving_imp_hash_collision_budget_zero_semantic)
    (rule hash_map_preserving_verifier_state_transfer)

lemma hash_map_output_values_adversary_initial_state[simp]:
  "hash_map_output_values adversary_initial_state = {}"
  unfolding adversary_initial_state_eq_verifier_initial_state by simp

lemma adversary_initial_state_no_output_collision[simp]:
  "\<not> hash_map_output_collision adversary_initial_state"
  unfolding hash_map_output_collision_def by simp

lemma hash_map_output_collision_bad_imp_security_new_collision:
  assumes bad: "hash_map_output_collision_bad adversary_initial_state out"
  shows "hash_new_collision_event adversary_initial_state out"
proof -
  have new_bad: "hash_map_new_output_collision_bad adversary_initial_state out"
    by (rule hash_map_output_collision_bad_imp_new_collision_bad_if_initial_clean)
      (use bad in simp_all)
  show ?thesis
    by (rule hash_map_new_output_collision_bad_imp_hash_new_collision_event
        [OF new_bad])
qed

end

end
