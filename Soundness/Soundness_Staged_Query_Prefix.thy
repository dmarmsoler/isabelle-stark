(*  Title:      Soundness_Staged_Query_Prefix.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_Staged_Query_Prefix
  imports
  "Stark.Security_Experiment"
begin

context soundness
begin

lemma hash_extends_verifier_state_from_adversary_right:
  assumes ext: "s \<le> t"
  shows "s \<le> verifier_state_from_adversary t tr"
  using ext
  unfolding verifier_state_from_adversary_def less_eq_hash_ext_def
    less_eq_fmap_def
  by simp

end

end
