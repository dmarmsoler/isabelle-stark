(*  Title:      Soundness_FRI_Conditioned_Prequery.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_Conditioned_Prequery
  imports
  "Stark.Soundness_Conceptual_Table" "Stark.Soundness_FRI_Conditioned_Multiround"
begin

context soundness
begin

definition fri_online_conceptual_layer
  :: "nat \<Rightarrow> ('f, 'a) protocol_channel_scheme \<Rightarrow> 'f \<Rightarrow> 'f list"
where
  "fri_online_conceptual_layer i s fri_root =
    conceptual_table s fri_root (length (fri_canonical_domain_at i))"

definition fri_online_bad_challenges
  :: "nat \<Rightarrow> nat \<Rightarrow> ('f, 'a) protocol_channel_scheme \<Rightarrow> 'f \<Rightarrow> 'f set"
where
  "fri_online_bad_challenges d i s fri_root =
    fri_conditioned_bad_challenges d
      (\<lambda>_ _. fri_online_conceptual_layer i s fri_root) i []"

lemma card_fri_online_bad_challenges_le_one:
  "card (fri_online_bad_challenges d i s fri_root) \<le> 1"
  unfolding fri_online_bad_challenges_def
  by (rule card_fri_conditioned_bad_challenges_le_one)

end

end
