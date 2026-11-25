(*  Title:      Soundness_FRI_Conditioned_Builder_Split.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_Conditioned_Builder_Split
  imports
  "Stark.Soundness_FRI_Conditioned_Prequery"
begin

context soundness
begin

definition fri_builder_conceptual_layers
  :: "'f list \<Rightarrow> 'f protocol_channel \<Rightarrow> 'f \<Rightarrow> 'f list list"
where
  "fri_builder_conceptual_layers roots builder_state final_value =
    map
      (\<lambda>j. conceptual_table builder_state (roots ! j)
        (length (fri_canonical_domain_at j)))
      [0..<length roots] @
    [replicate
      (length (fri_canonical_domain_at (length roots))) final_value]"

lemma fri_builder_conceptual_layers_at:
  assumes j_bound: "j < length roots"
  shows
    "fri_builder_conceptual_layers roots builder_state final_value ! j =
      conceptual_table builder_state (roots ! j)
        (length (fri_canonical_domain_at j))"
  unfolding fri_builder_conceptual_layers_def
  by (simp add: nth_append j_bound)

lemma fri_builder_conceptual_layers_final:
  "fri_builder_conceptual_layers roots builder_state final_value !
      length roots =
    replicate (length (fri_canonical_domain_at (length roots)))
      final_value"
  unfolding fri_builder_conceptual_layers_def
  by (simp add: nth_append)

lemma fri_builder_bad_challenge_cover_imp_online_bad:
  assumes cover:
      "challenges \<in>
        generic_fri_bad_challenge_lists (length challenges)
          (fri_conditioned_bad_challenges d
            (\<lambda>j _. fri_builder_conceptual_layers roots builder_state
              final_value ! j))"
    and lengths: "length challenges = length roots"
  shows
    "\<exists>j < length challenges.
      challenges ! j \<in>
        fri_online_bad_challenges d j builder_state (roots ! j)"
proof -
  have multiround:
      "challenges \<in>
        fri_multiround_bad_challenge_lists (length challenges)
          (fri_conditioned_bad_challenges d
            (\<lambda>j _. fri_builder_conceptual_layers roots builder_state
              final_value ! j))"
    using cover unfolding generic_fri_bad_challenge_lists_def .
  from multiround obtain j where
    j_bound: "j < length challenges"
    and bad:
      "challenges ! j \<in>
        fri_conditioned_bad_challenges d
          (\<lambda>j _. fri_builder_conceptual_layers roots builder_state
            final_value ! j)
          j (take j challenges)"
    unfolding fri_multiround_bad_challenge_lists_def by blast
  have root_bound: "j < length roots"
    using j_bound lengths by simp
  have layer_at:
      "fri_builder_conceptual_layers roots builder_state final_value ! j =
        conceptual_table builder_state (roots ! j)
          (length (fri_canonical_domain_at j))"
    by (rule fri_builder_conceptual_layers_at[OF root_bound])
  have bad':
      "challenges ! j \<in>
        fri_conditioned_bad_challenges d
          (\<lambda>_ _. conceptual_table builder_state (roots ! j)
            (length (fri_canonical_domain_at j))) j []"
    using bad
    unfolding fri_conditioned_bad_challenges_def Let_def
    by (simp only: layer_at)
  have online:
      "challenges ! j \<in>
        fri_online_bad_challenges d j builder_state (roots ! j)"
    unfolding fri_online_bad_challenges_def fri_online_conceptual_layer_def
    using bad' by simp
  show ?thesis
    using j_bound online by blast
qed


lemma fri_builder_conceptual_layers_cong_hash_map:
  assumes same: "HashMap s = HashMap t"
  shows "fri_builder_conceptual_layers roots s final_value =
    fri_builder_conceptual_layers roots t final_value"
  unfolding fri_builder_conceptual_layers_def
  by (simp only: conceptual_table_cong_hash_map[OF same])

end

end
