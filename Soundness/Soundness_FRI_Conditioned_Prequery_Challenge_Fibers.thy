(*  Title:      Soundness_FRI_Conditioned_Prequery_Challenge_Fibers.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_Conditioned_Prequery_Challenge_Fibers
  imports
  "Stark.FRI_Challenge_Prefix_Facts" "Stark.Soundness_FRI_Conditioned_Query_Challenge_Dual"
  "Deterministic_Evidence.Certified_Challenge_Fibers"
begin

context soundness
begin

definition ro_conditioned_trace_nondegenerate_challenge_candidates
  :: "(('f protocol_hash_input, 'f) fmap) \<Rightarrow>
      'f protocol_hash_input \<Rightarrow> 'f \<Rightarrow> 'f \<Rightarrow> 'f set"
where
  "ro_conditioned_trace_nondegenerate_challenge_candidates M x u z =
    {b. \<exists>fr roots last_value i ast.
      length roots = ceil_log clength \<and>
      i < length roots \<and>
      ro_absorb_lookup_chain (channel_for_hash_map M)
        (PState adversary_initial_state)
        (fr # take (Suc i) roots) ast \<and>
      x = TraceFriChallenge i ast \<and>
      u = (if Suc i < length roots then roots ! Suc i else last_value) \<and>
      (let layers =
        fri_builder_conceptual_layers roots
          (channel_for_hash_map M) last_value;
        query_idx =
          fri_evidence_next_idx roots [index (to_nat z)] 0 i
       in query_idx \<in>
            fri_conditioned_agreement_indices i
              (layers ! i) (layers ! Suc i) b \<and>
          query_idx \<notin>
            fri_conditioned_degenerate_agreement_indices i
              (layers ! i) (layers ! Suc i))}"

definition ro_conditioned_composition_nondegenerate_challenge_candidates
  :: "(('f protocol_hash_input, 'f) fmap) \<Rightarrow>
      'f protocol_hash_input \<Rightarrow> 'f \<Rightarrow> 'f \<Rightarrow> 'f set"
where
  "ro_conditioned_composition_nondegenerate_challenge_candidates M x u z =
    {b. \<exists>fr trace_roots trace_final as dg roots last_value i ast.
      length trace_roots = ceil_log clength \<and>
      length as = length spec \<and>
      to_nat dg \<le> maxDegree \<and>
      length roots = ceil_log (Suc (to_nat dg)) \<and>
      i < length roots \<and>
      ro_absorb_lookup_chain (channel_for_hash_map M)
        (PState adversary_initial_state)
        (composition_fri_challenge_prefix_messages
          fr trace_roots trace_final as dg roots i) ast \<and>
      x = CompositionFriChallenge i ast \<and>
      u = (if Suc i < length roots then roots ! Suc i else last_value) \<and>
      (let layers =
        fri_builder_conceptual_layers roots
          (channel_for_hash_map M) last_value;
        query_idx =
          fri_evidence_next_idx roots [index (to_nat z)] 0 i
       in query_idx \<in>
            fri_conditioned_agreement_indices i
              (layers ! i) (layers ! Suc i) b \<and>
          query_idx \<notin>
            fri_conditioned_degenerate_agreement_indices i
              (layers ! i) (layers ! Suc i))}"

lemma fri_evidence_next_idx_same_length_singleton:
  assumes "length roots = length roots'"
  shows
    "fri_evidence_next_idx roots [q] 0 i =
      fri_evidence_next_idx roots' [q] 0 i"
  using assms
  unfolding fri_evidence_next_idx_def fri_evidence_layer_idx_def
    fri_evidence_layer_len_def
  by simp

lemma fri_builder_conceptual_layers_pair_eq:
  assumes len_eq: "length roots = length roots'"
    and i_bound: "i < length roots"
    and current_root: "roots ! i = roots' ! i"
    and next_left:
      "u = (if Suc i < length roots then roots ! Suc i else last_value)"
    and next_right:
      "u = (if Suc i < length roots' then roots' ! Suc i else last_value')"
  shows
    "fri_builder_conceptual_layers roots s last_value ! i =
       fri_builder_conceptual_layers roots' s last_value' ! i"
    "fri_builder_conceptual_layers roots s last_value ! Suc i =
       fri_builder_conceptual_layers roots' s last_value' ! Suc i"
proof -
  show current:
      "fri_builder_conceptual_layers roots s last_value ! i =
       fri_builder_conceptual_layers roots' s last_value' ! i"
    using i_bound len_eq current_root
    by (simp add: fri_builder_conceptual_layers_at)
  show next_layer:
      "fri_builder_conceptual_layers roots s last_value ! Suc i =
       fri_builder_conceptual_layers roots' s last_value' ! Suc i"
  proof (cases "Suc i < length roots")
    case True
    then have right_bound: "Suc i < length roots'"
      using len_eq by simp
    have next_root: "roots ! Suc i = roots' ! Suc i"
      using next_left next_right True right_bound by simp
    show ?thesis
      using True right_bound len_eq next_root
      by (simp add: fri_builder_conceptual_layers_at)
  next
    case False
    have left_final: "Suc i = length roots"
      using i_bound False by arith
    have right_final: "Suc i = length roots'"
      using left_final len_eq by simp
    have value_eq: "last_value = last_value'"
      using next_left next_right False left_final right_final by simp
    show ?thesis
      using left_final right_final len_eq value_eq
        fri_builder_conceptual_layers_final[of roots s last_value]
        fri_builder_conceptual_layers_final[of roots' s last_value']
      by simp
  qed
qed

lemma card_fri_conditioned_nondegenerate_agreement_challenges_le_one:
  "card {b. idx \<in> fri_conditioned_agreement_indices i current next b \<and>
      idx \<notin> fri_conditioned_degenerate_agreement_indices i current next} \<le> 1"
proof -
  have finite: "finite {b. idx \<in> fri_conditioned_agreement_indices i current next b \<and>
      idx \<notin> fri_conditioned_degenerate_agreement_indices i current next}" by simp
  show ?thesis
    using finite
    by (auto simp: card_le_Suc0_iff_eq
      intro: fri_conditioned_nondegenerate_agreement_challenge_unique)
qed

lemma card_ro_conditioned_trace_nondegenerate_challenge_candidates_le_one:
  assumes clean: "\<not> hash_map_output_collision (channel_for_hash_map M)"
    and no_initial:
      "PState adversary_initial_state \<notin>
        hash_map_output_values (channel_for_hash_map M)"
  shows
    "card (ro_conditioned_trace_nondegenerate_challenge_candidates
      M x u z) \<le> 1"

proof -
  let ?F = "ro_conditioned_trace_nondegenerate_challenge_candidates M x u z"
  let ?C = "\<lambda>(roots::'f list,last_value::'f,i::nat).
    length roots = ceil_log clength \<and> i < length roots \<and>
    (\<exists>fr ast. ro_absorb_lookup_chain (channel_for_hash_map M)
      (PState adversary_initial_state) (fr # take (Suc i) roots) ast \<and>
      x = TraceFriChallenge i ast \<and>
      u = (if Suc i < length roots then roots ! Suc i else last_value))"
  let ?B = "\<lambda>(roots::'f list,last_value::'f,i::nat).
    {b. let layers = fri_builder_conceptual_layers roots (channel_for_hash_map M) last_value;
      query_idx = fri_evidence_next_idx roots [index (to_nat z)] 0 i
     in query_idx \<in> fri_conditioned_agreement_indices i (layers ! i) (layers ! Suc i) b \<and>
        query_idx \<notin> fri_conditioned_degenerate_agreement_indices i (layers ! i) (layers ! Suc i)}"
  show ?thesis
  proof (rule coherent_certificate_fiber_card_bound[where C="\<lambda>_. ?C" and B="\<lambda>_. ?B"])
    show "\<And>b. b \<in> ?F \<Longrightarrow> \<exists>c. ?C c \<and> b \<in> ?B c"
      unfolding ro_conditioned_trace_nondegenerate_challenge_candidates_def Let_def
      by (fastforce simp only: split_paired_Ex case_prod_conv)
  next
    fix b b' c d
    assume "b \<in> ?F" "b' \<in> ?F" and c: "?C c" and d: "?C d"
    obtain roots last_value i where c_eq: "c = (roots,last_value,i)" by (cases c) auto
    obtain roots' last_value' i' where d_eq: "d = (roots',last_value',i')" by (cases d) auto
    from c obtain fr ast where len: "length roots = ceil_log clength"
      and bound: "i < length roots"
      and chain: "ro_absorb_lookup_chain (channel_for_hash_map M)
        (PState adversary_initial_state) (fr # take (Suc i) roots) ast"
      and key: "x = TraceFriChallenge i ast"
      and successor: "u = (if Suc i < length roots then roots ! Suc i else last_value)"
      by (auto simp only: c_eq case_prod_conv)
    from d obtain fr' ast' where len': "length roots' = ceil_log clength"
      and bound': "i' < length roots'"
      and chain': "ro_absorb_lookup_chain (channel_for_hash_map M)
        (PState adversary_initial_state) (fr' # take (Suc i') roots') ast'"
      and key': "x = TraceFriChallenge i' ast'"
      and successor': "u = (if Suc i' < length roots' then roots' ! Suc i' else last_value')"
      by (auto simp only: d_eq case_prod_conv)
    have i_eq: "i' = i" and ast_eq: "ast' = ast" using key key' by simp_all
    have right_chain: "ro_absorb_lookup_chain (channel_for_hash_map M)
        (PState adversary_initial_state) (fr' # take (Suc i) roots') ast"
      using chain' i_eq ast_eq by simp
    have messages: "fr # take (Suc i) roots = fr' # take (Suc i) roots'"
      by (rule ro_absorb_lookup_chain_injective_if_clean_and_no_initial_target[
        OF clean no_initial chain right_chain])
    have nth: "take (Suc i) roots ! i = take (Suc i) roots' ! i" using messages by simp
    have root: "roots ! i = roots' ! i" using nth bound bound' i_eq by simp
    have lengths: "length roots = length roots'" using len len' by simp
    have right_successor: "u = (if Suc i < length roots' then roots' ! Suc i else last_value')"
      using successor' i_eq by simp
    have layers:
      "fri_builder_conceptual_layers roots (channel_for_hash_map M) last_value ! i =
       fri_builder_conceptual_layers roots' (channel_for_hash_map M) last_value' ! i"
      "fri_builder_conceptual_layers roots (channel_for_hash_map M) last_value ! Suc i =
       fri_builder_conceptual_layers roots' (channel_for_hash_map M) last_value' ! Suc i"
      by (rule fri_builder_conceptual_layers_pair_eq[
        OF lengths bound root successor right_successor])+
    have query: "fri_evidence_next_idx roots [index (to_nat z)] 0 i =
      fri_evidence_next_idx roots' [index (to_nat z)] 0 i"
      by (rule fri_evidence_next_idx_same_length_singleton[OF lengths])
    show "?B c = ?B d" using layers query i_eq by (simp add: c_eq d_eq Let_def)
  next
    show "\<And>b c. b \<in> ?F \<Longrightarrow> ?C c \<Longrightarrow> finite (?B c)"
      by (simp split: prod.splits)
  next
    show "\<And>b c. b \<in> ?F \<Longrightarrow> ?C c \<Longrightarrow> card (?B c) \<le> 1"
      by (auto simp only: Let_def split: prod.splits
        intro: card_fri_conditioned_nondegenerate_agreement_challenges_le_one)
  qed
qed

lemma card_ro_conditioned_composition_nondegenerate_challenge_candidates_le_one:
  assumes clean: "\<not> hash_map_output_collision (channel_for_hash_map M)"
    and no_initial:
      "PState adversary_initial_state \<notin>
        hash_map_output_values (channel_for_hash_map M)"
  shows
    "card (ro_conditioned_composition_nondegenerate_challenge_candidates
      M x u z) \<le> 1"

proof -
  let ?F = "ro_conditioned_composition_nondegenerate_challenge_candidates M x u z"
  let ?C = "\<lambda>(roots::'f list,last_value::'f,i::nat).
    i < length roots \<and> (\<exists>fr trace_roots trace_final as dg ast.
      length trace_roots = ceil_log clength \<and> length as = length spec \<and>
      to_nat dg \<le> maxDegree \<and> length roots = ceil_log (Suc (to_nat dg)) \<and>
      ro_absorb_lookup_chain (channel_for_hash_map M) (PState adversary_initial_state)
        (composition_fri_challenge_prefix_messages fr trace_roots trace_final as dg roots i) ast \<and>
      x = CompositionFriChallenge i ast \<and>
      u = (if Suc i < length roots then roots ! Suc i else last_value))"
  let ?B = "\<lambda>(roots::'f list,last_value::'f,i::nat).
    {b. let layers = fri_builder_conceptual_layers roots (channel_for_hash_map M) last_value;
      query_idx = fri_evidence_next_idx roots [index (to_nat z)] 0 i
     in query_idx \<in> fri_conditioned_agreement_indices i (layers ! i) (layers ! Suc i) b \<and>
        query_idx \<notin> fri_conditioned_degenerate_agreement_indices i (layers ! i) (layers ! Suc i)}"
  show ?thesis
  proof (rule coherent_certificate_fiber_card_bound[where C="\<lambda>_. ?C" and B="\<lambda>_. ?B"])
    show "\<And>b. b \<in> ?F \<Longrightarrow> \<exists>c. ?C c \<and> b \<in> ?B c"
      unfolding ro_conditioned_composition_nondegenerate_challenge_candidates_def Let_def
      apply clarify
      subgoal for b fr trace_roots trace_final as dg roots last_value i ast
        by (rule exI[of _ "(roots,last_value,i)"])
           (auto simp only: case_prod_conv;
            rule exI[of _ fr]; rule exI[of _ trace_roots];
            rule exI[of _ trace_final]; rule exI[of _ as];
            rule exI[of _ dg]; rule exI[of _ ast]; auto)
      done
  next
    fix b b' c d
    assume "b \<in> ?F" "b' \<in> ?F" and c: "?C c" and d: "?C d"
    obtain roots last_value i where c_eq: "c = (roots,last_value,i)" by (cases c) auto
    obtain roots' last_value' i' where d_eq: "d = (roots',last_value',i')" by (cases d) auto
    from c obtain fr tr tf as dg ast where tr: "length tr = ceil_log clength"
      and as: "length as = length spec" and degree: "to_nat dg \<le> maxDegree"
      and len: "length roots = ceil_log (Suc (to_nat dg))" and bound: "i < length roots"
      and chain: "ro_absorb_lookup_chain (channel_for_hash_map M) (PState adversary_initial_state)
        (composition_fri_challenge_prefix_messages fr tr tf as dg roots i) ast"
      and key: "x = CompositionFriChallenge i ast"
      and successor: "u = (if Suc i < length roots then roots ! Suc i else last_value)"
      by (auto simp only: c_eq case_prod_conv)
    from d obtain fr' tr' tf' as' dg' ast' where tr': "length tr' = ceil_log clength"
      and as': "length as' = length spec" and degree': "to_nat dg' \<le> maxDegree"
      and len': "length roots' = ceil_log (Suc (to_nat dg'))" and bound': "i' < length roots'"
      and chain': "ro_absorb_lookup_chain (channel_for_hash_map M) (PState adversary_initial_state)
        (composition_fri_challenge_prefix_messages fr' tr' tf' as' dg' roots' i') ast'"
      and key': "x = CompositionFriChallenge i' ast'"
      and successor': "u = (if Suc i' < length roots' then roots' ! Suc i' else last_value')"
      by (auto simp only: d_eq case_prod_conv)
    have i_eq: "i' = i" and ast_eq: "ast' = ast" using key key' by simp_all
    have right_chain: "ro_absorb_lookup_chain (channel_for_hash_map M) (PState adversary_initial_state)
        (composition_fri_challenge_prefix_messages fr' tr' tf' as' dg' roots' i) ast"
      using chain' i_eq ast_eq by simp
    have messages: "composition_fri_challenge_prefix_messages fr tr tf as dg roots i =
        composition_fri_challenge_prefix_messages fr' tr' tf' as' dg' roots' i"
      by (rule ro_absorb_lookup_chain_injective_if_clean_and_no_initial_target[
        OF clean no_initial chain right_chain])
    have decoded: "dg = dg' \<and> take (Suc i) roots = take (Suc i) roots'"
      by (rule composition_fri_challenge_prefix_messages_degree_roots_eq[
        OF tr tr' as as' messages])
    have nth: "take (Suc i) roots ! i = take (Suc i) roots' ! i" using decoded by simp
    have root: "roots ! i = roots' ! i" using nth bound bound' i_eq by simp
    have lengths: "length roots = length roots'" using len len' decoded by simp
    have right_successor: "u = (if Suc i < length roots' then roots' ! Suc i else last_value')"
      using successor' i_eq by simp
    have layers:
      "fri_builder_conceptual_layers roots (channel_for_hash_map M) last_value ! i =
       fri_builder_conceptual_layers roots' (channel_for_hash_map M) last_value' ! i"
      "fri_builder_conceptual_layers roots (channel_for_hash_map M) last_value ! Suc i =
       fri_builder_conceptual_layers roots' (channel_for_hash_map M) last_value' ! Suc i"
      by (rule fri_builder_conceptual_layers_pair_eq[
        OF lengths bound root successor right_successor])+
    have query: "fri_evidence_next_idx roots [index (to_nat z)] 0 i =
      fri_evidence_next_idx roots' [index (to_nat z)] 0 i"
      by (rule fri_evidence_next_idx_same_length_singleton[OF lengths])
    show "?B c = ?B d" using layers query i_eq by (simp add: c_eq d_eq Let_def)
  next
    show "\<And>b c. b \<in> ?F \<Longrightarrow> ?C c \<Longrightarrow> finite (?B c)"
      by (simp split: prod.splits)
  next
    show "\<And>b c. b \<in> ?F \<Longrightarrow> ?C c \<Longrightarrow> card (?B c) \<le> 1"
      by (auto simp only: Let_def split: prod.splits
        intro: card_fri_conditioned_nondegenerate_agreement_challenges_le_one)
  qed
qed

definition ro_conditioned_trace_nondegenerate_challenge_drift_values
  :: "(('f protocol_hash_input, 'f) fmap) \<Rightarrow>
      'f protocol_hash_input \<Rightarrow> 'f set"
where
  "ro_conditioned_trace_nondegenerate_challenge_drift_values M x =
    (\<Union>u \<in> transcript_absorb_message_values M.
      \<Union>z \<in> hash_map_output_values (channel_for_hash_map M).
        ro_conditioned_trace_nondegenerate_challenge_candidates M x u z)"

definition ro_conditioned_composition_nondegenerate_challenge_drift_values
  :: "(('f protocol_hash_input, 'f) fmap) \<Rightarrow>
      'f protocol_hash_input \<Rightarrow> 'f set"
where
  "ro_conditioned_composition_nondegenerate_challenge_drift_values M x =
    (\<Union>u \<in> transcript_absorb_message_values M.
      \<Union>z \<in> hash_map_output_values (channel_for_hash_map M).
        ro_conditioned_composition_nondegenerate_challenge_candidates
          M x u z)"

lemma card_ro_conditioned_trace_nondegenerate_challenge_drift_values:
  assumes clean: "\<not> hash_map_output_collision (channel_for_hash_map M)"
    and no_initial:
      "PState adversary_initial_state \<notin>
        hash_map_output_values (channel_for_hash_map M)"
  shows
    "card (ro_conditioned_trace_nondegenerate_challenge_drift_values M x)
      \<le> card (fmdom' M) * card (fmdom' M)"
proof -
  let ?U = "transcript_absorb_message_values M"
  let ?Z = "hash_map_output_values (channel_for_hash_map M)"
  let ?C =
    "\<lambda>u z. ro_conditioned_trace_nondegenerate_challenge_candidates M x u z"
  have pair_local: "\<And>u z. u \<in> ?U \<Longrightarrow> z \<in> ?Z \<Longrightarrow> card (?C u z) \<le> 1"
    by (rule
      card_ro_conditioned_trace_nondegenerate_challenge_candidates_le_one[
        OF clean no_initial])
  have pair_le: "card (\<Union>u \<in> ?U. \<Union>z \<in> ?Z. ?C u z) \<le> card ?U * card ?Z"
    apply (rule card_bounded_pair_union)
    subgoal by simp
    subgoal by simp
    subgoal by simp
    subgoal for u z by (rule pair_local)
    done
  have U_le: "card ?U \<le> card (fmdom' M)"
    by (rule card_transcript_absorb_message_values_le)
  have Z_le: "card ?Z \<le> card (fmdom' M)"
    using card_hash_map_output_values_le_fmdom[
      of "channel_for_hash_map M"]
    unfolding channel_for_hash_map_def by simp
  have product_le:
      "card ?U * card ?Z \<le> card (fmdom' M) * card (fmdom' M)"
    by (rule mult_le_mono[OF U_le Z_le])
  show ?thesis
    unfolding
      ro_conditioned_trace_nondegenerate_challenge_drift_values_def
    by (rule order_trans[OF pair_le product_le])
qed

lemma card_ro_conditioned_composition_nondegenerate_challenge_drift_values:
  assumes clean: "\<not> hash_map_output_collision (channel_for_hash_map M)"
    and no_initial:
      "PState adversary_initial_state \<notin>
        hash_map_output_values (channel_for_hash_map M)"
  shows
    "card
      (ro_conditioned_composition_nondegenerate_challenge_drift_values M x)
      \<le> card (fmdom' M) * card (fmdom' M)"
proof -
  let ?U = "transcript_absorb_message_values M"
  let ?Z = "hash_map_output_values (channel_for_hash_map M)"
  let ?C =
    "\<lambda>u z.
      ro_conditioned_composition_nondegenerate_challenge_candidates M x u z"
  have pair_local: "\<And>u z. u \<in> ?U \<Longrightarrow> z \<in> ?Z \<Longrightarrow> card (?C u z) \<le> 1"
    by (rule
      card_ro_conditioned_composition_nondegenerate_challenge_candidates_le_one[
        OF clean no_initial])
  have pair_le: "card (\<Union>u \<in> ?U. \<Union>z \<in> ?Z. ?C u z) \<le> card ?U * card ?Z"
    apply (rule card_bounded_pair_union)
    subgoal by simp
    subgoal by simp
    subgoal by simp
    subgoal for u z by (rule pair_local)
    done
  have U_le: "card ?U \<le> card (fmdom' M)"
    by (rule card_transcript_absorb_message_values_le)
  have Z_le: "card ?Z \<le> card (fmdom' M)"
    using card_hash_map_output_values_le_fmdom[
      of "channel_for_hash_map M"]
    unfolding channel_for_hash_map_def by simp
  have product_le:
      "card ?U * card ?Z \<le> card (fmdom' M) * card (fmdom' M)"
    by (rule mult_le_mono[OF U_le Z_le])
  show ?thesis
    unfolding
      ro_conditioned_composition_nondegenerate_challenge_drift_values_def
    by (rule order_trans[OF pair_le product_le])
qed

end

end
