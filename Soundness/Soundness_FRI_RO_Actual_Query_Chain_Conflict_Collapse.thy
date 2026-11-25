(*  Title:      Soundness_FRI_RO_Actual_Query_Chain_Conflict_Collapse.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_RO_Actual_Query_Chain_Conflict_Collapse
  imports
  "Stark.Soundness_FRI_RO_Actual_Query_Fold_Evidence"
begin

context soundness
begin

definition generic_fri_recorded_value_chain_evidence
  :: "'f list \<Rightarrow> 'f list \<Rightarrow> 'f \<Rightarrow> nat list \<Rightarrow>
      'f list list list \<Rightarrow> bool"
where
  "generic_fri_recorded_value_chain_evidence roots challenges final_value
      query_idxs round_layers \<longleftrightarrow>
    length challenges = length roots \<and>
    length round_layers = length query_idxs \<and>
    (\<forall>round_idx < length query_idxs.
      \<exists>chain_values.
        length chain_values = Suc (length challenges) \<and>
        chain_values ! length challenges = final_value \<and>
        (\<forall>layer_idx < length challenges.
          \<exists>xp_path xn xn_path.
            fri_layer_step_evidence
              (roots ! layer_idx)
              (challenges ! layer_idx)
              (fri_evidence_layer_len roots layer_idx)
              (fri_evidence_layer_idx roots query_idxs round_idx layer_idx)
              (2 ^ layer_idx)
              (fri_sibling_index
                (fri_evidence_layer_len roots layer_idx)
                (fri_evidence_layer_idx roots query_idxs round_idx layer_idx))
              (chain_values ! layer_idx) xp_path xn xn_path
              (fri_evidence_next_idx roots query_idxs round_idx layer_idx)
              (chain_values ! Suc layer_idx)
              (round_layers ! round_idx ! layer_idx)))"

lemma generic_fri_recorded_value_chain_evidenceE:
  assumes chain:
    "generic_fri_recorded_value_chain_evidence roots challenges final_value
      query_idxs round_layers"
    and round_bound: "round_idx < length query_idxs"
  obtains chain_values where
    "length challenges = length roots"
    "length round_layers = length query_idxs"
    "length chain_values = Suc (length challenges)"
    "chain_values ! length challenges = final_value"
    "\<forall>layer_idx < length challenges.
      \<exists>xp_path xn xn_path.
        fri_layer_step_evidence
          (roots ! layer_idx)
          (challenges ! layer_idx)
          (fri_evidence_layer_len roots layer_idx)
          (fri_evidence_layer_idx roots query_idxs round_idx layer_idx)
          (2 ^ layer_idx)
          (fri_sibling_index
            (fri_evidence_layer_len roots layer_idx)
            (fri_evidence_layer_idx roots query_idxs round_idx layer_idx))
          (chain_values ! layer_idx) xp_path xn xn_path
          (fri_evidence_next_idx roots query_idxs round_idx layer_idx)
          (chain_values ! Suc layer_idx)
          (round_layers ! round_idx ! layer_idx)"
  using chain round_bound
  unfolding generic_fri_recorded_value_chain_evidence_def
  by blast

text \<open>Normalize recorded-chain geometry once per arbitrary FRI side. This forward conversion erases the initial-value witness; authentication is separate.\<close>

lemma ro_fri_recorded_chains_imp_generic_value_chain_evidence:
  assumes layers_len: "length round_layers = length raws"
    and chains: "\<And>r. r < length raws \<Longrightarrow>
      \<exists>x. ro_fri_fold_recorded_chain_evidence bfs (index (to_nat (raws ! r)))
        x (clength * scale) 1 (round_layers ! r) final"
  shows "generic_fri_recorded_value_chain_evidence (map snd bfs) (map fst bfs) final
    (map (\<lambda>raw. index (to_nat raw)) raws) round_layers"
  using layers_len chains
  unfolding generic_fri_recorded_value_chain_evidence_def
    ro_fri_fold_recorded_chain_evidence_def fri_evidence_layer_len_def
    fri_evidence_layer_idx_def fri_evidence_next_idx_def
  by auto

lemma ro_recorded_query_fri_accepted_evidence_all_value_chains:
  assumes trace_layers_len:
      "length trace_round_layers = length raws"
    and composition_layers_len:
      "length composition_round_layers = length raws"
    and accepted:
      "\<forall>round_idx < length raws.
        ro_recorded_query_fri_accepted_evidence
          fr f_fl f_final as fl final (raws ! round_idx)
          (trace_round_layers ! round_idx)
          (composition_round_layers ! round_idx) final_state"
  shows
    "generic_fri_recorded_value_chain_evidence
       (map snd f_fl) (map fst f_fl) f_final
       (map (\<lambda>raw. index (to_nat raw)) raws) trace_round_layers \<and>
     generic_fri_recorded_value_chain_evidence
       (map snd fl) (map fst fl) final
       (map (\<lambda>raw. index (to_nat raw)) raws) composition_round_layers"
proof -
  have chains:
      "(\<exists>x. ro_fri_fold_recorded_chain_evidence f_fl (index (to_nat (raws ! r)))
          x (clength * scale) 1 (trace_round_layers ! r) f_final) \<and>
       (\<exists>x. ro_fri_fold_recorded_chain_evidence fl (index (to_nat (raws ! r)))
          x (clength * scale) 1 (composition_round_layers ! r) final)"
    if r: "r < length raws" for r
    using ro_recorded_query_fri_accepted_evidence_recorded_chains[
      OF accepted[rule_format, OF r]] by blast
  show ?thesis
    by (intro conjI;
        rule ro_fri_recorded_chains_imp_generic_value_chain_evidence)
      (use trace_layers_len composition_layers_len chains in auto)
qed

definition generic_fri_recorded_chunks_authenticated
  :: "'f list \<Rightarrow> nat list \<Rightarrow> 'f list list list \<Rightarrow>
      ('f, 'a) protocol_channel_scheme \<Rightarrow> bool"
where
  "generic_fri_recorded_chunks_authenticated roots query_idxs round_layers
      final_state \<longleftrightarrow>
    length round_layers = length query_idxs \<and>
    (\<forall>round_idx < length query_idxs. \<forall>layer_idx < length roots.
      fri_layer_chunk_authenticated
        (roots ! layer_idx)
        (fri_evidence_layer_len roots layer_idx)
        (fri_evidence_layer_idx roots query_idxs round_idx layer_idx)
        (round_layers ! round_idx ! layer_idx) final_state)"

text \<open>Authenticated chunks are lifted from actual per-round, per-layer authentication premises.\<close>

lemma ro_fri_recorded_chunks_imp_generic_authenticated:
  assumes layers_len: "length round_layers = length raws"
    and auth: "\<And>r j. r < length raws \<Longrightarrow> j < length bfs \<Longrightarrow>
      fri_layer_chunk_authenticated (map snd bfs ! j)
        (fri_layer_lengths (length bfs) (clength * scale) ! j)
        (fri_layer_indices (length bfs) (index (to_nat (raws ! r))) (clength * scale) ! j)
        (round_layers ! r ! j) final_state"
  shows "generic_fri_recorded_chunks_authenticated (map snd bfs)
    (map (\<lambda>raw. index (to_nat raw)) raws) round_layers final_state"
  using layers_len auth
  unfolding generic_fri_recorded_chunks_authenticated_def
    fri_evidence_layer_len_def fri_evidence_layer_idx_def
  by auto

lemma ro_recorded_query_fri_accepted_evidence_all_chunks_authenticated:
  assumes trace_layers_len:
      "length trace_round_layers = length raws"
    and composition_layers_len:
      "length composition_round_layers = length raws"
    and accepted:
      "\<forall>round_idx < length raws.
        ro_recorded_query_fri_accepted_evidence
          fr f_fl f_final as fl final (raws ! round_idx)
          (trace_round_layers ! round_idx)
          (composition_round_layers ! round_idx) final_state"
  shows
    "generic_fri_recorded_chunks_authenticated
       (map snd f_fl) (map (\<lambda>raw. index (to_nat raw)) raws)
       trace_round_layers final_state \<and>
     generic_fri_recorded_chunks_authenticated
       (map snd fl) (map (\<lambda>raw. index (to_nat raw)) raws)
       composition_round_layers final_state"
proof -
  have trace:
    "generic_fri_recorded_chunks_authenticated (map snd f_fl)
      (map (\<lambda>raw. index (to_nat raw)) raws) trace_round_layers final_state"
    by (rule ro_fri_recorded_chunks_imp_generic_authenticated[OF trace_layers_len])
      (use accepted in \<open>auto simp: ro_recorded_query_fri_accepted_evidence_def\<close>)
  have composition:
    "generic_fri_recorded_chunks_authenticated (map snd fl)
      (map (\<lambda>raw. index (to_nat raw)) raws) composition_round_layers final_state"
    by (rule ro_fri_recorded_chunks_imp_generic_authenticated[OF composition_layers_len])
      (use accepted in \<open>auto simp: ro_recorded_query_fri_accepted_evidence_def\<close>)
  show ?thesis using trace composition by blast
qed

end

end
