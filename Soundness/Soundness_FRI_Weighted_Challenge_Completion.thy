(*  Title:      Soundness_FRI_Weighted_Challenge_Completion.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_Weighted_Challenge_Completion
  imports
  "Stark.Soundness_FRI_Weighted_Execution_Replay" "Stark.Soundness_FRI_Weighted_Long_Paths" "Stark.Soundness_FRI_RO_Actual_Query_Trace_Composition_Target_Bound" "Stark.Soundness_FRI_First_Root_RO_Actual_Query_Route" "Stark.Soundness_FRI_Correlated_Agreement_Actual_Query"
begin

context soundness
begin

lemma cfa_branch_mass:
 "lpw_mass (query_index_raw_preimage
   (fri_mca_residual_query_indices N r is_trace prefix prefix_state data s))
  \<le> real (query_raw_preimage_card_envelope (fri_mca_residual_branch_bound r is_trace))/real size"
proof -
 let ?I="fri_mca_residual_query_indices N r is_trace prefix prefix_state data s"
 have card: "card(query_index_raw_preimage ?I)\<le>
   query_raw_preimage_card_envelope (fri_mca_residual_branch_bound r is_trace)"
   by (rule order_trans[OF card_query_index_raw_preimage_le_query_envelope[
       OF fri_mca_residual_query_indices_subset]
       query_raw_preimage_card_envelope_mono[OF fri_mca_residual_query_indices_card]])
 show ?thesis unfolding lpl_mass_eq ep_mass_def
   by (intro ennreal_leI real_nat_divide_right_mono[OF card])
qed

end

context soundness
begin



lemma cita_witness_target_probability:
 "wp_event (ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses A)
    (hash_new_output_hit_event B a) s =
  wp_event (ro_absorb_checked_staged_security_experiment_with_data_state A)
    (hash_new_output_hit_event B a) s"
  by (simp only: hash_new_output_hit_event_as_state_event
    wp_ro_security_with_first_root_state_event wp_ro_security_with_saved_state_event)

lemma cita_final_initial_bound:
 assumes wf: "staged_budget_wellformed budgets"
   and controlled: "staged_adversary_controlled budgets A"
 shows "wp_event
   (ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses A)
   (hash_new_output_hit_event {PState adversary_initial_state} adversary_initial_state)
   adversary_initial_state \<le>
   real (ro_absorb_checked_staged_security_hash_query_budget_for budgets)/real size"
proof -
 have target: "hash_target_program {PState adversary_initial_state}
   (ro_absorb_checked_staged_security_hash_query_budget_for budgets)
   (ro_absorb_checked_staged_security_experiment_with_data_state A)"
   by (rule hash_target_program_ro_absorb_checked_staged_security_experiment_with_data_state[OF wf controlled])
 have bound: "wp_event (ro_absorb_checked_staged_security_experiment_with_data_state A)
     (hash_new_output_hit_event {PState adversary_initial_state} adversary_initial_state)
     adversary_initial_state \<le>
     hash_target_budget_value {PState adversary_initial_state}
       (ro_absorb_checked_staged_security_hash_query_budget_for budgets)"
   using target unfolding hash_target_program_def hash_target_budget_def by blast
 show ?thesis using bound
   by (simp add: cita_witness_target_probability hash_target_budget_value_def)
qed

lemma cita_initial_guard_exact:
 "\<not>hash_new_output_hit_event {PState adversary_initial_state}
    adversary_initial_state (Some(x,t)) \<longleftrightarrow>
  PState adversary_initial_state\<notin>hash_map_output_values t"
 by (auto simp: hash_new_output_hit_event_def hash_map_new_output_hit_def
   hash_map_output_values_def adversary_initial_state_def)

lemma cita_semantic_guard_split:
 assumes hit:
   "ro_absorb_checked_staged_security_query_head_dependent_actual_query_index_list_hit
     (ro_mca_decoded_semantic_query_lists rT rC) out"
 shows "final_hash_collision_event out \<or>
   hash_new_output_hit_event {PState adversary_initial_state} adversary_initial_state out \<or>
   ro_absorb_checked_staged_security_with_first_root_prefix_merkle_target_hit out \<or>
   ro_absorb_checked_staged_security_with_first_root_clean_composition_prefix_target_hit out \<or>
   vr_clean_semantic_event rT rC out"
proof -
 obtain prefix prefix_state data query_start raws query_states attacker_state result u where
   out: "out=Some (((((prefix,prefix_state),data,query_start,raws,query_states),attacker_state),result),u)"
   using hit unfolding
     ro_absorb_checked_staged_security_query_head_dependent_actual_query_index_list_hit_def
   by (cases out) (auto split: prod.splits)
 have guarded: "vr_clean_semantic_event rT rC out \<longleftrightarrow>
   \<not>hash_map_output_collision u \<and>
   PState adversary_initial_state\<notin>hash_map_output_values u \<and>
   \<not>hash_map_new_output_hit
     (first_trace_fri_root_prefix_merkle_targets prefix prefix_state) prefix_state u \<and>
   \<not>hash_map_new_output_hit
     (ro_actual_query_composition_prefix_targets data query_start) query_start u"
   using hit unfolding out vr_original_event_guarded_iff by simp
 show ?thesis
   using guarded cita_initial_guard_exact[of _ u]
   unfolding out
     ro_absorb_checked_staged_security_with_first_root_prefix_merkle_target_hit_def
     ro_absorb_checked_staged_security_with_first_root_clean_composition_prefix_target_hit_def
     ro_absorb_checked_staged_security_with_first_root_composition_prefix_target_hit_def
     final_hash_collision_event_def
   by force
qed

end

context soundness
begin

definition lck_endpoint where
 "lck_endpoint M xs=(SOME v. ro_absorb_lookup_chain (channel_for_hash_map M)
   (PState adversary_initial_state) xs v)"

lemma lck_endpoint_eq:
 "ro_absorb_lookup_chain (channel_for_hash_map M) (PState adversary_initial_state) xs v
  \<Longrightarrow> lck_endpoint M xs=v"
 unfolding lck_endpoint_def
 by (rule some_equality) (assumption, erule ro_absorb_lookup_chain_functional)

definition lck_trace_keys where
 "lck_trace_keys M data=map (\<lambda>i. TraceFriChallenge i
   (lck_endpoint M (staged_trace_root data#take (Suc i) (staged_trace_fri_roots data))))
   [0..<length(staged_trace_fri_roots data)]"

definition lck_composition_keys where
 "lck_composition_keys M data=map (\<lambda>i. CompositionFriChallenge i
   (lck_endpoint M (composition_fri_challenge_prefix_messages
    (staged_trace_root data) (staged_trace_fri_roots data) (staged_trace_final data)
    (staged_alphas data) (staged_degree data) (staged_composition_fri_roots data) i)))
   [0..<length(staged_composition_fri_roots data)]"

definition lck_keys where
 "lck_keys M data=lck_trace_keys M data@lck_composition_keys M data"

lemma lck_distinct: "distinct (lck_keys M data)"
 unfolding lck_keys_def lck_trace_keys_def lck_composition_keys_def
 by (auto simp: distinct_map inj_on_def)

lemma lck_only_fri:
 "key\<in>set(lck_keys M data) \<Longrightarrow>
   (\<exists>i v. key=TraceFriChallenge i v \<or> key=CompositionFriChallenge i v)"
 unfolding lck_keys_def lck_trace_keys_def lck_composition_keys_def by auto

lemma lck_prefix_exists:
 assumes header: "as_header M start data"
   and split: "weighted_semantic_header data=xs@ys"
 shows "\<exists>v. ro_absorb_lookup_chain (channel_for_hash_map M)
   (PState adversary_initial_state) xs v"
proof -
 obtain rest where chain: "ro_absorb_lookup_chain (channel_for_hash_map M)
   (PState adversary_initial_state) (weighted_semantic_header data@rest) start"
   using header unfolding as_header_def by blast
 have "ro_absorb_lookup_chain (channel_for_hash_map M)
   (PState adversary_initial_state) (xs@(ys@rest)) start"
   using chain by (simp only: split append_assoc)
 then show ?thesis using ro_absorb_lookup_chain_append_split[where xs=xs]
   by blast
qed

lemma lck_trace_prefix_exists:
 assumes header: "as_header M start data"
 shows "\<exists>v. ro_absorb_lookup_chain (channel_for_hash_map M)
   (PState adversary_initial_state)
   (staged_trace_root data#take (Suc i) (staged_trace_fri_roots data)) v"
proof -
 let ?ys="drop (Suc i) (staged_trace_fri_roots data)@[staged_trace_final data]@
   staged_alphas data@[staged_degree data]@staged_composition_fri_roots data@[staged_composition_final data]"
 show ?thesis
  by (rule lck_prefix_exists[OF header, where ys="?ys"])
    (simp add: weighted_semantic_header_def verifier_header_messages_def append_assoc[symmetric])
qed

lemma lck_composition_prefix_exists:
 assumes header: "as_header M start data"
 shows "\<exists>v. ro_absorb_lookup_chain (channel_for_hash_map M)
   (PState adversary_initial_state)
   (composition_fri_challenge_prefix_messages (staged_trace_root data)
     (staged_trace_fri_roots data) (staged_trace_final data) (staged_alphas data)
     (staged_degree data) (staged_composition_fri_roots data) i) v"
proof -
 let ?ys="drop (Suc i) (staged_composition_fri_roots data)@[staged_composition_final data]"
 show ?thesis
  by (rule lck_prefix_exists[OF header, where ys="?ys"])
    (simp add: weighted_semantic_header_def verifier_header_messages_def
      composition_fri_challenge_prefix_messages_def)
qed

lemma lck_endpoint_extension:
 assumes ext: "channel_for_hash_map M\<le>channel_for_hash_map U"
   and exists: "\<exists>v. ro_absorb_lookup_chain (channel_for_hash_map M)
     (PState adversary_initial_state) xs v"
 shows "lck_endpoint U xs=lck_endpoint M xs"
proof -
 obtain v where chain: "ro_absorb_lookup_chain (channel_for_hash_map M)
   (PState adversary_initial_state) xs v" using exists by blast
 have final: "ro_absorb_lookup_chain (channel_for_hash_map U)
   (PState adversary_initial_state) xs v"
   by (rule ro_absorb_lookup_chain_mono[OF chain ext])
 show ?thesis using lck_endpoint_eq[OF chain] lck_endpoint_eq[OF final] by simp
qed

lemma lck_keys_extension:
 assumes ext: "channel_for_hash_map M\<le>channel_for_hash_map U"
   and header: "as_header M start data"
 shows "lck_keys U data=lck_keys M data"
proof -
 have trace: "\<And>i. lck_endpoint U (staged_trace_root data#take (Suc i) (staged_trace_fri_roots data))=
   lck_endpoint M (staged_trace_root data#take (Suc i) (staged_trace_fri_roots data))"
   by (rule lck_endpoint_extension[OF ext lck_trace_prefix_exists[OF header]])
 have comp: "\<And>i. lck_endpoint U (composition_fri_challenge_prefix_messages
   (staged_trace_root data) (staged_trace_fri_roots data) (staged_trace_final data)
   (staged_alphas data) (staged_degree data) (staged_composition_fri_roots data) i)=
   lck_endpoint M (composition_fri_challenge_prefix_messages
   (staged_trace_root data) (staged_trace_fri_roots data) (staged_trace_final data)
   (staged_alphas data) (staged_degree data) (staged_composition_fri_roots data) i)"
   by (rule lck_endpoint_extension[OF ext lck_composition_prefix_exists[OF header]])
 show ?thesis unfolding lck_keys_def lck_trace_keys_def lck_composition_keys_def
   by (simp only: trace comp)
qed

end

context soundness
begin

definition lcs_score where
 "lcs_score ks S p rt ffs cfs n i v M =
   lca_avg ks (fmlookup M) (\<lambda>bs. lpd_score (S bs) p rt ffs cfs n i v M)"

lemma lcs_lookup_update:
 "fmlookup (fmupd k z M)=(fmlookup M)(k:=Some z)"
 by (rule ext) simp

lemma lcs_fri_route_update:
 assumes fri: "(\<exists>j w. key=TraceFriChallenge j w \<or> key=CompositionFriChallenge j w)"
 shows "lpa_route rt ffs cfs (fmupd key z M)=lpa_route rt ffs cfs M"
proof -
 have fibers: "\<And>v w. pair_route_fiber UNIV rt ffs cfs v
     (channel_for_hash_map (fmupd key z M)) w=
   pair_route_fiber UNIV rt ffs cfs v (channel_for_hash_map M) w"
    using fri
    by (elim exE disjE; simp add: pair_route_fiber_def serial_round_authenticated_def
      partial_authenticated_table_def fri_mfold_chunks_authenticated_def
      fri_layer_chunk_authenticated_def)
  show ?thesis unfolding lpa_route_def Let_def
    by (simp only: fibers)
qed

lemma lcs_fri_score_update:
 assumes fri: "(\<exists>j w. key=TraceFriChallenge j w \<or> key=CompositionFriChallenge j w)"
 shows "lpd_score S p rt ffs cfs n i v (fmupd key z M)=
   lpd_score S p rt ffs cfs n i v M"
proof -
 have samples: "lpa_samples (fmupd key z M)=lpa_samples M"
   using fri by (auto simp: lpa_samples_def fun_eq_iff)
 show ?thesis unfolding lpd_score_def lcs_fri_route_update[OF fri] samples ..
qed

lemma lcs_fri_fresh_average:
 assumes distinct: "distinct ks" and fresh: "fmlookup M key=None"
   and fri: "\<exists>j w. key=TraceFriChallenge j w \<or> key=CompositionFriChallenge j w"
 shows "lpw_mean (\<lambda>z. lcs_score ks S p rt ffs cfs n i v (fmupd key z M))=
   lcs_score ks S p rt ffs cfs n i v M"
 unfolding lcs_score_def lcs_fri_score_update[OF fri] lcs_lookup_update
 by (rule lca_avg_fresh_update) (rule distinct, rule fresh)

lemma lcs_query_fresh_average:
 assumes fresh: "fmlookup M (QueryIndexChallenge j w)=None"
   and outside: "QueryIndexChallenge j w\<notin>set ks"
 shows "lpw_mean (\<lambda>z. lcs_score ks S p rt ffs cfs n i v
    (fmupd (QueryIndexChallenge j w) z M))=
   lcs_score ks S p rt ffs cfs n i v M"
 unfolding lcs_score_def lcs_lookup_update lca_avg_update_irrelevant[OF outside]
 by (simp only: lca_avg_swap lpd_query_fresh_average[OF fresh])

lemma lcs_other_update:
 assumes mass: "\<And>bs. lpw_mass (S bs)\<le>p"
   and outside: "key\<notin>set ks"
   and fresh: "fmlookup M key=None"
   and nonquery: "\<And>j w. key\<noteq>QueryIndexChallenge j w"
   and nohit: "z\<notin>weighted_semantic_interval_targets M"
   and roots: "causal_route_roots rt ffs cfs\<subseteq>weighted_semantic_interval_targets M"
   and clean: "\<not>hash_map_output_collision (channel_for_hash_map (fmupd key z M))"
 shows "lcs_score ks S p rt ffs cfs n i v (fmupd key z M)\<le>
   lcs_score ks S p rt ffs cfs n i v M"
 unfolding lcs_score_def lcs_lookup_update lca_avg_update_irrelevant[OF outside]
 by (rule lca_avg_mono)
    (unfold lpd_score_def, rule lpa_nonquery_score[OF mass fresh nonquery nohit roots clean])

end

context soundness
begin

lemma lcd_stopped_probe:
 assumes distinct: "distinct ks"
   and tags: "\<And>k. k\<in>set ks \<Longrightarrow> \<exists>j w. k=TraceFriChallenge j w \<or> k=CompositionFriChallenge j w"
   and mass: "\<And>bs. lpw_mass (S bs)\<le>p"
   and roots: "causal_route_roots rt ffs cfs\<subseteq>weighted_semantic_interval_targets (HashMap s)"
 shows "wp (pair_probe key)
   (\<lambda>out. case out of None \<Rightarrow> 0 | Some(e,t) \<Rightarrow>
     if \<not>fc_bad_record {} e \<and> \<not>hash_map_output_collision (channel_for_hash_map (HashMap t))
     then lcs_score ks S p rt ffs cfs n i v (HashMap t) else 0) s
   \<le>lcs_score ks S p rt ffs cfs n i v (HashMap s)"
proof (rule lpd_guarded_probe_bound[where averaged="key\<in>set ks \<or> (\<exists>j w. key=QueryIndexChallenge j w)"])
  assume fresh: "fmlookup (HashMap s) key=None"
    and active: "key\<in>set ks \<or> (\<exists>j w. key=QueryIndexChallenge j w)"
  have average: "lpw_mean (\<lambda>z. lcs_score ks S p rt ffs cfs n i v (fmupd key z (HashMap s)))=
      lcs_score ks S p rt ffs cfs n i v (HashMap s)"
  proof (cases "key\<in>set ks")
    case True
    show ?thesis by (rule lcs_fri_fresh_average[OF distinct fresh tags[OF True]])
  next
    case False
    obtain j w where key: "key=QueryIndexChallenge j w" using active False by blast
    show ?thesis unfolding key
      by (rule lcs_query_fresh_average[OF fresh[unfolded key] False[unfolded key]])
  qed
  show "lpw_mean (\<lambda>raw. lcs_score ks S p rt ffs cfs n i v (fmupd key raw (HashMap s)))\<le>
      lcs_score ks S p rt ffs cfs n i v (HashMap s)" by (simp only: average)
next
  fix raw t
  assume fresh: "fmlookup (HashMap s) key=None"
    and inactive: "\<not>(key\<in>set ks \<or> (\<exists>j w. key=QueryIndexChallenge j w))"
    and good: "\<not>fc_bad_record {} (HashMap s,key,raw) \<and>
      \<not>hash_map_output_collision (channel_for_hash_map (HashMap t))"
    and maps: "HashMap t=fmupd key raw (HashMap s)"
  have outside: "key\<notin>set ks" and nonquery: "\<And>j w. key\<noteq>QueryIndexChallenge j w"
    using inactive by blast+
  have nohit: "raw\<notin>weighted_semantic_interval_targets (HashMap s)"
    using good fresh by (simp add: fc_bad_record_def fc_target_def)
  have clean: "\<not>hash_map_output_collision (channel_for_hash_map (fmupd key raw (HashMap s)))"
    using good maps by simp
  show "lcs_score ks S p rt ffs cfs n i v (HashMap t)\<le>lcs_score ks S p rt ffs cfs n i v (HashMap s)"
    unfolding maps by (rule lcs_other_update[OF mass outside fresh nonquery nohit roots clean])
qed

end

context soundness
begin

definition lcf_data where
 "lcf_data data bs = data\<lparr>
   staged_trace_fri_challenges := take (length(staged_trace_fri_roots data)) bs,
   staged_composition_fri_challenges := drop (length(staged_trace_fri_roots data)) bs\<rparr>"

definition lcf_raw where
 "lcf_raw N r is_trace prefix prefix_state M data bs =
   query_index_raw_preimage (fri_mca_residual_query_indices N r is_trace
     prefix prefix_state (lcf_data data bs) (channel_for_hash_map M))"

definition ro_mca_weighted_fri_base where
 "ro_mca_weighted_fri_base r is_trace = real (query_raw_preimage_card_envelope
   (fri_mca_residual_branch_bound r is_trace))/real size"

lemma ro_mca_weighted_fri_base_nonneg [simp]:
  "0 \<le> ro_mca_weighted_fri_base r is_trace"
  by (simp add: ro_mca_weighted_fri_base_def)

lemma lcf_mass:
 "lpw_mass(lcf_raw N r is_trace prefix prefix_state M data bs)\<le>ro_mca_weighted_fri_base r is_trace"
 unfolding lcf_raw_def ro_mca_weighted_fri_base_def by (rule cfa_branch_mass)

lemma lcf_data_actual:
 assumes len: "length (staged_trace_fri_challenges data)=length(staged_trace_fri_roots data)"
 shows "lcf_data data (staged_trace_fri_challenges data@staged_composition_fri_challenges data)=data"
 using len unfolding lcf_data_def by simp

end

end
