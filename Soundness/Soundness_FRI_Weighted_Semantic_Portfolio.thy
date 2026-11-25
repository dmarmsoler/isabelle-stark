(*  Title:      Soundness_FRI_Weighted_Semantic_Portfolio.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_Weighted_Semantic_Portfolio
  imports
  "Stark.Soundness_FRI_Weighted_Program_Logging" "Stark.Soundness_FRI_Weighted_Execution_Replay" "Stark.Soundness_FRI_Weighted_Long_Paths"
begin

context soundness
begin

definition lpp_record_score where
  "lpp_record_score rT rC n j e U =
    (case as_birth rT rC j e of None \<Rightarrow> 0 | Some f \<Rightarrow> lpl_family_score rT rC n f U)"

definition lpp_total where
  "lpp_total rT rC n j hist U = sum_list (map (\<lambda>e. lpp_record_score rT rC n j e U) hist)"

lemma lpp_total_append [simp]:
  "lpp_total rT rC n j (xs@ys) U = lpp_total rT rC n j xs U + lpp_total rT rC n j ys U"
  by (simp add: lpp_total_def)

lemma lpp_total_nil [simp]: "lpp_total rT rC n j [] U=0"
  by (simp add: lpp_total_def)

lemma lpp_total_singleton [simp]:
  "lpp_total rT rC n j [e] U=lpp_record_score rT rC n j e U"
  by (simp add: lpp_total_def)

lemma lpp_birth_mass:
  "as_birth rT rC j e=Some (AP_Family S rt ffs cfs v k) \<Longrightarrow> lpw_mass S\<le>ro_mca_weighted_semantic_base rT rC"
  using as_birth_valid[of rT rC j e "AP_Family S rt ffs cfs v k"]
  by (auto simp: ap_valid.simps lpl_mass_eq intro: ennreal_leI)

lemma lpp_birth_roots_in_history:
  assumes hist: "fc_history M0 hist U" and member: "e\<in>set hist"
    and birth: "as_birth rT rC j e=Some (AP_Family S rt ffs cfs v k)"
  shows "causal_route_roots rt ffs cfs\<subseteq>weighted_semantic_interval_targets U"
proof -
  obtain Me key raw where e: "e=(Me,key,raw)"
    and ext: "channel_for_hash_map (fmupd key raw Me)\<le>channel_for_hash_map U"
    by (rule fc_history_member[OF hist member])
  have roots: "causal_route_roots rt ffs cfs\<subseteq>weighted_semantic_interval_targets (fmupd key raw Me)"
    by (rule lpl_canonical_birth_roots[OF birth[unfolded e]])
  have mono: "weighted_semantic_interval_targets (fmupd key raw Me)\<subseteq>weighted_semantic_interval_targets U"
    using fc_target_mono[OF ext, where R="{}"] by (simp add: fc_target_def)
  show ?thesis using roots mono by blast
qed

lemma lpp_record_probe:
  assumes hist: "fc_history M0 hist (HashMap s)" and member: "e\<in>set hist"
  shows "wp (pair_probe key) (\<lambda>out. case out of None \<Rightarrow> 0 | Some(en,t) \<Rightarrow>
    if \<not>fc_bad_record {} en \<and> \<not>hash_map_output_collision (channel_for_hash_map (HashMap t))
    then lpp_record_score rT rC n j e (HashMap t) else 0) s
    \<le>lpp_record_score rT rC n j e (HashMap s)"
proof (cases "as_birth rT rC j e")
  case None
  show ?thesis
    by (rule wp_le_const_on_support)
      (use None in \<open>auto simp: lpp_record_score_def split: option.splits prod.splits\<close>)
next
  case (Some f)
  obtain S rt ffs cfs v k where f: "f=AP_Family S rt ffs cfs v k"
    by (cases f) auto
  have birth: "as_birth rT rC j e=Some (AP_Family S rt ffs cfs v k)" using Some f by simp
  have mass: "lpw_mass S\<le>ro_mca_weighted_semantic_base rT rC" by (rule lpp_birth_mass[OF birth])
  have roots: "causal_route_roots rt ffs cfs\<subseteq>weighted_semantic_interval_targets (HashMap s)"
    by (rule lpp_birth_roots_in_history[OF hist member birth])
  show ?thesis unfolding lpp_record_score_def Some f option.case lpl_family_score.simps
    by (rule lpd_stopped_probe[OF mass roots])
qed

lemma lpp_total_probe:
  assumes hist: "fc_history M0 hist (HashMap s)"
  shows "wp (pair_probe key) (\<lambda>out. case out of None \<Rightarrow> 0 | Some(en,t) \<Rightarrow>
    if \<not>fc_bad_record {} en \<and> \<not>hash_map_output_collision (channel_for_hash_map (HashMap t))
    then lpp_total rT rC n j hist (HashMap t) else 0) s
    \<le>lpp_total rT rC n j hist (HashMap s)"
  unfolding lpp_total_def
  by (rule wp_guarded_sum_list_le) (rule lpp_record_probe[OF hist], assumption)

end

context soundness
begin

definition lpp_live_total where
  "lpp_live_total rT rC n j M0 hist M =
    (if lpl_alive M0 hist M then lpp_total rT rC n j hist M else 0)"

lemma lpp_record_birth:
  assumes good: "\<not>fc_bad_record {} (M,key,raw)"
  shows "lpp_record_score rT rC n j (M,key,raw) (fmupd key raw M)
    \<le>(ro_mca_weighted_semantic_base rT rC)^n"
proof (cases "as_birth rT rC j (M,key,raw)")
  case None
  then show ?thesis by (simp add: lpp_record_score_def)
next
  case (Some f)
  have cap: "lpl_family_score rT rC n f (fmupd key raw M)\<le>(ro_mca_weighted_semantic_base rT rC)^n"
    by (rule lpl_canonical_birth_score[OF Some good])
  show ?thesis using cap by (simp add: lpp_record_score_def Some)
qed

lemma lpp_live_probe:
  "wp (pair_probe key) (\<lambda>out. case out of None \<Rightarrow> 0 | Some(e,t) \<Rightarrow>
      lpp_live_total rT rC n j M0 (hist@[e]) (HashMap t)) s
    \<le> lpp_live_total rT rC n j M0 hist (HashMap s)+(ro_mca_weighted_semantic_base rT rC)^n"
  unfolding lpp_live_total_def
  by (rule lpl_live_score_probe[where score="lpp_record_score rT rC n j"])
    (simp, rule lpp_total_probe, assumption, rule lpp_record_birth, assumption)

lemma lpp_potential:
  "lp_potential (\<lambda>fuel hist M. lpp_live_total rT rC n j M0 hist M+
    Nat.of_nat fuel * ennreal ((ro_mca_weighted_semantic_base rT rC)^n))"
  by (rule lp_additive_potential) (rule lpp_live_probe)

lemma lpp_logged_total:
  assumes logged: "lp_rule q m L"
  shows "wp L (\<lambda>out. case out of None \<Rightarrow> 0 | Some((x,es),t) \<Rightarrow>
    lpp_live_total rT rC n j (HashMap s) es (HashMap t)) s
    \<le>Nat.of_nat q * ennreal ((ro_mca_weighted_semantic_base rT rC)^n)"
  by (rule lp_rule_score_bound[OF logged lpp_potential])
    (simp add: lpp_live_total_def)

end

context soundness
begin

fun lpp_family_accept where
  "lpp_family_accept n (AP_Family S rt ffs cfs v j) M =
    lpw_accept S (lpa_route rt ffs cfs M) (lpa_samples M) n j v"

lemma lpp_family_accept_score:
  "lpp_family_accept n f M \<Longrightarrow> lpl_family_score rT rC n f M=1"
  by (cases f) (auto simp: lpd_score_def intro: lpw_accept_score)

lemma lpp_member_score:
  assumes member: "e\<in>set hist" and birth: "as_birth rT rC j e=Some f"
    and acc: "lpp_family_accept n f M"
  shows "1\<le>lpp_total rT rC n j hist M"
proof -
  have "lpp_record_score rT rC n j e M\<le>lpp_total rT rC n j hist M"
    unfolding lpp_total_def by (rule member_le_sum_list) (use member in auto)
  then show ?thesis using lpp_family_accept_score[OF acc]
    by (simp add: lpp_record_score_def birth)
qed

definition lpp_selected_event where
  "lpp_selected_event rT rC n j out \<longleftrightarrow>
    (case out of None \<Rightarrow> False | Some((x,hist),t) \<Rightarrow>
      \<not>hash_map_output_collision (channel_for_hash_map (HashMap t)) \<and>
      (\<exists>e\<in>set hist. \<exists>f. as_birth rT rC j e=Some f \<and> lpp_family_accept n f (HashMap t)))"

end

context soundness
begin

lemma lps_header_indices_stable:
  assumes ext: "channel_for_hash_map M\<le>channel_for_hash_map U"
    and nt: "\<not>hash_map_new_output_hit (weighted_semantic_interval_targets M)
      (channel_for_hash_map M) (channel_for_hash_map U)"
    and header: "as_header M start data"
  shows "weighted_semantic_indices rT rC M data=weighted_semantic_indices rT rC U data"
proof -
  have active: "staged_trace_fri_roots data\<noteq>[]" using header unfolding as_header_def by blast
  have tables: "conceptual_table (channel_for_hash_map M) rt (scale*clength)=
      conceptual_table (channel_for_hash_map U) rt (scale*clength)"
    if rt: "rt\<in>set(weighted_semantic_header data)" for rt
  proof -
    have no: "\<not>hash_map_new_output_hit (merkle_prefix_path_targets {rt} (channel_for_hash_map M))
        (channel_for_hash_map M) (channel_for_hash_map U)"
      by (rule as_header_no_merkle_target_hit[OF nt header]) (use rt in auto)
    show ?thesis using conceptual_table_prefix_stable_if_no_target[OF ext no] by simp
  qed
  show ?thesis by (rule weighted_semantic_map_cong[OF active tables])
qed

lemma lps_header_ready:
  "as_header M start data \<Longrightarrow>
    weighted_semantic_ready rT rC M start (weighted_semantic_indices rT rC M data)"
  unfolding as_header_def weighted_semantic_ready_def by blast

lemma lps_descendant_hit_frozen:
  assumes ext: "channel_for_hash_map M\<le>channel_for_hash_map U"
    and clean: "\<not>hash_map_output_collision (channel_for_hash_map U)"
    and initial: "PState adversary_initial_state\<notin>hash_map_output_values (channel_for_hash_map U)"
    and nt: "\<not>hash_map_new_output_hit (weighted_semantic_interval_targets M)
      (channel_for_hash_map M) (channel_for_hash_map U)"
    and header: "as_header M start data"
    and route: "ro_absorb_lookup_chain (channel_for_hash_map U) start xs v"
    and hit: "weighted_semantic_hit rT rC U v raw"
  shows "weighted_semantic_hit rT rC M start raw"
proof -
  obtain rest where shape: "weighted_semantic_header_shape data"
    and active: "staged_trace_fri_roots data\<noteq>[]"
    and oldchain: "ro_absorb_lookup_chain (channel_for_hash_map M) (PState adversary_initial_state)
      (weighted_semantic_header data@rest) start"
    using header unfolding as_header_def by blast
  have chain: "ro_absorb_lookup_chain (channel_for_hash_map U) (PState adversary_initial_state)
      (weighted_semantic_header data@(rest@xs)) v"
    using ro_absorb_lookup_chain_append[OF ro_absorb_lookup_chain_mono[OF oldchain ext] route] by simp
  have ready: "weighted_semantic_ready rT rC U v (weighted_semantic_indices rT rC U data)"
    unfolding weighted_semantic_ready_def using shape active chain by blast
  obtain I where ready': "weighted_semantic_ready rT rC U v I"
    and raw: "raw\<in>query_index_raw_preimage I"
    using hit unfolding weighted_semantic_hit_def by blast
  have eq: "I=weighted_semantic_indices rT rC U data"
    by (rule weighted_semantic_ready_unique[OF clean initial ready' ready])
  have oldready: "weighted_semantic_ready rT rC M start (weighted_semantic_indices rT rC M data)"
    by (rule lps_header_ready[OF header])
  have eq': "weighted_semantic_indices rT rC M data=weighted_semantic_indices rT rC U data"
    by (rule lps_header_indices_stable[OF ext nt header])
  show ?thesis unfolding weighted_semantic_hit_def
    apply (rule exI[of _ "weighted_semantic_indices rT rC M data"], intro conjI)
     apply (rule oldready)
    using raw by (simp only: eq eq')
qed

fun lps_semantic_path where
  "lps_semantic_path rT rC rt ffs cfs U 0 i v=True"
| "lps_semantic_path rT rC rt ffs cfs U (Suc n) i v =
    (\<exists>raw. lpa_samples U (i,v)=Some raw \<and> weighted_semantic_hit rT rC U v raw \<and>
      (n=0 \<or> (\<exists>w. lpa_route rt ffs cfs U (i,v) raw=Some w \<and>
        lps_semantic_path rT rC rt ffs cfs U n (Suc i) w)))"

lemma lps_path_freeze:
  assumes ext: "channel_for_hash_map M\<le>channel_for_hash_map U"
    and clean: "\<not>hash_map_output_collision (channel_for_hash_map U)"
    and initial: "PState adversary_initial_state\<notin>hash_map_output_values (channel_for_hash_map U)"
    and nt: "\<not>hash_map_new_output_hit (weighted_semantic_interval_targets M)
      (channel_for_hash_map M) (channel_for_hash_map U)"
    and header: "as_header M start data"
    and route: "ro_absorb_lookup_chain (channel_for_hash_map U) start xs v"
    and path: "lps_semantic_path rT rC rt ffs cfs U n i v"
  shows "lpw_accept {raw. weighted_semantic_hit rT rC M start raw}
    (lpa_route rt ffs cfs U) (lpa_samples U) n i v"
  using route path
proof (induction n arbitrary: xs v i)
  case 0 then show ?case by simp
next
  case (Suc n)
  obtain raw where sample: "lpa_samples U (i,v)=Some raw"
    and hit: "weighted_semantic_hit rT rC U v raw"
    and tail: "n=0 \<or> (\<exists>w. lpa_route rt ffs cfs U (i,v) raw=Some w \<and>
      lps_semantic_path rT rC rt ffs cfs U n (Suc i) w)"
    using Suc.prems by auto
  have frozen: "weighted_semantic_hit rT rC M start raw"
    by (rule lps_descendant_hit_frozen[OF ext clean initial nt header Suc.prems(1) hit])
  have rest: "n=0 \<or> (\<exists>w. lpa_route rt ffs cfs U (i,v) raw=Some w \<and>
    lpw_accept {raw. weighted_semantic_hit rT rC M start raw}
      (lpa_route rt ffs cfs U) (lpa_samples U) n (Suc i) w)"
  proof (cases "n=0")
    case True then show ?thesis by simp
  next
    case False
    obtain w where edge: "lpa_route rt ffs cfs U (i,v) raw=Some w"
      and path': "lps_semantic_path rT rC rt ffs cfs U n (Suc i) w"
      using tail False by blast
    obtain ys where chain: "ro_absorb_lookup_chain (channel_for_hash_map U) v ys w"
      using lpa_route_chain[OF edge] by auto
    have total: "ro_absorb_lookup_chain (channel_for_hash_map U) start (xs@ys) w"
      by (rule ro_absorb_lookup_chain_append[OF Suc.prems(1) chain])
    have acc: "lpw_accept {raw. weighted_semantic_hit rT rC M start raw}
      (lpa_route rt ffs cfs U) (lpa_samples U) n (Suc i) w"
      by (rule Suc.IH[OF total path'])
    show ?thesis using edge acc by blast
  qed
  show ?case using sample frozen rest by auto
qed

end

context soundness
begin

definition lpu_event where
  "lpu_event rT rC n j out \<longleftrightarrow>
    (case out of None \<Rightarrow> False | Some(x,t) \<Rightarrow>
      \<not>hash_map_output_collision (channel_for_hash_map (HashMap t)) \<and>
      PState adversary_initial_state\<notin>hash_map_output_values (channel_for_hash_map (HashMap t)) \<and>
      (\<exists>start data rt ffs cfs.
        as_header (HashMap t) start data \<and> rt=staged_trace_root data \<and>
        map snd ffs=staged_trace_fri_roots data \<and>
        map snd cfs=staged_composition_fri_roots data \<and>
        lps_semantic_path rT rC rt ffs cfs (HashMap t) n j start))"

lemma lpu_history_selected:
  assumes hist: "fc_history fmempty es (HashMap t)"
    and nob: "fc_no_bad {} es"
    and event: "lpu_event rT rC n j (Some(x,t))"
  shows "lpp_selected_event rT rC n j (Some((x,es),t))"
proof -
  let ?U="HashMap t"
  obtain start data rt ffs cfs where
    clean: "\<not>hash_map_output_collision (channel_for_hash_map ?U)"
    and initial: "PState adversary_initial_state\<notin>hash_map_output_values (channel_for_hash_map ?U)"
    and header: "as_header ?U start data"
    and rt: "rt=staged_trace_root data"
    and ff: "map snd ffs=staged_trace_fri_roots data"
    and cf: "map snd cfs=staged_composition_fri_roots data"
    and path: "lps_semantic_path rT rC rt ffs cfs ?U n j start"
    using event unfolding lpu_event_def by auto
  obtain pre M pred msg post where split: "es=pre@(M,TranscriptAbsorb pred msg,start)#post"
    and oldheader: "as_header (fmupd (TranscriptAbsorb pred msg) start M) start data"
    and born: "as_birth rT rC j (M,TranscriptAbsorb pred msg,start)=
      Some(as_family rT rC (fmupd (TranscriptAbsorb pred msg) start M) start j)"
    by (rule vc_birth_witness[OF hist nob clean initial header]) blast
  let ?V="fmupd (TranscriptAbsorb pred msg) start M"
  let ?D="as_data ?V start"
  let ?S="{raw. weighted_semantic_hit rT rC ?V start raw}"
  let ?F="map (\<lambda>r.((0::'f),r)) (staged_trace_fri_roots ?D)"
  let ?G="map (\<lambda>r.((0::'f),r)) (staged_composition_fri_roots ?D)"
  have suffix: "fc_history ?V post ?U"
    using hist by (auto simp: split fc_history_append)
  have ext: "channel_for_hash_map ?V\<le>channel_for_hash_map ?U"
    by (rule fc_history_extension[OF suffix])
  have nobp: "fc_no_bad {} post" using nob by (auto simp: split fc_no_bad_def)
  have nt: "\<not>hash_map_new_output_hit (weighted_semantic_interval_targets ?V)
    (channel_for_hash_map ?V) (channel_for_hash_map ?U)"
    using fc_history_no_target_hit[OF suffix nobp] by (simp add: fc_target_def)
  have frozen: "lpw_accept ?S (lpa_route rt ffs cfs ?U) (lpa_samples ?U) n j start"
    by (rule lps_path_freeze[OF ext clean initial nt oldheader, where xs="[]"]) (simp, rule path)
  note base=as_clean_prefix[OF ext clean initial]
  note fields=as_canonical_root_fields[OF base oldheader]
  have rt': "rt=staged_trace_root ?D" using rt fields(1) by simp
  have roots: "map snd ffs=map snd ?F" "map snd cfs=map snd ?G"
    using ff cf fields by (simp_all add: comp_def)
  have routes: "lpa_route rt ffs cfs ?U=lpa_route rt ?F ?G ?U"
    by (rule lps_routes_roots_cong[OF roots])
  have acc: "lpp_family_accept n (as_family rT rC ?V start j) ?U"
    using frozen[unfolded routes] unfolding as_family_def lpp_family_accept.simps
    by (simp only: rt')
  have member: "(M,TranscriptAbsorb pred msg,start)\<in>set es" by (simp add: split)
  show ?thesis unfolding lpp_selected_event_def
    apply (simp only: option.simps prod.case)
    apply (intro conjI clean)
    apply (rule bexI[of _ "(M,TranscriptAbsorb pred msg,start)"])
     apply (rule exI[of _ "as_family rT rC ?V start j"])
    using born acc member by simp_all
qed

end

end
