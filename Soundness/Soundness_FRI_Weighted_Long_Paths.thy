(*  Title:      Soundness_FRI_Weighted_Long_Paths.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_Weighted_Long_Paths
  imports
  "Evidence_Probability.Finite_Path_Scores"
  "Stark.Soundness_FRI_Weighted_Adaptive_Families"
begin

setup \<open>Native_Probability_Visibility.restore\<close>

context soundness
begin

definition lpa_route where
  "lpa_route rt ffs cfs M key raw =
    (let F = pair_route_fiber UNIV rt ffs cfs (snd key) (channel_for_hash_map M)
     in if \<exists>w. raw\<in>F w then Some (SOME w. raw\<in>F w) else None)"

lemma lpa_route_someD:
  assumes "lpa_route rt ffs cfs M key raw=Some w"
  shows "raw\<in>pair_route_fiber UNIV rt ffs cfs (snd key) (channel_for_hash_map M) w"
proof -
  let ?P = "\<lambda>w. raw\<in>pair_route_fiber UNIV rt ffs cfs (snd key) (channel_for_hash_map M) w"
  have ex: "\<exists>w. ?P w" and eq: "(SOME w. ?P w)=w"
    using assms by (auto simp: lpa_route_def Let_def split: if_splits)
  have "?P (SOME w. ?P w)" by (rule someI_ex[OF ex])
  then show ?thesis by (simp only: eq)
qed

lemma lpa_route_someI:
  assumes clean: "\<not>hash_map_output_collision (channel_for_hash_map M)"
    and hit: "raw\<in>pair_route_fiber UNIV rt ffs cfs (snd key) (channel_for_hash_map M) w"
  shows "lpa_route rt ffs cfs M key raw=Some w"
proof -
  let ?P = "\<lambda>v. raw\<in>pair_route_fiber UNIV rt ffs cfs (snd key) (channel_for_hash_map M) v"
  have unique: "\<And>v. ?P v \<Longrightarrow> v=w"
  proof -
    fix v
    assume "?P v"
    then show "v=w"
      using pair_route_fibers_disjoint[OF clean, of v w UNIV rt ffs cfs "snd key"] hit
      by blast
  qed
  have choice: "(SOME v. ?P v)=w" by (rule some_equality) (rule hit, erule unique)
  have ex: "\<exists>v. ?P v" using hit by blast
  show ?thesis by (simp only: lpa_route_def Let_def ex if_True choice)
qed

lemma lpa_route_query_update:
  "lpa_route rt ffs cfs (fmupd (QueryIndexChallenge j v) raw M) =
   lpa_route rt ffs cfs M"
  by (rule ext)+ (simp add: lpa_route_def Let_def causal_route_query_update)

lemma lps_routes_roots_cong:
  assumes roots: "map snd ffs=map snd ffs'" "map snd cfs=map snd cfs'"
  shows "lpa_route rt ffs cfs M=lpa_route rt ffs' cfs' M"
proof -
  have eq: "pair_route_fiber UNIV rt ffs cfs v (channel_for_hash_map M)=
      pair_route_fiber UNIV rt ffs' cfs' v (channel_for_hash_map M)" for v
    by (rule ext, rule ea_route_roots_cong[OF roots])
  show ?thesis unfolding lpa_route_def by (simp only: eq)
qed

lemma lpa_route_chain:
  assumes route: "lpa_route rt ffs cfs M (j,v) raw=Some w"
  shows "\<exists>xs. ro_absorb_lookup_chain (channel_for_hash_map M) v xs w"
  using lpa_route_someD[OF route] by (auto simp: pair_route_fiber_def)

lemma lpa_clean_prefix:
  assumes ext: "channel_for_hash_map M\<le>channel_for_hash_map U"
    and clean: "\<not>hash_map_output_collision (channel_for_hash_map U)"
  shows "\<not>hash_map_output_collision (channel_for_hash_map M)"
  using clean hash_map_output_collision_mono[OF _ ext] by blast

lemma lpa_route_keep:
  assumes ext: "channel_for_hash_map M\<le>channel_for_hash_map U"
    and clean: "\<not>hash_map_output_collision (channel_for_hash_map U)"
    and old: "lpa_route rt ffs cfs M key raw=Some w"
  shows "lpa_route rt ffs cfs U key raw=Some w"
proof (rule lpa_route_someI[OF clean])
  show "raw\<in>pair_route_fiber UNIV rt ffs cfs (snd key) (channel_for_hash_map U) w"
    using lpa_route_someD[OF old] causal_route_mono[OF ext] by blast
qed

lemma lpa_added_route_endpoint:
  assumes fresh: "fmlookup M key=None"
    and clean: "\<not>hash_map_output_collision (channel_for_hash_map (fmupd key z M))"
    and roots: "causal_route_roots rt ffs cfs\<subseteq>weighted_semantic_interval_targets M"
    and nohit: "z\<notin>weighted_semantic_interval_targets M"
    and old: "lpa_route rt ffs cfs M parent raw=None"
    and added: "lpa_route rt ffs cfs (fmupd key z M) parent raw=Some w"
  shows "w=z"
proof (rule ccontr)
  assume neq: "w\<noteq>z"
  let ?U = "fmupd key z M"
  have ext: "channel_for_hash_map M\<le>channel_for_hash_map ?U"
    using fresh unfolding channel_for_hash_map_def less_eq_hash_ext_def less_eq_fmap_def by auto
  have nt: "\<not>hash_map_new_output_hit (causal_route_targets rt ffs cfs M w)
      (channel_for_hash_map M) (channel_for_hash_map ?U)"
    using nohit roots neq
    unfolding hash_map_new_output_hit_def channel_for_hash_map_def causal_route_targets_def
    by auto
  have fibers: "pair_route_fiber UNIV rt ffs cfs (snd parent) (channel_for_hash_map ?U) w =
     pair_route_fiber UNIV rt ffs cfs (snd parent) (channel_for_hash_map M) w"
    by (rule causal_route_interval_pullback[OF ext nt])
  have hit: "raw\<in>pair_route_fiber UNIV rt ffs cfs (snd parent) (channel_for_hash_map M) w"
    using lpa_route_someD[OF added] by (simp only: fibers)
  have before: "\<not>hash_map_output_collision (channel_for_hash_map M)"
    by (rule lpa_clean_prefix[OF ext clean])
  have "lpa_route rt ffs cfs M parent raw=Some w"
    by (rule lpa_route_someI[OF before hit])
  then show False using old by simp
qed

definition lpa_samples where
  "lpa_samples M key = fmlookup M (QueryIndexChallenge (fst key) (snd key))"

definition lpa_reachable where
  "lpa_reachable M start = {w. \<exists>xs. ro_absorb_lookup_chain (channel_for_hash_map M) start xs w}"

lemma lpa_reachable_self [simp]: "v\<in>lpa_reachable M v"
  unfolding lpa_reachable_def by (rule CollectI, rule exI[of _ "[]"]) simp

lemma lpa_reachable_step:
  assumes v: "v\<in>lpa_reachable M start"
    and edge: "lpa_route rt ffs cfs M (j,v) raw=Some w"
  shows "w\<in>lpa_reachable M start"
proof -
  obtain xs where xs: "ro_absorb_lookup_chain (channel_for_hash_map M) start xs v"
    using v by (auto simp: lpa_reachable_def)
  obtain ys where ys: "ro_absorb_lookup_chain (channel_for_hash_map M) v ys w"
    using lpa_route_chain[OF edge] by blast
  have "ro_absorb_lookup_chain (channel_for_hash_map M) start (xs@ys) w"
    by (rule ro_absorb_lookup_chain_append[OF xs ys])
  then show ?thesis unfolding lpa_reachable_def by blast
qed

lemma lpa_new_region_unqueried:
  assumes fresh: "fmlookup M key=None"
    and nonquery: "\<And>j v. key\<noteq>QueryIndexChallenge j v"
    and nohit: "z\<notin>weighted_semantic_interval_targets M"
    and reachable: "w\<in>lpa_reachable (fmupd key z M) z"
  shows "lpa_samples (fmupd key z M) (j,w)=None"
proof -
  let ?U = "fmupd key z M"
  have ext: "channel_for_hash_map M\<le>channel_for_hash_map ?U"
    using fresh unfolding channel_for_hash_map_def less_eq_hash_ext_def less_eq_fmap_def by auto
  have nt: "\<not>hash_map_new_output_hit (weighted_semantic_interval_targets M)
      (channel_for_hash_map M) (channel_for_hash_map ?U)"
    using nohit unfolding hash_map_new_output_hit_def channel_for_hash_map_def by auto
  obtain xs where chain: "ro_absorb_lookup_chain (channel_for_hash_map ?U) z xs w"
    using reachable by (auto simp: lpa_reachable_def)
  have old: "fmlookup M (QueryIndexChallenge j w)=None"
    by (rule ab_no_old_child_connection[OF ext nt nohit chain])
  show ?thesis using nonquery old by (auto simp: lpa_samples_def)
qed

lemma lpa_nonquery_score:
  assumes mass: "lpw_mass S\<le>p"
    and fresh: "fmlookup M key=None"
    and nonquery: "\<And>j v. key\<noteq>QueryIndexChallenge j v"
    and nohit: "z\<notin>weighted_semantic_interval_targets M"
    and roots: "causal_route_roots rt ffs cfs\<subseteq>weighted_semantic_interval_targets M"
    and clean: "\<not>hash_map_output_collision (channel_for_hash_map (fmupd key z M))"
  shows "lpw_score S p (lpa_route rt ffs cfs (fmupd key z M))
      (lpa_samples (fmupd key z M)) n i v \<le>
    lpw_score S p (lpa_route rt ffs cfs M) (lpa_samples M) n i v"
proof -
  let ?U = "fmupd key z M"
  let ?V = "lpa_reachable ?U z"
  have samples: "lpa_samples ?U=lpa_samples M"
    by (rule ext) (use nonquery in \<open>auto simp: lpa_samples_def\<close>)
  have ext: "channel_for_hash_map M\<le>channel_for_hash_map ?U"
    using fresh unfolding channel_for_hash_map_def less_eq_hash_ext_def less_eq_fmap_def by auto
  have keep: "\<And>parent x w. lpa_route rt ffs cfs M parent x=Some w \<Longrightarrow>
      lpa_route rt ffs cfs ?U parent x=Some w"
    by (rule lpa_route_keep[OF ext clean])
  have added: "\<And>parent x w. lpa_route rt ffs cfs M parent x=None \<Longrightarrow>
      lpa_route rt ffs cfs ?U parent x=Some w \<Longrightarrow> w\<in>?V"
    using lpa_added_route_endpoint[OF fresh clean roots nohit] by force
  have empty: "\<And>j w. w\<in>?V \<Longrightarrow> lpa_samples ?U (j,w)=None"
    by (rule lpa_new_region_unqueried[OF fresh nonquery nohit])
  have "lpw_score S p (lpa_route rt ffs cfs ?U) (lpa_samples ?U) n i v \<le>
      lpw_score S p (lpa_route rt ffs cfs M) (lpa_samples ?U) n i v"
    by (rule lpw_score_new_routes[where V="?V"])
       (use mass keep added empty lpa_reachable_step in auto)
  then show ?thesis by (simp only: samples)
qed

end

context soundness
begin

lemma lpd_samples_query_update:
  "lpa_samples (fmupd (QueryIndexChallenge j v) raw M) =
    (lpa_samples M)((j,v):=Some raw)"
  by (rule ext) (auto simp: lpa_samples_def)

definition lpd_score where
  "lpd_score S p rt ffs cfs n i v M =
    lpw_score S p (lpa_route rt ffs cfs M) (lpa_samples M) n i v"

lemma lpd_query_fresh_average:
  assumes fresh: "fmlookup M (QueryIndexChallenge j w)=None"
  shows "lpw_mean (\<lambda>raw. lpd_score S p rt ffs cfs n i v
       (fmupd (QueryIndexChallenge j w) raw M)) =
    lpd_score S p rt ffs cfs n i v M"
  unfolding lpd_score_def lpa_route_query_update lpd_samples_query_update
  by (rule lpw_score_fresh_average) (use fresh in \<open>simp add: lpa_samples_def\<close>)

lemma lpd_probe_state:
  assumes out: "Some(e,t)\<in>set_pmf ((pair_probe key) s)"
  obtains raw where "e=(HashMap s,key,raw)"
    "HashMap t=fmupd key raw (HashMap s)"
    "fmlookup (HashMap s) key=None \<or> fmlookup (HashMap s) key=Some raw"
proof -
  obtain raw where e: "e=(HashMap s,key,raw)"
    and t: "t=s\<lparr>HashMap:=fmupd key raw (HashMap s)\<rparr>"
    and hash: "Some(raw,t)\<in>set_pmf ((hash key) s)"
    by (rule pair_probe_outcome[OF out])
  have "fmlookup (HashMap s) key=None \<or>
      fmlookup (HashMap s) key=fmlookup (HashMap t) key"
    using hash_outcome(1)[OF hash]
    unfolding less_eq_hash_ext_def less_eq_fmap_def by blast
  then show ?thesis using e t that by simp
qed

lemma lpd_guarded_probe_bound:
  fixes averaged :: bool
  assumes average: "fmlookup (HashMap s) key=None \<Longrightarrow> averaged \<Longrightarrow>
      lpw_mean (\<lambda>raw. F(fmupd key raw (HashMap s)))\<le>F(HashMap s)"
    and update: "\<And>raw t. fmlookup (HashMap s) key=None \<Longrightarrow> \<not>averaged \<Longrightarrow>
      guard (HashMap s,key,raw) t \<Longrightarrow> HashMap t=fmupd key raw (HashMap s) \<Longrightarrow>
      F(HashMap t)\<le>F(HashMap s)"
  shows "wp (pair_probe key)
    (\<lambda>out. case out of None \<Rightarrow> 0 | Some(e,t) \<Rightarrow>
      if guard e t then F(HashMap t) else 0) s\<le>F(HashMap s)"
  unfolding wp_def spmf_success_expectation split_def
proof (rule spmf_guarded_cached_potential[where averaged=averaged
    and response_of="\<lambda>out. ep_raw (fst out)" and cache="\<lambda>out. HashMap (snd out)"
    and response="\<lambda>_. spmf_of_set UNIV" and key=key and M="HashMap s"])
  show "map_spmf (\<lambda>out. (ep_raw (fst out), HashMap (snd out))) (pair_probe key s) =
      cached_oracle (\<lambda>_. spmf_of_set UNIV) (HashMap s) key"
    using pair_probe_cache_projection[of key s]
    by (simp only: ep_raw_def split_def)
next
  assume fresh: "fmlookup (HashMap s) key=None" and active: averaged
  show "nn_integral (measure_spmf (spmf_of_set UNIV))
      (\<lambda>raw. F (fmupd key raw (HashMap s))) \<le> F (HashMap s)"
    using average[OF fresh active] by (simp add: lpw_mean_def nn_integral_spmf_of_set nn_integral_pmf_of_set)
next
  fix out
  assume mem: "out \<in> set_spmf (pair_probe key s)"
    and fresh: "fmlookup (HashMap s) key=None" and inactive: "\<not>averaged"
    and good: "guard (fst out) (snd out)"
  obtain e t where out: "out=(e,t)" by (cases out) auto
  have support: "Some(e,t)\<in>set_pmf (pair_probe key s)" using mem by (simp add: out in_set_spmf)
  obtain raw where e: "e=(HashMap s,key,raw)"
    and maps: "HashMap t=fmupd key raw (HashMap s)"
    by (rule lpd_probe_state[OF support])
  have "F (HashMap t) \<le> F (HashMap s)"
    by (rule update[OF fresh inactive _ maps]) (use good in \<open>simp add: out e\<close>)
  then show "F (HashMap (snd out)) \<le> F (HashMap s)" by (simp add: out)
qed

lemma lpd_stopped_probe:
  assumes mass: "lpw_mass S\<le>p"
    and roots: "causal_route_roots rt ffs cfs\<subseteq>weighted_semantic_interval_targets (HashMap s)"
  shows "wp (pair_probe key)
    (\<lambda>out. case out of None \<Rightarrow> 0 | Some(e,t) \<Rightarrow>
      if \<not>fc_bad_record {} e \<and> \<not>hash_map_output_collision (channel_for_hash_map (HashMap t))
      then lpd_score S p rt ffs cfs n i v (HashMap t) else 0) s \<le>
    lpd_score S p rt ffs cfs n i v (HashMap s)"
proof (rule lpd_guarded_probe_bound[where averaged="\<exists>j w. key=QueryIndexChallenge j w"])
  assume fresh: "fmlookup (HashMap s) key=None"
    and query: "\<exists>j w. key=QueryIndexChallenge j w"
  obtain j w where key: "key=QueryIndexChallenge j w" using query by blast
  show "lpw_mean (\<lambda>raw. lpd_score S p rt ffs cfs n i v (fmupd key raw (HashMap s)))\<le>
      lpd_score S p rt ffs cfs n i v (HashMap s)"
    using lpd_query_fresh_average[OF fresh[unfolded key]] by (simp add: key)
next
  fix raw t
  assume fresh: "fmlookup (HashMap s) key=None"
    and nonquery: "\<not>(\<exists>j w. key=QueryIndexChallenge j w)"
    and good: "\<not>fc_bad_record {} (HashMap s,key,raw) \<and>
      \<not>hash_map_output_collision (channel_for_hash_map (HashMap t))"
    and maps: "HashMap t=fmupd key raw (HashMap s)"
  have nohit: "raw\<notin>weighted_semantic_interval_targets (HashMap s)"
    using good fresh by (simp add: fc_bad_record_def fc_target_def)
  have clean: "\<not>hash_map_output_collision (channel_for_hash_map (fmupd key raw (HashMap s)))"
    using good maps by simp
  show "lpd_score S p rt ffs cfs n i v (HashMap t)\<le>lpd_score S p rt ffs cfs n i v (HashMap s)"
    unfolding maps lpd_score_def
    by (rule lpa_nonquery_score[OF mass fresh _ nohit roots clean]) (use nonquery in blast)
qed

end

context soundness
begin

definition lpl_alive where
  "lpl_alive M0 hist M \<longleftrightarrow> fc_history M0 hist M \<and> fc_no_bad {} hist \<and>
    \<not>hash_map_output_collision (channel_for_hash_map M)"

lemma lpl_alive_previous:
  assumes post: "lpl_alive M0 (hist@[(M,key,raw)]) (fmupd key raw M)"
  shows "lpl_alive M0 hist M"
proof -
  have hist: "fc_history M0 hist M"
    and tail: "fc_history M [(M,key,raw)] (fmupd key raw M)"
    and nb: "fc_no_bad {} hist"
    and clean: "\<not>hash_map_output_collision (channel_for_hash_map (fmupd key raw M))"
    using post by (auto simp: lpl_alive_def fc_history_append fc_no_bad_def)
  have ext: "channel_for_hash_map M\<le>channel_for_hash_map (fmupd key raw M)"
    by (rule fc_history_extension[OF tail])
  have "\<not>hash_map_output_collision (channel_for_hash_map M)"
    by (rule lpa_clean_prefix[OF ext clean])
  then show ?thesis using hist nb by (simp add: lpl_alive_def)
qed

lemma lpl_live_score_probe:
  fixes total score
    and p :: ennreal
  assumes append: "\<And>hist e M. total (hist@[e]) M=total hist M+score e M"
    and old_score: "\<And>hist key s. fc_history M0 hist (HashMap s) \<Longrightarrow>
      wp (pair_probe key) (\<lambda>out. case out of None \<Rightarrow> 0 | Some(e,t) \<Rightarrow>
        if \<not>fc_bad_record {} e \<and> \<not>hash_map_output_collision (channel_for_hash_map (HashMap t))
        then total hist (HashMap t) else 0) s \<le>total hist (HashMap s)"
    and birth: "\<And>M key raw. \<not>fc_bad_record {} (M,key,raw) \<Longrightarrow>
      score (M,key,raw) (fmupd key raw M)\<le>p"
  shows "wp (pair_probe key) (\<lambda>out. case out of None \<Rightarrow> 0 | Some(e,t) \<Rightarrow>
      if lpl_alive M0 (hist@[e]) (HashMap t) then total (hist@[e]) (HashMap t) else 0) s
    \<le>(if lpl_alive M0 hist (HashMap s) then total hist (HashMap s) else 0)+p"
  unfolding wp_def spmf_success_expectation split_def
proof (rule spmf_guarded_score_birth[where total="\<lambda>hist t. total hist (HashMap t)"
    and score="\<lambda>e t. score e (HashMap t)"
    and alive="\<lambda>hist t. lpl_alive M0 hist (HashMap t)"
    and guard="\<lambda>e t. \<not>fc_bad_record {} e \<and>
      \<not>hash_map_output_collision (channel_for_hash_map (HashMap t))", unfolded split_def])
  show "\<And>e t. total (hist@[e]) (HashMap t) =
      total hist (HashMap t) + score e (HashMap t)" by (rule append)
next
  fix e t
  assume mem: "(e,t)\<in>set_spmf (pair_probe key s)"
    and alive: "lpl_alive M0 (hist@[e]) (HashMap t)"
  obtain raw where e: "e=(HashMap s,key,raw)"
    and maps: "HashMap t=fmupd key raw (HashMap s)"
    by (rule lpd_probe_state) (use mem in \<open>simp add: in_set_spmf\<close>)
  show "lpl_alive M0 hist (HashMap s)"
    by (rule lpl_alive_previous[where key=key and raw=raw]) (use alive in \<open>simp add: e maps\<close>)
next
  fix e t
  assume "(e,t)\<in>set_spmf (pair_probe key s)" "lpl_alive M0 (hist@[e]) (HashMap t)"
  then show "\<not>fc_bad_record {} e \<and> \<not>hash_map_output_collision (channel_for_hash_map (HashMap t))"
    by (auto simp: lpl_alive_def fc_no_bad_def)
next
  assume alive: "lpl_alive M0 hist (HashMap s)"
  have hist: "fc_history M0 hist (HashMap s)" using alive by (simp add: lpl_alive_def)
  show "nn_integral (measure_spmf (pair_probe key s))
      (\<lambda>out. if \<not>fc_bad_record {} (fst out) \<and>
         \<not>hash_map_output_collision (channel_for_hash_map (HashMap (snd out)))
       then total hist (HashMap (snd out)) else 0) \<le> total hist (HashMap s)"
    using old_score[of hist s key, OF hist]
    by (simp only: wp_def spmf_success_expectation split_def)
next
  fix e t
  assume mem: "(e,t)\<in>set_spmf (pair_probe key s)"
    and good: "\<not>fc_bad_record {} e \<and> \<not>hash_map_output_collision (channel_for_hash_map (HashMap t))"
  obtain raw where e: "e=(HashMap s,key,raw)"
    and maps: "HashMap t=fmupd key raw (HashMap s)"
    by (rule lpd_probe_state) (use mem in \<open>simp add: in_set_spmf\<close>)
  show "score e (HashMap t) \<le> p"
    using birth[of "HashMap s" key raw] good by (simp add: e maps)
qed

lemma lpl_score_at_birth:
  assumes mass: "lpw_mass S\<le>p"
    and fresh: "fmlookup M key=None"
    and nonquery: "\<And>j w. key\<noteq>QueryIndexChallenge j w"
    and nohit: "z\<notin>weighted_semantic_interval_targets M"
  shows "lpd_score S p rt ffs cfs n i z (fmupd key z M) \<le> p^n"
  unfolding lpd_score_def
  by (rule lpw_score_virgin_region[where V="lpa_reachable (fmupd key z M) z"])
     (use mass lpa_new_region_unqueried[OF fresh nonquery nohit] lpa_reachable_step in auto)

lemma lpl_mass_eq: "lpw_mass (S::'f set)=ennreal (ep_mass S)"
  unfolding ep_mass_def lpw_mass_card by (simp add: size_card)

fun lpl_family_score where
  "lpl_family_score rT rC n (AP_Family S rt ffs cfs start j) M =
    lpd_score S (ro_mca_weighted_semantic_base rT rC) rt ffs cfs n j start M"

lemma lpl_canonical_birth_score:
  assumes birth: "as_birth rT rC j (M,key,start)=Some f"
    and no_bad: "\<not>fc_bad_record {} (M,key,start)"
  shows "lpl_family_score rT rC n f (fmupd key start M) \<le> (ro_mca_weighted_semantic_base rT rC)^n"
proof -
  obtain pred msg where key: "key=TranscriptAbsorb pred msg"
    and fresh: "fmlookup M key=None"
    and fam: "f=as_family rT rC (fmupd key start M) start j"
    using birth unfolding as_birth_def
    by (auto simp: Let_def split: protocol_hash_input.splits if_splits)
  have nohit: "start\<notin>weighted_semantic_interval_targets M"
    using no_bad fresh by (simp add: fc_bad_record_def fc_target_def)
  have valid: "ap_valid rT rC (f,FC_Pre {} {})" by (rule as_birth_valid[OF birth])
  have mass: "lpw_mass {raw. weighted_semantic_hit rT rC (fmupd key start M) start raw}\<le>ro_mca_weighted_semantic_base rT rC"
    using valid by (simp add: fam as_family_def lpl_mass_eq)
  show ?thesis unfolding fam as_family_def lpl_family_score.simps
    apply (subst ennreal_power[symmetric])
     apply simp
    by (rule lpl_score_at_birth[OF mass fresh _ nohit]) (simp add: key)
qed

lemma lpl_canonical_birth_roots:
  assumes birth: "as_birth rT rC j (M,key,start)=Some (AP_Family S rt ffs cfs v k)"
  shows "causal_route_roots rt ffs cfs\<subseteq>weighted_semantic_interval_targets (fmupd key start M)"
proof -
  let ?U = "fmupd key start M"
  have header: "\<exists>data. as_header ?U start data"
    and family: "AP_Family S rt ffs cfs v k=as_family rT rC ?U start j"
    using birth unfolding as_birth_def
    by (auto simp: Let_def split: protocol_hash_input.splits if_splits)
  have "as_header ?U start (as_data ?U start)" by (rule as_data_header[OF header])
  then have roots: "causal_route_roots (staged_trace_root (as_data ?U start))
      (map (\<lambda>root. ((0::'f),root)) (staged_trace_fri_roots (as_data ?U start)))
      (map (\<lambda>root. ((0::'f),root)) (staged_composition_fri_roots (as_data ?U start)))
      \<subseteq>weighted_semantic_interval_targets ?U"
    by (rule as_header_roots_targets)
  show ?thesis using family roots by (auto simp: as_family_def)
qed

end

end
