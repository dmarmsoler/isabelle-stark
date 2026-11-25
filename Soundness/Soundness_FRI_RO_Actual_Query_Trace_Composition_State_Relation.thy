(*  Title:      Soundness_FRI_RO_Actual_Query_Trace_Composition_State_Relation.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_RO_Actual_Query_Trace_Composition_State_Relation
  imports
  "Stark.Soundness_FRI_First_Root_RO_State_Relation" "Stark.Soundness_FRI_RO_Actual_Query_Trace_Composition_Query_Bound"
  "Deterministic_Evidence.Certified_Challenge_Fibers"
begin

context soundness
begin

lemma ro_actual_query_composition_candidate_fresh_update:
  assumes fresh: "fmlookup M x = None"
    and roots:
      "set (staged_composition_fri_roots data) \<subseteq>
        transcript_absorb_message_values M"
    and no_target: "y \<notin> first_root_relation_drift_targets M x"
  shows
    "ro_actual_query_composition_candidate data
        (channel_for_hash_map (fmupd x y M)) =
     ro_actual_query_composition_candidate data (channel_for_hash_map M)"
  by (rule ro_actual_query_composition_candidate_cong_tables[OF refl refl])
    (rule conceptual_table_fresh_update[OF fresh _ no_target];
      use roots in auto)

lemma verifier_header_messages_prefix_eq_from_append_eq:
  assumes trace_len:
      "length trace_roots = ceil_log clength"
      "length trace_roots' = ceil_log clength"
    and alpha_len:
      "length as = length spec"
      "length as' = length spec"
    and composition_len:
      "length composition_roots = ceil_log (to_nat dg + 1)"
      "length composition_roots' = ceil_log (to_nat dg' + 1)"
    and full_eq:
      "verifier_header_messages fr trace_roots trace_final as dg
          composition_roots composition_final @ xs =
       verifier_header_messages fr' trace_roots' trace_final' as' dg'
          composition_roots' composition_final' @ ys"
  shows
    "verifier_header_messages fr trace_roots trace_final as dg
        composition_roots composition_final =
     verifier_header_messages fr' trace_roots' trace_final' as' dg'
        composition_roots' composition_final'"
proof -
  let ?k = "2 + ceil_log clength + length spec"
  have prefix_eq:
      "take (Suc ?k)
          (verifier_header_messages fr trace_roots trace_final as dg
            composition_roots composition_final @ xs) =
       take (Suc ?k)
          (verifier_header_messages fr' trace_roots' trace_final' as' dg'
            composition_roots' composition_final' @ ys)"
    using full_eq by simp
  have dg_eq: "dg = dg'"
    using prefix_eq trace_len alpha_len
    unfolding verifier_header_messages_def
    by simp
  have header_len:
      "length
        (verifier_header_messages fr trace_roots trace_final as dg
          composition_roots composition_final) =
       length
        (verifier_header_messages fr' trace_roots' trace_final' as' dg'
          composition_roots' composition_final')"
    using trace_len alpha_len composition_len dg_eq
    unfolding verifier_header_messages_def
    by simp
  have
      "take
        (length
          (verifier_header_messages fr trace_roots trace_final as dg
            composition_roots composition_final))
        (verifier_header_messages fr trace_roots trace_final as dg
            composition_roots composition_final @ xs) =
       take
        (length
          (verifier_header_messages fr trace_roots trace_final as dg
            composition_roots composition_final))
        (verifier_header_messages fr' trace_roots' trace_final' as' dg'
            composition_roots' composition_final' @ ys)"
    using full_eq by simp
  then show ?thesis
    using header_len by simp
qed

lemma verifier_header_messages_relevant_fields_eq:
  assumes trace_len:
      "length trace_roots = ceil_log clength"
      "length trace_roots' = ceil_log clength"
    and alpha_len:
      "length as = length spec"
      "length as' = length spec"
    and composition_len:
      "length composition_roots = ceil_log (to_nat dg + 1)"
      "length composition_roots' = ceil_log (to_nat dg' + 1)"
    and header_eq:
      "verifier_header_messages fr trace_roots trace_final as dg
          composition_roots composition_final =
       verifier_header_messages fr' trace_roots' trace_final' as' dg'
          composition_roots' composition_final'"
  shows
    "fr = fr' \<and> trace_roots = trace_roots' \<and>
     trace_final = trace_final' \<and> as = as' \<and> dg = dg' \<and>
     composition_roots = composition_roots' \<and>
     composition_final = composition_final'"
  using header_eq trace_len alpha_len composition_len
  unfolding verifier_header_messages_def
  by (auto simp: append_eq_append_conv_if)

text \<open>Header and query certificates share one coherence argument. Domain-separated
query updates leave transcript chains unchanged; clean-chain uniqueness fixes the
header fields. The independent keyed-certificate rule then applies the client’s
raw-fiber cap only to well-formed certificates.\<close>

lemma verifier_header_certificate_fiber_bound:
  fixes header_ok :: "'f \<Rightarrow> 'f list \<Rightarrow> 'f \<Rightarrow> 'f list \<Rightarrow> 'f \<Rightarrow> 'f list \<Rightarrow> 'f \<Rightarrow> bool"
  assumes certificates: "\<And>y. y \<in> F \<Longrightarrow>
    \<exists>fr trs tf as dg crs cf suffix final j.
      \<not> hash_map_output_collision (channel_for_hash_map (fmupd key y M)) \<and>
      PState adversary_initial_state \<notin> hash_map_output_values (channel_for_hash_map (fmupd key y M)) \<and>
      header_ok fr trs tf as dg crs cf \<and>
      length trs = ceil_log clength \<and> length as = length spec \<and>
      length crs = ceil_log (to_nat dg + 1) \<and>
      ro_absorb_lookup_chain (channel_for_hash_map (fmupd key y M))
        (PState adversary_initial_state)
        (verifier_header_messages fr trs tf as dg crs cf @ suffix) final \<and>
      j < rounds \<and> key = QueryIndexChallenge j final \<and>
      y \<in> B (fmupd key y M) fr trs tf as dg crs cf j"
    and query_update: "\<And>j st y fr trs tf as dg crs cf i.
      B (fmupd (QueryIndexChallenge j st) y M) fr trs tf as dg crs cf i =
      B M fr trs tf as dg crs cf i"
    and cap: "\<And>fr trs tf as dg crs cf j. header_ok fr trs tf as dg crs cf \<Longrightarrow> j < rounds \<Longrightarrow>
      length trs = ceil_log clength \<Longrightarrow> length as = length spec \<Longrightarrow>
      length crs = ceil_log (to_nat dg + 1) \<Longrightarrow>
      card (B M fr trs tf as dg crs cf j) \<le> b"
  shows "card F \<le> b"
proof -
  let ?allowed = "\<lambda>(fr,trs,tf,as,dg,crs,cf,suffix,final,j).
    header_ok fr trs tf as dg crs cf \<and>
    length trs = ceil_log clength \<and> length as = length spec \<and>
    length crs = ceil_log (to_nat dg + 1) \<and> j < rounds"
  let ?messages = "\<lambda>(fr,trs,tf,as,dg,crs,cf,suffix,final,j).
    verifier_header_messages fr trs tf as dg crs cf @ suffix"
  let ?point = "\<lambda>(fr,trs,tf,as,dg,crs,cf,suffix,final,j). final"
  let ?index = "\<lambda>(fr,trs,tf,as,dg,crs,cf,suffix,final,j). j"
  let ?B = "\<lambda>y (fr,trs,tf,as,dg,crs,cf,suffix,final,j).
    B M fr trs tf as dg crs cf j"
  let ?valid = "\<lambda>y. \<not> hash_map_output_collision (channel_for_hash_map (fmupd key y M)) \<and>
    PState adversary_initial_state \<notin> hash_map_output_values (channel_for_hash_map (fmupd key y M))"
  let ?chain = "\<lambda>y msgs final. ro_absorb_lookup_chain
    (channel_for_hash_map (fmupd key y M)) (PState adversary_initial_state) msgs final"
  show ?thesis
  proof (rule keyed_certificate_fiber_card_bound[where allowed="?allowed"
      and valid="?valid" and chain="?chain" and messages="?messages"
      and point="?point" and index="?index" and key=key and tag=QueryIndexChallenge and B="?B"])
    fix y assume y: "y \<in> F"
    from certificates[OF y] obtain fr trs tf as dg crs cf suffix final j where c:
      "\<not> hash_map_output_collision (channel_for_hash_map (fmupd key y M))"
      "PState adversary_initial_state \<notin> hash_map_output_values (channel_for_hash_map (fmupd key y M))"
      "header_ok fr trs tf as dg crs cf"
      "length trs = ceil_log clength" "length as = length spec"
      "length crs = ceil_log (to_nat dg + 1)"
      "?chain y (verifier_header_messages fr trs tf as dg crs cf @ suffix) final"
      "j < rounds" "key = QueryIndexChallenge j final"
      "y \<in> B (fmupd key y M) fr trs tf as dg crs cf j"
      by blast
    show "\<exists>c. ?allowed c \<and> ?valid y \<and> ?chain y (?messages c) (?point c) \<and>
        key = QueryIndexChallenge (?index c) (?point c) \<and> y \<in> ?B y c"
      by (rule exI[of _ "(fr,trs,tf,as,dg,crs,cf,suffix,final,j)"])
        (use c query_update in auto)
  next
    show "\<And>i p j q. QueryIndexChallenge i p = QueryIndexChallenge j q \<Longrightarrow> i=j \<and> p=q"
      by simp
  next
    fix v w c
    assume allowed: "?allowed c"
      and key: "key = QueryIndexChallenge (?index c) (?point c)"
      and chain: "?chain v (?messages c) (?point c)"
    show "?chain w (?messages c) (?point c)"
      using chain unfolding key by simp
  next
    fix v p a b
    assume valid: "?valid v" and a: "?chain v a p" and b: "?chain v b p"
    show "a=b"
      by (rule ro_absorb_lookup_chain_injective_if_clean_and_no_initial_target)
        (use valid a b in auto)
  next
    fix v w c d
    assume c: "?allowed c" and d: "?allowed d"
      and kc: "key = QueryIndexChallenge (?index c) (?point c)"
      and kd: "key = QueryIndexChallenge (?index d) (?point d)"
      and indices: "?index c = ?index d" and messages: "?messages c = ?messages d"
    obtain fr trs tf as dg crs cf suffix final j where ceq:
      "c=(fr,trs,tf,as,dg,crs,cf,suffix,final,j)"
      by (cases c) auto
    obtain fr' trs' tf' as' dg' crs' cf' suffix' final' j' where deq:
      "d=(fr',trs',tf',as',dg',crs',cf',suffix',final',j')"
      by (cases d) auto
    have lens: "length trs = ceil_log clength" "length trs' = ceil_log clength"
      "length as = length spec" "length as' = length spec"
      "length crs = ceil_log (to_nat dg + 1)" "length crs' = ceil_log (to_nat dg' + 1)"
      using c d by (simp_all add: ceq deq)
    have header: "verifier_header_messages fr trs tf as dg crs cf =
        verifier_header_messages fr' trs' tf' as' dg' crs' cf'"
      by (rule verifier_header_messages_prefix_eq_from_append_eq[OF lens])
        (use messages in \<open>simp add: ceq deq\<close>)
    have fields: "fr=fr' \<and> trs=trs' \<and> tf=tf' \<and> as=as' \<and> dg=dg' \<and> crs=crs' \<and> cf=cf'"
      by (rule verifier_header_messages_relevant_fields_eq[OF lens header])
    show "?B v c = ?B w d"
      using fields indices by (simp add: ceq deq)
  next
    show "\<And>v c. ?allowed c \<Longrightarrow> finite (?B v c)"
      by (auto simp: split_def)
  next
    show "\<And>v c. ?allowed c \<Longrightarrow> card (?B v c) \<le> b"
      using cap by (auto simp: split_def)
  qed
qed

lemma verifier_header_query_certificate_fiber_bound:
  assumes certificates: "\<And>y. y \<in> F \<Longrightarrow>
    \<exists>fr trs tf as dg crs cf suffix final j.
      \<not> hash_map_output_collision (channel_for_hash_map (fmupd key y M)) \<and>
      PState adversary_initial_state \<notin> hash_map_output_values (channel_for_hash_map (fmupd key y M)) \<and>
      length trs = ceil_log clength \<and> length as = length spec \<and>
      length crs = ceil_log (to_nat dg + 1) \<and>
      ro_absorb_lookup_chain (channel_for_hash_map (fmupd key y M))
        (PState adversary_initial_state)
        (verifier_header_messages fr trs tf as dg crs cf @ suffix) final \<and>
      j < rounds \<and> key = QueryIndexChallenge j final \<and>
      y \<in> query_index_raw_list_position_values (Q (fmupd key y M) fr trs tf as dg crs cf) j"
    and query_update: "\<And>j st y fr trs tf as dg crs cf.
      Q (fmupd (QueryIndexChallenge j st) y M) fr trs tf as dg crs cf =
      Q M fr trs tf as dg crs cf"
    and cap: "\<And>fr trs tf as dg crs cf j. j < rounds \<Longrightarrow>
      length trs = ceil_log clength \<Longrightarrow> length as = length spec \<Longrightarrow>
      length crs = ceil_log (to_nat dg + 1) \<Longrightarrow>
      card (query_index_raw_list_position_values (Q M fr trs tf as dg crs cf) j) \<le> b"
  shows "card F \<le> b"
  apply (rule verifier_header_certificate_fiber_bound[
      where M=M and key=key and header_ok="\<lambda>fr trs tf as dg crs cf. True"
      and B="\<lambda>M fr trs tf as dg crs cf j.
        query_index_raw_list_position_values (Q M fr trs tf as dg crs cf) j"])
    apply (simp only: HOL.simp_thms)
    apply (erule certificates)
   apply (simp only: query_update)
  apply (rule cap; assumption)
  done


definition ro_trace_composition_header_data
where
  "ro_trace_composition_header_data fr trace_roots trace_final as dg
      composition_roots composition_final =
    \<lparr>staged_trace_root = fr,
     staged_trace_fri_roots = trace_roots,
     staged_trace_fri_challenges = [],
     staged_trace_final = trace_final,
     staged_alphas = as,
     staged_degree = dg,
     staged_composition_fri_roots = composition_roots,
     staged_composition_fri_challenges = [],
     staged_composition_final = composition_final,
     staged_query_chunks = []\<rparr>"

lemma ro_trace_composition_header_data_fields[simp]:
  "staged_trace_root
      (ro_trace_composition_header_data fr trace_roots trace_final as dg
        composition_roots composition_final) = fr"
  "staged_trace_fri_roots
      (ro_trace_composition_header_data fr trace_roots trace_final as dg
        composition_roots composition_final) = trace_roots"
  "staged_trace_final
      (ro_trace_composition_header_data fr trace_roots trace_final as dg
        composition_roots composition_final) = trace_final"
  "staged_alphas
      (ro_trace_composition_header_data fr trace_roots trace_final as dg
        composition_roots composition_final) = as"
  "staged_degree
      (ro_trace_composition_header_data fr trace_roots trace_final as dg
        composition_roots composition_final) = dg"
  "staged_composition_fri_roots
      (ro_trace_composition_header_data fr trace_roots trace_final as dg
        composition_roots composition_final) = composition_roots"
  "staged_composition_final
      (ro_trace_composition_header_data fr trace_roots trace_final as dg
        composition_roots composition_final) = composition_final"
  unfolding ro_trace_composition_header_data_def
  by simp_all

definition trace_composition_header_trace_root
where
  "trace_composition_header_trace_root fr trace_roots =
    (if trace_roots = [] then fr else hd trace_roots)"

lemma trace_composition_header_trace_root_nonempty:
  assumes "trace_roots \<noteq> []"
  shows "trace_composition_header_trace_root fr trace_roots = hd trace_roots"
  using assms
  unfolding trace_composition_header_trace_root_def
  by simp

lemma trace_composition_header_trace_root_empty:
  assumes "trace_roots = []"
  shows "trace_composition_header_trace_root fr trace_roots = fr"
  using assms
  unfolding trace_composition_header_trace_root_def
  by simp

definition ro_trace_composition_header_query_lists
where
  "ro_trace_composition_header_query_lists M fr trace_roots trace_final as dg
      composition_roots composition_final =
    ro_actual_query_trace_composition_good_query_lists
      (fr, [], trace_composition_header_trace_root fr trace_roots)
      (channel_for_hash_map M)
      (ro_trace_composition_header_data fr trace_roots trace_final as dg
        composition_roots composition_final)
      (channel_for_hash_map M)"

lemma ro_trace_composition_header_query_lists_query_index_update[simp]:
  "ro_trace_composition_header_query_lists
      (fmupd (QueryIndexChallenge c st) y M)
      fr trace_roots trace_final as dg composition_roots composition_final =
    ro_trace_composition_header_query_lists M
      fr trace_roots trace_final as dg composition_roots composition_final"
proof -
  let ?updated =
    "channel_for_hash_map
      (fmupd (QueryIndexChallenge c st) y M)"
  let ?base = "channel_for_hash_map M"
  let ?data =
    "ro_trace_composition_header_data fr trace_roots trace_final as dg
      composition_roots composition_final"
  have original:
      "conceptual_table ?updated fr (scale * clength) =
        conceptual_table ?base fr (scale * clength)"
    by simp
  have first:
      "first_trace_fri_root_prefix_first_table
          (fr, [], trace_composition_header_trace_root fr trace_roots) ?updated =
        first_trace_fri_root_prefix_first_table
          (fr, [], trace_composition_header_trace_root fr trace_roots) ?base"
    unfolding first_trace_fri_root_prefix_first_table_def by simp
  have composition:
      "ro_actual_query_composition_candidate ?data ?updated =
        ro_actual_query_composition_candidate ?data ?base"
    unfolding ro_actual_query_composition_candidate_def
      ro_trace_composition_header_data_def
    by simp
  have accepted:
      "ro_actual_query_trace_composition_accepted_query_lists
          (fr, [], trace_composition_header_trace_root fr trace_roots) ?updated ?data ?updated =
        ro_actual_query_trace_composition_accepted_query_lists
          (fr, [], trace_composition_header_trace_root fr trace_roots) ?base ?data ?base"
    unfolding
      ro_actual_query_trace_composition_accepted_query_lists_def
      ro_actual_query_trace_composition_accepted_indices_def
      trace_composition_accepted_indices_def
    using original first composition
    by simp
  show ?thesis
    unfolding
      ro_trace_composition_header_query_lists_def
      ro_actual_query_trace_composition_good_query_lists_def
    using first composition accepted
    by simp
qed

lemma ro_trace_composition_header_query_lists_position_card_bound:
  assumes i_bound: "i < rounds"
    and trace_len: "length trace_roots = ceil_log clength"
  shows
    "card
      (query_index_raw_list_position_values
        (ro_trace_composition_header_query_lists M
          fr trace_roots trace_final as dg composition_roots
          composition_final)
        i)
      \<le> query_raw_preimage_card_envelope
        trace_composition_query_index_bound"
  unfolding ro_trace_composition_header_query_lists_def
    ro_actual_query_trace_composition_good_query_lists_def
    ro_actual_query_trace_composition_accepted_query_lists_def
  apply (rule query_index_raw_list_position_values_guarded_card_bound[
      OF i_bound ro_actual_query_trace_composition_accepted_indices_subset])
  subgoal
    by (rule ro_actual_query_trace_composition_accepted_indices_card_bound) blast+
  done

lemma ro_trace_composition_header_query_lists_fresh_update:
  assumes fresh: "fmlookup M x = None"
    and messages_target:
      "set
        (verifier_header_messages fr trace_roots trace_final as dg
          composition_roots composition_final)
        \<subseteq> transcript_absorb_message_values M"
    and no_target: "y \<notin> first_root_relation_drift_targets M x"
  shows
    "ro_trace_composition_header_query_lists (fmupd x y M)
        fr trace_roots trace_final as dg composition_roots composition_final =
      ro_trace_composition_header_query_lists M
        fr trace_roots trace_final as dg composition_roots composition_final"
proof -
  have fr_target: "fr \<in> transcript_absorb_message_values M"
    and trace_roots_target:
      "set trace_roots \<subseteq> transcript_absorb_message_values M"
    and composition_roots_target:
      "set composition_roots \<subseteq> transcript_absorb_message_values M"
    using messages_target
    unfolding verifier_header_messages_def
    by simp_all
  have trace_selected_target:
      "trace_composition_header_trace_root fr trace_roots \<in>
        transcript_absorb_message_values M"
    using fr_target trace_roots_target
    unfolding trace_composition_header_trace_root_def
    by (cases trace_roots) auto
  have original_eq:
      "conceptual_table (channel_for_hash_map (fmupd x y M))
          fr (scale * clength) =
        conceptual_table (channel_for_hash_map M)
          fr (scale * clength)"
    by (rule conceptual_table_fresh_update[
          OF fresh fr_target no_target])
  have first_eq:
      "first_trace_fri_root_prefix_first_table
          (fr, [], trace_composition_header_trace_root fr trace_roots)
          (channel_for_hash_map (fmupd x y M)) =
        first_trace_fri_root_prefix_first_table
          (fr, [], trace_composition_header_trace_root fr trace_roots)
          (channel_for_hash_map M)"
    unfolding first_trace_fri_root_prefix_first_table_def
    using conceptual_table_fresh_update[
      OF fresh trace_selected_target no_target]
    by simp
  have composition_eq:
      "ro_actual_query_composition_candidate
          (ro_trace_composition_header_data fr trace_roots trace_final as dg
            composition_roots composition_final)
          (channel_for_hash_map (fmupd x y M)) =
        ro_actual_query_composition_candidate
          (ro_trace_composition_header_data fr trace_roots trace_final as dg
            composition_roots composition_final)
          (channel_for_hash_map M)"
    by (rule ro_actual_query_composition_candidate_fresh_update[
          OF fresh _ no_target])
      (simp add: ro_trace_composition_header_data_def composition_roots_target)
  show ?thesis
    unfolding ro_trace_composition_header_query_lists_def
      ro_actual_query_trace_composition_good_query_lists_def
      ro_actual_query_trace_composition_accepted_query_lists_def
      ro_actual_query_trace_composition_accepted_indices_def
    using original_eq first_eq composition_eq
    by simp
qed

definition trace_composition_absorbed_query_relation
  :: "(('f protocol_hash_input, 'f) fmap \<Rightarrow>
      'f protocol_hash_input \<Rightarrow> 'f \<Rightarrow> bool)"
where
  "trace_composition_absorbed_query_relation M x y \<longleftrightarrow>
    (let s = channel_for_hash_map M in
      \<not> hash_map_output_collision s \<and>
      PState adversary_initial_state \<notin> hash_map_output_values s \<and>
      (\<exists>fr trace_roots trace_final as dg composition_roots
          composition_final query_chunks raws query_start final j.
        length trace_roots = ceil_log clength \<and>
        length as = length spec \<and>
        length composition_roots = ceil_log (to_nat dg + 1) \<and>
        ro_absorb_lookup_chain s (PState adversary_initial_state)
          (verifier_header_messages fr trace_roots trace_final as dg
            composition_roots composition_final)
          query_start \<and>
        ro_absorb_lookup_chain s query_start
          (List.concat (take j query_chunks)) final \<and>
        length raws = rounds \<and>
        map (\<lambda>raw. index (to_nat raw)) raws \<in>
          ro_trace_composition_header_query_lists M
            fr trace_roots trace_final as dg composition_roots
            composition_final \<and>
        j < rounds \<and>
        x = QueryIndexChallenge j final \<and>
        y = raws ! j))"


lemma trace_composition_absorbed_query_relation_direct_fiber_card_bound:
  "card {y. hash_state_relation_direct_activation
      trace_composition_absorbed_query_relation M x y} \<le> query_raw_preimage_card_envelope trace_composition_query_index_bound"
apply (rule verifier_header_query_certificate_fiber_bound[
      where M=M and key=x and Q=ro_trace_composition_header_query_lists])
  subgoal
    unfolding hash_state_relation_direct_activation_def hash_state_relation_active_def
      trace_composition_absorbed_query_relation_def Let_def
      query_index_raw_list_position_values_def query_index_raw_list_preimage_def
    by (fastforce intro: ro_absorb_lookup_chain_append)
  subgoal by simp
  subgoal by (rule ro_trace_composition_header_query_lists_position_card_bound)
  done


lemma trace_composition_absorbed_query_relation_fresh_update_pullback:
  assumes fresh: "fmlookup M x = None"
    and key_neq: "k \<noteq> x"
    and active_lookup: "fmlookup (fmupd x y M) k = Some z"
    and rel:
      "trace_composition_absorbed_query_relation (fmupd x y M) k z"
    and no_target: "y \<notin> first_root_relation_drift_targets M x"
  shows "trace_composition_absorbed_query_relation M k z"
  using verifier_header_query_certificate_pullback[
    where Q=ro_trace_composition_header_query_lists and header_ok="\<lambda>_ _ _ _ _ _ _. True",
    OF fresh key_neq active_lookup no_target
      ro_trace_composition_header_query_lists_fresh_update[OF fresh _ no_target]] rel
  unfolding trace_composition_absorbed_query_relation_def Let_def
  by simp

lemma trace_composition_absorbed_query_relation_drift_fiber_card_bound:
  assumes fresh: "fmlookup M x = None"
  shows
    "card {y.
      hash_state_relation_drift_activation
        trace_composition_absorbed_query_relation M x y}
      \<le> 5 * card (fmdom' M) + 2"
  unfolding hash_relation_drift_fmap
  by (rule fmap_drift_card_from_pullback[
      OF finite_first_root_relation_drift_targets card_first_root_relation_drift_targets_le])
    (rule trace_composition_absorbed_query_relation_fresh_update_pullback[OF fresh])

end

end
