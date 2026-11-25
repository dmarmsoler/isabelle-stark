(*  Title:      Soundness_FRI_RO_Actual_Query_Trace_Composition_Alpha_Pivot_State_Relation.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_RO_Actual_Query_Trace_Composition_Alpha_Pivot_State_Relation
  imports
  "Stark.Soundness_FRI_First_Root_Actual_Agreement" "Stark.Staged_Security_Experiment_RO_Query_Round_Replay" "Stark.Soundness_Staged_Query" "Stark.Soundness_FRI_First_Root_RO_State_Relation" "Stark.Controlled_RO_State_Relation" "Stark.Soundness_FRI_RO_Actual_Query_Trace_Composition_Alpha_Pivot_Fiber"
  "Deterministic_Evidence.Certified_Challenge_Fibers"
begin

context soundness
begin

primrec ro_alpha_lookup_prefix
  :: "(('f protocol_hash_input, 'f) fmap) \<Rightarrow> nat \<Rightarrow> 'f \<Rightarrow>
      'f list \<Rightarrow> 'f \<Rightarrow> bool"
where
  "ro_alpha_lookup_prefix M c st [] final \<longleftrightarrow> final = st"
| "ro_alpha_lookup_prefix M c st (a # as) final \<longleftrightarrow>
    (\<exists>next.
      fmlookup M (AlphaChallenge c st) = Some a \<and>
      fmlookup M (TranscriptAbsorb st a) = Some next \<and>
      ro_alpha_lookup_prefix M (Suc c) next as final)"

lemma ro_alpha_lookup_prefix_absorb_lookup_chain:
  assumes chain: "ro_alpha_lookup_prefix M c st as final"
  shows
    "ro_absorb_lookup_chain (channel_for_hash_map M) st as final"
  using chain
proof (induction as arbitrary: c st)
  case Nil
  then show ?case by simp
next
  case (Cons a as)
  then obtain st' where
    absorb:
      "fmlookup M (TranscriptAbsorb st a) = Some st'"
    and tail:
      "ro_alpha_lookup_prefix M (Suc c) st' as final"
    by auto
  have lookup:
      "fmlookup (HashMap (channel_for_hash_map M))
        (TranscriptAbsorb st a) = Some st'"
    using absorb unfolding channel_for_hash_map_def by simp
  have tail_absorb:
      "ro_absorb_lookup_chain
        (channel_for_hash_map M) st' as final"
    by (rule Cons.IH[OF tail])
  show ?case
    using lookup tail_absorb by auto
qed

definition alpha_challenge_state_values
  :: "(('f protocol_hash_input, 'f) fmap) \<Rightarrow> 'f set"
where
  "alpha_challenge_state_values M =
    {st. \<exists>c out. fmlookup M (AlphaChallenge c st) = Some out}"

lemma alpha_challenge_state_values_subset_image:
  "alpha_challenge_state_values M \<subseteq>
    Set.image
      (\<lambda>k. case k of AlphaChallenge c st \<Rightarrow> st | _ \<Rightarrow> 0)
      (fmdom' M)"
  unfolding alpha_challenge_state_values_def
  by (force intro!: image_eqI[where x="AlphaChallenge _ _"]
      simp: fmlookup_dom'_iff)

lemma card_alpha_challenge_state_values_le:
  "card (alpha_challenge_state_values M) \<le> card (fmdom' M)"
by (rule surj_card_le[OF _ alpha_challenge_state_values_subset_image]) simp

definition alpha_pivot_relation_drift_targets
  :: "(('f protocol_hash_input, 'f) fmap) \<Rightarrow>
      'f protocol_hash_input \<Rightarrow> 'f set"
where
  "alpha_pivot_relation_drift_targets M x =
    first_root_relation_drift_targets M x \<union>
    alpha_challenge_state_values M"

lemma finite_alpha_pivot_relation_drift_targets[simp]:
  "finite (alpha_pivot_relation_drift_targets M x)"
  unfolding alpha_pivot_relation_drift_targets_def by simp

lemma card_alpha_pivot_relation_drift_targets_le:
  "card (alpha_pivot_relation_drift_targets M x)
    \<le> 6 * card (fmdom' M) + 2"
proof -
  have union:
      "card (alpha_pivot_relation_drift_targets M x) \<le>
        card (first_root_relation_drift_targets M x) +
        card (alpha_challenge_state_values M)"
    unfolding alpha_pivot_relation_drift_targets_def
    by (rule card_Un_le)
  have first:
      "card (first_root_relation_drift_targets M x)
        \<le> 5 * card (fmdom' M) + 2"
    by (rule card_first_root_relation_drift_targets_le)
  have alpha:
      "card (alpha_challenge_state_values M)
        \<le> card (fmdom' M)"
    by (rule card_alpha_challenge_state_values_le)
  show ?thesis
    by (rule order_trans[OF union]) (use first alpha in simp)
qed

definition alpha_pivot_trace_root
where
  "alpha_pivot_trace_root fr trace_roots =
    (if trace_roots = [] then fr else hd trace_roots)"

definition alpha_pivot_trace_table
where
  "alpha_pivot_trace_table M fr trace_roots =
    conceptual_table (channel_for_hash_map M)
      (alpha_pivot_trace_root fr trace_roots) (scale * clength)"

lemma alpha_pivot_trace_table_nonempty:
  assumes "trace_roots \<noteq> []"
  shows
    "alpha_pivot_trace_table M fr trace_roots =
      first_trace_fri_root_prefix_first_table
        (fr, [], hd trace_roots) (channel_for_hash_map M)"
  using assms
  unfolding alpha_pivot_trace_table_def alpha_pivot_trace_root_def
    first_trace_fri_root_prefix_first_table_def
  by simp

lemma alpha_pivot_trace_table_empty:
  assumes "trace_roots = []"
  shows
    "alpha_pivot_trace_table M fr trace_roots =
      conceptual_table (channel_for_hash_map M) fr (scale * clength)"
  using assms
  unfolding alpha_pivot_trace_table_def alpha_pivot_trace_root_def
  by simp

definition alpha_pivot_absorbed_query_relation
  :: "(('f protocol_hash_input, 'f) fmap \<Rightarrow>
      'f protocol_hash_input \<Rightarrow> 'f \<Rightarrow> bool)"
where
  "alpha_pivot_absorbed_query_relation M x y \<longleftrightarrow>
    (let s = channel_for_hash_map M in
      \<not> hash_map_output_collision s \<and>
      PState adversary_initial_state \<notin> hash_map_output_values s \<and>
      (\<exists>fr trace_roots trace_final alpha_start alpha_prefix pivot_state.
        length trace_roots = ceil_log clength \<and>
        ro_absorb_lookup_chain s (PState adversary_initial_state)
          ([fr] @ trace_roots @ [trace_final]) alpha_start \<and>
        ro_alpha_lookup_prefix M
          (PAlphaCounter adversary_initial_state)
          alpha_start alpha_prefix pivot_state \<and>
        length alpha_prefix =
          composition_alpha_pivot
            (low_degree_trace_witness
              (alpha_pivot_trace_table M fr trace_roots)) \<and>
        x = AlphaChallenge
          (PAlphaCounter adversary_initial_state + length alpha_prefix)
          pivot_state \<and>
        y \<in> composition_trace_bad_alpha_pivot_values
          (alpha_pivot_trace_table M fr trace_roots)
          alpha_prefix))"

lemma alpha_pivot_absorbed_query_relationD:
  assumes rel: "alpha_pivot_absorbed_query_relation M x y"
  obtains fr trace_roots trace_final alpha_start alpha_prefix pivot_state
  where
    "\<not> hash_map_output_collision (channel_for_hash_map M)"
    "PState adversary_initial_state \<notin>
      hash_map_output_values (channel_for_hash_map M)"
    "length trace_roots = ceil_log clength"
    "ro_absorb_lookup_chain (channel_for_hash_map M)
      (PState adversary_initial_state)
      ([fr] @ trace_roots @ [trace_final]) alpha_start"
    "ro_alpha_lookup_prefix M
      (PAlphaCounter adversary_initial_state)
      alpha_start alpha_prefix pivot_state"
    "length alpha_prefix =
      composition_alpha_pivot
        (low_degree_trace_witness
          (alpha_pivot_trace_table M fr trace_roots))"
    "x = AlphaChallenge
      (PAlphaCounter adversary_initial_state + length alpha_prefix)
      pivot_state"
    "y \<in> composition_trace_bad_alpha_pivot_values
      (alpha_pivot_trace_table M fr trace_roots)
      alpha_prefix"
  using rel
  unfolding alpha_pivot_absorbed_query_relation_def Let_def
  by blast

lemma ro_absorb_lookup_chain_alpha_challenge_update[simp]:
  "ro_absorb_lookup_chain
      (channel_for_hash_map (fmupd (AlphaChallenge c ast) y M))
      st xs final \<longleftrightarrow>
    ro_absorb_lookup_chain (channel_for_hash_map M) st xs final"
  unfolding channel_for_hash_map_def
proof (induction xs arbitrary: st)
  case Nil
  then show ?case by simp
next
  case (Cons a as)
  show ?case
    by (simp add: Cons.IH)
qed

lemma merkle_path_bound_alpha_challenge_update[simp]:
  "merkle_path_bound rt len idx v path
      (channel_for_hash_map (fmupd (AlphaChallenge c st) y M)) =
    merkle_path_bound rt len idx v path (channel_for_hash_map M)"
  unfolding channel_for_hash_map_def
  by (induction path arbitrary: rt len idx v) auto

lemma authenticated_opening_in_alpha_challenge_update[simp]:
  "authenticated_opening_in
      (channel_for_hash_map (fmupd (AlphaChallenge c st) y M)) opening =
    authenticated_opening_in (channel_for_hash_map M) opening"
  unfolding authenticated_opening_in_def by simp

lemma authenticated_value_at_alpha_challenge_update[simp]:
  "authenticated_value_at
      (channel_for_hash_map (fmupd (AlphaChallenge c st) y M))
      r len i v =
    authenticated_value_at (channel_for_hash_map M) r len i v"
  unfolding authenticated_value_at_def by simp

lemma conceptual_opening_value_alpha_challenge_update[simp]:
  "conceptual_opening_value
      (channel_for_hash_map (fmupd (AlphaChallenge c ast) y M))
      r len i =
    conceptual_opening_value (channel_for_hash_map M) r len i"
  unfolding conceptual_opening_value_def
  by (rule arg_cong[where f=The])
    (rule ext, simp)

lemma conceptual_table_alpha_challenge_update[simp]:
  fixes root :: 'f
    and len :: nat
  shows
    "conceptual_table
        (channel_for_hash_map (fmupd (AlphaChallenge c ast) y M))
        root len =
      conceptual_table (channel_for_hash_map M) root len"
  unfolding conceptual_table_def by simp

lemma ro_alpha_lookup_prefix_future_update:
  assumes future: "d = c + length as"
  shows
    "ro_alpha_lookup_prefix
        (fmupd (AlphaChallenge d target_state) y M)
        c st as final \<longleftrightarrow>
      ro_alpha_lookup_prefix M c st as final"
  using future
proof (induction as arbitrary: c st d)
  case Nil
  then show ?case by simp
next
  case (Cons a as)
  have c_ne: "c \<noteq> d"
    using Cons.prems by simp
  have tail_index: "d = Suc c + length as"
    using Cons.prems by simp
  show ?case
    unfolding ro_alpha_lookup_prefix.simps
    using Cons.IH[OF tail_index] c_ne
    by simp
qed

text \<open>Typed alpha certificates share their raw table before either the identity or decoded view is applied.\<close>

lemma alpha_pivot_certificate_coherent:
  assumes clean0: "\<not>hash_map_output_collision (channel_for_hash_map (fmupd x value_ref M))"
    and no_initial0: "PState adversary_initial_state \<notin> hash_map_output_values (channel_for_hash_map (fmupd x value_ref M))"
    and trace_len0: "length roots_ref = ceil_log clength"
    and header_chain0: "ro_absorb_lookup_chain (channel_for_hash_map (fmupd x value_ref M))
      (PState adversary_initial_state) ([root_ref] @ roots_ref @ [terminal_ref]) start_ref"
    and alpha_chain0: "ro_alpha_lookup_prefix (fmupd x value_ref M) counter start_ref prefix_ref state_ref"
    and x0: "x = AlphaChallenge (counter + length prefix_ref) state_ref"
    and trace_len: "length trace_roots = ceil_log clength"
    and header_chain: "ro_absorb_lookup_chain (channel_for_hash_map (fmupd x y M))
      (PState adversary_initial_state) ([fr] @ trace_roots @ [trace_final]) alpha_start"
    and alpha_chain: "ro_alpha_lookup_prefix (fmupd x y M) counter alpha_start alpha_prefix pivot_state"
    and x_eq: "x = AlphaChallenge (counter + length alpha_prefix) pivot_state"
  shows "fr=root_ref \<and> trace_roots=roots_ref \<and> trace_final=terminal_ref \<and> alpha_prefix=prefix_ref"
    and "alpha_pivot_trace_table (fmupd x y M) fr trace_roots =
      alpha_pivot_trace_table (fmupd x value_ref M) root_ref roots_ref"
proof -
  have prefix_len_eq: "length alpha_prefix = length prefix_ref"
    and pivot_state_eq: "pivot_state = state_ref"
    using x_eq x0 by simp_all
  have header_chain_base:
      "ro_absorb_lookup_chain (channel_for_hash_map M)
        (PState adversary_initial_state)
        ([fr] @ trace_roots @ [trace_final]) alpha_start"
    using header_chain unfolding x_eq
    by (simp only: ro_absorb_lookup_chain_alpha_challenge_update)
  have header_chain_ref:
      "ro_absorb_lookup_chain
        (channel_for_hash_map (fmupd x value_ref M))
        (PState adversary_initial_state)
        ([fr] @ trace_roots @ [trace_final]) alpha_start"
    using header_chain_base unfolding x0
    by (simp only: ro_absorb_lookup_chain_alpha_challenge_update)
  have alpha_chain_base:
      "ro_alpha_lookup_prefix M
        counter
        alpha_start alpha_prefix pivot_state"
  proof -
    have updated:
        "ro_alpha_lookup_prefix
          (fmupd
            (AlphaChallenge
              (counter +
                length alpha_prefix)
              pivot_state)
            y M)
          counter
          alpha_start alpha_prefix pivot_state"
      using alpha_chain unfolding x_eq .
    show ?thesis
      by (rule iffD1[
            OF ro_alpha_lookup_prefix_future_update[OF refl]])
        (rule updated)
  qed
  have alpha_chain_ref:
      "ro_alpha_lookup_prefix (fmupd x value_ref M)
        counter
        alpha_start alpha_prefix pivot_state"
  proof -
    have updated:
        "ro_alpha_lookup_prefix
          (fmupd
            (AlphaChallenge
              (counter +
                length alpha_prefix)
              state_ref)
            value_ref M)
          counter
          alpha_start alpha_prefix pivot_state"
      by (rule iffD2[
            OF ro_alpha_lookup_prefix_future_update[OF refl]])
        (rule alpha_chain_base)
    show ?thesis
      using updated unfolding x0 prefix_len_eq .
  qed
  have alpha_absorb:
      "ro_absorb_lookup_chain
        (channel_for_hash_map (fmupd x value_ref M))
        alpha_start alpha_prefix pivot_state"
    by (rule ro_alpha_lookup_prefix_absorb_lookup_chain[OF alpha_chain_ref])
  have alpha_absorb0:
      "ro_absorb_lookup_chain
        (channel_for_hash_map (fmupd x value_ref M))
        start_ref prefix_ref state_ref"
    by (rule ro_alpha_lookup_prefix_absorb_lookup_chain[OF alpha_chain0])
  have full:
      "ro_absorb_lookup_chain
        (channel_for_hash_map (fmupd x value_ref M))
        (PState adversary_initial_state)
        (([fr] @ trace_roots @ [trace_final]) @ alpha_prefix)
        pivot_state"
    by (rule ro_absorb_lookup_chain_append[
          OF header_chain_ref alpha_absorb])
  have full0:
      "ro_absorb_lookup_chain
        (channel_for_hash_map (fmupd x value_ref M))
        (PState adversary_initial_state)
        (([root_ref] @ roots_ref @ [terminal_ref]) @ prefix_ref)
        state_ref"
    by (rule ro_absorb_lookup_chain_append[
          OF header_chain0 alpha_absorb0])
  have messages_eq:
      "([fr] @ trace_roots @ [trace_final]) @ alpha_prefix =
       ([root_ref] @ roots_ref @ [terminal_ref]) @ prefix_ref"
    by (rule ro_absorb_lookup_chain_injective_if_clean_and_no_initial_target[
          OF clean0 no_initial0])
      (use full full0 pivot_state_eq in simp_all)
  have header_eq:
      "[fr] @ trace_roots @ [trace_final] =
       [root_ref] @ roots_ref @ [terminal_ref]"
  proof -
    let ?n = "Suc (Suc (ceil_log clength))"
    have take_eq:
        "take ?n
            (([fr] @ trace_roots @ [trace_final]) @ alpha_prefix) =
         take ?n
            (([root_ref] @ roots_ref @ [terminal_ref]) @ prefix_ref)"
      by (rule arg_cong[where f="take ?n"])
        (rule messages_eq)
    have left_take:
        "take ?n (([fr] @ trace_roots @ [trace_final]) @ alpha_prefix) =
         [fr] @ trace_roots @ [trace_final]"
      using trace_len by simp
    have right_take:
        "take ?n
            (([root_ref] @ roots_ref @ [terminal_ref]) @ prefix_ref) =
         [root_ref] @ roots_ref @ [terminal_ref]"
      using trace_len0 by simp
    show ?thesis
      using take_eq left_take right_take by simp
  qed
  have fields_eq:
      "fr = root_ref \<and> trace_roots = roots_ref \<and>
       trace_final = terminal_ref"
    by (rule fixed_length_fields_eq[
          OF trace_len trace_len0 header_eq])
  have prefix_eq: "alpha_prefix = prefix_ref"
  proof -
    let ?n = "Suc (Suc (ceil_log clength))"
    have drop_eq:
        "drop ?n
            (([fr] @ trace_roots @ [trace_final]) @ alpha_prefix) =
         drop ?n
            (([root_ref] @ roots_ref @ [terminal_ref]) @ prefix_ref)"
      by (rule arg_cong[where f="drop ?n"])
        (rule messages_eq)
    have left_drop:
        "drop ?n
            (([fr] @ trace_roots @ [trace_final]) @ alpha_prefix) =
         alpha_prefix"
      using trace_len by simp
    have right_drop:
        "drop ?n
            (([root_ref] @ roots_ref @ [terminal_ref]) @ prefix_ref) =
         prefix_ref"
      using trace_len0 by simp
    show ?thesis
      using drop_eq left_drop right_drop by simp
  qed
  have table_eq:
      "alpha_pivot_trace_table (fmupd x y M) fr trace_roots = alpha_pivot_trace_table (fmupd x value_ref M) root_ref roots_ref"
    using fields_eq
    unfolding x0 alpha_pivot_trace_table_def
    by simp
  show "fr=root_ref \<and> trace_roots=roots_ref \<and> trace_final=terminal_ref \<and> alpha_prefix=prefix_ref"
    using fields_eq prefix_eq by blast
  show "alpha_pivot_trace_table (fmupd x y M) fr trace_roots =
      alpha_pivot_trace_table (fmupd x value_ref M) root_ref roots_ref" by (rule table_eq)
qed
lemma alpha_pivot_view_fiber_card_bound:
  fixes V :: "'f list \<Rightarrow> 'f list"
  assumes certificates: "\<And>y. y\<in>F \<Longrightarrow> \<exists>fr rs tf a pre state.
      \<not>hash_map_output_collision (channel_for_hash_map (fmupd x y M)) \<and>
      PState adversary_initial_state \<notin> hash_map_output_values (channel_for_hash_map (fmupd x y M)) \<and>
      length rs=ceil_log clength \<and>
      ro_absorb_lookup_chain (channel_for_hash_map (fmupd x y M))
        (PState adversary_initial_state) ([fr]@rs@[tf]) a \<and>
      ro_alpha_lookup_prefix (fmupd x y M) (PAlphaCounter adversary_initial_state) a pre state \<and>
      x=AlphaChallenge (PAlphaCounter adversary_initial_state + length pre) state \<and>
      y\<in>composition_trace_bad_alpha_pivot_values
        (V (alpha_pivot_trace_table (fmupd x y M) fr rs)) pre"
  shows "card F\<le>1"
proof -
  let ?C = "\<lambda>y (fr,rs,tf,a,pre,state).
      \<not>hash_map_output_collision (channel_for_hash_map (fmupd x y M)) \<and>
      PState adversary_initial_state \<notin> hash_map_output_values (channel_for_hash_map (fmupd x y M)) \<and>
      length rs=ceil_log clength \<and>
      ro_absorb_lookup_chain (channel_for_hash_map (fmupd x y M))
        (PState adversary_initial_state) ([fr]@rs@[tf]) a \<and>
      ro_alpha_lookup_prefix (fmupd x y M) (PAlphaCounter adversary_initial_state) a pre state \<and>
      x=AlphaChallenge (PAlphaCounter adversary_initial_state + length pre) state"
  let ?B = "\<lambda>y (fr,rs,tf,a,pre,state). composition_trace_bad_alpha_pivot_values
      (V (alpha_pivot_trace_table (fmupd x y M) fr rs)) pre"
  show ?thesis
  proof (rule coherent_certificate_fiber_card_bound[where C="?C" and B="?B"])
    show "\<And>y. y\<in>F \<Longrightarrow> \<exists>c. ?C y c \<and> y\<in>?B y c"
      using certificates by force
  next
    fix v w c d
    assume "v\<in>F" "w\<in>F" and c: "?C v c" and d: "?C w d"
    obtain fr rs tf a pre state where ceq: "c=(fr,rs,tf,a,pre,state)" by (cases c) auto
    obtain fr0 rs0 tf0 a0 pre0 state0 where deq: "d=(fr0,rs0,tf0,a0,pre0,state0)" by (cases d) auto
    note agreement = alpha_pivot_certificate_coherent[
      where M=M and x=x and y=v and value_ref=w
        and fr=fr and trace_roots=rs and trace_final=tf and alpha_start=a
        and alpha_prefix=pre and pivot_state=state
        and root_ref=fr0 and roots_ref=rs0 and terminal_ref=tf0 and start_ref=a0
        and prefix_ref=pre0 and state_ref=state0
        and counter="PAlphaCounter adversary_initial_state"]
    have fields: "fr=fr0 \<and> rs=rs0 \<and> tf=tf0 \<and> pre=pre0"
      by (rule agreement(1); use c d in \<open>auto simp only: ceq deq prod.case\<close>)
    have tables: "alpha_pivot_trace_table (fmupd x v M) fr rs =
        alpha_pivot_trace_table (fmupd x w M) fr0 rs0"
      by (rule agreement(2); use c d in \<open>auto simp only: ceq deq prod.case\<close>)
    show "?B v c=?B w d" using fields tables by (simp add: ceq deq)
  next
    show "\<And>y c. y\<in>F \<Longrightarrow> ?C y c \<Longrightarrow> finite (?B y c)" by (auto split: prod.splits)
  next
    fix y c
    assume "y\<in>F" "?C y c"
    obtain fr rs tf a pre state where ceq: "c=(fr,rs,tf,a,pre,state)" by (cases c) auto
    show "card (?B y c)\<le>1"
      unfolding ceq prod.case by (rule composition_trace_bad_alpha_pivot_values_card_le_one)
  qed
qed

lemma alpha_pivot_absorbed_query_relation_direct_fiber_card_bound:
  "card {y.
      hash_state_relation_direct_activation
        alpha_pivot_absorbed_query_relation M x y} \<le> 1"
  by (rule alpha_pivot_view_fiber_card_bound[where M=M and x=x and V=id])
    (unfold hash_state_relation_direct_activation_def hash_state_relation_active_def
      alpha_pivot_absorbed_query_relation_def Let_def id_def; blast)


lemma ro_absorb_lookup_chain_alpha_final_fresh_update_pullback:
  assumes fresh: "fmlookup M x = None"
    and chain:
      "ro_absorb_lookup_chain
        (channel_for_hash_map (fmupd x y M))
        start messages final"
    and final_target: "final \<in> alpha_challenge_state_values M"
    and no_target: "y \<notin> alpha_pivot_relation_drift_targets M x"
  shows
    "ro_absorb_lookup_chain (channel_for_hash_map M)
      start messages final"
  using chain
proof (induction messages arbitrary: start)
  case Nil
  then show ?case by simp
next
  case (Cons msg messages)
  from Cons.prems obtain nxt where
    lookup:
      "fmlookup (fmupd x y M)
        (TranscriptAbsorb start msg) = Some nxt"
    and tail:
      "ro_absorb_lookup_chain
        (channel_for_hash_map (fmupd x y M))
        nxt messages final"
    unfolding channel_for_hash_map_def by auto
  have key_neq: "TranscriptAbsorb start msg \<noteq> x"
  proof
    assume key_eq: "TranscriptAbsorb start msg = x"
    have nxt_eq: "nxt = y"
      using lookup key_eq by simp
    show False
    proof (cases messages)
      case Nil
      have final_eq: "final = y"
        using tail nxt_eq Nil by simp
      have "y \<in> alpha_pivot_relation_drift_targets M x"
        using final_target final_eq
        unfolding alpha_pivot_relation_drift_targets_def by blast
      then show False using no_target by contradiction
    next
      case (Cons next_msg rest)
      from tail[unfolded Cons] obtain after where
        next_lookup:
          "fmlookup (fmupd x y M)
            (TranscriptAbsorb nxt next_msg) = Some after"
        unfolding channel_for_hash_map_def by auto
      show False
      proof (cases "TranscriptAbsorb nxt next_msg = x")
        case True
        have x_eq: "x = TranscriptAbsorb nxt next_msg"
          using True by simp
        have "y \<in> hash_input_component_values x"
          using x_eq nxt_eq
          unfolding hash_input_component_values_def by simp
        then have "y \<in> alpha_pivot_relation_drift_targets M x"
          unfolding alpha_pivot_relation_drift_targets_def
            first_root_relation_drift_targets_def
          by blast
        then show False using no_target by contradiction
      next
        case False
        have old_lookup:
            "fmlookup M (TranscriptAbsorb nxt next_msg) = Some after"
          using next_lookup False by simp
        have "y \<in> transcript_absorb_input_values M"
          using transcript_absorb_lookup_input_value[OF old_lookup]
            nxt_eq by simp
        then have "y \<in> alpha_pivot_relation_drift_targets M x"
          unfolding alpha_pivot_relation_drift_targets_def
            first_root_relation_drift_targets_def
          by blast
        then show False using no_target by contradiction
      qed
    qed
  qed
  have lookup_old:
      "fmlookup M (TranscriptAbsorb start msg) = Some nxt"
    using lookup key_neq by simp
  have tail_old:
      "ro_absorb_lookup_chain (channel_for_hash_map M)
        nxt messages final"
    by (rule Cons.IH[OF tail])
  show ?case
    using lookup_old tail_old
    unfolding channel_for_hash_map_def by auto
qed

lemma ro_alpha_lookup_prefix_fresh_update_pullback:
  assumes fresh: "fmlookup M x = None"
    and alpha_new:
      "ro_alpha_lookup_prefix (fmupd x y M) c st as final"
    and absorb_old:
      "ro_absorb_lookup_chain (channel_for_hash_map M) st as final"
    and no_target: "y \<notin> alpha_pivot_relation_drift_targets M x"
  shows "ro_alpha_lookup_prefix M c st as final"
  using alpha_new absorb_old
proof (induction as arbitrary: c st)
  case Nil
  then show ?case by simp
next
  case (Cons a as)
  from Cons.prems(1) obtain nxt where
    challenge_new:
      "fmlookup (fmupd x y M) (AlphaChallenge c st) = Some a"
    and absorb_new:
      "fmlookup (fmupd x y M) (TranscriptAbsorb st a) = Some nxt"
    and alpha_tail_new:
      "ro_alpha_lookup_prefix (fmupd x y M)
        (Suc c) nxt as final"
    by auto
  from Cons.prems(2) obtain nxt_old where
    absorb_old_lookup:
      "fmlookup M (TranscriptAbsorb st a) = Some nxt_old"
    and absorb_tail_old:
      "ro_absorb_lookup_chain (channel_for_hash_map M)
        nxt_old as final"
    unfolding channel_for_hash_map_def by auto
  have absorb_key_neq: "TranscriptAbsorb st a \<noteq> x"
    using absorb_old_lookup fresh by auto
  have absorb_old_lookup_new:
      "fmlookup (fmupd x y M) (TranscriptAbsorb st a) = Some nxt_old"
    using absorb_old_lookup absorb_key_neq by simp
  have nxt_eq: "nxt = nxt_old"
    using absorb_new absorb_old_lookup_new by simp
  have challenge_key_neq: "AlphaChallenge c st \<noteq> x"
  proof
    assume key_eq: "AlphaChallenge c st = x"
    have a_eq: "a = y"
      using challenge_new key_eq by simp
    have message_target: "a \<in> transcript_absorb_message_values M"
      by (rule transcript_absorb_lookup_message_value[OF absorb_old_lookup])
    have "y \<in> alpha_pivot_relation_drift_targets M x"
      using message_target a_eq
      unfolding alpha_pivot_relation_drift_targets_def
        first_root_relation_drift_targets_def
      by blast
    then show False using no_target by contradiction
  qed
  have challenge_old: "fmlookup M (AlphaChallenge c st) = Some a"
    using challenge_new challenge_key_neq by simp
  have alpha_tail_old:
      "ro_alpha_lookup_prefix M (Suc c) nxt_old as final"
    by (rule Cons.IH)
      (use alpha_tail_new absorb_tail_old nxt_eq in simp_all)
  show ?case
    using challenge_old absorb_old_lookup alpha_tail_old by auto
qed

lemma alpha_challenge_lookup_state_value:
  assumes "fmlookup M (AlphaChallenge c st) = Some out"
  shows "st \<in> alpha_challenge_state_values M"
  using assms unfolding alpha_challenge_state_values_def by blast

text \<open>Fresh-update recovery retains the counted alpha prefix as well as its absorption chain.\<close>

lemma alpha_pivot_certificate_prefix_transport:
  assumes fresh: "fmlookup M x=None"
    and clean_new: "\<not>hash_map_output_collision (channel_for_hash_map (fmupd x y M))"
    and no_initial_new: "PState adversary_initial_state \<notin> hash_map_output_values (channel_for_hash_map (fmupd x y M))"
    and header_chain_new: "ro_absorb_lookup_chain (channel_for_hash_map (fmupd x y M))
      (PState adversary_initial_state) ([fr] @ trace_roots @ [trace_final]) alpha_start"
    and alpha_chain_new: "ro_alpha_lookup_prefix (fmupd x y M) counter alpha_start alpha_prefix pivot_state"
    and pivot_target: "pivot_state \<in> alpha_challenge_state_values M"
    and no_target: "y \<notin> alpha_pivot_relation_drift_targets M x"
  shows "\<not>hash_map_output_collision (channel_for_hash_map M)"
    and "PState adversary_initial_state \<notin> hash_map_output_values (channel_for_hash_map M)"
    and "ro_absorb_lookup_chain (channel_for_hash_map M) (PState adversary_initial_state)
      ([fr] @ trace_roots @ [trace_final]) alpha_start"
    and "ro_alpha_lookup_prefix M counter alpha_start alpha_prefix pivot_state"
    and "alpha_pivot_trace_table (fmupd x y M) fr trace_roots = alpha_pivot_trace_table M fr trace_roots"
proof -
  have alpha_absorb_new:
      "ro_absorb_lookup_chain
        (channel_for_hash_map (fmupd x y M))
        alpha_start alpha_prefix pivot_state"
    by (rule ro_alpha_lookup_prefix_absorb_lookup_chain[OF alpha_chain_new])
  have full_chain_new:
      "ro_absorb_lookup_chain
        (channel_for_hash_map (fmupd x y M))
        (PState adversary_initial_state)
        (([fr] @ trace_roots @ [trace_final]) @ alpha_prefix)
        pivot_state"
    by (rule ro_absorb_lookup_chain_append[
          OF header_chain_new alpha_absorb_new])
  have full_chain_old:
      "ro_absorb_lookup_chain (channel_for_hash_map M)
        (PState adversary_initial_state)
        (([fr] @ trace_roots @ [trace_final]) @ alpha_prefix)
        pivot_state"
    by (rule ro_absorb_lookup_chain_alpha_final_fresh_update_pullback[
          OF fresh full_chain_new pivot_target no_target])
  from ro_absorb_lookup_chain_append_split[OF full_chain_old]
  obtain alpha_start_old where
    header_chain_old0:
      "ro_absorb_lookup_chain (channel_for_hash_map M)
        (PState adversary_initial_state)
        ([fr] @ trace_roots @ [trace_final]) alpha_start_old"
    and alpha_absorb_old0:
      "ro_absorb_lookup_chain (channel_for_hash_map M)
        alpha_start_old alpha_prefix pivot_state"
    by blast
  have ext:
      "channel_for_hash_map M \<le>
       channel_for_hash_map (fmupd x y M)"
    by (rule channel_for_hash_map_fresh_update_extends[OF fresh])
  have header_chain_old_new:
      "ro_absorb_lookup_chain
        (channel_for_hash_map (fmupd x y M))
        (PState adversary_initial_state)
        ([fr] @ trace_roots @ [trace_final]) alpha_start_old"
    by (rule ro_absorb_lookup_chain_mono[OF header_chain_old0 ext])
  have alpha_start_eq: "alpha_start_old = alpha_start"
    by (rule ro_absorb_lookup_chain_functional[
          OF header_chain_old_new header_chain_new])
  have header_chain_old:
      "ro_absorb_lookup_chain (channel_for_hash_map M)
        (PState adversary_initial_state)
        ([fr] @ trace_roots @ [trace_final]) alpha_start"
    using header_chain_old0 alpha_start_eq by simp
  have alpha_absorb_old:
      "ro_absorb_lookup_chain (channel_for_hash_map M)
        alpha_start alpha_prefix pivot_state"
    using alpha_absorb_old0 alpha_start_eq by simp
  have alpha_chain_old:
      "ro_alpha_lookup_prefix M
        counter
        alpha_start alpha_prefix pivot_state"
    by (rule ro_alpha_lookup_prefix_fresh_update_pullback[
          OF fresh alpha_chain_new alpha_absorb_old no_target])
  have clean_old: "\<not>hash_map_output_collision (channel_for_hash_map M)"
    using clean_new hash_map_output_collision_mono[OF _ ext] by blast
  have outputs: "hash_map_output_values (channel_for_hash_map M) \<subseteq>
      hash_map_output_values (channel_for_hash_map (fmupd x y M))"
    using hash_extension_lookup[OF _ ext] unfolding hash_map_output_values_def by blast
  have no_initial_old: "PState adversary_initial_state \<notin> hash_map_output_values (channel_for_hash_map M)"
    using outputs no_initial_new by blast
  have full_messages_target:
      "set (([fr] @ trace_roots @ [trace_final]) @ alpha_prefix)
        \<subseteq> transcript_absorb_message_values M"
    by (rule ro_absorb_lookup_chain_messages_subset[OF full_chain_old])
  have selected_root_target:
      "alpha_pivot_trace_root fr trace_roots \<in>
        transcript_absorb_message_values M"
    using full_messages_target
    unfolding alpha_pivot_trace_root_def
    by (cases trace_roots) auto
  have no_selected_target:
      "y \<notin> first_root_relation_drift_targets M x"
    using no_target
    unfolding alpha_pivot_relation_drift_targets_def by blast
  show "\<not>hash_map_output_collision (channel_for_hash_map M)" by (rule clean_old)
  show "PState adversary_initial_state \<notin> hash_map_output_values (channel_for_hash_map M)" by (rule no_initial_old)
  show "ro_absorb_lookup_chain (channel_for_hash_map M) (PState adversary_initial_state)
      ([fr] @ trace_roots @ [trace_final]) alpha_start" by (rule header_chain_old)
  show "ro_alpha_lookup_prefix M counter alpha_start alpha_prefix pivot_state" by (rule alpha_chain_old)
  show "alpha_pivot_trace_table (fmupd x y M) fr trace_roots = alpha_pivot_trace_table M fr trace_roots"
    unfolding alpha_pivot_trace_table_def
    using conceptual_table_fresh_update[OF fresh selected_root_target no_selected_target] by simp
qed

lemma alpha_pivot_absorbed_query_relation_fresh_update_pullback:
  assumes fresh: "fmlookup M x = None"
    and key_neq: "k \<noteq> x"
    and active_lookup: "fmlookup (fmupd x y M) k = Some z"
    and rel:
      "alpha_pivot_absorbed_query_relation (fmupd x y M) k z"
    and no_target: "y \<notin> alpha_pivot_relation_drift_targets M x"
  shows "alpha_pivot_absorbed_query_relation M k z"
proof -
  from alpha_pivot_absorbed_query_relationD[OF rel]
  obtain fr trace_roots trace_final alpha_start alpha_prefix pivot_state where
    clean_new:
      "\<not> hash_map_output_collision
        (channel_for_hash_map (fmupd x y M))"
    and no_initial_new:
      "PState adversary_initial_state \<notin>
        hash_map_output_values (channel_for_hash_map (fmupd x y M))"
    and trace_len: "length trace_roots = ceil_log clength"
    and header_chain_new:
      "ro_absorb_lookup_chain
        (channel_for_hash_map (fmupd x y M))
        (PState adversary_initial_state)
        ([fr] @ trace_roots @ [trace_final]) alpha_start"
    and alpha_chain_new:
      "ro_alpha_lookup_prefix (fmupd x y M)
        (PAlphaCounter adversary_initial_state)
        alpha_start alpha_prefix pivot_state"
    and pivot_len_new:
      "length alpha_prefix =
        composition_alpha_pivot
          (low_degree_trace_witness
            (alpha_pivot_trace_table (fmupd x y M) fr trace_roots))"
    and k_eq:
      "k = AlphaChallenge
        (PAlphaCounter adversary_initial_state + length alpha_prefix)
        pivot_state"
    and z_mem_new:
      "z \<in> composition_trace_bad_alpha_pivot_values
        (alpha_pivot_trace_table (fmupd x y M) fr trace_roots)
        alpha_prefix"
    .
  have old_lookup: "fmlookup M k = Some z"
    using active_lookup key_neq by simp
  have pivot_target: "pivot_state \<in> alpha_challenge_state_values M"
  proof -
    have
      "fmlookup M
        (AlphaChallenge
          (PAlphaCounter adversary_initial_state + length alpha_prefix)
          pivot_state) = Some z"
      using old_lookup k_eq by simp
    then show ?thesis by (rule alpha_challenge_lookup_state_value)
  qed
  note prefix = alpha_pivot_certificate_prefix_transport[
    OF fresh clean_new no_initial_new header_chain_new alpha_chain_new pivot_target no_target]
  note clean_old = prefix(1) and no_initial_old = prefix(2)
    and header_chain_old = prefix(3) and alpha_chain_old = prefix(4)
  note trace_table_eq = prefix(5)
  have pivot_len_old:
      "length alpha_prefix =
        composition_alpha_pivot
          (low_degree_trace_witness
            (alpha_pivot_trace_table M fr trace_roots))"
    using pivot_len_new trace_table_eq by simp
  have z_mem_old:
      "z \<in> composition_trace_bad_alpha_pivot_values
        (alpha_pivot_trace_table M fr trace_roots)
        alpha_prefix"
    using z_mem_new trace_table_eq by simp
  show ?thesis
    unfolding alpha_pivot_absorbed_query_relation_def Let_def
    using clean_old no_initial_old trace_len
      header_chain_old alpha_chain_old pivot_len_old k_eq z_mem_old
    by blast
qed


lemma alpha_pivot_absorbed_query_relation_drift_fiber_card_bound:
  assumes fresh: "fmlookup M x = None"
  shows
    "card {y.
      hash_state_relation_drift_activation
        alpha_pivot_absorbed_query_relation M x y}
      \<le> 6 * card (fmdom' M) + 2"
  unfolding hash_relation_drift_fmap
  by (rule fmap_drift_card_from_pullback[where T="alpha_pivot_relation_drift_targets M x",
      OF finite_alpha_pivot_relation_drift_targets card_alpha_pivot_relation_drift_targets_le])
    (rule alpha_pivot_absorbed_query_relation_fresh_update_pullback[OF fresh]; assumption)


end

end
