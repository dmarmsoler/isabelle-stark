(*  Title:      FRI_Challenge_Certificate_Fibers.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory FRI_Challenge_Certificate_Fibers
  imports
  "Deterministic_Evidence.Certified_Challenge_Fibers" "Stark.FRI_Challenge_Prefix_Facts"
begin

context soundness
begin

lemma trace_fri_certificate_fiber_card_bound:
  fixes bad :: "'f protocol_channel \<Rightarrow> nat \<Rightarrow> 'f \<Rightarrow> 'f set"
  assumes decomposition: "\<And>y. y\<in>F \<Longrightarrow> \<exists>fr roots final j.
      \<not>hash_map_output_collision(channel_for_hash_map(fmupd x y M)) \<and>
      PState adversary_initial_state \<notin>
        hash_map_output_values(channel_for_hash_map(fmupd x y M)) \<and>
      length roots=m \<and> j<length roots \<and>
      ro_absorb_lookup_chain(channel_for_hash_map(fmupd x y M))
        (PState adversary_initial_state) (fr#take(Suc j)roots) final \<and>
      x=TraceFriChallenge j final \<and>
      y\<in>bad(channel_for_hash_map(fmupd x y M))j(roots!j)"
    and update: "\<And>c st y j rt.
      bad(channel_for_hash_map(fmupd(TraceFriChallenge c st)y M))j rt =
      bad(channel_for_hash_map M)j rt"
    and cap: "\<And>s j rt. j<m \<Longrightarrow> card(bad s j rt)\<le>b"
  shows "card F\<le>b"
proof -
  let ?W = "\<lambda>(fr::'f,roots::'f list,final::'f,j::nat). length roots=m \<and> j<length roots"
  let ?V = "\<lambda>y. \<not>hash_map_output_collision(channel_for_hash_map(fmupd x y M)) \<and>
    PState adversary_initial_state \<notin>
      hash_map_output_values(channel_for_hash_map(fmupd x y M))"
  let ?C = "\<lambda>y msgs final. ro_absorb_lookup_chain
    (channel_for_hash_map(fmupd x y M)) (PState adversary_initial_state) msgs final"
  let ?messages = "\<lambda>(fr::'f,roots::'f list,final::'f,j::nat). fr#take(Suc j)roots"
  let ?index = "\<lambda>(fr::'f,roots::'f list,final::'f,j::nat). j"
  let ?point = "\<lambda>(fr::'f,roots::'f list,final::'f,j::nat). final"
  let ?B = "\<lambda>y (fr::'f,roots::'f list,final::'f,j::nat). bad(channel_for_hash_map(fmupd x y M))j(roots!j)"
  show ?thesis
  proof (rule keyed_certificate_fiber_card_bound[
      where allowed="?W" and valid="?V" and chain="?C" and messages="?messages"
        and index="?index" and point="?point" and tag=TraceFriChallenge and key=x and B="?B"])
    show "\<And>y. y\<in>F \<Longrightarrow> \<exists>c. ?W c \<and> ?V y \<and> ?C y (?messages c) (?point c) \<and>
      x=TraceFriChallenge (?index c) (?point c) \<and> y\<in>?B y c"
      using decomposition by auto
  next
    show "\<And>i p j q. TraceFriChallenge i p=TraceFriChallenge j q \<Longrightarrow> i=j \<and> p=q"
      by simp
  next
    fix v w c
    assume wf: "?W c" and key: "x=TraceFriChallenge (?index c) (?point c)"
      and chain: "?C v (?messages c) (?point c)"
    obtain fr roots final j where c: "c=(fr,roots,final,j)" by (cases c) auto
    have key': "x=TraceFriChallenge j final" using key by (simp add: c)
    show "?C w (?messages c) (?point c)" using chain unfolding c key'
      by (simp only: case_prod_conv ro_absorb_lookup_chain_trace_fri_challenge_update)
  next
    fix v p a d
    assume valid: "?V v" and a: "?C v a p" and d: "?C v d p"
    show "a=d"
      by (rule ro_absorb_lookup_chain_injective_if_clean_and_no_initial_target)
        (use valid a d in auto)
  next
    fix v w c d
    assume wc: "?W c" and wd: "?W d"
      and kc: "x=TraceFriChallenge (?index c) (?point c)"
      and kd: "x=TraceFriChallenge (?index d) (?point d)"
      and index: "?index c=?index d" and msgs: "?messages c=?messages d"
    obtain fr roots final j where c: "c=(fr,roots,final,j)" by (cases c) auto
    obtain fr' roots' final' j' where d: "d=(fr',roots',final',j')" by (cases d) auto
    have j: "j=j'" using index by (simp add: c d)
    have prefix: "take(Suc j)roots=take(Suc j)roots'" using msgs by (simp add: c d j)
    have nth: "take(Suc j)roots!j=take(Suc j)roots'!j" using prefix by simp
    have root: "roots!j=roots'!j" using nth wc wd by (simp add: c d j)
    have key: "x=TraceFriChallenge j final" using kc by (simp add: c)
    show "?B v c=?B w d" using root j update by (simp add: c d key)
  next
    show "\<And>v c. ?W c \<Longrightarrow> finite(?B v c)" by (simp split: prod.splits)
  next
    show "\<And>v c. ?W c \<Longrightarrow> card(?B v c)\<le>b"
      using cap by (auto split: prod.splits)
  qed
qed

lemma composition_fri_certificate_fiber_card_bound:
  fixes bad :: "'f protocol_channel \<Rightarrow> 'f \<Rightarrow> nat \<Rightarrow> 'f \<Rightarrow> 'f set"
  assumes decomposition: "\<And>y. y\<in>F \<Longrightarrow> \<exists>fr tr tf as dg roots final j.
      \<not>hash_map_output_collision(channel_for_hash_map(fmupd x y M)) \<and>
      PState adversary_initial_state \<notin>
        hash_map_output_values(channel_for_hash_map(fmupd x y M)) \<and>
      length tr=ceil_log clength \<and> length as=length spec \<and> to_nat dg\<le>maxDegree \<and>
      length roots=ceil_log(Suc(to_nat dg)) \<and> j<length roots \<and>
      ro_absorb_lookup_chain(channel_for_hash_map(fmupd x y M))
        (PState adversary_initial_state)
        (composition_fri_challenge_prefix_messages fr tr tf as dg roots j) final \<and>
      x=CompositionFriChallenge j final \<and>
      y\<in>bad(channel_for_hash_map(fmupd x y M))dg j(roots!j)"
    and update: "\<And>c st y dg j rt.
      bad(channel_for_hash_map(fmupd(CompositionFriChallenge c st)y M))dg j rt =
      bad(channel_for_hash_map M)dg j rt"
    and cap: "\<And>s dg j rt. to_nat dg\<le>maxDegree \<Longrightarrow>
      j<ceil_log(Suc(to_nat dg)) \<Longrightarrow> card(bad s dg j rt)\<le>b"
  shows "card F\<le>b"
proof -
  let ?W = "\<lambda>(fr::'f,tr::'f list,tf::'f,as::'f list,dg::'f,roots::'f list,final::'f,j::nat).
    length tr=ceil_log clength \<and> length as=length spec \<and> to_nat dg\<le>maxDegree \<and>
    length roots=ceil_log(Suc(to_nat dg)) \<and> j<length roots"
  let ?V = "\<lambda>y. \<not>hash_map_output_collision(channel_for_hash_map(fmupd x y M)) \<and>
    PState adversary_initial_state \<notin>
      hash_map_output_values(channel_for_hash_map(fmupd x y M))"
  let ?C = "\<lambda>y msgs final. ro_absorb_lookup_chain
    (channel_for_hash_map(fmupd x y M)) (PState adversary_initial_state) msgs final"
  let ?messages = "\<lambda>(fr::'f,tr::'f list,tf::'f,as::'f list,dg::'f,roots::'f list,final::'f,j::nat).
    composition_fri_challenge_prefix_messages fr tr tf as dg roots j"
  let ?index = "\<lambda>(fr::'f,tr::'f list,tf::'f,as::'f list,dg::'f,roots::'f list,final::'f,j::nat). j"
  let ?point = "\<lambda>(fr::'f,tr::'f list,tf::'f,as::'f list,dg::'f,roots::'f list,final::'f,j::nat). final"
  let ?B = "\<lambda>y (fr::'f,tr::'f list,tf::'f,as::'f list,dg::'f,roots::'f list,final::'f,j::nat).
    bad(channel_for_hash_map(fmupd x y M))dg j(roots!j)"
  show ?thesis
  proof (rule keyed_certificate_fiber_card_bound[
      where allowed="?W" and valid="?V" and chain="?C" and messages="?messages"
        and index="?index" and point="?point" and tag=CompositionFriChallenge
        and key=x and B="?B"])
    show "\<And>y. y\<in>F \<Longrightarrow> \<exists>c. ?W c \<and> ?V y \<and> ?C y (?messages c) (?point c) \<and>
      x=CompositionFriChallenge (?index c) (?point c) \<and> y\<in>?B y c"
      using decomposition by auto
  next
    show "\<And>i p j q. CompositionFriChallenge i p=CompositionFriChallenge j q \<Longrightarrow> i=j \<and> p=q"
      by simp
  next
    fix v w c
    assume wf: "?W c" and key: "x=CompositionFriChallenge (?index c) (?point c)"
      and chain: "?C v (?messages c) (?point c)"
    obtain fr tr tf as dg roots final j where c: "c=(fr,tr,tf,as,dg,roots,final,j)"
      by (cases c) auto
    have key': "x=CompositionFriChallenge j final" using key by (simp add: c)
    show "?C w (?messages c) (?point c)" using chain unfolding c key'
      by (simp only: case_prod_conv ro_absorb_lookup_chain_composition_fri_challenge_update)
  next
    fix v p a d
    assume valid: "?V v" and a: "?C v a p" and d: "?C v d p"
    show "a=d"
      by (rule ro_absorb_lookup_chain_injective_if_clean_and_no_initial_target)
        (use valid a d in auto)
  next
    fix v w c d
    assume wc: "?W c" and wd: "?W d"
      and kc: "x=CompositionFriChallenge (?index c) (?point c)"
      and kd: "x=CompositionFriChallenge (?index d) (?point d)"
      and index: "?index c=?index d" and msgs: "?messages c=?messages d"
    obtain fr tr tf as dg roots final j where c: "c=(fr,tr,tf,as,dg,roots,final,j)"
      by (cases c) auto
    obtain fr' tr' tf' as' dg' roots' final' j'
      where d: "d=(fr',tr',tf',as',dg',roots',final',j')" by (cases d) auto
    have j: "j=j'" using index by (simp add: c d)
    have messages: "composition_fri_challenge_prefix_messages fr tr tf as dg roots j =
      composition_fri_challenge_prefix_messages fr' tr' tf' as' dg' roots' j"
      using msgs by (simp add: c d j)
    have lengths: "length tr=ceil_log clength" "length tr'=ceil_log clength"
      "length as=length spec" "length as'=length spec"
      using wc wd by (simp_all add: c d)
    have decoded: "dg=dg' \<and> take(Suc j)roots=take(Suc j)roots'"
      by (rule composition_fri_challenge_prefix_messages_degree_roots_eq[
        OF lengths messages])
    have nth: "take(Suc j)roots!j=take(Suc j)roots'!j" using decoded by simp
    have root: "roots!j=roots'!j" using nth wc wd decoded by (simp add: c d j)
    have key: "x=CompositionFriChallenge j final" using kc by (simp add: c)
    show "?B v c=?B w d" using root j decoded update by (simp add: c d key)
  next
    show "\<And>v c. ?W c \<Longrightarrow> finite(?B v c)" by (simp split: prod.splits)
  next
    show "\<And>v c. ?W c \<Longrightarrow> card(?B v c)\<le>b"
      using cap by (auto split: prod.splits)
  qed
qed

end

end
