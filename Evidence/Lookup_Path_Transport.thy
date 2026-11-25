(*  Title:      Lookup_Path_Transport.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Lookup_Path_Transport
  imports
  "Deterministic_Evidence.Finite_Map_Evidence"
begin

definition fmap_new_output_hit :: "'v set \<Rightarrow> ('k,'v) fmap \<Rightarrow> ('k,'v) fmap \<Rightarrow> bool" where
  "fmap_new_output_hit B M N \<longleftrightarrow>
    (\<exists>key answer. fmlookup M key=None \<and> fmlookup N key=Some answer \<and> answer\<in>B)"

lemma fmlookup_pullback_if_no_new_output_hit:
  assumes ext: "M \<subseteq>\<^sub>f N" and no_hit: "\<not>fmap_new_output_hit B M N"
    and lookup: "fmlookup N key=Some answer" and target: "answer\<in>B"
  shows "fmlookup M key=Some answer"
  using assms unfolding fmap_new_output_hit_def
  by (rule fmap_lookup_pullback[unfolded fmap_new_output_def])

fun lookup_path_certificate ::
  "('d \<Rightarrow> 'k) \<Rightarrow> ('i \<Rightarrow> 'v \<Rightarrow> 's \<Rightarrow> 'k) \<Rightarrow> ('i \<Rightarrow> 'i) \<Rightarrow>
    ('k,'v) fmap \<Rightarrow> 'v \<Rightarrow> 'i \<Rightarrow> 'd \<Rightarrow> 's list \<Rightarrow> bool" where
  "lookup_path_certificate leaf node next M root index payload [] \<longleftrightarrow>
    fmlookup M (leaf payload)=Some root"
| "lookup_path_certificate leaf node next M root index payload (sibling#path) \<longleftrightarrow>
    (\<exists>child. lookup_path_certificate leaf node next M child (next index) payload path \<and>
      fmlookup M (node index child sibling)=Some root)"

lemma lookup_path_pullback_or_target_hit:
  assumes ext: "M \<subseteq>\<^sub>f N"
    and bound: "lookup_path_certificate leaf node next N root index payload path"
    and target: "root\<in>B"
    and closed: "\<And>index child sibling parent.
      fmlookup M (node index child sibling)=Some parent \<Longrightarrow> child\<in>B"
  shows "lookup_path_certificate leaf node next M root index payload path \<or>
    fmap_new_output_hit B M N"
proof (cases "fmap_new_output_hit B M N")
  case True
  then show ?thesis by simp
next
  case False
  have "lookup_path_certificate leaf node next M root index payload path"
    using bound target
  proof (induction path arbitrary: root index)
    case Nil
    have lookup: "fmlookup N (leaf payload)=Some root" using Nil.prems(1) by simp
    have old: "fmlookup M (leaf payload)=Some root"
      by (rule fmlookup_pullback_if_no_new_output_hit[OF ext False lookup Nil.prems(2)])
    show ?case using old by simp
  next
    case (Cons sibling path)
    from Cons.prems(1) obtain child where
      child: "lookup_path_certificate leaf node next N child (next index) payload path"
      and lookup: "fmlookup N (node index child sibling)=Some root" by auto
    have old: "fmlookup M (node index child sibling)=Some root"
      by (rule fmlookup_pullback_if_no_new_output_hit[OF ext False lookup Cons.prems(2)])
    have child_target: "child\<in>B" by (rule closed[OF old])
    have child_old: "lookup_path_certificate leaf node next M child (next index) payload path"
      by (rule Cons.IH[OF child child_target])
    show ?case using old child_old by auto
  qed
  then show ?thesis by simp
qed

lemma lookup_path_certificate_preserve:
  assumes cert: "lookup_path_certificate leaf node next M root index payload path"
    and leaves: "\<And>d answer. fmlookup M (leaf d)=Some answer \<Longrightarrow>
      fmlookup N (leaf d)=Some answer"
    and nodes: "\<And>i child sibling answer. fmlookup M (node i child sibling)=Some answer \<Longrightarrow>
      fmlookup N (node i child sibling)=Some answer"
  shows "lookup_path_certificate leaf node next N root index payload path"
  using cert by (induction path arbitrary: root index) (auto intro: leaves nodes)

lemma lookup_path_certificate_unique_payload:
  assumes first: "lookup_path_certificate leaf node next M root index payload path"
    and second: "lookup_path_certificate leaf node next M root index payload' path'"
    and lengths: "length path=length path'"
    and outputs: "\<And>k k' answer. fmlookup M k=Some answer \<Longrightarrow>
      fmlookup M k'=Some answer \<Longrightarrow> k=k'"
    and leaves: "inj leaf"
    and nodes: "\<And>i child sibling child' sibling'.
      node i child sibling=node i child' sibling' \<Longrightarrow> child=child'"
  shows "payload=payload'"
  using first second lengths
proof (induction path arbitrary: path' root index)
  case Nil
  then have path': "path'=[]" by simp
  have eq: "leaf payload=leaf payload'"
    by (rule outputs) (use Nil.prems path' in auto)
  show ?case by (rule injD[OF leaves eq])
next
  case (Cons sibling path)
  from Cons.prems(3) obtain sibling' tail where path': "path'=sibling'#tail"
    and lengths: "length path=length tail" by (cases path') auto
  from Cons.prems(1) obtain child where
    child: "lookup_path_certificate leaf node next M child (next index) payload path"
    and lookup: "fmlookup M (node index child sibling)=Some root" by auto
  from Cons.prems(2) obtain child' where
    child': "lookup_path_certificate leaf node next M child' (next index) payload' tail"
    and lookup': "fmlookup M (node index child' sibling')=Some root"
    unfolding path' by auto
  have keys: "node index child sibling=node index child' sibling'"
    by (rule outputs[OF lookup lookup'])
  have children: "child=child'" by (rule nodes[OF keys])
  show ?case by (rule Cons.IH[OF child _ lengths]) (use child' children in simp)
qed

lemma lookup_path_certificate_map_leaf:
  "lookup_path_certificate id node next M root idx (leaf d) path \<longleftrightarrow>
    lookup_path_certificate leaf node next M root idx d path"
  by (induction path arbitrary: root idx) auto

end
