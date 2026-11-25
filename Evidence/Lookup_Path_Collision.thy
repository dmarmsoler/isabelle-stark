(*  Title:      Lookup_Path_Collision.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Lookup_Path_Collision
imports "Deterministic_Evidence.Lookup_Path_Transport"
begin

text \<open>The supplied lists record the hash inputs actually used by a successful
path check. Extraction reads this finite evidence and makes no oracle call.\<close>

fun lookup_path_trace where
  "lookup_path_trace leaf node next M i payload [] =
    map_option (\<lambda>root. (root,[leaf payload])) (fmlookup M (leaf payload))"
| "lookup_path_trace leaf node next M i payload (sibling#path) =
    (case lookup_path_trace leaf node next M (next i) payload path of None \<Rightarrow> None
    | Some(child,keys) \<Rightarrow> map_option (\<lambda>root. (root,node i child sibling#keys))
        (fmlookup M (node i child sibling)))"

lemma lookup_path_trace_certificate:
  "lookup_path_certificate leaf node next M root i payload path \<longleftrightarrow>
    (\<exists>keys. lookup_path_trace leaf node next M i payload path = Some(root,keys))"
  by (induction path arbitrary: root i) (auto simp: Option.bind_def split: option.splits prod.splits)

lemma lookup_path_trace_length:
  "lookup_path_trace leaf node next M i payload path = Some(root,keys)
    \<Longrightarrow> length keys = Suc(length path)"
  by (induction path arbitrary: root i keys) (auto split: option.splits prod.splits)

definition lookup_collision where
  "lookup_collision M keys = List.find
    (\<lambda>(x,y). x\<noteq>y \<and> fmlookup M x\<noteq>None \<and> fmlookup M x=fmlookup M y)
    (List.product keys keys)"

lemma lookup_collision_sound:
  assumes "lookup_collision M keys = Some(x,y)"
  shows "x\<in>set keys \<and> y\<in>set keys \<and> x\<noteq>y \<and>
    (\<exists>r. fmlookup M x=Some r \<and> fmlookup M y=Some r)"
  proof -
  from assms obtain i where i: "i < length (List.product keys keys)"
    and pair: "List.product keys keys ! i = (x,y)"
    and good: "case List.product keys keys ! i of (x,y) \<Rightarrow>
      x\<noteq>y \<and> fmlookup M x\<noteq>None \<and> fmlookup M x=fmlookup M y"
    unfolding lookup_collision_def by (auto simp: find_Some_iff; fastforce)
  have mem: "(x,y)\<in>set (List.product keys keys)" using nth_mem[OF i] pair by simp
  show ?thesis using mem good[unfolded pair]
    by (fastforce split: option.splits)
qed

lemma lookup_collision_None:
  "lookup_collision M keys=None \<longleftrightarrow>
    (\<forall>x\<in>set keys. \<forall>y\<in>set keys.
      fmlookup M x\<noteq>None \<longrightarrow> fmlookup M x=fmlookup M y \<longrightarrow> x=y)"
  unfolding lookup_collision_def by (fastforce simp: find_None_iff)

lemma lookup_path_trace_preserve:
  assumes trace: "lookup_path_trace leaf node next M i payload path=Some(root,keys)"
    and agree: "\<And>k. k\<in>set keys \<Longrightarrow> fmlookup N k=fmlookup M k"
  shows "lookup_path_trace leaf node next N i payload path=Some(root,keys)"
  using trace agree
  by (induction path arbitrary: root i keys)
     (auto split: option.splits prod.splits)

definition lookup_path_collision where
  "lookup_path_collision leaf node next M i payload path payload' path' =
    (case lookup_path_trace leaf node next M i payload path of None \<Rightarrow> None
     | Some(root,keys) \<Rightarrow>
       (case lookup_path_trace leaf node next M i payload' path' of None \<Rightarrow> None
        | Some(root',keys') \<Rightarrow> lookup_collision M (keys@keys')))"

lemma lookup_path_collision_sound:
  assumes "lookup_path_collision leaf node next M i d p d' p'=Some(x,y)"
  shows "x\<noteq>y \<and> (\<exists>r. fmlookup M x=Some r \<and> fmlookup M y=Some r)"
  using assms lookup_collision_sound
  unfolding lookup_path_collision_def
  by (fastforce split: option.splits prod.splits)

lemma lookup_path_collision_complete:
  assumes first: "lookup_path_certificate leaf node next M root i d p"
    and second: "lookup_path_certificate leaf node next M root i d' p'"
    and lengths: "length p=length p'"
    and different: "d\<noteq>d'"
    and leaves: "inj leaf"
    and nodes: "\<And>i child sibling child' sibling'.
      node i child sibling=node i child' sibling' \<Longrightarrow> child=child'"
  shows "\<exists>x y. lookup_path_collision leaf node next M i d p d' p'=Some(x,y)"
proof -
  obtain ks where a: "lookup_path_trace leaf node next M i d p=Some(root,ks)"
    using first unfolding lookup_path_trace_certificate by blast
  obtain ls where b: "lookup_path_trace leaf node next M i d' p'=Some(root,ls)"
    using second unfolding lookup_path_trace_certificate by blast
  let ?R = "fmrestrict_set (set(ks@ls)) M"
  have ar: "lookup_path_trace leaf node next ?R i d p=Some(root,ks)"
    by (rule lookup_path_trace_preserve[OF a]) auto
  have br: "lookup_path_trace leaf node next ?R i d' p'=Some(root,ls)"
    by (rule lookup_path_trace_preserve[OF b]) auto
  have not_none: "lookup_collision M (ks@ls)\<noteq>None"
  proof
    assume none: "lookup_collision M (ks@ls)=None"
    have unique: "\<And>x y r. fmlookup ?R x=Some r \<Longrightarrow> fmlookup ?R y=Some r \<Longrightarrow> x=y"
      using none unfolding lookup_collision_None by (auto split: if_splits; blast)
    have ac: "lookup_path_certificate leaf node next ?R root i d p"
      using ar unfolding lookup_path_trace_certificate by blast
    have bc: "lookup_path_certificate leaf node next ?R root i d' p'"
      using br unfolding lookup_path_trace_certificate by blast
    have "d=d'"
      by (rule lookup_path_certificate_unique_payload[OF ac bc lengths])
         (use unique leaves nodes in blast)+
    then show False using different by contradiction
  qed
  show ?thesis using not_none
    unfolding lookup_path_collision_def a b by (cases "lookup_collision M (ks@ls)") auto
qed

lemma lookup_path_trace_domain:
  assumes "lookup_path_trace leaf node next M i d p=Some(root,keys)"
  shows "set keys\<subseteq>fmdom' M"
  using assms
  by (induction p arbitrary: root i keys)
     (auto simp: fmlookup_dom'_iff split: option.splits prod.splits)

lemma lookup_path_collision_footprint:
  assumes "lookup_path_collision leaf node next M i d p d' p'=Some(x,y)"
  obtains ks ls root root' where
    "lookup_path_trace leaf node next M i d p=Some(root,ks)"
    "lookup_path_trace leaf node next M i d' p'=Some(root',ls)"
    "x\<in>set(ks@ls)" "y\<in>set(ks@ls)"
    "length(ks@ls)=length p+length p'+2"
  proof -
  from assms obtain ks ls root root' where
    a: "lookup_path_trace leaf node next M i d p=Some(root,ks)"
    and b: "lookup_path_trace leaf node next M i d' p'=Some(root',ls)"
    and found: "lookup_collision M (ks@ls)=Some(x,y)"
    unfolding lookup_path_collision_def
    by (auto split: option.splits prod.splits)
  have mem: "x\<in>set(ks@ls)" "y\<in>set(ks@ls)"
    using lookup_collision_sound[OF found] by auto
  have len: "length(ks@ls)=length p+length p'+2"
    using lookup_path_trace_length[OF a] lookup_path_trace_length[OF b] by simp
  show thesis by (rule that[OF a b mem len])
qed

lemma lookup_path_trace_pullback_or_target_hit:
  assumes ext: "M\<subseteq>\<^sub>f N"
    and cert: "lookup_path_certificate leaf node next N root i d p"
    and target: "root\<in>B"
    and closed: "\<And>i child sibling parent.
      fmlookup M (node i child sibling)=Some parent \<Longrightarrow> child\<in>B"
  shows "(\<exists>keys. lookup_path_trace leaf node next M i d p=Some(root,keys)) \<or>
    fmap_new_output_hit B M N"
  using lookup_path_pullback_or_target_hit[OF ext cert target closed]
  unfolding lookup_path_trace_certificate .

lemma lookup_path_prefix_agreement_or_collision:
  assumes ext: "M\<subseteq>\<^sub>f N"
    and old: "lookup_path_certificate leaf node next M root i d p"
    and later: "lookup_path_certificate leaf node next N root i d' p'"
    and lengths: "length p=length p'"
    and leaves: "inj leaf"
    and nodes: "\<And>i child sibling child' sibling'.
      node i child sibling=node i child' sibling' \<Longrightarrow> child=child'"
    and target: "root\<in>B"
    and closed: "\<And>i child sibling parent.
      fmlookup M (node i child sibling)=Some parent \<Longrightarrow> child\<in>B"
  shows "d=d' \<or>
    (\<exists>x y. lookup_path_collision leaf node next M i d p d' p'=Some(x,y)) \<or>
    fmap_new_output_hit B M N"
  proof -
  have pull: "lookup_path_certificate leaf node next M root i d' p' \<or>
      fmap_new_output_hit B M N"
    by (rule lookup_path_pullback_or_target_hit[OF ext later target]) (rule closed)
  show ?thesis
  proof (cases "d=d'")
    case True then show ?thesis by simp
  next
    case False
    show ?thesis
    proof (cases "fmap_new_output_hit B M N")
      case True then show ?thesis by simp
    next
      case False
      have later_old: "lookup_path_certificate leaf node next M root i d' p'"
        using pull False by blast
      have "\<exists>x y. lookup_path_collision leaf node next M i d p d' p'=Some(x,y)"
        by (rule lookup_path_collision_complete[OF old later_old lengths _ leaves])
           (use \<open>d\<noteq>d'\<close> nodes in blast)+
      then show ?thesis by blast
    qed
  qed
qed

end
