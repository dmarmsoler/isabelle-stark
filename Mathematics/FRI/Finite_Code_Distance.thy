(*  Title:      Finite_Code_Distance.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Finite_Code_Distance
  imports
  "Complex_Main"
begin

setup \<open>Sign.root_path #> Sign.add_path "Soundness_FRI_Robust_Code_Distance"\<close>

definition code_agreement_indices ::
  "'i set \<Rightarrow> ('i \<Rightarrow> 'a) \<Rightarrow> ('i \<Rightarrow> 'a) \<Rightarrow> 'i set"
where
  "code_agreement_indices I received word =
    {i \<in> I. received i = word i}"

definition code_disagreement_indices ::
  "'i set \<Rightarrow> ('i \<Rightarrow> 'a) \<Rightarrow> ('i \<Rightarrow> 'a) \<Rightarrow> 'i set"
where
  "code_disagreement_indices I received word =
    {i \<in> I. received i \<noteq> word i}"

lemma finite_code_disagreement_indices:
  assumes "finite I"
  shows "finite (code_disagreement_indices I received word)"
  using assms unfolding code_disagreement_indices_def by simp

text \<open>Acceptance survives two decoded replacements except on their explicit
error sets. Library clients supply pointwise consistency and the original radii.\<close>

setup \<open>Sign.root_path #> Sign.add_path "Decoded_Constraint_Agreement"\<close>

lemma two_decodes_subset:
 assumes subset: "A\<subseteq>I"
   and repair: "\<And>i. i\<in>A \<Longrightarrow> t i=dt i \<Longrightarrow> c i=dc i \<Longrightarrow> i\<in>B"
 shows "A\<subseteq>B\<union>code_disagreement_indices I t dt\<union>code_disagreement_indices I c dc"
 using subset repair unfolding code_disagreement_indices_def by auto

lemma two_decodes_card_bound:
 assumes finite: "finite I" and subset: "A\<subseteq>I" and bsub: "B\<subseteq>I"
   and repair: "\<And>i. i\<in>A \<Longrightarrow> t i=dt i \<Longrightarrow> c i=dc i \<Longrightarrow> i\<in>B"
   and base: "card B\<le>b"
 shows "card A\<le>b+card(code_disagreement_indices I t dt)+card(code_disagreement_indices I c dc)"
proof -
 let ?T="code_disagreement_indices I t dt"
 let ?C="code_disagreement_indices I c dc"
 have inclusion: "A\<subseteq>B\<union>?T\<union>?C" by (rule two_decodes_subset[OF subset repair])
 have finite_union: "finite(B\<union>?T\<union>?C)"
   using finite finite_subset[OF bsub finite] by (simp add: finite_code_disagreement_indices)
 have first: "card A\<le>card(B\<union>?T\<union>?C)" by (rule card_mono[OF finite_union inclusion])
 have second: "card(B\<union>?T\<union>?C)\<le>card B+card ?T+card ?C"
   using card_Un_le[of B ?T] card_Un_le[of "B\<union>?T" ?C] by linarith
 show ?thesis using first second base by linarith
qed

lemma two_decodes_radius_bound:
 assumes "finite I" "A\<subseteq>I" "B\<subseteq>I"
   and repair: "\<And>i. i\<in>A \<Longrightarrow> t i=dt i \<Longrightarrow> c i=dc i \<Longrightarrow> i\<in>B"
   and "card B\<le>b" "card(code_disagreement_indices I t dt)\<le>rT"
   "card(code_disagreement_indices I c dc)\<le>rC"
 shows "card A\<le>b+rT+rC"
 using two_decodes_card_bound[where t=t and dt=dt and c=c and dc=dc,
   OF assms(1-5)] assms(6,7) by linarith

lemma decoded_list_member:
 assumes decoder: "decoder\<in>nth`C" and lengths: "\<And>word. word\<in>C \<Longrightarrow> length word=n"
 shows "map decoder [0..<n]\<in>C"
proof -
 obtain word where word: "word\<in>C" "decoder=nth word" using decoder by auto
 have "map decoder [0..<n]=word"
   using lengths[OF word(1)] by (auto simp: word(2) map_nth)
 then show ?thesis using word(1) by simp
qed

lemma disagreement_restrict_card:
 assumes finite: "finite J" and subset: "I\<subseteq>J"
 shows "card(code_disagreement_indices I u v)\<le>card(code_disagreement_indices J u v)"
proof (rule card_mono)
 show "finite(code_disagreement_indices J u v)"
   by (rule finite_code_disagreement_indices[OF finite])
 show "code_disagreement_indices I u v\<subseteq>code_disagreement_indices J u v"
   using subset unfolding code_disagreement_indices_def by auto
qed

lemma decoded_list_error_radius:
 assumes subset: "I\<subseteq>{..<n}"
   and radius: "card(code_disagreement_indices {..<n} received decoder)\<le>r"
 shows "card {i\<in>I. received i\<noteq>map decoder [0..<n]!i}\<le>r"
proof -
 have same: "{i\<in>I. received i\<noteq>map decoder [0..<n]!i} =
   code_disagreement_indices I received decoder"
   using subset unfolding code_disagreement_indices_def by auto
 show ?thesis unfolding same
   using disagreement_restrict_card[where u=received and v=decoder, OF finite_lessThan subset] radius by linarith
qed

setup \<open>Sign.root_path #> Sign.add_path "Soundness_FRI_Robust_Code_Distance"\<close>

end
