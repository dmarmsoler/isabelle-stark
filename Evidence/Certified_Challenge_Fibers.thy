(*  Title:      Certified_Challenge_Fibers.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Certified_Challenge_Fibers
  imports
  "Main"
begin

lemma coherent_certificate_fiber_card_bound:
  assumes certificates: "\<And>v. v\<in>F \<Longrightarrow> \<exists>c. C v c \<and> v\<in>B v c"
    and coherence: "\<And>v w c d. v\<in>F \<Longrightarrow> w\<in>F \<Longrightarrow> C v c \<Longrightarrow> C w d \<Longrightarrow> B v c=B w d"
    and finite: "\<And>v c. v\<in>F \<Longrightarrow> C v c \<Longrightarrow> finite(B v c)"
    and cap: "\<And>v c. v\<in>F \<Longrightarrow> C v c \<Longrightarrow> card(B v c)\<le>b"
  shows "card F\<le>b"
proof (cases "F={}")
  case True then show ?thesis by simp
next
  case False
  then obtain v where v: "v\<in>F" by blast
  from certificates[OF v] obtain c where certificate: "C v c" by blast
  have subset: "F\<subseteq>B v c"
  proof
    fix w assume w: "w\<in>F"
    from certificates[OF w] obtain d where d: "C w d" "w\<in>B w d" by blast
    have "B w d=B v c" by (rule coherence[OF w v d(1) certificate])
    then show "w\<in>B v c" using d(2) by simp
  qed
  have "card F\<le>card(B v c)"
    by (rule card_mono[OF finite[OF v certificate] subset])
  also have "...\<le>b" by (rule cap[OF v certificate])
  finally show ?thesis .
qed

lemma keyed_certificate_fiber_card_bound:
  assumes certificates: "\<And>v. v\<in>F \<Longrightarrow> \<exists>c. allowed c \<and> valid v \<and>
      chain v (messages c) (point c) \<and>
      key=tag (index c) (point c) \<and> v\<in>B v c"
    and key_injective: "\<And>i p j q. tag i p=tag j q \<Longrightarrow> i=j \<and> p=q"
    and transport: "\<And>v w c. allowed c \<Longrightarrow> key=tag (index c) (point c) \<Longrightarrow>
      chain v (messages c) (point c) \<Longrightarrow> chain w (messages c) (point c)"
    and unique: "\<And>v p a b. valid v \<Longrightarrow> chain v a p \<Longrightarrow> chain v b p \<Longrightarrow> a=b"
    and bad_congr: "\<And>v w c d. allowed c \<Longrightarrow> allowed d \<Longrightarrow>
      key=tag (index c) (point c) \<Longrightarrow> key=tag (index d) (point d) \<Longrightarrow>
      index c=index d \<Longrightarrow> messages c=messages d \<Longrightarrow> B v c=B w d"
    and finite: "\<And>v c. allowed c \<Longrightarrow> finite(B v c)"
    and cap: "\<And>v c. allowed c \<Longrightarrow> card(B v c)\<le>b"
  shows "card F\<le>b"
proof -
  let ?C = "\<lambda>v c. allowed c \<and> valid v \<and> chain v (messages c) (point c) \<and>
    key=tag (index c) (point c)"
  show ?thesis
  proof (rule coherent_certificate_fiber_card_bound[where C="?C" and B=B])
    show "\<And>v. v\<in>F \<Longrightarrow> \<exists>c. ?C v c \<and> v\<in>B v c"
      using certificates by blast
  next
    fix v w c d
    assume "v\<in>F" "w\<in>F" and c: "?C v c" and d: "?C w d"
    have indices: "index c=index d \<and> point c=point d"
      by (rule key_injective) (use c d in auto)
    have reference: "chain w (messages c) (point c)"
      by (rule transport) (use c in auto)
    have texts: "messages c=messages d"
      by (rule unique[where v=w and p="point d"])
        (use d reference indices in auto)
    show "B v c=B w d"
      by (rule bad_congr) (use c d indices texts in auto)
  next
    show "\<And>v c. v\<in>F \<Longrightarrow> ?C v c \<Longrightarrow> finite(B v c)"
      using finite by blast
  next
    show "\<And>v c. v\<in>F \<Longrightarrow> ?C v c \<Longrightarrow> card(B v c)\<le>b"
      using cap by blast
  qed
qed

text \<open>Functional evidence controls an existential union. Finite indexed unions
then accumulate the local caps using the native finite-set laws.\<close>

lemma functional_evidence_union_card_bound:
 assumes unique: "\<And>x y. x\<in>E \<Longrightarrow> y\<in>E \<Longrightarrow> x=y"
   and finite: "\<And>x. x\<in>E \<Longrightarrow> finite (F x)"
   and cap: "\<And>x. x\<in>E \<Longrightarrow> card (F x)\<le>b"
 shows "card (\<Union>x\<in>E. F x)\<le>b"
proof (rule coherent_certificate_fiber_card_bound[where C="\<lambda>_ x. x\<in>E" and B="\<lambda>_ x. F x"])
 show "\<And>v. v\<in>(\<Union>x\<in>E. F x) \<Longrightarrow> \<exists>x. x\<in>E \<and> v\<in>F x" by auto
 show "\<And>v w x y. v\<in>(\<Union>x\<in>E. F x) \<Longrightarrow> w\<in>(\<Union>x\<in>E. F x) \<Longrightarrow>
   x\<in>E \<Longrightarrow> y\<in>E \<Longrightarrow> F x=F y" using unique by blast
 show "\<And>v x. v\<in>(\<Union>x\<in>E. F x) \<Longrightarrow> x\<in>E \<Longrightarrow> finite (F x)" using finite by blast
 show "\<And>v x. v\<in>(\<Union>x\<in>E. F x) \<Longrightarrow> x\<in>E \<Longrightarrow> card (F x)\<le>b" using cap by blast
qed

lemma indexed_union_card_bound:
 assumes finite: "finite I"
   and cap: "\<And>i. i\<in>I \<Longrightarrow> card (F i)\<le>b i"
 shows "card (\<Union>i\<in>I. F i)\<le>(\<Sum>i\<in>I. b i)"
 by (rule order_trans[OF card_UN_le[OF finite]]) (rule sum_mono[OF cap])


lemma card_bounded_pair_union:
  fixes A :: "'a set" and B :: "'b set" and C :: "'a \<Rightarrow> 'b \<Rightarrow> 'c set"
  assumes finite_A: "finite A"
    and finite_B: "finite B"
    and finite_C: "\<And>a b. a \<in> A \<Longrightarrow> b \<in> B \<Longrightarrow> finite (C a b)"
    and local: "\<And>a b. a \<in> A \<Longrightarrow> b \<in> B \<Longrightarrow> card (C a b) \<le> 1"
  shows "card (\<Union>a \<in> A. \<Union>b \<in> B. C a b) \<le> card A * card B"
proof -
  have "card (\<Union>a \<in> A. \<Union>b \<in> B. C a b) \<le>
      (\<Sum>a \<in> A. \<Sum>b \<in> B. 1)"
    by (rule indexed_union_card_bound[OF finite_A])
      (rule indexed_union_card_bound[OF finite_B]; use local in blast)
  then show ?thesis using finite_A finite_B by simp
qed

end
