(*  Title:      Supported_State_Iteration.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Supported_State_Iteration
  imports
  "HOL-Probability.SPMF"
begin

lemma finite_spmf_iff: "finite (set_pmf p) \<longleftrightarrow> finite (set_spmf p)"
proof
  assume fin: "finite (set_pmf p)"
  have "set_spmf p \<subseteq> the ` set_pmf p" by (force simp: in_set_spmf)
  then show "finite (set_spmf p)" by (rule finite_subset) (simp add: fin)
next
  assume fin: "finite (set_spmf p)"
  have "set_pmf p \<subseteq> insert None (Some ` set_spmf p)"
    by (intro subsetI; rename_tac z; case_tac z; auto simp: in_set_spmf)
  then show "finite (set_pmf p)" by (rule finite_subset) (simp add: fin)
qed

primrec spmf_state_fold ::
  "('x \<Rightarrow> 'a \<Rightarrow> 's \<Rightarrow> ('a \<times> 's) spmf) \<Rightarrow> 'x list \<Rightarrow> 'a \<Rightarrow> 's \<Rightarrow> ('a \<times> 's) spmf" where
  "spmf_state_fold step [] a s = return_spmf (a,s)"
| "spmf_state_fold step (x#xs) a s =
    bind_spmf (step x a s) (\<lambda>(b,t). spmf_state_fold step xs b t)"

lemma spmf_state_fold_preserves:
  assumes run: "(b,t)\<in>set_spmf (spmf_state_fold step xs a s)"
    and one: "\<And>x a b s t. x\<in>set xs \<Longrightarrow> (b,t)\<in>set_spmf (step x a s) \<Longrightarrow> V s \<Longrightarrow> V t"
    and initial: "V s"
  shows "V t"
  using run one initial
proof (induction xs arbitrary: a s)
  case Nil then show ?case by simp
next
  case (Cons x xs)
  from Cons.prems(1) obtain c u where head: "(c,u)\<in>set_spmf (step x a s)"
    and tail: "(b,t)\<in>set_spmf (spmf_state_fold step xs c u)" by (auto simp: set_bind_spmf split_def)
  have vu: "V u" by (rule Cons.prems(2)[OF _ head Cons.prems(3)]) simp
  show ?case
    by (rule Cons.IH[OF tail _ vu]) (use Cons.prems(2) in \<open>meson set_subset_Cons subsetD\<close>)
qed

lemma spmf_state_fold_first_evidence:
  assumes run: "(b,t)\<in>set_spmf (spmf_state_fold step (x#xs) a s)"
    and one: "\<And>b u. (b,u)\<in>set_spmf (step x a s) \<Longrightarrow> \<exists>w. P b u w \<and> valid w u"
    and persist: "\<And>x a b s t w. x\<in>set xs \<Longrightarrow> (b,t)\<in>set_spmf (step x a s) \<Longrightarrow>
      valid w s \<Longrightarrow> valid w t"
  obtains w c u where "(c,u)\<in>set_spmf (step x a s)"
    "(b,t)\<in>set_spmf (spmf_state_fold step xs c u)" "P c u w" "valid w t"
proof -
  from run obtain c u where head: "(c,u)\<in>set_spmf (step x a s)"
    and tail: "(b,t)\<in>set_spmf (spmf_state_fold step xs c u)" by (auto simp: set_bind_spmf split_def)
  from one[OF head] obtain w where p: "P c u w" and v: "valid w u" by blast
  have "valid w t"
    by (rule spmf_state_fold_preserves[OF tail, where V="valid w"])
      (use persist v in auto)
  then show thesis by (rule that[OF head tail p])
qed

text \<open>Prefix evidence for supported recursive runs. Clients establish one-step
state/counter and final-state observation obligations; no independence or
losslessness premise is required. This is a support rule, not a distribution equality.\<close>

lemma spmf_recursive_prefix_evidence:
  fixes program :: "nat \<Rightarrow> nat \<Rightarrow> 'b list \<Rightarrow> 's \<Rightarrow> (('r list \<times> 'b list) \<times> 's) spmf"
    and observe :: "'s \<Rightarrow> 'p" and counter :: "'s \<Rightarrow> nat"
    and chain :: "'s \<Rightarrow> 'p \<Rightarrow> 'r list \<Rightarrow> 'p \<Rightarrow> bool"
    and lookup :: "'s \<Rightarrow> nat \<Rightarrow> 'p \<Rightarrow> 'b \<Rightarrow> bool"
  assumes zero: "\<And>i bs s roots bs' t.
      ((roots,bs'),t) \<in> set_spmf (program i 0 bs s) \<Longrightarrow> roots=[] \<and> bs'=bs"
    and step: "\<And>i n bs s roots bs' t.
      i + Suc n \<le> K \<Longrightarrow> ((roots,bs'),t) \<in> set_spmf (program i (Suc n) bs s) \<Longrightarrow>
      \<exists>r b u tail. roots=r#tail \<and> counter u=Suc(counter s) \<and>
        ((tail,bs'),t) \<in> set_spmf (program (Suc i) n (bs@[b]) u) \<and>
        chain t (observe s) [r] (observe u) \<and> lookup t (counter s) (observe u) b"
    and append: "\<And>t p rs q ss z. chain t p rs q \<Longrightarrow> chain t q ss z \<Longrightarrow> chain t p (rs@ss) z"
    and run: "((roots,bs'),t) \<in> set_spmf (program i n bs s)"
    and bound: "i+n \<le> K"
  shows "\<exists>sampled. bs'=bs@sampled \<and> length roots=n \<and> length sampled=n \<and>
    (\<forall>j<n. \<exists>final. chain t (observe s) (take (Suc j) roots) final \<and>
      lookup t (counter s+j) final (sampled!j))"
  using run bound
proof (induction n arbitrary: i bs s roots bs' t)
  case 0
  have shape: "roots=[] \<and> bs'=bs" by (rule zero[OF "0.prems"(1)])
  show ?case using shape by auto
next
  case (Suc n)
  from step[OF Suc.prems(2) Suc.prems(1)] obtain r b u tail where
    roots: "roots=r#tail" and counter: "counter u=Suc(counter s)"
    and tail: "((tail,bs'),t) \<in> set_spmf (program (Suc i) n (bs@[b]) u)"
    and head_chain: "chain t (observe s) [r] (observe u)"
    and head_lookup: "lookup t (counter s) (observe u) b" by blast
  have tail_bound: "Suc i+n \<le> K" using Suc.prems(2) by simp
  from Suc.IH[OF tail tail_bound] obtain sampled where
    bs: "bs'=(bs@[b])@sampled" and length_tail: "length tail=n"
    and length_sampled: "length sampled=n"
    and prefixes: "\<forall>j<n. \<exists>final. chain t (observe u) (take (Suc j) tail) final \<and>
      lookup t (counter u+j) final (sampled!j)" by blast
  have prefixes': "\<forall>j<Suc n. \<exists>final.
    chain t (observe s) (take (Suc j) (r#tail)) final \<and>
      lookup t (counter s+j) final ((b#sampled)!j)"
  proof (intro allI impI)
    fix j assume j: "j<Suc n"
    show "\<exists>final. chain t (observe s) (take (Suc j) (r#tail)) final \<and>
      lookup t (counter s+j) final ((b#sampled)!j)"
    proof (cases j)
      case 0
      show ?thesis using head_chain head_lookup 0 by auto
    next
      case (Suc k)
      have k: "k<n" using j Suc by simp
      from prefixes k obtain final where
        tail_chain: "chain t (observe u) (take (Suc k) tail) final"
        and tail_lookup: "lookup t (counter u+k) final (sampled!k)" by blast
      have joined: "chain t (observe s) ([r]@take (Suc k) tail) final"
        by (rule append[OF head_chain tail_chain])
      show ?thesis using joined tail_lookup counter Suc by auto
    qed
  qed
  show ?case
    by (rule exI[of _ "b#sampled"])
       (use bs roots length_tail length_sampled prefixes' in simp)
qed

text \<open>A finite supported run supplies a trajectory of actual intermediate
configurations. The relation parameters express decomposition only; clients
still prove their concrete one-step and final-state evidence. No distribution
or independence claim follows merely from the existence of this trajectory.\<close>

lemma indexed_run_trajectory:
  assumes zero: "\<And>i c r. run i 0 c r \<Longrightarrow> terminal c r"
    and step: "\<And>i n c r. run i (Suc n) c r \<Longrightarrow>
      \<exists>d. edge i c d \<and> run (Suc i) n d r"
    and run: "run i n c r"
  obtains path where "path 0=c" "terminal (path n) r"
    "\<And>j. j<n \<Longrightarrow> edge (i+j) (path j) (path (Suc j))"
proof -
  have "\<exists>path. path 0=c \<and> terminal (path n) r \<and>
      (\<forall>j<n. edge (i+j) (path j) (path (Suc j)))"
    using run
  proof (induction n arbitrary: i c)
    case 0
    show ?case using zero[OF "0.prems"] by (intro exI[of _ "\<lambda>_. c"]) simp
  next
    case (Suc n)
    obtain d where head: "edge i c d" and tail: "run (Suc i) n d r"
      using step[OF Suc.prems] by blast
    obtain path where first: "path 0=d" and last: "terminal (path n) r"
      and edges: "\<forall>j<n. edge (Suc i+j) (path j) (path (Suc j))"
      using Suc.IH[OF tail] by blast
    show ?case
      by (intro exI[of _ "\<lambda>j. case j of 0 \<Rightarrow> c | Suc k \<Rightarrow> path k"])
        (use head first last edges in \<open>auto split: nat.splits\<close>)
  qed
  then show thesis using that by blast
qed

lemma finite_trajectory_transitive:
  fixes path :: "nat \<Rightarrow> 'a"
  assumes refl: "\<And>x. R x x"
    and trans: "\<And>x y z. R x y \<Longrightarrow> R y z \<Longrightarrow> R x z"
    and edges: "\<And>j. j<n \<Longrightarrow> R (path j) (path (Suc j))"
    and jk: "j\<le>k" and bound: "k\<le>n"
  shows "R (path j) (path k)"
  using jk bound
proof (induction k arbitrary: j)
  case 0 then show ?case by (simp add: refl)
next
  case (Suc k)
  show ?case
  proof (cases "j=Suc k")
    case True then show ?thesis by (simp add: refl)
  next
    case False
    have "R (path j) (path k)" by (rule Suc.IH) (use Suc.prems False in auto)
    moreover have "R (path k) (path (Suc k))" by (rule edges) (use Suc.prems in simp)
    ultimately show ?thesis by (rule trans)
  qed
qed

lemma finite_concat_chain:
  assumes steps: "\<And>j. j<n \<Longrightarrow> F j = piece j @ F (Suc j)"
  shows "F 0 = concat (map piece [0..<n]) @ F n"
  using steps
proof (induction n)
  case 0 then show ?case by simp
next
  case (Suc n)
  have prefix: "F 0=concat (map piece [0..<n]) @ F n" by (rule Suc.IH) (use Suc.prems in simp)
  show ?case using prefix Suc.prems[of n] by simp
qed
lemma spmf_state_fold_trajectory:
  assumes outcome: "(b,t)\<in>set_spmf (spmf_state_fold step xs a s)"
  obtains path where "path 0=(a,s)" "path (length xs)=(b,t)"
    "\<And>j. j<length xs \<Longrightarrow>
      path (Suc j)\<in>set_spmf (step (xs!j) (fst (path j)) (snd (path j)))"
proof -
  let ?run="\<lambda>i n c r. i+n\<le>length xs \<and>
    r\<in>set_spmf (spmf_state_fold step (take n (drop i xs)) (fst c) (snd c))"
  let ?edge="\<lambda>i c d. d\<in>set_spmf (step (xs!i) (fst c) (snd c))"
  have zero: "?run i 0 c r \<Longrightarrow> c=r" for i c r by auto
  have successor: "\<exists>d. ?edge i c d \<and> ?run (Suc i) n d r"
    if run: "?run i (Suc n) c r" for i n c r
  proof -
    have bound: "i<length xs" using run by simp
    have drop: "drop i xs=xs!i#drop (Suc i) xs" by (rule Cons_nth_drop_Suc[OF bound, symmetric])
    obtain d where head: "?edge i c d"
      and tail: "r\<in>set_spmf (spmf_state_fold step (take n (drop (Suc i) xs)) (fst d) (snd d))"
      using run unfolding drop by (auto simp: set_bind_spmf split: prod.splits)
    show ?thesis using head tail run by (intro exI[of _ d]) auto
  qed
  have initial: "?run 0 (length xs) (a,s) (b,t)" using outcome by simp
  obtain path where "path 0=(a,s)" "path (length xs)=(b,t)"
    "\<And>j. j<length xs \<Longrightarrow> ?edge j (path j) (path (Suc j))"
    by (rule indexed_run_trajectory[where run="?run" and terminal="(=)" and edge="?edge",
      OF zero successor initial]) simp_all
  then show thesis using that by blast
qed

end
