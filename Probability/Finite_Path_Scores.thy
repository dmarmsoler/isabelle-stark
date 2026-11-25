(*  Title:      Finite_Path_Scores.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Finite_Path_Scores
  imports "Evidence_Probability.Replay_Mixtures"
begin

text \<open>Finite path scores use native uniform PMF averages. A missing transition
contributes the existing power envelope; it does not denote SPMF failure.
The historical namespace preserves all original constants and theorem names.\<close>

setup \<open>Sign.root_path #> Sign.add_path "Soundness_FRI_Weighted_Long_Paths"\<close>

definition lpw_mean :: "('a::finite \<Rightarrow> ennreal) \<Rightarrow> ennreal" where
  "lpw_mean f = nn_integral (measure_pmf (pmf_of_set UNIV)) f"

lemma lpw_mean_const [simp]: "lpw_mean (\<lambda>x::'a::finite. c) = c"
  by (simp add: lpw_mean_def)

lemma lpw_mean_mono:
  "(\<And>x. f x \<le> g x) \<Longrightarrow> lpw_mean f \<le> lpw_mean g"
  unfolding lpw_mean_def by (rule nn_integral_mono) auto

lemma lpw_mean_scale:
  "lpw_mean (\<lambda>x. c * f x) = c * lpw_mean f"
  by (simp add: lpw_mean_def nn_integral_cmult)

lemma lpw_mean_swap:
  "lpw_mean (\<lambda>x. lpw_mean (\<lambda>y. f x y)) =
   lpw_mean (\<lambda>y. lpw_mean (\<lambda>x. f x y))"
  unfolding lpw_mean_def by (rule pmf_nn_integral_swap)

fun lpw_score ::
  "('a::finite set) \<Rightarrow> ennreal \<Rightarrow> (nat \<times> 'v \<Rightarrow> 'a \<Rightarrow> 'v option) \<Rightarrow>
   (nat \<times> 'v \<Rightarrow> 'a option) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'v \<Rightarrow> ennreal" where
  "lpw_score S p D X 0 i v = 1"
| "lpw_score S p D X (Suc n) i v =
   (let c = \<lambda>x. if x\<in>S then
       (case D (i,v) x of None \<Rightarrow> p^n | Some w \<Rightarrow> lpw_score S p D X n (Suc i) w)
     else 0
    in case X (i,v) of None \<Rightarrow> lpw_mean c | Some x \<Rightarrow> c x)"

lemma lpw_score_cong:
  assumes "\<And>j w. i\<le>j \<Longrightarrow> X (j,w)=Y (j,w)"
  shows "lpw_score S p D X n i v = lpw_score S p D Y n i v"
  using assms
proof (induction n arbitrary: i v)
  case 0
  then show ?case by simp
next
  case (Suc n)
  have here: "X (i,v)=Y (i,v)" by (rule Suc.prems) simp
  have tail: "\<And>w. lpw_score S p D X n (Suc i) w =
      lpw_score S p D Y n (Suc i) w"
    by (rule Suc.IH) (use Suc.prems in auto)
  have tails: "lpw_score S p D X n (Suc i) = lpw_score S p D Y n (Suc i)"
    by (rule ext, rule tail)
  show ?case by (simp only: lpw_score.simps here tails)
qed

lemma lpw_score_update_before:
  assumes "k<i"
  shows "lpw_score S p D (X((k,w):=Some x)) n i v = lpw_score S p D X n i v"
  by (rule lpw_score_cong) (use assms in auto)

lemma lpw_mean_eval:
  "lpw_mean (\<lambda>z. case opt of None \<Rightarrow> lpw_mean (f z) | Some x \<Rightarrow> f z x) =
   (case opt of None \<Rightarrow> lpw_mean (\<lambda>x. lpw_mean (\<lambda>z. f z x)) | Some x \<Rightarrow> lpw_mean (\<lambda>z. f z x))"
  proof (cases opt)
  case None
  show ?thesis unfolding None option.case
    using lpw_mean_swap[of f] .
next
  case (Some x)
  then show ?thesis by simp
qed

lemma lpw_score_fresh_average:
  assumes fresh: "X (k,w)=None"
  shows "lpw_mean (\<lambda>x. lpw_score S p D (X((k,w):=Some x)) n i v) =
    lpw_score S p D X n i v"
proof (induction n arbitrary: i v)
  case 0
  then show ?case by simp
next
  case (Suc n)
  show ?case
  proof (cases "(k,w)=(i,v)")
    case True
    have tail: "\<And>x z. lpw_score S p D (X((k,w):=Some x)) n (Suc i) z =
        lpw_score S p D X n (Suc i) z"
      by (rule lpw_score_update_before) (use True in auto)
    have tails: "\<And>x. lpw_score S p D (X((k,w):=Some x)) n (Suc i) =
        lpw_score S p D X n (Suc i)"
      by (rule ext, rule tail)
    show ?thesis
      apply (simp only: lpw_score.simps Let_def tails)
      using fresh True by simp
  next
    case False
    have here: "\<And>x. (X((k,w):=Some x)) (i,v)=X(i,v)"
      using False by auto
    have point: "\<And>y. lpw_mean (\<lambda>x. if y\<in>S then
        (case D(i,v) y of None \<Rightarrow> p^n |
         Some z \<Rightarrow> lpw_score S p D (X((k,w):=Some x)) n (Suc i) z) else 0) =
        (if y\<in>S then (case D(i,v) y of None \<Rightarrow> p^n |
         Some z \<Rightarrow> lpw_score S p D X n (Suc i) z) else 0)"
      proof -
      fix y
      show "lpw_mean (\<lambda>x. if y\<in>S then
        (case D(i,v) y of None \<Rightarrow> p^n |
         Some z \<Rightarrow> lpw_score S p D (X((k,w):=Some x)) n (Suc i) z) else 0) =
        (if y\<in>S then (case D(i,v) y of None \<Rightarrow> p^n |
         Some z \<Rightarrow> lpw_score S p D X n (Suc i) z) else 0)"
        by (cases "y\<in>S"; cases "D(i,v) y") (simp_all add: Suc.IH)
    qed
    show ?thesis
      by (simp only: lpw_score.simps Let_def here lpw_mean_eval point)
  qed
qed

definition lpw_mass :: "'a::finite set \<Rightarrow> ennreal" where
  "lpw_mass S = lpw_mean (\<lambda>x. if x\<in>S then 1 else 0)"

lemma lpw_mean_indicator_weight:
  "lpw_mean (\<lambda>x. if x\<in>S then c else 0) = lpw_mass S * c"
proof -
  have point: "\<And>x. (if x\<in>S then c else 0) = c * (if x\<in>S then 1 else 0)"
    by simp
  show ?thesis by (simp only: point lpw_mean_scale lpw_mass_def mult.commute)
qed

lemma lpw_mass_card:
  "lpw_mass (S::'a::finite set) = ennreal(real(card S)/real(CARD('a)))"
  unfolding lpw_mass_def lpw_mean_def
  by (simp add: nn_integral_pmf_of_set sum.If_cases divide_ennreal ennreal_of_nat_eq_real_of_nat)

lemma lpw_select_mono:
  assumes "\<And>x. f x\<le>g x"
  shows "(case opt of None \<Rightarrow> lpw_mean f | Some x \<Rightarrow> f x) \<le>
    (case opt of None \<Rightarrow> lpw_mean g | Some x \<Rightarrow> g x)"
  using assms by (cases opt) (auto intro: lpw_mean_mono)

lemma lpw_score_virgin_region:
  assumes mass: "lpw_mass S\<le>p"
    and empty: "\<And>j w. w\<in>V \<Longrightarrow> X(j,w)=None"
    and closed: "\<And>j v x w. v\<in>V \<Longrightarrow> D(j,v) x=Some w \<Longrightarrow> w\<in>V"
    and vertex: "v\<in>V"
  shows "lpw_score S p D X n i v \<le> p^n"
  using vertex
proof (induction n arbitrary: i v)
  case 0
  then show ?case by simp
next
  case (Suc n)
  have raw: "\<And>x. (if x\<in>S then
      (case D(i,v) x of None \<Rightarrow> p^n | Some w \<Rightarrow> lpw_score S p D X n (Suc i) w)
      else 0) \<le> (if x\<in>S then p^n else 0)"
  proof -
    fix x
    show "(if x\<in>S then
      (case D(i,v) x of None \<Rightarrow> p^n | Some w \<Rightarrow> lpw_score S p D X n (Suc i) w)
      else 0) \<le> (if x\<in>S then p^n else 0)"
      by (cases "x\<in>S"; cases "D(i,v) x")
        (auto intro: Suc.IH closed[OF Suc.prems])
  qed
  have avg: "lpw_mean (\<lambda>x. if x\<in>S then
      (case D(i,v) x of None \<Rightarrow> p^n | Some w \<Rightarrow> lpw_score S p D X n (Suc i) w)
      else 0) \<le> lpw_mean (\<lambda>x. if x\<in>S then p^n else 0)"
    by (rule lpw_mean_mono, rule raw)
  have "lpw_score S p D X (Suc n) i v \<le> lpw_mass S*p^n"
    unfolding lpw_score.simps Let_def empty[OF Suc.prems] option.case
    using avg by (simp only: lpw_mean_indicator_weight)
  also have "... \<le> p*p^n" by (rule mult_right_mono[OF mass]) simp
  finally show ?case by simp
qed

lemma lpw_score_new_routes:
  assumes mass: "lpw_mass S\<le>p"
    and keep: "\<And>key x w. D key x=Some w \<Longrightarrow> E key x=Some w"
    and added: "\<And>key x w. D key x=None \<Longrightarrow> E key x=Some w \<Longrightarrow> w\<in>V"
    and empty: "\<And>j w. w\<in>V \<Longrightarrow> X(j,w)=None"
    and closed: "\<And>j v x w. v\<in>V \<Longrightarrow> E(j,v) x=Some w \<Longrightarrow> w\<in>V"
  shows "lpw_score S p E X n i v \<le> lpw_score S p D X n i v"
proof (induction n arbitrary: i v)
  case 0
  then show ?case by simp
next
  case (Suc n)
  have child: "\<And>x. (case E(i,v) x of None \<Rightarrow> p^n |
      Some w \<Rightarrow> lpw_score S p E X n (Suc i) w) \<le>
      (case D(i,v) x of None \<Rightarrow> p^n |
      Some w \<Rightarrow> lpw_score S p D X n (Suc i) w)"
  proof -
    fix x
    show "(case E(i,v) x of None \<Rightarrow> p^n |
      Some w \<Rightarrow> lpw_score S p E X n (Suc i) w) \<le>
      (case D(i,v) x of None \<Rightarrow> p^n |
      Some w \<Rightarrow> lpw_score S p D X n (Suc i) w)"
    proof (cases "D(i,v) x")
      case None
      show ?thesis
      proof (cases "E(i,v) x")
        case None
        then show ?thesis using \<open>D(i,v) x=None\<close> by simp
      next
        case (Some w)
        have "w\<in>V" by (rule added[OF None Some])
        have "lpw_score S p E X n (Suc i) w \<le> p^n"
          by (rule lpw_score_virgin_region[where V=V])
             (use mass empty closed \<open>w\<in>V\<close> in auto)
        then show ?thesis by (simp add: None Some)
      qed
    next
      case (Some w)
      have "E(i,v) x=Some w" by (rule keep[OF Some])
      then show ?thesis using Suc.IH[of "Suc i" w] by (simp add: Some)
    qed
  qed
  show ?case
    unfolding lpw_score.simps Let_def
    by (rule lpw_select_mono) (use child in auto)
qed

fun lpw_accept ::
  "'a::finite set \<Rightarrow> (nat \<times> 'v \<Rightarrow> 'a \<Rightarrow> 'v option) \<Rightarrow>
   (nat \<times> 'v \<Rightarrow> 'a option) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'v \<Rightarrow> bool" where
  "lpw_accept S D X 0 i v = True"
| "lpw_accept S D X (Suc n) i v =
   (\<exists>x. X(i,v)=Some x \<and> x\<in>S \<and>
     (n=0 \<or> (\<exists>w. D(i,v) x=Some w \<and> lpw_accept S D X n (Suc i) w)))"

lemma lpw_accept_score:
  assumes "lpw_accept S D X n i v"
  shows "lpw_score S p D X n i v = 1"
  using assms
proof (induction n arbitrary: i v)
  case 0
  then show ?case by simp
next
  case (Suc n)
  obtain x where query: "X(i,v)=Some x" and good: "x\<in>S"
    and rest: "n=0 \<or> (\<exists>w. D(i,v) x=Some w \<and> lpw_accept S D X n (Suc i) w)"
    using Suc.prems by auto
  show ?case
  proof (cases "n=0")
    case True
    then show ?thesis
      by (simp add: Let_def query good split: option.splits)
  next
    case False
    obtain w where edge: "D(i,v) x=Some w" and accepted: "lpw_accept S D X n (Suc i) w"
      using rest False by auto
    have tail: "lpw_score S p D X n (Suc i) w=1" by (rule Suc.IH[OF accepted])
    show ?thesis by (simp add: Let_def query good edge tail)
  qed
qed

text \<open>Completion averages use the original lookup separately at each list position.
  Repeated unresolved keys therefore sample independently; resolving one key once
  requires the distinctness premises of the fresh-update laws. The historical
  namespaces below preserve existing interfaces after moving their ownership.\<close>

setup \<open>Sign.root_path #> Sign.add_path "Soundness_FRI_Weighted_Challenge_Completion"\<close>

fun lca_avg :: "'k list \<Rightarrow> ('k \<Rightarrow> 'a::finite option) \<Rightarrow>
  ('a list \<Rightarrow> ennreal) \<Rightarrow> ennreal" where
 "lca_avg [] C f = f []"
| "lca_avg (k#ks) C f = (case C k of
    None \<Rightarrow> lpw_mean (\<lambda>x. lca_avg ks C (\<lambda>bs. f (x#bs)))
  | Some x \<Rightarrow> lca_avg ks C (\<lambda>bs. f (x#bs)))"

lemma lca_avg_mono:
 assumes "\<And>bs. f bs\<le>g bs"
 shows "lca_avg ks C f\<le>lca_avg ks C g"
 using assms
 by (induction ks arbitrary: f g) (auto intro: lpw_mean_mono split: option.splits)

lemma lca_avg_const [simp]: "lca_avg ks C (\<lambda>bs. c)=c"
 by (induction ks) (simp_all split: option.splits)

lemma lca_avg_lookup_cong:
 assumes "\<And>k. k\<in>set ks \<Longrightarrow> C k=D k"
 shows "lca_avg ks C f=lca_avg ks D f"
 using assms
proof (induction ks arbitrary: f)
 case Nil then show ?case by simp
next
 case (Cons k ks)
 have head: "C k=D k" by (rule Cons.prems) simp
 have tail: "\<And>x. lca_avg ks C (\<lambda>bs. f(x#bs))=
   lca_avg ks D (\<lambda>bs. f(x#bs))"
   by (rule Cons.IH) (use Cons.prems in auto)
 show ?case by (simp only: lca_avg.simps head tail)
qed

lemma lca_avg_update_irrelevant:
 "k\<notin>set ks \<Longrightarrow> lca_avg ks (C(k:=Some z)) f=lca_avg ks C f"
 by (rule lca_avg_lookup_cong) auto

lemma lca_avg_swap:
 "lpw_mean (\<lambda>x. lca_avg ks C (f x))=
  lca_avg ks C (\<lambda>bs. lpw_mean (\<lambda>x. f x bs))"
proof (induction ks arbitrary: f)
 case Nil then show ?case by simp
next
 case (Cons k ks)
 show ?case
 proof (cases "C k")
  case None
  show ?thesis
   unfolding lca_avg.simps None option.case
   apply (subst lpw_mean_swap)
   by (simp only: Cons.IH)
 next
  case (Some x)
  show ?thesis by (simp only: lca_avg.simps Some option.case Cons.IH)
 qed
qed

lemma lca_avg_fresh_member:
 assumes distinct: "distinct ks" and member: "k\<in>set ks" and fresh: "C k=None"
 shows "lpw_mean (\<lambda>z. lca_avg ks (C(k:=Some z)) f)=lca_avg ks C f"
 using distinct member
proof (induction ks arbitrary: f)
 case Nil then show ?case by simp
next
 case (Cons a ks)
 show ?case
 proof (cases "k=a")
  case True
  have outside: "k\<notin>set ks" using Cons.prems True by simp
  have head: "\<And>z. (C(k:=Some z)) a=Some z" using True by simp
  have before: "C a=None" using fresh True by simp
  have tail: "\<And>z. lca_avg ks (C(k:=Some z)) (\<lambda>bs. f(z#bs))=
    lca_avg ks C (\<lambda>bs. f(z#bs))"
   by (rule lca_avg_update_irrelevant[OF outside])
  show ?thesis
      by (simp only: lca_avg.simps head before option.case tail)
 next
  case False
  have tail: "\<And>x. lpw_mean (\<lambda>z. lca_avg ks (C(k:=Some z)) (\<lambda>bs. f(x#bs)))=
    lca_avg ks C (\<lambda>bs. f(x#bs))"
   by (rule Cons.IH) (use Cons.prems False in auto)
  have head: "\<And>z. (C(k:=Some z)) a=C a" using False by simp
  show ?thesis
  proof (cases "C a")
   case None
   show ?thesis
    unfolding lca_avg.simps head None option.case
    by (subst lpw_mean_swap) (simp only: tail)
  next
   case (Some x)
   show ?thesis by (simp only: lca_avg.simps head Some option.case tail)
  qed
 qed
qed

lemma lca_avg_fresh_update:
 assumes "distinct ks" "C k=None"
 shows "lpw_mean (\<lambda>z. lca_avg ks (C(k:=Some z)) f)=lca_avg ks C f"
proof (cases "k\<in>set ks")
 case True show ?thesis by (rule lca_avg_fresh_member[where C=C and k=k, OF assms(1) True assms(2)])
next
 case False
 show ?thesis
    by (simp only: lca_avg_update_irrelevant[OF False] lpw_mean_const)
qed

setup \<open>Sign.root_path #> Sign.add_path "Soundness_FRI_Weighted_Challenge_Portfolio"\<close>

lemma cvr_avg_resolved:
 "map C ks=map Some bs \<Longrightarrow> lca_avg ks C f=f bs"
proof (induction ks arbitrary: bs f)
 case Nil then show ?case by simp
next
 case (Cons k ks)
 then obtain b cs where bs: "bs=b#cs" and head: "C k=Some b"
   and tail: "map C ks=map Some cs" by (cases bs) auto
 show ?case by (simp only: bs lca_avg.simps head option.case Cons.IH[OF tail])
qed

setup \<open>Sign.root_path #> Sign.add_path "Finite_Path_Scores"\<close>

lemma lca_avg_native_pmf:
  "lca_avg ks C f =
    nn_integral
      (measure_pmf (replicate_pmf (length ks) (pmf_of_set UNIV)))
      (\<lambda>xs. f (map (\<lambda>(k,x). case C k of None \<Rightarrow> x | Some z \<Rightarrow> z)
        (zip ks xs)))"
proof (induction ks arbitrary: f)
  case Nil
  then show ?case by simp
next
  case (Cons k ks)
  then show ?case
    by (cases "C k") (simp_all add: lpw_mean_def)
qed

end
