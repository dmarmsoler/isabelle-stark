(*  Title:      State_Iteration_Evidence.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory State_Iteration_Evidence
imports Supported_State_Iteration State_Probability_Bounds
begin

text \<open>Native SPMF iteration evidence. Existing qualified declarations remain stable for protocol and independent clients.\<close>

setup \<open>Sign.root_path #> Sign.add_path "Supported_Iteration_Evidence"\<close>


setup \<open>Native_Probability_Visibility.restore\<close>

lemma native_mfold:
  "(mfold a (map step xs)) s =
    spmf_state_fold (\<lambda>x a. (step x a)) xs a s"
  by (induction xs arbitrary: a s) (simp_all add: Prob_Monad.sm_bind_def Prob_Monad.return_def split_def)

lemma supported_mfold_first_evidence:
 assumes run: "Some (b,t) \<in> set_pmf ((mfold a (map step (x#xs))) s)"
 and one: "\<And>b u. Some (b,u) \<in> set_pmf ((step x a) s) \<Longrightarrow>
    \<exists>w. P b u w \<and> valid w u"
 and persist: "\<And>x a b s t w. x \<in> set xs \<Longrightarrow>
    Some (b,t) \<in> set_pmf ((step x a) s) \<Longrightarrow>
    valid w s \<Longrightarrow> valid w t"
 obtains w c u where
   "Some (c,u) \<in> set_pmf ((step x a) s)"
   "Some (b,t) \<in> set_pmf ((mfold c (map step xs)) u)"
   "P c u w" "valid w t"
  apply (rule spmf_state_fold_first_evidence[
      where step="\<lambda>x a. (step x a)" and xs=xs and x=x and a=a and s=s
        and P=P and valid=valid])
     using run apply (simp add: native_mfold[symmetric] in_set_spmf)
    using one apply (simp add: in_set_spmf)
   using persist apply (simp add: in_set_spmf)
  using that by (simp add: native_mfold[symmetric] in_set_spmf)


setup \<open>Sign.root_path #> Sign.add_path "State_Iteration_Evidence"\<close>

lemma supported_mfold_trajectory:
  assumes outcome: "Some (b,t)\<in>set_pmf ((mfold a (map step xs)) s)"
  obtains path where "path 0=(a,s)" "path (length xs)=(b,t)"
    "\<And>j. j<length xs \<Longrightarrow>
      Some (path (Suc j))\<in>set_pmf ((step (xs!j) (fst (path j))) (snd (path j)))"
  by (rule spmf_state_fold_trajectory[where step="\<lambda>x a. step x a"])
    (use outcome that in \<open>auto simp: Supported_Iteration_Evidence.native_mfold in_set_spmf\<close>)

end
