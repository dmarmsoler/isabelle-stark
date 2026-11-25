(*  Title:      Soundness_FRI_Binary_Correlated_Agreement.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_Binary_Correlated_Agreement
  imports
  "Stark.Soundness_FRI_Conditioned_Interface" "Stark.Soundness_FRI_Robust_One_Round_Algebra" "FRI_Mathematics.Binary_Correlated_Agreement"
begin

context soundness
begin

definition fri_binary_mca_bad_challenges ::
  "'f list \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> 'f) \<Rightarrow> (nat \<Rightarrow> 'f) \<Rightarrow> nat \<Rightarrow> 'f set"
where
  "fri_binary_mca_bad_challenges xs k a c t =
   {b. \<exists>S. S \<subseteq> {..<length xs} \<and> length xs \<le> card S + t \<and>
     (\<exists>q. degree q \<le> k \<and> (\<forall>i\<in>S. a i + b * c i = poly q (xs ! i))) \<and>
     \<not>(\<exists>p0 p1. degree p0 \<le> k \<and> degree p1 \<le> k \<and>
       (\<forall>i\<in>S. a i = poly p0 (xs ! i) \<and> c i = poly p1 (xs ! i)))}"

end

end
