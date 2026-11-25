(*  Title:      Code_Proximity.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Code_Proximity
  imports
  "Main"
begin

definition minimum_code_cost :: "'w set \<Rightarrow> ('w \<Rightarrow> nat) \<Rightarrow> nat" where
  "minimum_code_cost C cost = (LEAST n. \<exists>w\<in>C. cost w = n)"

lemma minimum_code_cost_attained:
  assumes nonempty: "C \<noteq> {}"
  obtains w where "w \<in> C" "cost w = minimum_code_cost C cost"
proof -
  have exists: "\<exists>n. \<exists>w\<in>C. cost w = n" using nonempty by blast
  have "\<exists>w\<in>C. cost w = (LEAST n. \<exists>w\<in>C. cost w = n)"
    by (rule LeastI_ex[OF exists])
  then show thesis using that unfolding minimum_code_cost_def by blast
qed

lemma minimum_code_cost_le:
  assumes "w \<in> C"
  shows "minimum_code_cost C cost \<le> cost w"
  unfolding minimum_code_cost_def
  by (rule Least_le) (use assms in blast)

lemma minimum_code_cost_eq:
  assumes member: "w \<in> C" and cost: "cost w = n"
    and lower: "\<And>v. v \<in> C \<Longrightarrow> n \<le> cost v"
  shows "minimum_code_cost C cost = n"
proof -
  have nonempty: "C \<noteq> {}" using member by blast
  obtain v where v: "v \<in> C" "cost v = minimum_code_cost C cost"
    by (rule minimum_code_cost_attained[OF nonempty])
  show ?thesis
    using minimum_code_cost_le[OF member, of cost] cost lower[OF v(1)] v(2)
    by linarith
qed

lemma is_arg_min_minimum_code_cost:
  fixes cost :: "'w \<Rightarrow> nat"
  shows "is_arg_min cost (\<lambda>w. w \<in> C) w \<longleftrightarrow>
    w \<in> C \<and> cost w = minimum_code_cost C cost"
proof
  assume minimal: "is_arg_min cost (\<lambda>w. w \<in> C) w"
  then have member: "w \<in> C"
    and lower: "\<And>v. v \<in> C \<Longrightarrow> cost w \<le> cost v"
    by (auto simp: is_arg_min_linorder)
  show "w \<in> C \<and> cost w = minimum_code_cost C cost"
    using member minimum_code_cost_eq[where cost=cost, OF member refl lower] by simp
next
  assume exact: "w \<in> C \<and> cost w = minimum_code_cost C cost"
  show "is_arg_min cost (\<lambda>w. w \<in> C) w"
    using exact minimum_code_cost_le[where C=C and cost=cost]
    by (auto simp: is_arg_min_linorder)
qed

lemma arg_min_on_nat_choice:
  fixes cost :: "'w \<Rightarrow> nat"
  shows "arg_min_on cost C =
    (SOME w. w \<in> C \<and> cost w = minimum_code_cost C cost)"
  unfolding arg_min_on_def arg_min_def
  by (rule Eps_cong) (simp only: is_arg_min_minimum_code_cost)

lemma arg_min_on_minimum_code_cost:
  assumes nonempty: "C \<noteq> {}"
  shows "arg_min_on cost C \<in> C \<and>
    cost (arg_min_on cost C) = minimum_code_cost C cost"
proof -
  obtain w where word: "w \<in> C" "cost w = minimum_code_cost C cost"
    by (rule minimum_code_cost_attained[OF nonempty])
  show ?thesis unfolding arg_min_on_nat_choice
    by (rule someI_ex) (use word in blast)
qed

end
