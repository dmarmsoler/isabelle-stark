(*  Title:      FS_Optimized_Soundness.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory FS_Optimized_Soundness
  imports
  "Stark.FS_First_Root_Soundness"
begin

definition cutoff_grid_argmin :: "((nat\<times>nat) \<Rightarrow> 'a::linorder) \<Rightarrow> nat \<Rightarrow> nat\<times>nat" where
  "cutoff_grid_argmin cost L =
    (let w=Suc L;
         i=arg_min_list (\<lambda>j. cost(j div w,j mod w)) [0..<w*w]
     in (i div w,i mod w))"

context soundness
begin

definition fs_optimal_cutoffs :: "nat \<Rightarrow> nat \<Rightarrow> nat\<times>nat" where
  "fs_optimal_cutoffs N Q = cutoff_grid_argmin
    (\<lambda>p. fs_first_root_parameter_error N (fst p) (snd p) Q) (clength*scale)"

definition fs_optimized_parameter_error :: "nat \<Rightarrow> nat \<Rightarrow> real" where
  "fs_optimized_parameter_error N Q = fs_first_root_parameter_error N
    (fst(fs_optimal_cutoffs N Q)) (snd(fs_optimal_cutoffs N Q)) Q"

text \<open>The uniform first-root theorem composes the compiled experiment,
proved event charges and parameter fallback. The final step instantiates that
result at the existing selected cutoffs; the error definition is unchanged.\<close>

theorem fs_optimized_soundness:
  assumes bound: "fs_query_bound Q P" and false_statement: "\<not>exists_valid_trace"
  shows "fs_acceptance_probability P\<le>fs_optimized_parameter_error N Q"
proof -
  let ?rT = "fst (fs_optimal_cutoffs N Q)"
  let ?rC = "snd (fs_optimal_cutoffs N Q)"
  have reduced_bound: "fs_acceptance_probability P \<le> fs_first_root_parameter_error N ?rT ?rC Q"
    by (rule fs_first_root_soundness[OF bound false_statement])
  show ?thesis using reduced_bound by (simp only: fs_optimized_parameter_error_def)
qed

end

end
