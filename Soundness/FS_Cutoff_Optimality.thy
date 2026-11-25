(*  Title:      FS_Cutoff_Optimality.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory FS_Cutoff_Optimality
  imports "Stark.FS_Optimized_Soundness" FS_Cutoff_Optimization
begin

setup \<open>Sign.root_path #> Sign.add_path "FS_Builder_Accounting"\<close>

context soundness
begin

lemma fs_builder_fresh_budget_le_replay:
 "fs_builder_fresh_budget Q \<le>
   ro_checked_staged_transcript_hash_query_budget_for (fs_replay_budgets Q)"
 unfolding fs_builder_fresh_budget_def ro_checked_staged_transcript_hash_query_budget_for_def
   fs_replay_budgets_def
 by (simp add: sum_list_replicate; arith)

end

setup \<open>Sign.root_path #> Sign.add_path "FS_Refined_Soundness"\<close>

context soundness
begin

lemma fs_mca_error_le_staged:
 "fs_mca_error Q \<le> ro_mca_challenge_error (fs_replay_budgets Q)"
proof -
 have bq: "fs_builder_fresh_budget Q \<le>
   ro_checked_staged_transcript_hash_query_budget_for (fs_replay_budgets Q)"
   by (rule fs_builder_fresh_budget_le_replay)
 show ?thesis unfolding fs_mca_error_def ro_mca_challenge_error_def Let_def
   apply (rule real_nat_divide_right_mono)
   apply (rule mult_le_mono[OF bq])
   using bq by linarith
qed

lemma fs_alpha_error_le_staged:
 "fs_alpha_error Q \<le> ro_checked_staged_first_root_robust_alpha_pivot_error (fs_replay_budgets Q)"
proof -
 let ?b = "fs_builder_fresh_budget Q"
 let ?q = "ro_checked_staged_transcript_hash_query_budget_for (fs_replay_budgets Q)"
 have bq: "?b\<le>?q" by (rule fs_builder_fresh_budget_le_replay)
 have relation: "real(?b*(1+(2*?b+2)))/real size \<le>
   real(?q*(1+(6*?q+2)))/real size"
   apply (rule real_nat_divide_right_mono)
   apply (rule mult_le_mono[OF bq])
   using bq by linarith
 show ?thesis unfolding fs_alpha_error_def
   ro_checked_staged_first_root_robust_alpha_pivot_error_def Let_def
   by (intro add_mono hash_collision_budget_value_mono_right[OF bq]
     real_nat_divide_right_mono[OF bq] order_refl relation)
qed

lemma fs_refined_nonempty_error_le_accounted:
 "fs_refined_nonempty_error rT rC Q \<le> fs_accounted_nonempty_error rT rC Q"
 unfolding fs_refined_nonempty_error_def fs_refined_common_error_def
   fs_accounted_nonempty_error_def fs_accounted_common_error_def
 by (intro add_mono order_refl fs_mca_error_le_staged fs_alpha_error_le_staged)

end

setup \<open>Sign.root_path #> Sign.add_path "FS_Prefix_Target_Accounting"\<close>

context soundness
begin

lemma fs_query_head_budget_le_replay:
 "fs_prefix_head_budget Q \<le>
   ro_checked_staged_query_head_hash_query_budget_for(fs_replay_budgets Q)"
 unfolding fs_prefix_head_budget_def ro_checked_staged_query_head_hash_query_budget_for_def
   fs_replay_budgets_def
 by (simp add: sum_list_replicate; arith)

lemma fs_query_tail_budget_le_replay:
 "fs_prefix_tail_budget \<le> sum_list(query_opening_budgets(fs_replay_budgets Q))+
   rounds+rounds*ro_checked_query_round_transcript_bound"
 by (simp add: fs_prefix_tail_budget_def)

lemma fs_composition_prefix_error_le_replay:
 "fs_composition_prefix_error Q \<le>
   ro_absorb_checked_staged_local_composition_prefix_target_error(fs_replay_budgets Q)"
 unfolding fs_composition_prefix_error_def
   ro_absorb_checked_staged_local_composition_prefix_target_error_def Let_def
 apply (rule real_nat_divide_right_mono)
 apply (rule mult_le_mono)
 using fs_query_tail_budget_le_replay[of Q] fs_query_head_budget_le_replay[of Q]
 by simp_all

lemma fs_query_phase_error_le_replay:
 "fs_query_phase_error Q \<le>
   ro_checked_staged_local_query_phase_target_error(fs_replay_budgets Q)"
 unfolding fs_query_phase_error_def
   ro_checked_staged_local_query_phase_target_error_def Let_def
 apply (rule real_nat_divide_right_mono)
 apply (rule mult_le_mono[OF fs_query_tail_budget_le_replay])
 using fs_query_head_budget_le_replay[of Q] by simp

end

setup \<open>Sign.root_path #> Sign.add_path "FS_Prefix_Soundness"\<close>

context soundness
begin

lemma fs_prefix_nonempty_error_le_refined:
 "fs_prefix_nonempty_error rT rC Q \<le> fs_refined_nonempty_error rT rC Q"
 unfolding fs_prefix_nonempty_error_def fs_prefix_common_error_def
   fs_refined_nonempty_error_def fs_refined_common_error_def
 by (intro add_mono order_refl fs_composition_prefix_error_le_replay
   fs_query_phase_error_le_replay)

end

setup \<open>Sign.root_path #> Sign.add_path "FS_First_Root_Accounting"\<close>

context soundness
begin

lemma fs_first_root_head_le_replay:
 "Q+2 \<le> staged_trace_fri_search_queries(fs_replay_budgets Q)0+2"
 unfolding staged_trace_fri_search_queries_def fs_replay_budgets_def
 by simp

lemma fs_first_root_tail_le_replay:
 "fs_first_root_tail \<le>
   ro_checked_staged_after_first_root_with_query_hash_query_budget_for(fs_replay_budgets Q)"
 unfolding fs_first_root_tail_def
   ro_checked_staged_after_first_root_with_query_hash_query_budget_for_def
   ro_checked_staged_after_first_root_hash_query_budget_for_def fs_replay_budgets_def
 by (simp add: sum_list_replicate; arith)

lemma fs_first_root_builder_error_le_replay:
 "fs_first_root_builder_error Q \<le>
   ro_checked_staged_first_root_prefix_merkle_target_error(fs_replay_budgets Q)"
 unfolding fs_first_root_builder_error_def ro_checked_staged_first_root_prefix_merkle_target_error_def
 apply (rule real_nat_divide_right_mono, rule mult_le_mono[OF fs_first_root_tail_le_replay])
 using fs_first_root_head_le_replay[of Q] by simp

lemma fs_first_root_security_error_le_replay:
 "fs_first_root_security_error Q \<le>
   ro_absorb_checked_staged_first_root_prefix_merkle_target_error(fs_replay_budgets Q)"
 unfolding fs_first_root_security_error_def ro_absorb_checked_staged_first_root_prefix_merkle_target_error_def
 apply (rule real_nat_divide_right_mono, rule mult_le_mono)
 using fs_first_root_tail_le_replay[of Q] fs_first_root_head_le_replay[of Q] by simp_all

end

setup \<open>Sign.root_path #> Sign.add_path "FS_First_Root_Alpha"\<close>

context soundness
begin

lemma fs_first_root_alpha_error_le_prefix:
 "fs_first_root_alpha_error Q \<le> fs_alpha_error Q"
 unfolding fs_first_root_alpha_error_def fs_alpha_error_def
 by (intro add_mono order_refl fs_first_root_builder_error_le_replay)

end

setup \<open>Sign.root_path #> Sign.add_path "FS_First_Root_Soundness"\<close>

context soundness
begin

lemma fs_first_root_nonempty_error_le_prefix:
 "fs_first_root_nonempty_error rT rC Q \<le> fs_prefix_nonempty_error rT rC Q"
 unfolding fs_first_root_nonempty_error_def fs_first_root_common_error_def
   fs_prefix_nonempty_error_def fs_prefix_common_error_def
 by (intro add_mono order_refl fs_first_root_security_error_le_replay
   fs_first_root_alpha_error_le_prefix)

end

setup \<open>Sign.root_path #> Sign.add_path "FS_Optimized_Soundness"\<close>

lemma cutoff_grid_decode:
  fixes a b w :: nat
  assumes "0<w" "b<w"
  shows "((a*w+b) div w,(a*w+b) mod w)=(a,b)"
  using assms by simp

lemma cutoff_grid_argmin_bounds:
  "fst(cutoff_grid_argmin cost L)\<le>L" "snd(cutoff_grid_argmin cost L)\<le>L"
proof -
  let ?w="Suc L"
  let ?f="\<lambda>j. cost(j div ?w,j mod ?w)"
  let ?i="arg_min_list ?f [0..<?w*?w]"
  have mem: "?i\<in>set[0..<?w*?w]" by (rule arg_min_list_in) simp
  have lt: "?i<?w*?w" using mem
    by (simp only: set_upt atLeastLessThan_iff; arith)
  have div: "?i div ?w < ?w" using lt
    by (simp only: div_less_iff_less_mult zero_less_Suc)
  have mod: "?i mod ?w < ?w" by simp
  show "fst(cutoff_grid_argmin cost L)\<le>L" using div
    by (simp only: cutoff_grid_argmin_def Let_def fst_conv; arith)
  show "snd(cutoff_grid_argmin cost L)\<le>L" using mod
    by (simp only: cutoff_grid_argmin_def Let_def snd_conv; arith)
qed

lemma cutoff_grid_argmin_min:
  assumes "a\<le>L" "b\<le>L"
  shows "cost(cutoff_grid_argmin cost L)\<le>cost(a,b)"
proof -
  let ?w="Suc L"
  let ?f="\<lambda>j. cost(j div ?w,j mod ?w)"
  let ?i="a*?w+b"
  have product: "a*?w\<le>L*?w" by (rule mult_right_mono[OF assms(1)]) simp
  have bound: "?i<?w*?w" using product assms(2)
    by (simp add: algebra_simps; arith)
  have mem: "?i\<in>set[0..<?w*?w]" using bound
    by (simp only: set_upt atLeastLessThan_iff; arith)
  have ne: "[0..<?w*?w]\<noteq>[]" by simp
  have min: "?f(arg_min_list ?f [0..<?w*?w])\<le>?f ?i"
    by (subst f_arg_min_list_f[OF ne, where f="?f"])
      (rule Min_le, use mem in auto)
  have decode: "(?i div ?w,?i mod ?w)=(a,b)"
    by (rule cutoff_grid_decode) (use assms in auto)
  show ?thesis using min
    by (simp only: cutoff_grid_argmin_def Let_def decode)
qed

lemma cutoff_argmin_list_sorted_least:
  fixes f :: "nat \<Rightarrow> 'a::linorder"
  assumes "sorted xs" "xs\<noteq>[]" "i\<in>set xs" "f i\<le>f(arg_min_list f xs)"
  shows "arg_min_list f xs\<le>i"
  using assms
proof (induction xs)
  case Nil
  then show ?case by simp
next
  case (Cons a xs)
  show ?case
  proof (cases xs)
    case Nil
    then show ?thesis using Cons.prems by simp
  next
    case (Cons b ys)
    have arg: "arg_min_list f (a#xs)=
      (if f a\<le>f(arg_min_list f xs) then a else arg_min_list f xs)"
      using Cons by simp
    show ?thesis using Cons.prems Cons.IH arg Cons
      by (cases "f a\<le>f(arg_min_list f xs)"; cases "i=a"; auto)
  qed
qed

lemma cutoff_grid_argmin_least:
  assumes "a\<le>L" "b\<le>L" "cost(a,b)\<le>cost(cutoff_grid_argmin cost L)"
  shows "fst(cutoff_grid_argmin cost L)*Suc L+snd(cutoff_grid_argmin cost L)\<le>a*Suc L+b"
proof -
  let ?w="Suc L"
  let ?f="\<lambda>j. cost(j div ?w,j mod ?w)"
  let ?i="arg_min_list ?f [0..<?w*?w]"
  let ?j="a*?w+b"
  have product: "a*?w\<le>L*?w" by (rule mult_right_mono[OF assms(1)]) simp
  have bound: "?j<?w*?w" using product assms(2)
    by (simp add: algebra_simps; arith)
  have mem: "?j\<in>set[0..<?w*?w]" using bound
    by (simp only: set_upt atLeastLessThan_iff; arith)
  have decode: "(?j div ?w,?j mod ?w)=(a,b)"
    by (rule cutoff_grid_decode) (use assms in auto)
  have le: "?f ?j\<le>?f ?i" using assms(3)
    by (simp only: cutoff_grid_argmin_def Let_def decode)
  have sorted: "sorted [0..<?w*?w]" by (rule sorted_upt)
  have ne: "[0..<?w*?w]\<noteq>[]" by simp
  have index: "?i\<le>?j" by (rule cutoff_argmin_list_sorted_least[OF sorted ne mem le])
  show ?thesis using index
    by (simp only: cutoff_grid_argmin_def Let_def fst_conv snd_conv div_mult_mod_eq)
qed

lemma cutoff_grid_argmin_lex_least:
  assumes "a\<le>L" "b\<le>L" "cost(a,b)\<le>cost(cutoff_grid_argmin cost L)"
  shows "fst(cutoff_grid_argmin cost L)<a \<or>
    (fst(cutoff_grid_argmin cost L)=a \<and> snd(cutoff_grid_argmin cost L)\<le>b)"
proof -
  let ?p="cutoff_grid_argmin cost L"
  have index: "fst ?p*Suc L+snd ?p\<le>a*Suc L+b"
    by (rule cutoff_grid_argmin_least[OF assms])
  have div: "(fst ?p*Suc L+snd ?p) div Suc L\<le>(a*Suc L+b) div Suc L"
    by (rule div_le_mono[OF index])
  have b: "b<Suc L" using assms(2) by simp
  have s: "snd ?p<Suc L" using cutoff_grid_argmin_bounds(2)[of cost L] by simp
  note dp=cutoff_grid_decode[OF zero_less_Suc s, where a="fst ?p"]
  note da=cutoff_grid_decode[OF zero_less_Suc b, where a=a]
  have first: "fst ?p\<le>a" using div dp da by (metis fst_conv)
  show ?thesis using index first by (cases "fst ?p=a") auto
qed

lemma cutoff_min_chain:
  fixes w a r p f :: "'a::linorder"
  assumes "f\<le>a" "f\<le>r" "f\<le>p"
  shows "min(min(min(min w a)r)p)f=min w f"
  using assms by (auto simp: min_def)

context soundness
begin

lemma fs_first_root_parameter_error_regime:
  assumes regime: "ro_mca_weighted_parameter_regime N"
  shows "fs_first_root_parameter_error N rT rC Q =
    min (ro_mca_weighted_parameter_error N rT rC (fs_replay_budgets Q))
      (fs_first_root_nonempty_error rT rC Q)"
proof -
  have p: "fs_first_root_nonempty_error rT rC Q\<le>fs_prefix_nonempty_error rT rC Q"
    by (rule fs_first_root_nonempty_error_le_prefix)
  have r: "fs_first_root_nonempty_error rT rC Q\<le>fs_refined_nonempty_error rT rC Q"
    by (rule order_trans[OF p fs_prefix_nonempty_error_le_refined])
  have a: "fs_first_root_nonempty_error rT rC Q\<le>fs_accounted_nonempty_error rT rC Q"
    by (rule order_trans[OF r fs_refined_nonempty_error_le_accounted])
  show ?thesis
    using cutoff_min_chain[OF a r p, where w=
      "ro_mca_weighted_parameter_error N rT rC (fs_replay_budgets Q)"]
    by (simp only: fs_first_root_parameter_error_def fs_prefix_parameter_error_def
      fs_refined_parameter_error_def fs_accounted_parameter_error_def regime if_True)
qed

lemma fs_optimized_parameter_error_le:
  "fs_optimized_parameter_error N Q \<le> fs_first_root_parameter_error N rT rC Q"
proof -
  have finite: "fs_optimized_parameter_error N Q \<le>
    fs_first_root_parameter_error N (min rT (clength*scale))
      (min rC (clength*scale)) Q"
    unfolding fs_optimized_parameter_error_def fs_optimal_cutoffs_def
    using cutoff_grid_argmin_min[where
      cost="\<lambda>p. fs_first_root_parameter_error N (fst p) (snd p) Q"
      and L="clength*scale" and a="min rT (clength*scale)"
      and b="min rC (clength*scale)"] by simp
  show ?thesis by (rule order_trans[OF finite fs_first_root_parameter_error_clip])
qed

lemma fs_optimal_cutoffs_lex_least:
  assumes le: "fs_first_root_parameter_error N rT rC Q\<le>fs_optimized_parameter_error N Q"
  shows "fst(fs_optimal_cutoffs N Q)<rT \<or>
    (fst(fs_optimal_cutoffs N Q)=rT \<and> snd(fs_optimal_cutoffs N Q)\<le>rC)"
proof -
  let ?L="clength*scale"
  have cost: "fs_first_root_parameter_error N (min rT ?L) (min rC ?L) Q \<le>
      fs_first_root_parameter_error N (fst(fs_optimal_cutoffs N Q))
        (snd(fs_optimal_cutoffs N Q)) Q"
    using order_trans[OF fs_first_root_parameter_error_clip le]
    by (simp only: fs_optimized_parameter_error_def)
  have lex: "fst(fs_optimal_cutoffs N Q)<min rT ?L \<or>
      (fst(fs_optimal_cutoffs N Q)=min rT ?L \<and>
        snd(fs_optimal_cutoffs N Q)\<le>min rC ?L)"
    using cutoff_grid_argmin_lex_least[where L="?L" and a="min rT ?L"
      and b="min rC ?L" and cost="\<lambda>p. fs_first_root_parameter_error N (fst p) (snd p) Q"]
      cost by (simp add: fs_optimal_cutoffs_def)
  show ?thesis using lex min.cobounded1[of rT ?L] min.cobounded1[of rC ?L] by arith
qed

end

setup \<open>Sign.root_path #> Sign.add_path "FS_Cutoff_Optimality"\<close>

end
