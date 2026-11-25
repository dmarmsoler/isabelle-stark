(*  Title:      FS_Private_Randomness_Normalization.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory FS_Private_Randomness_Normalization
  imports
  "Stark.FS_Fixed_Randomness_Replay"
begin

primrec fs_normalize ::
  "('f::finite,'a) fs_program \<Rightarrow> ('f,'a) fs_program pmf"
where
  "fs_normalize (FS_Return x) = return_pmf (FS_Return x)"
| "fs_normalize FS_Fail = return_pmf FS_Fail"
| "fs_normalize (FS_Query key k) =
    map_pmf (FS_Query key)
      (fs_dist_functions fs_private_domain (\<lambda>y. fs_normalize (k y)))"
| "fs_normalize (FS_Sample d k) = bind_pmf d (\<lambda>x. fs_normalize (k x))"


lemma fs_normalize_count_native:
 "bind_pmf (fs_normalize P) (\<lambda>T. exec_gpv oracle (fs_count_gpv T) s) =
   exec_gpv oracle (fs_count_gpv P) s"
proof (induction P arbitrary: s)
 case (FS_Return x)
 then show ?case by (simp add: bind_return_pmf)
next
 case FS_Fail
 then show ?case by (simp add: bind_return_pmf)
next
 case (FS_Query key k)
 let ?D = "fs_dist_functions fs_private_domain (\<lambda>y. fs_normalize (k y))"
 let ?inc = "\<lambda>(x,n). (x,Suc n)"
 have component: "map_pmf (\<lambda>f. f y) ?D = fs_normalize (k y)" for y
   by (rule fs_dist_functions_component[OF fs_private_domain(1)])
      (simp add: fs_private_domain(2))
 have exchange:
   "bind_pmf ?D (\<lambda>f. bind_spmf (oracle s key)
       (\<lambda>(y,t). map_spmf (apfst ?inc) (exec_gpv oracle (fs_count_gpv (f y)) t))) =
     bind_spmf (oracle s key) (\<lambda>(y,t). bind_pmf (fs_normalize (k y))
       (\<lambda>T. map_spmf (apfst ?inc) (exec_gpv oracle (fs_count_gpv T) t)))"
   by (rule Replay_Mixtures.pmf_component_bind_exchange[where I=UNIV])
      (simp_all add: component)
 have point:
   "bind_pmf (fs_normalize (k y))
       (\<lambda>T. map_spmf (apfst ?inc) (exec_gpv oracle (fs_count_gpv T) t)) =
     map_spmf (apfst ?inc) (exec_gpv oracle (fs_count_gpv (k y)) t)" for y t
 proof -
   have induction: "bind_pmf (fs_normalize (k y)) (\<lambda>T. exec_gpv oracle (fs_count_gpv T) t) =
       exec_gpv oracle (fs_count_gpv (k y)) t"
     by (rule FS_Query.IH) auto
   show ?thesis using arg_cong[OF induction, where f="map_spmf (apfst ?inc)"]
     by (simp add: map_bind_pmf)
 qed
 show ?case
   by (simp only: fs_normalize.simps bind_map_pmf fs_count_gpv.simps
     exec_gpv_Pause exec_gpv_map_gpv_id exchange point)
next
 case (FS_Sample d k)
 then show ?case by (simp add: bind_assoc_pmf exec_gpv_bind_lift_spmf)
qed

lemma fs_normalize_native:
 "bind_pmf (fs_normalize P) (\<lambda>T. exec_gpv oracle (fs_gpv T) s) =
   exec_gpv oracle (fs_gpv P) s"
 using arg_cong[OF fs_normalize_count_native[of P "oracle" s],
   where f="map_spmf (apfst fst)"]
 by (simp add: fs_gpv_def exec_gpv_map_gpv_id map_bind_pmf)

lemma fs_normalize_fixed:
  assumes "T \<in> set_pmf (fs_normalize P)"
  shows "fs_fixed T"
  using assms
proof (induction P arbitrary: T)
  case (FS_Return x)
  then show ?case by (auto intro: fs_fixed.Return)
next
  case FS_Fail
  then show ?case by (auto intro: fs_fixed.Fail)
next
  case (FS_Query key k)
  then obtain f where T: "T = FS_Query key f"
    and f: "f \<in> set_pmf (fs_dist_functions fs_private_domain (\<lambda>y. fs_normalize (k y)))"
    by (auto simp: set_map_pmf)
  have "fs_fixed (f y)" for y
    using fs_dist_functions_support[OF f, of y] FS_Query.IH fs_private_domain(2)
    by auto
  then show ?case unfolding T by (rule fs_fixed.Query)
next
  case (FS_Sample d k)
  then show ?case by (auto simp: set_bind_pmf)
qed

lemma fs_normalize_bound:
  assumes "fs_query_bound q P" "T \<in> set_pmf (fs_normalize P)"
  shows "fs_query_bound q T"
  using assms
proof (induction arbitrary: T rule: fs_query_bound.induct)
  case (Return q x)
  then show ?case by (auto intro: fs_query_bound.Return)
next
  case (Fail q)
  then show ?case by (auto intro: fs_query_bound.Fail)
next
  case (Query q k key)
  then obtain f where T: "T = FS_Query key f"
    and f: "f \<in> set_pmf (fs_dist_functions fs_private_domain (\<lambda>y. fs_normalize (k y)))"
    by (auto simp: set_map_pmf)
  have "fs_query_bound q (f y)" for y
    using fs_dist_functions_support[OF f, of y] Query.IH fs_private_domain(2)
    by auto
  then show ?case unfolding T by (rule fs_query_bound.Query)
next
  case (Sample d q k)
  then show ?case by (auto simp: set_bind_pmf)
qed

lemma finite_fs_normalize:
  assumes "fs_query_bound q P"
  shows "finite(set_pmf(fs_normalize P))"
  using assms by (induction rule: fs_query_bound.induct)
    (auto simp: set_bind_pmf Set.bind_def intro: finite_fs_dist_functions)


context soundness
begin



lemma fs_normalize_run:
  "(lift (\<lambda>_. fs_normalize P) \<bind> fs_run) = fs_run P"
  by (rule ext)
     (simp add: lift_bind_apply fs_run_def fs_normalize_native)


lemma fs_normalize_security:
 "(lift (\<lambda>_. fs_normalize P) \<bind> fs_security_experiment) = fs_security_experiment P"
 unfolding fs_security_experiment_def
 by (simp only: sm_bind_assoc[symmetric] fs_normalize_run)

end

end
