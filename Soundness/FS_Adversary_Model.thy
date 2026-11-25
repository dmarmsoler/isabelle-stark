(*  Title:      FS_Adversary_Model.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory FS_Adversary_Model
  imports
  "Stark.Staged_Security_Experiment_RO_Checked" "Stark.FS_Native_Execution"
  "Stark.Staged_Security_Experiment_RO_Adaptive_State_Relation"
begin

context soundness
begin

lemma fs_run_adaptive_hash_query_budget:
  assumes bound: "fs_query_bound q P"
  shows "adaptive_hash_query_budget q (fs_run P)"
  by (rule native_gpv_adaptive_hash_query_budget[OF fs_gpv_interaction_bound[OF bound]])
     (simp add: fs_run_def)

lemma fs_run_controlled:
  assumes "fs_query_bound q P"
  shows "controlled_ro_program q (fs_run P)"
  using assms
proof (induction rule: fs_query_bound.induct)
  case (Return q x)
  then show ?case by (auto intro: controlled_ro_program.Weaken)
next
  case (Fail q)
  then show ?case by (auto intro: controlled_ro_program.Weaken)
next
  case (Query q k key)
then show ?case by auto
next
  case (Sample d q k)
  have "controlled_ro_program (0+q)
    (lift (\<lambda>_. d) \<bind> (\<lambda>i. fs_run (k i)))"
    by (rule controlled_ro_program.Bind) (use Sample.IH Sample.hyps in auto)
  then show ?case by simp
qed

definition fs_security_experiment ::
  "('f, 'f list) fs_program \<Rightarrow> (unit list, 'f protocol_channel) state_monad"
where
  "fs_security_experiment P = fs_run P \<bind> (\<lambda>tr.
    verifier_state_transfer tr \<bind> (\<lambda>_. ro_verify_monad))"

definition fs_acceptance_probability :: "('f, 'f list) fs_program \<Rightarrow> real"
where
  "fs_acceptance_probability P = wp_event (fs_security_experiment P)
    (\<lambda>out. \<not> Option.is_none out) adversary_initial_state"

end

end
