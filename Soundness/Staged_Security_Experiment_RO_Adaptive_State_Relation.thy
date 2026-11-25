(*  Title:      Staged_Security_Experiment_RO_Adaptive_State_Relation.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Staged_Security_Experiment_RO_Adaptive_State_Relation
  imports
  "Stark.Soundness_FRI_Weighted_Staged_Logging"
  "Stark.Staged_Security_Experiment_RO_Budgets" "Stark.Controlled_RO_State_Relation"
begin

context soundness
begin


text \<open>The universal logging potential bounds full cache-relation activation,
including activations at old keys. Exact log erasure also preserves failure.\<close>


lemma adaptive_hash_query_budget_bind:
  assumes m: "adaptive_hash_query_budget q m"
    and k: "\<And>x. adaptive_hash_query_budget r (k x)"
  shows "adaptive_hash_query_budget (q + r) (m \<bind> k)"
  unfolding adaptive_hash_query_budget_def
proof (intro allI impI)
  fix R b
  assume steps:
    "\<forall>M x. fmlookup M x = None \<longrightarrow>
      card {y. hash_state_relation_transition R M (fmupd x y M)} \<le> b"
  have m_budget: "hash_state_relation_budget R b q m"
    using m steps unfolding adaptive_hash_query_budget_def by blast
  have k_budget: "\<And>x. hash_state_relation_budget R b r (k x)"
    using k steps unfolding adaptive_hash_query_budget_def by blast
  show "hash_state_relation_budget R b (q + r) (m \<bind> k)"
    by (rule hash_state_relation_budget_bind[OF m_budget k_budget])
qed

lemma native_gpv_adaptive_hash_query_budget:
  assumes bound: "interaction_bounded_by' (\<lambda>_. True) P q"
    and run: "exec_gpv fs_native_oracle P = m"
  shows "adaptive_hash_query_budget q m"
  unfolding adaptive_hash_query_budget_def
  proof (intro allI impI)
    fix R b
    assume steps: "\<forall>M x. fmlookup M x=None \<longrightarrow>
      card {y. hash_state_relation_transition R M (fmupd x y M)} \<le> b"
    have native: "spmf_state_relation_budget R HashMap
        ((real b / real size) * q) (\<lambda>(s :: 'f protocol_channel). exec_gpv fs_native_oracle P s)"
      unfolding size_card
      by (rule gpv_uniform_relation_budget[where U=UNIV and cache=HashMap])
         (use bound steps in
           \<open>auto simp: fs_native_oracle_cache_projection hash_relation_transition_fmap\<close>)
    show "hash_state_relation_budget R b q m"
      using native[unfolded run hash_relation_budget_value_native_scale]
      by (simp only: hash_state_relation_budget_native)
  qed


lemma adaptive_hash_query_budget_of_projection:
  fixes m :: "('x, 'f protocol_channel) state_monad"
    and n :: "('y, 'f protocol_channel) state_monad"
    and project :: "'x \<Rightarrow> 'y"
  assumes projection:
      "m \<bind> (\<lambda>x. return (project x)) = n"
    and budget: "adaptive_hash_query_budget q n"
  shows "adaptive_hash_query_budget q m"
proof -
  have event: "wp_event n (hash_state_relation_transition_event R M) s =
      wp_event m (hash_state_relation_transition_event R M) s" for R M s
    by (simp only: hash_state_relation_transition_event_as_state_event
      wp_event_state_projection[OF projection])
  show ?thesis using budget
    unfolding adaptive_hash_query_budget_def hash_state_relation_budget_def event by blast
qed

end

end
