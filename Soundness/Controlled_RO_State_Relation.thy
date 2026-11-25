(*  Title:      Controlled_RO_State_Relation.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Controlled_RO_State_Relation
  imports
  "Stark.Controlled_RO" "Evidence_Probability.Uniform_Oracle_Bounds"
begin

hide_const (open) Giry_Monad.return

setup \<open>Sign.const_alias @{binding measure} @{const_name Sigma_Algebra.measure}\<close>

context soundness
begin

definition hash_state_relation_active
  :: "(('f protocol_hash_input, 'f) fmap \<Rightarrow>
        'f protocol_hash_input \<Rightarrow> 'f \<Rightarrow> bool) \<Rightarrow>
      ('f protocol_hash_input, 'f) fmap \<Rightarrow>
      'f protocol_hash_input \<Rightarrow> 'f \<Rightarrow> bool"
where
  "hash_state_relation_active R M x y \<longleftrightarrow>
    fmlookup M x = Some y \<and> R M x y"

definition hash_state_relation_transition
  :: "(('f protocol_hash_input, 'f) fmap \<Rightarrow>
        'f protocol_hash_input \<Rightarrow> 'f \<Rightarrow> bool) \<Rightarrow>
      ('f protocol_hash_input, 'f) fmap \<Rightarrow>
      ('f protocol_hash_input, 'f) fmap \<Rightarrow> bool"
where
  "hash_state_relation_transition R initial final \<longleftrightarrow>
    (\<exists>x y.
      hash_state_relation_active R final x y \<and>
      \<not> hash_state_relation_active R initial x y)"

definition hash_state_relation_transition_event
  :: "(('f protocol_hash_input, 'f) fmap \<Rightarrow>
        'f protocol_hash_input \<Rightarrow> 'f \<Rightarrow> bool) \<Rightarrow>
      ('f protocol_hash_input, 'f) fmap \<Rightarrow>
      ('r \<times> 'f protocol_channel) option \<Rightarrow> bool"
where
  "hash_state_relation_transition_event R initial out \<longleftrightarrow>
    (case out of
      None \<Rightarrow> False
    | Some (_, final) \<Rightarrow>
        hash_state_relation_transition R initial (HashMap final))"

lemma hash_relation_active_fmap:
  "hash_state_relation_active R M k v \<longleftrightarrow> fmap_relation_active R M k v"
  by (simp add: hash_state_relation_active_def fmap_relation_active_def)

lemma hash_relation_transition_fmap:
  "hash_state_relation_transition R M N \<longleftrightarrow> fmap_relation_transition R M N"
  by (simp add: hash_state_relation_transition_def fmap_relation_transition_def
    hash_relation_active_fmap)

lemma native_relation_event:
  "(wp_event m (hash_state_relation_transition_event R M) s) =
    measure (measure_spmf (m s))
      {out. fmap_relation_transition R M (HashMap (snd out))}"
  by (simp add: wp_event_success hash_state_relation_transition_event_def
      hash_relation_transition_fmap split_def)

definition hash_state_relation_budget
  :: "(('f protocol_hash_input, 'f) fmap \<Rightarrow>
        'f protocol_hash_input \<Rightarrow> 'f \<Rightarrow> bool) \<Rightarrow>
      nat \<Rightarrow> nat \<Rightarrow>
      ('r, 'f protocol_channel) state_monad \<Rightarrow> bool"
where
  "hash_state_relation_budget R b q m \<longleftrightarrow>
    (\<forall>s.
      wp_event m
          (hash_state_relation_transition_event R (HashMap s)) s \<le>
        hash_relation_budget_value b q)"

lemma hash_state_relation_budget_native:
  "hash_state_relation_budget R b q m \<longleftrightarrow>
    spmf_state_relation_budget R HashMap ((hash_relation_budget_value b q))
      (m)"
  by (simp only: hash_state_relation_budget_def spmf_state_relation_budget_def
    native_relation_event[symmetric])

lemma hash_state_relation_budget_bind:
  fixes m :: "('x, 'f protocol_channel) state_monad"
    and k :: "'x \<Rightarrow> ('y, 'f protocol_channel) state_monad"
  assumes m_budget: "hash_state_relation_budget R b q m"
    and k_budget: "\<And>x. hash_state_relation_budget R b r (k x)"
  shows "hash_state_relation_budget R b (q + r) (m \<bind> k)"
proof -
  have native: "spmf_state_relation_budget R HashMap
      ((hash_relation_budget_value b q) + (hash_relation_budget_value b r))
      (\<lambda>s. bind_spmf (m s) (\<lambda>(x,t). (k x)t))"
    by (rule spmf_state_relation_budget_bind)
      (use m_budget k_budget in \<open>auto simp: hash_state_relation_budget_native\<close>)
  show ?thesis
    using native by (simp add: hash_state_relation_budget_native spmf_state_relation_budget_def Prob_Monad.sm_bind_def
      hash_relation_budget_value_add)
qed

lemma hash_state_relation_budget_hash_fresh:
  assumes steps:
    "\<And>M x. fmlookup M x=None \<Longrightarrow> card {y.
      hash_state_relation_transition R M (fmupd x y M)} \<le> b"
  shows
    "hash_state_relation_budget R b 1
      (hash x :: ('f, 'f protocol_channel) state_monad)"
  unfolding hash_state_relation_budget_native
  using fs_native_oracle_state_relation_budget[of R b x] steps
  by (simp add: fs_native_oracle_eq_hash hash_relation_transition_fmap
      hash_relation_budget_value_native_scale[of b 1, simplified])

definition hash_state_relation_direct_activation
  :: "(('f protocol_hash_input, 'f) fmap \<Rightarrow>
        'f protocol_hash_input \<Rightarrow> 'f \<Rightarrow> bool) \<Rightarrow>
      ('f protocol_hash_input, 'f) fmap \<Rightarrow>
      'f protocol_hash_input \<Rightarrow> 'f \<Rightarrow> bool"
where
  "hash_state_relation_direct_activation R M x y \<longleftrightarrow>
    hash_state_relation_active R (fmupd x y M) x y \<and>
    \<not> hash_state_relation_active R M x y"

definition hash_state_relation_drift_activation
  :: "(('f protocol_hash_input, 'f) fmap \<Rightarrow>
        'f protocol_hash_input \<Rightarrow> 'f \<Rightarrow> bool) \<Rightarrow>
      ('f protocol_hash_input, 'f) fmap \<Rightarrow>
      'f protocol_hash_input \<Rightarrow> 'f \<Rightarrow> bool"
where
  "hash_state_relation_drift_activation R M x y \<longleftrightarrow>
    (\<exists>k z. k \<noteq> x \<and>
      hash_state_relation_active R (fmupd x y M) k z \<and>
      \<not> hash_state_relation_active R M k z)"

lemma hash_relation_direct_fmap:
  "hash_state_relation_direct_activation R M k v \<longleftrightarrow>
    fmap_relation_direct R M k v"
  by (simp add: hash_state_relation_direct_activation_def
      fmap_relation_direct_def hash_relation_active_fmap)

lemma hash_relation_drift_fmap:
  "hash_state_relation_drift_activation R M k v \<longleftrightarrow>
    fmap_relation_drift R M k v"
  by (simp add: hash_state_relation_drift_activation_def
      fmap_relation_drift_def hash_relation_active_fmap)

lemma wp_event_bind_output_state_dependent_relation_bound:
  fixes m :: "('x, 'f protocol_channel) state_monad"
    and k :: "'x \<Rightarrow> ('y, 'f protocol_channel) state_monad"
  assumes none: "\<not> E None"
    and event_imp:
      "\<And>x t out. Some (x, t) \<in> set_pmf (m s) \<Longrightarrow>
        out \<in> set_pmf ((k x) t) \<Longrightarrow>
        E out \<Longrightarrow>
        hash_relation_hit_event (R x t) t out"
    and budget:
      "\<And>x t. Some (x, t) \<in> set_pmf (m s) \<Longrightarrow>
        hash_relation_program (R x t) b n (k x)"
  shows "wp_event (m \<bind> k) E s \<le> hash_relation_budget_value b n"
proof (rule wp_event_bind_le_const)
  show "\<not> E None"
    by (rule none)
next
  fix x t
  assume head: "Some (x, t) \<in> set_pmf (m s)"
  have "wp_event (k x) E t \<le>
      wp_event (k x) (hash_relation_hit_event (R x t) t) t"
    by (rule wp_event_mono_on_support)
      (use head event_imp in blast)
  also have "... \<le> hash_relation_budget_value b n"
    using budget[OF head]
    unfolding hash_relation_program_def hash_relation_budget_def
    by blast
  finally show "wp_event (k x) E t \<le> hash_relation_budget_value b n" .
next
  show "0 \<le> hash_relation_budget_value b n" by simp
qed

lemma hash_state_relation_transition_event_as_state_event:
  "hash_state_relation_transition_event R M = outcome_state_event False
    (\<lambda>t. hash_state_relation_transition R M (HashMap t))"
  by (rule ext) (simp add: hash_state_relation_transition_event_def outcome_state_event_def
    split: option.splits prod.splits)

end

setup \<open>Native_Probability_Visibility.restore\<close>

end
