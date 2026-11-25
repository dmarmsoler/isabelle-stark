(*  Title:      Controlled_RO.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Controlled_RO
  imports
  "Stark.Soundness_Oracle_Budgets"
  "Oracle_Accounting.Oracle_Replay"
begin

hide_type (open) Monomorphic_Monad.prob
setup \<open>Native_Probability_Visibility.restore\<close>

context soundness
begin

inductive controlled_ro_program
  :: "nat \<Rightarrow>
      ('r, 'f protocol_channel) state_monad \<Rightarrow> bool"
where
  Return[intro]:
    "controlled_ro_program 0 (return x)"
| Fail[intro]:
    "controlled_ro_program 0 throw"
| Sample[intro]:
    "finite (set_pmf d) \<Longrightarrow> controlled_ro_program 0 (lift (\<lambda>_. d))"
| Query[intro]:
    "(\<forall>y. controlled_ro_program q (k y)) \<Longrightarrow>
      controlled_ro_program (Suc q)
        ((hash x :: ('f, 'f protocol_channel) state_monad)
          \<bind> k)"
| Bind[intro]:
    "controlled_ro_program q m \<Longrightarrow>
      (\<forall>x. controlled_ro_program r (k x)) \<Longrightarrow>
      controlled_ro_program (q + r) (m \<bind> k)"
| Weaken:
    "controlled_ro_program q m \<Longrightarrow> q \<le> r \<Longrightarrow>
      controlled_ro_program r m"

lemma controlled_ro_program_native:
  assumes "controlled_ro_program q m"
  shows "\<exists>P :: ('r,'f protocol_hash_input,'f) gpv.
    interaction_bounded_by' (\<lambda>_. True) P q \<and>
    (\<forall>s. exec_gpv fs_native_oracle P s = m s)"
  using assms
proof (induction rule: controlled_ro_program.induct)
  case (Return x)
  show ?case by (intro exI[of _ "Done x"]) (simp add: Prob_Monad.return_def)
next
  case Fail
  show ?case by (intro exI[of _ Fail]) (simp add: Prob_Monad.throw_def)
next
  case (Sample d)
  show ?case
    by (intro exI[of _ "lift_spmf (spmf_of_pmf (d))"])
       (simp add: Prob_Monad.lift_def map_spmf_conv_bind_spmf bind_spmf_bind_pmf split_def)
next
  case (Query q k x)
  obtain G where G:
    "\<And>y. interaction_bounded_by' (\<lambda>_. True) (G y) q"
    "\<And>y s. exec_gpv fs_native_oracle (G y) s = (k y) s"
    using Query.IH by metis
  show ?case
    by (intro exI[of _ "Pause x G"])
       (simp add: G eSuc_enat[symmetric] fs_native_oracle_eq_hash[symmetric] Prob_Monad.sm_bind_def)
next
  case (Bind q m r k)
  obtain P where P:
    "interaction_bounded_by' (\<lambda>_. True) P q"
    "\<And>s. exec_gpv fs_native_oracle P s = m s"
    using Bind.IH(1) by blast
  obtain G where G:
    "\<And>x. interaction_bounded_by' (\<lambda>_. True) (G x) r"
    "\<And>x s. exec_gpv fs_native_oracle (G x) s = (k x) s"
    using Bind.IH(2) by metis
  have bound: "interaction_bounded_by' (\<lambda>_. True) (bind_gpv P G) (q+r)"
    by (rule interaction_bounded_by_bind_uniform[OF P(1) G(1)])
  show ?case
    by (intro exI[of _ "bind_gpv P G"]) (simp add: bound exec_gpv_bind P G Prob_Monad.sm_bind_def)
next
  case (Weaken q m r)
  then show ?case by (meson interaction_bounded_by_mono enat_ord_simps(1))
qed

lemma hash_map_preserving_throw:
  "hash_map_preserving
    (throw :: ('r, 'f protocol_channel) state_monad)"
  unfolding hash_map_preserving_def
  by (simp add: throw_no_outcome)

lemma hash_map_preserving_return:
  "hash_map_preserving
    (return x :: ('r, 'f protocol_channel) state_monad)"
  unfolding hash_map_preserving_def by simp

lemma hash_map_preserving_state_independent_sample:
  "hash_map_preserving
    (lift (\<lambda>_. d) ::
      ('r, 'f protocol_channel) state_monad)"
  unfolding hash_map_preserving_def Prob_Monad.lift_def spmf_of_pmf_def
  by (auto simp: set_map_pmf)

definition protocol_fields_preserving
  :: "('r, 'f protocol_channel) state_monad \<Rightarrow> bool"
  where
    "protocol_fields_preserving m \<longleftrightarrow>
      (\<forall>s x t.
        Some (x, t) \<in> set_pmf (m s) \<longrightarrow>
        PState t = PState s \<and>
        PTranscript t = PTranscript s \<and>
        PTraceFriCounter t = PTraceFriCounter s \<and>
        PCompositionFriCounter t = PCompositionFriCounter s \<and>
        PAlphaCounter t = PAlphaCounter s \<and>
        PQueryCounter t = PQueryCounter s)"

lemma controlled_ro_program_preserves_protocol_fields:
  assumes "controlled_ro_program q m"
  shows "protocol_fields_preserving m"
  using assms
proof -
  let ?fields = "\<lambda>s. (PState s, PTranscript s, PTraceFriCounter s,
    PCompositionFriCounter s, PAlphaCounter s, PQueryCounter s)"
  obtain P where run: "\<And>s. exec_gpv fs_native_oracle P s = m s"
    using controlled_ro_program_native[OF assms] by blast
  have step: "\<And>s key y t. (y,t) \<in> set_spmf (fs_native_oracle s key) \<Longrightarrow>
      ?fields t = ?fields s"
    by (auto simp: fs_native_oracle_eq_hash in_set_spmf dest: hash_channel_preserves)
  have invariant: "?fields t = ?fields s"
    if supported: "Some (x,t) \<in> set_pmf (m s)" for s x t
  proof -
    have out: "(x,t) \<in> set_spmf (exec_gpv fs_native_oracle P s)"
      using supported by (simp add: run in_set_spmf)
    show ?thesis
      by (rule exec_gpv_preserves_relation[OF _ _ step out]) auto
  qed
  show ?thesis
    using invariant unfolding protocol_fields_preserving_def by auto
qed

lemma hash_collision_budget_throw:
  "hash_collision_budget 0
    (throw :: ('r, 'f protocol_channel) state_monad)"
  unfolding hash_collision_budget_def wp_event_def wp_def
    Prob_Monad.throw_def
    hash_collision_budget_value_def hash_new_collision_event_def
  by simp

lemma hash_map_preserving_imp_hash_collision_budget_zero:
  fixes m :: "('r, 'f protocol_channel) state_monad"
  assumes preserving: "hash_map_preserving m"
  shows "hash_collision_budget 0 m"
  by (rule hash_map_preserving_imp_hash_collision_budget_zero_semantic[OF preserving])

lemma hash_collision_budget_state_independent_sample:
  "hash_collision_budget 0
    (lift (\<lambda>_. d) ::
      ('r, 'f protocol_channel) state_monad)"
  by (rule hash_map_preserving_imp_hash_collision_budget_zero)
    (rule hash_map_preserving_state_independent_sample)

lemma controlled_ro_program_extension:
  assumes "controlled_ro_program q m"
  shows "hash_extension_preserving m"
  using assms
proof -
  obtain P where run: "\<And>s. exec_gpv fs_native_oracle P s = m s"
    using controlled_ro_program_native[OF assms] by blast
  show ?thesis unfolding hash_extension_preserving_def
  proof (intro allI impI)
    fix s x t
    assume "Some (x,t) \<in> set_pmf (m s)"
    then have out: "(x,t) \<in> set_spmf (exec_gpv fs_native_oracle P s)" by (simp add: run in_set_spmf)
    show "s \<le> t"
      by (rule exec_gpv_preserves_relation[OF hash_ext_refl hash_ext_trans fs_native_oracle_outcome(1) out])
  qed
qed

lemma controlled_ro_program_range:
  assumes "controlled_ro_program q m"
  shows "hash_range_budget q m"
  using assms
proof -
  obtain P where bound: "interaction_bounded_by' (\<lambda>_. True) P q"
    and run: "\<And>s. exec_gpv fs_native_oracle P s = m s"
    using controlled_ro_program_native[OF assms] by blast
  show ?thesis unfolding hash_range_budget_def
  proof (intro allI impI)
    fix s x t
    assume "Some (x,t) \<in> set_pmf (m s)"
    then have out: "(x,t) \<in> set_spmf (exec_gpv fs_native_oracle P s)" by (simp add: run in_set_spmf)
    show "card (hash_map_output_values t) \<le> card (hash_map_output_values s) + q"
      unfolding hash_map_output_values_fmran
      by (rule gpv_cached_oracle_range_bound[OF fs_native_oracle_cache_projection bound out])
  qed
qed

lemma controlled_ro_program_collision:
  assumes "controlled_ro_program q m"
  shows "hash_collision_budget q m"
  using assms
proof (induction rule: controlled_ro_program.induct)
  case (Return x)
  then show ?case by (rule hash_collision_budget_return)
next
  case Fail
  then show ?case by (rule hash_collision_budget_throw)
next
  case (Sample d)
  show ?case by (rule hash_collision_budget_state_independent_sample)
next
  case (Query q k x)
  have range_k: "\<And>y. hash_range_budget q (k y)"
    using Query(1) by (blast intro: controlled_ro_program_range)
  have collision_k: "\<And>y. hash_collision_budget q (k y)"
    using Query.IH by blast
  have "hash_collision_budget (1 + q)
      ((hash x :: ('f, 'f protocol_channel) state_monad)
        \<bind> k)"
    by (rule hash_collision_budget_bind)
      (rule hash_range_budget_hash, rule hash_collision_budget_hash,
        rule range_k, rule collision_k)
  then show ?case by simp
next
  case (Bind q m r k)
  have range_m: "hash_range_budget q m"
    by (rule controlled_ro_program_range[OF Bind(1)])
  have range_k: "\<And>x. hash_range_budget r (k x)"
    using Bind(3) by (blast intro: controlled_ro_program_range)
  have collision_k: "\<And>x. hash_collision_budget r (k x)"
    using Bind.IH(2) by blast
  show ?case
    by (rule hash_collision_budget_bind)
      (rule range_m, rule Bind.IH(1), rule range_k, rule collision_k)
next
  case (Weaken q m r)
  show ?case
    by (rule hash_collision_budget_mono[OF Weaken.hyps(2) Weaken.IH])
qed

lemma controlled_ro_program_target:
  assumes "controlled_ro_program q m"
  shows "hash_target_program B q m"
  using assms
proof -
  obtain P where bound: "interaction_bounded_by' (\<lambda>_. True) P q"
    and run: "\<And>s. exec_gpv fs_native_oracle P s = m s"
    using controlled_ro_program_native[OF assms] by blast
  have budget: "hash_target_budget B q m"
    unfolding hash_target_budget_def
  proof
    fix s :: "'f protocol_channel"
    have response: "\<And>key :: 'f protocol_hash_input.
        Sigma_Algebra.measure (measure_spmf (spmf_of_set (UNIV::'f set))) B
        \<le> real (card B) / real size"
      by (simp add: measure_spmf_of_set size_card)
    have native: "Sigma_Algebra.measure (measure_spmf (exec_gpv fs_native_oracle P s))
        {out. fmap_new_output B (HashMap s) (HashMap (snd out))}
        \<le> (real (card B) / real size) * q"
      by (rule gpv_cached_oracle_target_bound[OF fs_native_oracle_cache_projection bound _ response])
         simp
    have budget_value:
      "(real (card B) / real size) * q = (hash_target_budget_value B q)"
      by (simp add: hash_target_budget_value_def algebra_simps)
    show "wp_event m (hash_new_output_hit_event B s) s \<le> hash_target_budget_value B q"

      using native[unfolded budget_value]
      by (simp add: wp_event_success hash_new_output_hit_event_def
          hash_map_new_output_hit_shared_def run split_def)
  qed
  show ?thesis unfolding hash_target_program_def
    using controlled_ro_program_extension[OF assms] budget by blast
qed

definition hash_relation_hit
  :: "('f protocol_hash_input \<Rightarrow> 'f \<Rightarrow> bool) \<Rightarrow>
      'f protocol_channel \<Rightarrow> 'f protocol_channel \<Rightarrow> bool"
  where
    "hash_relation_hit R initial final \<longleftrightarrow>
      (\<exists>x y.
        fmlookup (HashMap initial) x = None \<and>
        fmlookup (HashMap final) x = Some y \<and>
        R x y)"

definition hash_relation_hit_event
  :: "('f protocol_hash_input \<Rightarrow> 'f \<Rightarrow> bool) \<Rightarrow>
      'f protocol_channel \<Rightarrow>
      ('r \<times> 'f protocol_channel) option \<Rightarrow> bool"
  where
    "hash_relation_hit_event R initial out \<longleftrightarrow>
      (case out of
        None \<Rightarrow> False
      | Some (_, final) \<Rightarrow> hash_relation_hit R initial final)"

definition hash_relation_budget_value :: "nat \<Rightarrow> nat \<Rightarrow> real"
  where
    "hash_relation_budget_value b q =
      real (q * b) / real size"

lemma hash_relation_budget_value_nonneg [simp]:
  "0 \<le> hash_relation_budget_value b q"
  by (simp add: hash_relation_budget_value_def)

definition hash_relation_budget
  :: "('f protocol_hash_input \<Rightarrow> 'f \<Rightarrow> bool) \<Rightarrow>
      nat \<Rightarrow> nat \<Rightarrow>
      ('r, 'f protocol_channel) state_monad \<Rightarrow> bool"
  where
    "hash_relation_budget R b q m \<longleftrightarrow>
      (\<forall>s.
        wp_event m (hash_relation_hit_event R s) s \<le>
          hash_relation_budget_value b q)"

definition hash_relation_program
  :: "('f protocol_hash_input \<Rightarrow> 'f \<Rightarrow> bool) \<Rightarrow>
      nat \<Rightarrow> nat \<Rightarrow>
      ('r, 'f protocol_channel) state_monad \<Rightarrow> bool"
  where
    "hash_relation_program R b q m \<longleftrightarrow>
      hash_extension_preserving m \<and> hash_relation_budget R b q m"

lemma hash_relation_budget_value_native_scale:
  "(real b / real size) * q = (hash_relation_budget_value b q)"
  by (simp add: hash_relation_budget_value_def algebra_simps)

lemma hash_relation_budget_value_add:
  "hash_relation_budget_value b q + hash_relation_budget_value b r =
    hash_relation_budget_value b (q + r)"
  unfolding hash_relation_budget_value_def
  by (simp add: add_divide_distrib algebra_simps)





lemma hash_relation_hit_event_as_state_event:
  "hash_relation_hit_event R a = outcome_state_event False
    (\<lambda>t. hash_relation_hit R a t)"
  by (rule ext) (simp add: hash_relation_hit_event_def outcome_state_event_def
    split: option.splits prod.splits)

lemma hash_relation_program_of_projection:
  fixes m :: "('x, 'f protocol_channel) state_monad"
    and n :: "('y, 'f protocol_channel) state_monad"
    and project :: "'x \<Rightarrow> 'y"
  assumes projection:
      "m \<bind> (\<lambda>x. return (project x)) = n"
    and program: "hash_relation_program R b q n"
  shows "hash_relation_program R b q m"
proof -
  have extension: "hash_extension_preserving m"
    using program unfolding hash_relation_program_def
    by (blast intro: hash_extension_preserving_of_projection[OF projection])
  have event: "wp_event n (hash_relation_hit_event R s) s =
      wp_event m (hash_relation_hit_event R s) s" for s
    by (simp only: hash_relation_hit_event_as_state_event
      wp_event_state_projection[OF projection])
  show ?thesis using program extension
    unfolding hash_relation_program_def hash_relation_budget_def event by blast
qed

end

end
