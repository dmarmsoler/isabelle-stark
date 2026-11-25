(*  Title:      Soundness_Oracle_Budgets.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_Oracle_Budgets
  imports
  "Stark.Soundness_Execution_Query" "Stark.Soundness_Oracle_Target"
  "Stark.Soundness_Partial_Merkle"
begin

context soundness
begin

definition hash_collision_budget_value :: "nat \<Rightarrow> nat \<Rightarrow> real"
  where
    "hash_collision_budget_value c n =
      real (n * (c + n)) / real size"

lemma hash_collision_budget_value_nonneg [simp]:
  "0 \<le> hash_collision_budget_value c n"
  by (simp add: hash_collision_budget_value_def)

definition hash_range_budget
  :: "nat \<Rightarrow> ('r, ('f, 'a) protocol_channel_scheme) state_monad \<Rightarrow> bool"
  where
    "hash_range_budget n m \<longleftrightarrow>
      (\<forall>s x t.
        Some (x, t) \<in> set_pmf (m s) \<longrightarrow>
        card (hash_map_output_values t) \<le>
          card (hash_map_output_values s) + n)"

definition hash_collision_budget
  :: "nat \<Rightarrow> ('r, ('f, 'a) protocol_channel_scheme) state_monad \<Rightarrow> bool"
  where
    "hash_collision_budget n m \<longleftrightarrow>
      (\<forall>s. \<not> hash_map_output_collision s \<longrightarrow>
        wp_event m (hash_new_collision_event s) s \<le>
          hash_collision_budget_value (card (hash_map_output_values s)) n)"

lemma hash_collision_budget_value_mono_left:
  assumes "c \<le> d"
  shows "hash_collision_budget_value c n \<le>
    hash_collision_budget_value d n"
  unfolding hash_collision_budget_value_def
  using assms by (simp add: divide_right_mono add_mono mult_left_mono)

lemma hash_collision_budget_value_mono_right:
  assumes "m \<le> n"
  shows "hash_collision_budget_value c m \<le>
    hash_collision_budget_value c n"
  unfolding hash_collision_budget_value_def
  using assms by (simp add: divide_right_mono add_mono mult_mono)

lemma hash_collision_budget_mono:
  fixes p :: "('r, ('f, 'a) protocol_channel_scheme) state_monad"
  assumes "m \<le> n"
    and budget: "hash_collision_budget m p"
  shows "hash_collision_budget n p"
  unfolding hash_collision_budget_def
proof (intro allI impI)
  fix s :: "('f, 'a) protocol_channel_scheme"
  assume clean: "\<not> hash_map_output_collision s"
  have "wp_event p (hash_new_collision_event s) s \<le>
    hash_collision_budget_value (card (hash_map_output_values s)) m"
    using budget clean unfolding hash_collision_budget_def by blast
  also have "... \<le>
    hash_collision_budget_value (card (hash_map_output_values s)) n"
    by (rule hash_collision_budget_value_mono_right[OF assms(1)])
  finally show "wp_event p (hash_new_collision_event s) s \<le>
    hash_collision_budget_value (card (hash_map_output_values s)) n" .
qed

lemma hash_collision_budget_value_bind_le:
  "hash_collision_budget_value c n +
      hash_collision_budget_value (c + n) n' \<le>
    hash_collision_budget_value c (n + n')"
  unfolding hash_collision_budget_value_def
  apply (simp only: add_divide_distrib[symmetric] of_nat_add[symmetric])
  apply (rule real_nat_divide_right_mono)
  by (simp add: algebra_simps)

lemma hash_range_budget_bind:
  fixes m :: "('x, ('f, 'a) protocol_channel_scheme) state_monad"
    and k :: "'x \<Rightarrow> ('y, ('f, 'a) protocol_channel_scheme) state_monad"
  assumes m: "hash_range_budget n m"
    and k: "\<And>x. hash_range_budget n' (k x)"
  shows "hash_range_budget (n + n') (m \<bind> k)"
  unfolding hash_range_budget_def
proof (intro allI impI)
  fix s y t
  assume outcome: "Some (y, t) \<in> set_pmf ((m \<bind> k) s)"
  from outcome obtain x s1 where
    m_out: "Some (x, s1) \<in> set_pmf (m s)"
    and k_out: "Some (y, t) \<in> set_pmf ((k x) s1)"
    by (auto elim!: set_pmf_bindE)
  have m_range:
    "card (hash_map_output_values s1) \<le>
      card (hash_map_output_values s) + n"
    using m m_out unfolding hash_range_budget_def by blast
  have k_range:
    "card (hash_map_output_values t) \<le>
      card (hash_map_output_values s1) + n'"
    using k k_out unfolding hash_range_budget_def by blast
  show "card (hash_map_output_values t)
      \<le> card (hash_map_output_values s) + (n + n')"
    using m_range k_range by linarith
qed

lemma hash_collision_budget_bind_on_outcomes:
  fixes m :: "('x, ('f, 'a) protocol_channel_scheme) state_monad"
    and k :: "'x \<Rightarrow> ('y, ('f, 'a) protocol_channel_scheme) state_monad"
  assumes range_m: "hash_range_budget n m"
    and coll_m: "hash_collision_budget n m"
    and range_k:
      "\<And>s x t. Some (x, t) \<in> set_pmf (m s) \<Longrightarrow>
        hash_range_budget n' (k x)"
    and coll_k:
      "\<And>s x t. Some (x, t) \<in> set_pmf (m s) \<Longrightarrow>
        hash_collision_budget n' (k x)"
  shows "hash_collision_budget (n + n') (m \<bind> k)"
  unfolding hash_collision_budget_def
proof (intro allI impI)
  fix s :: "('f,'a) protocol_channel_scheme"
  assume clean: "\<not> hash_map_output_collision s"
  let ?c = "card (hash_map_output_values s)"
  have head: "wp_event m (hash_new_collision_event s) s \<le>
      hash_collision_budget_value ?c n"
    using coll_m clean unfolding hash_collision_budget_def by blast
  have tail: "\<And>x t. Some (x,t)\<in>set_pmf (m s) \<Longrightarrow>
      \<not> hash_new_collision_event s (Some (x,t)) \<Longrightarrow>
      wp_event (k x) (hash_new_collision_event t) t \<le>
        hash_collision_budget_value (?c+n) n'"
  proof -
    fix x t
    assume out: "Some (x,t)\<in>set_pmf (m s)"
      and no_hit: "\<not> hash_new_collision_event s (Some (x,t))"
    have clean_t: "\<not> hash_map_output_collision t"
      using clean no_hit
      by (simp add: hash_new_collision_event_def hash_map_new_output_collision_def)
    have budget: "wp_event (k x) (hash_new_collision_event t) t \<le>
        hash_collision_budget_value (card (hash_map_output_values t)) n'"
      using coll_k[OF out] clean_t unfolding hash_collision_budget_def by blast
    have range: "card (hash_map_output_values t) \<le> ?c+n"
      using range_m out unfolding hash_range_budget_def by blast
    show "wp_event (k x) (hash_new_collision_event t) t \<le>
        hash_collision_budget_value (?c+n) n'"
      by (rule order_trans[OF budget hash_collision_budget_value_mono_left[OF range]])
  qed
  have "wp_event (m \<bind> k) (hash_new_collision_event s) s \<le>
      hash_collision_budget_value ?c n + hash_collision_budget_value (?c+n) n'"
    by (rule wp_event_bind_union_bound[
        where A="hash_new_collision_event s" and D="\<lambda>x t. hash_new_collision_event t"])
      (use clean head tail in
        \<open>auto simp: hash_new_collision_event_def hash_map_new_output_collision_def\<close>)
  then show "wp_event (m \<bind> k) (hash_new_collision_event s) s \<le>
      hash_collision_budget_value ?c (n+n')"
    by (rule order_trans[OF _ hash_collision_budget_value_bind_le])
qed

lemma hash_collision_budget_bind:
  fixes m :: "('x, ('f, 'a) protocol_channel_scheme) state_monad"
    and k :: "'x \<Rightarrow> ('y, ('f, 'a) protocol_channel_scheme) state_monad"
  assumes range_m: "hash_range_budget n m"
    and coll_m: "hash_collision_budget n m"
    and range_k: "\<And>x. hash_range_budget n' (k x)"
    and coll_k: "\<And>x. hash_collision_budget n' (k x)"
  shows "hash_collision_budget (n + n') (m \<bind> k)"
  by (rule hash_collision_budget_bind_on_outcomes[OF range_m coll_m])
    (use range_k coll_k in auto)

lemma hash_range_target_collision_budget_bind:
  assumes first: "hash_range_budget q m \<and> hash_target_program B q m \<and> hash_collision_budget q m"
    and continuation: "\<And>x. hash_range_budget r (k x) \<and>
      hash_target_program B r (k x) \<and> hash_collision_budget r (k x)"
  shows "hash_range_budget (q+r) (m \<bind> k) \<and>
    hash_target_program B (q+r) (m \<bind> k) \<and> hash_collision_budget (q+r) (m \<bind> k)"
  using first continuation
  by (blast intro: hash_range_budget_bind hash_target_program_bind hash_collision_budget_bind)

lemma wp_hash_new_output_collision_bound:
  fixes x :: "'f protocol_hash_input" and s :: "('f,'a) protocol_channel_scheme"
  assumes clean: "\<not>hash_map_output_collision s"
  shows "wp_event (hash x) (hash_new_collision_event s) s \<le>
    real (card (hash_map_output_values s))/real size"
proof (cases "fmlookup (HashMap s) x")
  case None
  let ?P = "\<lambda>y. hash_map_new_output_collision s
    (s\<lparr>HashMap:=fmupd x y (HashMap s)\<rparr>)"
  have "wp_event (hash x) (hash_new_collision_event s) s =
      Sigma_Algebra.measure (measure_pmf (hash_dist x s)) {y. ?P y}"
    by (simp add: wp_hash_event hash_new_collision_event_def)
  also have "... \<le> Sigma_Algebra.measure (measure_pmf (hash_dist x s))
      (hash_map_output_values s)"
    by (rule measure_pmf.finite_measure_mono_AE)
       (use hash_map_output_collision_after_fresh_updateD[OF clean None] in
         \<open>auto simp: hash_map_new_output_collision_def\<close>)
  also have "... = real (card (hash_map_output_values s))/real size"
    by (rule hash_dist_fresh_event[OF None])
  finally show ?thesis .
next
  case (Some y)
  have no_new: "\<not>hash_map_new_output_collision s
    (s\<lparr>HashMap:=fmupd x y (HashMap s)\<rparr>)"
    using no_hash_map_output_collision_after_known_update[OF clean Some]
    unfolding hash_map_new_output_collision_def by simp
  show ?thesis
    by (simp add: wp_hash_event hash_new_collision_event_def Some
      hash_dist_def option_default_dist_def no_new)
qed

lemma hash_range_budget_return:
  "hash_range_budget 0 (return x)"
  unfolding hash_range_budget_def by simp

lemma hash_collision_budget_return:
  "hash_collision_budget 0 (return x)"
  unfolding hash_collision_budget_def hash_new_collision_event_def
    hash_collision_budget_value_def hash_map_new_output_collision_def
  by simp

lemma hash_range_budget_hash:
  fixes x :: "'f protocol_hash_input"
  shows
    "hash_range_budget 1
      (hash x :: ('f, ('f, 'a) protocol_channel_scheme) state_monad)"
  unfolding hash_range_budget_def
  by (auto simp: hash_apply intro: card_hash_map_output_values_after_update_le)

lemma hash_collision_budget_hash:
  fixes x :: "'f protocol_hash_input"
  shows
    "hash_collision_budget 1
      (hash x :: ('f, ('f, 'a) protocol_channel_scheme) state_monad)"
  unfolding hash_collision_budget_def
  by (intro allI impI; rule order_trans[OF wp_hash_new_output_collision_bound];
      auto simp: hash_collision_budget_value_def divide_right_mono)

lemma hash_range_budget_get:
  "hash_range_budget 0
    (get :: (('f, 'a) protocol_channel_scheme,
      ('f, 'a) protocol_channel_scheme) state_monad)"
  unfolding hash_range_budget_def by simp

lemma hash_map_preserving_get:
  "hash_map_preserving
    (get :: (('f, 'a) protocol_channel_scheme,
      ('f, 'a) protocol_channel_scheme) state_monad)"
  unfolding hash_map_preserving_def by simp

lemma hash_map_preserving_assert:
  "hash_map_preserving
    (assert b :: (unit, ('f, 'a) protocol_channel_scheme) state_monad)"
  unfolding hash_map_preserving_def assert_def
  by (auto simp: throw_no_outcome elim!: set_pmf_bindE)

lemma hash_map_preserving_modify:
  assumes "\<And>s. HashMap (f s) = HashMap s"
  shows "hash_map_preserving (modify f)"
  using assms unfolding hash_map_preserving_def modify_def
  by (auto elim!: set_pmf_bindE)

lemma hash_target_program_get:
  "hash_target_program B 0
    (get :: (('f, 'a) protocol_channel_scheme,
      ('f, 'a) protocol_channel_scheme) state_monad)"
  by (rule hash_map_preserving_imp_hash_target_program_zero)
    (rule hash_map_preserving_get)


lemma floor_log_div2_le_self:
  "floor_log (n div 2) \<le> floor_log n"
  by (rule floor_log_le_iff) simp

lemma hash_range_target_collision_budget_return:
  "hash_range_budget 0 (return x) \<and> hash_target_program B 0 (return x) \<and>
   hash_collision_budget 0 (return x)"
  by (blast intro: hash_range_budget_return hash_target_program_return hash_collision_budget_return)

lemma hash_range_target_collision_budget_project:
  assumes projection: "m \<bind> (\<lambda>x. return (project x)) = n"
    and budget: "hash_range_budget q m \<and> hash_target_program B q m \<and> hash_collision_budget q m"
  shows "hash_range_budget q n \<and> hash_target_program B q n \<and> hash_collision_budget q n"
proof -
  have "hash_range_budget (q+0) (m \<bind> (\<lambda>x. return (project x))) \<and>
      hash_target_program B (q+0) (m \<bind> (\<lambda>x. return (project x))) \<and>
      hash_collision_budget (q+0) (m \<bind> (\<lambda>x. return (project x)))"
    by (rule hash_range_target_collision_budget_bind[OF budget hash_range_target_collision_budget_return])
  then show ?thesis using projection by simp
qed


lemma hash_range_target_collision_budget_of_projection:
  fixes m :: "('x, 'f protocol_channel) state_monad"
    and n :: "('y, 'f protocol_channel) state_monad"
  assumes projection: "m \<bind> (\<lambda>x. return (project x)) = n"
    and budget: "hash_range_budget q n \<and> hash_target_program B q n \<and> hash_collision_budget q n"
  shows "hash_range_budget q m \<and> hash_target_program B q m \<and> hash_collision_budget q m"
proof -
  have range: "hash_range_budget q m"
    using budget sm_projection_outcome[OF projection] unfolding hash_range_budget_def by blast
  have target: "hash_target_program B q m"
    by (rule hash_target_program_of_projection[OF projection]) (use budget in blast)
  have observer: "wp_event n (hash_new_collision_event s) s =
    wp_event m (hash_new_collision_event s) s" for s
    using wp_event_state_projection[OF projection, where b=False and
      E="\<lambda>t. hash_map_new_output_collision s t" and s=s]
    unfolding hash_new_collision_event_def outcome_state_event_def .
  have collision: "hash_collision_budget q m"
    using budget unfolding hash_collision_budget_def observer by blast
  show ?thesis using range target collision by blast
qed

lemma hash_range_budget_outcome:
  assumes budget: "hash_range_budget q m"
    and outcome: "Some (x,t) \<in> set_pmf (m s)"
  shows "card(hash_map_output_values t) \<le> card(hash_map_output_values s)+q"
  using budget outcome unfolding hash_range_budget_def by blast

end

setup \<open>Sign.root_path #> Sign.add_path "Security_Experiment"\<close>

context soundness
begin

lemma hash_map_preserving_imp_hash_collision_budget_zero_semantic:
  fixes m :: "('r, 'f protocol_channel) state_monad"
  assumes preserving: "hash_map_preserving m"
  shows "hash_collision_budget 0 m"
  unfolding hash_collision_budget_def
proof (intro allI impI)
  fix s :: "'f protocol_channel"
  assume clean: "\<not> hash_map_output_collision s"
  have same: "\<And>x t. Some (x, t) \<in> set_pmf (m s) \<Longrightarrow> HashMap t = HashMap s"
    using preserving unfolding hash_map_preserving_def by blast
  have zero: "wp_event m (hash_new_collision_event s) s = 0"
    using clean
    unfolding wp_event_zero_iff hash_new_collision_event_def
      hash_map_new_output_collision_def hash_map_output_collision_def
    by (auto simp: same split: option.splits prod.splits; blast)
  show "wp_event m (hash_new_collision_event s) s \<le>
      hash_collision_budget_value (card (hash_map_output_values s)) 0"
    unfolding hash_collision_budget_value_def by (simp add: zero)
qed

end

setup \<open>Sign.root_path #> Sign.add_path "Soundness_Oracle_Budgets"\<close>


end
