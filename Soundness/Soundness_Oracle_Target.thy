(*  Title:      Soundness_Oracle_Target.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_Oracle_Target
  imports
  "Stark.Soundness_Core_WP" "Stark.SPMF_Cached_Oracle"
begin

context soundness
begin

definition hash_map_new_output_collision
  :: "('f, 'a) protocol_channel_scheme \<Rightarrow>
      ('f, 'a) protocol_channel_scheme \<Rightarrow> bool"
  where
    "hash_map_new_output_collision initial final \<longleftrightarrow>
      \<not> hash_map_output_collision initial \<and>
      hash_map_output_collision final"

definition hash_new_collision_event
  :: "('f, 'a) protocol_channel_scheme \<Rightarrow>
      ('r \<times> ('f, 'a) protocol_channel_scheme) option \<Rightarrow> bool"
  where
    "hash_new_collision_event s out \<longleftrightarrow>
      (case out of
        None \<Rightarrow> False
      | Some (_, t) \<Rightarrow> hash_map_new_output_collision s t)"

definition hash_map_new_output_hit
  :: "'f set \<Rightarrow>
      ('f, 'a) protocol_channel_scheme \<Rightarrow>
      ('f, 'a) protocol_channel_scheme \<Rightarrow> bool"
  where hash_map_new_output_hit_shared_def:
    "hash_map_new_output_hit B initial final \<longleftrightarrow>
      fmap_new_output B (HashMap initial) (HashMap final)"

lemma hash_map_new_output_hit_def:
  fixes B :: "'f set" and initial final :: "('f,'a) protocol_channel_scheme"
  shows "hash_map_new_output_hit B initial final \<longleftrightarrow>
      (\<exists>x y.
        fmlookup (HashMap initial) x = None \<and>
        fmlookup (HashMap final) x = Some y \<and>
        y \<in> B)"
  by (simp add: hash_map_new_output_hit_shared_def fmap_new_output_def)

definition hash_new_output_hit_event
  :: "'f set \<Rightarrow>
      ('f, 'a) protocol_channel_scheme \<Rightarrow>
      ('r \<times> ('f, 'a) protocol_channel_scheme) option \<Rightarrow> bool"
  where
    "hash_new_output_hit_event B s out \<longleftrightarrow>
      (case out of
        None \<Rightarrow> False
      | Some (_, t) \<Rightarrow> hash_map_new_output_hit B s t)"

lemma hash_map_new_output_hit_subset:
  assumes subset: "A \<subseteq> B"
    and hit: "hash_map_new_output_hit A s t"
  shows "hash_map_new_output_hit B s t"
  using subset hit unfolding hash_map_new_output_hit_def by blast

lemma hash_map_new_output_hit_after_update:
  "hash_map_new_output_hit B s
      (s\<lparr>HashMap := fmupd x y (HashMap s)\<rparr>) \<longleftrightarrow>
    fmlookup (HashMap s) x = None \<and> y \<in> B"
  by (simp add: hash_map_new_output_hit_shared_def)

lemma hash_map_new_output_hit_trans_decomp:
  assumes ext_st: "s \<le> t"
    and ext_tu: "t \<le> u"
    and hit: "hash_map_new_output_hit B s u"
  shows
    "hash_map_new_output_hit B s t \<or>
     hash_map_new_output_hit B t u"
proof (rule ccontr)
  assume no_hit:
    "\<not> (hash_map_new_output_hit B s t \<or> hash_map_new_output_hit B t u)"
  have maps: "HashMap t \<subseteq>\<^sub>f HashMap u"
    unfolding fmsubset_alt_def fmpred_iff
    by (meson hash_extension_lookup[OF _ ext_tu])
  show False using hit no_hit fmap_lookup_pullback[OF maps]
    unfolding hash_map_new_output_hit_shared_def fmap_new_output_def by blast
qed

definition hash_extension_preserving
  :: "('r, ('f, 'a) protocol_channel_scheme) state_monad \<Rightarrow> bool"
  where
    "hash_extension_preserving m \<longleftrightarrow>
      (\<forall>s x t.
        Some (x, t) \<in> set_pmf (m s) \<longrightarrow> s \<le> t)"

definition hash_map_preserving
  :: "('r, ('f, 'a) protocol_channel_scheme) state_monad \<Rightarrow> bool"
  where
    "hash_map_preserving m \<longleftrightarrow>
      (\<forall>s x t.
        Some (x, t) \<in> set_pmf (m s) \<longrightarrow>
        HashMap t = HashMap s)"

lemma hash_map_preserving_imp_hash_extension_preserving:
  assumes "hash_map_preserving m"
  shows "hash_extension_preserving m"
  using assms
  unfolding hash_map_preserving_def hash_extension_preserving_def
    less_eq_hash_ext_def less_eq_fmap_def
  by auto

lemma hash_extension_preserving_return:
  "hash_extension_preserving (return x)"
  unfolding hash_extension_preserving_def
  by (intro allI impI) (simp add: hash_ext_refl)

lemma hash_extension_preserving_bind:
  fixes m :: "('x, ('f, 'a) protocol_channel_scheme) state_monad"
    and k :: "'x \<Rightarrow> ('y, ('f, 'a) protocol_channel_scheme) state_monad"
  assumes m_ext: "hash_extension_preserving m"
    and k_ext: "\<And>x. hash_extension_preserving (k x)"
  shows "hash_extension_preserving (m \<bind> k)"
  unfolding hash_extension_preserving_def
proof (intro allI impI)
  fix s y u
  assume outcome: "Some (y, u) \<in> set_pmf ((m \<bind> k) s)"
  from outcome obtain x t where m_out:
      "Some (x, t) \<in> set_pmf (m s)"
    and k_out: "Some (y, u) \<in> set_pmf ((k x) t)"
    by (auto elim!: set_pmf_bindE)
  have ext_st: "s \<le> t"
    using m_ext m_out unfolding hash_extension_preserving_def by blast
  have ext_tu: "t \<le> u"
    using k_ext[of x] k_out unfolding hash_extension_preserving_def by blast
  show "s \<le> u"
    by (rule hash_ext_trans[OF ext_st ext_tu])
qed

definition hash_target_budget_value
  :: "'f set \<Rightarrow> nat \<Rightarrow> real"
  where
    "hash_target_budget_value B n =
      real (n * card B) / real size"

definition hash_target_budget
  :: "'f set \<Rightarrow> nat \<Rightarrow>
      ('r, ('f, 'a) protocol_channel_scheme) state_monad \<Rightarrow> bool"
  where
    "hash_target_budget B n m \<longleftrightarrow>
      (\<forall>s.
        wp_event m (hash_new_output_hit_event B s) s \<le>
          hash_target_budget_value B n)"

lemma hash_target_budget_value_add:
  "hash_target_budget_value B n + hash_target_budget_value B m =
    hash_target_budget_value B (n + m)"
  unfolding hash_target_budget_value_def
  by (simp add: add_divide_distrib algebra_simps)

lemma hash_target_budget_value_nonneg [simp]:
  "0 \<le> hash_target_budget_value B n"
  by (simp add: hash_target_budget_value_def)

lemma hash_map_new_output_hit_refl[simp]:
  "\<not> hash_map_new_output_hit B s s"
  unfolding hash_map_new_output_hit_def by auto

lemma hash_target_budget_return:
  "hash_target_budget B 0 (return x)"
  unfolding hash_target_budget_def hash_target_budget_value_def
    hash_new_output_hit_event_def
  by simp

lemma hash_map_preserving_no_new_output_hit_on_support:
  assumes preserving: "hash_map_preserving m"
    and support: "out \<in> set_pmf (m s)"
  shows "\<not> hash_new_output_hit_event B s out"
  using preserving support
  unfolding hash_map_preserving_def hash_new_output_hit_event_def
    hash_map_new_output_hit_def
  by (cases out) (auto split: prod.splits)

lemma hash_map_preserving_imp_hash_target_budget_zero:
  assumes preserving: "hash_map_preserving m"
  shows "hash_target_budget B 0 m"
proof -
  have zero: "\<And>s. wp_event m (hash_new_output_hit_event B s) s = 0"
    by (simp add: wp_event_zero_iff
        hash_map_preserving_no_new_output_hit_on_support[OF preserving])
  show ?thesis
    unfolding hash_target_budget_def hash_target_budget_value_def
    by (simp add: zero)
qed

lemma hash_new_output_hit_bind_bound:
  fixes m :: "('x, ('f, 'a) protocol_channel_scheme) state_monad"
    and k :: "'x \<Rightarrow> ('y, ('f, 'a) protocol_channel_scheme) state_monad"
  assumes head_ext: "\<And>x t. Some (x,t) \<in> set_pmf (m s) \<Longrightarrow> s \<le> t"
    and tail_ext: "\<And>x t y u. Some (x,t) \<in> set_pmf (m s) \<Longrightarrow>
      Some (y,u) \<in> set_pmf ((k x) t) \<Longrightarrow> t \<le> u"
    and head_bound: "wp_event m (hash_new_output_hit_event B s) s \<le> C"
    and tail_bound: "\<And>x t. Some (x,t) \<in> set_pmf (m s) \<Longrightarrow>
      wp_event (k x) (hash_new_output_hit_event B t) t \<le> D"
    and nonneg: "0 \<le> D"
  shows "wp_event (m \<bind> k) (hash_new_output_hit_event B s) s \<le> C + D"
  by (rule wp_event_bind_union_bound[
        where A="hash_new_output_hit_event B s"
          and D="\<lambda>x t. hash_new_output_hit_event B t"])
     (use assms in \<open>auto simp: hash_new_output_hit_event_def
       intro: head_ext tail_ext dest: hash_map_new_output_hit_trans_decomp\<close>)

lemma hash_target_budget_bind:
  fixes m :: "('x, ('f, 'a) protocol_channel_scheme) state_monad"
    and k :: "'x \<Rightarrow> ('y, ('f, 'a) protocol_channel_scheme) state_monad"
  assumes m_ext: "hash_extension_preserving m"
    and m_budget: "hash_target_budget B n m"
    and k_ext: "\<And>x. hash_extension_preserving (k x)"
    and k_budget: "\<And>x. hash_target_budget B n' (k x)"
  shows "hash_target_budget B (n + n') (m \<bind> k)"
  unfolding hash_target_budget_def
proof (intro allI)
  fix s :: "('f, 'a) protocol_channel_scheme"
  have "wp_event (m \<bind> k) (hash_new_output_hit_event B s) s \<le>
      hash_target_budget_value B n + hash_target_budget_value B n'"
    by (rule hash_new_output_hit_bind_bound)
       (use assms in \<open>auto simp: hash_extension_preserving_def hash_target_budget_def\<close>)
  then show "wp_event (m \<bind> k) (hash_new_output_hit_event B s) s \<le>
      hash_target_budget_value B (n + n')"
    by (simp only: hash_target_budget_value_add)
qed

definition hash_target_program
  :: "'f set \<Rightarrow> nat \<Rightarrow>
      ('r, ('f, 'a) protocol_channel_scheme) state_monad \<Rightarrow> bool"
  where
    "hash_target_program B n m \<longleftrightarrow>
      hash_extension_preserving m \<and> hash_target_budget B n m"

lemma hash_target_program_extension:
  assumes "hash_target_program B n m"
  shows "hash_extension_preserving m"
  using assms unfolding hash_target_program_def by simp

lemma hash_target_program_budget:
  assumes "hash_target_program B n m"
  shows "hash_target_budget B n m"
  using assms unfolding hash_target_program_def by simp

lemma hash_target_program_return:
  "hash_target_program B 0 (return x)"
  unfolding hash_target_program_def
  by (intro conjI hash_extension_preserving_return hash_target_budget_return)

lemma hash_map_preserving_imp_hash_target_program_zero:
  assumes "hash_map_preserving m"
  shows "hash_target_program B 0 m"
  unfolding hash_target_program_def
  using assms hash_map_preserving_imp_hash_extension_preserving
    hash_map_preserving_imp_hash_target_budget_zero
  by blast

lemma hash_target_program_bind:
  fixes m :: "('x, ('f, 'a) protocol_channel_scheme) state_monad"
    and k :: "'x \<Rightarrow> ('y, ('f, 'a) protocol_channel_scheme) state_monad"
  assumes m: "hash_target_program B n m"
    and k: "\<And>x. hash_target_program B n' (k x)"
  shows "hash_target_program B (n + n') (m \<bind> k)"
  unfolding hash_target_program_def
proof (intro conjI)
  show "hash_extension_preserving (m \<bind> k)"
    by (rule hash_extension_preserving_bind)
      (use m k in \<open>simp_all add: hash_target_program_def\<close>)
  show "hash_target_budget B (n + n') (m \<bind> k)"
    by (rule hash_target_budget_bind)
      (use m k in \<open>simp_all add: hash_target_program_def\<close>)
qed

lemma hash_extension_preserving_bind_on_outcomes:
  fixes m :: "('x, ('f, 'a) protocol_channel_scheme) state_monad"
    and k :: "'x \<Rightarrow> ('y, ('f, 'a) protocol_channel_scheme) state_monad"
  assumes m_ext: "hash_extension_preserving m"
    and k_ext:
      "\<And>s x t. Some (x, t) \<in> set_pmf (m s) \<Longrightarrow>
        hash_extension_preserving (k x)"
  shows "hash_extension_preserving (m \<bind> k)"
  unfolding hash_extension_preserving_def
proof (intro allI impI)
  fix s y u
  assume outcome: "Some (y, u) \<in> set_pmf ((m \<bind> k) s)"
  from outcome obtain x t where m_out:
      "Some (x, t) \<in> set_pmf (m s)"
    and k_out: "Some (y, u) \<in> set_pmf ((k x) t)"
    by (auto elim!: set_pmf_bindE)
  have ext_st: "s \<le> t"
    using m_ext m_out unfolding hash_extension_preserving_def by blast
  have ext_tu: "t \<le> u"
    using k_ext[OF m_out] k_out
    unfolding hash_extension_preserving_def by blast
  show "s \<le> u"
    by (rule hash_ext_trans[OF ext_st ext_tu])
qed

lemma hash_target_budget_bind_on_outcomes:
  fixes m :: "('x, ('f, 'a) protocol_channel_scheme) state_monad"
    and k :: "'x \<Rightarrow> ('y, ('f, 'a) protocol_channel_scheme) state_monad"
  assumes m_ext: "hash_extension_preserving m"
    and m_budget: "hash_target_budget B n m"
    and k_ext:
      "\<And>s x t. Some (x, t) \<in> set_pmf (m s) \<Longrightarrow>
        hash_extension_preserving (k x)"
    and k_budget:
      "\<And>s x t. Some (x, t) \<in> set_pmf (m s) \<Longrightarrow>
        hash_target_budget B n' (k x)"
  shows "hash_target_budget B (n + n') (m \<bind> k)"
  unfolding hash_target_budget_def
proof (intro allI)
  fix s :: "('f, 'a) protocol_channel_scheme"
  have "wp_event (m \<bind> k) (hash_new_output_hit_event B s) s \<le>
      hash_target_budget_value B n + hash_target_budget_value B n'"
    by (rule hash_new_output_hit_bind_bound)
       (use assms in \<open>auto simp: hash_extension_preserving_def hash_target_budget_def\<close>)
  then show "wp_event (m \<bind> k) (hash_new_output_hit_event B s) s \<le>
      hash_target_budget_value B (n + n')"
    by (simp only: hash_target_budget_value_add)
qed

lemma hash_target_program_bind_on_outcomes:
  fixes m :: "('x, ('f, 'a) protocol_channel_scheme) state_monad"
    and k :: "'x \<Rightarrow> ('y, ('f, 'a) protocol_channel_scheme) state_monad"
  assumes m: "hash_target_program B n m"
    and k:
      "\<And>s x t. Some (x, t) \<in> set_pmf (m s) \<Longrightarrow>
        hash_target_program B n' (k x)"
  shows "hash_target_program B (n + n') (m \<bind> k)"
  unfolding hash_target_program_def
proof (intro conjI)
  show "hash_extension_preserving (m \<bind> k)"
    by (rule hash_extension_preserving_bind_on_outcomes)
      (use m k in \<open>simp_all add: hash_target_program_def\<close>)
  show "hash_target_budget B (n + n') (m \<bind> k)"
    by (rule hash_target_budget_bind_on_outcomes)
      (use m k in \<open>simp_all add: hash_target_program_def\<close>)
qed



lemma hash_new_output_hit_event_as_state_event:
  "hash_new_output_hit_event B a = outcome_state_event False
    (\<lambda>t. hash_map_new_output_hit B a t)"
  by (rule ext) (simp add: hash_new_output_hit_event_def outcome_state_event_def
    split: option.splits prod.splits)

lemma hash_extension_preserving_of_projection:
  assumes projection: "m \<bind> (\<lambda>x. return (f x)) = n"
    and extension: "hash_extension_preserving n"
  shows "hash_extension_preserving m"
  using sm_projection_outcome[OF projection] extension
  unfolding hash_extension_preserving_def by blast

lemma hash_target_program_of_projection:
  fixes m :: "('x, 'f protocol_channel) state_monad"
    and n :: "('y, 'f protocol_channel) state_monad"
    and project :: "'x \<Rightarrow> 'y"
  assumes projection:
      "m \<bind> (\<lambda>x. return (project x)) = n"
    and program: "hash_target_program B q n"
  shows "hash_target_program B q m"
proof -
  have extension: "hash_extension_preserving m"
    using program unfolding hash_target_program_def
    by (blast intro: hash_extension_preserving_of_projection[OF projection])
  have event: "wp_event n (hash_new_output_hit_event B s) s =
      wp_event m (hash_new_output_hit_event B s) s" for s
    by (simp only: hash_new_output_hit_event_as_state_event
      wp_event_state_projection[OF projection])
  show ?thesis using program extension
    unfolding hash_target_program_def hash_target_budget_def event by blast
qed

end

setup \<open>Sign.root_path #> Sign.add_path "Soundness_FRI_First_Root_Augmented_Experiment"\<close>

context soundness
begin

lemma wp_event_bind_target_budget_bound_if_event:
  fixes m :: "('x, ('f, 'a) protocol_channel_scheme) state_monad"
    and k :: "'x \<Rightarrow> ('y, ('f, 'a) protocol_channel_scheme) state_monad"
  assumes none: "\<not>E None"
    and event_imp: "\<And>x t out. Some (x,t) \<in> set_pmf (m s) \<Longrightarrow>
      out \<in> set_pmf ((k x) t) \<Longrightarrow> E out \<Longrightarrow>
      hash_new_output_hit_event (B x t) t out"
    and budget: "\<And>x t. Some (x,t) \<in> set_pmf (m s) \<Longrightarrow>
      hash_target_budget (B x t) n (k x)"
    and value_bound: "\<And>x t. Some (x,t) \<in> set_pmf (m s) \<Longrightarrow>
      (\<exists>out\<in>set_pmf ((k x) t). E out) \<Longrightarrow>
      hash_target_budget_value (B x t) n \<le> C"
  and nonneg: "0 \<le> C"
  shows "wp_event (m \<bind> k) E s \<le> C"
proof (rule wp_event_bind_le_const[where Q=E and m=m and k=k and s=s and C=C, OF none _ nonneg])
  fix x t
  assume head: "Some (x,t) \<in> set_pmf (m s)"
  show "wp_event (k x) E t \<le> C"
  proof (rule wp_event_conditional_bound[
      where E=E and m="k x" and s=t and A="hash_new_output_hit_event (B x t) t"
        and cost="hash_target_budget_value (B x t) n", OF none _ _ _ nonneg])
    show "out \<in> set_pmf ((k x) t) \<Longrightarrow> E out \<Longrightarrow>
      hash_new_output_hit_event (B x t) t out" for out
      by (rule event_imp[OF head])
    show "wp_event (k x) (hash_new_output_hit_event (B x t) t) t \<le> hash_target_budget_value (B x t) n"
      using budget[OF head] unfolding hash_target_budget_def by blast
    show "(\<exists>out\<in>set_pmf ((k x) t). E out) \<Longrightarrow>
      hash_target_budget_value (B x t) n \<le> C"
      by (rule value_bound[OF head])
  qed
qed

lemma wp_event_bind_output_state_dependent_new_output_bound_by_target_budget:
  fixes m :: "('x, ('f, 'a) protocol_channel_scheme) state_monad"
    and k :: "'x \<Rightarrow> ('y, ('f, 'a) protocol_channel_scheme) state_monad"
  assumes none: "\<not> E None"
    and event_imp:
      "\<And>x t out. Some (x, t) \<in> set_pmf (m s) \<Longrightarrow>
        out \<in> set_pmf ((k x) t) \<Longrightarrow>
        E out \<Longrightarrow> hash_new_output_hit_event (B x t) t out"
    and budget:
      "\<And>x t. Some (x, t) \<in> set_pmf (m s) \<Longrightarrow>
        hash_target_budget (B x t) n (k x)"
    and value_bound:
      "\<And>x t. Some (x, t) \<in> set_pmf (m s) \<Longrightarrow>
        hash_target_budget_value (B x t) n \<le> C"
  and nonneg: "0 \<le> C"
  shows "wp_event (m \<bind> k) E s \<le> C"
by (rule wp_event_bind_target_budget_bound_if_event[where E=E, OF none])
    (auto intro: event_imp budget value_bound nonneg)

end

setup \<open>Sign.root_path #> Sign.add_path "Soundness_Oracle_Target"\<close>

context soundness
begin

text \<open>Target cardinality is capped on supported tails realizing the event.
The head and continuation keep their original probability distributions.\<close>

lemma wp_event_bind_target_card_bound_if_event:
  fixes m :: "('x, ('f, 'a) protocol_channel_scheme) state_monad"
    and k :: "'x \<Rightarrow> ('y, ('f, 'a) protocol_channel_scheme) state_monad"
  assumes none: "\<not> E None"
    and event_imp: "\<And>x t out. Some (x,t) \<in> set_pmf (m s) \<Longrightarrow>
      out \<in> set_pmf ((k x) t) \<Longrightarrow> E out \<Longrightarrow>
      hash_new_output_hit_event (B x t) t out"
    and budget: "\<And>x t. Some (x,t) \<in> set_pmf (m s) \<Longrightarrow>
      hash_target_budget (B x t) n (k x)"
    and card_bound: "\<And>x t. Some (x,t) \<in> set_pmf (m s) \<Longrightarrow>
      (\<exists>out\<in>set_pmf ((k x) t). E out) \<Longrightarrow> card (B x t) \<le> c"
  shows "wp_event (m \<bind> k) E s \<le> real (n*c) / real size"
proof (rule wp_event_bind_target_budget_bound_if_event[
    where m=m and k=k and s=s and E=E and B=B and n=n])
  show "\<not> E None" by (rule none)
next
  show "\<And>x t out. Some (x,t) \<in> set_pmf (m s) \<Longrightarrow>
      out \<in> set_pmf ((k x) t) \<Longrightarrow> E out \<Longrightarrow>
      hash_new_output_hit_event (B x t) t out"
    by (rule event_imp)
next
  show "\<And>x t. Some (x,t) \<in> set_pmf (m s) \<Longrightarrow>
      hash_target_budget (B x t) n (k x)"
    by (rule budget)
next
  fix x t
  assume head: "Some (x,t) \<in> set_pmf (m s)"
    and witness: "\<exists>out\<in>set_pmf ((k x) t). E out"
  have numerator: "n * card (B x t) \<le> n*c"
    by (rule mult_left_mono[OF card_bound[OF head witness]]) simp
  show "hash_target_budget_value (B x t) n \<le> real (n*c) / real size"
    unfolding hash_target_budget_value_def
    by (rule real_nat_divide_right_mono[OF numerator])
next
  show "0 \<le> real (n*c) / real size" by simp
qed

end

end
