(*  Title:      Soundness_Conceptual_Table.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_Conceptual_Table
  imports
  "Stark.Soundness_Partial_Merkle"
begin

context soundness
begin

definition authenticated_value_at
  :: "('f, 'a) protocol_channel_scheme \<Rightarrow>
      'f \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'f \<Rightarrow> bool"
where
  "authenticated_value_at s r len i v \<longleftrightarrow>
    (\<exists>opn :: 'f authenticated_opening.
      authenticated_opening_in s opn \<and>
      opening_root opn = r \<and>
      opening_length opn = len \<and>
      opening_index opn = i \<and>
      opening_value opn = v)"

lemma authenticated_value_atI:
  assumes "authenticated_opening_in s opn"
    and "opening_root opn = r"
    and "opening_length opn = len"
    and "opening_index opn = i"
    and "opening_value opn = v"
  shows "authenticated_value_at s r len i v"
  using assms unfolding authenticated_value_at_def by blast

lemma authenticated_value_atE:
  assumes "authenticated_value_at s r len i v"
  obtains opn where
    "authenticated_opening_in s opn"
    "opening_root opn = r"
    "opening_length opn = len"
    "opening_index opn = i"
    "opening_value opn = v"
  using assms unfolding authenticated_value_at_def by blast

lemma authenticated_value_at_unique_if_clean:
  assumes clean: "\<not> hash_map_output_collision s"
    and v: "authenticated_value_at s r len i v"
    and v': "authenticated_value_at s r len i v'"
  shows "v = v'"
proof -
  from authenticated_value_atE[OF v] obtain opn where
    auth: "authenticated_opening_in s opn"
    and root: "opening_root opn = r"
    and len_eq: "opening_length opn = len"
    and idx: "opening_index opn = i"
    and val: "opening_value opn = v"
    by blast
  from authenticated_value_atE[OF v'] obtain opn' where
    auth': "authenticated_opening_in s opn'"
    and root': "opening_root opn' = r"
    and len_eq': "opening_length opn' = len"
    and idx': "opening_index opn' = i"
    and val': "opening_value opn' = v'"
    by blast
  show ?thesis
  proof (rule ccontr)
    assume "v \<noteq> v'"
    then have diff: "opening_value opn \<noteq> opening_value opn'"
      using val val' by simp
    have collision: "hash_map_output_collision s"
      by (rule inconsistent_authenticated_openings_imp_hash_collision
          [OF auth auth'])
        (use root root' len_eq len_eq' idx idx' diff in simp_all)
    then show False
      using clean by contradiction
  qed
qed

lemma authenticated_value_at_mono:
  assumes v: "authenticated_value_at s r len i x"
    and ext: "s \<le> t"
  shows "authenticated_value_at t r len i x"
proof -
  from authenticated_value_atE[OF v] obtain opn where
    auth: "authenticated_opening_in s opn"
    and root: "opening_root opn = r"
    and len_eq: "opening_length opn = len"
    and idx: "opening_index opn = i"
    and val: "opening_value opn = x"
    by blast
  have "authenticated_opening_in t opn"
    by (rule authenticated_opening_in_mono[OF auth ext])
  then show ?thesis
    by (rule authenticated_value_atI[OF _ root len_eq idx val])
qed

definition conceptual_opening_value
  :: "('f, 'a) protocol_channel_scheme \<Rightarrow> 'f \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'f"
where
  "conceptual_opening_value s r len i =
    (THE v. authenticated_value_at s r len i v)"

lemma conceptual_opening_value_eq_if_authenticated:
  assumes clean: "\<not> hash_map_output_collision s"
    and v: "authenticated_value_at s r len i x"
  shows "conceptual_opening_value s r len i = x"
  unfolding conceptual_opening_value_def
proof (rule the_equality)
  show "authenticated_value_at s r len i x"
    by (rule v)
next
  fix y
  assume "authenticated_value_at s r len i y"
  then show "y = x"
    using authenticated_value_at_unique_if_clean[OF clean _ v] by blast
qed

definition conceptual_table
  :: "('f, 'a) protocol_channel_scheme \<Rightarrow> 'f \<Rightarrow> nat \<Rightarrow> 'f list"
where
  "conceptual_table s r len =
    map (conceptual_opening_value s r len) [0..<len]"

lemma length_conceptual_table[simp]:
  "length (conceptual_table s r len) = len"
  unfolding conceptual_table_def by simp

lemma conceptual_table_nth:
  assumes "i < len"
  shows "conceptual_table s r len ! i = conceptual_opening_value s r len i"
  using assms unfolding conceptual_table_def by simp

lemma conceptual_table_agrees_with_authenticated_opening:
  assumes clean: "\<not> hash_map_output_collision s"
    and auth: "authenticated_opening_in s opn"
    and root: "opening_root opn = r"
    and len_eq: "opening_length opn = len"
    and idx_bound: "opening_index opn < len"
  shows
    "conceptual_table s r len ! opening_index opn = opening_value opn"
proof -
  have v:
    "authenticated_value_at s r len (opening_index opn)
      (opening_value opn)"
    by (rule authenticated_value_atI[OF auth root len_eq refl refl])
  have "conceptual_table s r len ! opening_index opn =
      conceptual_opening_value s r len (opening_index opn)"
    by (rule conceptual_table_nth[OF idx_bound])
  also have "... = opening_value opn"
    by (rule conceptual_opening_value_eq_if_authenticated[OF clean v])
  finally show ?thesis .
qed

lemma conceptual_table_agrees_with_partial_authenticated_table:
  assumes clean: "\<not> hash_map_output_collision s"
    and table: "partial_authenticated_table r len openings s"
    and opn_in: "opn \<in> set openings"
  shows
    "conceptual_table s r len ! opening_index opn = opening_value opn"
proof -
  have auth: "authenticated_opening_in s opn"
    using table opn_in unfolding partial_authenticated_table_def by blast
  have root: "opening_root opn = r"
    using table opn_in unfolding partial_authenticated_table_def by blast
  have len_eq: "opening_length opn = len"
    using table opn_in unfolding partial_authenticated_table_def by blast
  have idx_bound: "opening_index opn < len"
    using auth len_eq unfolding authenticated_opening_in_def by simp
  show ?thesis
    by (rule conceptual_table_agrees_with_authenticated_opening
        [OF clean auth root len_eq idx_bound])
qed

end

setup \<open>Sign.root_path #> Sign.add_path "Soundness_FRI_First_Root_RO_State_Relation"\<close>
context soundness
begin

lemma merkle_path_bound_cong_hash_map:
  assumes map_eq: "HashMap s = HashMap t"
  shows "merkle_path_bound rt len idx v path s =
    merkle_path_bound rt len idx v path t"
  using map_eq
  by (induction path arbitrary: rt len idx v) auto

lemma authenticated_opening_in_cong_hash_map:
  assumes map_eq: "HashMap s = HashMap t"
  shows "authenticated_opening_in s opening = authenticated_opening_in t opening"
  unfolding authenticated_opening_in_def
  using merkle_path_bound_cong_hash_map[OF map_eq]
  by simp

lemma authenticated_value_at_cong_hash_map:
  assumes map_eq: "HashMap s = HashMap t"
  shows "authenticated_value_at s r len i v =
    authenticated_value_at t r len i v"
  unfolding authenticated_value_at_def
  using authenticated_opening_in_cong_hash_map[OF map_eq]
  by blast

lemma conceptual_opening_value_cong_hash_map:
  assumes map_eq: "HashMap s = HashMap t"
  shows "conceptual_opening_value s r len i =
    conceptual_opening_value t r len i"
proof -
  have "(\<lambda>v. authenticated_value_at s r len i v) =
      (\<lambda>v. authenticated_value_at t r len i v)"
    by (rule ext)
      (rule authenticated_value_at_cong_hash_map[OF map_eq])
  then show ?thesis
    unfolding conceptual_opening_value_def by simp
qed

lemma conceptual_table_cong_hash_map:
  assumes map_eq: "HashMap s = HashMap t"
  shows "conceptual_table s r len = conceptual_table t r len"
  unfolding conceptual_table_def
  using conceptual_opening_value_cong_hash_map[OF map_eq]
  by simp

end
setup \<open>Sign.root_path #> Sign.add_path "Soundness_Conceptual_Table"\<close>

end
