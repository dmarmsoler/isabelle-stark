(*  Title:      Soundness_Merkle_Prefix_Target.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_Merkle_Prefix_Target
  imports
  "Stark.Soundness_Conceptual_Table" "Stark.Soundness_Oracle_Target" "Stark.Staged_Security_Experiment_Composition_Tree_Output"
begin

context soundness
begin

definition hash_map_merkle_child_values
  :: "('f, 'a) protocol_channel_scheme \<Rightarrow> 'f set"
where
  "hash_map_merkle_child_values s =
    {y. \<exists>x z. fmlookup (HashMap s) x = Some z \<and>
      merkle_node_child_output_relation x y}"

definition merkle_prefix_path_targets
  :: "'f set \<Rightarrow> ('f, 'a) protocol_channel_scheme \<Rightarrow> 'f set"
where
  "merkle_prefix_path_targets roots s =
    roots \<union> hash_map_merkle_child_values s"

lemma hash_map_merkle_child_values_subset_images:
  "hash_map_merkle_child_values s \<subseteq>
    Set.image
      (\<lambda>x. case x of MerkleNode l r \<Rightarrow> l | _ \<Rightarrow> 0)
      (fmdom' (HashMap s)) \<union>
    Set.image
      (\<lambda>x. case x of MerkleNode l r \<Rightarrow> r | _ \<Rightarrow> 0)
      (fmdom' (HashMap s))"
  unfolding hash_map_merkle_child_values_def
    merkle_node_child_output_relation_def
proof (rule subsetI)
  fix child
  assume hit: "child \<in> {y. \<exists>key value.
    fmlookup (HashMap s) key = Some value \<and>
    (\<exists>other. key = MerkleNode y other \<or> key = MerkleNode other y)}"
  then obtain l r where node: "MerkleNode l r \<in> fmdom' (HashMap s)"
    and child: "child = l \<or> child = r"
    by (force simp: fmlookup_dom'_iff)
  show "child \<in>
    (\<lambda>x. case x of MerkleNode l r \<Rightarrow> l | _ \<Rightarrow> 0) ` fmdom' (HashMap s) \<union>
    (\<lambda>x. case x of MerkleNode l r \<Rightarrow> r | _ \<Rightarrow> 0) ` fmdom' (HashMap s)"
    using child by (auto intro: rev_image_eqI[OF node])
qed

lemma card_hash_map_merkle_child_values_le:
  "card (hash_map_merkle_child_values s) \<le>
    2 * card (fmdom' (HashMap s))"
proof -
  let ?D = "fmdom' (HashMap s)"
  let ?L =
    "Set.image
      (\<lambda>x. case x of MerkleNode l r \<Rightarrow> l | _ \<Rightarrow> 0) ?D"
  let ?R =
    "Set.image
      (\<lambda>x. case x of MerkleNode l r \<Rightarrow> r | _ \<Rightarrow> 0) ?D"
  have "card (hash_map_merkle_child_values s) \<le> card (?L \<union> ?R)"
    by (rule card_mono)
      (simp_all add: hash_map_merkle_child_values_subset_images)
  also have "... \<le> card ?L + card ?R"
    by (rule card_Un_le)
  also have "... \<le> card ?D + card ?D"
    by (rule add_mono; rule card_image_le; simp)
  also have "... = 2 * card ?D"
    by simp
  finally show ?thesis .
qed

lemma card_merkle_prefix_path_targets_le:
  assumes finite_roots: "finite roots"
  shows "card (merkle_prefix_path_targets roots s) \<le>
    card roots + 2 * card (fmdom' (HashMap s))"
proof -
  have "card (merkle_prefix_path_targets roots s) \<le>
      card roots + card (hash_map_merkle_child_values s)"
    unfolding merkle_prefix_path_targets_def
    by (rule card_Un_le)
  also have "... \<le> card roots + 2 * card (fmdom' (HashMap s))"
    by (rule add_left_mono[OF card_hash_map_merkle_child_values_le])
  finally show ?thesis .
qed



lemma card_fmdom_le_hash_map_output_values_if_no_collision:
  assumes clean: "\<not> hash_map_output_collision s"
  shows
    "card (fmdom' (HashMap s)) \<le>
      card (hash_map_output_values s)"
proof -
  have same: "card (fmdom' (HashMap s)) = card (fmran' (HashMap s))"
    by (rule fmap_unique_domain_range_card)
      (use clean in \<open>auto simp: hash_map_output_collision_def\<close>)
  show ?thesis using same by (simp add: hash_map_output_values_fmran)
qed

lemma card_merkle_prefix_path_targets_le_if_no_collision:
  assumes finite_roots: "finite roots"
    and clean: "\<not> hash_map_output_collision s"
  shows "card (merkle_prefix_path_targets roots s) \<le>
    card roots + 2 * card (hash_map_output_values s)"
proof -
  have "card (merkle_prefix_path_targets roots s) \<le>
      card roots + 2 * card (fmdom' (HashMap s))"
    by (rule card_merkle_prefix_path_targets_le[OF finite_roots])
  also have "... \<le> card roots + 2 * card (hash_map_output_values s)"
    using card_fmdom_le_hash_map_output_values_if_no_collision[OF clean]
    by simp
  finally show ?thesis .
qed

lemma merkle_prefix_path_targets_mono:
  assumes "A \<subseteq> B"
  shows "merkle_prefix_path_targets A s \<subseteq>
    merkle_prefix_path_targets B s"
  using assms unfolding merkle_prefix_path_targets_def by blast

lemma merkle_path_bound_lookup_certificate:
  "lookup_path_certificate MerkleLeaf
    (\<lambda>(len,idx) child sibling.
      if idx<len div 2 then MerkleNode child sibling else MerkleNode sibling child)
    (\<lambda>(len,idx). (len div 2, if idx<len div 2 then idx else idx-len div 2))
    (HashMap s) rt (len,idx) v path \<longleftrightarrow> merkle_path_bound rt len idx v path s"
  by (rule merkle_path_lookup_certificate_iff)

lemma merkle_path_bound_pullback_or_prefix_target_hit:
  assumes ext: "s \<le> t"
    and bound: "merkle_path_bound rt len idx v path t"
  shows
    "merkle_path_bound rt len idx v path s \<or>
     hash_map_new_output_hit
       (merkle_prefix_path_targets {rt} s) s t"
proof -
  let ?node = "\<lambda>(len,idx) child sibling.
    if idx<len div 2 then MerkleNode child sibling else MerkleNode sibling child"
  let ?next = "\<lambda>(len,idx). (len div 2, if idx<len div 2 then idx else idx-len div 2)"
  let ?B = "merkle_prefix_path_targets {rt} s"
  have maps: "HashMap s \<subseteq>\<^sub>f HashMap t"
    unfolding fmsubset_alt_def fmpred_iff
    using hash_extension_lookup[OF _ ext] by blast
  have path: "lookup_path_certificate MerkleLeaf ?node ?next (HashMap t) rt (len,idx) v path"
    using bound by (simp add: merkle_path_bound_lookup_certificate)
  have target: "rt\<in>?B" unfolding merkle_prefix_path_targets_def by simp
  have closed: "\<And>position child sibling parent.
    fmlookup (HashMap s) (?node position child sibling)=Some parent \<Longrightarrow> child\<in>?B"
    unfolding merkle_prefix_path_targets_def hash_map_merkle_child_values_def
      merkle_node_child_output_relation_def
    by (auto split: prod.splits if_splits)
  have "(\<exists>keys. lookup_path_trace MerkleLeaf ?node ?next (HashMap s)
      (len,idx) v path=Some(rt,keys)) \<or>
    fmap_new_output_hit ?B (HashMap s) (HashMap t)"
    by (rule lookup_path_trace_pullback_or_target_hit[OF maps path target]) (rule closed)
  then show ?thesis
    by (simp add: lookup_path_trace_certificate[symmetric]
      merkle_path_bound_lookup_certificate
      fmap_new_output_hit_def fmap_new_output_def hash_map_new_output_hit_shared_def)
qed

lemma authenticated_opening_pullback_or_prefix_target_hit:
  assumes ext: "s \<le> t" and auth: "authenticated_opening_in t opening"
  shows "authenticated_opening_in s opening \<or>
    hash_map_new_output_hit (merkle_prefix_path_targets {opening_root opening} s) s t"
  using merkle_path_bound_pullback_or_prefix_target_hit[OF ext] auth
  unfolding authenticated_opening_in_def by blast

lemma partial_authenticated_table_pullback_or_prefix_target_hit:
  assumes ext: "s \<le> t" and auth: "partial_authenticated_table rt len openings t"
  shows "partial_authenticated_table rt len openings s \<or>
    hash_map_new_output_hit (merkle_prefix_path_targets {rt} s) s t"
  using authenticated_opening_pullback_or_prefix_target_hit[OF ext] auth
  unfolding partial_authenticated_table_def by fastforce

lemma authenticated_opening_agrees_with_prefix_conceptual_table_or_prefix_target_hit:
  assumes ext: "s \<le> t"
    and clean: "\<not> hash_map_output_collision s"
    and auth: "authenticated_opening_in t opening"
  shows
    "conceptual_table s (opening_root opening) (opening_length opening) !
        opening_index opening = opening_value opening \<or>
     hash_map_new_output_hit
       (merkle_prefix_path_targets {opening_root opening} s) s t"
  using authenticated_opening_pullback_or_prefix_target_hit[OF ext auth]
    conceptual_table_agrees_with_authenticated_opening[OF clean]
  unfolding authenticated_opening_in_def by force

lemma partial_authenticated_table_agrees_with_prefix_conceptual_table_or_prefix_target_hit:
  assumes ext: "s \<le> t"
    and clean: "\<not> hash_map_output_collision s"
    and partial: "partial_authenticated_table rt len openings t"
  shows
    "table_agrees_with_authenticated_openings
       (conceptual_table s rt len) len openings \<or>
     hash_map_new_output_hit
       (merkle_prefix_path_targets {rt} s) s t"
  using partial_authenticated_table_pullback_or_prefix_target_hit[OF ext partial]
    conceptual_table_agrees_with_partial_authenticated_table[OF clean]
  unfolding table_agrees_with_authenticated_openings_def
    partial_authenticated_table_def authenticated_opening_in_def by force

end

setup \<open>Sign.root_path #> Sign.add_path "Soundness_FRI_First_Root_RO_Prequery_Bridge"\<close>
context soundness
begin

lemma authenticated_value_at_prefix_stable_if_no_target:
  assumes ext: "s \<le> t"
    and no_hit:
      "\<not> hash_map_new_output_hit
        (merkle_prefix_path_targets {rt} s) s t"
  shows "authenticated_value_at t rt len i v \<longleftrightarrow>
    authenticated_value_at s rt len i v"
proof
  assume final: "authenticated_value_at t rt len i v"
  from authenticated_value_atE[OF final]
  obtain opn where
    auth: "authenticated_opening_in t opn"
    and root: "opening_root opn = rt"
    and len_eq: "opening_length opn = len"
    and idx: "opening_index opn = i"
    and val: "opening_value opn = v"
    by blast
  have bound:
    "merkle_path_bound rt len i v (opening_path opn) t"
    using auth root len_eq idx val
    unfolding authenticated_opening_in_def
    by simp
  have prefix_bound: "merkle_path_bound rt len i v (opening_path opn) s"
    using merkle_path_bound_pullback_or_prefix_target_hit[OF ext bound]
      no_hit
    by blast
  have prefix_bound_opn:
    "merkle_path_bound
      (opening_root opn) (opening_length opn)
      (opening_index opn) (opening_value opn) (opening_path opn) s"
    using prefix_bound root len_eq idx val
    by simp
  have prefix_auth: "authenticated_opening_in s opn"
    using auth prefix_bound_opn
    unfolding authenticated_opening_in_def
    by simp
  show "authenticated_value_at s rt len i v"
    by (rule authenticated_value_atI[OF prefix_auth root len_eq idx val])
next
  assume prefix: "authenticated_value_at s rt len i v"
  show "authenticated_value_at t rt len i v"
    by (rule authenticated_value_at_mono[OF prefix ext])
qed

lemma conceptual_opening_value_prefix_stable_if_no_target:
  assumes ext: "s \<le> t"
    and no_hit:
      "\<not> hash_map_new_output_hit
        (merkle_prefix_path_targets {rt} s) s t"
  shows "conceptual_opening_value t rt len i =
    conceptual_opening_value s rt len i"
proof -
  have pred_eq:
    "(\<lambda>v. authenticated_value_at t rt len i v) =
      (\<lambda>v. authenticated_value_at s rt len i v)"
    by (simp add: fun_eq_iff
      authenticated_value_at_prefix_stable_if_no_target[OF ext no_hit])
  show ?thesis
    unfolding conceptual_opening_value_def
    using pred_eq by simp
qed

lemma conceptual_table_prefix_stable_if_no_target:
  assumes ext: "s \<le> t"
    and no_hit:
      "\<not> hash_map_new_output_hit
        (merkle_prefix_path_targets {rt} s) s t"
  shows "conceptual_table t rt len = conceptual_table s rt len"
  unfolding conceptual_table_def
  using conceptual_opening_value_prefix_stable_if_no_target[OF ext no_hit]
  by simp

end
setup \<open>Sign.root_path #> Sign.add_path "Soundness_Merkle_Prefix_Target"\<close>

context soundness
begin

lemma conceptual_table_cong_extension_no_target:
  assumes map_eq: "HashMap u = HashMap t"
    and ext: "s \<le> t"
    and no_hit:
      "\<not> hash_map_new_output_hit
        (merkle_prefix_path_targets {rt} s) s t"
  shows "conceptual_table u rt len = conceptual_table s rt len"
  using conceptual_table_cong_hash_map[OF map_eq]
    conceptual_table_prefix_stable_if_no_target[OF ext no_hit]
  by simp

end

end
