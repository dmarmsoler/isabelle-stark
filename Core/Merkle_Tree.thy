(*  Title:      Merkle_Tree.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Merkle_Tree
  imports
  "HOL-Library.Tree" "Stark_Core.Galois_Field_5" "Stark_Core.Hash_Monad"
begin

fun get_authentication_path::"nat \<Rightarrow> nat \<Rightarrow> 'a tree \<Rightarrow> 'a list"
where
  "get_authentication_path lgth idx (Node l v r) =
    (if lgth = 1 then [] else
    (if idx < lgth div 2
      then (value r) # (get_authentication_path (lgth div 2) idx l)
      else (value l) # (get_authentication_path (lgth div 2) (idx - (lgth div 2)) r)))"

locale merkle_tree =
  fixes concat :: "'a::finite \<Rightarrow> 'a \<Rightarrow> 'b"
begin

fun create::"'b list \<Rightarrow> ('b, 'a, 'a tree, 'c) hash_monad"
where
  "create [] = return \<langle>\<rangle>"
| "create [x] =
    do {
       h \<leftarrow> hash x;
       return \<langle>\<langle>\<rangle>, h, \<langle>\<rangle>\<rangle>
    }"
| "create xs =
    do {
      let i = length xs div 2;
      ln \<leftarrow> create (take i xs);
      rn \<leftarrow> create (drop i xs);
      val \<leftarrow> hash (concat (value ln) (value rn));
      return \<langle>ln, val, rn\<rangle>
    }"

fun check_authentication_path:: "nat \<Rightarrow> nat \<Rightarrow> 'b \<Rightarrow> 'a list \<Rightarrow> ('b, 'a, 'a, 'c) hash_monad"
where
  "check_authentication_path lgth idx leaf_data [] = hash leaf_data"
| "check_authentication_path lgth idx leaf_data (a#ap) =
    (if idx < lgth div 2
      then
        do {
          x \<leftarrow> check_authentication_path (lgth div 2) idx leaf_data ap;
          hash (concat x a)
        }
      else
        do {
          x \<leftarrow> check_authentication_path (lgth div 2) (idx - (lgth div 2)) leaf_data ap;
          hash (concat a x)
        })"

end

definition concat_bool:: "bool \<Rightarrow> bool \<Rightarrow> bool"
where
  "concat_bool = (\<and>)"

global_interpretation test_merkle:
  merkle_tree concat_bool
  defines test_create = test_merkle.create
    and test_check_authentication_path = test_merkle.check_authentication_path
  .

definition concat_gf5:: "gf5 \<Rightarrow> gf5 \<Rightarrow> gf5"
where
  "concat_gf5 = (+)"

global_interpretation merkle_gf5:
  merkle_tree concat_gf5
  defines gf5_create = merkle_gf5.create
    and gf5_check_authentication_path = merkle_gf5.check_authentication_path
  .

global_interpretation protocol_merkle:
  merkle_tree "(\<lambda>x y. MerkleNode x y)"
  defines protocol_merkle_create_raw = protocol_merkle.create
    and protocol_merkle_check_authentication_path_raw =
      protocol_merkle.check_authentication_path
  .

definition protocol_create
  :: "'a::finite list \<Rightarrow>
      ('a protocol_hash_input, 'a, 'a tree, 'c) hash_monad"
  where
    "protocol_create xs =
      protocol_merkle.create (map MerkleLeaf xs)"

definition protocol_check_authentication_path
  :: "nat \<Rightarrow> nat \<Rightarrow> 'a::finite \<Rightarrow> 'a list \<Rightarrow>
      ('a protocol_hash_input, 'a, 'a, 'c) hash_monad"
  where
    "protocol_check_authentication_path len idx leaf path =
      protocol_merkle.check_authentication_path len idx (MerkleLeaf leaf) path"

context merkle_tree
begin

fun created_tree::"'b list \<Rightarrow> 'a tree \<Rightarrow> ('b, 'a, 'c) hash_scheme \<Rightarrow> bool"
where
  "created_tree [] t s \<longleftrightarrow> t = \<langle>\<rangle>"
| "created_tree [x] t s \<longleftrightarrow>
    (\<exists>h. t = \<langle>\<langle>\<rangle>, h, \<langle>\<rangle>\<rangle> \<and> fmlookup (HashMap s) x = Some h)"
| "created_tree xs t s \<longleftrightarrow>
    (let i = length xs div 2 in
      \<exists>l h r. t = \<langle>l, h, r\<rangle> \<and>
        created_tree (take i xs) l s \<and>
        created_tree (drop i xs) r s \<and>
        fmlookup (HashMap s) (concat (value l) (value r)) = Some h)"

declare created_tree.simps[simp del]









lemma hash_outcome:
  assumes "Some (h, t) \<in> set_pmf ((hash x) s)"
  shows "s \<le> t"
    and "fmlookup (HashMap t) x = Some h"
proof -
  from assms obtain a s1 where
    a: "Some (a, s1) \<in> set_pmf ((apply_hash x) s)"
    and rest: "Some (h, t) \<in>
      set_pmf ((modify_HashMap x a \<bind> (\<lambda>_. return a)) s1)"
  proof -
    have "Some (h, t) \<in>
      set_pmf ((apply_hash x \<bind> (\<lambda>a. modify_HashMap x a \<bind> (\<lambda>_. return a))) s)"
      using assms unfolding hash_def .
    then show ?thesis
      by (rule set_pmf_bindE) (rule that)
  qed
  have a_img: "Some (a, s1) \<in> (\<lambda>a. Some (a, s)) ` set_pmf (hash_dist x s)"
    using a
    unfolding apply_hash_def lift_def spmf_of_pmf_def
    by (auto simp: set_map_pmf)
  then have s1: "s1 = s"
    by auto
  from a_img have a_dom: "a \<in> set_pmf ((hash_dist x s))"
    by auto
  from rest obtain u s2 where
    mod: "Some (u, s2) \<in> set_pmf ((modify_HashMap x a) s1)"
    and ret: "Some (h, t) \<in> set_pmf ((return a) s2)"
    by (elim set_pmf_bindE)
  from mod have s2: "s2 = s1\<lparr>HashMap := fmupd x a (HashMap s1)\<rparr>"
    unfolding modify_HashMap_def modify_def
    by (auto elim!: set_pmf_bindE)
  from ret have h: "h = a" and t: "t = s2"
    by auto
  show "s \<le> t"
    using a_dom unfolding s1 s2 h t by (rule hash_update_extends)
  show "fmlookup (HashMap t) x = Some h"
    using a_dom unfolding s1 s2 h t hash_dist_def option_default_dist_def
    by (cases "fmlookup (HashMap s) x") (auto)
qed

lemma hash_extension_lookup:
  assumes "fmlookup (HashMap s0) x = Some y"
    and "s0 \<le> s"
  shows "fmlookup (HashMap s) x = Some y"
  using assms
  unfolding less_eq_hash_ext_def less_eq_fmap_def
  by (metis option.distinct(1))

lemma hash_ext_trans:
  assumes "s0 \<le> s1" and "s1 \<le> s2"
  shows "s0 \<le> (s2::('b, 'a, 'c) hash_scheme)"
  using assms
  unfolding less_eq_hash_ext_def less_eq_fmap_def
  by (metis order.trans)

lemma hash_ext_refl:
  "s \<le> (s::('b, 'a, 'c) hash_scheme)"
  unfolding less_eq_hash_ext_def less_eq_fmap_def
  by simp

lemma created_tree_mono:
  assumes "created_tree xs t s0"
    and "s0 \<le> s"
  shows "created_tree xs t s"
  using assms
  by (induction xs t s0 arbitrary: s rule: created_tree.induct)
    (auto simp: Let_def created_tree.simps dest: hash_extension_lookup)

lemma create_outcome:
  assumes "Some (r, t) \<in> set_pmf ((create xs) s)"
  shows "s \<le> t \<and> created_tree xs r t"
  using assms
proof (induction xs arbitrary: r s t rule: measure_induct_rule[of length])
  case (less xs)
  show ?case
	  proof (cases xs rule: create.cases)
	    case 1
	    with less.prems show ?thesis
	      by (auto simp: created_tree.simps intro: hash_ext_refl)
  next
    case (2 x)
    from less.prems[unfolded 2] obtain h s1 where
      h: "Some (h, s1) \<in> set_pmf ((hash x) s)"
      and ret: "Some (r, t) \<in>
        set_pmf ((return \<langle>\<langle>\<rangle>, h, \<langle>\<rangle>\<rangle>) s1)"
      by (auto elim!: set_pmf_bindE)
    then show ?thesis
      using hash_outcome unfolding 2 by (auto simp: created_tree.simps)
  next
    case (3 v vb vc)
    let ?i = "length xs div 2"
    have len_ge: "2 \<le> length xs"
      unfolding 3 by simp
    have take_less: "length (take ?i xs) < length xs"
      using len_ge by simp
    have drop_less: "length (drop ?i xs) < length xs"
      using len_ge by simp
    have take_eq: "take ?i xs = v # take (length vc div 2) (vb # vc)"
      unfolding 3 by simp
    have drop_eq: "drop ?i xs = drop (length vc div 2) (vb # vc)"
      unfolding 3 by simp
    have split_create: "Some (r, t) \<in> set_pmf ((create (take ?i xs) \<bind>
        (\<lambda>l. create (drop ?i xs) \<bind>
          (\<lambda>rn. hash (concat (value l) (value rn)) \<bind>
            (\<lambda>val. return \<langle>l, val, rn\<rangle>)))) s)"
      using less.prems unfolding 3 take_eq drop_eq by simp
    from split_create obtain l s1 where
      l: "Some (l, s1) \<in> set_pmf ((create (take ?i xs)) s)"
      and rest1: "Some (r, t) \<in>
        set_pmf ((create (drop ?i xs) \<bind>
            (\<lambda>rn. hash (concat (value l) (value rn)) \<bind>
              (\<lambda>val. return \<langle>l, val, rn\<rangle>))) s1)"
      by (rule set_pmf_bindE) (rule that)
    from rest1 obtain rn s2 where
      rn: "Some (rn, s2) \<in> set_pmf ((create (drop ?i xs)) s1)"
      and rest2: "Some (r, t) \<in>
        set_pmf ((hash (concat (value l) (value rn)) \<bind>
            (\<lambda>val. return \<langle>l, val, rn\<rangle>)) s2)"
      by (rule set_pmf_bindE) (rule that)
    from rest2 obtain val s3 where
      val: "Some (val, s3) \<in> set_pmf ((hash (concat (value l) (value rn))) s2)"
      and ret: "Some (r, t) \<in> set_pmf ((return \<langle>l, val, rn\<rangle>) s3)"
      by (auto elim!: set_pmf_bindE)
    have left_out: "s \<le> s1 \<and> created_tree (take ?i xs) l s1"
      by (rule less.IH[OF take_less l])
    have right_out: "s1 \<le> s2 \<and> created_tree (drop ?i xs) rn s2"
      by (rule less.IH[OF drop_less rn])
    have s2_s3: "s2 \<le> s3" and root_lookup:
      "fmlookup (HashMap s3) (concat (value l) (value rn)) = Some val"
      using hash_outcome[OF val] by auto
    from ret have r: "r = \<langle>l, val, rn\<rangle>" and t: "t = s3"
      by auto
    have s1_s3: "s1 \<le> s3"
      using right_out s2_s3 by (auto intro: hash_ext_trans)
    have st3: "s \<le> s3"
      using left_out s1_s3 by (auto intro: hash_ext_trans)
    have "created_tree (take ?i xs) l s3"
      using left_out s1_s3 by (auto intro: created_tree_mono)
    moreover have "created_tree (drop ?i xs) rn s3"
      using right_out s2_s3 by (auto intro: created_tree_mono)
    ultimately have "created_tree xs r t"
      using root_lookup unfolding r t 3 by (auto simp: created_tree.simps Let_def)
    with st3 show ?thesis
      unfolding t by simp
  qed
qed

lemma singleton_index:
  assumes "xs = [x]"
    and "i < length xs"
  shows "i = 0" and "xs ! i = x"
  using assms by (cases i; auto)+

lemma check_created_tree_outcome:
  assumes "created_tree xs r s0"
    and "length xs = 2 ^ n"
    and "i < length xs"
    and "v = xs ! i"
    and "s0 \<le> s"
    and "Some (h, t) \<in> set_pmf ((check_authentication_path (length xs) i v
        (get_authentication_path (length xs) i r)) s)"
  shows "h = value r \<and> s \<le> t"
  using assms
proof (induction n arbitrary: xs r i v s0 s h t)
  case 0
  have len1: "length xs = 1"
  proof -
    have "length xs = (2::nat) ^ 0"
      using "0.prems"(2) .
    also have "... = 1"
      by (rule power_0)
    finally show ?thesis .
  qed
  obtain x where xs: "xs = [x]"
  proof (cases xs)
    case Nil
    then show ?thesis
      using len1 by simp
  next
    case (Cons y ys)
    then have "Suc (length ys) = Suc 0"
      using len1 by (simp only: length_Cons)
    then have "length ys = 0"
      by simp
    then have "ys = []"
      by (simp only: length_0_conv)
    then show ?thesis
      using Cons that by simp
  qed
  then obtain val where r: "r = \<langle>\<langle>\<rangle>, val, \<langle>\<rangle>\<rangle>"
    and lookup: "fmlookup (HashMap s0) x = Some val"
    using "0.prems"(1) by (auto simp: created_tree.simps)
  have i0: "i = 0"
    using singleton_index(1)[OF xs "0.prems"(3)] by assumption
  have v_x: "v = x"
    using "0.prems"(4) singleton_index(2)[OF xs "0.prems"(3)] by simp
  have outcome_hash: "Some (h, t) \<in> set_pmf ((hash x) s)"
    using "0.prems"(6) unfolding xs r v_x by simp
  have s_t: "s \<le> t"
    by (rule hash_outcome(1)[OF outcome_hash])
	  have s0_t: "s0 \<le> t"
	    using "0.prems"(5) s_t by (meson hash_ext_trans)
  have "fmlookup (HashMap t) x = Some val"
    by (rule hash_extension_lookup[OF lookup s0_t])
  moreover have "fmlookup (HashMap t) x = Some h"
    by (rule hash_outcome(2)[OF outcome_hash])
  ultimately show "h = value r \<and> s \<le> t"
    unfolding r using s_t by auto
next
  case (Suc n)
  let ?m = "2 ^ n"
  let ?lxs = "take ?m xs"
  let ?rxs = "drop ?m xs"
  have len: "length xs = 2 * ?m"
    using Suc.prems(2) by simp
  then have mid: "length xs div 2 = ?m"
    by simp
  obtain a b cs where xs_cons: "xs = a # b # cs"
    using len by (cases xs; cases "tl xs") auto
  have m_eq: "2 ^ n = Suc (length cs div 2)"
    using mid unfolding xs_cons by simp
  have take_mid_eq: "?lxs = a # take (length cs div 2) (b # cs)"
    unfolding xs_cons m_eq by simp
  have drop_mid_eq: "?rxs = drop (length cs div 2) (b # cs)"
    unfolding xs_cons m_eq by simp
  from Suc.prems(1) obtain l root rr where
    r: "r = \<langle>l, root, rr\<rangle>"
    and l_created': "created_tree (a # take (length cs div 2) (b # cs)) l s0"
    and r_created': "created_tree (drop (length cs div 2) (b # cs)) rr s0"
    and lookup: "fmlookup (HashMap s0) (concat (value l) (value rr)) = Some root"
    unfolding xs_cons
    by (auto simp: created_tree.simps Let_def mid intro: that)
  have l_created: "created_tree ?lxs l s0"
    using l_created' unfolding take_mid_eq .
  have r_created: "created_tree ?rxs rr s0"
    using r_created' unfolding drop_mid_eq .
  have len_l: "length ?lxs = 2 ^ n"
    using len by simp
  have len_r: "length ?rxs = 2 ^ n"
    using len by simp
  show "h = value r \<and> s \<le> t"
  proof (cases "i < ?m")
    case True
    have v_l: "v = ?lxs ! i"
      using Suc.prems(3,4) True len by (simp add: nth_take)
    have i_l: "i < length ?lxs"
      using True len_l by simp
    have split_check: "Some (h, t) \<in> set_pmf ((check_authentication_path (length ?lxs) i v
        (get_authentication_path (length ?lxs) i l) \<bind>
        (\<lambda>x. hash (concat x (value rr)))) s)"
      using Suc.prems(6) True unfolding r
      by (simp add: mid len_l len)
    from split_check obtain x s1 where
      check_l: "Some (x, s1) \<in> set_pmf ((check_authentication_path (length ?lxs) i v
          (get_authentication_path (length ?lxs) i l)) s)"
      and hash_root: "Some (h, t) \<in> set_pmf ((hash (concat x (value rr))) s1)"
      by (rule set_pmf_bindE) (rule that)
    have left_out: "x = value l \<and> s \<le> s1"
      by (rule Suc.IH[OF l_created len_l i_l v_l Suc.prems(5) check_l])
    have x: "x = value l"
      using left_out by simp
    have s_s1: "s \<le> s1"
      using left_out by simp
    have s1_t: "s1 \<le> t"
      using hash_outcome(1)[OF hash_root] .
    have s0_t: "s0 \<le> t"
      using Suc.prems(5) s_s1 s1_t by (meson hash_ext_trans)
    have "fmlookup (HashMap t) (concat (value l) (value rr)) = Some root"
      by (rule hash_extension_lookup[OF lookup s0_t])
    moreover have "fmlookup (HashMap t) (concat (value l) (value rr)) = Some h"
      using hash_outcome(2)[OF hash_root] unfolding x .
    ultimately show "h = value r \<and> s \<le> t"
      unfolding r using s_s1 s1_t by (auto intro: hash_ext_trans)
  next
    case False
    have i_ge: "?m \<le> i"
      using False by simp
    have i_r: "i - ?m < length ?rxs"
      using Suc.prems(3) len i_ge by simp
    have v_r: "v = ?rxs ! (i - ?m)"
      using Suc.prems(3,4) i_ge len
      by (simp add: nth_drop)
    have split_check: "Some (h, t) \<in> set_pmf ((check_authentication_path (length ?rxs) (i - ?m) v
        (get_authentication_path (length ?rxs) (i - ?m) rr) \<bind>
        (\<lambda>x. hash (concat (value l) x))) s)"
      using Suc.prems(6) False unfolding r
      by (simp add: mid len_r len)
    from split_check obtain x s1 where
      check_r: "Some (x, s1) \<in> set_pmf ((check_authentication_path (length ?rxs) (i - ?m) v
          (get_authentication_path (length ?rxs) (i - ?m) rr)) s)"
      and hash_root: "Some (h, t) \<in> set_pmf ((hash (concat (value l) x)) s1)"
      by (rule set_pmf_bindE) (rule that)
    have right_out: "x = value rr \<and> s \<le> s1"
      by (rule Suc.IH[OF r_created len_r i_r v_r Suc.prems(5) check_r])
    have x: "x = value rr"
      using right_out by simp
    have s_s1: "s \<le> s1"
      using right_out by simp
    have s1_t: "s1 \<le> t"
      using hash_outcome(1)[OF hash_root] .
    have s0_t: "s0 \<le> t"
      using Suc.prems(5) s_s1 s1_t by (meson hash_ext_trans)
    have "fmlookup (HashMap t) (concat (value l) (value rr)) = Some root"
      by (rule hash_extension_lookup[OF lookup s0_t])
    moreover have "fmlookup (HashMap t) (concat (value l) (value rr)) = Some h"
      using hash_outcome(2)[OF hash_root] unfolding x .
    ultimately show "h = value r \<and> s \<le> t"
      unfolding r using s_s1 s1_t by (auto intro: hash_ext_trans)
  qed
qed

end

definition protocol_created_tree
  :: "'a::finite list \<Rightarrow> 'a tree \<Rightarrow>
      ('a protocol_hash_input, 'a, 'c) hash_scheme \<Rightarrow> bool"
  where
    "protocol_created_tree xs r s \<longleftrightarrow>
      protocol_merkle.created_tree (map MerkleLeaf xs) r s"

lemma protocol_created_tree_mono:
  assumes "protocol_created_tree xs r s0"
    and "s0 \<le> s"
  shows "protocol_created_tree xs r s"
  using assms
  unfolding protocol_created_tree_def
  by (rule protocol_merkle.created_tree_mono)

lemma protocol_create_outcome:
  assumes "Some (r, t) \<in> set_pmf ((protocol_create xs) s)"
  shows "s \<le> t \<and> protocol_created_tree xs r t"
proof -
  have raw:
    "Some (r, t) \<in>
      set_pmf ((protocol_merkle.create (map MerkleLeaf xs)) s)"
    using assms unfolding protocol_create_def .
  show ?thesis
    using protocol_merkle.create_outcome[OF raw]
    unfolding protocol_created_tree_def by simp
qed

lemma protocol_check_created_tree_outcome:
  assumes created: "protocol_created_tree xs r s0"
    and length_xs: "length xs = 2 ^ n"
    and i_bound: "i < length xs"
    and v: "v = xs ! i"
    and ext: "s0 \<le> s"
    and check:
      "Some (r2, t) \<in> set_pmf ((protocol_check_authentication_path (length xs) i v
          (get_authentication_path (length xs) i r)) s)"
  shows "r2 = value r \<and> s \<le> t"
proof -
  have raw_created:
    "protocol_merkle.created_tree (map MerkleLeaf xs) r s0"
    using created unfolding protocol_created_tree_def .
  have raw_check:
    "Some (r2, t) \<in> set_pmf ((protocol_merkle.check_authentication_path
        (length (map MerkleLeaf xs)) i (MerkleLeaf v)
        (get_authentication_path (length (map MerkleLeaf xs)) i r)) s)"
    using check unfolding protocol_check_authentication_path_def by simp
  have leaf_eq: "MerkleLeaf v = map MerkleLeaf xs ! i"
    using i_bound v by simp
  show ?thesis
    by (rule protocol_merkle.check_created_tree_outcome
        [OF raw_created _ _ leaf_eq ext raw_check])
      (use length_xs i_bound in simp_all)
qed

context merkle_tree
begin

lemma create_get_authentication_path_len:
  assumes "Some (r, t) \<in> set_pmf ((create xs) s)"
    and "0 < lgth"
    and "lgth \<le> length xs"
  shows "length (get_authentication_path lgth idx r) = floor_log lgth"
  using assms
proof (induction xs arbitrary: r s t lgth idx rule: measure_induct_rule[of length])
  case (less xs)
  show ?case
  proof (cases xs)
    case Nil
    then show ?thesis
      using less.prems by simp
  next
    case (Cons x ys)
    have xs_Cons: "xs = x # ys"
      using Cons by simp
    show ?thesis
    proof (cases ys)
      case Nil
      then obtain h s1 where r: "r = \<langle>\<langle>\<rangle>, h, \<langle>\<rangle>\<rangle>"
        using less.prems xs_Cons by (auto elim!: set_pmf_bindE)
      have "lgth = 1"
        using less.prems xs_Cons Nil by simp
      then show ?thesis
        unfolding r by (simp add: floor_log_Suc_zero)
    next
      case (Cons y zs)
      let ?i = "length xs div 2"
      have xs_eq: "xs = x # y # zs"
        using xs_Cons \<open>ys = y # zs\<close> by simp
      have len_ge: "2 \<le> length xs"
        using xs_eq by simp
      have take_eq: "take ?i xs = x # take (length zs div 2) (y # zs)"
        unfolding xs_eq by simp
      have drop_eq: "drop ?i xs = drop (length zs div 2) (y # zs)"
        unfolding xs_eq by simp
      have split_create: "Some (r, t) \<in> set_pmf ((create (take ?i xs) \<bind>
          (\<lambda>l. create (drop ?i xs) \<bind>
            (\<lambda>rn. hash (concat (value l) (value rn)) \<bind>
              (\<lambda>val. return \<langle>l, val, rn\<rangle>)))) s)"
        using less.prems(1) unfolding xs_eq take_eq drop_eq by simp
      from split_create obtain l s1 where
        l: "Some (l, s1) \<in> set_pmf ((create (take ?i xs)) s)"
        and rest1: "Some (r, t) \<in>
          set_pmf ((create (drop ?i xs) \<bind>
              (\<lambda>rn. hash (concat (value l) (value rn)) \<bind>
                (\<lambda>val. return \<langle>l, val, rn\<rangle>))) s1)"
        by (rule set_pmf_bindE) (rule that)
      from rest1 obtain rr s2 where
        rr: "Some (rr, s2) \<in> set_pmf ((create (drop ?i xs)) s1)"
        and rest2: "Some (r, t) \<in>
          set_pmf ((hash (concat (value l) (value rr)) \<bind>
              (\<lambda>val. return \<langle>l, val, rr\<rangle>)) s2)"
        by (rule set_pmf_bindE) (rule that)
      from rest2 obtain val s3 where
        val: "Some (val, s3) \<in> set_pmf ((hash (concat (value l) (value rr))) s2)"
        and ret: "Some (r, t) \<in> set_pmf ((return \<langle>l, val, rr\<rangle>) s3)"
        by (auto elim!: set_pmf_bindE)
      have r: "r = \<langle>l, val, rr\<rangle>"
        using ret by simp
      show ?thesis
      proof (cases "lgth = 1")
        case True
        then show ?thesis
          unfolding r by (simp add: floor_log_Suc_zero)
      next
        case False
        have lgth_ge: "2 \<le> lgth"
          using False less.prems by simp
        have half_pos: "0 < lgth div 2"
          using lgth_ge by simp
        have take_less: "length (take ?i xs) < length xs"
          using len_ge by simp
        have drop_less: "length (drop ?i xs) < length xs"
          using len_ge by simp
        have half_le_i: "lgth div 2 \<le> ?i"
          using less.prems(3) by simp
        have half_le_take: "lgth div 2 \<le> length (take ?i xs)"
          using half_le_i by simp
        have half_le_drop: "lgth div 2 \<le> length (drop ?i xs)"
          using half_le_i len_ge by simp
        have left_len:
          "length (get_authentication_path (lgth div 2) idx l) = floor_log (lgth div 2)"
          by (rule less.IH[OF take_less l half_pos half_le_take])
        have right_len:
          "length (get_authentication_path (lgth div 2) (idx - lgth div 2) rr) =
            floor_log (lgth div 2)"
          by (rule less.IH[OF drop_less rr half_pos half_le_drop])
        have floor_eq: "floor_log lgth = Suc (floor_log (lgth div 2))"
          using floor_log_rec[OF lgth_ge] .
        show ?thesis
        proof (cases "idx < lgth div 2")
          case True
          have "length (get_authentication_path lgth idx r) =
              Suc (floor_log (lgth div 2))"
            using False True left_len unfolding r by simp
          then show ?thesis
            by (simp only: floor_eq)
        next
          case False
          have "length (get_authentication_path lgth idx r) =
              Suc (floor_log (lgth div 2))"
            using \<open>lgth \<noteq> 1\<close> False right_len unfolding r by simp
          then show ?thesis
            by (simp only: floor_eq)
        qed
      qed
    qed
  qed
qed

end

end
