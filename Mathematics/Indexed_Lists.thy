(*  Title:      Indexed_Lists.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Indexed_Lists
imports "HOL-Library.More_List"
begin

text \<open>Native indexed-list selection shared by coefficient mathematics and
stateful protocol clients. The parity default rule keeps its established name.\<close>

lemma length_parity_nths:
  "length (nths xs {i. even i}) = Suc (length xs) div 2 \<and>
    length (nths xs {i. odd i}) = length xs div 2"
  by (induction xs) (auto simp: nths_Cons)

setup \<open>Sign.root_path #> Sign.add_path "Polynomial_Parity"\<close>

lemma nth_default_parity_nths:
  "nth_default z (nths xs {i. even i}) n = nth_default z xs (2*n) \<and>
    nth_default z (nths xs {i. odd i}) n = nth_default z xs (2*n+1)"
proof (induction xs arbitrary: n)
  case Nil then show ?case by simp
next
  case (Cons a xs)
  then show ?case by (cases n) (auto simp: nths_Cons)
qed

setup \<open>Sign.root_path #> Sign.add_path "Indexed_Lists"\<close>


text \<open>General list, arithmetic and finite-fiber laws used by concrete clients without protocol assumptions.\<close>

lemma concat_append_eq_concat_same_chunk_lengths:
  assumes len: "length xs = length ys"
    and lens:
      "\<And>i. i < length xs \<Longrightarrow> length (xs ! i) = length (ys ! i)"
    and concat_eq: "List.concat xs @ trailing = List.concat ys"
  shows "xs = ys \<and> trailing = []"
proof -
  have lengths: "map length xs = map length ys"
    by (rule nth_equalityI) (use len lens in auto)
  have total_length: "length (List.concat xs) = length (List.concat ys)"
    using lengths by (simp add: length_concat)
  have trailing_empty: "trailing = []"
    using arg_cong[OF concat_eq, of length] total_length by simp
  have concatenations: "List.concat xs = List.concat ys"
    using concat_eq trailing_empty by simp
  have zipped_lengths:
      "\<forall>(x,y) \<in> set (zip xs ys). length x = length y"
    using lens by (auto simp: set_zip)
  have chunks: "xs = ys"
    by (rule concat_injective[OF concatenations len zipped_lengths])
  show ?thesis using chunks trailing_empty by simp
qed
lemma fixed_length_fields_eq:
  assumes roots_len: "length roots = n"
    and roots0_len: "length roots0 = n"
    and eq:
      "[fr] @ roots @ [final] = [fr0] @ roots0 @ [final0]"
  shows "fr = fr0 \<and> roots = roots0 \<and> final = final0"
  using roots_len roots0_len eq
  by (simp add: append_eq_append_conv_if)
lemma first_true_transition:
  assumes start_false: "\<not> P 0"
    and end_true: "P n"
  shows "\<exists>i < n. \<not> P i \<and> P (Suc i)"
  using ex_least_nat_less[OF end_true start_false] by blast
lemma sum_list_take_Suc_drop:
  assumes "i < length xs"
  shows "sum_list (take (Suc n) (drop i xs)) =
    xs ! i + sum_list (take n (drop (Suc i) xs))"
proof -
  have drop_i:
    "drop i xs = xs ! i # drop (Suc i) xs"
    using Cons_nth_drop_Suc[OF assms] by simp
  show ?thesis
    unfolding drop_i by simp
qed
lemma sum_list_take_le:
  fixes xs :: "nat list"
  shows "sum_list (take n xs) \<le> sum_list xs"
  using le_add1[of "sum_list (take n xs)" "sum_list (drop n xs)"]
  by (simp only: sum_list_append[symmetric] append_take_drop_id)

text \<open>Coordinate fibers of fixed-length lists under an arbitrary map.
The finite raw alphabet is explicit; the map need not be injective.\<close>

definition list_map_coordinate_values ::
  "'a set \<Rightarrow> nat \<Rightarrow> ('a \<Rightarrow> 'b) \<Rightarrow> 'b list set \<Rightarrow> nat \<Rightarrow> 'a set"
where
  "list_map_coordinate_values U n f Q i =
    {x \<in> U. \<exists>xs. length xs = n \<and> set xs \<subseteq> U \<and>
      map f xs \<in> Q \<and> i < n \<and> x = xs ! i}"

lemma list_map_coordinate_values_subset:
  "list_map_coordinate_values U n f Q i \<subseteq>
    {x \<in> U. f x \<in> (\<Union>xs\<in>Q. set xs)}"
proof
  fix x assume "x \<in> list_map_coordinate_values U n f Q i"
  then obtain xs where props: "x \<in> U" "length xs=n" "map f xs\<in>Q"
    "i<n" "x=xs!i" unfolding list_map_coordinate_values_def by blast
  have "f x \<in> set (map f xs)"
    using props by (auto intro: nth_mem)
  then show "x \<in> {x\<in>U. f x\<in>(\<Union>xs\<in>Q. set xs)}"
    using props by blast
qed

lemma card_list_value_union_le:
  assumes finite: "finite Q" and lengths: "\<And>xs. xs\<in>Q \<Longrightarrow> length xs\<le>n"
  shows "card (\<Union>xs\<in>Q. set xs) \<le> n * card Q"
proof -
  have "card (\<Union>xs\<in>Q. set xs) \<le> (\<Sum>xs\<in>Q. card (set xs))"
    by (rule card_UN_le) (use finite in simp_all)
  also have "... \<le> (\<Sum>xs\<in>Q. n)"
    by (rule sum_mono) (meson order_trans card_length lengths)
  finally show ?thesis by (simp add: mult.commute)
qed

lemma list_map_coordinate_values_subset_set:
  assumes contained: "\<And>xs. xs\<in>Q \<Longrightarrow> set xs\<subseteq>I"
  shows "list_map_coordinate_values U n f Q i \<subseteq> {x\<in>U. f x\<in>I}"
  using list_map_coordinate_values_subset[of U n f Q i] contained by blast

lemma sum_card_list_map_coordinate_values_le:
  assumes finite: "finite U"
    and contained: "\<And>xs. xs\<in>Q \<Longrightarrow> set xs\<subseteq>I"
    and cap: "card {x\<in>U. f x\<in>I} \<le> B"
  shows "(\<Sum>i<n. card (list_map_coordinate_values U n f Q i)) \<le> n*B"
proof -
  have each: "card (list_map_coordinate_values U n f Q i) \<le> B" for i
    by (rule order_trans[OF card_mono[OF _ list_map_coordinate_values_subset_set[OF contained]] cap])
      (use finite in auto)
  have "(\<Sum>i<n. card (list_map_coordinate_values U n f Q i)) \<le> (\<Sum>i<n. B)"
    by (rule sum_mono) (use each in auto)
  then show ?thesis by simp
qed

lemma sum_card_list_map_coordinate_values_by_card:
  fixes E :: "nat \<Rightarrow> nat"
  assumes alphabet: "finite U" and finite: "finite Q"
    and lengths: "\<And>xs. xs\<in>Q \<Longrightarrow> length xs\<le>n"
    and card: "card Q\<le>K"
    and cap: "card {x\<in>U. f x\<in>(\<Union>xs\<in>Q. set xs)} \<le> E (card (\<Union>xs\<in>Q. set xs))"
    and mono: "\<And>k l. k\<le>l \<Longrightarrow> E k\<le>E l"
  shows "(\<Sum>i<n. card (list_map_coordinate_values U n f Q i)) \<le> n * E (n*K)"
proof -
  have size: "card (\<Union>xs\<in>Q. set xs) \<le> n*K"
    using card_list_value_union_le[OF finite lengths] card by (meson mult_le_mono2 order_trans)
  have bounded: "card {x\<in>U. f x\<in>(\<Union>xs\<in>Q. set xs)} \<le> E (n*K)"
    by (rule order_trans[OF cap mono[OF size]])
  show ?thesis
    by (rule sum_card_list_map_coordinate_values_le[OF alphabet _ bounded]) blast
qed

lemma card_list_map_fiber:
  assumes finite: "finite U"
  shows "card {xs. set xs \<subseteq> U \<and> map f xs = ys} =
    prod_list (map (\<lambda>y. card {x \<in> U. f x = y}) ys)"
proof (induction ys)
  case Nil
  have "{xs. set xs \<subseteq> U \<and> map f xs = []} = {[]}" by auto
  then show ?case by simp
next
  case (Cons y ys)
  let ?F = "\<lambda>ys. {xs. set xs \<subseteq> U \<and> map f xs = ys}"
  have split: "?F (y # ys) =
      image (\<lambda>(xs, x). x # xs) (?F ys \<times> {x \<in> U. f x = y})"
    by (auto simp: map_eq_Cons_conv)
  have finite_tail: "finite (?F ys)"
  proof -
    have "?F ys \<subseteq> {xs. set xs \<subseteq> U \<and> length xs = length ys}" by auto
    then show ?thesis by (rule finite_subset) (rule finite_lists_length_eq[OF finite])
  qed
  show ?case
    unfolding split
    using Cons.IH finite_tail finite
    by (simp add: card_image inj_split_Cons mult.commute)
qed

lemma card_list_map_fiber_le:
  assumes alphabet: "finite U"
    and cap: "\<And>y. y \<in> set ys \<Longrightarrow> card {x \<in> U. f x = y} \<le> B"
  shows "card {xs. set xs \<subseteq> U \<and> map f xs = ys} \<le> B ^ length ys"
proof -
  have "prod_list (map (\<lambda>y. card {x \<in> U. f x = y}) ys) \<le> B ^ length ys"
    using cap by (induction ys) (auto intro: mult_mono)
  then show ?thesis by (simp add: card_list_map_fiber[OF alphabet])
qed

lemma card_list_map_preimage:
  assumes alphabet: "finite U" and targets: "finite Q"
  shows "card {xs. set xs \<subseteq> U \<and> map f xs \<in> Q} =
    (\<Sum>ys\<in>Q. prod_list (map (\<lambda>y. card {x \<in> U. f x = y}) ys))"
proof -
  let ?F = "\<lambda>ys. {xs. set xs \<subseteq> U \<and> map f xs = ys}"
  have split: "{xs. set xs \<subseteq> U \<and> map f xs \<in> Q} = (\<Union>ys\<in>Q. ?F ys)"
    by auto
  have finite_fiber: "finite (?F ys)" for ys
  proof -
    have "?F ys \<subseteq> {xs. set xs \<subseteq> U \<and> length xs = length ys}" by auto
    then show ?thesis by (rule finite_subset) (rule finite_lists_length_eq[OF alphabet])
  qed
  have "card {xs. set xs \<subseteq> U \<and> map f xs \<in> Q} =
      (\<Sum>ys\<in>Q. card (?F ys))"
    unfolding split
    by (rule card_UN_disjoint[OF targets]) (use finite_fiber in auto)
  then show ?thesis by (simp add: card_list_map_fiber[OF alphabet])
qed

lemma card_list_map_preimage_le:
  assumes alphabet: "finite U" and targets: "finite Q"
    and lengths: "\<And>ys. ys \<in> Q \<Longrightarrow> length ys = n"
    and cap: "\<And>ys y. ys \<in> Q \<Longrightarrow> y \<in> set ys \<Longrightarrow>
      card {x \<in> U. f x = y} \<le> B"
  shows "card {xs. set xs \<subseteq> U \<and> map f xs \<in> Q} \<le> card Q * B ^ n"
proof -
  have each: "prod_list (map (\<lambda>y. card {x \<in> U. f x = y}) ys) \<le> B ^ n"
    if "ys \<in> Q" for ys
  proof -
    have "card {xs. set xs \<subseteq> U \<and> map f xs = ys} \<le> B ^ length ys"
      by (rule card_list_map_fiber_le[OF alphabet]) (use cap that in auto)
    then show ?thesis using lengths[OF that]
      by (simp add: card_list_map_fiber[OF alphabet])
  qed
  have "card {xs. set xs \<subseteq> U \<and> map f xs \<in> Q} \<le> (\<Sum>ys\<in>Q. B ^ n)"
    unfolding card_list_map_preimage[OF alphabet targets]
    by (rule sum_mono) (rule each)
  then show ?thesis by simp
qed

end
