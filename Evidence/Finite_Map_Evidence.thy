(*  Title:      Finite_Map_Evidence.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Finite_Map_Evidence
  imports
  "HOL-Library.Finite_Map"
begin

lemma fmap_range_image:
  fixes M :: "('k,'v) fmap"
  shows "fmran' M = (\<lambda>k. the (fmlookup M k)) ` fmdom' M"
  apply (auto simp: fmlookup_ran'_iff fmlookup_dom'_iff image_iff)
  by (force intro: fmdom'I)

lemma fmap_unique_lookup_inj:
  fixes M :: "('k,'v) fmap"
  assumes unique: "\<And>x y v. fmlookup M x = Some v \<Longrightarrow> fmlookup M y = Some v \<Longrightarrow> x = y"
  shows "inj_on (\<lambda>k. the (fmlookup M k)) (fmdom' M)"
  using unique by (auto simp: inj_on_def fmlookup_dom'_iff)


lemma fmap_unique_domain_range_card:
  fixes M :: "('k,'v) fmap"
  assumes unique: "\<And>x y v. fmlookup M x = Some v \<Longrightarrow> fmlookup M y = Some v \<Longrightarrow> x = y"
  shows "card (fmdom' M) = card (fmran' M)"
proof -
  have injective: "inj_on (\<lambda>k. the (fmlookup M k)) (fmdom' M)"
    by (rule fmap_unique_lookup_inj) (rule unique)
  show ?thesis using card_image[OF injective]
    by (simp add: fmap_range_image)
qed



definition fmap_new_output ::
  "'v set \<Rightarrow> ('k,'v) fmap \<Rightarrow> ('k,'v) fmap \<Rightarrow> bool" where
  "fmap_new_output B M N \<longleftrightarrow>
    (\<exists>k v. fmlookup M k=None \<and> fmlookup N k=Some v \<and> v\<in>B)"

lemma fmap_new_output_refl [simp]: "\<not> fmap_new_output B M M"
  by (auto simp: fmap_new_output_def)

lemma fmap_new_output_update [simp]:
  "fmap_new_output B M (fmupd k v M) \<longleftrightarrow>
    fmlookup M k=None \<and> v\<in>B"
  by (auto simp: fmap_new_output_def)

lemma fmap_range_update_card_le:
  "card (fmran' (fmupd k v M)) \<le> Suc (card (fmran' M))"
proof -
  have sub: "fmran' (fmupd k v M) \<subseteq> insert v (fmran' M)"
    by (auto simp: fmlookup_ran'_iff split: if_splits)
  have "card (fmran' (fmupd k v M)) \<le> card (insert v (fmran' M))"
    by (rule card_mono[OF _ sub]) (simp add: fmran'_alt_def)
  also have "... \<le> Suc (card (fmran' M))"
    by (simp add: card_insert_if fmran'_alt_def)
  finally show ?thesis .
qed

lemma fmap_new_output_update_from_good:
  assumes good: "\<not> fmap_new_output B M N"
  shows "{v. fmap_new_output B M (fmupd k v N)} \<subseteq> B"
  using good
  by (force simp: fmap_new_output_def split: if_splits)

lemma fmap_lookup_pullback:
  assumes "M \<subseteq>\<^sub>f N" "\<not> fmap_new_output B M N"
    "fmlookup N k=Some v" "v\<in>B"
  shows "fmlookup M k=Some v"
  using assms unfolding fmap_new_output_def fmsubset_alt_def fmpred_iff by force

definition fmap_relation_active ::
  "(('k,'v) fmap \<Rightarrow> 'k \<Rightarrow> 'v \<Rightarrow> bool) \<Rightarrow>
    ('k,'v) fmap \<Rightarrow> 'k \<Rightarrow> 'v \<Rightarrow> bool" where
  "fmap_relation_active R M k v \<longleftrightarrow> fmlookup M k=Some v \<and> R M k v"

definition fmap_relation_transition ::
  "(('k,'v) fmap \<Rightarrow> 'k \<Rightarrow> 'v \<Rightarrow> bool) \<Rightarrow>
    ('k,'v) fmap \<Rightarrow> ('k,'v) fmap \<Rightarrow> bool" where
  "fmap_relation_transition R M N \<longleftrightarrow>
    (\<exists>k v. fmap_relation_active R N k v \<and> \<not> fmap_relation_active R M k v)"

lemma fmap_relation_transition_split:
  "fmap_relation_transition R M N \<Longrightarrow>
    fmap_relation_transition R M T \<or> fmap_relation_transition R T N"
  by (auto simp: fmap_relation_transition_def)

lemma fmap_relation_transition_refl [simp]: "\<not> fmap_relation_transition R M M"
  by (simp add: fmap_relation_transition_def)

lemma fmap_static_relation_fresh_update:
  assumes "fmlookup M k = None"
  shows "fmap_relation_transition (\<lambda>_ k v. R k v) M (fmupd k v M) \<longleftrightarrow> R k v"
  using assms
  by (force simp: fmap_relation_transition_def fmap_relation_active_def split: if_splits)

definition fmap_relation_direct ::
  "(('k,'v) fmap \<Rightarrow> 'k \<Rightarrow> 'v \<Rightarrow> bool) \<Rightarrow>
    ('k,'v) fmap \<Rightarrow> 'k \<Rightarrow> 'v \<Rightarrow> bool" where
  "fmap_relation_direct R M k v \<longleftrightarrow>
    fmap_relation_active R (fmupd k v M) k v \<and> \<not> fmap_relation_active R M k v"

definition fmap_relation_drift ::
  "(('k,'v) fmap \<Rightarrow> 'k \<Rightarrow> 'v \<Rightarrow> bool) \<Rightarrow>
    ('k,'v) fmap \<Rightarrow> 'k \<Rightarrow> 'v \<Rightarrow> bool" where
  "fmap_relation_drift R M k v \<longleftrightarrow>
    (\<exists>a b. a\<noteq>k \<and> fmap_relation_active R (fmupd k v M) a b \<and>
      \<not> fmap_relation_active R M a b)"

lemma fmap_relation_update_split:
  "fmap_relation_transition R M (fmupd k v M) \<longleftrightarrow>
    fmap_relation_direct R M k v \<or> fmap_relation_drift R M k v"
  unfolding fmap_relation_transition_def fmap_relation_direct_def fmap_relation_drift_def
    fmap_relation_active_def
  by (auto split: if_splits)

lemma fmap_relation_update_card:
  assumes finite_direct: "finite {v. fmap_relation_direct R M k v}"
    and finite_drift: "finite {v. fmap_relation_drift R M k v}"
    and direct: "card {v. fmap_relation_direct R M k v}\<le>b"
    and drift: "card {v. fmap_relation_drift R M k v}\<le>d"
  shows "card {v. fmap_relation_transition R M (fmupd k v M)}\<le>b+d"
proof -
  have set_eq: "{v. fmap_relation_transition R M (fmupd k v M)} =
      {v. fmap_relation_direct R M k v}\<union>{v. fmap_relation_drift R M k v}"
    by (rule set_eqI) (simp add: fmap_relation_update_split)
  show ?thesis unfolding set_eq
    by (rule order_trans[OF card_Un_le]) (rule add_mono[OF direct drift])
qed

definition fmap_guarded_relation ::
  "(('k,'v) fmap \<Rightarrow> bool) \<Rightarrow> (('k,'v) fmap \<Rightarrow> 'k \<Rightarrow> 'v \<Rightarrow> bool) \<Rightarrow>
    ('k,'v) fmap \<Rightarrow> 'k \<Rightarrow> 'v \<Rightarrow> bool" where
  "fmap_guarded_relation G R M k v \<longleftrightarrow> G M \<and> R M k v"

lemma fmap_guarded_active [simp]:
  "fmap_relation_active (fmap_guarded_relation G R) M k v \<longleftrightarrow>
    G M \<and> fmap_relation_active R M k v"
  by (auto simp: fmap_relation_active_def fmap_guarded_relation_def)

lemma fmap_guarded_transition:
  assumes backward: "G N \<Longrightarrow> G M"
    and hit: "fmap_relation_transition (fmap_guarded_relation G R) M N"
  shows "fmap_relation_transition R M N"
  using assms by (auto simp: fmap_relation_transition_def)

lemma fmap_domain_cap_update:
  "card (fmdom' (fmupd k v M)) \<le> L \<Longrightarrow> card (fmdom' M) \<le> L"
  by (simp add: fmdom'_fmupd card_insert_if split: if_splits)

lemma fmap_guarded_update_card:
  assumes alphabet: "finite U"
    and backward: "\<And>v. v\<in>U \<Longrightarrow> G (fmupd k v M) \<Longrightarrow> G M"
    and direct: "G M \<Longrightarrow> card {v\<in>U. fmap_relation_direct R M k v}\<le>b"
    and drift: "G M \<Longrightarrow> card {v\<in>U. fmap_relation_drift R M k v}\<le>d"
  shows "card {v\<in>U. fmap_relation_transition (fmap_guarded_relation G R)
    M (fmupd k v M)}\<le>b+d"
proof (cases "G M")
  case True
  have step: "\<And>v. v\<in>U \<Longrightarrow>
      fmap_relation_transition (fmap_guarded_relation G R) M (fmupd k v M) \<Longrightarrow>
      fmap_relation_transition R M (fmupd k v M)"
    by (rule fmap_guarded_transition) (auto intro: backward)
  have subset: "{v\<in>U. fmap_relation_transition (fmap_guarded_relation G R)
      M (fmupd k v M)} \<subseteq>
      {v\<in>U. fmap_relation_direct R M k v} \<union>
      {v\<in>U. fmap_relation_drift R M k v}"
    using step by (auto simp: fmap_relation_update_split)
  have "card {v\<in>U. fmap_relation_transition (fmap_guarded_relation G R)
      M (fmupd k v M)} \<le> card
      ({v\<in>U. fmap_relation_direct R M k v} \<union> {v\<in>U. fmap_relation_drift R M k v})"
    by (rule card_mono[OF _ subset]) (use alphabet in auto)
  also have "... \<le> b+d"
    by (rule order_trans[OF card_Un_le]) (rule add_mono[OF direct[OF True] drift[OF True]])
  finally show ?thesis .
next
  case False
  have empty: "{v\<in>U. fmap_relation_transition (fmap_guarded_relation G R)
      M (fmupd k v M)} = {}"
    using backward False by (auto simp: fmap_relation_transition_def)
  show ?thesis unfolding empty by simp
qed

lemma fmap_relation_active_empty [simp]:
  "\<not> fmap_relation_active R fmempty k v"
  by (simp add: fmap_relation_active_def)

lemma fmap_relation_transition_empty:
  "fmap_relation_transition R fmempty M \<longleftrightarrow>
    (\<exists>k v. fmap_relation_active R M k v)"
  by (simp add: fmap_relation_transition_def)

lemma fmap_bad_round_active:
  assumes hit: "\<exists>i<n. answer i\<in>bad i"
    and certificates: "\<And>i. i<n \<Longrightarrow> \<exists>c.
      certificate i c \<and> fmlookup M (key i c)=Some (answer i)"
    and introduction: "\<And>i c. i<n \<Longrightarrow> certificate i c \<Longrightarrow>
      answer i\<in>bad i \<Longrightarrow> R M (key i c) (answer i)"
  shows "\<exists>k v. fmap_relation_active R M k v"
proof -
  from hit obtain i where i: "i<n" and bad: "answer i\<in>bad i" by blast
  from certificates[OF i] obtain c where cert: "certificate i c"
    and lookup: "fmlookup M (key i c)=Some (answer i)" by blast
  have "fmap_relation_active R M (key i c) (answer i)"
    unfolding fmap_relation_active_def
    using lookup introduction[OF i cert bad] by blast
  then show ?thesis by blast
qed

text \<open>A new answer can activate an earlier cached key by changing its evidence.
The direct response cap and finite drift targets are therefore separate inputs.
The guard must hold before an insertion whenever it holds afterwards.\<close>

lemma fmap_guarded_transition_target_card:
 assumes alphabet: "finite U"
   and backward: "\<And>v. v\<in>U \<Longrightarrow> G (fmupd k v M) \<Longrightarrow> G M"
   and direct: "G M \<Longrightarrow> card {v\<in>U. fmap_relation_direct R M k v} \<le> b"
   and drift: "G M \<Longrightarrow> {v\<in>U. fmap_relation_drift R M k v} \<subseteq> T"
   and finite: "finite T" and cap: "G M \<Longrightarrow> card T \<le> d"
 shows "card {v\<in>U. fmap_relation_transition (fmap_guarded_relation G R) M (fmupd k v M)} \<le> b+d"
proof (rule fmap_guarded_update_card[where G=G and R=R and U=U and k=k and M=M, OF alphabet backward direct])
 assume guard: "G M"
 have "card {v\<in>U. fmap_relation_drift R M k v} \<le> card T"
   by (rule card_mono[OF finite drift[OF guard]])
 also have "... \<le> d" by (rule cap[OF guard])
 finally show "card {v\<in>U. fmap_relation_drift R M k v} \<le> d" .
qed

text \<open>A backward evidence contract confines relation drift to its exceptional answers.\<close>

lemma fmap_drift_target_from_pullback:
 assumes pullback: "\<And>a b. a\<noteq>k \<Longrightarrow> fmlookup (fmupd k v M) a=Some b \<Longrightarrow>
   R (fmupd k v M) a b \<Longrightarrow> v\<notin>T \<Longrightarrow> R M a b"
   and drift: "fmap_relation_drift R M k v"
 shows "v\<in>T"
proof (rule ccontr)
 assume no_target: "v\<notin>T"
 from drift obtain a b where neq: "a\<noteq>k" and lookup: "fmlookup (fmupd k v M) a=Some b"
   and active: "R (fmupd k v M) a b" and inactive: "\<not>fmap_relation_active R M a b"
   unfolding fmap_relation_drift_def fmap_relation_active_def by blast
 have old: "R M a b" by (rule pullback[OF neq lookup active no_target])
 have "fmap_relation_active R M a b"
   using old lookup neq by (simp add: fmap_relation_active_def)
 then show False using inactive by contradiction
qed

lemma fmap_drift_card_from_pullback:
 assumes finite: "finite T" and cap: "card T\<le>d"
   and pullback: "\<And>v a b. a\<noteq>k \<Longrightarrow> fmlookup (fmupd k v M) a=Some b \<Longrightarrow>
     R (fmupd k v M) a b \<Longrightarrow> v\<notin>T \<Longrightarrow> R M a b"
 shows "card {v. fmap_relation_drift R M k v}\<le>d"
proof -
 have subset: "{v. fmap_relation_drift R M k v}\<subseteq>T"
  proof (rule subsetI)
    fix v assume member: "v\<in>{v. fmap_relation_drift R M k v}"
    have drift: "fmap_relation_drift R M k v" using member by simp
    show "v\<in>T"
      by (rule fmap_drift_target_from_pullback[where R=R and M=M and k=k, OF _ drift])
        (rule pullback)
  qed
 show ?thesis by (rule order_trans[OF card_mono[OF finite subset] cap])
qed

text \<open>A cache history records the map before each answer. Repeated keys
must return their cached value, so every step preserves earlier lookups.\<close>

fun fmap_consistent_history ::
  "('k,'v) fmap \<Rightarrow> (('k,'v) fmap \<times> 'k \<times> 'v) list \<Rightarrow> ('k,'v) fmap \<Rightarrow> bool"
where
  "fmap_consistent_history M [] U \<longleftrightarrow> M=U"
| "fmap_consistent_history M ((Me,k,x)#es) U \<longleftrightarrow>
    Me=M \<and> (fmlookup M k=None \<or> fmlookup M k=Some x) \<and>
    fmap_consistent_history (fmupd k x M) es U"

lemma fmap_consistent_history_extension:
  assumes "fmap_consistent_history M es U"
  shows "M \<subseteq>\<^sub>f U"
  using assms
proof (induction es arbitrary: M)
  case Nil then show ?case by (simp add: fmsubset_alt_def fmpred_iff)
next
  case (Cons e es)
  obtain Me k x where e: "e=(Me,k,x)" by (cases e) auto
  have tail: "fmap_consistent_history (fmupd k x M) es U"
    and lookup: "fmlookup M k=None \<or> fmlookup M k=Some x"
    using Cons.prems by (auto simp: e)
  have step: "fmlookup (fmupd k x M) a=Some y" if "fmlookup M a=Some y" for a y
    using that lookup by (cases "a=k") auto
  show ?case using Cons.IH[OF tail] step
    unfolding fmsubset_alt_def fmpred_iff by blast
qed

lemma fmap_consistent_history_append:
  "fmap_consistent_history M (xs@ys) U \<longleftrightarrow>
    (\<exists>V. fmap_consistent_history M xs V \<and> fmap_consistent_history V ys U)"
  by (induction xs arbitrary: M) (auto split: prod.splits)

lemma fmap_consistent_history_entry:
  assumes history: "fmap_consistent_history M (pre @ e # post) U"
  obtains Me k x where "e=(Me,k,x)" "fmap_consistent_history M pre Me"
    "fmlookup Me k=None \<or> fmlookup Me k=Some x"
    "fmap_consistent_history (fmupd k x Me) post U"
proof -
  obtain Me k x where e: "e=(Me,k,x)" by (cases e) auto
  show thesis by (rule that[OF e])
    (use history in \<open>auto simp: fmap_consistent_history_append e\<close>)
qed

lemma fmap_consistent_history_member:
  assumes history: "fmap_consistent_history M es U" and member: "e\<in>set es"
  obtains Me k x where "e=(Me,k,x)" "M \<subseteq>\<^sub>f Me" "Me \<subseteq>\<^sub>f U"
    "fmupd k x Me \<subseteq>\<^sub>f U" "fmlookup U k=Some x"
proof -
  obtain pre post where es: "es=pre@e#post" using split_list[OF member] by blast
  from fmap_consistent_history_entry[OF history[unfolded es]] obtain Me k x where
    e: "e=(Me,k,x)" and pre: "fmap_consistent_history M pre Me"
    and lookup: "fmlookup Me k=None \<or> fmlookup Me k=Some x"
    and post: "fmap_consistent_history (fmupd k x Me) post U" .
  have a: "M \<subseteq>\<^sub>f Me" by (rule fmap_consistent_history_extension[OF pre])
  have b: "Me \<subseteq>\<^sub>f U"
    by (rule fmap_consistent_history_extension[where es="e#post"])
      (use post lookup in \<open>simp add: e\<close>)
  have c: "fmupd k x Me \<subseteq>\<^sub>f U" by (rule fmap_consistent_history_extension[OF post])
  have stored: "fmlookup U k=Some x"
    using c unfolding fmsubset_alt_def fmpred_iff by force
  show thesis by (rule that[OF e a b c stored])
qed

lemma fmap_consistent_history_first_insertion:
  assumes history: "fmap_consistent_history M es U"
    and absent: "fmlookup M k=None" and final: "fmlookup U k=Some z"
  shows "\<exists>pre V post. es=pre@(V,k,z)#post \<and> fmap_consistent_history M pre V \<and>
    fmlookup V k=None \<and> fmap_consistent_history (fmupd k z V) post U"
  using history absent final
proof (induction es arbitrary: M)
  case Nil then show ?case by simp
next
  case (Cons e es)
  obtain Me ke x where e: "e=(Me,ke,x)" by (cases e) auto
  have Me: "Me=M" and tail: "fmap_consistent_history (fmupd ke x M) es U"
    and old: "fmlookup M ke=None \<or> fmlookup M ke=Some x"
    using Cons.prems by (auto simp: e)
  show ?case
  proof (cases "ke=k")
    case True
    have "fmupd ke x M \<subseteq>\<^sub>f U" by (rule fmap_consistent_history_extension[OF tail])
    then have "fmlookup U ke=Some x" unfolding fmsubset_alt_def fmpred_iff by force
    then have xz: "x=z" using Cons.prems(3) True by simp
    show ?thesis
      by (intro exI[of _ "[]"] exI[of _ M] exI[of _ es])
        (use Cons.prems tail True xz Me in \<open>auto simp: e\<close>)
  next
    case False
    have absent': "fmlookup (fmupd ke x M) k=None" using False Cons.prems(2) by simp
    from Cons.IH[OF tail absent' Cons.prems(3)] obtain pre V post where ih:
      "es=pre@(V,k,z)#post" "fmap_consistent_history (fmupd ke x M) pre V"
      "fmlookup V k=None" "fmap_consistent_history (fmupd k z V) post U" by blast
    show ?thesis
      by (intro exI[of _ "e#pre"] exI[of _ V] exI[of _ post])
        (use ih Me old in \<open>auto simp: e\<close>)
  qed
qed

lemma fmap_consistent_history_no_new_target:
  assumes history: "fmap_consistent_history M es U"
    and mono: "\<And>A B. A \<subseteq>\<^sub>f B \<Longrightarrow> T A\<subseteq>T B"
    and good: "\<And>V k x. (V,k,x)\<in>set es \<Longrightarrow> fmlookup V k=None \<Longrightarrow> x\<notin>T V"
  shows "\<not> fmap_new_output (T M) M U"
proof
  assume "fmap_new_output (T M) M U"
  then obtain k z where absent: "fmlookup M k=None" and final: "fmlookup U k=Some z"
    and target: "z\<in>T M" unfolding fmap_new_output_def by blast
  from fmap_consistent_history_first_insertion[OF history absent final]
  obtain pre V post where es: "es=pre@(V,k,z)#post"
    and prefix: "fmap_consistent_history M pre V" and fresh: "fmlookup V k=None" by blast
  have "M \<subseteq>\<^sub>f V" by (rule fmap_consistent_history_extension[OF prefix])
  then have "z\<in>T V" using mono target by blast
  moreover have "z\<notin>T V" by (rule good[OF _ fresh]) (simp add: es)
  ultimately show False by contradiction
qed

end
