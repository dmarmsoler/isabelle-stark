(*  Title:      Channel_Core.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Channel_Core
  imports
  "Stark_Core.Merkle_Tree"
begin















record 'a protocol_channel = "('a protocol_hash_input, 'a) hash" +
  PState :: 'a
  PTranscript :: "'a list"
  PTraceFriCounter :: nat
  PCompositionFriCounter :: nat
  PAlphaCounter :: nat
  PQueryCounter :: nat

type_synonym ('a, 'b, 'c) protocol_c_monad =
  "('b, ('a, 'c) protocol_channel_scheme) state_monad"

definition protocol_receive_tagged_random_field_element
  :: "('a \<Rightarrow> 'a protocol_hash_input) \<Rightarrow>
      ('a, 'a::finite, 'b) protocol_c_monad"
where
  "protocol_receive_tagged_random_field_element tag \<equiv>
    do {
      s \<leftarrow> get;
      r \<leftarrow> hash (tag (PState s));
      return r
    }"

definition protocol_receive_random_field_element
  :: "('a, 'a::finite, 'b) protocol_c_monad"
where
  "protocol_receive_random_field_element \<equiv>
    protocol_receive_tagged_random_field_element FiatShamirChallenge"

definition protocol_receive_counted_tagged_random_field_element
  :: "((('a, 'b) protocol_channel_scheme) \<Rightarrow> nat) \<Rightarrow>
      ((('a, 'b) protocol_channel_scheme) \<Rightarrow> ('a, 'b) protocol_channel_scheme) \<Rightarrow>
      (nat \<Rightarrow> 'a \<Rightarrow> 'a protocol_hash_input) \<Rightarrow>
      ('a, 'a::finite, 'b) protocol_c_monad"
where
  "protocol_receive_counted_tagged_random_field_element counter bump tag \<equiv>
    do {
      s \<leftarrow> get;
      r \<leftarrow> hash (tag (counter s) (PState s));
      modify bump;
      return r
    }"

definition protocol_send
  :: "('a \<Rightarrow> 'a \<Rightarrow> 'a) \<Rightarrow> 'a \<Rightarrow>
      ('a, unit, 'b) protocol_c_monad"
where
  "protocol_send absorb x \<equiv>
    modify
      (\<lambda>s. s\<lparr>
        PState := absorb (PState s) x,
        PTranscript := x # PTranscript s\<rparr>)"

definition protocol_read
  :: "('a \<Rightarrow> 'a \<Rightarrow> 'a) \<Rightarrow> ('a, 'a, 'b) protocol_c_monad"
where
  "protocol_read absorb \<equiv>
    do {
      s \<leftarrow> get;
      assert (PTranscript s \<noteq> []);
      modify
        (\<lambda>s. s\<lparr>
          PState := absorb (PState s) (hd (PTranscript s)),
          PTranscript := tl (PTranscript s)\<rparr>);
      return (hd (PTranscript s))
    }"

definition protocol_absorb_read
  :: "('a::finite, 'a, 'b) protocol_c_monad"
where
  "protocol_absorb_read \<equiv>
    do {
      s \<leftarrow> get;
      assert (PTranscript s \<noteq> []);
      h \<leftarrow> (hash (TranscriptAbsorb (PState s) (hd (PTranscript s))) ::
        ('a, 'a, 'b) protocol_c_monad);
      modify
        (\<lambda>s. s\<lparr>
          PState := h,
          PTranscript := tl (PTranscript s)\<rparr>);
      return (hd (PTranscript s))
    }"

lemma protocol_hash_no_failure:
  "None \<notin> set_pmf (((hash x) s))"
  unfolding hash_def apply_hash_def modify_HashMap_def
  by (intro no_failure_bindI) simp_all

lemma protocol_receive_tagged_random_field_element_no_failure:
  "None \<notin>
    set_pmf (((protocol_receive_tagged_random_field_element tag) s))"
  unfolding protocol_receive_tagged_random_field_element_def
  by (intro no_failure_bindI) (simp_all add: protocol_hash_no_failure)

lemma protocol_receive_random_field_element_no_failure:
  "None \<notin>
    set_pmf ((protocol_receive_random_field_element s))"
  unfolding protocol_receive_random_field_element_def
  by (rule protocol_receive_tagged_random_field_element_no_failure)

lemma protocol_receive_counted_tagged_random_field_element_no_failure:
  "None \<notin>
    set_pmf (((protocol_receive_counted_tagged_random_field_element counter bump tag) s))"
  unfolding protocol_receive_counted_tagged_random_field_element_def
  by (intro no_failure_bindI) (simp_all add: protocol_hash_no_failure)

lemma protocol_send_outcome:
  assumes "Some ((), t) \<in> set_pmf ((protocol_send absorb x) s)"
  shows
    "t = s\<lparr>
      PState := absorb (PState s) x,
      PTranscript := x # PTranscript s\<rparr>"
  using assms
  unfolding protocol_send_def modify_def
  by (auto elim!: set_pmf_bindE)

lemma protocol_read_cons_outcome:
  assumes "Some (y, t) \<in>
    set_pmf ((protocol_read absorb)
      (s\<lparr>PTranscript := x # xs\<rparr>))"
  shows
    "y = x \<and>
     t = s\<lparr>
       PState := absorb (PState s) x,
       PTranscript := xs\<rparr>"
  using assms
  unfolding protocol_read_def modify_def assert_def
  by (auto elim!: set_pmf_bindE)

lemma protocol_hash_channel_preserves:
  assumes "Some (h, t) \<in> set_pmf ((hash x) s)"
  shows "PState t = PState s"
    and "PTranscript t = PTranscript s"
    and "PTraceFriCounter t = PTraceFriCounter s"
    and "PCompositionFriCounter t = PCompositionFriCounter s"
    and "PAlphaCounter t = PAlphaCounter s"
    and "PQueryCounter t = PQueryCounter s"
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
  from rest obtain u s2 where
    mod: "Some (u, s2) \<in> set_pmf ((modify_HashMap x a) s1)"
    and ret: "Some (h, t) \<in> set_pmf ((return a) s2)"
    by (elim set_pmf_bindE)
  from mod have s2: "s2 = s1\<lparr>HashMap := fmupd x a (HashMap s1)\<rparr>"
    unfolding modify_HashMap_def modify_def
    by (auto elim!: set_pmf_bindE)
  from ret have t: "t = s2"
    by auto
  show "PState t = PState s"
    unfolding t s2 s1 by simp
  show "PTranscript t = PTranscript s"
    unfolding t s2 s1 by simp
  show "PTraceFriCounter t = PTraceFriCounter s"
    unfolding t s2 s1 by simp
  show "PCompositionFriCounter t = PCompositionFriCounter s"
    unfolding t s2 s1 by simp
  show "PAlphaCounter t = PAlphaCounter s"
    unfolding t s2 s1 by simp
  show "PQueryCounter t = PQueryCounter s"
    unfolding t s2 s1 by simp
qed

lemma protocol_absorb_read_cons_outcome:
  assumes "Some (y, t) \<in>
    set_pmf (protocol_absorb_read (s\<lparr>PTranscript := x # xs\<rparr>))"
  obtains h u where
    "y = x"
    "Some (h, u) \<in>
      set_pmf
        ((hash (TranscriptAbsorb (PState s) x))
          (s\<lparr>PTranscript := x # xs\<rparr>))"
    "t = u\<lparr>PState := h, PTranscript := xs\<rparr>"
    "PState u = PState s"
    "PTranscript u = x # xs"
    "s\<lparr>PTranscript := x # xs\<rparr> \<le> u"
proof -
  let ?s = "s\<lparr>PTranscript := x # xs\<rparr>"
  from assms obtain h u where y_eq: "y = x"
    and hash_out:
      "Some (h, u) \<in>
        set_pmf ((hash (TranscriptAbsorb (PState s) x)) ?s)"
    and mod_out:
      "Some ((), t) \<in>
        set_pmf
          ((modify
              (\<lambda>s. s\<lparr>PState := h,
                PTranscript := tl (PTranscript s)\<rparr>)) u)"
    unfolding protocol_absorb_read_def assert_def
    by (auto elim!: set_pmf_bindE)
  have tr_u: "PTranscript u = x # xs"
    using protocol_hash_channel_preserves(2)[OF hash_out] by simp
  have st_u: "PState u = PState s"
    using protocol_hash_channel_preserves(1)[OF hash_out] by simp
  have t_eq: "t = u\<lparr>PState := h, PTranscript := xs\<rparr>"
    using mod_out tr_u unfolding modify_def
    by (auto elim!: set_pmf_bindE)
  have ext: "?s \<le> u"
    using protocol_merkle.hash_outcome(1)[OF hash_out] .
  show ?thesis
    by (rule that[OF y_eq hash_out t_eq st_u tr_u ext])
qed

lemma protocol_hash_preserves_other_lookup:
  assumes outcome: "Some (h, t) \<in> set_pmf ((hash x) s)"
    and neq: "y \<noteq> x"
  shows "fmlookup (HashMap t) y = fmlookup (HashMap s) y"
proof -
  from outcome obtain a s1 where
    a: "Some (a, s1) \<in> set_pmf ((apply_hash x) s)"
    and rest: "Some (h, t) \<in>
      set_pmf ((modify_HashMap x a \<bind> (\<lambda>_. return a)) s1)"
  proof -
    have "Some (h, t) \<in>
      set_pmf ((apply_hash x \<bind> (\<lambda>a. modify_HashMap x a \<bind> (\<lambda>_. return a))) s)"
      using outcome unfolding hash_def .
    then show ?thesis
      by (rule set_pmf_bindE) (rule that)
  qed
  have s1: "s1 = s"
    using a
    unfolding apply_hash_def lift_def spmf_of_pmf_def
    by (auto simp: set_map_pmf)
  from rest obtain u s2 where
    mod: "Some (u, s2) \<in> set_pmf ((modify_HashMap x a) s1)"
    and ret: "Some (h, t) \<in> set_pmf ((return a) s2)"
    by (elim set_pmf_bindE)
  have s2: "s2 = s1\<lparr>HashMap := fmupd x a (HashMap s1)\<rparr>"
    using mod unfolding modify_HashMap_def modify_def
    by (auto elim!: set_pmf_bindE)
  have t: "t = s2"
    using ret by auto
  show ?thesis
    unfolding t s2 s1 using neq by simp
qed

lemma protocol_receive_random_field_element_outcome:
  assumes outcome:
    "Some (r, t) \<in>
      set_pmf (protocol_receive_random_field_element s)"
  shows
    "s \<le> t \<and>
     PState t = PState s \<and>
     PTranscript t = PTranscript s \<and>
     fmlookup (HashMap t) (FiatShamirChallenge (PState s)) = Some r"
proof -
  from outcome obtain s0 where
    get_s: "Some (s0, s0) \<in> set_pmf (get s)"
    and rest:
      "Some (r, t) \<in>
        set_pmf
          ((hash (FiatShamirChallenge (PState s0)) \<bind> return) s0)"
    unfolding protocol_receive_random_field_element_def
      protocol_receive_tagged_random_field_element_def
    by (auto elim!: set_pmf_bindE)
  have s0: "s0 = s"
    using get_s by simp
  have hash_out:
    "Some (r, t) \<in>
      set_pmf ((hash (FiatShamirChallenge (PState s))) s)"
    using rest unfolding s0 by simp
  show ?thesis
    using protocol_merkle.hash_outcome[OF hash_out]
      protocol_hash_channel_preserves[OF hash_out]
    by simp
qed

lemma protocol_receive_counted_tagged_random_field_element_outcomeE:
  assumes outcome:
    "Some (r, t) \<in>
      set_pmf ((protocol_receive_counted_tagged_random_field_element counter bump tag) s)"
  obtains u where
    "Some (r, u) \<in> set_pmf ((hash (tag (counter s) (PState s))) s)"
    "t = bump u"
proof -
  from outcome obtain u where hash_out:
    "Some (r, u) \<in> set_pmf ((hash (tag (counter s) (PState s))) s)"
    and frame: "t = bump u"
    unfolding protocol_receive_counted_tagged_random_field_element_def modify_def
    by (auto elim!: set_pmf_bindE)
  show ?thesis by (rule that[OF hash_out frame])
qed

lemma protocol_receive_counted_tagged_random_field_element_outcome:
  assumes outcome:
    "Some (r, t) \<in>
      set_pmf
        ((protocol_receive_counted_tagged_random_field_element counter bump tag) s)"
    and bump_hash: "\<And>u. HashMap (bump u) = HashMap u"
    and bump_state: "\<And>u. PState (bump u) = PState u"
    and bump_transcript: "\<And>u. PTranscript (bump u) = PTranscript u"
  shows
    "s \<le> t \<and>
     PState t = PState s \<and>
     PTranscript t = PTranscript s \<and>
     fmlookup (HashMap t) (tag (counter s) (PState s)) = Some r"
by (rule protocol_receive_counted_tagged_random_field_element_outcomeE[OF outcome])
    (use bump_hash bump_state bump_transcript in
      \<open>auto simp: less_eq_hash_ext_def
        dest: protocol_merkle.hash_outcome protocol_hash_channel_preserves\<close>)

lemma protocol_receive_counted_tagged_random_field_element_preserves_other_lookup:
  assumes outcome:
    "Some (r, t) \<in>
      set_pmf
        ((protocol_receive_counted_tagged_random_field_element counter bump tag) s)"
    and neq: "y \<noteq> tag (counter s) (PState s)"
    and bump_hash: "\<And>u. HashMap (bump u) = HashMap u"
  shows "fmlookup (HashMap t) y = fmlookup (HashMap s) y"
by (rule protocol_receive_counted_tagged_random_field_element_outcomeE[OF outcome])
    (use neq bump_hash in
      \<open>auto dest: protocol_hash_preserves_other_lookup\<close>)

lemma protocol_merkle_create_no_failure:
  "None \<notin> set_pmf (((protocol_merkle.create xs) s))"
proof (induction xs arbitrary: s rule: protocol_merkle.create.induct)
  case 1
  then show ?case by simp
next
  case (2 x)
  then show ?case
    by (simp add: no_failure_bindI protocol_hash_no_failure)
next
  case (3 v vb vc)
  then show ?case
    by (simp add: Let_def no_failure_bindI protocol_hash_no_failure)
qed

lemma protocol_merkle_create_preserves_channel:
  assumes outcome:
    "Some (r, t) \<in> set_pmf ((protocol_merkle.create xs) s)"
  shows "PState t = PState s"
    and "PTranscript t = PTranscript s"
    and "PTraceFriCounter t = PTraceFriCounter s"
    and "PCompositionFriCounter t = PCompositionFriCounter s"
    and "PAlphaCounter t = PAlphaCounter s"
    and "PQueryCounter t = PQueryCounter s"
proof -
  have both:
    "PState t = PState s \<and>
     PTranscript t = PTranscript s \<and>
     PTraceFriCounter t = PTraceFriCounter s \<and>
     PCompositionFriCounter t = PCompositionFriCounter s \<and>
     PAlphaCounter t = PAlphaCounter s \<and>
     PQueryCounter t = PQueryCounter s"
    if outcome:
      "Some (r, t) \<in> set_pmf ((protocol_merkle.create xs) s)"
    for xs r s t
    using outcome
  proof (induction xs arbitrary: r s t rule: protocol_merkle.create.induct)
    case 1
    then show ?case by simp
  next
    case (2 x)
    from "2.prems" obtain h u where
      h: "Some (h, u) \<in> set_pmf ((hash x) s)"
      and ret:
        "Some (r, t) \<in>
          set_pmf ((return \<langle>\<langle>\<rangle>, h, \<langle>\<rangle>\<rangle>) u)"
      by (auto elim!: set_pmf_bindE)
    have "PState u = PState s \<and>
      PTranscript u = PTranscript s \<and>
      PTraceFriCounter u = PTraceFriCounter s \<and>
      PCompositionFriCounter u = PCompositionFriCounter s \<and>
      PAlphaCounter u = PAlphaCounter s \<and>
      PQueryCounter u = PQueryCounter s"
      using protocol_hash_channel_preserves[OF h] by simp
    then show ?case
      using ret by simp
  next
    case (3 v vb vc)
    from "3.prems" obtain l s1 rn s2 val s3 where
      l:
        "Some (l, s1) \<in>
          set_pmf ((protocol_merkle.create
              (v # take (length vc div 2) (vb # vc))) s)"
      and rn:
        "Some (rn, s2) \<in>
          set_pmf ((protocol_merkle.create
              (drop (length vc div 2) (vb # vc))) s1)"
      and val:
        "Some (val, s3) \<in>
          set_pmf ((hash (MerkleNode (value l) (value rn))) s2)"
      and ret:
        "Some (r, t) \<in>
          set_pmf ((return \<langle>l, val, rn\<rangle>) s3)"
      by (auto simp: Let_def elim!: set_pmf_bindE)
    have s1:
      "PState s1 = PState s \<and>
       PTranscript s1 = PTranscript s \<and>
       PTraceFriCounter s1 = PTraceFriCounter s \<and>
       PCompositionFriCounter s1 = PCompositionFriCounter s \<and>
       PAlphaCounter s1 = PAlphaCounter s \<and>
       PQueryCounter s1 = PQueryCounter s"
      using "3.IH"(1)[of "length (v # vb # vc) div 2" l s1 s] l
      by simp
    have s2:
      "PState s2 = PState s1 \<and>
       PTranscript s2 = PTranscript s1 \<and>
       PTraceFriCounter s2 = PTraceFriCounter s1 \<and>
       PCompositionFriCounter s2 = PCompositionFriCounter s1 \<and>
       PAlphaCounter s2 = PAlphaCounter s1 \<and>
       PQueryCounter s2 = PQueryCounter s1"
      using "3.IH"(2)[of "length (v # vb # vc) div 2" rn s2 s1] rn
      by simp
    have s3:
      "PState s3 = PState s2 \<and>
       PTranscript s3 = PTranscript s2 \<and>
       PTraceFriCounter s3 = PTraceFriCounter s2 \<and>
       PCompositionFriCounter s3 = PCompositionFriCounter s2 \<and>
       PAlphaCounter s3 = PAlphaCounter s2 \<and>
       PQueryCounter s3 = PQueryCounter s2"
      using protocol_hash_channel_preserves[OF val] by simp
    show ?case
      using s1 s2 s3 ret by simp
  qed
  show "PState t = PState s"
    using both[OF assms] by simp
  show "PTranscript t = PTranscript s"
    using both[OF assms] by simp
  show "PTraceFriCounter t = PTraceFriCounter s"
    using both[OF assms] by simp
  show "PCompositionFriCounter t = PCompositionFriCounter s"
    using both[OF assms] by simp
  show "PAlphaCounter t = PAlphaCounter s"
    using both[OF assms] by simp
  show "PQueryCounter t = PQueryCounter s"
    using both[OF assms] by simp
qed

locale protocol_channel_compat =
  fixes concat :: "'a::finite \<Rightarrow> 'a \<Rightarrow> 'a"
begin

definition create
  :: "'a list \<Rightarrow> ('a protocol_hash_input, 'a, 'a tree, 'b) hash_monad"
  where "create xs = protocol_create xs"

definition check_authentication_path
  :: "nat \<Rightarrow> nat \<Rightarrow> 'a \<Rightarrow> 'a list \<Rightarrow>
      ('a protocol_hash_input, 'a, 'a, 'b) hash_monad"
  where
    "check_authentication_path len idx leaf path =
      protocol_check_authentication_path len idx leaf path"

definition created_tree
  :: "'a list \<Rightarrow> 'a tree \<Rightarrow>
      ('a protocol_hash_input, 'a, 'b) hash_scheme \<Rightarrow> bool"
  where "created_tree xs r s \<longleftrightarrow> protocol_created_tree xs r s"

definition receive_random_field_element
  :: "('a, 'a, 'b) protocol_c_monad"
  where
    "receive_random_field_element = protocol_receive_random_field_element"

definition receive_trace_fri_challenge
  :: "('a, 'a, 'b) protocol_c_monad"
  where
    "receive_trace_fri_challenge =
      protocol_receive_counted_tagged_random_field_element
        PTraceFriCounter
        (\<lambda>s. s\<lparr>PTraceFriCounter := Suc (PTraceFriCounter s)\<rparr>)
        TraceFriChallenge"

definition receive_composition_fri_challenge
  :: "('a, 'a, 'b) protocol_c_monad"
  where
    "receive_composition_fri_challenge =
      protocol_receive_counted_tagged_random_field_element
        PCompositionFriCounter
        (\<lambda>s. s\<lparr>PCompositionFriCounter := Suc (PCompositionFriCounter s)\<rparr>)
        CompositionFriChallenge"

definition receive_alpha_challenge
  :: "('a, 'a, 'b) protocol_c_monad"
  where
    "receive_alpha_challenge =
      protocol_receive_counted_tagged_random_field_element
        PAlphaCounter
        (\<lambda>s. s\<lparr>PAlphaCounter := Suc (PAlphaCounter s)\<rparr>)
        AlphaChallenge"

definition receive_query_index_challenge
  :: "('a, 'a, 'b) protocol_c_monad"
  where
    "receive_query_index_challenge =
      protocol_receive_counted_tagged_random_field_element
        PQueryCounter
        (\<lambda>s. s\<lparr>PQueryCounter := Suc (PQueryCounter s)\<rparr>)
        QueryIndexChallenge"

definition send :: "'a \<Rightarrow> ('a, unit, 'b) protocol_c_monad"
  where "send x = protocol_send concat x"

definition read :: "('a, 'a, 'b) protocol_c_monad"
  where "read = protocol_read concat"

lemmas set_pmf_bindE = set_pmf_bindE

lemmas hash_outcome = protocol_merkle.hash_outcome

lemmas hash_ext_refl = protocol_merkle.hash_ext_refl

lemmas hash_ext_trans = protocol_merkle.hash_ext_trans

lemmas hash_extension_lookup = protocol_merkle.hash_extension_lookup

lemmas hash_channel_preserves = protocol_hash_channel_preserves

lemma send_no_failure:
  "None \<notin> set_pmf (((send x) s))"
  unfolding send_def protocol_send_def
  by simp

lemma create_no_failure:
  "None \<notin> set_pmf (((create xs) s))"
  unfolding create_def protocol_create_def
  by (rule protocol_merkle_create_no_failure)

lemma created_tree_mono:
  assumes "created_tree xs r s0"
    and "s0 \<le> s"
  shows "created_tree xs r s"
  using assms
  unfolding created_tree_def
  by (rule protocol_created_tree_mono)

lemma create_outcome:
  assumes "Some (r, t) \<in> set_pmf ((create xs) s)"
  shows "s \<le> t \<and> created_tree xs r t"
  using protocol_create_outcome[OF assms[unfolded create_def]]
  unfolding created_tree_def by simp

lemma create_get_authentication_path_len:
  assumes "Some (r, t) \<in> set_pmf ((create xs) s)"
    and "0 < lgth"
    and "lgth \<le> length xs"
  shows "length (get_authentication_path lgth idx r) = floor_log lgth"
  using protocol_merkle.create_get_authentication_path_len
      [OF assms(1)[unfolded create_def protocol_create_def] assms(2)]
    assms(3)
  by simp

lemma create_preserves_channel:
  assumes "Some (r, t) \<in> set_pmf ((create xs) s)"
  shows "PState t = PState s"
    and "PTranscript t = PTranscript s"
    and "PTraceFriCounter t = PTraceFriCounter s"
    and "PCompositionFriCounter t = PCompositionFriCounter s"
    and "PAlphaCounter t = PAlphaCounter s"
    and "PQueryCounter t = PQueryCounter s"
  using protocol_merkle_create_preserves_channel
      [OF assms[unfolded create_def protocol_create_def]]
  by simp_all

lemma check_created_tree_outcome:
  assumes created: "created_tree xs r s0"
    and length_xs: "length xs = 2 ^ n"
    and i_bound: "i < length xs"
    and v: "v = xs ! i"
    and ext: "s0 \<le> s"
    and check:
      "Some (h, t) \<in> set_pmf ((check_authentication_path (length xs) i v
          (get_authentication_path (length xs) i r)) s)"
  shows "h = value r \<and> s \<le> t"
  using protocol_check_created_tree_outcome
      [OF created[unfolded created_tree_def] length_xs i_bound v ext
        check[unfolded check_authentication_path_def]]
  by simp

lemma receive_random_field_element_no_failure:
  "None \<notin> set_pmf ((receive_random_field_element s))"
  unfolding receive_random_field_element_def
  by (rule protocol_receive_random_field_element_no_failure)

lemma receive_trace_fri_challenge_no_failure:
  "None \<notin> set_pmf ((receive_trace_fri_challenge s))"
  unfolding receive_trace_fri_challenge_def
  by (rule protocol_receive_counted_tagged_random_field_element_no_failure)

lemma receive_composition_fri_challenge_no_failure:
  "None \<notin> set_pmf ((receive_composition_fri_challenge s))"
  unfolding receive_composition_fri_challenge_def
  by (rule protocol_receive_counted_tagged_random_field_element_no_failure)

lemma receive_alpha_challenge_no_failure:
  "None \<notin> set_pmf ((receive_alpha_challenge s))"
  unfolding receive_alpha_challenge_def
  by (rule protocol_receive_counted_tagged_random_field_element_no_failure)

lemma receive_query_index_challenge_no_failure:
  "None \<notin> set_pmf ((receive_query_index_challenge s))"
  unfolding receive_query_index_challenge_def
  by (rule protocol_receive_counted_tagged_random_field_element_no_failure)

lemma receive_random_field_element_outcome:
  assumes "Some (r, t) \<in>
    set_pmf (receive_random_field_element s)"
  shows
    "s \<le> t \<and>
     PState t = PState s \<and>
     PTranscript t = PTranscript s \<and>
     fmlookup (HashMap t) (FiatShamirChallenge (PState s)) = Some r"
  using protocol_receive_random_field_element_outcome
      [OF assms[unfolded receive_random_field_element_def]]
  by simp

lemma receive_trace_fri_challenge_outcome:
  assumes "Some (r, t) \<in> set_pmf (receive_trace_fri_challenge s)"
  shows
    "s \<le> t \<and>
     PState t = PState s \<and>
     PTranscript t = PTranscript s \<and>
     fmlookup (HashMap t)
       (TraceFriChallenge (PTraceFriCounter s) (PState s)) = Some r"
  using protocol_receive_counted_tagged_random_field_element_outcome
      [OF assms[unfolded receive_trace_fri_challenge_def]]
  by simp

lemma receive_composition_fri_challenge_outcome:
  assumes "Some (r, t) \<in>
    set_pmf (receive_composition_fri_challenge s)"
  shows
    "s \<le> t \<and>
     PState t = PState s \<and>
     PTranscript t = PTranscript s \<and>
     fmlookup (HashMap t)
       (CompositionFriChallenge (PCompositionFriCounter s) (PState s)) =
        Some r"
  using protocol_receive_counted_tagged_random_field_element_outcome
      [OF assms[unfolded receive_composition_fri_challenge_def]]
  by simp

lemma receive_alpha_challenge_outcome:
  assumes "Some (r, t) \<in> set_pmf (receive_alpha_challenge s)"
  shows
    "s \<le> t \<and>
     PState t = PState s \<and>
     PTranscript t = PTranscript s \<and>
     fmlookup (HashMap t)
       (AlphaChallenge (PAlphaCounter s) (PState s)) = Some r"
  using protocol_receive_counted_tagged_random_field_element_outcome
      [OF assms[unfolded receive_alpha_challenge_def]]
  by simp

lemma receive_query_index_challenge_outcome:
  assumes "Some (r, t) \<in> set_pmf (receive_query_index_challenge s)"
  shows
    "s \<le> t \<and>
     PState t = PState s \<and>
     PTranscript t = PTranscript s \<and>
     fmlookup (HashMap t)
       (QueryIndexChallenge (PQueryCounter s) (PState s)) = Some r"
  using protocol_receive_counted_tagged_random_field_element_outcome
      [OF assms[unfolded receive_query_index_challenge_def]]
  by simp

lemma receive_trace_fri_challenge_preserves_other_lookup:
  assumes "Some (r, t) \<in> set_pmf (receive_trace_fri_challenge s)"
    and "y \<noteq> TraceFriChallenge (PTraceFriCounter s) (PState s)"
  shows "fmlookup (HashMap t) y = fmlookup (HashMap s) y"
  using protocol_receive_counted_tagged_random_field_element_preserves_other_lookup
      [OF assms(1)[unfolded receive_trace_fri_challenge_def] assms(2)]
  by simp

lemma receive_composition_fri_challenge_preserves_other_lookup:
  assumes "Some (r, t) \<in>
    set_pmf (receive_composition_fri_challenge s)"
    and "y \<noteq> CompositionFriChallenge (PCompositionFriCounter s) (PState s)"
  shows "fmlookup (HashMap t) y = fmlookup (HashMap s) y"
  using protocol_receive_counted_tagged_random_field_element_preserves_other_lookup
      [OF assms(1)[unfolded receive_composition_fri_challenge_def] assms(2)]
  by simp

lemma receive_alpha_challenge_preserves_other_lookup:
  assumes "Some (r, t) \<in> set_pmf (receive_alpha_challenge s)"
    and "y \<noteq> AlphaChallenge (PAlphaCounter s) (PState s)"
  shows "fmlookup (HashMap t) y = fmlookup (HashMap s) y"
  using protocol_receive_counted_tagged_random_field_element_preserves_other_lookup
      [OF assms(1)[unfolded receive_alpha_challenge_def] assms(2)]
  by simp

lemma receive_query_index_challenge_preserves_other_lookup:
  assumes "Some (r, t) \<in> set_pmf (receive_query_index_challenge s)"
    and "y \<noteq> QueryIndexChallenge (PQueryCounter s) (PState s)"
  shows "fmlookup (HashMap t) y = fmlookup (HashMap s) y"
  using protocol_receive_counted_tagged_random_field_element_preserves_other_lookup
      [OF assms(1)[unfolded receive_query_index_challenge_def] assms(2)]
  by simp

lemma receive_trace_fri_challenge_counter_outcome:
  assumes "Some (r, t) \<in> set_pmf (receive_trace_fri_challenge s)"
  shows
    "PTraceFriCounter t = Suc (PTraceFriCounter s) \<and>
     PCompositionFriCounter t = PCompositionFriCounter s \<and>
     PAlphaCounter t = PAlphaCounter s \<and>
     PQueryCounter t = PQueryCounter s"
by (rule protocol_receive_counted_tagged_random_field_element_outcomeE[
        OF assms[unfolded receive_trace_fri_challenge_def]])
    (auto dest: protocol_hash_channel_preserves)

lemma receive_composition_fri_challenge_counter_outcome:
  assumes "Some (r, t) \<in> set_pmf (receive_composition_fri_challenge s)"
  shows
    "PTraceFriCounter t = PTraceFriCounter s \<and>
     PCompositionFriCounter t = Suc (PCompositionFriCounter s) \<and>
     PAlphaCounter t = PAlphaCounter s \<and>
     PQueryCounter t = PQueryCounter s"
by (rule protocol_receive_counted_tagged_random_field_element_outcomeE[
        OF assms[unfolded receive_composition_fri_challenge_def]])
    (auto dest: protocol_hash_channel_preserves)

lemma receive_alpha_challenge_counter_outcome:
  assumes "Some (r, t) \<in> set_pmf (receive_alpha_challenge s)"
  shows
    "PTraceFriCounter t = PTraceFriCounter s \<and>
     PCompositionFriCounter t = PCompositionFriCounter s \<and>
     PAlphaCounter t = Suc (PAlphaCounter s) \<and>
     PQueryCounter t = PQueryCounter s"
by (rule protocol_receive_counted_tagged_random_field_element_outcomeE[
        OF assms[unfolded receive_alpha_challenge_def]])
    (auto dest: protocol_hash_channel_preserves)

lemma receive_query_index_challenge_counter_outcome:
  assumes "Some (r, t) \<in> set_pmf (receive_query_index_challenge s)"
  shows
    "PTraceFriCounter t = PTraceFriCounter s \<and>
     PCompositionFriCounter t = PCompositionFriCounter s \<and>
     PAlphaCounter t = PAlphaCounter s \<and>
     PQueryCounter t = Suc (PQueryCounter s)"
by (rule protocol_receive_counted_tagged_random_field_element_outcomeE[
        OF assms[unfolded receive_query_index_challenge_def]])
    (auto dest: protocol_hash_channel_preserves)

lemma receive_trace_fri_challenge_known_outcome:
  assumes "fmlookup (HashMap s)
      (TraceFriChallenge (PTraceFriCounter s) (PState s)) = Some r"
    and "Some (r', t) \<in> set_pmf (receive_trace_fri_challenge s)"
  shows
    "r' = r \<and> PState t = PState s \<and>
     PTranscript t = PTranscript s \<and> s \<le> t"
proof -
  have out:
    "s \<le> t \<and>
     PState t = PState s \<and>
     PTranscript t = PTranscript s \<and>
     fmlookup (HashMap t)
       (TraceFriChallenge (PTraceFriCounter s) (PState s)) = Some r'"
    by (rule receive_trace_fri_challenge_outcome[OF assms(2)])
  have old:
    "fmlookup (HashMap t)
       (TraceFriChallenge (PTraceFriCounter s) (PState s)) = Some r"
    using assms(1) out
    by (meson protocol_merkle.hash_extension_lookup)
  show ?thesis
    using out old by auto
qed

lemma receive_composition_fri_challenge_known_outcome:
  assumes "fmlookup (HashMap s)
      (CompositionFriChallenge (PCompositionFriCounter s) (PState s)) = Some r"
    and "Some (r', t) \<in> set_pmf (receive_composition_fri_challenge s)"
  shows
    "r' = r \<and> PState t = PState s \<and>
     PTranscript t = PTranscript s \<and> s \<le> t"
proof -
  have out:
    "s \<le> t \<and>
     PState t = PState s \<and>
     PTranscript t = PTranscript s \<and>
     fmlookup (HashMap t)
       (CompositionFriChallenge (PCompositionFriCounter s) (PState s)) =
        Some r'"
    by (rule receive_composition_fri_challenge_outcome[OF assms(2)])
  have old:
    "fmlookup (HashMap t)
       (CompositionFriChallenge (PCompositionFriCounter s) (PState s)) =
        Some r"
    using assms(1) out
    by (meson protocol_merkle.hash_extension_lookup)
  show ?thesis
    using out old by auto
qed

lemma receive_alpha_challenge_known_outcome:
  assumes "fmlookup (HashMap s)
      (AlphaChallenge (PAlphaCounter s) (PState s)) = Some r"
    and "Some (r', t) \<in> set_pmf (receive_alpha_challenge s)"
  shows
    "r' = r \<and> PState t = PState s \<and>
     PTranscript t = PTranscript s \<and> s \<le> t"
proof -
  have out:
    "s \<le> t \<and>
     PState t = PState s \<and>
     PTranscript t = PTranscript s \<and>
     fmlookup (HashMap t)
       (AlphaChallenge (PAlphaCounter s) (PState s)) = Some r'"
    by (rule receive_alpha_challenge_outcome[OF assms(2)])
  have old:
    "fmlookup (HashMap t)
       (AlphaChallenge (PAlphaCounter s) (PState s)) = Some r"
    using assms(1) out
    by (meson protocol_merkle.hash_extension_lookup)
  show ?thesis
    using out old by auto
qed

lemma receive_query_index_challenge_known_outcome:
  assumes "fmlookup (HashMap s)
      (QueryIndexChallenge (PQueryCounter s) (PState s)) = Some r"
    and "Some (r', t) \<in> set_pmf (receive_query_index_challenge s)"
  shows
    "r' = r \<and> PState t = PState s \<and>
     PTranscript t = PTranscript s \<and> s \<le> t"
proof -
  have out:
    "s \<le> t \<and>
     PState t = PState s \<and>
     PTranscript t = PTranscript s \<and>
     fmlookup (HashMap t)
       (QueryIndexChallenge (PQueryCounter s) (PState s)) = Some r'"
    by (rule receive_query_index_challenge_outcome[OF assms(2)])
  have old:
    "fmlookup (HashMap t)
       (QueryIndexChallenge (PQueryCounter s) (PState s)) = Some r"
    using assms(1) out
    by (meson protocol_merkle.hash_extension_lookup)
  show ?thesis
    using out old by auto
qed

lemma read_no_failure:
  assumes "PTranscript s \<noteq> []"
  shows "None \<notin> set_pmf ((read s))"
  using assms
  unfolding read_def protocol_read_def assert_def
  by (intro no_failure_bindI) simp_all

lemma read_hash_extends:
  assumes "Some (x, t) \<in> set_pmf (read s)"
  shows "s \<le> t"
proof (cases "PTranscript s")
  case Nil
  from assms obtain s0 u where
    get_s: "Some (s0, s0) \<in> set_pmf (get s)"
    and assert_u:
      "Some ((), u) \<in>
        set_pmf ((assert (PTranscript s0 \<noteq> [])) s0)"
    unfolding read_def protocol_read_def
    by (auto elim!: set_pmf_bindE)
  have "s0 = s"
    using get_s by simp
  with Nil assert_u have False
    unfolding assert_def
    using throw_no_Some_set_pmf by force
  then show ?thesis by simp
next
  case (Cons a list)
  then show ?thesis
    using assms
    unfolding read_def protocol_read_def assert_def
      less_eq_hash_ext_def less_eq_fmap_def modify_def
    by (auto elim!: set_pmf_bindE)
qed

lemma receive_trace_fri_challenge_extends:
  assumes "Some (r, t) \<in> set_pmf (receive_trace_fri_challenge s)"
  shows "s \<le> t"
  using receive_trace_fri_challenge_outcome[OF assms] by simp

lemma receive_composition_fri_challenge_extends:
  assumes "Some (r, t) \<in>
    set_pmf (receive_composition_fri_challenge s)"
  shows "s \<le> t"
  using receive_composition_fri_challenge_outcome[OF assms] by simp

lemma receive_alpha_challenge_extends:
  assumes "Some (r, t) \<in> set_pmf (receive_alpha_challenge s)"
  shows "s \<le> t"
  using receive_alpha_challenge_outcome[OF assms] by simp

lemma receive_query_index_challenge_extends:
  assumes "Some (r, t) \<in> set_pmf (receive_query_index_challenge s)"
  shows "s \<le> t"
  using receive_query_index_challenge_outcome[OF assms] by simp

lemma send_outcome:
  assumes "Some ((), t) \<in> set_pmf ((send x) s)"
  shows
    "t = s\<lparr>
      PState := concat (PState s) x,
      PTranscript := x # PTranscript s\<rparr>"
  using protocol_send_outcome[OF assms[unfolded send_def]] .

lemma read_cons_outcome:
  assumes "Some (y, t) \<in>
    set_pmf (read (s\<lparr>PTranscript := x # xs\<rparr>))"
  shows
    "y = x \<and>
     t = s\<lparr>
       PState := concat (PState s) x,
       PTranscript := xs\<rparr>"
  using protocol_read_cons_outcome[OF assms[unfolded read_def]] .

lemma read_nonempty_outcome:
  assumes out: "Some (y, t) \<in> set_pmf (read s)"
    and tr: "PTranscript s = x # xs"
  shows
    "y = x \<and>
     t = s\<lparr>PState := concat (PState s) x, PTranscript := xs\<rparr>"
proof -
  have s_eq: "s\<lparr>PTranscript := x # xs\<rparr> = s"
    using tr by (cases s) simp
  have out': "Some (y, t) \<in>
    set_pmf (read (s\<lparr>PTranscript := x # xs\<rparr>))"
    using out unfolding s_eq .
  show ?thesis
    using read_cons_outcome[OF out'] tr by simp
qed

lemma mfold2_send_outcome:
  assumes "Some ((), t) \<in> set_pmf ((mfold2 send xs) s)"
  shows
    "t = s\<lparr>
      PState := foldl concat (PState s) xs,
      PTranscript := rev xs @ PTranscript s\<rparr>"
  using assms
proof (induction xs arbitrary: s t)
  case Nil
  then show ?case by simp
next
  case (Cons x xs)
  from Cons.prems obtain s1 where
    send_x: "Some ((), s1) \<in> set_pmf ((send x) s)"
    and rest: "Some ((), t) \<in> set_pmf ((mfold2 send xs) s1)"
    by (auto elim!: set_pmf_bindE)
  have s1:
    "s1 = s\<lparr>PState := concat (PState s) x,
      PTranscript := x # PTranscript s\<rparr>"
    using send_outcome[OF send_x] .
  show ?case
    using Cons.IH[OF rest] unfolding s1 by simp
qed

lemma ntimes_read_prefix_outcome:
  assumes "Some (ys, t) \<in>
    set_pmf ((ntimes read (length xs)) (s\<lparr>PTranscript := xs @ rest\<rparr>))"
  shows
    "ys = xs \<and>
     t = s\<lparr>PState := foldl concat (PState s) xs, PTranscript := rest\<rparr>"
  using assms
proof (induction xs arbitrary: s ys t)
  case Nil
  then show ?case by simp
next
  case (Cons x xs)
  have prems':
    "Some (ys, t) \<in>
      set_pmf ((read \<bind> (\<lambda>y. ntimes read (length xs) \<bind> (\<lambda>ys. return (y # ys))))
        (s\<lparr>PTranscript := x # xs @ rest\<rparr>))"
    using Cons.prems by simp
  from prems' obtain y s1 where
    read_x: "Some (y, s1) \<in> set_pmf (read (s\<lparr>PTranscript := x # xs @ rest\<rparr>))"
    and rest1:
      "Some (ys, t) \<in>
        set_pmf ((ntimes read (length xs) \<bind> (\<lambda>ys. return (y # ys))) s1)"
    by (rule set_pmf_bindE) blast
  from rest1 obtain ys' s2 where
    reads: "Some (ys', s2) \<in> set_pmf ((ntimes read (length xs)) s1)"
    and ret: "Some (ys, t) \<in> set_pmf ((return (y # ys')) s2)"
    by (auto elim!: set_pmf_bindE)
  have read_res:
    "y = x \<and> s1 = s\<lparr>PState := concat (PState s) x, PTranscript := xs @ rest\<rparr>"
    using read_cons_outcome[OF read_x] .
  let ?s0 = "s\<lparr>PState := concat (PState s) x\<rparr>"
  have s1: "s1 = ?s0\<lparr>PTranscript := xs @ rest\<rparr>"
    using read_res by simp
  have tail:
    "ys' = xs \<and>
     s2 = ?s0\<lparr>PState := foldl concat (PState ?s0) xs, PTranscript := rest\<rparr>"
    using Cons.IH[OF reads[unfolded s1]] .
  have ys_t: "ys = y # ys' \<and> t = s2"
    using ret by simp
  show ?case
    using read_res tail ys_t by simp
qed

lemma ntimes_read_no_failure:
  assumes "n \<le> length (PTranscript s)"
  shows "None \<notin> set_pmf (((ntimes read n) s))"
  using assms
proof (induction n arbitrary: s)
  case 0
  then show ?case by simp
next
  case (Suc n)
  have nonempty: "PTranscript s \<noteq> []"
    using Suc.prems by (cases "PTranscript s") auto
  have nf_read: "None \<notin> set_pmf ((read s))"
    by (rule read_no_failure[OF nonempty])
  have nf_cont:
    "\<And>x t. Some (x, t) \<in> set_pmf (read s) \<Longrightarrow>
      None \<notin> set_pmf (((ntimes read n \<bind> (\<lambda>xs. return (x # xs))) t))"
  proof -
    fix x t
    assume out: "Some (x, t) \<in> set_pmf (read s)"
    obtain y ys where tr: "PTranscript s = y # ys"
      using nonempty by (cases "PTranscript s") auto
    have t_eq:
      "t = s\<lparr>PState := concat (PState s) y, PTranscript := ys\<rparr>"
      using read_nonempty_outcome[OF out tr] by simp
    have "n \<le> length ys"
      using Suc.prems tr by simp
    then have nf_tail: "None \<notin> set_pmf (((ntimes read n) t))"
      using Suc.IH[of t] unfolding t_eq by simp
    show "None \<notin> set_pmf (((ntimes read n \<bind> (\<lambda>xs. return (x # xs))) t))"
      by (rule no_failure_bindI) (use nf_tail in auto)
  qed
  show ?case
    unfolding ntimes.simps
    by (rule no_failure_bindI) (use nf_read nf_cont in auto)
qed

lemma ntimes_read_hash_extends:
  assumes "Some (xs, t) \<in> set_pmf ((ntimes read n) s)"
  shows "s \<le> t"
  using assms
proof (induction n arbitrary: xs s t)
  case 0
  then show ?case by (simp add: hash_ext_refl)
next
  case (Suc n)
  from Suc.prems obtain x ys u where
    read: "Some (x, u) \<in> set_pmf (read s)"
    and reads: "Some (ys, t) \<in> set_pmf ((ntimes read n) u)"
    by (auto elim!: set_pmf_bindE)
  have "s \<le> u"
    by (rule read_hash_extends[OF read])
  moreover have "u \<le> t"
    by (rule Suc.IH[OF reads])
  ultimately show ?case
    by (rule hash_ext_trans)
qed

lemma check_authentication_path_no_failure:
  "None \<notin> set_pmf (((check_authentication_path len i v path) s))"
  unfolding check_authentication_path_def protocol_check_authentication_path_def
proof (induction path arbitrary: len i v s)
  case Nil
  then show ?case
    by (simp add: protocol_hash_no_failure)
next
  case (Cons a path)
  show ?case
  proof (cases "i < len div 2")
    case True
    then show ?thesis
      by (simp add: no_failure_bindI protocol_hash_no_failure Cons.IH)
  next
    case False
    then show ?thesis
      by (simp add: no_failure_bindI protocol_hash_no_failure Cons.IH)
  qed
qed

lemma check_authentication_path_hash_extends:
  assumes outcome:
    "Some (h, t) \<in>
      set_pmf ((check_authentication_path len i v path) s)"
  shows "s \<le> t"
  using outcome
  unfolding check_authentication_path_def protocol_check_authentication_path_def
proof (induction path arbitrary: len i v s h t)
  case Nil
  then have hash_step:
    "Some (h, t) \<in> set_pmf ((hash (MerkleLeaf v)) s)"
    by simp
  show ?case
    by (rule hash_outcome(1)[OF hash_step])
next
  case (Cons a path)
  show ?case
  proof (cases "i < len div 2")
    case True
    from Cons.prems obtain x u where
      rec:
        "Some (x, u) \<in>
          set_pmf ((protocol_merkle.check_authentication_path
              (len div 2) i (MerkleLeaf v) path) s)"
    and hash:
        "Some (h, t) \<in> set_pmf ((hash (MerkleNode x a)) u)"
      using True by (auto elim!: set_pmf_bindE)
    have "s \<le> u"
      by (rule Cons.IH[OF rec])
    moreover have "u \<le> t"
      using hash_outcome(1)[OF hash] .
    ultimately show ?thesis
      by (rule hash_ext_trans)
  next
    case False
    from Cons.prems obtain x u where
      rec:
        "Some (x, u) \<in>
          set_pmf ((protocol_merkle.check_authentication_path
              (len div 2) (i - len div 2) (MerkleLeaf v) path) s)"
    and hash:
        "Some (h, t) \<in> set_pmf ((hash (MerkleNode a x)) u)"
      using False by (auto elim!: set_pmf_bindE)
    have "s \<le> u"
      by (rule Cons.IH[OF rec])
    moreover have "u \<le> t"
      using hash_outcome(1)[OF hash] .
    ultimately show ?thesis
      by (rule hash_ext_trans)
  qed
qed

lemma check_authentication_path_preserves_channel:
  assumes "Some (h, t) \<in>
    set_pmf ((check_authentication_path len i v path) s)"
  shows "PState t = PState s"
    and "PTranscript t = PTranscript s"
    and "PTraceFriCounter t = PTraceFriCounter s"
    and "PCompositionFriCounter t = PCompositionFriCounter s"
    and "PAlphaCounter t = PAlphaCounter s"
    and "PQueryCounter t = PQueryCounter s"
proof -
  have both:
    "PState t = PState s \<and>
     PTranscript t = PTranscript s \<and>
     PTraceFriCounter t = PTraceFriCounter s \<and>
     PCompositionFriCounter t = PCompositionFriCounter s \<and>
     PAlphaCounter t = PAlphaCounter s \<and>
     PQueryCounter t = PQueryCounter s"
    if outcome:
      "Some (h, t) \<in>
        set_pmf ((check_authentication_path len i v path) s)"
    for len i v s h t
    using outcome
    unfolding check_authentication_path_def protocol_check_authentication_path_def
  proof (induction path arbitrary: len i v s h t)
    case Nil
    have hash_step:
      "Some (h, t) \<in> set_pmf ((hash (MerkleLeaf v)) s)"
      using Nil.prems by simp
    show ?case
      using hash_channel_preserves(1)[OF hash_step]
        hash_channel_preserves(2)[OF hash_step]
        hash_channel_preserves(3)[OF hash_step]
        hash_channel_preserves(4)[OF hash_step]
        hash_channel_preserves(5)[OF hash_step]
        hash_channel_preserves(6)[OF hash_step]
      by simp
  next
    case (Cons a path)
    show ?case
    proof (cases "i < len div 2")
      case True
      from Cons.prems obtain x u where
        rec:
          "Some (x, u) \<in>
            set_pmf ((protocol_merkle.check_authentication_path
                (len div 2) i (MerkleLeaf v) path) s)"
      and hash:
          "Some (h, t) \<in> set_pmf ((hash (MerkleNode x a)) u)"
        using True by (auto elim!: set_pmf_bindE)
      have rec_pres:
        "PState u = PState s \<and>
         PTranscript u = PTranscript s \<and>
         PTraceFriCounter u = PTraceFriCounter s \<and>
         PCompositionFriCounter u = PCompositionFriCounter s \<and>
         PAlphaCounter u = PAlphaCounter s \<and>
         PQueryCounter u = PQueryCounter s"
        using Cons.IH[OF rec] .
      have hash_pres:
        "PState t = PState u \<and>
         PTranscript t = PTranscript u \<and>
         PTraceFriCounter t = PTraceFriCounter u \<and>
         PCompositionFriCounter t = PCompositionFriCounter u \<and>
         PAlphaCounter t = PAlphaCounter u \<and>
         PQueryCounter t = PQueryCounter u"
        using hash_channel_preserves(1)[OF hash]
          hash_channel_preserves(2)[OF hash]
          hash_channel_preserves(3)[OF hash]
          hash_channel_preserves(4)[OF hash]
          hash_channel_preserves(5)[OF hash]
          hash_channel_preserves(6)[OF hash] by simp
      show ?thesis
        using rec_pres hash_pres by simp
    next
      case False
      from Cons.prems obtain x u where
        rec:
          "Some (x, u) \<in>
            set_pmf ((protocol_merkle.check_authentication_path
                (len div 2) (i - len div 2) (MerkleLeaf v) path) s)"
      and hash:
          "Some (h, t) \<in> set_pmf ((hash (MerkleNode a x)) u)"
        using False by (auto elim!: set_pmf_bindE)
      have rec_pres:
        "PState u = PState s \<and>
         PTranscript u = PTranscript s \<and>
         PTraceFriCounter u = PTraceFriCounter s \<and>
         PCompositionFriCounter u = PCompositionFriCounter s \<and>
         PAlphaCounter u = PAlphaCounter s \<and>
         PQueryCounter u = PQueryCounter s"
        using Cons.IH[OF rec] .
      have hash_pres:
        "PState t = PState u \<and>
         PTranscript t = PTranscript u \<and>
         PTraceFriCounter t = PTraceFriCounter u \<and>
         PCompositionFriCounter t = PCompositionFriCounter u \<and>
         PAlphaCounter t = PAlphaCounter u \<and>
         PQueryCounter t = PQueryCounter u"
        using hash_channel_preserves(1)[OF hash]
          hash_channel_preserves(2)[OF hash]
          hash_channel_preserves(3)[OF hash]
          hash_channel_preserves(4)[OF hash]
          hash_channel_preserves(5)[OF hash]
          hash_channel_preserves(6)[OF hash] by simp
      show ?thesis
        using rec_pres hash_pres by simp
    qed
  qed
  show "PState t = PState s"
    using both[OF assms] by simp
  show "PTranscript t = PTranscript s"
    using both[OF assms] by simp
  show "PTraceFriCounter t = PTraceFriCounter s"
    using both[OF assms] by simp
  show "PCompositionFriCounter t = PCompositionFriCounter s"
    using both[OF assms] by simp
  show "PAlphaCounter t = PAlphaCounter s"
    using both[OF assms] by simp
  show "PQueryCounter t = PQueryCounter s"
    using both[OF assms] by simp
qed

lemma honest_query_decommitment_no_failure:
  assumes created: "created_tree xs tree s0"
    and len_pow: "length xs = 2 ^ n"
    and idx: "i < length xs"
    and leaf: "v = xs ! i"
    and ext: "s0 \<le> s"
    and path_len: "length (get_authentication_path (length xs) i tree) = floor_log (length xs)"
    and root: "fr = value tree"
  shows
    "None \<notin> set_pmf (((do {
        qh \<leftarrow> read;
        qh_path \<leftarrow> ntimes read (floor_log (length xs));
        ap \<leftarrow> check_authentication_path (length xs) i qh qh_path;
        assert (ap = fr);
        return qh
      }) (s\<lparr>PTranscript := v # get_authentication_path (length xs) i tree @ rest\<rparr>)))"
proof -
  let ?path = "get_authentication_path (length xs) i tree"
  let ?s = "s\<lparr>PTranscript := v # ?path @ rest\<rparr>"
  let ?prefix =
    "do {
      qh \<leftarrow> read;
      qh_path \<leftarrow> ntimes read (floor_log (length xs));
      ap \<leftarrow> check_authentication_path (length xs) i qh qh_path;
      return (qh, qh_path, ap)
    }"
  have nf_read: "None \<notin> set_pmf ((read ?s))"
    by (rule read_no_failure) simp
  have nf_after_read:
    "\<And>qh s1. Some (qh, s1) \<in> set_pmf (read ?s) \<Longrightarrow>
      None \<notin> set_pmf (((ntimes read (floor_log (length xs)) \<bind>
            (\<lambda>qh_path. check_authentication_path (length xs) i qh qh_path \<bind>
              (\<lambda>ap. return (qh, qh_path, ap)))) s1))"
  proof -
    fix qh s1
    assume read_qh: "Some (qh, s1) \<in> set_pmf (read ?s)"
    have read_qh_res:
      "s1 = s\<lparr>PState := concat (PState s) v, PTranscript := ?path @ rest\<rparr>"
      using read_cons_outcome[OF read_qh] by simp
    have enough_path: "floor_log (length xs) \<le> length (PTranscript s1)"
      using path_len unfolding read_qh_res by simp
    have nf_reads:
      "None \<notin> set_pmf (((ntimes read (floor_log (length xs))) s1))"
      by (rule ntimes_read_no_failure[OF enough_path])
    have nf_after_reads:
      "\<And>qh_path s2. Some (qh_path, s2) \<in>
        set_pmf ((ntimes read (floor_log (length xs))) s1) \<Longrightarrow>
        None \<notin> set_pmf (((check_authentication_path (length xs) i qh qh_path \<bind>
              (\<lambda>ap. return (qh, qh_path, ap))) s2))"
    proof -
      fix qh_path s2
      assume "Some (qh_path, s2) \<in>
        set_pmf ((ntimes read (floor_log (length xs))) s1)"
      have nf_check:
        "None \<notin> set_pmf (((check_authentication_path (length xs) i qh qh_path) s2))"
        by (rule check_authentication_path_no_failure)
      show "None \<notin> set_pmf (((check_authentication_path (length xs) i qh qh_path \<bind>
            (\<lambda>ap. return (qh, qh_path, ap))) s2))"
        by (rule no_failure_bindI) (use nf_check in auto)
    qed
    show "None \<notin> set_pmf (((ntimes read (floor_log (length xs)) \<bind>
          (\<lambda>qh_path. check_authentication_path (length xs) i qh qh_path \<bind>
            (\<lambda>ap. return (qh, qh_path, ap)))) s1))"
      by (rule no_failure_bindI) (use nf_reads nf_after_reads in auto)
  qed
  have prefix_nf:
    "None \<notin> set_pmf ((?prefix ?s))"
    by (rule no_failure_bindI) (use nf_read nf_after_read in auto)
  have prefix_out:
    "\<And>res t. Some (res, t) \<in> set_pmf (?prefix ?s) \<Longrightarrow>
      case res of (qh, qh_path, ap) \<Rightarrow> ap = fr"
  proof -
    fix res t
    assume out: "Some (res, t) \<in> set_pmf (?prefix ?s)"
    obtain qh qh_path ap where res_eq: "res = (qh, qh_path, ap)"
      by (cases res) auto
    from out[unfolded res_eq] obtain s1 s2 where
      read_qh: "Some (qh, s1) \<in> set_pmf (read ?s)"
      and reads:
        "Some (qh_path, s2) \<in>
          set_pmf ((ntimes read (floor_log (length xs))) s1)"
      and check:
        "Some (ap, t) \<in>
          set_pmf ((check_authentication_path (length xs) i qh qh_path) s2)"
      by (auto elim!: set_pmf_bindE)
    have qh_eq: "qh = v"
      using read_cons_outcome[OF read_qh] by simp
    have s1_eq:
      "s1 = s\<lparr>PState := concat (PState s) v, PTranscript := ?path @ rest\<rparr>"
      using read_cons_outcome[OF read_qh] by simp
    have reads_out:
      "qh_path = ?path"
      using ntimes_read_prefix_outcome[OF reads[unfolded path_len[symmetric] s1_eq]]
      by simp
    have s_start: "s \<le> ?s"
      unfolding less_eq_hash_ext_def less_eq_fmap_def by simp
    have start_s1: "?s \<le> s1"
      by (rule read_hash_extends[OF read_qh])
    have s1_s2: "s1 \<le> s2"
      by (rule ntimes_read_hash_extends[OF reads])
    have s0_s2: "s0 \<le> s2"
      using ext s_start start_s1 s1_s2 by (meson hash_ext_trans)
    have "ap = value tree"
      using check_created_tree_outcome
        [OF created len_pow idx leaf s0_s2 check[unfolded qh_eq reads_out]]
      by simp
    then show "case res of (qh, qh_path, ap) \<Rightarrow> ap = fr"
      unfolding res_eq root by simp
  qed
  have full:
    "do {
      qh \<leftarrow> read;
      qh_path \<leftarrow> ntimes read (floor_log (length xs));
      ap \<leftarrow> check_authentication_path (length xs) i qh qh_path;
      assert (ap = fr);
      return qh
    } =
    (?prefix \<bind> (\<lambda>(qh, qh_path, ap). assert (ap = fr) \<bind> (\<lambda>_. return qh)))"
    by (simp add: sm_bind_assoc split: prod.splits)
  show ?thesis
    unfolding full
  proof (rule no_failure_bindI[where m="?prefix" and s="?s", OF prefix_nf])
    fix res t
    assume out: "Some (res, t) \<in> set_pmf (?prefix ?s)"
    obtain qh qh_path ap where res_eq: "res = (qh, qh_path, ap)"
      by (cases res) auto
    have ap_eq: "ap = fr"
      using prefix_out[OF out] unfolding res_eq by simp
    show "None \<notin> set_pmf ((((case res of (qh, qh_path, ap) \<Rightarrow>
          assert (ap = fr) \<bind> (\<lambda>_. return qh))) t))"
      unfolding res_eq ap_eq assert_def by simp
  qed
qed

end

end
