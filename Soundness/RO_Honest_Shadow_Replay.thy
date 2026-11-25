(*  Title:      RO_Honest_Shadow_Replay.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory RO_Honest_Shadow_Replay
imports "Stark.RO_Honest_Trace_Reconstruction"
begin

text \<open>Native completion of the honest execution contracts needed by the restored absorbing-RO application. Existing canonical declarations are reused.\<close>

setup \<open>Sign.root_path #> Sign.add_path "RO_Honest_Replay_Primitives"\<close>

lemma shadow_absorb_known_wp:
  assumes chain: "ro_absorb_lookup_chain s cursor xs final"
  shows "wp (shadow_absorb xs cursor) Q s = Q (Some (final,s))"
  using chain
proof (induction xs arbitrary: cursor)
  case Nil
  then show ?case by (simp add: wp_return)
next
  case (Cons x xs)
  then obtain nxt where key:
    "fmlookup (HashMap s) (TranscriptAbsorb cursor x) = Some nxt"
    and tail: "ro_absorb_lookup_chain s nxt xs final" by auto
  show ?case
    by (simp add: wp_bind hash_known_wp[OF key] Cons.IH[OF tail])
qed

lemma shadow_absorb_known_extension_wp:
  assumes chain: "ro_absorb_lookup_chain sent cursor xs final" and ext: "sent \<le> s"
  shows "wp (shadow_absorb xs cursor) Q s = Q (Some (final,s))"
  by (rule shadow_absorb_known_wp[OF ro_absorb_lookup_chain_mono[OF chain ext]])

lemma recorded_absorption_has_frozen_function:
  fixes s :: "('f::zero, 'a) protocol_channel_scheme"
  assumes chain: "ro_absorb_lookup_chain s cursor xs final"
  shows "foldl (\<lambda>st x. case fmlookup (HashMap s) (TranscriptAbsorb st x)
      of None \<Rightarrow> 0 | Some y \<Rightarrow> y) cursor xs = final"
  using chain by (induction xs arbitrary: cursor) auto

definition shadow_alpha
  :: "nat \<Rightarrow> 'f::finite \<Rightarrow> ('f \<times> 'f, 'f protocol_channel) state_monad"
where
  "shadow_alpha i cursor =
    (hash (AlphaChallenge i cursor) \<bind> (\<lambda>a.
      hash (TranscriptAbsorb cursor a) \<bind> (\<lambda>final.
        return (a, final))))"

context soundness
begin
lemma shadow_alpha_controlled:
  "controlled_ro_program 2 (shadow_alpha i cursor)"
  unfolding shadow_alpha_def numeral_2_eq_2 by auto

lemma shadow_alpha_preserves_fields:
  "protocol_fields_preserving (shadow_alpha i cursor)"
  by (rule controlled_ro_program_preserves_protocol_fields[OF shadow_alpha_controlled])

end

lemma shadow_alpha_known_wp:
  assumes challenge: "fmlookup (HashMap s) (AlphaChallenge i cursor) = Some a"
    and absorption: "fmlookup (HashMap s) (TranscriptAbsorb cursor a) = Some final"
  shows "wp (shadow_alpha i cursor) Q s = Q (Some ((a,final),s))"
  unfolding shadow_alpha_def
  by (simp add: wp_bind wp_return hash_known_wp[OF challenge] hash_known_wp[OF absorption])

context soundness
begin
lemma shadow_alpha_replays_actual_round:
  assumes received: "Some (a,t) \<in> set_pmf (receive_alpha_challenge s)"
    and recorded: "Some ((),u) \<in> set_pmf ((ro_record_staged_message a) t)"
    and extension: "u \<le> v"
  shows "wp (shadow_alpha (PAlphaCounter s) (PState s)) Q v =
    Q (Some ((a,PState u),v))"
proof -
  have r: "t \<le> u"
    and absorb: "fmlookup (HashMap u) (TranscriptAbsorb (PState t) a) = Some (PState u)"
    using ro_record_staged_message_absorb_lookup_state[OF recorded] by auto
  have cursor: "PState t = PState s"
    and key: "fmlookup (HashMap t) (AlphaChallenge (PAlphaCounter s) (PState s)) = Some a"
    using receive_alpha_challenge_outcome[OF received] by auto
  have challenge_u: "fmlookup (HashMap u) (AlphaChallenge (PAlphaCounter s) (PState s)) = Some a"
    by (rule hash_extension_lookup[OF key r])
  have challenge_v: "fmlookup (HashMap v) (AlphaChallenge (PAlphaCounter s) (PState s)) = Some a"
    by (rule hash_extension_lookup[OF challenge_u extension])
  have absorb_v: "fmlookup (HashMap v) (TranscriptAbsorb (PState s) a) = Some (PState u)"
    using hash_extension_lookup[OF absorb extension] cursor by simp
  show ?thesis by (rule shadow_alpha_known_wp[OF challenge_v absorb_v])
qed

lemma replayable_ro_return:
  "replayable_ro (return x)"
  unfolding replayable_ro_def by (simp add: wp_return)

lemma replayable_ro_hash:
  "replayable_ro (hash key)"
  unfolding replayable_ro_def
  by (meson hash_known_wp protocol_merkle.hash_outcome(2) hash_extension_lookup)

lemma replayable_ro_bind:
  assumes replay_m: "replayable_ro m"
    and replay_k: "\<And>x. replayable_ro (k x)"
    and extends_k: "\<And>x. hash_extension_preserving (k x)"
  shows "replayable_ro (m \<bind> k)"
proof (unfold replayable_ro_def, intro allI impI)
  fix s x t u Q
  assume out: "Some (x,t) \<in> set_pmf ((m \<bind> k) s)"
    and ext: "t \<le> u"
  obtain y v where first: "Some (y,v) \<in> set_pmf (m s)"
    and last: "Some (x,t) \<in> set_pmf ((k y) v)"
    using out by (auto elim!: set_pmf_bindE)
  have vt: "v \<le> t" using extends_k[of y] last
    unfolding hash_extension_preserving_def by blast
  have vu: "v \<le> u" by (rule hash_ext_trans[OF vt ext])
  have first_wp: "wp m F u = F (Some (y,u))" for F
    using replay_m first vu unfolding replayable_ro_def by blast
  have last_wp: "wp (k y) Q u = Q (Some (x,u))"
    using replay_k[of y] last ext unfolding replayable_ro_def by blast
  show "wp (m \<bind> k) Q u = Q (Some (x,u))"
    by (simp add: wp_bind first_wp last_wp)
qed

lemma hash_extension_preserving_hash:
  "hash_extension_preserving (hash key :: ('f, 'f protocol_channel) state_monad)"
  unfolding hash_extension_preserving_def
  by (auto dest: protocol_merkle.hash_outcome(1))

lemma hash_extension_preserving_raw_create:
  "hash_extension_preserving (protocol_merkle.create xs)"
  unfolding hash_extension_preserving_def
  by (auto dest: protocol_merkle.create_outcome)

lemma replayable_ro_create:
  fixes xs :: "'f protocol_hash_input list"
  shows "replayable_ro (protocol_merkle.create xs)"
proof (induction xs rule: protocol_merkle.create.induct)
  case 1
  show ?case by (simp add: replayable_ro_return)
next
  case (2 x)
  show ?case
    apply simp
    apply (rule replayable_ro_bind)
      apply (rule replayable_ro_hash)
     apply (rule replayable_ro_return)
    apply (rule hash_extension_preserving_return)
    done
next
  case (3 v vb vc)
  show ?case
    apply (subst protocol_merkle.create.simps(3))
    unfolding Let_def
    using 3
    by (auto intro!: replayable_ro_bind replayable_ro_hash replayable_ro_return
      hash_extension_preserving_bind hash_extension_preserving_hash
      hash_extension_preserving_return hash_extension_preserving_raw_create)
qed

lemma replayable_ro_protocol_create:
  fixes xs :: "'f list"
  shows "replayable_ro (protocol_create xs)"
  unfolding protocol_create_def by (rule replayable_ro_create)

lemma controlled_ro_create:
  "controlled_ro_program (2 * length xs - 1) (protocol_merkle.create xs)"
proof (induction xs rule: protocol_merkle.create.induct)
  case 1
  show ?case by auto
next
  case (2 x)
  show ?case by auto
next
  case (3 x y zs)
  let ?xs = "x # y # zs"
  let ?i = "length ?xs div 2"
  have lpos: "0 < length (take ?i ?xs)" and rpos: "0 < length (drop ?i ?xs)" by auto
  have budget:
    "(2 * length (take ?i ?xs) - 1) +
      ((2 * length (drop ?i ?xs) - 1) + 1) = 2 * length ?xs - 1"
    using lpos rpos by simp
  have control:
    "controlled_ro_program ((2 * length (take ?i ?xs) - 1) +
      ((2 * length (drop ?i ?xs) - 1) + 1))
      (protocol_merkle.create (take ?i ?xs) \<bind> (\<lambda>l.
       protocol_merkle.create (drop ?i ?xs) \<bind> (\<lambda>r.
       hash (MerkleNode (value l) (value r)) \<bind> (\<lambda>h.
       return (Node l h r)))))"
    by (intro controlled_ro_program.Bind allI 3)
      (auto simp: numeral_2_eq_2)
  show ?case using control budget by (simp add: Let_def)
qed

lemma controlled_ro_protocol_create:
  "controlled_ro_program (2 * length xs - 1) (protocol_create xs)"
  unfolding protocol_create_def using controlled_ro_create[of "map MerkleLeaf xs"] by simp

lemma hash_only_ro_bind:
  fixes m :: "('a, 'f protocol_channel) state_monad"
    and k :: "'a \<Rightarrow> ('b, 'f protocol_channel) state_monad"
  assumes m: "hash_only_ro q m"
    and k: "\<And>x. hash_only_ro r (k x)"
  shows "hash_only_ro (q+r) (m \<bind> k)"
  using m k
proof (induction arbitrary: r k rule: hash_only_ro.induct)
  case (Pure x)
  then show ?case by simp
next
  case (Ask q f x)
  show ?case
    using Ask.IH[OF Ask.prems]
    by (simp add: sm_bind_assoc hash_only_ro.Ask)
next
  case (Bound q m b)
  show ?case
    by (rule hash_only_ro.Bound[OF Bound.IH[OF Bound.prems]])
      (use Bound.hyps(2) in simp)
qed

lemma hash_only_ro_create:
  "hash_only_ro (2 * length xs - 1) (protocol_merkle.create xs)"
proof (induction xs rule: protocol_merkle.create.induct)
  case 1
  show ?case by auto
next
  case (2 x)
  show ?case by auto
next
  case (3 x y zs)
  let ?xs = "x # y # zs"
  let ?i = "length ?xs div 2"
  have lpos: "0 < length (take ?i ?xs)" and rpos: "0 < length (drop ?i ?xs)" by auto
  have budget:
    "(2 * length (take ?i ?xs) - 1) +
      ((2 * length (drop ?i ?xs) - 1) + 1) = 2 * length ?xs - 1"
    using lpos rpos by simp
  have control:
    "hash_only_ro ((2 * length (take ?i ?xs) - 1) +
      ((2 * length (drop ?i ?xs) - 1) + 1))
      (protocol_merkle.create (take ?i ?xs) \<bind> (\<lambda>l.
       protocol_merkle.create (drop ?i ?xs) \<bind> (\<lambda>r.
       hash (MerkleNode (value l) (value r)) \<bind> (\<lambda>h.
       return (Node l h r)))))"
    by (intro hash_only_ro_bind 3)
      (auto simp: numeral_2_eq_2)
  show ?case using control budget by (simp add: Let_def)
qed

lemma hash_only_ro_protocol_create:
  "hash_only_ro (2 * length xs - 1) (protocol_create xs)"
  unfolding protocol_create_def using hash_only_ro_create[of "map MerkleLeaf xs"] by simp

lemma hash_only_ro_map:
  assumes "hash_only_ro q m"
  shows "hash_only_ro q (m \<bind> (\<lambda>x. return (f x)))"
proof -
  have "hash_only_ro (q+0) (m \<bind> (\<lambda>x. return (f x)))"
    by (rule hash_only_ro_bind[OF assms]) (rule hash_only_ro.Pure)
  then show ?thesis by simp
qed

lemma hash_only_ro_shadow_alpha:
  "hash_only_ro 2 (shadow_alpha i cursor)"
  unfolding shadow_alpha_def numeral_2_eq_2
  by (intro hash_only_ro.Ask hash_only_ro.Pure)

end

setup \<open>Sign.root_path #> Sign.add_path "RO_Honest_Trace_Reconstruction"\<close>

context soundness
begin
primrec shadow_alphas
  :: "nat \<Rightarrow> nat \<Rightarrow> 'f \<Rightarrow> ('f list \<times> 'f, 'f protocol_channel) state_monad"
where
  "shadow_alphas i 0 cursor = return ([],cursor)"
| "shadow_alphas i (Suc n) cursor =
    (shadow_alpha i cursor \<bind> (\<lambda>(a,c).
      shadow_alphas (Suc i) n c \<bind> (\<lambda>(as,final).
        return (a#as,final))))"

lemma shadow_alphas_hash_only:
  "hash_only_ro (2*n) (shadow_alphas i n cursor)"
proof (induction n arbitrary: i cursor)
  case 0
  show ?case by auto
next
  case (Suc n)
  have "hash_only_ro (2+2*n) (shadow_alphas i (Suc n) cursor)"
    unfolding shadow_alphas.simps
    apply (rule hash_only_ro_bind[OF hash_only_ro_shadow_alpha])
    apply (clarsimp split: prod.splits)
    by (auto simp: case_prod_unfold intro: hash_only_ro_map Suc.IH)
  then show ?case by simp
qed

lemma shadow_alphas_replay:
  assumes out: "Some (as,t) \<in> set_pmf ((ro_staged_alpha_program n) s)"
    and ext: "t \<le> u"
  shows "wp (shadow_alphas (PAlphaCounter s) n (PState s)) Q u =
    Q (Some ((as,PState t),u))"
  using out ext
proof (induction n arbitrary: s as t u Q)
  case 0
  then show ?case by (simp add: wp_return)
next
  case (Suc n)
  obtain a s1 s2 rest where
    recv: "Some (a,s1) \<in> set_pmf (receive_alpha_challenge s)"
    and rec: "Some ((),s2) \<in> set_pmf ((ro_record_staged_message a) s1)"
    and tail: "Some (rest,t) \<in> set_pmf ((ro_staged_alpha_program n) s2)"
    and as: "as=a#rest"
    using Suc.prems(1) by (auto elim!: set_pmf_bindE)
  have s2t: "s2 \<le> t"
    using ro_staged_alpha_program_absorb_lookup_chain[OF tail] by simp
  have s2u: "s2 \<le> u" by (rule hash_ext_trans[OF s2t Suc.prems(2)])
  have ctr: "PAlphaCounter s2 = Suc (PAlphaCounter s)"
    using receive_alpha_challenge_counter_outcome[OF recv]
      ro_record_staged_message_counter_preserves[OF rec] by simp
  have first: "wp (shadow_alpha (PAlphaCounter s) (PState s)) F u =
      F (Some ((a,PState s2),u))" for F
    by (rule shadow_alpha_replays_actual_round[OF recv rec s2u])
  have tail_wp: "wp (shadow_alphas (Suc (PAlphaCounter s)) n (PState s2)) F u =
      F (Some ((rest,PState t),u))" for F
    using Suc.IH[OF tail Suc.prems(2), of F] ctr by simp
  show ?case by (simp add: wp_bind wp_return first tail_wp as)
qed

lemma hash_only_ro_replayable:
  assumes "hash_only_ro q m"
  shows "replayable_ro m"
  using assms
  by (induction rule: hash_only_ro.induct)
    (auto intro!: replayable_ro_return replayable_ro_bind replayable_ro_hash
      intro: hash_only_ro_extends)

lemma hash_only_ro_no_failure:
  assumes "hash_only_ro q m"
  shows "None \<notin> set_pmf (m s)"
  using assms
proof (induction arbitrary: s rule: hash_only_ro.induct)
  case (Pure x)
  show ?case by simp
next
  case (Ask q k x)
  show ?case by (rule no_failure_bindI[OF protocol_hash_no_failure]) (rule Ask.IH)
next
  case (Bound q m r)
  show ?case by (rule Bound.IH)
qed

primrec shadow_trace
  :: "'f staged_adversary \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'f list \<Rightarrow> 'f \<Rightarrow>
     ('f list \<times> 'f list \<times> 'f, 'f protocol_channel) state_monad"
where
  "shadow_trace A i 0 bs cursor = return ([],bs,cursor)"
| "shadow_trace A i (Suc n) bs cursor =
    (trace_fri_root_stage A i bs \<bind> (\<lambda>r.
     hash (TranscriptAbsorb cursor r) \<bind> (\<lambda>c.
     hash (TraceFriChallenge i c) \<bind> (\<lambda>b.
     shadow_trace A (Suc i) n (bs@[b]) c \<bind> (\<lambda>(rs,bs',final).
     return (r#rs,bs',final))))))"

lemma shadow_trace_hash_only:
  assumes roots: "\<And>j bs. hash_only_ro q (trace_fri_root_stage A j bs)"
  shows "hash_only_ro ((q+2)*n) (shadow_trace A i n bs cursor)"
proof (induction n arbitrary: i bs cursor)
  case 0
  show ?case by auto
next
  case (Suc n)
  have step: "hash_only_ro (q + Suc (Suc ((q+2)*n)))
      (shadow_trace A i (Suc n) bs cursor)"
    unfolding shadow_trace.simps
    apply (rule hash_only_ro_bind[OF roots])
    apply (intro hash_only_ro.Ask)
    apply (simp only: case_prod_unfold)
    apply (rule hash_only_ro_map)
    using Suc.IH by (simp add: algebra_simps)
  show ?case using step by (simp add: algebra_simps)
qed

lemma shadow_trace_replay:
  assumes roots: "\<And>j bs. hash_only_ro q (trace_fri_root_stage A j bs)"
    and out: "Some ((rs,bs'),t) \<in> set_pmf ((ro_staged_trace_fri_program A i n bs) s)"
    and ctr: "PTraceFriCounter s=i"
    and ext: "t \<le> u"
  shows "wp (shadow_trace A i n bs (PState s)) Q u =
    Q (Some ((rs,bs',PState t),u))"
  using out ctr ext
proof (induction n arbitrary: i bs s rs bs' t u Q)
  case 0
  then show ?case by (simp add: wp_return)
next
  case (Suc n)
  obtain r s1 s2 b s3 tail where
    rout: "Some (r,s1) \<in> set_pmf ((trace_fri_root_stage A i bs) s)"
    and rec: "Some ((),s2) \<in> set_pmf ((ro_record_staged_message r) s1)"
    and recv: "Some (b,s3) \<in> set_pmf (receive_trace_fri_challenge s2)"
    and tout: "Some ((tail,bs'),t) \<in> set_pmf
      ((ro_staged_trace_fri_program A (Suc i) n (bs@[b])) s3)"
    and rs: "rs=r#tail"
    using Suc.prems(1) by (auto elim!: set_pmf_bindE split: prod.splits)
  note root_fields = hash_only_ro_fields[OF roots rout]
  note rec_props = ro_record_staged_message_absorb_lookup_state[OF rec]
  note rec_fields = ro_record_staged_message_counter_preserves[OF rec]
  note recv_props = receive_trace_fri_challenge_outcome[OF recv]
  note recv_fields = receive_trace_fri_challenge_counter_outcome[OF recv]
  have s3t: "s3 \<le> t" using trace_prefix_properties[OF roots tout] by simp
  have s3u: "s3 \<le> u" by (rule hash_ext_trans[OF s3t Suc.prems(3)])
  have s2u: "s2 \<le> u" using recv_props s3u by (meson hash_ext_trans)
  have s1u: "s1 \<le> u" using rec_props s2u by (meson hash_ext_trans)
  have root_wp: "wp (trace_fri_root_stage A i bs) F u = F (Some (r,u))" for F
    using hash_only_ro_replayable[OF roots] rout s1u
    unfolding replayable_ro_def by blast
  have absorb: "fmlookup (HashMap u) (TranscriptAbsorb (PState s) r) = Some (PState s2)"
    using hash_extension_lookup[OF conjunct1[OF rec_props] s2u] root_fields by simp
  have challenge: "fmlookup (HashMap u) (TraceFriChallenge i (PState s2)) = Some b"
    using hash_extension_lookup[OF conjunct2[OF conjunct2[OF conjunct2[OF recv_props]]] s3u]
      root_fields rec_fields Suc.prems(2) by simp
  have next_ctr: "PTraceFriCounter s3=Suc i"
    using root_fields rec_fields recv_fields Suc.prems(2) by simp
  have next_cursor: "PState s3=PState s2" using recv_props by simp
  have rest_wp:
    "wp (shadow_trace A (Suc i) n (bs@[b]) (PState s2)) F u =
       F (Some ((tail,bs',PState t),u))" for F
    using Suc.IH[OF tout next_ctr Suc.prems(3), of F] next_cursor by simp
  show ?case
    by (simp add: wp_bind wp_return root_wp hash_known_wp[OF absorb]
      hash_known_wp[OF challenge] rest_wp rs)
qed

end

end
