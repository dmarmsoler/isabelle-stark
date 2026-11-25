(*  Title:      RO_Honest_Replay_Primitives.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory RO_Honest_Replay_Primitives
  imports
  "Stark.Controlled_RO"
begin

primrec shadow_absorb
  :: "'f::finite list \<Rightarrow> 'f \<Rightarrow> ('f, 'f protocol_channel) state_monad"
where
  "shadow_absorb [] cursor = return cursor"
| "shadow_absorb (x#xs) cursor =
    (hash (TranscriptAbsorb cursor x) \<bind> shadow_absorb xs)"

context soundness
begin

lemma shadow_absorb_controlled:
  "controlled_ro_program (length xs) (shadow_absorb xs cursor)"
  by (induction xs arbitrary: cursor) auto

lemma shadow_absorb_preserves_fields:
  "protocol_fields_preserving (shadow_absorb xs cursor)"
  by (rule controlled_ro_program_preserves_protocol_fields[OF shadow_absorb_controlled])

end

lemma hash_known_wp:
  assumes known: "fmlookup (HashMap s) key = Some y"
  shows "wp (hash key) Q s = Q (Some (y,s))"
proof -
  have update: "fmupd key y (HashMap s) = HashMap s"
    by (rule fmap_ext) (auto simp: known)
  show ?thesis using known update
    by (simp add: wp_hash hash_dist_def option_default_dist_def)
qed

definition replayable_ro
  :: "('a, 'f::finite protocol_channel) state_monad \<Rightarrow> bool"
where
  "replayable_ro m \<longleftrightarrow> (\<forall>s x t u Q.
    Some (x,t) \<in> set_pmf (m s) \<longrightarrow> t \<le> u \<longrightarrow>
    wp m Q u = Q (Some (x,u)))"

context soundness
begin

inductive hash_only_ro
  :: "nat \<Rightarrow> ('a, 'f protocol_channel) state_monad \<Rightarrow> bool"
where
  Pure: "hash_only_ro 0 (return x)"
| Ask: "(\<And>y. hash_only_ro q (k y)) \<Longrightarrow>
    hash_only_ro (Suc q) (hash x \<bind> k)"
| Bound: "hash_only_ro q m \<Longrightarrow> q \<le> r \<Longrightarrow> hash_only_ro r m"

lemma hash_only_ro_controlled:
  assumes "hash_only_ro q m"
  shows "controlled_ro_program q m"
  using assms by (induction rule: hash_only_ro.induct)
    (auto intro: controlled_ro_program.Weaken)

declare hash_only_ro.Pure[intro] hash_only_ro.Ask[intro]

end

end
