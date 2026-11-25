(*  Title:      RO_Honest_Verifier_Replay.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory RO_Honest_Verifier_Replay
  imports
  "Stark.RO_Honest_Replay_Primitives"
begin

lemma protocol_absorb_read_known_wp:
  assumes tr: "PTranscript s = x # xs"
    and known: "fmlookup (HashMap s) (TranscriptAbsorb (PState s) x) = Some next"
  shows "wp protocol_absorb_read Q s =
    Q (Some (x,s\<lparr>PState := next, PTranscript := xs\<rparr>))"
  unfolding protocol_absorb_read_def
  by (simp add: wp_bind wp_get wp_modify wp_return assert_def tr hash_known_wp[OF known])

lemma protocol_counted_challenge_known_wp:
  assumes known: "fmlookup (HashMap s) (tag (counter s) (PState s)) = Some b"
  shows "wp (protocol_receive_counted_tagged_random_field_element counter bump tag) Q s =
    Q (Some (b,bump s))"
  unfolding protocol_receive_counted_tagged_random_field_element_def
  by (simp add: wp_bind wp_get wp_modify wp_return hash_known_wp[OF known])

context soundness
begin

lemma receive_trace_fri_challenge_known_wp:
  assumes "fmlookup (HashMap s) (TraceFriChallenge (PTraceFriCounter s) (PState s)) = Some b"
  shows "wp receive_trace_fri_challenge Q s =
    Q (Some (b,s\<lparr>PTraceFriCounter := Suc (PTraceFriCounter s)\<rparr>))"
  unfolding receive_trace_fri_challenge_def
  by (rule protocol_counted_challenge_known_wp) (rule assms)

lemma receive_composition_fri_challenge_known_wp:
  assumes "fmlookup (HashMap s) (CompositionFriChallenge (PCompositionFriCounter s) (PState s)) = Some b"
  shows "wp receive_composition_fri_challenge Q s =
    Q (Some (b,s\<lparr>PCompositionFriCounter := Suc (PCompositionFriCounter s)\<rparr>))"
  unfolding receive_composition_fri_challenge_def
  by (rule protocol_counted_challenge_known_wp) (rule assms)

lemma receive_alpha_challenge_known_wp:
  assumes "fmlookup (HashMap s) (AlphaChallenge (PAlphaCounter s) (PState s)) = Some b"
  shows "wp receive_alpha_challenge Q s =
    Q (Some (b,s\<lparr>PAlphaCounter := Suc (PAlphaCounter s)\<rparr>))"
  unfolding receive_alpha_challenge_def
  by (rule protocol_counted_challenge_known_wp) (rule assms)

end

end
