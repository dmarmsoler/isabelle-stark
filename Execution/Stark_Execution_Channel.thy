(*  Title:      Stark_Execution_Channel.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Stark_Execution_Channel
  imports Stark_Execution_Cache
begin

definition e_send :: "('f \<Rightarrow> 'f \<Rightarrow> 'f) \<Rightarrow> 'f \<Rightarrow> ('f,unit) protocol_program"
  where "e_send absorb x = e_modify (\<lambda>s. s\<lparr>
    EState := absorb (EState s) x, ETranscript := x # ETranscript s\<rparr>)"

definition e_read :: "('f \<Rightarrow> 'f \<Rightarrow> 'f) \<Rightarrow> ('f,'f) protocol_program"
  where "e_read absorb = do {
    s \<leftarrow> e_get;
    e_assert (ETranscript s \<noteq> []);
    e_modify (\<lambda>t. t\<lparr>EState := absorb (EState t) (hd (ETranscript t)),
      ETranscript := tl (ETranscript t)\<rparr>);
    EReturn (hd (ETranscript s))
  }"

definition e_counted_challenge ::
  "('f execution_channel \<Rightarrow> nat) \<Rightarrow>
   ('f execution_channel \<Rightarrow> 'f execution_channel) \<Rightarrow>
   (nat \<Rightarrow> 'f \<Rightarrow> 'f protocol_hash_input) \<Rightarrow> ('f,'f) protocol_program"
  where "e_counted_challenge counter bump tag = do {
    s \<leftarrow> e_get;
    r \<leftarrow> e_query (tag (counter s) (EState s));
    e_modify bump;
    EReturn r
  }"

definition e_trace_challenge :: "('f,'f) protocol_program"
  where "e_trace_challenge = e_counted_challenge ETraceFriCounter
    (\<lambda>s. s\<lparr>ETraceFriCounter := Suc (ETraceFriCounter s)\<rparr>) TraceFriChallenge"
definition e_composition_challenge :: "('f,'f) protocol_program"
  where "e_composition_challenge = e_counted_challenge ECompositionFriCounter
    (\<lambda>s. s\<lparr>ECompositionFriCounter := Suc (ECompositionFriCounter s)\<rparr>) CompositionFriChallenge"
definition e_alpha_challenge :: "('f,'f) protocol_program"
  where "e_alpha_challenge = e_counted_challenge EAlphaCounter
    (\<lambda>s. s\<lparr>EAlphaCounter := Suc (EAlphaCounter s)\<rparr>) AlphaChallenge"
definition e_query_challenge :: "('f,'f) protocol_program"
  where "e_query_challenge = e_counted_challenge EQueryCounter
    (\<lambda>s. s\<lparr>EQueryCounter := Suc (EQueryCounter s)\<rparr>) QueryIndexChallenge"

text \<open>Inline the polymorphic challenge abbreviations for SML's value
  restriction. These are their proved defining equations, with unchanged semantics.\<close>
declare e_trace_challenge_def [code_unfold]
  e_composition_challenge_def [code_unfold]
  e_alpha_challenge_def [code_unfold]
  e_query_challenge_def [code_unfold]

lemma erase_selectors [simp]:
  "EState (erase_state s) = PState s"
  "ETranscript (erase_state s) = PTranscript s"
  "ETraceFriCounter (erase_state s) = PTraceFriCounter s"
  "ECompositionFriCounter (erase_state s) = PCompositionFriCounter s"
  "EAlphaCounter (erase_state s) = PAlphaCounter s"
  "EQueryCounter (erase_state s) = PQueryCounter s"
  by (simp_all add: erase_state_def)

lemma restore_transcript [simp]:
  "restore_state ((erase_state s)\<lparr>EState := a, ETranscript := xs\<rparr>) s =
    s\<lparr>PState := a, PTranscript := xs\<rparr>"
  by (cases s) (simp add: restore_state_def with_cache_def erase_state_def)

lemma restore_counters [simp]:
  "restore_state ((erase_state s)\<lparr>ETraceFriCounter := n\<rparr>) s =
    s\<lparr>PTraceFriCounter := n\<rparr>"
  "restore_state ((erase_state s)\<lparr>ECompositionFriCounter := n\<rparr>) s =
    s\<lparr>PCompositionFriCounter := n\<rparr>"
  "restore_state ((erase_state s)\<lparr>EAlphaCounter := n\<rparr>) s =
    s\<lparr>PAlphaCounter := n\<rparr>"
  "restore_state ((erase_state s)\<lparr>EQueryCounter := n\<rparr>) s =
    s\<lparr>PQueryCounter := n\<rparr>"
  by (cases s; simp add: restore_state_def with_cache_def erase_state_def)+

lemma run_ro_send [simp]: "run_ro (e_send absorb x) = protocol_send absorb x"
  by (simp add: e_send_def protocol_send_def)

lemma run_ro_read [simp]: "run_ro (e_read absorb) = protocol_read absorb"
  apply (rule ext)
  by (simp add: e_read_def protocol_read_def sm_bind_assoc assert_def)

lemma run_ro_counted_challenge:
  "run_ro (e_counted_challenge counter bump tag) =
    protocol_receive_counted_tagged_random_field_element
      (\<lambda>s. counter (erase_state s))
      (\<lambda>s. restore_state (bump (erase_state s)) s) tag"
  by (simp add: e_counted_challenge_def
      protocol_receive_counted_tagged_random_field_element_def
      sm_bind_assoc erase_state_def)

context protocol_channel_compat
begin

lemma run_ro_trace_challenge [simp]:
  "run_ro e_trace_challenge = receive_trace_fri_challenge"
  by (simp add: e_trace_challenge_def run_ro_counted_challenge
      receive_trace_fri_challenge_def fun_eq_iff)

lemma run_ro_composition_challenge [simp]:
  "run_ro e_composition_challenge = receive_composition_fri_challenge"
  by (simp add: e_composition_challenge_def run_ro_counted_challenge
      receive_composition_fri_challenge_def fun_eq_iff)

lemma run_ro_alpha_challenge [simp]:
  "run_ro e_alpha_challenge = receive_alpha_challenge"
  by (simp add: e_alpha_challenge_def run_ro_counted_challenge
      receive_alpha_challenge_def fun_eq_iff)

lemma run_ro_query_challenge [simp]:
  "run_ro e_query_challenge = receive_query_index_challenge"
  by (simp add: e_query_challenge_def run_ro_counted_challenge
      receive_query_index_challenge_def fun_eq_iff)

end

end
