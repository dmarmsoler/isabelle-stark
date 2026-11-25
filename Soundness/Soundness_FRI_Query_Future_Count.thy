(*  Title:      Soundness_FRI_Query_Future_Count.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_Query_Future_Count
  imports
  "Stark.Soundness_FRI_Conditioned_Prequery" "Stark.Staged_Security_Experiment_Budgets"
begin

context soundness
begin

definition hash_map_new_key_count
  :: "'f protocol_channel \<Rightarrow> 'f protocol_channel \<Rightarrow> nat"
where
  "hash_map_new_key_count s t =
    card (fmdom' (HashMap t) - fmdom' (HashMap s))"

lemma controlled_ro_program_new_key_count_bound:
  fixes result :: 'a
  assumes controlled: "controlled_ro_program q m"
    and outcome: "Some (result, t) \<in> set_pmf (m s)"
  shows "hash_map_new_key_count s t \<le> q"
proof -
  from controlled_ro_program_native[OF controlled]
  obtain P where bound: "interaction_bounded_by' (\<lambda>_. True) P q"
    and run: "\<And>s. exec_gpv fs_native_oracle P s = m s"
    by blast
  have out: "(result, t) \<in> set_spmf (exec_gpv fs_native_oracle P s)"
    using outcome by (simp add: run in_set_spmf)
  show ?thesis
    unfolding hash_map_new_key_count_def
    by (rule gpv_cached_oracle_new_keys_bound[
          OF fs_native_oracle_cache_projection bound out])
qed

definition query_future_keys
  :: "'f protocol_channel \<Rightarrow> 'f protocol_hash_input set"
where
  "query_future_keys s =
    {key \<in> fmdom' (HashMap s).
      \<exists>i x. PQueryCounter s \<le> i \<and> key = QueryIndexChallenge i x}"

definition query_future_prequery_count :: "'f protocol_channel \<Rightarrow> nat"
where
  "query_future_prequery_count s = card (query_future_keys s)"

lemma finite_query_future_keys[simp]: "finite (query_future_keys s)"
  unfolding query_future_keys_def
  by (rule finite_subset[of _ "fmdom' (HashMap s)"]) auto

lemma controlled_ro_program_query_future_prequery_count_bound:
  assumes controlled: "controlled_ro_program q m"
    and outcome: "Some (result, t) \<in> set_pmf (m s)"
  shows
    "query_future_prequery_count t \<le>
      query_future_prequery_count s + q"
proof -
  have counter: "PQueryCounter t = PQueryCounter s"
    using controlled_ro_program_preserves_protocol_fields[OF controlled] outcome
    unfolding protocol_fields_preserving_def by blast
  let ?N = "fmdom' (HashMap t) - fmdom' (HashMap s)"
  have subset: "query_future_keys t \<subseteq> query_future_keys s \<union> ?N"
    unfolding query_future_keys_def counter by blast
  have "card (query_future_keys t) \<le> card (query_future_keys s \<union> ?N)"
    by (rule card_mono[OF _ subset]) simp
  also have "... \<le> card (query_future_keys s) + card ?N" by (rule card_Un_le)
  also have "... \<le> card (query_future_keys s) + q"
    using controlled_ro_program_new_key_count_bound[OF controlled outcome]
    unfolding hash_map_new_key_count_def by simp
  finally show ?thesis unfolding query_future_prequery_count_def .
qed

lemma receive_query_index_challenge_future_keys_subset:
  assumes outcome:
    "Some (raw, t) \<in> set_pmf (receive_query_index_challenge s)"
  shows "query_future_keys t \<subseteq> query_future_keys s"
proof -
  have counter: "PQueryCounter t = Suc (PQueryCounter s)"
    using receive_query_index_challenge_counter_outcome[OF outcome] by simp
  have lookup: "fmlookup (HashMap t) (QueryIndexChallenge i x) =
      fmlookup (HashMap s) (QueryIndexChallenge i x)"
    if "PQueryCounter t \<le> i" for i x
    by (rule receive_query_index_challenge_preserves_other_lookup[OF outcome])
      (use that counter in auto)
  show ?thesis
    unfolding query_future_keys_def fmlookup_dom'_iff
    using lookup counter by auto
qed

lemma receive_query_index_challenge_future_count_le:
  assumes outcome:
    "Some (raw, t) \<in> set_pmf (receive_query_index_challenge s)"
  shows "query_future_prequery_count t \<le> query_future_prequery_count s"
  unfolding query_future_prequery_count_def
  by (rule card_mono[OF finite_query_future_keys
        receive_query_index_challenge_future_keys_subset[OF outcome]])

lemma receive_query_index_challenge_known_future_count_Suc_le:
  assumes known:
      "fmlookup (HashMap s)
        (QueryIndexChallenge (PQueryCounter s) (PState s)) = Some old_raw"
    and outcome:
      "Some (raw, t) \<in> set_pmf (receive_query_index_challenge s)"
  shows
    "Suc (query_future_prequery_count t) \<le>
      query_future_prequery_count s"
proof -
  let ?key = "QueryIndexChallenge (PQueryCounter s) (PState s)"
  have current_s: "?key \<in> query_future_keys s"
    using known unfolding query_future_keys_def by (auto intro: fmdom'I)
  have current_not_t: "?key \<notin> query_future_keys t"
    using receive_query_index_challenge_counter_outcome[OF outcome]
    unfolding query_future_keys_def by auto
  have subset: "insert ?key (query_future_keys t) \<subseteq> query_future_keys s"
    using receive_query_index_challenge_future_keys_subset[OF outcome] current_s by blast
  have "card (insert ?key (query_future_keys t)) \<le> card (query_future_keys s)"
    by (rule card_mono[OF finite_query_future_keys subset])
  then show ?thesis unfolding query_future_prequery_count_def
    using current_not_t by simp
qed

lemma ro_record_staged_message_query_future_keys_eq:
  assumes outcome:
    "Some ((), t) \<in> set_pmf ((ro_record_staged_message a) s)"
  shows "query_future_keys t = query_future_keys s"
proof -
  from ro_record_staged_message_outcome[OF outcome]
  obtain h u where hash_out:
    "Some (h,u) \<in> set_pmf ((hash (TranscriptAbsorb (PState s) a)) s)"
    and frame: "t = u\<lparr>PState := h, PTranscript := PTranscript u @ [a]\<rparr>"
    and counter: "PQueryCounter u = PQueryCounter s" by blast
  have lookup: "fmlookup (HashMap t) (QueryIndexChallenge i x) =
      fmlookup (HashMap s) (QueryIndexChallenge i x)" for i x
    using protocol_hash_preserves_other_lookup[OF hash_out,
      where y="QueryIndexChallenge i x"]
    unfolding frame by simp
  have query_counter: "PQueryCounter t = PQueryCounter s"
    unfolding frame using counter by simp
  show ?thesis
    unfolding query_future_keys_def fmlookup_dom'_iff query_counter
    using lookup by auto
qed

lemma ro_record_staged_message_query_future_prequery_count_eq:
  assumes outcome:
    "Some ((), t) \<in> set_pmf ((ro_record_staged_message a) s)"
  shows
    "query_future_prequery_count t = query_future_prequery_count s"
  unfolding query_future_prequery_count_def
  using ro_record_staged_message_query_future_keys_eq[OF outcome]
  by simp

lemma ro_record_staged_messages_query_future_prequery_count_eq:
  assumes outcome:
    "Some ((), t) \<in>
      set_pmf ((ro_record_staged_messages xs) s)"
  shows
    "query_future_prequery_count t = query_future_prequery_count s"
  using outcome
  by (induction xs arbitrary: s t)
    (auto simp: ro_record_staged_messages_def elim!: set_pmf_bindE
      dest!: ro_record_staged_message_query_future_prequery_count_eq)

end

end
