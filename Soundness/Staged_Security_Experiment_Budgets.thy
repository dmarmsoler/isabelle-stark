(*  Title:      Staged_Security_Experiment_Budgets.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Staged_Security_Experiment_Budgets
  imports
  "Stark.Soundness_FRI_Weighted_Staged_Logging"
  "Stark.Staged_Security_Experiment_Core"
begin

context soundness
begin

lemma ro_record_staged_message_outcome:
  assumes
    "Some ((), t) \<in> set_pmf ((ro_record_staged_message x) s)"
  obtains h u where
    "Some (h, u) \<in>
      set_pmf ((hash (TranscriptAbsorb (PState s) x)) s)"
    "t = u\<lparr>PState := h, PTranscript := PTranscript u @ [x]\<rparr>"
    "PState u = PState s"
    "PTranscript u = PTranscript s"
    "PTraceFriCounter u = PTraceFriCounter s"
    "PCompositionFriCounter u = PCompositionFriCounter s"
    "PAlphaCounter u = PAlphaCounter s"
    "PQueryCounter u = PQueryCounter s"
    "s \<le> u"
proof -
  from assms obtain h u where hash_out:
      "Some (h, u) \<in>
        set_pmf ((hash (TranscriptAbsorb (PState s) x)) s)"
    and mod_out:
      "Some ((), t) \<in>
        set_pmf
          ((modify
              (\<lambda>s. s\<lparr>PState := h,
                PTranscript := PTranscript s @ [x]\<rparr>)) u)"
    unfolding ro_record_staged_message_def
    by (auto elim!: set_pmf_bindE)
  have t_eq:
    "t = u\<lparr>PState := h, PTranscript := PTranscript u @ [x]\<rparr>"
    using mod_out unfolding modify_def
    by (auto elim!: set_pmf_bindE)
  have fields:
    "PState u = PState s"
    "PTranscript u = PTranscript s"
    "PTraceFriCounter u = PTraceFriCounter s"
    "PCompositionFriCounter u = PCompositionFriCounter s"
    "PAlphaCounter u = PAlphaCounter s"
    "PQueryCounter u = PQueryCounter s"
    using protocol_hash_channel_preserves[OF hash_out]
    by simp_all
  have ext: "s \<le> u"
    using protocol_merkle.hash_outcome(1)[OF hash_out] .
  show ?thesis
    by (rule that[OF hash_out t_eq fields ext])
qed

lemma hash_range_budget_ro_record_staged_message:
  "hash_range_budget 1 (ro_record_staged_message x)"
  by (rule lc_program_range)
    (rule lc_program_ro_record_staged_message)

lemma hash_target_program_ro_record_staged_message:
  "hash_target_program B 1 (ro_record_staged_message x)"
  by (rule lc_program_target)
    (rule lc_program_ro_record_staged_message)

lemma controlled_stage_outcome_fields:
  assumes controlled: "controlled_ro_program q m"
    and outcome: "Some (x, t) \<in> set_pmf (m s)"
  shows
    "PState t = PState s"
    "PTranscript t = PTranscript s"
    "PTraceFriCounter t = PTraceFriCounter s"
    "PCompositionFriCounter t = PCompositionFriCounter s"
    "PAlphaCounter t = PAlphaCounter s"
    "PQueryCounter t = PQueryCounter s"
  using controlled_ro_program_preserves_protocol_fields[OF controlled]
    outcome
  unfolding protocol_fields_preserving_def
  by blast+

end

end
