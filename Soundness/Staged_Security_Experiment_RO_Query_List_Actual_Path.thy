(*  Title:      Staged_Security_Experiment_RO_Query_List_Actual_Path.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Staged_Security_Experiment_RO_Query_List_Actual_Path
  imports
  "Stark.Staged_Security_Experiment_RO_Checked" "Stark.Staged_Security_Experiment_RO_Query_List_Transcript_Product"
begin

context soundness
begin

definition
  ro_absorb_checked_staged_security_experiment_with_query_witnesses
  :: "'f staged_adversary \<Rightarrow>
      ((('f staged_proof_data \<times> 'f protocol_channel \<times>
          'f list \<times> 'f protocol_channel list) \<times>
         'f protocol_channel) \<times> unit list,
       'f protocol_channel) state_monad"
where
  "ro_absorb_checked_staged_security_experiment_with_query_witnesses A =
    do {
      (data, query_start, raws, query_states) \<leftarrow>
        ro_checked_staged_transcript_program_with_query_witnesses A;
      attacker_state \<leftarrow> get;
      put
        (verifier_state_from_adversary attacker_state
          (staged_proof_transcript data));
      result \<leftarrow> ro_verify_monad;
      return
        (((data, query_start, raws, query_states), attacker_state), result)
    }"

lemma
  ro_absorb_checked_staged_security_experiment_with_query_witnesses_projection:
  "ro_absorb_checked_staged_security_experiment_with_query_witnesses A \<bind>
      (\<lambda>(((data, query_start, raws, query_states), attacker_state), result).
        return ((data, attacker_state), result)) =
    ro_absorb_checked_staged_security_experiment_with_data_state A"
proof -
  let ?K = "\<lambda>data. get \<bind> (\<lambda>s.
    put (verifier_state_from_adversary s (staged_proof_transcript data)) \<bind>
    (\<lambda>_. ro_verify_monad \<bind> (\<lambda>result. return ((data,s),result))))"
  show ?thesis
    using sm_bind_projection[OF
      ro_checked_staged_transcript_program_with_query_witnesses_projection[unfolded split_def],
      where k="?K"]
    unfolding ro_absorb_checked_staged_security_experiment_with_query_witnesses_def
      ro_absorb_checked_staged_security_experiment_with_data_state_def
    by (simp add: sm_bind_assoc split_def)
qed

lemma query_security_projection:
  "ro_absorb_checked_staged_security_experiment_with_query_witnesses A \<bind>
      (\<lambda>x. return (snd x)) = ro_absorb_checked_staged_security_experiment A"
  using sm_projection_compose[OF
    ro_absorb_checked_staged_security_experiment_with_query_witnesses_projection[unfolded split_def]
    ro_absorb_checked_staged_security_experiment_with_data_state_projection[unfolded split_def]]
  by (simp add: split_def)

end

end
