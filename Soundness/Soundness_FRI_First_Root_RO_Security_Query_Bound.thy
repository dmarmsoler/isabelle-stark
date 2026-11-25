(*  Title:      Soundness_FRI_First_Root_RO_Security_Query_Bound.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_First_Root_RO_Security_Query_Bound
  imports
  "Stark.Staged_Security_Experiment_RO_Query_List_Actual_Path" "Stark.Soundness_FRI_First_Root_RO_Actual_Query_Product"
begin

context soundness
begin

definition
  ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses
where
  "ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses A =
    do {
      (prefix_with_state, data, query_start, raws, query_states) \<leftarrow>
        ro_checked_staged_transcript_program_with_first_root_and_query_witnesses A;
      attacker_state \<leftarrow> get;
      put
        (verifier_state_from_adversary attacker_state
          (staged_proof_transcript data));
      result \<leftarrow> ro_verify_monad;
      return
        (((prefix_with_state, data, query_start, raws, query_states),
            attacker_state), result)
    }"



lemma
  ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses_projection_all_rounds:
  "ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses A \<bind>
    (\<lambda>(((prefix_with_state, data, query_start, raws, query_states),
          attacker_state), result).
      return
        (((data, query_start, raws, query_states), attacker_state), result)) =
  ro_absorb_checked_staged_security_experiment_with_query_witnesses A"
proof -
  let ?K = "\<lambda>(data,query_start,raws,query_states).
    get \<bind> (\<lambda>attacker_state.
      put (verifier_state_from_adversary attacker_state (staged_proof_transcript data)) \<bind>
      (\<lambda>_. ro_verify_monad \<bind> (\<lambda>result.
        return (((data,query_start,raws,query_states),attacker_state),result))))"
  show ?thesis
    using sm_bind_projection[OF
      ro_checked_staged_transcript_program_with_first_root_and_query_witnesses_projection_all_rounds[unfolded split_def],
      where k="?K"]
    unfolding ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses_def
      ro_absorb_checked_staged_security_experiment_with_query_witnesses_def
    by (simp add: sm_bind_assoc split_def)
qed





lemma first_root_security_projection:
  "ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses A \<bind>
      (\<lambda>x. return (snd x)) = ro_absorb_checked_staged_security_experiment A"
  using sm_projection_compose[OF
    ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses_projection_all_rounds[unfolded split_def]
    query_security_projection]
  by (simp add: split_def)

lemma wp_ro_security_with_first_root_state_event:
  "wp_event (ro_absorb_checked_staged_security_experiment_with_first_root_and_query_witnesses A)
      (outcome_state_event b E) s =
    wp_event (ro_absorb_checked_staged_security_experiment A) (outcome_state_event b E) s"
  by (rule sym, rule wp_event_state_projection[OF first_root_security_projection])



end

end
