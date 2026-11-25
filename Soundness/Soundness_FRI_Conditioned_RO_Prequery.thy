(*  Title:      Soundness_FRI_Conditioned_RO_Prequery.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_Conditioned_RO_Prequery
  imports
  "Stark.Staged_Security_Experiment_Composition" "Stark.Staged_Security_Experiment_RO_Checked"
begin

context soundness
begin

definition ro_receive_trace_fri_commits_with_prefix
  :: "(((('f protocol_channel \<times> 'f protocol_channel) \<times> ('f \<times> 'f))),
      'f protocol_channel) state_monad"
where
  "ro_receive_trace_fri_commits_with_prefix = do {
     before \<leftarrow> get;
     fri_root \<leftarrow> protocol_absorb_read;
     root_state \<leftarrow> get;
     b \<leftarrow> receive_trace_fri_challenge;
     return ((before, root_state), (b, fri_root))
   }"

definition ro_receive_composition_fri_commits_with_prefix
  :: "(((('f protocol_channel \<times> 'f protocol_channel) \<times> ('f \<times> 'f))),
      'f protocol_channel) state_monad"
where
  "ro_receive_composition_fri_commits_with_prefix = do {
     before \<leftarrow> get;
     fri_root \<leftarrow> protocol_absorb_read;
     root_state \<leftarrow> get;
     b \<leftarrow> receive_composition_fri_challenge;
     return ((before, root_state), (b, fri_root))
   }"

lemma ro_receive_trace_fri_commits_with_prefix_projection:
  "ro_receive_trace_fri_commits_with_prefix \<bind>
      (\<lambda>item. return (snd item)) =
    ro_receive_trace_fri_commits"
  unfolding
    ro_receive_trace_fri_commits_with_prefix_def
    ro_receive_trace_fri_commits_def
    ro_receive_fri_commits_with_def
  by (simp add: sm_bind_assoc sm_bind_get_ignore)

lemma ro_receive_composition_fri_commits_with_prefix_projection:
  "ro_receive_composition_fri_commits_with_prefix \<bind>
      (\<lambda>item. return (snd item)) =
    ro_receive_composition_fri_commits"
  unfolding
    ro_receive_composition_fri_commits_with_prefix_def
    ro_receive_composition_fri_commits_def
    ro_receive_fri_commits_with_def
  by (simp add: sm_bind_assoc sm_bind_get_ignore)

lemma ntimes_ro_receive_trace_fri_commits_with_prefix_projection_cont:
  "ntimes ro_receive_trace_fri_commits_with_prefix n \<bind>
      (\<lambda>xs. k (map snd xs)) =
    ntimes ro_receive_trace_fri_commits n \<bind> k"
  by (rule ntimes_projection_cont)
    (rule ro_receive_trace_fri_commits_with_prefix_projection)

lemma ntimes_ro_receive_composition_fri_commits_with_prefix_projection_cont:
  "ntimes ro_receive_composition_fri_commits_with_prefix n \<bind>
      (\<lambda>xs. k (map snd xs)) =
    ntimes ro_receive_composition_fri_commits n \<bind> k"
  by (rule ntimes_projection_cont)
    (rule ro_receive_composition_fri_commits_with_prefix_projection)

end

end
