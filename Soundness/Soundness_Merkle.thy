(*  Title:      Soundness_Merkle.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_Merkle
  imports
  "Stark.Soundness_Core_Events"
begin

context soundness
begin

definition hash_map_output_collision_bad
  :: "('f, 'a) protocol_channel_scheme \<Rightarrow>
      (unit list \<times> ('f, 'a) protocol_channel_scheme) option \<Rightarrow> bool"
  where
    "hash_map_output_collision_bad s out \<longleftrightarrow>
      accepted out \<and>
      (\<exists>result final_state.
        out = Some (result, final_state) \<and>
        hash_map_output_collision final_state)"

lemma verifier_header_transcript_unique:
  assumes h1:
    "verifier_header_transcript s fr f_fri_roots f_final as dg
      composition_fri_roots final rest"
    and h2:
    "verifier_header_transcript s fr' f_fri_roots' f_final' as' dg'
      composition_fri_roots' final' rest'"
  shows
    "fr' = fr \<and>
     f_fri_roots' = f_fri_roots \<and>
     f_final' = f_final \<and>
     as' = as \<and>
     dg' = dg \<and>
     composition_fri_roots' = composition_fri_roots \<and>
     final' = final \<and>
     rest' = rest"
proof -
  have lengths:
    "length f_fri_roots = ceil_log clength"
    "length as = length spec"
    "length composition_fri_roots = ceil_log (to_nat dg + 1)"
    "length f_fri_roots' = ceil_log clength"
    "length as' = length spec"
    "length composition_fri_roots' = ceil_log (to_nat dg' + 1)"
    using h1 h2 unfolding verifier_header_transcript_def by simp_all
  have msg_eq:
    "verifier_header_messages fr f_fri_roots f_final as dg
        composition_fri_roots final @ rest =
      verifier_header_messages fr' f_fri_roots' f_final' as' dg'
        composition_fri_roots' final' @ rest'"
    using h1 h2 unfolding verifier_header_transcript_def by simp
  then show ?thesis
    using lengths
    unfolding verifier_header_messages_def
    by (auto simp: append_eq_append_conv_if split: if_splits)
qed

end

end
