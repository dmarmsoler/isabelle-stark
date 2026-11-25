(*  Title:      Soundness_Merkle_Prefix_Target_Staged.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_Merkle_Prefix_Target_Staged
  imports
  "Stark.Soundness_Core_Events"
begin

context soundness
begin

definition final_hash_collision_event
  :: "(('r \<times> ('f, 'a) protocol_channel_scheme) option) \<Rightarrow> bool"
where
  "final_hash_collision_event out \<longleftrightarrow>
    (case out of
      None \<Rightarrow> False
    | Some (_, t) \<Rightarrow> hash_map_output_collision t)"

end

end
