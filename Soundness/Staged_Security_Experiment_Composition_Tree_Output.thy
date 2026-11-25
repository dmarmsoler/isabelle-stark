(*  Title:      Staged_Security_Experiment_Composition_Tree_Output.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Staged_Security_Experiment_Composition_Tree_Output
  imports
  "Stark.Soundness_Core_Base"
begin

context soundness
begin

definition merkle_node_child_output_relation
  :: "'f protocol_hash_input \<Rightarrow> 'f \<Rightarrow> bool"
  where
    "merkle_node_child_output_relation x y \<longleftrightarrow>
      (\<exists>z. x = MerkleNode y z \<or> x = MerkleNode z y)"

end

end
