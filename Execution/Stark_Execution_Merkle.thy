(*  Title:      Stark_Execution_Merkle.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Stark_Execution_Merkle
  imports Stark_Execution_Channel
begin

fun e_merkle_create :: "'f protocol_hash_input list \<Rightarrow> ('f,'f tree) protocol_program"
where
  "e_merkle_create [] = EReturn Leaf"
| "e_merkle_create [x] = do {
    h \<leftarrow> e_query x; EReturn (Node Leaf h Leaf)
  }"
| "e_merkle_create xs = do {
    let i = length xs div 2;
    ln \<leftarrow> e_merkle_create (take i xs);
    rn \<leftarrow> e_merkle_create (drop i xs);
    v \<leftarrow> e_query (MerkleNode (value ln) (value rn));
    EReturn (Node ln v rn)
  }"

fun e_merkle_check ::
  "nat \<Rightarrow> nat \<Rightarrow> 'f protocol_hash_input \<Rightarrow> 'f list \<Rightarrow> ('f,'f) protocol_program"
where
  "e_merkle_check len idx leaf [] = e_query leaf"
| "e_merkle_check len idx leaf (a#ap) =
    (if idx < len div 2 then do {
      x \<leftarrow> e_merkle_check (len div 2) idx leaf ap;
      e_query (MerkleNode x a)
    } else do {
      x \<leftarrow> e_merkle_check (len div 2) (idx - len div 2) leaf ap;
      e_query (MerkleNode a x)
    })"

definition e_create :: "'f list \<Rightarrow> ('f,'f tree) protocol_program"
  where "e_create xs = e_merkle_create (map MerkleLeaf xs)"
definition e_check_path ::
  "nat \<Rightarrow> nat \<Rightarrow> 'f \<Rightarrow> 'f list \<Rightarrow> ('f,'f) protocol_program"
  where "e_check_path len idx leaf ap = e_merkle_check len idx (MerkleLeaf leaf) ap"

lemma run_ro_merkle_create [simp]:
  "run_ro (e_merkle_create xs) = protocol_merkle.create xs"
  by (induction xs rule: e_merkle_create.induct) (simp_all add: Let_def)

lemma run_ro_merkle_check [simp]:
  "run_ro (e_merkle_check len idx leaf ap) =
    protocol_merkle.check_authentication_path len idx leaf ap"
  by (induction len idx leaf ap rule: e_merkle_check.induct) simp_all

lemma run_ro_create [simp]: "run_ro (e_create xs) = protocol_create xs"
  by (simp add: e_create_def protocol_create_def)

lemma run_ro_check_path [simp]:
  "run_ro (e_check_path len idx leaf ap) = protocol_check_authentication_path len idx leaf ap"
  by (simp add: e_check_path_def protocol_check_authentication_path_def)

end
