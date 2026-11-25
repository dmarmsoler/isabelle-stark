(*  Title:      Stark_Execution_Hash.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Stark_Execution_Hash
  imports Stark_Execution_Verifier "Stark_Examples.Square_Sequence" "Crypto_Standards.FIPS180_4"
    "HOL-Library.Code_Target_Numeral"
begin

section \<open>Canonical encodings and SHA-256\<close>

text \<open>These classes specify data conversions without cryptographic assumptions.
  SHA-256 is interpreted as a pure function by the deterministic interpreter.
  No random-oracle constant or code-generation target is reinterpreted.\<close>

class execution_hash_input =
  fixes execution_encode :: "'a \<Rightarrow> nat list"
    and execution_domain_prefix :: "'a itself \<Rightarrow> nat list"

class execution_hash_output =
  fixes execution_decode :: "nat \<Rightarrow> 'a"

function execution_uleb128 :: "nat \<Rightarrow> nat list" where
  "execution_uleb128 n =
    (if n < 128 then [n]
     else (128 + n mod 128) # execution_uleb128 (n div 128))"
  by pat_completeness auto
termination
  by (relation "measure id") auto

instantiation gf5 :: execution_hash_input
begin
definition execution_domain_prefix_gf5 :: "gf5 itself \<Rightarrow> nat list"
  where "execution_domain_prefix_gf5 _ =
    [83,84,65,82,75,45,69,88,69,67,45,71,70,53,45,118,49,58]"
definition execution_encode_gf5 :: "gf5 \<Rightarrow> nat list"
  where "execution_encode_gf5 x = [Galois_Field_5.to_nat x]"
instance ..
end

instantiation gf5 :: execution_hash_output
begin
definition execution_decode_gf5 :: "nat \<Rightarrow> gf5"
  where "execution_decode_gf5 n = Galois_Field_5.of_nat (n mod 5)"
instance ..
end

fun execution_encode_payload ::
  "'a::execution_hash_input protocol_hash_input \<Rightarrow> nat list"
where
  "execution_encode_payload (MerkleLeaf x) = 0 # execution_encode x"
| "execution_encode_payload (MerkleNode x y) =
    1 # execution_encode x @ execution_encode y"
| "execution_encode_payload (TranscriptAbsorb x y) =
    2 # execution_encode x @ execution_encode y"
| "execution_encode_payload (FiatShamirChallenge x) = 3 # execution_encode x"
| "execution_encode_payload (TraceFriChallenge n x) =
    4 # execution_uleb128 n @ execution_encode x"
| "execution_encode_payload (CompositionFriChallenge n x) =
    5 # execution_uleb128 n @ execution_encode x"
| "execution_encode_payload (AlphaChallenge n x) =
    6 # execution_uleb128 n @ execution_encode x"
| "execution_encode_payload (QueryIndexChallenge n x) =
    7 # execution_uleb128 n @ execution_encode x"

instantiation protocol_hash_input :: (execution_hash_input) execution_hash_input
begin
definition execution_domain_prefix_protocol_hash_input :: "'a protocol_hash_input itself \<Rightarrow> nat list"
  where "execution_domain_prefix_protocol_hash_input _ = execution_domain_prefix TYPE('a)"
definition execution_encode_protocol_hash_input ::
  "'a protocol_hash_input \<Rightarrow> nat list"
  where "execution_encode_protocol_hash_input x =
    execution_domain_prefix TYPE('a) @
    execution_encode_payload x"
instance ..
end

definition execution_sha256 :: "nat list \<Rightarrow> nat"
  where "execution_sha256 bytes = octets_to_nat (SHA256octets bytes)"

definition execution_hash_candidate ::
  "'a::execution_hash_input \<Rightarrow> 'b::execution_hash_output"
  where "execution_hash_candidate x =
    execution_decode (execution_sha256 (execution_encode x))"

ML_file "execution_audit.ML"

end
