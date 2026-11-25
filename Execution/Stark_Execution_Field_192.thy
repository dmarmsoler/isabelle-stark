(*  Title:      Stark_Execution_Field_192.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Stark_Execution_Field_192
  imports Stark_Execution_Pilot "Stark_Examples.Prime_Field_192"
    "Elimination_Of_Repeated_Factors.ERF_Code_Fixes"
begin

section \<open>Executable cardinality and canonical residue encoding\<close>

instantiation field_index_192 :: card_UNIV
begin
definition "finite_UNIV = Phantom(field_index_192) True"
definition "card_UNIV = Phantom(field_index_192) field_cardinality_192"
instance
  by intro_classes
    (simp_all add: finite_UNIV_field_index_192_def card_UNIV_field_index_192_def)
end

instantiation mod_ring :: ("{prime_card,card_UNIV}") execution_hash_input
begin
definition execution_domain_prefix_mod_ring :: "'a mod_ring itself \<Rightarrow> nat list"
  where "execution_domain_prefix_mod_ring _ =
    [83,84,65,82,75,45,69,88,69,67,45,80,82,73,77,69,45,118,49,58] @
    execution_uleb128 CARD('a)"
definition execution_encode_mod_ring :: "'a mod_ring \<Rightarrow> nat list"
  where "execution_encode_mod_ring x =
    nat_to_octets_len (nat (to_int_mod_ring x)) (length (nat_to_octets (CARD('a)-1)))"
instance ..
end

instantiation mod_ring :: ("{prime_card,card_UNIV}") execution_hash_output
begin
definition execution_decode_mod_ring :: "nat \<Rightarrow> 'a mod_ring"
  where "execution_decode_mod_ring n = of_int_mod_ring (int n)"
instance ..
end

abbreviation execution_initial_192 :: "field_192 list \<Rightarrow> field_192 execution_channel"
  where "execution_initial_192 \<equiv> execution_initial"

definition execution_field_pilot_192 :: "integer \<Rightarrow> integer \<Rightarrow> integer list"
  where "execution_field_pilot_192 a b =
    (let x = of_int_mod_ring (int_of_integer a) :: field_192;
         y = of_int_mod_ring (int_of_integer b)
     in map (integer_of_int \<circ> to_int_mod_ring)
       [x, y, x+y, x-y, x*y, inverse x, x/y, x^12345])"

definition execution_hash_pilot_192 :: "unit \<Rightarrow> integer option"
  where "execution_hash_pilot_192 u =
    map_option (\<lambda>(x::field_192,_). integer_of_int (to_int_mod_ring x))
      (run_det execution_hash_candidate
        (e_query (MerkleLeaf (2::field_192)) \<bind> (\<lambda>x.
         e_query (MerkleLeaf (2::field_192)) \<bind> (\<lambda>y.
         e_assert (x=y) \<bind> (\<lambda>_. EReturn y))))
        (execution_initial_192 []))"

export_code execution_field_pilot_192 execution_hash_pilot_192
  in SML module_name Stark_Execution_192_Pilot file_prefix pilot192
export_code execution_field_pilot_192 execution_hash_pilot_192 checking SML
ML \<open>
  val _ =
    let
      val _ = Stark_Execution_Code.audit \<^context> "pilot192" [\<^const_name>\<open>execution_field_pilot_192\<close>, \<^const_name>\<open>execution_hash_pilot_192\<close>];
      val (modules, _) = Code_Target.produce_code \<^context> false
        [\<^const_name>\<open>execution_field_pilot_192\<close>, \<^const_name>\<open>execution_hash_pilot_192\<close>]
        "SML" "Stark_Execution_192_Pilot" NONE [];
      val source = String.concat (map (Bytes.content o snd) modules);
      val _ = List.app (fn forbidden =>
        if String.isSubstring forbidden source then error ("Unexpected dependency: " ^ forbidden)
        else ()) ["dist_of_fset", "dist_bind", "hash_default", "dist_uniform",
          "fun lift ", "enum_", "Eps", "field_generator_192",
          "HashMap", "hash_map", "run_cached", "run_fixed"];
      val _ = if String.isSubstring "binary_power" source then ()
        else error "Missing binary exponentiation";
      val build = Path.append (Resources.master_directory \<^theory>) (Path.explode "build");
      val _ = Isabelle_System.make_directory build;
      val _ = File.write (Path.append build (Path.basic "pilot192.ML")) source;
    in ML_Context.eval_source ML_Compiler.flags (Input.string source) end;
\<close>

ML \<open>
  val _ = if Stark_Execution_192_Pilot.execution_field_pilot_192 2 3 =
    [2,3,5,3531942672373065915328229302366199208109272268385770536960,6,
     1765971336186532957664114651183099604054636134192885268481,
     1177314224124355305109409767455399736036424089461923512321,
     3483948577563013622829322906762755913009372677274150151489]
    andalso is_some (Stark_Execution_192_Pilot.execution_hash_pilot_192 ())
    then writeln "192-bit field/hash pilot compiled and ran"
    else error "192-bit field/hash pilot failed";
\<close>

end
