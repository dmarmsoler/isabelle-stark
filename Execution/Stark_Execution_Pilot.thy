(*  Title:      Stark_Execution_Pilot.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Stark_Execution_Pilot
  imports Stark_Execution_Hash
begin

definition execution_initial :: "'f::zero list \<Rightarrow> 'f execution_channel"
  where "execution_initial transcript =
    \<lparr>EState = 0, ETranscript = transcript,
      ETraceFriCounter = 0, ECompositionFriCounter = 0,
      EAlphaCounter = 0, EQueryCounter = 0\<rparr>"

definition execution_pilot_result :: "unit \<Rightarrow> integer option"
  where "execution_pilot_result u =
    map_option (\<lambda>(x,_). integer_of_nat (Galois_Field_5.to_nat x))
      (run_det execution_hash_candidate (do {
        x \<leftarrow> e_query (MerkleLeaf (2::gf5));
        e_modify (\<lambda>s. s\<lparr>EState := x\<rparr>);
        y \<leftarrow> e_query (MerkleLeaf (2::gf5));
        e_assert (x = y);
        EReturn y
      }) (execution_initial []))"

export_code execution_pilot_result
  in SML module_name Stark_Execution_Pilot file_prefix pilot

ML \<open>
  val _ =
    let
      val _ = Stark_Execution_Code.audit \<^context> "pilot" [\<^const_name>\<open>execution_pilot_result\<close>];
      val (modules, _) = Code_Target.produce_code \<^context> false
        [\<^const_name>\<open>execution_pilot_result\<close>]
        "SML" "Stark_Execution_Pilot" NONE [];
      val source = String.concat (map (Bytes.content o snd) modules);
      val _ = List.app (fn forbidden =>
        if String.isSubstring forbidden source then error ("Unexpected dependency: " ^ forbidden)
        else ()) ["dist_of_fset", "dist_bind", "hash_default", "dist_uniform",
          "fun lift ", "HashMap", "hash_map", "run_cached", "run_fixed", "Eps", "enum_"];
      val build = Path.append (Resources.master_directory \<^theory>) (Path.explode "build");
      val _ = Isabelle_System.make_directory build;
      val _ = File.write (Path.append build (Path.basic "pilot.ML")) source;
    in ML_Context.eval_source ML_Compiler.flags (Input.string source) end;
  val _ = if is_some (Stark_Execution_Pilot.execution_pilot_result ())
    then writeln "Ordinary SML hash/state pilot compiled and ran"
    else error "Ordinary SML hash/state pilot failed";
\<close>

end
