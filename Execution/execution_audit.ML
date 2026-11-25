(* Audit ordinary code generation. No result is reflected into HOL. *)
structure Stark_Execution_Code =
struct
  fun audit ctxt stem constants =
    let
      val program = Code_Thingol.consts_program ctxt constants;
      val symbols = Code_Symbol.Graph.keys program;
      val names = map (Code_Symbol.quote ctxt) symbols;
      val forbidden =
        ["Prob_Dist.", "Prob_Monad.", "Probability_Mass_Function.", "SPMF.", "Hash_Monad.hash", "Hash_Monad.apply_hash",
         "Hash_Monad.HashMap", "Hash_Monad.hash_ext", "Hilbert_Choice.Eps",
         "Enum.enum", ".run_ro", ".run_prob", ".run_cached", ".run_fixed",
         ".cache_answer", ".cache_step", ".cached_hash", ".with_cache"];
      val _ = List.app (fn name => List.app (fn bad =>
        if String.isSubstring bad name then error ("Execution dependency: " ^ name)
        else ()) forbidden) names;
      val build = Path.append (Resources.master_directory (Proof_Context.theory_of ctxt))
        (Path.explode "build");
      val _ = Isabelle_System.make_directory build;
      val _ = File.write (Path.append build (Path.basic (stem ^ ".dependencies")))
        (cat_lines names ^ "\n");
      val _ = writeln ("Execution dependency audit: " ^ Int.toString (length symbols) ^
        " symbols for " ^ stem);
    in () end;
end;
