(* Run from Execution/build using Isabelle's bundled Poly/ML. *)
val execution_load_start = Time.now ();
use "stark_execution.ML";
val _ = TextIO.print ("TIME load_and_precompute " ^
  Time.toString (Time.- (Time.now (), execution_load_start)) ^ "\n");
use "../runtime_tests.ML";
