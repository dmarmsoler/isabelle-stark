(* Runtime assertions for the executable interpretation; never HOL evidence. *)
structure Stark_Execution_192_Tests =
struct
  structure E = Stark_Execution_192
  fun require _ true = ()
    | require name false = raise Fail ("192-bit execution test failed: " ^ name)
  fun decimal x = if x < 0 then "-" ^ IntInf.toString (~x) else IntInf.toString x
  fun ints xs = "[" ^ String.concatWith "," (map decimal xs) ^ "]"
  fun timed name f =
    let val start = Time.now ()
        val result = f ()
        val elapsed = Time.- (Time.now (), start)
        val _ = TextIO.print ("TIME " ^ name ^ " " ^ Time.toString elapsed ^ "\n")
    in result end
  fun run () =
    let
      val parameters = E.execution_parameters_192 ()
      val p = hd parameters
      val _ = TextIO.print ("PARAMETERS " ^ ints parameters ^ "\n")
      val _ = TextIO.print ("TRACE " ^ ints (E.execution_trace_values_192 ()) ^ "\n")
      val _ = List.app (fn (a,b) =>
        TextIO.print ("ARITH " ^ ints [a,b] ^ " " ^
          ints (E.execution_field_pilot_192 a b) ^ "\n"))
        [(0,0),(1,~1),(2,3),(p-1,23),
         (1532495540865888858358347027150309183618739122183602176,18446744073709551617)]
      val _ = List.app (fn (encoded,digest) =>
        TextIO.print ("HASH192 " ^ ints encoded ^ " " ^ decimal digest ^ "\n"))
        (E.execution_encoding_samples_192 ())
      val _ = require "encoding round trips" (E.execution_encoding_roundtrips_192 ())
      val _ = (case E.execution_hash_pilot_192 () of
          NONE => raise Fail "192-bit hash pilot failed"
        | SOME x => TextIO.print ("PILOT192 " ^ decimal x ^ "\n"))
      val _ = require "hash consistency and independent empty states" (E.execution_hash_checks_192 ())
      val _ = require "Merkle authentication and explicit root mismatch" (E.execution_merkle_checks_192 ())
      val proof = case timed "prover" E.prove_square_192 of
          NONE => raise Fail "192-bit prover failed"
        | SOME xs => xs
      val accepted = timed "verifier" (fn () => E.verify_square_192 proof)
      val _ = require "independent verifier" accepted
      val _ = require "identical repeated proof"
        (timed "repeated_prover" E.prove_square_192 = SOME proof)
      val _ = require "empty proof rejection" (not (E.verify_square_192 []))
      val _ = require "necessarily truncated proof rejection"
        (not (E.verify_square_192 (List.take (proof, length proof - 1))))
      val _ = require "out-of-range rejection"
        (List.all (fn x => not (E.verify_square_192 [x]) andalso
          not (E.verify_square_192 (proof @ [x]))) [~1,p,p+1])
      val _ = require "unused valid suffix acceptance" (E.verify_square_192 (proof @ [0,p-1]))
      val _ = require "nonempty canonical residues"
        (not (null proof) andalso List.all (fn x => 0 <= x andalso x < p) proof)
      val _ = TextIO.print ("PROOF192 " ^ ints proof ^ "\n")
      val _ = TextIO.print ("RESULT transcript_length=" ^ Int.toString (length proof) ^
        " verified=" ^ Bool.toString accepted ^ "\n")
    in TextIO.print "PASS: 192-bit deterministic STARK execution checks\n" end
end;

val _ = Stark_Execution_192_Tests.run ();
