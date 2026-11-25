(* Standalone Poly/ML runtime checks. Also compiled by the execution theory;
   no result from these checks is used as an Isabelle theorem. *)
structure Stark_Execution_Tests =
struct
  structure E = Stark_Execution
  fun require _ true = ()
    | require name false = raise Fail ("Execution test failed: " ^ name)
  fun bytes text = map (IntInf.fromInt o Char.ord) (String.explode text)
  fun hex text =
    case StringCvt.scanString (IntInf.scan StringCvt.HEX) text of
      SOME n => n
    | NONE => raise Fail "Invalid digest fixture"
  fun ints xs = "[" ^ String.concatWith "," (map IntInf.toString xs) ^ "]"
  fun digest_vector (message, expected) =
    require "SHA-256 known vector"
      (E.execution_sha256_ints (bytes message) = SOME (hex expected))

  fun timed name f =
    let val start = Time.now ()
        val result = f ()
        val elapsed = Time.- (Time.now (), start)
        val _ = TextIO.print ("TIME " ^ name ^ " " ^ Time.toString elapsed ^ "\n")
    in result end
  fun run () =
    let
      val _ = digest_vector ("",
        "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855")
      val _ = digest_vector ("abc",
        "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad")
      val _ = digest_vector (
        "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq",
        "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1")
      val _ = require "invalid hash bytes"
        (E.execution_sha256_ints [~1] = NONE andalso
         E.execution_sha256_ints [256] = NONE)
      val _ = require "state sequencing"
        (E.execution_state_check ())
      val _ = require "failure propagation" (E.execution_failure_check ())
      val touched = Array.array (1, false)
      val stopped = E.run_det (fn (_:unit) => ())
        (E.e_bind E.EFail
          (fn _ => (Array.update (touched, 0, true); E.EReturn 99))) 0
      val _ = require "failure short circuits continuation"
        (stopped = NONE andalso not (Array.sub (touched, 0)))
      val _ = require "return/bind"
        (E.run_det (fn (_:unit) => ()) (E.e_bind (E.EReturn 3)
          (fn x => E.EReturn (x+4))) 11 = SOME (7,11))
      val _ = require "hash consistency and fresh-state reproducibility" (E.execution_hash_checks ())
      val _ = require "Merkle authentication" (E.execution_merkle_checks ())
      val proof =
        case timed "prover" E.prove_square of SOME p => p | NONE => raise Fail "Prover failed"
      val _ = require "deterministic proof" (timed "repeated_prover" E.prove_square = SOME proof)
      val accepted = timed "verifier" (fn () => E.verify_square proof)
      val _ = require "fresh verifier" accepted
      val _ = require "empty proof rejection" (not (E.verify_square []))
      val _ = require "truncated proof rejection"
        (not (E.verify_square (List.take (proof, length proof - 1))))
      val _ = require "residue range rejection"
        (not (E.verify_square [~1]) andalso not (E.verify_square [5]) andalso
         not (E.verify_square (proof @ [~1])) andalso
         not (E.verify_square (proof @ [5])))
      val _ = require "existing trailing-data behavior" (E.verify_square (proof @ [0]))
      val _ = require "hash pilot" (Option.isSome (E.execution_pilot_result ()))
      val _ = List.app (fn (encoded, digest) =>
        TextIO.print ("HASH " ^ ints encoded ^ " " ^ IntInf.toString digest ^ "\n"))
        (E.execution_encoding_samples ())
      val _ = TextIO.print ("PROOF " ^ ints proof ^ "\n")
      val _ = TextIO.print ("PARAMETERS [5,2,2,1,1,4]\nRESULT transcript_length=" ^
        Int.toString (length proof) ^ " verified=" ^ Bool.toString accepted ^ "\n")
    in TextIO.print "PASS: deterministic STARK execution checks\n" end
end;

val _ = Stark_Execution_Tests.run ();
