(*  Title:      Stark_Execution_Square.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Stark_Execution_Square
  imports Stark_Execution_Pilot "Stark_Examples.Square_Sequence"
begin

section \<open>Closed GF(5) programs and their correspondence\<close>

definition exec5_prover_program where "exec5_prover_program = prover.prover_program concat_gf5 gf5_2 gf5_2 1 tlength 2 Galois_Field_5.to_nat Galois_Field_5.of_nat 5 spec 1 trace"
definition exec5_fri_commit where "exec5_fri_commit = prover.e_fri_commit concat_gf5"
definition exec5_decommit_fri where "exec5_decommit_fri = prover.e_decommit_fri concat_gf5"
definition exec5_decommit_query where "exec5_decommit_query = prover.e_decommit_query concat_gf5 gf5_2 gf5_2 1 tlength 2 5 trace"
definition exec5_verifier_program where "exec5_verifier_program = verifier.verifier_program concat_gf5 gf5_2 gf5_2 1 tlength 2 Galois_Field_5.to_nat 5 spec 1 spec2"
definition exec5_receive_fri where "exec5_receive_fri = verifier.e_receive_fri concat_gf5"
definition exec5_check_query where "exec5_check_query = verifier.e_check_query concat_gf5 1 tlength 2"
definition exec5_receive_queries where "exec5_receive_queries = verifier.e_receive_queries concat_gf5 gf5_2 gf5_2 1 tlength 5"

lemmas exec5_program_defs = exec5_prover_program_def exec5_fri_commit_def exec5_decommit_fri_def exec5_decommit_query_def exec5_verifier_program_def exec5_receive_fri_def exec5_check_query_def exec5_receive_queries_def

lemmas exec5_pure_defs =
  stark_eval_domain_def stark_cp_def stark_index_def stark_powers_scaled_def
  stark_h_def stark_maxDegree_def prover_f_def prover_f_eval_def prover_cp_eval_def
  prover_f_powers_def prover_next_fri_layer_def verifier_cp_eval_def

lemmas exec5_degree_code [code] =
  verifier.execution_maxDegree_code[OF Square_Sequence.verifier.verifier_axioms,
    folded exec5_pure_defs]

lemmas exec5_program_code [code] =
  prover.prover_program_def[OF Square_Sequence.prover.prover_axioms,
    where concat=concat_gf5 and rounds=1, folded exec5_program_defs exec5_pure_defs]
  prover.e_fri_commit.simps[OF Square_Sequence.prover.prover_axioms,
    where concat=concat_gf5, folded exec5_program_defs exec5_pure_defs]
  prover.e_decommit_fri_def[OF Square_Sequence.prover.prover_axioms,
    where concat=concat_gf5, folded exec5_program_defs exec5_pure_defs]
  prover.e_decommit_query_def[OF Square_Sequence.prover.prover_axioms,
    where concat=concat_gf5, folded exec5_program_defs exec5_pure_defs]
  verifier.verifier_program_def[OF Square_Sequence.verifier.verifier_axioms,
    where concat=concat_gf5 and rounds=1, folded exec5_program_defs exec5_pure_defs]
  verifier.e_receive_fri_def[OF Square_Sequence.verifier.verifier_axioms,
    where concat=concat_gf5, folded exec5_program_defs exec5_pure_defs]
  verifier.e_check_query_def[OF Square_Sequence.verifier.verifier_axioms,
    where concat=concat_gf5, folded exec5_program_defs exec5_pure_defs]
  verifier.e_receive_queries_def[OF Square_Sequence.verifier.verifier_axioms,
    where concat=concat_gf5, folded exec5_program_defs exec5_pure_defs]

lemma exec5_prover_correspondence:
  "run_ro exec5_prover_program = prover_prover_monad"
  unfolding exec5_prover_program_def prover_prover_monad_def
  by (rule prover.run_ro_prover_program[OF Square_Sequence.prover.prover_axioms])

lemma exec5_verifier_correspondence:
  "run_ro exec5_verifier_program = verifier_verify_monad"
  unfolding exec5_verifier_program_def verifier_verify_monad_def
  by (rule verifier.run_ro_verifier_program[OF Square_Sequence.verifier.verifier_axioms])

definition prove_square :: "unit \<Rightarrow> integer list option"
  where "prove_square u =
    map_option (\<lambda>(_,s). map (integer_of_nat \<circ> Galois_Field_5.to_nat) (rev (ETranscript s)))
      (run_det execution_hash_candidate exec5_prover_program (execution_initial []))"

definition verify_square :: "integer list \<Rightarrow> bool"
  where "verify_square transcript =
    (list_all (\<lambda>x. 0 \<le> x \<and> x < 5) transcript \<and>
      (case run_det execution_hash_candidate exec5_verifier_program
        (execution_initial (map (Galois_Field_5.of_nat \<circ> nat_of_integer) transcript)) of
          None \<Rightarrow> False | Some _ \<Rightarrow> True))"


lemma prove_square_fixed_semantics:
  "map_pmf (\<lambda>r. map_option (\<lambda>(_,s). map (integer_of_nat \<circ> Galois_Field_5.to_nat) (rev (ETranscript s))) (erase_result r))
    ((run_fixed execution_hash_candidate exec5_prover_program)
      (with_cache fmempty (execution_initial []))) =
    return_pmf (prove_square ())"
  by (simp add: prove_square_def run_fixed_pointmass run_cached_erases)

lemma verify_square_fixed_semantics:
  "map_pmf (\<lambda>r. list_all (\<lambda>x. 0 \<le> x \<and> x < 5) transcript \<and>
      (case erase_result r of None \<Rightarrow> False | Some _ \<Rightarrow> True))
    ((run_fixed execution_hash_candidate exec5_verifier_program)
      (with_cache fmempty (execution_initial (map (Galois_Field_5.of_nat \<circ> nat_of_integer) transcript)))) =
    return_pmf (verify_square transcript)"
  by (simp add: verify_square_def run_fixed_pointmass run_cached_erases)

definition execution_sha256_ints :: "integer list \<Rightarrow> integer option"
  where "execution_sha256_ints xs =
    (if list_all (\<lambda>x. 0 \<le> x \<and> x < 256) xs
     then Some (integer_of_nat (execution_sha256 (map nat_of_integer xs))) else None)"

definition execution_encoding_samples :: "unit \<Rightarrow> (integer list \<times> integer) list"
  where "execution_encoding_samples u =
    map (\<lambda>key. (map integer_of_nat (execution_encode key),
      integer_of_nat (execution_sha256 (execution_encode key))))
    ([MerkleLeaf (0::gf5), MerkleLeaf 4, MerkleNode 1 2, TranscriptAbsorb 1 2,
      FiatShamirChallenge 3] @
     concat (map (\<lambda>n.
       [TraceFriChallenge n 4, CompositionFriChallenge n 4,
        AlphaChallenge n 4, QueryIndexChallenge n 4])
       [0,127,128,16383,16384,2^70]))"

definition execution_hash_checks :: "unit \<Rightarrow> bool"
  where "execution_hash_checks u =
    (let key = MerkleLeaf (2::gf5); fresh = execution_initial []
     in case run_det execution_hash_candidate (e_query key :: (gf5,gf5) protocol_program) fresh of
       None \<Rightarrow> False | Some (x,s) \<Rightarrow>
         s = fresh \<and>
         run_det execution_hash_candidate (e_query key :: (gf5,gf5) protocol_program) s = Some (x,s) \<and>
         run_det execution_hash_candidate (e_query key :: (gf5,gf5) protocol_program)
           (execution_initial []) = Some (x,fresh))"

definition execution_merkle_checks :: "unit \<Rightarrow> bool"
  where "execution_merkle_checks u =
    (let leaves = [0,1,2,3] :: gf5 list
     in case run_det execution_hash_candidate (e_create leaves) (execution_initial []) of
       None \<Rightarrow> False | Some (mt,_) \<Rightarrow>
         list_all (\<lambda>i.
           let path = get_authentication_path 4 i mt;
               check = e_check_path 4 i (leaves ! i) path
           in (case run_det execution_hash_candidate check (execution_initial []) of
                None \<Rightarrow> False | Some (rt,_) \<Rightarrow> rt = Tree.value mt) \<and>
              run_det execution_hash_candidate (check \<bind> (\<lambda>rt. e_assert (rt = Tree.value mt + 1)))
                (execution_initial []) = None) [0..<4])"

definition execution_state_check :: "unit \<Rightarrow> bool"
  where "execution_state_check u =
    (run_det (\<lambda>_::unit. ())
      (e_get \<bind> (\<lambda>n::nat. e_put (n+1) \<bind> (\<lambda>_. e_get \<bind> (\<lambda>m. EReturn (m+2))))) 5 =
      Some (8,6))"

definition execution_failure_check :: "unit \<Rightarrow> bool"
  where "execution_failure_check u =
    (run_det (\<lambda>_::unit. ())
      (e_assert False \<bind> (\<lambda>_. e_put (99::nat) \<bind> (\<lambda>_. EReturn (7::nat)))) 5 = None)"

export_code e_bind run_det EReturn EFail prove_square verify_square execution_pilot_result
  execution_sha256_ints execution_encoding_samples execution_hash_checks
  execution_merkle_checks execution_state_check execution_failure_check
  in SML module_name Stark_Execution file_prefix stark_execution

ML \<open>
  val _ =
    let
      val _ = Stark_Execution_Code.audit \<^context> "stark_execution" [\<^const_name>\<open>prove_square\<close>, \<^const_name>\<open>verify_square\<close>];
      val (modules, _) = Code_Target.produce_code \<^context> false
        [\<^const_name>\<open>e_bind\<close>, \<^const_name>\<open>run_det\<close>,
         \<^const_name>\<open>EReturn\<close>, \<^const_name>\<open>EFail\<close>,
         \<^const_name>\<open>prove_square\<close>, \<^const_name>\<open>verify_square\<close>,
         \<^const_name>\<open>execution_pilot_result\<close>, \<^const_name>\<open>execution_sha256_ints\<close>,
         \<^const_name>\<open>execution_encoding_samples\<close>, \<^const_name>\<open>execution_hash_checks\<close>,
         \<^const_name>\<open>execution_merkle_checks\<close>, \<^const_name>\<open>execution_state_check\<close>,
         \<^const_name>\<open>execution_failure_check\<close>]
        "SML" "Stark_Execution" NONE [];
      val source = String.concat (map (Bytes.content o snd) modules);
      val _ = List.app (fn forbidden =>
        if String.isSubstring forbidden source then error ("Unexpected dependency: " ^ forbidden)
        else ()) ["dist_of_fset", "dist_bind", "hash_default", "dist_uniform",
          "fun lift ", "HashMap", "hash_map", "run_cached", "run_fixed", "Eps", "enum_"];
      val build = Path.append (Resources.master_directory \<^theory>) (Path.explode "build");
      val _ = Isabelle_System.make_directory build;
      val _ = File.write (Path.append build (Path.basic "stark_execution.ML")) source;
    in ML_Context.eval_source ML_Compiler.flags (Input.string source) end;
\<close>

ML_file "runtime_tests.ML"
external_file "run_gf5.ML"

end
