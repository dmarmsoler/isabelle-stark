(*  Title:      Stark_Execution_Square_192.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Stark_Execution_Square_192
  imports Stark_Execution_Field_192 Stark_Execution_Generator_192
    "Stark_Examples.Square_Sequence_Workload"
begin

section \<open>The fixed 32-element square workload\<close>

fun execution_square_trace :: "nat \<Rightarrow> 'a::monoid_mult \<Rightarrow> 'a list" where
  "execution_square_trace 0 a = []"
| "execution_square_trace (Suc n) a = a # execution_square_trace n (a^2)"

lemma execution_square_trace_length [simp]:
  "length (execution_square_trace n a) = n"
  by (induction n arbitrary: a) simp_all

lemma execution_square_trace_nth:
  "i<n \<Longrightarrow> execution_square_trace n a ! i = a^(2^i)"
proof (induction n arbitrary: a i)
  case 0
  then show ?case by simp
next
  case (Suc n)
  then show ?case
    by (cases i) (simp_all add: power_mult[symmetric] mult.commute)
qed

lemma execution_square_trace_specification:
  "execution_square_trace n a = map (\<lambda>i. a^(2^i)) [0..<n]"
  by (rule nth_equalityI) (simp_all add: execution_square_trace_nth)

definition execution_trace_192 :: "field_192 list"
  where "execution_trace_192 = execution_square_trace 32 2"

definition execution_endpoint_192 :: field_192
  where "execution_endpoint_192 = last execution_trace_192"

lemma execution_trace_192_length [simp]: "length execution_trace_192 = 32"
  by (simp add: execution_trace_192_def)

lemma execution_trace_192_nth:
  "i<32 \<Longrightarrow> execution_trace_192 ! i = (2::field_192)^(2^i)"
  unfolding execution_trace_192_def by (rule execution_square_trace_nth)

lemma execution_trace_192_endpoint:
  "execution_endpoint_192 = (2::field_192)^(2^31)"
proof -
  have nonempty: "execution_trace_192 \<noteq> []"
    using execution_trace_192_length by force
  have index: "length execution_trace_192 - 1 = 31" by simp
  have entry: "execution_trace_192 ! 31 = (2::field_192)^(2^31)"
    by (rule execution_trace_192_nth) simp
  show ?thesis
    by (simp only: execution_endpoint_192_def last_conv_nth[OF nonempty] index entry)
qed

lemma execution_trace_192_steps:
  "execution_trace_192 ! 0 = 2"
  "i<31 \<Longrightarrow> execution_trace_192 ! Suc i = (execution_trace_192 ! i)^2"
proof -
  show "execution_trace_192 ! 0 = 2"
    using execution_trace_192_nth[of 0] by simp
  show "execution_trace_192 ! Suc i = (execution_trace_192 ! i)^2" if "i<31"
    using that
    by (simp only: execution_trace_192_nth[of i] execution_trace_192_nth[of "Suc i"]
        power_mult[symmetric] power_Suc; simp add: mult.commute)
qed

lemma execution_verifier_192_obligations:
  "verifier execution_generator_192 execution_generator_192 4 32 2
    stark_mod_ring_decode stark_mod_ring_encode field_cardinality_192
    (square_workload_spec 32 2 execution_endpoint_192)
    (square_workload_spec2 32 2 execution_endpoint_192)"
  apply (rule square_workload_mod_ring_verifier[where 'a=field_index_192, simplified])
  apply simp
  apply (rule exI[where x=5], simp)
  apply (rule exI[where x=2], simp)
  apply (rule execution_generator_192_order[simplified])
  apply (simp_all add: field_cardinality_192_def certificate_prime_192_def)
  done

global_interpretation exec192_verifier: verifier
  "(+)" execution_generator_192 execution_generator_192 4 32 2
  stark_mod_ring_decode stark_mod_ring_encode field_cardinality_192
  "square_workload_spec 32 2 execution_endpoint_192" 8
  "square_workload_spec2 32 2 execution_endpoint_192"
  defines exec192_receive_query_commits = exec192_verifier.receive_query_commits
    and exec192_check_decommit_on_query = exec192_verifier.check_decommit_on_query
    and exec192_verifier_cp_eval = exec192_verifier.cp_eval
    and exec192_verify_monad = exec192_verifier.verify_monad
    and exec192_powers_scaled = exec192_verifier.powers_scaled
    and exec192_max_degree = exec192_verifier.maxDegree
    and exec192_index = exec192_verifier.index
    and exec192_g = exec192_verifier.g
    and exec192_h = exec192_verifier.h
    and exec192_G = exec192_verifier.G
    and exec192_H = exec192_verifier.H
    and exec192_eval_domain = exec192_verifier.eval_domain
    and exec192_g_map = exec192_verifier.g_map
    and exec192_trace_powers_of = exec192_verifier.trace_powers_of
    and exec192_cp = exec192_verifier.cp
    and exec192_verifier_program = exec192_verifier.verifier_program
    and exec192_receive_fri_program = exec192_verifier.e_receive_fri
    and exec192_check_query_program = exec192_verifier.e_check_query
    and exec192_receive_queries_program = exec192_verifier.e_receive_queries
  by (rule execution_verifier_192_obligations)

global_interpretation exec192_prover: prover
  "(+)" execution_generator_192 execution_generator_192 4 32 2
  stark_mod_ring_decode stark_mod_ring_encode field_cardinality_192
  "square_workload_spec 32 2 execution_endpoint_192" 8 execution_trace_192
  defines exec192_f = exec192_prover.f
    and exec192_f_eval = exec192_prover.f_eval
    and exec192_cp_eval = exec192_prover.cp_eval
    and exec192_next_fri_domain = exec192_prover.next_fri_domain
    and exec192_next_fri_polynomial = exec192_prover.next_fri_polynomial
    and exec192_next_fri_layer = exec192_prover.next_fri_layer
    and exec192_fri_commit = exec192_prover.fri_commit
    and exec192_decommit_on_fri_layers = exec192_prover.decommit_on_fri_layers
    and exec192_decommit_on_query = exec192_prover.decommit_on_query
    and exec192_prover_monad = exec192_prover.prover_monad
    and exec192_f_powers = exec192_prover.f_powers
    and exec192_prover_program = exec192_prover.prover_program
    and exec192_fri_program = exec192_prover.e_fri_commit
    and exec192_decommit_fri_program = exec192_prover.e_decommit_fri
    and exec192_decommit_query_program = exec192_prover.e_decommit_query
  apply (rule prover.intro)
  apply (rule verifier.axioms(1)[OF execution_verifier_192_obligations])
  by unfold_locales simp

lemmas exec192_shared_defs =
  exec192_powers_scaled_def exec192_max_degree_def exec192_index_def
  exec192_g_def exec192_h_def exec192_G_def exec192_H_def
  exec192_eval_domain_def exec192_g_map_def exec192_trace_powers_of_def exec192_cp_def

lemmas exec192_degree_code [code] =
  exec192_verifier.execution_maxDegree_code[folded exec192_shared_defs]

lemmas exec192_prover_code [code] =
  exec192_prover.f_def [folded exec192_shared_defs]
  exec192_prover.f_eval_def [folded exec192_shared_defs]
  exec192_prover.cp_eval_def [folded exec192_shared_defs]
  exec192_prover.f_powers_def [folded exec192_shared_defs]
  exec192_prover.prover_program_def [folded exec192_shared_defs]
  exec192_prover.e_decommit_query_def [folded exec192_shared_defs]

lemma exec192_prover_correspondence:
  "run_ro exec192_prover_program = exec192_prover_monad"
  by (rule exec192_prover.run_ro_prover_program)
lemma exec192_verifier_correspondence:
  "run_ro exec192_verifier_program = exec192_verify_monad"
  by (rule exec192_verifier.run_ro_verifier_program)

section \<open>Independent execution wrappers\<close>

definition prove_square_192 :: "unit \<Rightarrow> integer list option"
  where "prove_square_192 u =
    map_option (\<lambda>(_,s). map (integer_of_int \<circ> to_int_mod_ring) (rev (ETranscript s)))
      (run_det execution_hash_candidate exec192_prover_program (execution_initial_192 []))"

definition verify_square_192 :: "integer list \<Rightarrow> bool"
  where "verify_square_192 transcript =
    (list_all (\<lambda>x. 0 \<le> x \<and> x < integer_of_nat field_cardinality_192) transcript \<and>
      (case run_det execution_hash_candidate exec192_verifier_program
        (execution_initial_192 (map (of_int_mod_ring \<circ> int_of_integer) transcript)) of
          None \<Rightarrow> False | Some _ \<Rightarrow> True))"


lemma prove_square_192_fixed_semantics:
  "map_pmf (\<lambda>r. map_option (\<lambda>(_,s). map (integer_of_int \<circ> to_int_mod_ring) (rev (ETranscript s))) (erase_result r))
    ((run_fixed execution_hash_candidate exec192_prover_program)
      (with_cache fmempty (execution_initial_192 []))) =
    return_pmf (prove_square_192 ())"
  by (simp add: prove_square_192_def run_fixed_pointmass run_cached_erases)

lemma verify_square_192_fixed_semantics:
  "map_pmf (\<lambda>r. list_all (\<lambda>x. 0 \<le> x \<and> x < integer_of_nat field_cardinality_192) transcript \<and>
      (case erase_result r of None \<Rightarrow> False | Some _ \<Rightarrow> True))
    ((run_fixed execution_hash_candidate exec192_verifier_program)
      (with_cache fmempty (execution_initial_192 (map (of_int_mod_ring \<circ> int_of_integer) transcript)))) =
    return_pmf (verify_square_192 transcript)"
  by (simp add: verify_square_192_def run_fixed_pointmass run_cached_erases)

section \<open>Cross-language diagnostics and runtime checks\<close>

definition execution_parameters_192 :: "unit \<Rightarrow> integer list"
  where "execution_parameters_192 u =
    [integer_of_nat field_cardinality_192, 2, 32, 4, 8,
      integer_of_int (to_int_mod_ring execution_endpoint_192)]"

definition execution_trace_values_192 :: "unit \<Rightarrow> integer list"
  where "execution_trace_values_192 u = map (integer_of_int \<circ> to_int_mod_ring) execution_trace_192"

definition execution_encoding_samples_192 :: "unit \<Rightarrow> (integer list \<times> integer) list"
  where "execution_encoding_samples_192 u =
    map (\<lambda>key. (map integer_of_nat (execution_encode key),
      integer_of_nat (execution_sha256 (execution_encode key))))
    ([MerkleLeaf (0::field_192), MerkleLeaf 1, MerkleLeaf 256, MerkleLeaf (-1),
      MerkleNode 1 2, TranscriptAbsorb 1 2, FiatShamirChallenge 3] @
     concat (map (\<lambda>n.
       [TraceFriChallenge n 4, CompositionFriChallenge n 4,
        AlphaChallenge n 4, QueryIndexChallenge n 4])
       [0,127,128,16383,16384,2^70]))"

definition execution_encoding_roundtrips_192 :: "unit \<Rightarrow> bool"
  where "execution_encoding_roundtrips_192 u =
    list_all (\<lambda>x. execution_decode (octets_to_nat (execution_encode x)) = x)
      ([0,1,2,255,256,-1,2^184] :: field_192 list)"

definition execution_hash_checks_192 :: "unit \<Rightarrow> bool"
  where "execution_hash_checks_192 u =
    (let key = MerkleLeaf (2::field_192); fresh = execution_initial_192 []
     in case run_det execution_hash_candidate (e_query key :: (field_192,field_192) protocol_program) fresh of
       None \<Rightarrow> False | Some (x,s) \<Rightarrow> s = fresh \<and>
         run_det execution_hash_candidate (e_query key :: (field_192,field_192) protocol_program) s = Some (x,s) \<and>
         run_det execution_hash_candidate (e_query key :: (field_192,field_192) protocol_program)
           (execution_initial_192 []) = Some (x,fresh))"

definition execution_merkle_checks_192 :: "unit \<Rightarrow> bool"
  where "execution_merkle_checks_192 u =
    (let leaves = [0,1,2,3] :: field_192 list
     in case run_det execution_hash_candidate (e_create leaves) (execution_initial_192 []) of
       None \<Rightarrow> False | Some (mt,_) \<Rightarrow>
         list_all (\<lambda>i.
           let path = get_authentication_path 4 i mt;
               check = e_check_path 4 i (leaves ! i) path
           in (case run_det execution_hash_candidate check (execution_initial_192 []) of
                None \<Rightarrow> False | Some (rt,_) \<Rightarrow> rt = Tree.value mt) \<and>
              run_det execution_hash_candidate (check \<bind> (\<lambda>rt. e_assert (rt = Tree.value mt + 1)))
                (execution_initial_192 []) = None) [0..<4])"


export_code prove_square_192 verify_square_192 execution_parameters_192
  execution_field_pilot_192 execution_hash_pilot_192 execution_trace_values_192
  execution_encoding_samples_192 execution_encoding_roundtrips_192
  execution_hash_checks_192 execution_merkle_checks_192
  in SML module_name Stark_Execution_192 file_prefix stark_execution192
ML \<open>
  val _ =
    let
      val _ = Stark_Execution_Code.audit \<^context> "stark_execution192" [\<^const_name>\<open>prove_square_192\<close>, \<^const_name>\<open>verify_square_192\<close>];
      val (modules, _) = Code_Target.produce_code \<^context> false
        [\<^const_name>\<open>prove_square_192\<close>, \<^const_name>\<open>verify_square_192\<close>,
         \<^const_name>\<open>execution_parameters_192\<close>, \<^const_name>\<open>execution_field_pilot_192\<close>,
         \<^const_name>\<open>execution_hash_pilot_192\<close>, \<^const_name>\<open>execution_trace_values_192\<close>,
         \<^const_name>\<open>execution_encoding_samples_192\<close>, \<^const_name>\<open>execution_encoding_roundtrips_192\<close>,
         \<^const_name>\<open>execution_hash_checks_192\<close>, \<^const_name>\<open>execution_merkle_checks_192\<close>]
        "SML" "Stark_Execution_192" NONE [];
      val source = String.concat (map (Bytes.content o snd) modules);
      val _ = List.app (fn forbidden =>
        if String.isSubstring forbidden source then error ("Unexpected dependency: " ^ forbidden)
        else ()) ["dist_of_fset", "dist_bind", "hash_default", "dist_uniform",
          "fun lift ", "enum_", "Eps", "field_generator_192",
          "HashMap", "hash_map", "run_cached", "run_fixed"];
      val build = Path.append (Resources.master_directory \<^theory>) (Path.explode "build");
      val _ = Isabelle_System.make_directory build;
      val _ = File.write (Path.append build (Path.basic "stark_execution192.ML")) source;
    in ML_Context.eval_source ML_Compiler.flags (Input.string source) end;
\<close>

(* The standalone runner executes the runtime suite. *)
external_file "runtime_tests192.ML"
external_file "run_prime192.ML"

end
