# Proved deterministic execution

This isolated session adds an executable companion to the existing probabilistic
STARK formalization. Core, completeness and soundness definitions are unchanged.
Both examples use ordinary Isabelle SML generation and AFP's SHA256octets.
There is no project-defined code_printing, custom target, random sampling,
distribution enumeration or oracle map in the executable.

## Build the companion

With Isabelle2025-2 and the required AFP component installed, run from the
repository root:

```sh
isabelle build -D .
```

To select the execution session and its requirements instead, use:

```sh
isabelle build -d . Stark_Execution
```

The normal repository build includes this separate leaf session. When its
theories are processed, they generate and compile both ordinary SML modules.
The `export_code` outputs are stored with the session; theory-local ML also
writes loose SML files and dependency lists under the ignored `Execution/build/`.
A build that reuses an up-to-date session need not process those commands again
or recreate loose files removed from that directory.

To run both complete standalone suites and their Python fixture comparisons:

```sh
tools/run-stark-execution.sh
```

This command requires Bash and Python 3 and uses Isabelle's bundled Poly/ML.
It accepts `--example gf5`, `--example prime192` or `--example all` (the default).
It finds `isabelle` on `PATH`; set `ISABELLE=/absolute/path/to/isabelle` to select
a launcher explicitly.

The runner builds the execution session and extracts its persistent native SML
exports, so it also works after a cache-hit build with no loose generated code.
Each run prints a fresh ignored `Execution/build/runtime.XXXXXX` directory
containing generated code, runtime transcripts and logs. It does not require
fresh theory-local `.dependencies` files. The retained drivers, suites and
comparisons are described below. See
[the reproduction guide](../REPRODUCING.md#execution-and-runtime-coverage) and
[the validation record](../VALIDATION.md) for the checking boundary and recorded
release-preparation results.

## What is proved

Stark_Execution_Program defines a structurally recursive program datatype with
return, failure, oracle query, state read and state write constructors. The state
contains the transcript accumulator, transcript and four counters.

Stark_Execution_Semantics interprets programs in the current native SPMF state
interface. Stark_Execution_Cache specializes this to the random oracle and a fixed
hash, and supplies a deterministic cached reference interpreter. Its projection
removes only the oracle map; state updates preserve that map.

The channel, Merkle, prover and verifier theories prove exact monad equalities:

    run_ro prover_program   = prover_monad
    run_ro verifier_program = verify_monad

These hold in the existing locales and include failure and final state. The
companion reuses the existing pure polynomial, domain, index and authentication
path functions. The transcript operation and modulo query sampler are preserved.

For any pure hash function H and program P:

    (run_fixed H P) s = return_pmf (run_cached H P s)

    cache_consistent H s ⟹
      erase_result (run_cached H P s) = run_det H P (erase_state s)

Here return_pmf None represents execution failure; it is not return_spmf None.
The native point-mass equation includes the complete result/final-state outcome.
Whole-option observations that inspect failure use map_pmf.

Cache consistency means every stored answer equals H at its key. It holds for
empty maps and is preserved by execution. The theory includes a proved
inconsistent-cache counterexample. Repeated cached queries replay their answers,
even for such a cache; direct execution always computes H.

The concrete theories instantiate the protocol correspondence and prove
fixed-hash point-mass identities for both public wrappers. These results connect
the executable HOL functions to the fixed-hash interpretation. They do **not**
equate deterministic execution with the original random-oracle distribution.
Concrete SHA-256 security and correctness of the SML compiler are outside this
development.

Earlier separate theorem-premise/oracle checks reported no oracle dependencies
for the generic native semantics and prime192 correspondences, and the existing
evaluation-oracle dependencies inherited by the GF(5) correspondences from the
Square Sequence locale proofs. That historical assessment is not a freshly
rerun theorem-oracle inventory. The current code-dependency audit described
below checks a different property. Runtime assertions and Python comparisons
are validation activities, not proofs of HOL theorems.

## Generated operations

No monad operation is replaced with foreign semantics. Ordinary code generation
compiles the following defining equations for run_det:

| Program | Result at state s |
| --- | --- |
| EReturn x | Some (x,s) |
| EFail | None |
| EQuery q k | execute k (H q) at s |
| EGet k | execute k s at s |
| EPut t p | execute p at t |

Program bind is structural: it substitutes a continuation at returns and
propagates failure immediately. Its interpretation theorem gives ordinary
option/state bind. Four polymorphic challenge abbreviations are expanded with
their proved definitions during code preprocessing to satisfy SML's value
restriction. This is an equational transformation, with no target-specific
override. The generic interpreters and correspondence proofs are independent of
the example field.

## Encodings and examples

The assumption-free encoding classes supply the domain prefix, field encoding,
and natural-number-to-field conversion. Digest octets are interpreted big-endian
and reduced modulo the field size.

| Example | GF(5) | Prime field |
| --- | --- | --- |
| Start | 2 | 2 |
| Trace length | 2 | 32 |
| Scale | 1 | 4 |
| Query repetitions | 1 | 8 |
| Generator and shift | 2 | 23 |
| Proof elements | 21 | 1,105 |
| Field bytes | 1 | 24, big-endian |

The prime modulus is
3531942672373065915328229302366199208109272268385770536961.
The 32-entry trace endpoint is
384436624476394343047972480392375321531672897701891771329.
Its trace recurrence, length, specification and endpoint formula are proved.
The existing certified field is reused. The separate generator-23 order proof
replays arithmetic in Isabelle and leaves the original choice-defined generator
unchanged. Numeric cardinality and binary exponentiation avoid field enumeration.

GF(5) uses ASCII STARK-EXEC-GF5-v1:. Prime fields use ASCII
STARK-EXEC-PRIME-v1: followed by the modulus in unsigned LEB128. Both retain
constructor tags 0–7 in datatype order and canonical unsigned LEB128 counters.
The prime encoding preserves leading zero octets.

The public interfaces are:

    Stark_Execution.prove_square : unit -> IntInf.int list option
    Stark_Execution.verify_square : IntInf.int list -> bool
    Stark_Execution_192.prove_square_192 : unit -> IntInf.int list option
    Stark_Execution_192.verify_square_192 : IntInf.int list -> bool

Proving and verification independently initialize the accumulator and counters
to zero. The prover reverses its accumulated transcript once. Verification
receives only the transcript and rejects every out-of-range residue, including
unused entries. The existing verifier accepts unused valid suffixes; this
behavior is preserved.

## Checks and fixtures

The retained [GF(5)](fixtures/gf5-transcript.json) and
[prime192](fixtures/prime192-transcript.json) transcript fixtures contain 21 and
1105 field elements, respectively. They are regression inputs, not outputs to
regenerate when checking a changed implementation. No prototype backup archive
is supplied as part of the current tracked companion.

The retained runtime suites cover state sequencing, return/bind, failure
short-circuiting, repeated hashes, independent states, SHA-256 vectors, constructor
separation, LEB128 boundaries, leading zero residues, arithmetic and inverses,
the trace, Merkle paths, root mismatch, verification, repeated identical proofs,
fixture equality, malformed-input rejection and valid suffixes. The
[GF(5) comparison](check_runtime.py) and
[prime192 comparison](check_runtime192.py) additionally use Python integer
arithmetic and `hashlib`. Kernel proofs separately cover cache replay, consistency
preservation and elimination, including failure.

When the theories are processed, [execution_audit.ML](execution_audit.ML) inspects
the reachable Isabelle code dependency graph. Theory-local generated-source
checks reject distributions, choice, oracle maps, unsupported sampling and
enumeration from the executable dependency closure. This audit does not inspect
theorem premise counts or proof-oracle dependencies.

The actual session coverage is:

- Both [GF(5)](Stark_Execution_Square.thy) and
  [prime192](Stark_Execution_Square_192.thy) modules are generated and compiled.
- [runtime_tests.ML](runtime_tests.ML) is included using `ML_file`, so the GF(5)
  in-theory assertions run when that theory is processed.
- [runtime_tests192.ML](runtime_tests192.ML) and
  [run_prime192.ML](run_prime192.ML) are registered using `external_file`. That
  registration records sources but does not execute the prime192 standalone suite.
- [run_gf5.ML](run_gf5.ML), both Python comparisons and the complete standalone
  runtime workflow run separately through
  [tools/run-stark-execution.sh](../tools/run-stark-execution.sh). With no example
  selector, it runs both GF(5) and prime192.

A cache-hit build can reuse successful proofs, code-generation checks and
in-theory assertions. It does not establish that those commands or any
standalone runtime suite were freshly rerun. Old local logs, timings and loose
build products are not current validation evidence without a corresponding run.

The prime192 executable workload is the 32-value, scale-4, eight-query
demonstration; it does not instantiate the separate 1024/64/640 published 137-bit
soundness profile. Fixed-hash correspondence does not establish concrete
SHA-256 security or compiler correctness.

The normal validation command remains `isabelle build -D .`; a full launcher
path such as `/home/dm656/Isabelle2025-2/bin/isabelle` can replace `isabelle`.

Larger traces, performance optimization, Haskell, a general proof format, concrete
hash security and a verified compiler remain outside this milestone.
