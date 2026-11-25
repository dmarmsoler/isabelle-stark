# Architecture and soundness proof roadmap

The development separates mathematical agreement/residual bounds, authentication,
probabilistic execution/accounting and concrete STARK composition. Independence
is a property of each source interface: the concrete Fiat–Shamir transformation
and STARK-specific event coverage remain in Soundness.

## Components and boundaries

| Layer | Source owners | Responsibility |
| --- | --- | --- |
| Algebra and FRI | [Mathematics](Mathematics/FRI/Multiround_Fold_Soundness.thy), [polynomial algebra](Mathematics/Polynomial/Constraint_Composition_Algebra.thy) | Degree, evaluation, agreement, distance, folding and counting bounds without the concrete hash model. |
| Deterministic evidence and Merkle reduction | [Lookup_Path_Collision](Evidence/Lookup_Path_Collision.thy), [Merkle_Collision_Reduction](CryptHOL/Merkle_Collision_Reduction.thy) | Extract a collision from inconsistent certified openings; connect certificates to oracle execution and bound added interactions. |
| Probability, replay and accounting | [Native_State_Interface](Probability/Native_State_Interface.thy), [Replay_Reduction](Probability/Replay_Reduction.thy), [Adaptive_Replay_Reduction](CryptHOL/Adaptive_Replay_Reduction.thy), [Stateful_Oracle_Accounting](CryptHOL/Stateful_Oracle_Accounting.thy) | Native execution, projection/support/observation transport, private mixtures, replay and query-cost certificates. |
| Protocol and completeness | [Stark](Core/Stark.thy), [Completeness_Verifier](Completeness/Completeness_Verifier.thy) | Concrete prover/verifier behavior and the honest-valid-trace execution proof. |
| Concrete FS and composition | [FS_Adaptive_Staged_Embedding](Soundness/FS_Adaptive_Staged_Embedding.thy), [Stark_Soundness_Composition](Soundness/Stark_Soundness_Composition.thy), [FS_Soundness_Assembly](Soundness/FS_Soundness_Assembly.thy) | Compile the concrete adversary, establish actual event coverage and instantiate/combine component bounds. |

Independent libraries do not acquire a STARK locale merely to reuse a concrete
proof. Conversely, concrete clients must discharge their authentication, domain,
chronology, cache and parameter premises; these are not hidden in a generic API.
Some historical qualified names remain despite changed physical ownership.

## Native execution model

[Native_State_Interface](Probability/Native_State_Interface.thy) provides small
state combinators over `'s ⇒ ('a × 's) spmf`. Native PMFs sample total values;
SPMF missing mass records execution failure. The historical `Prob_Monad`
namespace names this thin interface, not an old custom monad implementation.

`real` carries event probabilities and error bounds; native `ennreal` integrals
carry nonnegative observations and potentials. Success-only scores assign zero
to failure. An observation that inspects failure must instead retain its explicit
failure reward; success-event equality alone cannot justify its transport.

[Cached_Oracle](Probability/Cached_Oracle.thy) supplies the generic cache step.
Concrete typed hash inputs, transcript absorption and challenge/query sampling
are instantiated in Core and Soundness. A cached query returns the stored value;
a fresh query samples and extends the cache. Query-index bounds retain exact
modulo-fiber counts, including unequal fibers when divisibility fails.

[FS_Native_Execution](Soundness/FS_Native_Execution.thy) executes adversaries as
CryptHOL GPVs. `fs_query_bound` retains finite private-sampling support and its
syntactic continuation restriction. Its needed interaction-bound implications
are proved; native interaction bounds do not silently enlarge the adversary class.

## Algebra, FRI and authentication

The mathematical libraries supply affine reconstruction, paired folding,
deterministic multiround agreement/residual bounds, evaluation-code distance and
counting contracts.
[Dyadic_Arithmetic](Mathematics/Dyadic_Arithmetic.thy) and
[Modulo_Arithmetic](Mathematics/FRI/Modulo_Arithmetic.thy) also own the shared
round/degree schedule and sampler arithmetic. Concrete domain/table bridges in
Soundness establish that the accepted execution meets those contracts.

A conceptual table or a compatible partial assignment is not automatically an
authenticated opening. [Lookup_Path_Transport](Evidence/Lookup_Path_Transport.thy)
and [Lookup_Path_Collision](Evidence/Lookup_Path_Collision.thy) reason about actual
cache certificates. Inconsistent certified openings to the same root and position, with equal-length
paths, produce two distinct hash inputs with equal cached output under the explicit
encoding/path premises. The execution reduction obtains these certificates from
supported oracle runs. Collision postprocessing adds no oracle query; validating
paths has its own explicit interaction cost.

These generic results do not remove the concrete proof obligations that an
accepted STARK transcript supplied those paths and that its domain/table indices
and values match. Those obligations remain in the recorded-opening, conceptual
agreement and conditioned execution layers.

## FS attack to the compiled experiment

```mermaid
flowchart TD
  P["FS program P; syntactic cap Q"] --> T["Private-mixture strategies T"]
  T --> C["Compiled staged experiment"]
  C --> E["Actual oracle events and mathematical failures"]
  E --> B["Component bounds and event ledger"]
  B --> F["Bound for original FS attack"]
  F --> O["Parameter fallback and selected cutoffs"]
```

[FS_Adversary_Model](Soundness/FS_Adversary_Model.thy) defines
`fs_security_experiment P`: run `fs_run P`, transfer its returned transcript to the
verifier, then run `ro_verify_monad`. Its success probability at
`adversary_initial_state` is `fs_acceptance_probability P`.

[FS_Private_Randomness_Normalization](Soundness/FS_Private_Randomness_Normalization.thy)
proves an exact native PMF mixture over fixed private-sampling strategies, together
with their supported fixedness and query-cap properties. The strategy remains
adaptive to oracle replies. A single fixed strategy is not identified with the
original randomized adversary.

[FS_Adaptive_Staged_Embedding](Soundness/FS_Adaptive_Staged_Embedding.thy) owns
`fs_compile_replay A T`, the plain compiled experiment and its private mixture.
The witnessed experiment additionally returns the first-root/query evidence used
by concrete authentication and chronology arguments.

The correspondence composes `fs_normalize_security`, native replay elimination,
`fs_compile_replay_observation`, and the compiled-mixture acceptance equality.
The fixed-strategy observation can inspect failure, returned data and state,
but must ignore the final residual `PTranscript`. Acceptance transport satisfies
that condition. [Replay_Reduction](Probability/Replay_Reduction.thy) then lifts
uniform fixed-strategy bounds to the original private mixture.

## Query costs and supported evidence

[FS_Replay_Allowance](Soundness/FS_Replay_Allowance.thy) gives the staged callback
allowances and proves them from fixedness and the syntactic cap.
[FS_Probability_Accounting](Soundness/FS_Probability_Accounting.thy) separately
charges one original producer execution plus the verifier through
`fs_direct_hash_budget Q = Q + ro_verifier_hash_query_budget`.

These costs describe different executions. Compiled final collision/initial-target
charges use proved observation correspondence; residual charges use their own
supported-event comparison. Prefix, first-root, builder and query-phase costs
retain their actual decompositions, cache caps and chronology obligations.

`lc_program` logging certificates connect actual programs to generic range,
fixed-target, relation-transition and collision budgets. The concrete verifier
and security certificates live beside their definitions/budgets in
[Verifier_Budgets](Soundness/Staged_Security_Experiment_RO_Verifier_Budgets.thy).
The weighted logging owner remains a compatibility import. A cost certificate
does not itself establish an authentication fact or imply losslessness.

Projection contracts establish equality of projected full distributions and
preserve final states. Returned-value events use the projected predicate; they
are not treated as final-state events.
Supported witnesses are obtained from their actual execution contracts, rather
than reconstructed from erased data without preimage evidence.

## Event coverage and final composition

[Stark_Soundness_Composition](Soundness/Stark_Soundness_Composition.thy) proves
`stark_acceptance_components` from a supported accepting execution. It applies
the actual builder/verifier extension, prefix preservation and
`ro_mca_acceptance_classification`. The ten-event ledger has a proved cover and
uses a union bound; events need not be disjoint or independent.

| Event family | Existing component proof |
| --- | --- |
| Final collision | `fs_compiled_final_collision` |
| Trace first-root target | `fs_first_root_security_bound` |
| Composition prefix target | `fs_compiled_composition_prefix_bound` |
| Clean builder Merkle target | `wp_ro_absorb_checked_staged_security_clean_builder_merkle_target_hit_bound` |
| Trace/composition bad challenges | `fs_compiled_trace_security_bad`, `fs_compiled_composition_security_bad` |
| Query-phase builder target | `fs_compiled_query_phase_bound` and the actual builder-head event comparison |
| False-statement decoded agreement | `fs_compiled_first_root_alpha_security` |
| Initial-state target | `fs_compiled_initial_target` |
| Clean mathematical residual | `fs_accounting_compiled_clean_residual` |

[FS_Soundness_Assembly](Soundness/FS_Soundness_Assembly.thy) composes these actual
proofs. Its common builder/initial/residual bounds and seven varying charges are
explicitly supplied to `stark_component_bound`. Supplying a budget is not a
substitute for proving that its event is covered and charged.

The active first-root route goes through `fs_compiled_first_root_nonempty_bound`,
`fs_first_root_nonempty_soundness` and `fs_first_root_soundness`.
The fallback preserves the existing prefix/coarse accounting when the improved
parameter regime fails; zero-round cases keep their original treatment.
[FS_Optimized_Soundness](Soundness/FS_Optimized_Soundness.thy) finally instantiates
the uniform bound at the existing `fs_optimal_cutoffs` definition. No tighter bound
or additional cutoff-optimality theorem follows from rearranging this proof.

## Restored applications and deterministic execution

The certified square application has trace length 1024, scale 64 and 640 query
repetitions in the existing 192-bit field. Its validity theorem identifies
`exists_valid_trace` with `z = a^(2^1023)`. The ordinary and optimized concrete
soundness theorems give acceptance at most `2^-137` under the original syntactic
cap `fs_query_bound (2^20) P`. Exact arithmetic and the separate cutoff proof
certify the selected pair `(10581,10581)`. Older numerical security endpoints are
not separate supported results.

`Square_Sequence_192_RO_Completeness` proves acceptance one for the actual
absorbing-RO honest experiment. The proof uses native hash-only shadow programs,
actual builder outcomes, Merkle openings, chronological verifier replay and
proved no-failure/losslessness. The existing generic completeness theorem concerns
a different pure-concat execution; it is not used as a substitute for this
whole-experiment argument. Restored replay contracts occupy downstream theories,
leaving the original generic proof sources unchanged.

`Stark_Execution` is a separate leaf session. Its pure instruction interpreter is
executable; PMF/SPMF values are not enumerated at runtime. Native correspondence
covers return, bind, state operations, failure and the whole result/final-state
PMF. Consistent-cache erasure connects cached and direct fixed-hash execution;
the inconsistent-cache counterexample remains explicit. No random-oracle
security claim is transferred to SHA-256 by this equality.

The GF(5) and prime192 fixtures retain their encodings, counters, transcript order
and rejection behavior. The prime192 runtime uses the historical 32-value,
scale-4, eight-query workload and a separately certified explicit generator. The
published security profile retains its choice-defined field generator. These
executions and parameters are not identified.

## Reading and validation boundaries

[REDUCTION.md](REDUCTION.md) gives current source-directory measurements and
describes how the source footprint changed during the earlier reduction.
[ROOT](ROOT) and [Evidence/ROOT](Evidence/ROOT) show session ownership.

The normal build checks the retained generic and concrete results and execution
correspondences across twelve daily sessions, using current stored results where
available. `Stark` retains `Stark_Core` as its parent and needs no TeX. When the
separate execution session is processed, it generates and compiles both SML
modules and runs the included GF(5) checks; the standalone prime192 runtime suite
is a separate activity. [tools/run-stark-execution.sh](tools/run-stark-execution.sh)
performs that standalone check for both examples, including their Python fixture
comparisons, using native SML exports and Isabelle's bundled Poly/ML. Persistent
exports make it usable after a cache-hit build without loose generated code.

[Publication/ROOT](Publication/ROOT) adds an optional `Stark_Publication` session
outside the daily [ROOTS](ROOTS). Its `Berlekamp_Zassenhaus` parent permits native
document selection of all 347 local publication theories. The explicit command
`isabelle build -d . -D Publication` generates the proof PDF, excluding the 13
execution theories. An invalidated publication session replays the imported
Core and downstream closure; unchanged publication results can be reused.

The publication session imports existing theories and has no proper theories,
so its generated `session.tex` is empty. Its template and explicit Soundness
input list cover the selected theories. Changes to that inventory require
updates to the ROOT selection and LaTeX inputs.

[Publication_Manifest](Soundness/Publication_Manifest.thy) checks thirteen selected
statements and their expected exported premises, hidden hypotheses, residual
constraints, proof oracles and skipped proofs. A separate `export -n` retrieves
the manifest and imported-axiom inventory without another build. The axiom
inventory describes the imported environment, not minimal per-theorem axiom use.

The older source-audit scripts, fixtures and checking carriers are absent from
this snapshot. Their historical results do not establish a fresh check of the
current sources, and the normal build does not replay those removed checks.
See [REPRODUCING.md](REPRODUCING.md) for the available workflow and the distinction
between local validation, standalone runtime tests and independent reproduction.
[VALIDATION.md](VALIDATION.md) records the release-preparation run and its
external dependency-cache reuse.
The development makes no zero-knowledge, QROM or concrete-hash hardness claim.
