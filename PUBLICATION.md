# Publication profile and mathematical scope

This page describes the current native publication interfaces and their exact
mathematical scope. The normal Isabelle build checks the retained results and
the thirteen-statement manifest. A separate no-build export retrieves the typed
statements and imported-axiom inventory. Report typesetting is a separate check;
see [REPRODUCING.md](REPRODUCING.md) for the workflow and its assurance limits.

## Supported profile

The one supported concrete security profile is the square workload over the
certified prime field of cardinality

```text
3531942672373065915328229302366199208109272268385770536961
```

For fixed field endpoints `a,z`, the workload equation is `z = a^(2^1023)`.
Its trace has 1024 values (1023 squarings), scale 64, powers parameter 2 and
640 query repetitions. The evaluation domain has 65536 points; the transition
query space has 65472 indices. The original adaptive/private FS producer has
syntactic cap `2^20`.

- A correct endpoint is accepted by the specified honest random-oracle
  experiment with probability one. The correct endpoint is its sole public
  premise; no all-state honest callback budget-fit claim is added.
- An incorrect endpoint has acceptance probability at most `2^-137` for every
  producer satisfying `fs_query_bound (2^20) P`. These are the two concrete
  endpoint premises; field/domain/workload obligations are discharged by the
  concrete interpretation.
- The complete generic optimized error is no larger than the first-root error
  at every natural cutoff pair. For this fixed profile and cap, the selected
  lexicographically least pair is `(10581,10581)`.

Earlier 128/135-bit results are not separately supported publication profiles.
Their shared arithmetic prerequisites may remain where the 137-bit proof needs
them. Cutoff optimality concerns this existing upper-bound family, including
fallbacks; it is not tightness against attacks or optimal protocol parameters.

## The native model and reduction

PMFs provide total sampling, SPMFs execution with failure, and CryptHOL GPVs
explicit oracle interaction. Ordinary state uses the thin interface
`'s => ('a * 's) spmf`. No old custom distribution/state-monad typedef or legacy
reification foundation is restored.

The oracle remains typed, domain-separated, lazy, cached and field-valued.
Private samplers retain finite support at the adversary restriction.
`fs_query_bound` bounds every continuation and repeated queries count again.
The necessary native interaction-bound implications are proved, not assumed to
be equivalences of adversary classes. Public endpoints are fixed before the
experiment. This is a classical model, not QROM or adaptive-statement security.

The proof connects the original FS attack to a native private mixture of
compiled staged experiments. Fixed-strategy observation correspondence ignores
the residual `PTranscript`; acceptance meets that condition. Actual supported
acceptance is covered by ten bad-oracle/mathematical events and their actual
component proofs. A finite union bound does not require event independence.

The compiler's sufficient allocation is
`(trace_depth + max_composition_depth + R + 4) Q`, or `664 Q` for this profile.
The direct original-producer-plus-verifier budget is a different execution,
`Q + ro_verifier_hash_query_budget`. Its applicable event charges are transported
through proved correspondences. This does not make cached calls free.
Exact modulo-fiber envelopes retain sampler bias when divisibility fails.

## Thirteen-statement claim map

[Publication_Manifest](Soundness/Publication_Manifest.thy) exports actual typed
propositions, sorts, explicit premises and trust information for these roles:

| Claim | Selected theorem |
| --- | --- |
| Workload is the endpoint equation | `square_192_valid_trace_iff` |
| Honest RO acceptance is one | `square_ro_honest_experiment_acceptance_one` |
| Shared final verifier | `soundness.staged_fs_verifier_factorization` |
| Fixed-private-strategy acceptance correspondence | `soundness.fs_compile_replay_acceptance` |
| Private-mixture acceptance correspondence | `soundness.fs_compiled_mixture_acceptance` |
| Sufficient replay allocation | `soundness.fs_replay_total_allowance` |
| Parameterized original-producer bound | `soundness.fs_first_root_soundness` |
| Exact first-root/prefix ledger comparison | `square_fs_first_root_ledger_balance` |
| Certified closed numerical inequality | `square_fs_137_prefix_target` |
| Concrete false-endpoint bound | `square_192_fs_137_incorrect_endpoint` |
| Generic automatic-cutoff bound | `soundness.fs_optimized_soundness` |
| Global comparison with every cutoff pair | `soundness.fs_optimized_parameter_error_le` |
| Concrete endpoint via optimized interface | `square_192_fs_optimized_incorrect_endpoint` |

For the published square profile, the selected trace and composition cutoffs are
`(10581,10581)`. [`square_192_optimized_cutoffs_code`](Soundness/FS_Square_Optimized.thy#L635)

Generic locale predicates remain premises. Empty theorem-oracle lists do not
make HOL axiom-free. The imported axiom inventory is an environment inventory,
not a minimal per-theorem dependency certificate.

## Publications, proof document and runtime

- [Technical report](report/main.tex) and [PDF](report/main.pdf): current model,
  architecture, proof route and the supported profile.
- [Historical CSF source](report/csf-draft.tex) and [rebuilt PDF](report/csf-draft.pdf)
  document an earlier development. The [report README](report/README.md) describes
  its scope.
- [Proof document](output/document.pdf): generated from current Isabelle theory
  text by the optional `isabelle build -d . -D Publication`, using
  [the native template](Publication/document/root.tex). All 347 selected local
  theories use Isabelle-generated LaTeX; the execution companion is excluded.
- Reference papers are linked externally: the
  [FRI Fiat–Shamir analysis](https://eprint.iacr.org/2023/1071) and
  [simplified FRI soundness proof](https://eprint.iacr.org/2025/1993).
  These references are not build dependencies or validation receipts.

The daily `isabelle build -D .` checks twelve sessions and the manifest without
requiring TeX or regenerating the PDF. The separate publication session preserves
daily Core-heap reuse. See
[REPRODUCING.md](REPRODUCING.md#optional-native-proof-document).

The deterministic runtime is separate from the proof PDF and security profile.
Its certified executable generator is 23; the mathematical security generator
remains choice-defined. The large-field runtime fixture uses 32 values/scale4/
8 queries, not 1024/64/640. Fixed-hash/cached-reference correspondence retains
its cache-consistency premise and does not instantiate the random-oracle
soundness theorem with SHA-256 or another concrete hash.
The explicit [runtime runner](tools/run-stark-execution.sh) checks both generated
examples, their runtime assertions and Python fixture comparisons; the normal
proof build does not run the complete standalone prime192 suite. Commands and
requirements are in [REPRODUCING.md](REPRODUCING.md#execution-and-runtime-coverage),
and [VALIDATION.md](VALIDATION.md) records the release-preparation checks.

No zero-knowledge, knowledge-extraction, QROM, fixed-hash hardness, multi-instance
security, separately certified 138-bit bound or full-profile runtime efficiency
claim is made. Fresh isolated reproduction and independent semantic review are
separate release gates, not inherited from historical publication logs.
