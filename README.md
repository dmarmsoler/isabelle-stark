# Isabelle/STARK: Mechanized Soundness for a STARK-Style Protocol

This Isabelle/HOL development proves honest completeness and query-bounded
soundness for a STARK-style protocol with adaptive, privately randomized
Fiat–Shamir transcript producers. Native PMFs/SPMFs and CryptHOL model probability
and oracle interaction; a separate deterministic companion provides executable
prover/verifier instances.

For fixed square-sequence endpoints in the certified 192-bit field, incorrect
endpoints have acceptance probability at most `2^-137` for every modeled
producer satisfying `fs_query_bound (2^20) P`. The profile has trace length
1024, scale 64 and 640 query repetitions. Correct endpoints have honest acceptance
probability one in the same final absorbing verifier.

## Main results

- [Generic completeness](Completeness/Completeness_Verifier.thy):
  `verification.completeness` gives zero execution-failure probability under
  honest trace validity and the enclosing locale assumptions. The separate
  [honest RO theorem](Soundness/Square_Sequence_192_RO_Completeness.thy) proves
  acceptance one for the actual absorbing-RO square experiment.
- [Generic optimized soundness](Soundness/FS_Optimized_Soundness.thy):
  `soundness.fs_optimized_soundness` combines a false statement and
  `fs_query_bound Q P` with the locale assumptions to bound acceptance by
  `fs_optimized_parameter_error N Q`. It instantiates the
  [first-root soundness theorem](Soundness/FS_First_Root_Soundness.thy).
- [Cutoff guarantees](Soundness/FS_Cutoff_Optimality.thy): the optimized error
  is no larger than the complete first-root error at any natural cutoff pair.
  The [concrete optimization](Soundness/FS_Square_Optimized.thy) certifies the
  lexicographically selected pair `(10581,10581)`. This optimizes the existing
  upper-bound family, not actual attack probability or protocol parameters.
- [Concrete ordinary](Soundness/FS_Square_192_137.thy) and
  [optimized](Soundness/FS_Square_Optimized.thy) square endpoints certify the
  `2^-137` bound under the original incorrect-endpoint and query-cap premises.

The [thirteen-statement claim map](PUBLICATION.md#thirteen-statement-claim-map)
lists the selected publication interfaces. The build-checked
[Publication_Manifest](Soundness/Publication_Manifest.thy) exports their typed
statements, explicit premises and trust information. Generic locale assumptions
remain premises; the concrete interpretation discharges its field, domain and
workload obligations. Separate 128/135-bit security endpoints are historical;
some 135-labelled arithmetic remains a required dependency.

## Architecture and repository layout

The four proof components are algebra/FRI, Merkle authentication, Fiat–Shamir
and concrete composition. Shared evidence, probability and accounting libraries
support them. The actual FS compiler and STARK event-cover proof remain
protocol-specific; [ARCHITECTURE.md](ARCHITECTURE.md) explains the boundaries.

[Native_State_Interface](Probability/Native_State_Interface.thy) provides thin
state combinators over `'s ⇒ ('a × 's) spmf`. PMFs sample total values, SPMFs
represent computations with failure, and CryptHOL GPVs express oracle
interaction.

| Path | Contents |
| --- | --- |
| [Mathematics/](Mathematics/) | Independent algebra, evaluation codes and FRI agreement/counting bounds |
| [Evidence/](Evidence/) | Deterministic certificates, lookup paths and collision extraction |
| [Probability/](Probability/) | Native state, observation, replay and probability-bound interfaces |
| [CryptHOL/](CryptHOL/) | Oracle execution, replay, accounting and generic Merkle reduction |
| [Core/](Core/) | Channels, Merkle programs, field example and protocol definitions |
| [Bridges/](Bridges/) | Polynomial-library compatibility |
| [Completeness/](Completeness/) | Generic honest completeness of the core execution |
| [Soundness/](Soundness/) | Concrete execution evidence, FS reduction/composition, bounds and honest RO completeness |
| [Examples/](Examples/) | GF(5) instance, prime-field certificates and square workload |
| [Execution/](Execution/) | Deterministic interpreter, native correspondence and executable instances |
| [ROOT](ROOT), [Evidence/ROOT](Evidence/ROOT), [ROOTS](ROOTS) | Twelve daily proof sessions |
| [Publication/](Publication/) | Optional native proof-document session and template |

## Executable companion

The companion supplies GF(5) and prime192 generated SML instances with
whole-outcome native correspondence, including failure and final states.
Cache erasure retains its cache-consistency premise. Fixed-hash execution is
not identified with the random-oracle distribution.

The prime192 runtime uses trace length 32, scale 4, eight queries and a separately
certified explicit generator 23. The published security profile uses
1024/64/640 and its choice-defined generator. These instances and guarantees
are distinct. See [execution and runtime coverage](REPRODUCING.md#execution-and-runtime-coverage)
for the session checks and standalone workflow. To run both generated examples,
their runtime assertions and Python fixture comparisons:

```sh
tools/run-stark-execution.sh
```

The runner also supports `--example gf5` and `--example prime192`.

## Requirements and checking

- Isabelle2025-2.
- AFP snapshot `afp-2026-08-07`, installed as an Isabelle component.
- For standalone runtime checks: Bash and Python 3; the runner uses Isabelle's
  bundled Poly/ML.
- For the optional proof PDF: `latexmk` and Isabelle's configured LuaLaTeX toolchain.
- For authored reports: `latexmk`, PDFLaTeX, BibTeX and their document packages.

[REPRODUCING.md](REPRODUCING.md#requirements) gives the pinned AFP download,
SHA-256 checksum and component-registration commands.

With the Isabelle launcher on `PATH`, run from the repository root:

```sh
isabelle build -D .
```

This checks all twelve daily sessions without requiring TeX or regenerating the
proof PDF. To generate [output/document.pdf](output/document.pdf), run the
separate native publication build:

```sh
isabelle build -d . -D Publication
```

The optional session selects 347 local theories, all rendered through Isabelle's
generated LaTeX; the 13 execution theories remain outside the proof PDF. It is
absent from [ROOTS](ROOTS), so routine builds retain the `Stark_Core` parent heap.
[REPRODUCING.md](REPRODUCING.md#optional-native-proof-document) explains its extra
replay cost.

After the daily proof build, export the thirteen-statement manifest without another build:

```sh
stark_manifest_dir=$(mktemp -d)
isabelle export -n -d . -O "$stark_manifest_dir" \
  -x '*Publication_Manifest:publication/*' Stark
printf 'Manifest exports: %s\n' "$stark_manifest_dir"
```

The export contains `manifest.txt` and `imported-axioms.txt`. The latter is an
imported-environment inventory, not a minimal per-theorem axiom certificate.
See [REPRODUCING.md](REPRODUCING.md) for proof checking, statement exports and
document generation.

## Reading guide

1. [PUBLICATION.md](PUBLICATION.md): claims, assumptions and theorem map.
2. [ARCHITECTURE.md](ARCHITECTURE.md): component responsibilities and proof roadmap.
3. [Core/Stark.thy](Core/Stark.thy) and
   [Native_State_Interface](Probability/Native_State_Interface.thy): protocol and native execution.
4. [Completeness_Verifier](Completeness/Completeness_Verifier.thy) and
   [actual honest RO acceptance](Soundness/Square_Sequence_192_RO_Completeness.thy).
5. [FS_Adversary_Model](Soundness/FS_Adversary_Model.thy),
   [FS_Adaptive_Staged_Embedding](Soundness/FS_Adaptive_Staged_Embedding.thy) and
   [FS_Replay_Allowance](Soundness/FS_Replay_Allowance.thy): original attack,
   compiled experiment, correspondence and sufficient query costs.
6. [FS_First_Root_Soundness](Soundness/FS_First_Root_Soundness.thy),
   [FS_Optimized_Soundness](Soundness/FS_Optimized_Soundness.thy) and
   [FS_Cutoff_Optimality](Soundness/FS_Cutoff_Optimality.thy).
7. [FS_Square_192_137](Soundness/FS_Square_192_137.thy) and
   [FS_Square_Optimized](Soundness/FS_Square_Optimized.thy): certified application.

## Related work and contribution

This project connects ideas from several lines of research:

- [Interactive Oracle Proofs](https://eprint.iacr.org/2016/116),
  [FRI](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ICALP.2018.14)
  and the [original STARK paper](https://eprint.iacr.org/2018/046) provide the
  foundations: checking selected parts of a proof, testing whether data is
  close to a low-degree polynomial, and proving computations transparently.
- Garreta, Mohnblatt and Wagner's
  [simplified FRI soundness proof](https://eprint.iacr.org/2025/1993) and the
  [simple-rbr-fri Lean project](https://github.com/zksecurity/simple-rbr-fri)
  are closely related to the mutual correlated agreement (MCA) reasoning
  used here. The Lean project formalizes round-by-round soundness and perfect
  completeness; its [status description](https://github.com/zksecurity/simple-rbr-fri#status)
  notes that a supporting instantiation lemma remains unformalized.
- [WHIR](https://eprint.iacr.org/2024/1586) develops related polynomial
  proximity tests with fast verification and supplies supporting mathematics
  referenced by the simplified FRI formalization.
- [Block et al.](https://eprint.iacr.org/2023/1071) analyze the security of
  FRI and related protocols after applying Fiat–Shamir.
  [Block and Tiwari](https://eprint.iacr.org/2024/1161) examine how concrete
  parameter choices affect provable and conjectured security.
- [ArkLib](https://github.com/Verified-zkEVM/ArkLib) develops reusable Lean
  infrastructure for assembling and verifying proof systems, with work on
  FRI, Merkle commitments and Fiat–Shamir.
- [Bailey and Miller](https://eprint.iacr.org/2023/656) mechanize soundness
  proofs for six pairing-based SNARKs, including Groth16, in Lean.
- The [Cairo encoding](https://arxiv.org/abs/2109.14534) and
  [S-two AIR](https://arxiv.org/abs/2606.04311) verification projects prove
  that algebraic constraints correctly describe Cairo program execution.
- [VCVio](https://eprint.iacr.org/2024/1819) provides Lean proofs about
  oracle computations and Fiat–Shamir for sigma protocols.
- [CryptHOL](https://eprint.iacr.org/2017/753) provides Isabelle infrastructure
  for probabilistic games and cryptographic security proofs. This development
  uses CryptHOL's GPV/oracle infrastructure alongside Isabelle's PMF/SPMF libraries.

Isabelle/STARK's distinctive contribution is a machine-checked connection
between the meaning of a computation, honest acceptance and a concrete bound
on accepting a false result, all tied to the same final verifier. The proofs
connect FRI reasoning to Merkle checks and transcript-dependent challenges,
and handle adaptive prover choices, private randomness, repeated oracle calls
and bias in query sampling.

This integration yields the square-sequence guarantee stated above, with the
field and domain obligations and the numerical probability bound proved in
Isabelle. It also provides reusable proofs connecting adaptive Fiat–Shamir
execution to the staged soundness analysis. The [report](report/main.pdf)
gives a more detailed comparison; [PUBLICATION.md](PUBLICATION.md) states the
precise guarantees and their scope.

## Acknowledgements

Parts of this research were carried out using OpenAI's **ChatGPT for Academic Researchers** programme.

The formalization work uses the [Isabelle PIDE MCP server](https://github.com/kappelmann/isabelle-pide-mcp). Special thanks to Kevin Kappelmann for his generous support in answering questions about the MCP server.

Parts of the soundness proof, in particular the MCA approach, were inspired by [zkSecurity's simple-rbr-fri project](https://github.com/zksecurity/simple-rbr-fri). Thanks to Yoichi Hirai for providing a helpful overview of that work.

## License

This repository is distributed under the BSD-3-Clause license. See [LICENSE](LICENSE).
