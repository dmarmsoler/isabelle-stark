# Changelog

## Unreleased

Changes since public snapshot
[`181902b`](https://github.com/dmarmsoler/isabelle-stark/tree/181902b60a933def653274ed0a87a1a0be3b73b1).

- **Probability interfaces and imports.** The proof development now uses
  Isabelle's PMF/SPMF types and CryptHOL. Direct imports of `Prob_Dist` need
  updating because `Core/Prob_Dist.thy` was removed. `Core/Prob_Monad.thy`
  forwards to `Evidence_Probability.Native_State_Interface`, where a state
  computation has type `'s ⇒ ('a × 's) spmf`. Downstream proofs that use the
  old `dist` type or state-monad typedef may need porting. The adversary model
  retains its explicit finite-support restrictions. [Compatibility import](Core/Prob_Monad.thy) · [Native state interface](Probability/Native_State_Interface.thy)
- **Cutoff optimization.** The new cutoff selection minimizes the first-root
  error bound over all natural trace and composition cutoff pairs. Isabelle
  certifies the selected pair `(10581,10581)` for the published square profile
  and its `2^20` oracle-query cap. The previous public snapshot already
  certified the false-endpoint acceptance bound of `2^-137` under that cap.
  [Global comparison](Soundness/FS_Cutoff_Optimality.thy#L321) · [Concrete cutoff theorem](Soundness/FS_Square_Optimized.thy#L635)
- **Executable companions.** The deterministic execution session generates
  SML for GF(5) and prime192, with native correspondence proofs and a
  standalone runner for both examples and their Python fixture comparisons.
  The prime192 demo uses 32 trace values, scale 4 and eight queries. The
  published random-oracle soundness profile uses 1024 trace values, scale 64
  and 640 query repetitions. [Execution guide](Execution/README.md) · [Publication profile](PUBLICATION.md#supported-profile)
- Separate reusable algebra/FRI, evidence, probability and oracle-accounting
  libraries into their own sessions. Simplify concrete soundness clients and
  make the FS reduction and composition interfaces explicit.
- Separate daily proof checking (`isabelle build -D .`) from native proof-PDF
  generation (`isabelle build -d . -D Publication`).
- Document the exact AFP archive and checksum, version-neutral software
  citation and release-preparation validation in [REPRODUCING.md](REPRODUCING.md)
  and [VALIDATION.md](VALIDATION.md).
