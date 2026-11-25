# Retained development: current size and historical reduction

This page records the current theory footprint and the earlier reduction
checkpoint. The current measurements include the standardized theory headers
added on 18 November 2026.
Local research archives, generated documents and unrelated untracked files are
excluded. Footprint measures source size, not the shortest possible mathematical
proof or the amount of reusable mathematics.

## Current mathematical production

Physical lines include blank lines; nonblank counts exclude whitespace-only
lines. Bytes are exact UTF-8 file bytes. Each theory is counted once by its
physical owner, regardless of historical qualified names. The publication
checking theory is separated from mathematical production.

| Directory / role | Theories | Physical lines | Nonblank lines | Bytes |
| --- | ---: | ---: | ---: | ---: |
| Mathematics: algebra, FRI and counting | 15 | 2,884 | 2,620 | 121,716 |
| Probability: native state, evidence and bounds | 13 | 2,543 | 2,249 | 110,250 |
| Evidence: deterministic cache/path certificates | 4 | 812 | 733 | 38,492 |
| CryptHOL: oracle replay/accounting and Merkle reduction | 5 | 1,335 | 1,231 | 69,599 |
| Core: concrete protocol | 6 | 3,896 | 3,545 | 139,441 |
| Completeness | 7 | 12,652 | 12,350 | 496,741 |
| Bridges: polynomial compatibility | 1 | 22 | 18 | 579 |
| Soundness: mathematical proofs and concrete applications | 289 | 68,599 | 63,933 | 3,053,317 |
| Examples: fields and square workload | 6 | 1,316 | 1,156 | 54,971 |
| Execution: native correspondence and executable instances | 13 | 1,817 | 1,553 | 78,235 |
| **Mathematical production** | **359** | **95,876** | **89,388** | **4,163,341** |
| Publication checking theory, physically in Soundness | 1 | 103 | 98 | 5,091 |
| **All retained theory sources** | **360** | **95,979** | **89,486** | **4,168,432** |

The header standardization adds **2,048 physical lines, 1,714 nonblank lines and
52,655 bytes** of metadata. Every theory body remains unchanged; this overhead
does not represent additional proof code or mathematical declarations.

The four independent library directories total **37 theories and 7,574 physical
lines**. Soundness still owns the concrete accepted-execution, authentication,
transcript/domain, adversary compilation and event-accounting obligations. Its
size does not imply that every remaining proof belongs in a generic library.
[ARCHITECTURE.md](ARCHITECTURE.md) identifies the shared contracts and concrete
responsibilities.

The Soundness directory as a whole contains 290 theories and 68,702 physical
lines, including the one checking theory. These source totals exclude checking
scripts, runtime ML/Python support and fixtures, build configuration, reports,
binary PDFs and historical evidence. Current declaration/parser/import-edge
counts are not inferred from line counts or copied from an older capture.

## Current retained scope

Both principal generic results remain part of the build:

- [Generic completeness](Completeness/Completeness_Verifier.thy):
  `Completeness_Verifier.verification.completeness`.
- [Generic optimized soundness](Soundness/FS_Optimized_Soundness.thy):
  `FS_Optimized_Soundness.soundness.fs_optimized_soundness`.

The build now also includes the certified square application, actual honest
absorbing-RO completeness, separate cutoff-optimality guarantees and the ordinary
and optimized concrete `2^-137` endpoints. The cutoff proofs compare the complete
existing error family against every natural cutoff pair and certify the selected
pair `(10581,10581)`. Earlier separate 128/135-bit security endpoints remain
historical; shared 135-labelled arithmetic is still a required dependency.
[PUBLICATION.md](PUBLICATION.md) gives the exact profile, premises and limits.

Before the header update, all 305 theories from the reduction checkpoint
were byte-identical. The 55 added theories then contributed
10,344 physical lines, 9,290 nonblank lines and 482,989 bytes. They comprise six
example theories, 35 mathematical Soundness application/cutoff/honest-RO theories,
13 execution theories and the publication checker. These are pre-header recovery
figures; the subsequent header standardization changes only leading metadata.
This additive recovery comparison is not evidence of proof shortening or a newly
tightened security bound.

Native PMF/SPMF execution and the thin state interface remain authoritative.
There is no custom finite-distribution/state-monad typedef, probability-scalar
implementation or legacy conversion/reification foundation in the retained
build. The original adversary sampling-support and syntactic query restrictions
remain explicit. The model retains typed domain-separated field-valued random
oracles, cached-query consistency, fresh sampling, private randomness,
transcript processing, final states, failure and exact modulo-fiber sampling.

Generic Merkle reduction and algebra/FRI libraries are instantiated by concrete
proofs. The concrete FS compiler is not a universal transformation theorem for
arbitrary protocols. The deterministic companion is a separate build leaf; its
fixed-hash/cache correspondence does not transfer random-oracle soundness to
SHA-256, and its prime192 runtime uses a different, smaller workload.

## Current checking boundary

The normal `isabelle build -D .` checks twelve local sessions, reusing current
successful session results where available. The publication theory checks the
thirteen selected statements, including expected exported premise counts and
absence of hidden hypotheses, residual flex-flex constraints, proof oracles and
skipped proofs. Generic locale assumptions remain premises. A subsequent
`isabelle export -n` extracts the stored statements and imported-axiom inventory
without another proof build. The axiom inventory describes the imported
environment; it is not a minimal per-theorem axiom-use certificate.

The daily build requires no TeX and does not regenerate the proof PDF. The
optional `isabelle build -d . -D Publication` selects a separate native document
session, rendering all 347 local publication theories and excluding the 13
execution theories. This configuration changes no theory bodies or source-size
totals above. Its ROOT/template/input list are separate build configuration,
not extracted proof code.

Keeping `Stark_Core` as the daily Stark parent preserves its heap reuse. An
invalidated optional publication session replays Core and downstream theories;
unchanged results can be reused. Earlier isolated trials measured 7m14s for the
old daily proof/PDF layout and 17m18s for an earlier-parent Stark variant. Those
single-trial timings concern the previous configurations, not the current
optional session.

When the execution theories are processed, they generate and compile both SML
modules and run the included GF(5) checks. The standalone prime192 runtime suite
is an `external_file`, so the normal build does not execute it. The separate
[runtime runner](tools/run-stark-execution.sh) runs both examples' complete
standalone suites and Python fixture comparisons using persistent SML exports.
Cache-hit builds need not rerun those operations or recreate loose generated
files. [REPRODUCING.md](REPRODUCING.md) states the exact proof, export, report and
runtime scopes, and [VALIDATION.md](VALIDATION.md) records the release-preparation
checks. The runner and documentation additions do not change the theory-source
measurements above.

The older source/provenance auditor, fixture registry and checking carriers are
not supplied by the current snapshot. The normal build does not replay them,
and this page does not assert a current fingerprint or historical-retirement
audit. Source measurements and byte comparisons are separate from kernel proof
checking. Local build success is also distinct from clean-machine reproduction,
external implementation fidelity and a fresh replay of historical proofs.

## Historical reduction

The 305-theory checkpoint predates the recovered applications, cutoff guarantees
and execution component described above. The measurements compare the source
trees before and after that reduction.

| Source scope | Theory files before → after | Physical lines before → after | Physical delta |
| --- | ---: | ---: | ---: |
| All theory sources | 321 → 305 | 110,858 → 83,587 | −27,271 |
| Soundness subset | 267 → 254 | 86,591 → 59,749 | −26,842 |

Whole-tree nonblank lines changed 105,169 → 78,482 and bytes
4,808,887 → 3,632,788. Twenty old theory files were removed and four added.
These figures combine proof shortening, ownership changes and retirement;
they are not 27,271 lines of shortened proofs or new library extraction.

| Historical source-change category | Theory files | Physical delta | Nonblank delta | Byte delta |
| --- | ---: | ---: | ---: | ---: |
| Deleted old theories | 20 | −6,709 | −6,134 | −394,818 |
| Added theories | 4 | +892 | +805 | +41,802 |
| Modified surviving theories | 160 | −21,454 | −21,358 | −823,083 |
| Unchanged theories | 141 | 0 | 0 | 0 |
| Net | −16 | **−27,271** | **−26,687** | **−1,176,099** |

The resulting checkpoint had 305 theories, 83,587 physical lines,
78,482 nonblank lines and 3,632,788 bytes. Its report recorded 3,519 mathematical
declaration groups, 5,104 parser command groups and 640 normalized local import
edges. Those parser/declaration/graph counts are historical reported evidence,
not newly recomputed counts for the current development.

## Reported historical checking and provenance

The checkpoint report recorded the following checking footprint. These files
and totals are not asserted to be present in the current snapshot, and they
were not recounted as part of the current source measurement.

| Historical declared-input category | Files | Physical text lines | Nonblank text lines | Bytes |
| --- | ---: | ---: | ---: | ---: |
| Mathematical production | 305 | 83,587 | 78,482 | 3,632,788 |
| Checking tools | 86 | 17,277 | 16,521 | 1,402,420 |
| Build/audit configuration | 6 | 12,370 | 12,362 | 1,757,624 |
| Fixtures and provenance | 1,291 | 619,456 | 616,632 | 92,352,319 |
| Total declared inputs | **1,688** | **732,690** | **723,997** | **99,145,151** |

That report counted 499 binary/compressed fixture files by bytes rather than
text lines and described an 81-entry audit registry. It reported preservation
of 6,034 theorem/sort fingerprints, 25,459 semantic signatures, the selected
typed results, the 305-source inventory and the 640-edge graph. Its historical
12,444-entry fixture classifications were 11,555 unchanged specifications,
622 representation translations and 267 retired implementation specifications.
These are attributed reports from that checkpoint, not fresh validation of
those captures or a claim that representation-dependent types never changed.

The same report described the native-law simplification of
`card_modulo_residue_preimage` from 125 to 23 source lines, a saving of
102 physical/nonblank lines and 3,051 bytes. It also reported one normal build
passing in 837.267 seconds with 1,688 stable input hashes, ten successful session
records and 305 matching theory-source digests. These are historical timings
and checking results, not the latest run of the current twelve-session build.

Historical optional APIs and validation carriers were retired during earlier
reductions; not all old library APIs remain backward compatible. The current
retained scope is the one stated above and in the present source/manifest,
rather than the earlier checkpoint's exclusion of numerical and optimality
results. See [README.md](README.md) for the current entry points and commands.
