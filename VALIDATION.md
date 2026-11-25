# Release validation

Checked on 19 November 2026 using Isabelle2025-2. The source baseline is
`f19a66a0967c84b438a2859e534c576dcb2db490`, with the
uncommitted release-preparation changes described in [CHANGELOG.md](CHANGELOG.md).
No release tag or publication of this update is implied.

All thirteen local sessions, including the optional publication session, were
replayed from a source snapshot using a separate Isabelle profile. No local
project session results were seeded. Eighteen external cache files were copied
independently, checked against their installed Isabelle/AFP owners and native
source/version/options identities, and remained unchanged. This is fresh project
replay with dependency-cache reuse, not a cold AFP build or independent-machine
reproduction.

The tested AFP source is the dated
[afp-2026-08-07 archive](https://isa-afp.org/release/afp-2026-08-07.tar.gz), SHA-256
`809bdc861fa601fb189e1313f3f389301aca718ed0b7a1fbf036eb1388397f7f`.
Its 15,862 regular files match the installed source tree byte-for-byte.

| Check | Result |
| --- | --- |
| Isolated `isabelle build -v -D .` | Exit 0; all twelve normal local sessions freshly replayed; 59:18 elapsed. |
| Isolated `isabelle build -v -d . -D Publication` | Exit 0; thirteenth local session freshly replayed; 21:40 elapsed. |
| Publication manifest | All thirteen statements match the frozen manifest exactly in both builds; all 52 trust observations are zero. |
| Standalone runner | Default both-example run and explicit `gf5`/`prime192` selectors exit 0; bundled 64-bit Poly/ML assertions, frozen transcripts and 29/31 independent encoding/SHA-256 comparisons pass. |
| Runner boundaries | Cache hit with both fixed loose SML files absent succeeds; fresh exports exactly match the unchanged session database. PATH and `ISABELLE` launchers, CLI rejection and seven controlled failure cases pass. |
| Native proof document | 347 theories included exactly once; thirteen execution theories excluded; native TeX matches prior checked output after source-path metadata translation only; no raw-source fallback. All 65 contents links and page-geometry checks pass; eight rendered pages visually reviewed. |
| Authored report | Fresh forced build passes; 86 pages, fresh 22-entry bibliography, no final TeX/BibTeX warnings; five rendered pages visually reviewed. |
| Final workspace `isabelle build -D .` | Exit 0; ordinary workspace cache reused; 23 seconds elapsed. |
| Source preservation | All 360 theories, five ML files and 22 existing execution inputs unchanged. All 394 frozen input hashes/modes stable; no undeclared local build inputs. Index, branch/history, remote configuration and root plan preserved. |

The frozen source-input manifest, excluding the two generated PDFs and this
receipt, has SHA-256
`dd08dfb3f0190c2ecf23faad1a1b7dd2162f292a7f9820c8a3c693061d85aa28`.
It hashes sorted path/NUL/file-SHA-256/NUL/decimal-mode/newline records.

PDF SHA-256 values for the 19 November snapshot:

- [Native document](output/document.pdf), 1,929 pages:
  `e339518919903cce8a5d32a8f80a103e52eaa3da4b16e5fdf1fe2552a6dbf203`.
- [Technical report](report/main.pdf), 86 pages:
  `be498e50b2ed7bfdbabf0685288754d837cefbb9e6e11be062fe4870edbb8d00`.

Proof builds and real runtime invocations passed on their first attempts.
Preparatory source-graph queries needed two compile-only retries; task-local
auditors needed source-path and native document-preference handling fixes.
Their original fixtures were preserved. Before the final workspace build, all
201 original user-store files were unchanged; two logs from a separate Solidity
build had been added outside the release dependency closure and were preserved.

The prime192 runtime uses 32 trace values, scale 4 and eight query repetitions,
separately from the 1024/64/640 security profile. Fixed-hash execution tests do
not instantiate the random-oracle soundness theorem with SHA-256. Mathematical
claims and assumptions remain those in [PUBLICATION.md](PUBLICATION.md);
reproduction commands are in [REPRODUCING.md](REPRODUCING.md).

## 25 November 2026 report and documentation update

After removing the private historical source references, a fresh PDFLaTeX and
BibTeX build produced the 78-page [technical report](report/main.pdf) without
final warnings. The 76 current source paths in the report resolve in the tracked
tree. The normal `isabelle build -D .` passed in 23 seconds using stored session
results. The isolated replay above records the 19 November snapshot.

The current report PDF has SHA-256
`1b669015553826400456ca0b15b1d5eb06a9cadb8996e9105d4f1ead83661be6`.
After clarifying the release notes and checking the new theorem links, the
394 source inputs have SHA-256
`4080d74e8f18c065f32bf2de5def2a700a1767ed95234407e12ebdc75b6fbd14`
using the same manifest format.
