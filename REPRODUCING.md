# Building and checking the current development

The proof build, theorem exports, authored reports and deterministic execution
companion are distinct checks. [PUBLICATION.md](PUBLICATION.md) states the
supported mathematical profile; [ARCHITECTURE.md](ARCHITECTURE.md) maps the proof
components to their source interfaces.
[VALIDATION.md](VALIDATION.md) records the release-preparation checks, including
which external dependency results were reused.

## Requirements

- **Isabelle2025-2**, with its launcher available as `isabelle` on `PATH`.
- **AFP snapshot `afp-2026-08-07`**, registered as an Isabelle component.
- For the standalone runtime checks: **Bash** and **Python 3**. The runner uses
  **Poly/ML bundled with Isabelle**; no separate ML installation is needed.
- For the optional proof PDF: `latexmk` and the LuaLaTeX toolchain, including a
  writable font cache. The daily proof build does not require TeX.
- For the separate authored reports: `make`, `latexmk`, PDFLaTeX, BibTeX and
  the packages named in their preambles. The historical CSF manuscript also
  requires IEEEtran.

In the directory where you want to install the AFP snapshot, download and check
the exact archive before extracting it:

```sh
curl -fL https://isa-afp.org/release/afp-2026-08-07.tar.gz \
  -o afp-2026-08-07.tar.gz
printf '%s  %s\n' \
  809bdc861fa601fb189e1313f3f389301aca718ed0b7a1fbf036eb1388397f7f \
  afp-2026-08-07.tar.gz | sha256sum -c -
tar -xzf afp-2026-08-07.tar.gz
isabelle components -u "$PWD/afp-2026-08-07/thys"
```

Use this dated snapshot with Isabelle2025-2. The release-preparation check
compared all 15,862 files in the installed snapshot with this archive; the
commands above also let a new installation verify its downloaded archive.

The commands below use `isabelle` on `PATH`. A full launcher path such as
`/home/dm656/Isabelle2025-2/bin/isabelle` can replace it. Record `isabelle version`
when collecting evidence for a particular run.

The supplied proof and report sources build from an exported source tree. Follow
the commands below for the public checks.

## Normal proof build and statement export

From the repository root, run the required normal build:

```sh
isabelle build -D .
```

This checks the twelve local sessions declared by [ROOT](ROOT),
[ROOTS](ROOTS) and [Evidence/ROOT](Evidence/ROOT), using up-to-date stored session
results where available. It does not regenerate
[output/document.pdf](output/document.pdf). The execution companion is a
separate leaf session and is excluded from the optional proof PDF.

After a successful build, export the publication statements and trust inventory
to a fresh directory:

```sh
publication_exports=$(mktemp -d)
isabelle export -n -d . -O "$publication_exports" \
  -x '*Publication_Manifest:publication/*' Stark
```

The export command prints the paths of `manifest.txt` and `imported-axioms.txt`
under the chosen directory. `-n` prevents it from starting another proof build.
There is no need to run `isabelle document` to export the manifest.

The manifest checks the **thirteen** selected statements in
[Publication_Manifest](Soundness/Publication_Manifest.thy). It records their
typed propositions, sorts and exported premises, checking the expected premise
counts and absence of hidden hypotheses, residual flex-flex constraints, proof
oracles and skipped proofs. Generic locale assumptions remain premises; they
are not discharged merely by exporting a theorem.

The imported-axiom inventory describes the imported theory environment,
including the HOL basis and definitional, type and class declarations. It is
not a minimal per-theorem axiom-use certificate. Empty oracle lists do not by
themselves establish fidelity to an external implementation.

These commands check the retained proofs and manifest. They do not replay
removed historical semantic/source fixtures or generate the evidence once
produced by the absent audit scripts. A cached successful session result is
also distinct from independently replaying the development on a clean machine.

## Optional native proof document

From the repository root, run:

```sh
isabelle build -d . -D Publication
```

[Publication/ROOT](Publication/ROOT) declares `Stark_Publication`, an optional
session absent from [ROOTS](ROOTS). It uses `Berlekamp_Zassenhaus` as its parent
and imports the retained Stark publication roots. This lets Isabelle select
all 347 local document theories through its native `document_theories` mechanism,
including dyadic arithmetic, indexed lists and the native state interface. All
use generated LaTeX; no raw theory listings are needed. The 13 execution theories
remain outside the PDF.

An invalidated publication session replays the imported Core and downstream
theories before producing [output/document.pdf](output/document.pdf). Unchanged
builds can reuse its stored result. Keeping publication separate preserves the
daily `Stark_Core`-parent architecture and its heap reuse.

The [document build script](Publication/document/build) uses `latexmk` to repeat
Isabelle's configured LuaLaTeX command until contents and cross-reference page
numbers stabilize. The [template](Publication/document/root.tex) inputs the
independent components and [the explicit Soundness list](Publication/document/stark-theories.tex).
The optional session owns no theories, so its generated `session.tex` is empty.
When document coverage changes, update both `Publication/ROOT` and the relevant
template or Soundness input list.

To prepare the native LaTeX sources for inspection:

```sh
publication_sources=$(mktemp -d)
isabelle document -d . -d Publication -S "$publication_sources" Stark_Publication
```

`isabelle document` can invoke the build system and reuses current session
results when unchanged.

## Authored reports

The existing Makefile targets are:

```sh
make -C report main
make -C report csf
make -C report reports
```

They select the technical report, historical CSF manuscript, or both. The
outputs are `report/main.pdf` and `report/csf-draft.pdf`. Typesetting does not
invoke Isabelle or validate a proof. Compiling the historical CSF source does
not migrate or revalidate its old formalization claims. The technical report's
historical appendix likewise distinguishes archived material from current
theorems.

Make uses timestamps and can leave an already up-to-date PDF unchanged. Merely
choosing a new auxiliary directory does not force a rebuild. To deliberately
rebuild the technical report with isolated auxiliary files, use:

```sh
report_build_dir=$(mktemp -d)
make -B -C report BUILD_DIR="$report_build_dir" main
```

The Makefile copies the rebuilt PDF to `report/main.pdf`. The analogous target
can be used for the CSF manuscript or both reports. Direct isolated `latexmk`
instructions and package details are in [report/README.md](report/README.md).
The supplied report sources and bibliography suffice for typesetting once their
TeX dependencies are installed.

## Execution and runtime coverage

`Stark_Execution` proves native fixed-hash and cache-erasure correspondence for
the pure instruction interpreter. These results include failure, returned
values and final states; cache erasure retains its explicit consistency
premise. They do not identify a fixed hash with the random-oracle distribution.
The prime192 runtime uses the smaller 32-value, scale-4, eight-query workload,
not the published 1024/64/640 security profile.

When its theories are processed, the session generates and compiles both SML
modules and runs the GF(5) checks included through `ML_file`. The prime192
standalone runtime suite is registered through `external_file`; that declaration
does not execute it. Run both complete standalone suites and their Python
fixture comparisons explicitly from the repository root:

```sh
tools/run-stark-execution.sh
```

To select one example, use `--example gf5` or `--example prime192`;
`--example all` is the default. The runner uses `isabelle` on `PATH`, or the
launcher supplied by `ISABELLE`, for example:

```sh
ISABELLE=/absolute/path/to/Isabelle2025-2/bin/isabelle \
  tools/run-stark-execution.sh --example prime192
```

It builds the required execution session, extracts the native SML code exports
and runs the retained ML drivers using Isabelle's bundled Poly/ML. This works
after a cache-hit build even if loose generated code has been removed. Every run
creates a fresh ignored `Execution/build/runtime.XXXXXX` directory containing
its generated code, transcripts and logs, and prints that path. The runner does
not depend on recreating the theory-local `.dependencies` files. See
[Execution/README.md](Execution/README.md) for the assertions and fixtures.

A cache-hit build need not rerun those checks or recreate loose generated files
under `Execution/build/` if that directory has been removed. The normal build
therefore does not establish that both complete standalone suites were run;
the explicit runner provides that separate check. Stored code exports and
successful session results are distinct from a new standalone execution.
Runtime fixtures, TeX compilation and historical logs are separate evidence;
none substitutes for the current mathematical checks. Fixed-hash execution also
does not prove SHA-256 security or correctness of the SML compiler.

A successful local build establishes the retained results for its sources and
installed dependencies. Independent clean-machine reproduction, external
implementation fidelity and historical proof replay are separate claims and
must be supported by their own evidence.
