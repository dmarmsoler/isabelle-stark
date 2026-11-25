# Native proof document

From the repository root, request the publication build explicitly:

```sh
isabelle build -d . -D Publication
```

This builds `Stark_Publication` and writes [output/document.pdf](../output/document.pdf).
It uses Isabelle's native theory selection and generated LaTeX for all 347
publication theories. There are no raw theory listings or presentation-only
wrapper theories. The separate 13-theory execution companion is excluded.
`latexmk`, Isabelle's LuaLaTeX toolchain and a writable font cache are required.

The normal `isabelle build -D .` checks the twelve daily sessions, including
execution, and exports the publication statements. It leaves the PDF unchanged.
`Publication` is deliberately absent from the project `ROOTS`, so this extra
session is loaded only when requested.

## Why a separate session

Daily `Stark` keeps `Stark_Core` as its parent and reuses that heap. Native document
selection cannot select the three sibling-owned theories already inherited in
that heap. `Stark_Publication` instead starts from `Berlekamp_Zassenhaus` and loads
the qualified existing theories through `Stark`. Their constants, locales and
theorem names remain unchanged. This replays additional probability/Core proofs
when the publication session is invalidated; unchanged builds reuse its result.

The imported roots are the publication manifest and the separately retained
square-sequence example. The manifest still checks the thirteen statements and
their premises/trust conditions. [REPRODUCING.md](../REPRODUCING.md) distinguishes
theorem checking, stored exports, document generation and authored reports.

## Document inventory

[ROOT](ROOT) explicitly selects all document theories. The
[template](document/root.tex) groups the libraries and main proof layers;
[stark-theories.tex](document/stark-theories.tex) lists the 290 Soundness inputs
in dependency order. This session owns no new theories, so its automatic
`session.tex` is empty and must not supply the proof body.

After the publication build, prepare its native LaTeX sources for inspection:

```sh
publication_sources=$(mktemp -d)
isabelle document -d . -d Publication -S "$publication_sources" Stark_Publication
```

`isabelle document` can invoke a build; it reuses current results when unchanged.

When adding, removing or moving publication theories, update both the qualified
list in `ROOT` and the corresponding template/input list, then run the build.
Keep input basenames unique. Do not put this optional directory
in project `ROOTS`, as that would add publication replay to daily builds.
