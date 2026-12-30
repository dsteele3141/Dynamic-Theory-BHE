# Dynamic-Theory-BHE

Code for the paper **"Black hole thermodynamics in Dynamic Theory: Hawking radiation, the
generalised second law and the information paradox"** (D. Steele, 2026; Preprints.org,
doi:[10.20944/preprints202612.3299.v1](https://doi.org/10.20944/preprints202612.3299.v1)). Selected steps of each result in the paper and its Supplementary Materials are
checked in the SageMath scripts here, and selected mathematical statements are proved in Lean 4.
The Supplementary Materials' code index maps each check block, by tag such as `[C4d]` or `[I2]`,
to the files here.

**Status:** release `v1` is the version cited by the paper; later commits add the web pages and the DOI.

**Web pages** (`webpages/`, served at
<https://dsteele3141.github.io/Dynamic-Theory-BHE/webpages/>): the paper and the Supplementary Materials as web
pages, with links to the code; a code map; and an Explainer that ties each step of the paper to the
Supplementary Materials and the code, at three reading levels. Generated; text CC BY 4.0.

## Contents

| folder | contents |
|---|---|
| `code/sage/` | 6 SageMath scripts: `bh_mechanics_laws` [A], `bh_hawking_routes` [B], `bh_gregory_laflamme` [C], `bh_evaporation` [D], `bh_gsl` [E] and `cp15_bh_information` [I] (classic problem 15, the information paradox) |
| `code/lean/` | 2 Lean 4 modules, `BHE_BlackHoleThermo` (namespace `DTWilliams.BHE`, 33 theorems) and `CP15_BHInformation` (`DTWilliams.BHInformation`, 17 theorems), and `AxiomCheck.lean` |
| `results/` | the output of each run, `<name>.out.txt` |
| `MANIFEST.txt` | every Sage and Lean source file in `code/` with its SHA-256 and the number of checks its last run passed |

## Dependency

This repository builds on the code of the companion paper,
[Dynamic-Theory-GR-SM](https://github.com/dsteele3141/Dynamic-Theory-GR-SM) (*Recovery of the
gravitational and particle sectors in Dynamic Theory*, Preprints.org,
doi:[10.20944/preprints202611.0932.v2](https://doi.org/10.20944/preprints202611.0932.v2)), whose
selected case (the sector that recovers general relativity) is the setting of every result here. It
declares that code as a dependency (Lean: `require` in `lakefile.lean`, pinned to tag `v1.1-cpc`,
which brings Mathlib) and copies none of its files. The truncation of the mass axis and the partner
bounds are from *Dynamic-Theory-YM*
(doi:[10.20944/preprints202612.0774.v1](https://doi.org/10.20944/preprints202612.0774.v1)).

## Running the checks

SageMath 10 (with its NumPy and SciPy):

```bash
bash run_all.sh                 # every Sage script; JOBS=3 bash run_all.sh runs three at a time
sage code/sage/bh_gregory_laflamme.sage    # a single script
```

Each check prints a line ending in `PASS` (`[PASS] ...` in `cp15_bh_information`), and each black
hole script ends with a summary `ALL [X] PASS`, which is not counted as a check. A failed check
stops the script with an assertion error. Values printed for orientation are not checks.

Lean 4 (`v4.34.1`, Mathlib through the dependency):

```bash
lake update && lake exe cache get && lake build
bash run_all.sh --lean          # also compiles each module and runs the axiom audit
```

`AxiomCheck.lean` runs `collectAxioms` over every theorem and definition of the two modules and
reports only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and no
`sorry`.

## Last full run

27 December 2026, Linux (WSL2), SageMath 10.9 (NumPy 2.4.6, SciPy 1.17.1) and Lean `v4.34.1`,
after three rounds of external review: a complete fresh run with `JOBS=3 bash run_all.sh --lean`
passed 9 of 9: 6 Sage scripts with 61 checks (9 + 7 + 12 + 6 + 6 in the black hole scripts, 21 in
`cp15_bh_information`), both Lean modules with no diagnostics, and the axiom audit, 61 theorems and definitions (the 50 theorems among them)
resting only on the three standard axioms, with no `sorry`. The outputs in `results/` are from this
run, and `MANIFEST.txt` records the hash of each source file and its check count.

## What a passing check establishes

A passing script shows that the stated identity, bound or value holds for the cases it tests;
numerical checks are evidence, not proofs. The Supplementary Materials state, for each check block,
its kind (symbolic, numerical, argument or print) and the inputs it uses (context, identification,
ansatz or premise), including the cited results and assigned profiles that are not recomputed.

## Citation and licence

See `CITATION.cff`. MIT licence (`LICENSE`).
