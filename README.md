# BABEL: Stochastic Identification and Minimax Prediction Under Partial Observation

**David Tarkenton** · SharkQuant Research, Rheo Agora LLC · December 2026

**[Read the paper (PDF, 29 pages)](paper.pdf)** · [Zenodo](https://zenodo.org/records/25646921) · [Lean statements](Challenge.lean) · [Proofs](src/Main.lean)

Preprint DOI [10.5281/zenodo.25646921](https://doi.org/10.5281/zenodo.25646921)

Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` · [Code license (Apache-2.0)](LICENSE)

This repository packages the verified BABEL formalization and manuscript for Palomar preflight. The primary project has five pinned targets: path-space cardinality, first-passage counts at `c=3/4` and `c=5/4`, and the probability-estimation minimax lower bound and attainment.

## Extensions

Companion Proof Finder projects are included under `extensions/`:

- `extensions/babel-gaussian-mixture-sharp` — verification **144**, targets `BabelMixture.gaussian_mixture_shape` and `BabelMixture.gaussian_mixture_scalar_K`.
- `extensions/babel-gaussian-mixture-optimal` — verification **145**, target `BabelMixture.gaussian_mixture_sharp_shape` (`Shape(r_*(a),f_a)` for `|a| ≤ 1`).

The exact `Shape(r,f_a) ↔ r² ≥ 1 − a²/cosh(a)²` minimality/iff statement is proved analytically in the manuscript and is not claimed as a separate Lean theorem. The arbitrary-dimensional Gaussian-mixture log-concavity threshold is attributed to Cule (2009, Example 2.8).

## Reproduce the checks

Use the pinned toolchain with Lean checker executables on `PATH` and Bubblewrap available for Comparator. From the repository root:

```sh
lake exe cache get
lake build
lake comparator --paranoid
```

For the extensions, run the same commands from each extension directory. The `sorry` bodies in `Challenge.lean` are deliberate statement placeholders; the solution modules contain no `sorry`, `admit`, `native_decide`, or invented axioms. All verified targets use only `propext`, `Classical.choice`, and `Quot.sound`.

## Scope and review

The primary snapshot proves five pinned targets; companion extensions are separately verified. The manuscript distinguishes verified statements, analytic corollaries, and open problems. AI-assisted proof development, manuscript authoring, and adversarial review were used; no independent human peer review is claimed. No public upload or Palomar submission has been made without David Tarkenton's explicit authorization.

See [manuscript terms](LICENSE-paper.md) for the preprint. The code license is unchanged.
