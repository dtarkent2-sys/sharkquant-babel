# BABEL: Stochastic Identification and Minimax Prediction Under Partial Observation

**David Tarkenton** · SharkQuant Research, Rheo Agora LLC · December 2026 · January 2027 addendum

**[Read the January result](HORIZON.md)** · [December preprint (PDF, 29 pages)](paper.pdf) · [Zenodo](https://zenodo.org/records/25646921) · [Lean statements](Challenge.lean) · [Proofs](src/Lemmas/Horizon.lean)

Preprint DOI [10.5281/zenodo.25646921](https://doi.org/10.5281/zenodo.25646921)

Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` · [Code license (Apache-2.0)](LICENSE)

## What does a longer observation record recover?

Even when the noiseless dynamics reveal a hidden state after one step, fresh noise can prevent full recovery at every finite horizon. The [January addendum](HORIZON.md) gives a lower bound on the loss of squared Mahalanobis separation for arbitrary finite dimension, transition matrix and positive definite innovation covariance. It characterizes full recovery and proves sharpness for a family of channels with arbitrary real gain. At unit gain the example retains exactly half the initial energy from time one onward.

The [root comparator](comparator.json) selects H1–H5. The [December four-step model](src/Lemmas/FourStep.lean) remains available as a worked example. The PDF and its DOI refer to the December paper.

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
lake env lean tools/check_axioms.lean
lake comparator --paranoid
```

For the extensions, omit the root axiom probe and run the other commands from each extension directory. The `sorry` bodies in `Challenge.lean` are deliberate statement placeholders; the solution modules contain no `sorry`, `admit`, `native_decide`, or invented axioms. All verified targets use only `propext`, `Classical.choice`, and `Quot.sound`.

## Scope and review

See [verification records](VERIFICATION.md) for the current targets and historical checks. The new results are finite-dimensional matrix statements. The Gaussian interpretation is explanatory. AI assisted with proof development, checking and drafting. No independent human review or priority is claimed.

See [manuscript terms](LICENSE-paper.md) for the preprint. The code license is unchanged.
