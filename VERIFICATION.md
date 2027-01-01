# BABEL verification records

## January 2027 · Sharp information loss

The [five root statements](Challenge.lean) correspond to [H1–H5](HORIZON.md). The solution module imports [the horizon proofs](src/Lemmas/Horizon.lean) independently of the Challenge. The five placeholders in the Challenge specify the comparison targets. There are no placeholders in the solution.

On 2027-01-01, using Lean 4.35.0 and Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679 under WSL Ubuntu, the local run passed the following checks.

- The default Lake build completed successfully.
- The [axiom probe](tools/check_axioms.lean) reported only propext, Classical.choice and Quot.sound on each selected declaration.
- Lake Comparator in paranoid mode accepted all five statements. The default and paranoid Lean kernels, lean4lean, NanoDa, con-leche and con-ron accepted the solution. Both con-leche and con-ron reported 19,941 declarations.
- The Palomar submission contract at e6254aed82dfc3bace3b4a7109c2c29a1cca56e8 accepted the metadata and classified the result as source-based.

See the [reproduction commands](README.md#reproduce-the-checks). The checker binaries bundled with Lean 4.35.0 must be on PATH. These are local results. Palomar performs its own mechanical and editorial checks.

## December 2026 · Historical checks

The December preprint records separate Proof Finder workspaces. These records apply to the historical snapshots.

- The four-step model was checked in sharkquant-babel-v8-identifiability (82, earlier 74). Its [Lean source](src/Lemmas/FourStep.lean) remains in the build.
- The path covariance argument comes from the babel-horizon workspace described in §7 of the preprint. H2–H5 extend that development here.
- The two Gaussian-mixture extensions have their own comparator configurations and historical verifications 144 and 145. Neither is a January root target.
