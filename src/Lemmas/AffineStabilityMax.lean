module

public import Lemmas.AffineStability

@[expose] public section


theorem disturbedOrbit_abs_le_max_of_abs_lt_one
    (a b d : ℝ) (e : ℕ → ℝ) (x0 : ℝ)
    (ha : |a| < 1) (hd : 0 ≤ d) (he : ∀ n, |e n| ≤ d) :
    let R := (|b| + d) / (1 - |a|)
    let M := max |x0| R
    ∀ n, |disturbedOrbit a b e x0 n| ≤ M := by
  intro R M
  have hM : 0 ≤ M := le_trans (abs_nonneg x0) (le_max_left _ _)
  have hMR : R ≤ M := le_max_right _ _
  have hR : (|b| + d) / (1 - |a|) ≤ M := le_trans le_rfl hMR
  have hxM : |x0| ≤ M := le_max_left _ _
  exact disturbedOrbit_abs_le_of_abs_lt_one a b d e x0 ha hd he M hR hxM
