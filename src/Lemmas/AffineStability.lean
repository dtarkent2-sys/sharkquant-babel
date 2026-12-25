module

public import Mathlib

@[expose] public section


noncomputable def disturbedOrbit (a b : ℝ) (e : ℕ → ℝ) (x0 : ℝ) : ℕ → ℝ
  | 0 => x0
  | n + 1 => a * disturbedOrbit a b e x0 n + b + e n

theorem disturbedOrbit_succ (a b : ℝ) (e : ℕ → ℝ) (x0 : ℝ) (n : ℕ) :
    disturbedOrbit a b e x0 (n + 1) = a * disturbedOrbit a b e x0 n + b + e n := rfl

theorem disturbedOrbit_abs_le_of_abs_lt_one
    (a b d : ℝ) (e : ℕ → ℝ) (x0 : ℝ)
    (ha : |a| < 1) (hd : 0 ≤ d) (he : ∀ n, |e n| ≤ d)
    (R : ℝ) (hR : (|b| + d) / (1 - |a|) ≤ R) (hx0 : |x0| ≤ R) :
    ∀ n, |disturbedOrbit a b e x0 n| ≤ R := by
  have ha0 : 0 ≤ |a| := abs_nonneg a
  have hden : 0 < 1 - |a| := sub_pos.mpr ha
  intro n
  induction n with
  | zero => exact hx0
  | succ n ih =>
      rw [disturbedOrbit_succ]
      have h1 : |a * disturbedOrbit a b e x0 n + b + e n| ≤
          |a| * |disturbedOrbit a b e x0 n| + |b| + |e n| := by
        calc
          |a * disturbedOrbit a b e x0 n + b + e n| ≤
              |a * disturbedOrbit a b e x0 n| + |b| + |e n| := by
            have h := abs_add_le (a * disturbedOrbit a b e x0 n + b) (e n)
            have h' := abs_add_le (a * disturbedOrbit a b e x0 n) b
            linarith
          _ = |a| * |disturbedOrbit a b e x0 n| + |b| + |e n| := by rw [abs_mul]
      have h2 : |a| * |disturbedOrbit a b e x0 n| + |b| + |e n| ≤
          |a| * R + |b| + d := by
        have hmul : |a| * |disturbedOrbit a b e x0 n| ≤ |a| * R :=
          mul_le_mul_of_nonneg_left ih (abs_nonneg a)
        have hdist : |e n| ≤ d := he n
        linarith
      have h3 : |a| * R + |b| + d ≤ R := by
        have hdiv : (|b| + d) / (1 - |a|) ≤ R := hR
        have hmul := (div_le_iff₀ hden).mp hdiv
        nlinarith [abs_nonneg b]
      exact le_trans (le_trans h1 h2) h3
