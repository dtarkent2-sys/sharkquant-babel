module

public import Mathlib
public import Lemmas.AffineStability
public import Lemmas.AffineStabilityMax
public import Lemmas.UnboundedInstability
public import Lemmas.V8Counterexamples
public import Lemmas.V8PositiveInstability
public import Lemmas.V8Stability

@[expose] public section


/- Exact four-step binary-noise model and minimax probability-estimation bound. -/
abbrev NoisePath := Fin 4 → Bool

def noiseAt (p : NoisePath) (n : ℕ) : ℚ :=
  if h : n < 4 then (if p ⟨n, h⟩ then 1/4 else -1/4) else 0

def xPath (coeff : ℚ) (p : NoisePath) : ℕ → ℚ
  | 0 => 1
  | n + 1 => coeff * xPath coeff p n + noiseAt p n

def hits (coeff : ℚ) (p : NoisePath) : Bool :=
  xPath coeff p 1 ≥ 2 || xPath coeff p 2 ≥ 2 || xPath coeff p 3 ≥ 2 || xPath coeff p 4 ≥ 2

theorem path_space_card : (Fintype.card NoisePath = 16) := by decide

theorem first_passage_L_zero :
    (Finset.univ.filter (fun p : NoisePath => hits (3/4) p) : Finset NoisePath).card = 0 := by
  decide +kernel

theorem first_passage_H_eleven :
    (Finset.univ.filter (fun p : NoisePath => hits (5/4) p) : Finset NoisePath).card = 11 := by
  decide +kernel

theorem probability_estimation_minimax_lower_bound (x : ℝ) :
    (11/32 : ℝ)^2 ≤ max (x^2) ((x - 11/16)^2) := by
  have h : x^2 + (x - 11/16)^2 ≥ 2*(11/32)^2 := by
    nlinarith [sq_nonneg (x - 11/32)]
  have hmax : x^2 + (x - 11/16)^2 ≤ 2 * max (x^2) ((x - 11/16)^2) := by
    have h1 : x^2 ≤ max (x^2) ((x - 11/16)^2) := le_max_left _ _
    have h2 : (x - 11/16)^2 ≤ max (x^2) ((x - 11/16)^2) := le_max_right _ _
    linarith
  have h' : x^2 + (x - 11/16)^2 ≤ 2 * max (x^2) ((x - 11/16)^2) := hmax
  nlinarith

theorem probability_estimation_minimax_attained :
    max ((11/32 : ℝ)^2) (((11/32 : ℝ) - 11/16)^2) = (11/32 : ℝ)^2 := by
  norm_num
