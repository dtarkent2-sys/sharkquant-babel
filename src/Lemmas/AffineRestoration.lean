module

public import Mathlib

@[expose] public section


/-- Two distinct observation points identify both coefficients of an affine map. -/
theorem affine_identifiable_of_two_points
    {a a' b b' x y : ℝ} (hxy : x ≠ y)
    (hx : a * x + b = a' * x + b') (hy : a * y + b = a' * y + b') :
    a = a' ∧ b = b' := by
  have ha : a = a' := by
    have hprod : (a - a') * (y - x) = 0 := by
      linear_combination hy - hx
    have hyx : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hyx)
  have hb : b = b' := by
    have h := hx
    rw [ha] at h
    exact add_left_cancel h
  exact ⟨ha, hb⟩

/-- The affine observability matrix is invertible exactly when the points differ. -/
theorem affine_observability_matrix_det_ne_zero_iff
    {x y : ℝ} : Matrix.det !![1, x; 1, y] ≠ 0 ↔ x ≠ y := by
  rw [Matrix.det_fin_two_of]
  simp only [one_mul, mul_one]
  constructor
  · intro hdet hxy
    apply hdet
    rw [hxy]
    ring
  · intro hxy h
    apply hxy
    linarith

/-- If two affine maps agree at x but differ as maps, any other point distinguishes them. -/
theorem affine_restoration_of_distinct_point
    {a a' b b' x y : ℝ} (hxy : x ≠ y)
    (hx : a * x + b = a' * x + b')
    (hne : a ≠ a' ∨ b ≠ b') :
    a * y + b ≠ a' * y + b' := by
  intro hy
  have hids := affine_identifiable_of_two_points hxy hx hy
  rcases hne with hna | hnb
  · exact hna hids.1
  · exact hnb hids.2

/-- A single observation leaves a one-parameter family of indistinguishable affine maps. -/
theorem one_point_redundant_affine_observations
    {a b x : ℝ} : ∃ a' b' : ℝ, a * x + b = a' * x + b' ∧ a ≠ a' := by
  refine ⟨a + 1, b - x, ?_, ?_⟩
  · ring
  · intro h
    have : (1 : ℝ) = 0 := by linarith
    norm_num at this

/-- V8: the clean intervention point distinguishes the two affine systems. -/
theorem v8_intervention_clean_distinguishes :
    (3/8 + (1/4) * (3/2) : ℝ) ≠ (1/8 + (3/4) * (3/2) : ℝ) := by
  norm_num

/-- V8: the baseline observation is redundant and cannot by itself restore identification. -/
theorem v8_baseline_observation_redundant :
    (3/8 + (1/4) * (1/2) : ℝ) = (1/8 + (3/4) * (1/2) : ℝ) := by
  norm_num
