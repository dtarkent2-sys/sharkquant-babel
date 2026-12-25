module

public import Lemmas.AffineStability

@[expose] public section

open Filter

theorem disturbedOrbit_unbounded_of_abs_gt_one_zero_disturbance
    (a x0 : ℝ) (ha : 1 < |a|) (hx0 : x0 ≠ 0) :
    ∀ R, ∃ n, R < |disturbedOrbit a 0 (fun _ => 0) x0 n| := by
  have hformula : ∀ n, disturbedOrbit a 0 (fun _ => 0) x0 n = x0 * a ^ n := by
    intro n
    induction n with
    | zero => simp [disturbedOrbit]
    | succ n ih =>
        rw [disturbedOrbit_succ, ih]
        simp only [add_zero]
        ring
  have hrecip : 0 < |x0| := abs_pos.mpr hx0
  intro R
  have ht := tendsto_pow_atTop_atTop_of_one_lt ha
  have hev : ∀ᶠ n in atTop, (R / |x0|) < |a| ^ n := by
    apply ht.eventually
    exact eventually_gt_atTop (R / |x0|)
  obtain ⟨n, hn⟩ := hev.exists
  refine ⟨n, ?_⟩
  rw [hformula n]
  have hdiv : R / |x0| < |a| ^ n := hn
  have hmul := (div_lt_iff₀ hrecip).mp hdiv
  calc
    R < |a| ^ n * |x0| := hmul
    _ = |x0 * a ^ n| := by rw [abs_mul, abs_pow]; ring
