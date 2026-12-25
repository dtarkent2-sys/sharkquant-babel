module

public import Lemmas.AffineStability

@[expose] public section


theorem v8_L_constant_disturbance_orbit_fixed :
    ∀ n, disturbedOrbit (3/4 : ℝ) 0 (fun _ => (1/4 : ℝ)) 1 n = 1 := by
  intro n
  induction n with
  | zero => norm_num [disturbedOrbit]
  | succ n ih =>
      rw [disturbedOrbit_succ]
      rw [ih]
      norm_num

theorem v8_H_negative_disturbance_orbit_fixed :
    ∀ n, disturbedOrbit (5/4 : ℝ) 0 (fun _ => (-1/4 : ℝ)) 1 n = 1 := by
  intro n
  induction n with
  | zero => norm_num [disturbedOrbit]
  | succ n ih =>
      rw [disturbedOrbit_succ]
      rw [ih]
      norm_num

theorem v8_H_positive_disturbance_first_values :
    disturbedOrbit (5/4 : ℝ) 0 (fun _ => (1/4 : ℝ)) 1 1 = 3/2 ∧
    disturbedOrbit (5/4 : ℝ) 0 (fun _ => (1/4 : ℝ)) 1 2 = 17/8 ∧
    disturbedOrbit (5/4 : ℝ) 0 (fun _ => (1/4 : ℝ)) 1 3 = 93/32 := by
  norm_num [disturbedOrbit]

theorem v8_L_unit_interval_invariant :
    ∀ n, disturbedOrbit (3/4 : ℝ) 0 (fun _ => (1/4 : ℝ)) 1 n ∈ Set.Icc (-1 : ℝ) 1 := by
  have h := disturbedOrbit_abs_le_of_abs_lt_one (3/4) 0 (1/4)
    (fun _ => (1/4 : ℝ)) 1 (by norm_num) (by norm_num) (fun _ => by norm_num)
    1 (by norm_num) (by norm_num)
  intro n
  have hn := h n
  constructor <;> linarith [abs_le.mp hn]
