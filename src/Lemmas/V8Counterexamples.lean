module

public import Lemmas.UnboundedInstability

@[expose] public section


theorem v8_H_negative_disturbance_orbit_fixed :
    ∀ n, disturbedOrbit (5/4 : ℝ) 0 (fun _ => (-1/4 : ℝ)) 1 n = 1 := by
  intro n
  induction n with
  | zero => norm_num [disturbedOrbit]
  | succ n ih =>
      rw [disturbedOrbit_succ]
      rw [ih]
      norm_num

theorem v8_H_bounded_counterexample :
    ¬ ∀ R, ∃ n, R < |disturbedOrbit (5/4 : ℝ) 0 (fun _ => (-1/4 : ℝ)) 1 n| := by
  intro h
  obtain ⟨n, hn⟩ := h 2
  have hval := v8_H_negative_disturbance_orbit_fixed n
  rw [hval] at hn
  norm_num at hn
