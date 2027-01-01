module

public import Lemmas.FourStep

@[expose] public section


/-- Explicit final-state collisions at coefficients 1, 0, and -1. -/
theorem final_state_collision_at_one :
    let p : NoisePath := fun n => n = 3
    let q : NoisePath := fun n => n = 2
    xPath 1 p 4 = xPath 1 q 4 ∧ p ≠ q := by
  decide +kernel

theorem final_state_collision_at_zero :
    let p : NoisePath := fun _ => false
    let q : NoisePath := fun n => n = 2
    xPath 0 p 4 = xPath 0 q 4 ∧ p ≠ q := by
  decide +kernel

theorem final_state_collision_at_minus_one :
    let p : NoisePath := fun _ => false
    let q : NoisePath := fun n => n = 2 || n = 3
    xPath (-1) p 4 = xPath (-1) q 4 ∧ p ≠ q := by
  decide +kernel
