module

public import Lemmas.FourStep

@[expose] public section


/-- Explicit final-state collision at coefficient 0. -/
theorem final_state_collision_at_zero :
    let p : NoisePath := fun _ => false
    let q : NoisePath := fun n => n = 2
    xPath 0 p 4 = xPath 0 q 4 ∧ p ≠ q := by
  decide +kernel
