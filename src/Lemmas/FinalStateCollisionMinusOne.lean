module

public import Lemmas.FourStep

@[expose] public section


/-- Explicit final-state collision at coefficient -1. -/
theorem final_state_collision_at_minus_one :
    let p : NoisePath := fun _ => false
    let q : NoisePath := fun n => n = 2 || n = 3
    xPath (-1) p 4 = xPath (-1) q 4 ∧ p ≠ q := by
  decide +kernel
