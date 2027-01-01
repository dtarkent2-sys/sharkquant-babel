module

public import Lemmas.FourStep

@[expose] public section


/-- Exact four-step final-state expansion. -/
theorem final_state_expansion (coeff : ℚ) (p : NoisePath) :
    xPath coeff p 4 =
      coeff^4 + coeff^3 * noiseAt p 0 + coeff^2 * noiseAt p 1 +
        coeff * noiseAt p 2 + noiseAt p 3 := by
  simp [xPath, noiseAt]
  by_cases h0 : p 0 = true <;> by_cases h1 : p 1 = true <;> by_cases h2 : p 2 = true <;> by_cases h3 : p 3 = true <;> simp_all <;> ring
