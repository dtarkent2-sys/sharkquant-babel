module

public import Lemmas.FourStep

@[expose] public section


/-- The baseline L and H systems have identical pathwise state laws. -/
theorem baseline_process_law_equivalence (p : NoisePath) (n : ℕ) :
    xPath ((3/8:ℚ)+(1/4)*(1/2)) p n = xPath ((1/8:ℚ)+(3/4)*(1/2)) p n := by
  have hc : (3/8:ℚ) + (1/4)*(1/2) = (1/8:ℚ) + (3/4)*(1/2) := by norm_num
  rw [hc]
