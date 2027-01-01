module

public import Lemmas.FourStep

@[expose] public section


/-- Baseline L and H have the same coefficient. -/
theorem baseline_coefficient_equality :
    (3/8:ℚ) + (1/4)*(1/2) = (1/8:ℚ) + (3/4)*(1/2) := by norm_num
