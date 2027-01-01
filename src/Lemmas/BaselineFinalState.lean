module

public import Lemmas.FourStep

@[expose] public section


/-- At baseline, X4 alone is injective on the 16 noise paths. -/
theorem baseline_final_state_injective :
    Function.Injective (fun p : NoisePath => xPath (1/2) p 4) := by
  decide +kernel
