module

public import Lemmas.FourStep

@[expose] public section


/-- A proper prefix of three states does not identify the noise path. -/
theorem baseline_first_three_states_degenerate :
    ¬ Function.Injective (fun p : NoisePath => (xPath (1/2) p 1, xPath (1/2) p 2, xPath (1/2) p 3)) := by
  decide +kernel
