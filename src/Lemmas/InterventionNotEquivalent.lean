module

public import Lemmas.FourStep

@[expose] public section


/-- The intervention systems are not pathwise equivalent. -/
theorem intervention_pathwise_not_equivalent :
    ∃ p : NoisePath, xPath (3/4) p 1 ≠ xPath (5/4) p 1 := by
  decide +kernel
