module

public import Lemmas.FourStep

@[expose] public section


/-- The full baseline trajectory is injective on the 16 noise paths. -/
theorem baseline_trajectory_injective :
    Function.Injective (fun p : NoisePath => (fun n : Fin 5 => xPath (1/2) p n)) := by
  decide +kernel
