module

public import Lemmas.FourStep

@[expose] public section


/-- Exact probability of an H first passage under uniform noise paths. -/
theorem first_passage_H_probability :
    (((Finset.univ.filter (fun p : NoisePath => hits (5/4) p) : Finset NoisePath).card : ℝ) / 16) = 11/16 := by
  rw [first_passage_H_eleven]
  norm_num
