module

public import Mathlib

@[expose] public section


noncomputable section
open MeasureTheory

namespace BabelScalar

def bump (r t : ℝ) : ℝ := r^2 * t * (1 - t) / 2
def Shape (r : ℝ) (f : ℝ → ℝ) : Prop :=
  Continuous f ∧ ConcaveOn ℝ (Set.Icc 0 1) f ∧
  ConvexOn ℝ (Set.Icc 0 1) (fun t => f t - bump r t)
end BabelScalar

namespace BabelMixture

def f (a t : ℝ) : ℝ := -(a^2 + t^2)/2 + Real.log (Real.cosh (a*t))
def rstar (a : ℝ) : ℝ := Real.sqrt (1 - a^2/(Real.cosh a)^2)

theorem gaussian_mixture_sharp_shape (a : ℝ) (ha : |a| ≤ 1) :
    BabelScalar.Shape (rstar a) (f a) := by
  sorry

end BabelMixture
