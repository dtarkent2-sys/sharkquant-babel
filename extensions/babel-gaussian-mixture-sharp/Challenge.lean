module

public import Mathlib

@[expose] public section


noncomputable section
open MeasureTheory

namespace BabelScalar

def avg (f : ℝ → ℝ) : ℝ := ∫ t in (0 : ℝ)..1, f t
def bump (r t : ℝ) : ℝ := r^2 * t * (1 - t) / 2
def weight (r t : ℝ) : ℝ := Real.exp (bump r t)
def chord (a b t : ℝ) : ℝ := Real.exp ((1-t)*a + t*b)
def LM (a b : ℝ) : ℝ := avg (chord a b)
def K (r : ℝ) : ℝ := avg (weight r)
def Shape (r : ℝ) (f : ℝ → ℝ) : Prop :=
  Continuous f ∧ ConcaveOn ℝ (Set.Icc 0 1) f ∧
  ConvexOn ℝ (Set.Icc 0 1) (fun t => f t - bump r t)

end BabelScalar

namespace BabelMixture

def h (a t : ℝ) : ℝ := Real.exp (-(a^2 + t^2)/2) * Real.cosh (a*t)
def f (a t : ℝ) : ℝ := -(a^2 + t^2)/2 + Real.log (Real.cosh (a*t))

theorem gaussian_mixture_shape (a : ℝ) (ha : |a| ≤ 1) :
    BabelScalar.Shape 1 (f a) := by
  sorry

theorem gaussian_mixture_scalar_K (a : ℝ) (ha : |a| ≤ 1) :
    BabelScalar.LM (f a 0) (f a 1) ≤
        BabelScalar.avg (fun t => Real.exp (f a t)) ∧
      BabelScalar.avg (fun t => Real.exp (f a t)) ≤
        BabelScalar.K 1 * BabelScalar.LM (f a 0) (f a 1) := by
  sorry

end BabelMixture
