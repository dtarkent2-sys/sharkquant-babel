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

def f (a t : ℝ) : ℝ := -(a^2 + t^2)/2 + Real.log (Real.cosh (a*t))
def rstar (a : ℝ) : ℝ := Real.sqrt (1 - a^2/(Real.cosh a)^2)

lemma cosh_hasDeriv (a t : ℝ) : HasDerivAt (fun t : ℝ => Real.cosh (a*t)) (a * Real.sinh (a*t)) t := by
  have hh := (Real.hasDerivAt_cosh (a*t)).comp t ((hasDerivAt_id t).const_mul a)
  simpa [Function.comp_def, mul_comm, mul_assoc] using hh

lemma logcosh_hasDeriv (a t : ℝ) : HasDerivAt (fun t : ℝ => Real.log (Real.cosh (a*t))) (a * Real.tanh (a*t)) t := by
  have hpos : Real.cosh (a*t) ≠ 0 := (Real.cosh_pos (a*t)).ne'
  have hlog := (cosh_hasDeriv a t).log hpos
  convert hlog using 1
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp [hpos]

lemma tanh_hasDeriv (a t : ℝ) : HasDerivAt (fun t : ℝ => Real.tanh (a*t)) (a / (Real.cosh (a*t))^2) t := by
  have hcosh : Real.cosh (a*t) ≠ 0 := (Real.cosh_pos (a*t)).ne'
  rw [show (fun t : ℝ => Real.tanh (a*t)) = (fun t : ℝ => Real.sinh (a*t) / Real.cosh (a*t)) by funext x; rw [Real.tanh_eq_sinh_div_cosh]]
  have hsin : HasDerivAt (fun t : ℝ => Real.sinh (a*t)) (a * Real.cosh (a*t)) t := by
    have hh := (Real.hasDerivAt_sinh (a*t)).comp t ((hasDerivAt_id t).const_mul a)
    simpa [Function.comp_def, mul_comm, mul_assoc] using hh
  have hq := hsin.div (cosh_hasDeriv a t) hcosh
  convert hq using 1
  field_simp [hcosh]
  have hcs := Real.cosh_sq_sub_sinh_sq (a*t)
  rw [show Real.cosh (a*t)^2 = Real.sinh (a*t)^2 + 1 by linarith]
  ring

lemma f_cont (a : ℝ) : Continuous (f a) := by
  unfold f
  have hlog : Continuous (fun t : ℝ => Real.log (Real.cosh (a*t))) := (by fun_prop : Continuous (fun t : ℝ => Real.cosh (a*t))).log (fun t => (Real.cosh_pos (a*t)).ne')
  exact (by fun_prop : Continuous (fun t : ℝ => -(a^2 + t^2)/2)).add hlog

lemma f_hasDeriv (a t : ℝ) : HasDerivAt (f a) (-t + a * Real.tanh (a*t)) t := by
  unfold f
  have h1 : HasDerivAt (fun t : ℝ => -(a^2 + t^2)/2) (-t) t := by
    have hh := (hasDerivAt_const t (a^2)).add (hasDerivAt_pow 2 t)
    have h2 := hh.const_mul (-(1/2 : ℝ))
    convert h2 using 1
    · funext x; simp only [Pi.add_apply]; ring
    · ring
  convert (h1.add (logcosh_hasDeriv a t)) using 1

lemma f_hasDeriv2 (a t : ℝ) : HasDerivAt (fun t => -t + a * Real.tanh (a*t)) (-1 + a^2 / (Real.cosh (a*t))^2) t := by
  have hlin : HasDerivAt (fun t : ℝ => -t) (-1) t := by
    convert (hasDerivAt_id t).neg using 1
    ext x; simp
  convert (hlin.add ((tanh_hasDeriv a t).const_mul a)) using 1
  field_simp [Real.cosh_pos (a*t) |>.ne']

lemma f_deriv_eq (a : ℝ) : deriv (f a) = fun t => -t + a * Real.tanh (a*t) := by
  funext t; exact (f_hasDeriv a t).deriv

lemma f_deriv2_eq (a t : ℝ) : deriv (deriv (f a)) t = -1 + a^2 / (Real.cosh (a*t))^2 := by
  rw [f_deriv_eq]
  exact (f_hasDeriv2 a t).deriv

lemma f_concave (a : ℝ) (ha : |a| ≤ 1) : ConcaveOn ℝ (Set.Icc 0 1) (f a) := by
  apply concaveOn_of_deriv2_nonpos (convex_Icc 0 1) (f_cont a).continuousOn
  · intro x hx; exact ((f_hasDeriv a x).differentiableAt).differentiableWithinAt
  · rw [f_deriv_eq]
    intro x hx; exact ((f_hasDeriv2 a x).differentiableAt).differentiableWithinAt
  · intro x hx
    change deriv (deriv (f a)) x ≤ 0
    rw [f_deriv2_eq]
    have ha2 : a^2 ≤ 1 := by
      have h := abs_le.mp ha
      nlinarith [sq_abs a, abs_nonneg a]
    have hcosh : 1 ≤ (Real.cosh (a*x))^2 := by
      have h := Real.one_le_cosh (a*x)
      nlinarith [sq_nonneg (Real.cosh (a*x))]
    have hle : a^2 / (Real.cosh (a*x))^2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact ha2.trans hcosh
    nlinarith

lemma bump_hasDeriv (r t : ℝ) : HasDerivAt (fun t : ℝ => BabelScalar.bump r t) (r^2 * (1 - 2*t) / 2) t := by
  unfold BabelScalar.bump
  have h := ((hasDerivAt_id t).sub (hasDerivAt_pow 2 t)).const_mul (r^2/2)
  convert h using 1
  · funext x; simp only [Pi.sub_apply, id_eq]; ring
  · rw [show (2:ℕ) - 1 = 1 by norm_num]; ring

lemma f_sub_bump_hasDeriv (a r t : ℝ) :
    HasDerivAt (fun t => f a t - BabelScalar.bump r t) (-t + a * Real.tanh (a*t) - r^2 * (1 - 2*t)/2) t := by
  convert (f_hasDeriv a t).sub (bump_hasDeriv r t) using 1

lemma f_sub_bump_hasDeriv2 (a r t : ℝ) :
    HasDerivAt (fun t => -t + a * Real.tanh (a*t) - r^2 * (1 - 2*t)/2) (-1 + a^2/(Real.cosh (a*t))^2 + r^2) t := by
  have h1 := f_hasDeriv2 a t
  have h2 : HasDerivAt (fun t : ℝ => - r^2 * (1 - 2*t)/2) (r^2) t := by
    have hh2 := (hasDerivAt_const t (-(r^2)/2)).add ((hasDerivAt_id t).const_mul (r^2))
    convert hh2 using 1
    · funext x; simp only [Pi.add_apply, id_eq]; ring
    · ring
  convert (h1.add h2) using 1
  · funext x; simp only [Pi.add_apply]; ring

lemma rstar_sq (a : ℝ) (ha : |a| ≤ 1) : (rstar a)^2 = 1 - a^2/(Real.cosh a)^2 := by
  unfold rstar
  have ha2 : a^2 ≤ 1 := by
    have h := abs_le.mp ha
    nlinarith [sq_abs a, abs_nonneg a]
  have hcosh : 1 ≤ (Real.cosh a)^2 := by
    have h := Real.one_le_cosh a
    nlinarith [sq_nonneg (Real.cosh a)]
  have hle : a^2 / (Real.cosh a)^2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact ha2.trans hcosh
  rw [Real.sq_sqrt (by linarith)]

lemma f_sharp_convex (a : ℝ) (ha : |a| ≤ 1) :
    ConvexOn ℝ (Set.Icc 0 1) (fun t => f a t - BabelScalar.bump (rstar a) t) := by
  have hcont : Continuous (fun t => f a t - BabelScalar.bump (rstar a) t) := by
    have hb : Continuous (fun t => BabelScalar.bump (rstar a) t) := by unfold BabelScalar.bump; fun_prop
    exact (f_cont a).sub hb
  apply convexOn_of_deriv2_nonneg (convex_Icc 0 1) hcont.continuousOn
  · intro x hx
    exact ((f_sub_bump_hasDeriv a (rstar a) x).differentiableAt).differentiableWithinAt
  · intro x hx
    have hder : deriv (fun t => f a t - BabelScalar.bump (rstar a) t) = fun t => -t + a * Real.tanh (a*t) - (rstar a)^2 * (1 - 2*t)/2 := by
      funext y; exact (f_sub_bump_hasDeriv a (rstar a) y).deriv
    rw [hder]
    exact ((f_sub_bump_hasDeriv2 a (rstar a) x).differentiableAt).differentiableWithinAt
  · intro x hx
    have hder : deriv (fun t => f a t - BabelScalar.bump (rstar a) t) = fun t => -t + a * Real.tanh (a*t) - (rstar a)^2 * (1 - 2*t)/2 := by
      funext y; exact (f_sub_bump_hasDeriv a (rstar a) y).deriv
    change deriv (deriv (fun t => f a t - BabelScalar.bump (rstar a) t)) x ≥ 0
    rw [hder]
    have hder2 : deriv (fun t => -t + a * Real.tanh (a*t) - (rstar a)^2 * (1 - 2*t)/2) x = -1 + a^2/(Real.cosh (a*x))^2 + (rstar a)^2 := by
      exact (f_sub_bump_hasDeriv2 a (rstar a) x).deriv
    rw [hder2, rstar_sq a ha]
    have hxI : x ∈ Set.Icc (0 : ℝ) 1 := by
      have hx' : x ∈ interior (Set.Icc (0 : ℝ) 1) := hx
      rw [show interior (Set.Icc (0 : ℝ) 1) = Set.Ioo (0 : ℝ) 1 from interior_Icc] at hx'
      exact ⟨le_of_lt hx'.1, le_of_lt hx'.2⟩
    have hx0 : 0 ≤ x := hxI.1
    have hx1 : x ≤ 1 := hxI.2
    have hcosh_le : Real.cosh (a*x) ≤ Real.cosh a := by
      apply Real.cosh_le_cosh.mpr
      rw [abs_mul, abs_of_nonneg hx0]
      have hxabs : |a| * x ≤ |a| * 1 := mul_le_mul_of_nonneg_left hx1 (abs_nonneg a)
      simpa using hxabs
    have hsq : (Real.cosh (a*x))^2 ≤ (Real.cosh a)^2 := by
      exact sq_le_sq.mpr (by rw [abs_of_pos (Real.cosh_pos _), abs_of_pos (Real.cosh_pos _)]; exact hcosh_le)
    have hfrac : a^2/(Real.cosh a)^2 ≤ a^2/(Real.cosh (a*x))^2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg a]
    nlinarith

theorem gaussian_mixture_sharp_shape (a : ℝ) (ha : |a| ≤ 1) :
    BabelScalar.Shape (rstar a) (f a) :=
  ⟨f_cont a, f_concave a ha, f_sharp_convex a ha⟩

end BabelMixture
