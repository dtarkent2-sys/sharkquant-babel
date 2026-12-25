module

public import Mathlib

@[expose] public section


/-! Scalar K(r) interpolation and optimality. -/
noncomputable section
open MeasureTheory
namespace BabelScalar

def avg (f : ℝ → ℝ) : ℝ := ∫ t in (0 : ℝ)..1, f t
def bump (r t : ℝ) : ℝ := r^2 * t * (1 - t) / 2
def weight (r t : ℝ) : ℝ := Real.exp (bump r t)
def chord (a b t : ℝ) : ℝ := Real.exp ((1-t)*a + t*b)
def LM (a b : ℝ) : ℝ := avg (chord a b)
def K (r : ℝ) : ℝ := avg (weight r)

private lemma avg_le {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x ∈ Set.Icc (0 : ℝ) 1, f x ≤ g x) : avg f ≤ avg g :=
  intervalIntegral.integral_mono_on zero_le_one
    (hf.intervalIntegrable 0 1) (hg.intervalIntegrable 0 1) h

private lemma avg_sum {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    avg (fun x => f x + g x) = avg f + avg g :=
  intervalIntegral.integral_add (hf.intervalIntegrable 0 1) (hg.intervalIntegrable 0 1)

private lemma avg_scalar (c : ℝ) (f : ℝ → ℝ) :
    avg (fun x => c * f x) = c * avg f :=
  intervalIntegral.integral_const_mul c f

private lemma avg_const (c : ℝ) : avg (fun _ => c) = c := by
  simp [avg, intervalIntegral.integral_const]

private lemma reflect (f : ℝ → ℝ) : avg (fun x => f (1-x)) = avg f := by
  simpa only [avg, sub_self, sub_zero] using
    (intervalIntegral.integral_comp_sub_left (a := 0) (b := 1) f 1)

private lemma opposite_order (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x y : ℝ, (f x - f y) * (g x - g y) ≤ 0) :
    avg (fun x => f x * g x) ≤ avg f * avg g := by
  have hfg : Continuous (fun x => f x * g x) := hf.mul hg
  have key (y : ℝ) : avg (fun x => f x * g x) + f y * g y ≤ g y * avg f + f y * avg g := by
    have hleft : Continuous (fun x => f x * g x + f y * g y) := hfg.add continuous_const
    have hright : Continuous (fun x => g y * f x + f y * g x) :=
      ((continuous_const (y := g y)).mul hf).add ((continuous_const (y := f y)).mul hg)
    have step := avg_le hleft hright (by
      intro x _
      change f x * g x + f y * g y ≤ g y * f x + f y * g x
      nlinarith [h x y])
    have hsum : avg (fun x => f x * g x + f y * g y) = avg (fun x => f x * g x) + avg (fun _ => f y * g y) := by
      have h := avg_sum (f := fun x => f x * g x) (g := fun _ => f y * g y) hfg continuous_const
      simpa only [Pi.add_apply] using h
    have hright' : avg (fun x => g y * f x + f y * g x) = g y * avg f + f y * avg g := by
      have h := avg_sum (f := fun x => g y * f x) (g := fun x => f y * g x)
        ((continuous_const (y := g y)).mul hf) ((continuous_const (y := f y)).mul hg)
      simpa only [Pi.mul_apply, Pi.add_apply, avg_scalar] using h
    have hconst : avg (fun _ => f y * g y) = f y * g y := by
      simpa using avg_const (f y * g y)
    rw [hsum, hconst, hright'] at step
    exact step
  have hleft : Continuous (fun x => avg (fun x => f x * g x) + f x * g x) := continuous_const.add hfg
  have hright : Continuous (fun x => avg f * g x + avg g * f x) :=
    ((continuous_const (y := avg f)).mul hg).add ((continuous_const (y := avg g)).mul hf)
  have outer := avg_le hleft hright (by
    intro y _
    change avg (fun x => f x * g x) + f y * g y ≤ avg f * g y + avg g * f y
    linarith [key y])
  have havg : avg (fun x => avg (fun x => f x * g x) + f x * g x) =
      avg (fun x => f x * g x) + avg (fun x => f x * g x) := by
    have h := avg_sum (f := fun _ => avg (fun x => f x * g x)) (g := fun x => f x * g x)
      continuous_const hfg
    simpa only [Pi.add_apply, avg_const] using h
  have hright' : avg (fun x => avg f * g x + avg g * f x) = avg f * avg g + avg g * avg f := by
    have h := avg_sum (f := fun x => avg f * g x) (g := fun x => avg g * f x)
      ((continuous_const (y := avg f)).mul hg) ((continuous_const (y := avg g)).mul hf)
    have h' : avg (fun x => avg f * g x + avg g * f x) =
        avg (fun x => avg f * g x) + avg (fun x => avg g * f x) := by
      simpa only [Pi.add_apply] using h
    rw [h', avg_scalar, avg_scalar]
  rw [havg, hright'] at outer
  linarith

def pair (a b t : ℝ) := chord a b t + chord a b (1-t)

private lemma pair_eq (a b t : ℝ) :
    pair a b t = (2 * Real.exp ((a+b)/2)) * Real.cosh ((b-a)*(t-1/2)) := by
  rw [Real.cosh_eq]
  unfold pair chord
  rw [show (1-t)*a+t*b = (a+b)/2 + (b-a)*(t-1/2) by ring,
      show (1-(1-t))*a+(1-t)*b = (a+b)/2 + -((b-a)*(t-1/2)) by ring,
      Real.exp_add, Real.exp_add]
  ring

private lemma ordered (r a b x y : ℝ) (h : |x-1/2| ≤ |y-1/2|) :
    weight r y ≤ weight r x ∧ pair a b x ≤ pair a b y := by
  constructor
  · apply Real.exp_le_exp.mpr
    have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs, sq_abs] at hs
    unfold bump
    nlinarith [mul_le_mul_of_nonneg_left hs (sq_nonneg r)]
  · rw [pair_eq, pair_eq]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.cosh_le_cosh.mpr
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

theorem tilt_bound (r a b : ℝ) :
    avg (fun t => weight r t * chord a b t) ≤ K r * LM a b := by
  have hw : Continuous (weight r) := by unfold weight bump; fun_prop
  have hc : Continuous (chord a b) := by unfold chord; fun_prop
  have hr : Continuous (fun t => chord a b (1-t)) := by fun_prop
  have hp : Continuous (pair a b) := hc.add hr
  have H := opposite_order (weight r) (pair a b) hw hp (by
    intro x y
    rcases le_total |x-1/2| |y-1/2| with h | h
    · obtain ⟨hw', hp'⟩ := ordered r a b x y h
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hw') (sub_nonpos.mpr hp')
    · obtain ⟨hw', hp'⟩ := ordered r a b y x h
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hw') (sub_nonneg.mpr hp'))
  have sym (t : ℝ) : weight r (1-t) = weight r t := by
    unfold weight bump
    congr 1
    ring
  have heq : (fun t => weight r t * pair a b t) =
      (fun t => weight r t * chord a b t + weight r (1-t) * chord a b (1-t)) := by
    funext t
    rw [sym t, pair, mul_add]
  have hav : avg (pair a b) = avg (chord a b) + avg (chord a b) := by
    have h : avg (fun t => chord a b t + chord a b (1-t)) =
        avg (chord a b) + avg (fun t => chord a b (1-t)) := by
      exact avg_sum hc hr
    have h' : avg (pair a b) = avg (fun t => chord a b t + chord a b (1-t)) := by
      unfold pair
      rfl
    rw [h', h, reflect]
  have hwr : Continuous (fun t => weight r (1-t) * chord a b (1-t)) := by fun_prop
  have hrev : avg (fun t => weight r (1-t) * chord a b (1-t)) =
      avg (fun t => weight r t * chord a b t) :=
    reflect (fun t => weight r t * chord a b t)
  have hsum : avg (fun t => weight r t * chord a b t +
      weight r (1-t) * chord a b (1-t)) =
      avg (fun t => weight r t * chord a b t) +
      avg (fun t => weight r t * chord a b t) := by
    have h := avg_sum (f := fun t => weight r t * chord a b t)
      (g := fun t => weight r (1-t) * chord a b (1-t)) (hw.mul hc) hwr
    have h' : avg (fun t => weight r t * chord a b t + weight r (1-t) * chord a b (1-t)) =
        avg (fun t => weight r t * chord a b t) +
        avg (fun t => weight r (1-t) * chord a b (1-t)) := by
      simpa only [Pi.add_apply] using h
    rw [h', hrev]
  have hprod : avg (fun t => weight r t * pair a b t) =
      avg (fun t => weight r t * chord a b t) + avg (fun t => weight r t * chord a b t) := by
    rw [heq, hsum]
  rw [hprod, hav] at H
  unfold K LM
  linarith

def Shape (r : ℝ) (f : ℝ → ℝ) : Prop :=
  Continuous f ∧ ConcaveOn ℝ (Set.Icc 0 1) f ∧
  ConvexOn ℝ (Set.Icc 0 1) (fun t => f t - bump r t)

theorem scalar_K (r : ℝ) (f : ℝ → ℝ) (hf : Shape r f) :
    LM (f 0) (f 1) ≤ avg (fun t => Real.exp (f t)) ∧
    avg (fun t => Real.exp (f t)) ≤ K r * LM (f 0) (f 1) := by
  obtain ⟨hc, hlow, hhigh⟩ := hf
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hch : Continuous (chord (f 0) (f 1)) := by unfold chord; fun_prop
  have hwt : Continuous (weight r) := by unfold weight bump; fun_prop
  constructor
  · apply avg_le hch (Real.continuous_exp.comp hc)
    intro t ht
    have hl := hlow.2 h0 h1 (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at hl
    exact Real.exp_le_exp.mpr hl
  · refine le_trans ?_ (tilt_bound r (f 0) (f 1))
    apply avg_le (Real.continuous_exp.comp hc) (hwt.mul hch)
    intro t ht
    have hu := hhigh.2 h0 h1 (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    have hzero : bump r 0 = 0 := by simp [bump]
    have hone : bump r 1 = 0 := by simp [bump]
    simp only [smul_eq_mul, mul_zero, mul_one, zero_add, hzero, hone, sub_zero] at hu
    change Real.exp (f t) ≤ weight r t * chord (f 0) (f 1) t
    unfold weight chord
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)

theorem centered_shape (r : ℝ) : Shape r (bump r) := by
  refine ⟨by unfold bump; fun_prop, ⟨convex_Icc _ _, ?_⟩, ⟨convex_Icc _ _, ?_⟩⟩
  · intro x _ y _ a b ha hb hab
    have ident : bump r (a*x+b*y) - (a*bump r x + b*bump r y) =
        r^2 * a * b * (x-y)^2 / 2 := by
      have h : b = 1-a := by linarith
      rw [h]
      unfold bump
      ring
    simp only [smul_eq_mul]
    apply sub_nonneg.mp
    rw [ident]
    positivity
  · intro x _ y _ a b ha hb hab
    simp [smul_eq_mul]

theorem scalar_K_optimal (r C : ℝ)
    (h : ∀ f : ℝ → ℝ, Shape r f →
      avg (fun t => Real.exp (f t)) ≤ C * LM (f 0) (f 1)) :
    K r ≤ C := by
  have hm : LM (bump r 0) (bump r 1) = 1 := by
    unfold LM chord
    simp [bump, avg_const]
  have H := h (bump r) (centered_shape r)
  rw [hm, mul_one] at H
  exact H

#print axioms BabelScalar.scalar_K
#print axioms BabelScalar.scalar_K_optimal

end BabelScalar

namespace BabelMixture

def h (a t : ℝ) : ℝ := Real.exp (-(a^2 + t^2)/2) * Real.cosh (a*t)
def f (a t : ℝ) : ℝ := -(a^2 + t^2)/2 + Real.log (Real.cosh (a*t))

lemma gaussian_mixture_exp_identity (a t : ℝ) : h a t = Real.exp (f a t) := by
  unfold h f
  rw [Real.exp_add, Real.exp_log (Real.cosh_pos (a*t))]

lemma gaussian_mixture_pos (a t : ℝ) : 0 < h a t := by
  rw [gaussian_mixture_exp_identity]
  exact Real.exp_pos _

lemma gaussian_mixture_log_identity (a t : ℝ) : f a t = Real.log (h a t) := by
  rw [gaussian_mixture_exp_identity, Real.log_exp]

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
  have hco := cosh_hasDeriv a t
  have hq := hsin.div hco hcosh
  convert hq using 1
  field_simp [hcosh]
  have hcs := Real.cosh_sq_sub_sinh_sq (a*t)
  rw [show Real.cosh (a*t)^2 = Real.sinh (a*t)^2 + 1 by linarith]
  ring

lemma f_cont (a : ℝ) : Continuous (f a) := by
  unfold f
  have hlog : Continuous (fun t : ℝ => Real.log (Real.cosh (a*t))) := (by fun_prop : Continuous (fun t : ℝ => Real.cosh (a*t))).log (fun t => (Real.cosh_pos (a*t)).ne')
  exact (by fun_prop : Continuous (fun t : ℝ => -(a^2 + t^2)/2)).add hlog

lemma gaussian_mixture_first_derivative (a t : ℝ) :
    HasDerivAt (f a) (-t + a * Real.tanh (a*t)) t := by
  unfold f
  have h1 : HasDerivAt (fun t : ℝ => -(a^2 + t^2)/2) (-t) t := by
    have hh := (hasDerivAt_const t (a^2)).add (hasDerivAt_pow 2 t)
    have h2 := hh.const_mul (-(1/2 : ℝ))
    convert h2 using 1
    · funext x; simp only [Pi.add_apply]; ring
    · ring
  have h2 := logcosh_hasDeriv a t
  convert h1.add h2 using 1

lemma gaussian_mixture_second_derivative (a t : ℝ) :
    HasDerivAt (fun t => -t + a * Real.tanh (a*t)) (-1 + a^2 / (Real.cosh (a*t))^2) t := by
  have hlin : HasDerivAt (fun t : ℝ => -t) (-1) t := by
    convert (hasDerivAt_id t).neg using 1
    ext x; simp
  have hmain := hlin.add ((tanh_hasDeriv a t).const_mul a)
  convert hmain using 1
  field_simp [Real.cosh_pos (a*t) |>.ne']

lemma f_deriv_eq (a : ℝ) : deriv (f a) = fun t => -t + a * Real.tanh (a*t) := by
  funext t; exact (gaussian_mixture_first_derivative a t).deriv

lemma f_deriv2_eq (a t : ℝ) : deriv (deriv (f a)) t = -1 + a^2 / (Real.cosh (a*t))^2 := by
  rw [f_deriv_eq]
  exact (gaussian_mixture_second_derivative a t).deriv

lemma gaussian_mixture_curvature_bounds (a : ℝ) (ha : |a| ≤ 1) (t : ℝ) :
    -1 ≤ -1 + a^2 / (Real.cosh (a*t))^2 ∧
      -1 + a^2 / (Real.cosh (a*t))^2 ≤ 0 := by
  have ha2 : a^2 ≤ 1 := by
    have h := abs_le.mp ha
    nlinarith [sq_abs a, abs_nonneg a]
  have hcosh : 1 ≤ (Real.cosh (a*t))^2 := by
    have h := Real.one_le_cosh (a*t)
    nlinarith [sq_nonneg (Real.cosh (a*t))]
  have hnonneg : 0 ≤ a^2 / (Real.cosh (a*t))^2 := div_nonneg (sq_nonneg a) (sq_nonneg _)
  have hle : a^2 / (Real.cosh (a*t))^2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact ha2.trans hcosh
  constructor <;> linarith

lemma gaussian_mixture_log_concave (a : ℝ) (ha : |a| ≤ 1) :
    ConcaveOn ℝ (Set.Icc 0 1) (f a) := by
  apply concaveOn_of_deriv2_nonpos (convex_Icc 0 1) (f_cont a).continuousOn
  · intro x hx; exact ((gaussian_mixture_first_derivative a x).differentiableAt).differentiableWithinAt
  · rw [f_deriv_eq]
    intro x hx; exact ((gaussian_mixture_second_derivative a x).differentiableAt).differentiableWithinAt
  · intro x hx
    change deriv (deriv (f a)) x ≤ 0
    rw [f_deriv2_eq]
    exact (gaussian_mixture_curvature_bounds a ha x).2

lemma g_eq (a t : ℝ) : f a t - BabelScalar.bump 1 t = Real.log (Real.cosh (a*t)) - a^2/2 - t/2 := by
  unfold f BabelScalar.bump; ring

lemma g_cont (a : ℝ) : Continuous (fun t => Real.log (Real.cosh (a*t)) - a^2/2 - t/2) := by
  have hlog : Continuous (fun t : ℝ => Real.log (Real.cosh (a*t))) := (by fun_prop : Continuous (fun t : ℝ => Real.cosh (a*t))).log (fun t => (Real.cosh_pos (a*t)).ne')
  have hlin : Continuous (fun t : ℝ => t/2) := by fun_prop
  exact (hlog.sub continuous_const).sub hlin

lemma g_hasDeriv (a t : ℝ) :
    HasDerivAt (fun t => Real.log (Real.cosh (a*t)) - a^2/2 - t/2) (a * Real.tanh (a*t) - 1/2) t := by
  have hlog := logcosh_hasDeriv a t
  have hlin : HasDerivAt (fun t : ℝ => -t/2) (-(1/2 : ℝ)) t := by
    simpa [div_eq_mul_inv, mul_comm] using (hasDerivAt_id t).const_mul (-(1/2 : ℝ))
  have hmain := (hlog.add (hasDerivAt_const t (-(a^2)/2))).add hlin
  convert hmain using 1
  · funext x; simp only [Pi.add_apply]; ring
  · ring

lemma g_hasDeriv2 (a t : ℝ) :
    HasDerivAt (fun t => a * Real.tanh (a*t) - 1/2) (a^2 / (Real.cosh (a*t))^2) t := by
  have hmain := ((tanh_hasDeriv a t).const_mul a).sub (hasDerivAt_const t (1/2 : ℝ))
  convert hmain using 1
  field_simp [Real.cosh_pos (a*t) |>.ne']
  ring

lemma g_deriv_eq (a : ℝ) : deriv (fun t => Real.log (Real.cosh (a*t)) - a^2/2 - t/2) = fun t => a * Real.tanh (a*t) - 1/2 := by
  funext t; exact (g_hasDeriv a t).deriv

lemma g_deriv2_eq (a t : ℝ) : deriv (deriv (fun t => Real.log (Real.cosh (a*t)) - a^2/2 - t/2)) t = a^2 / (Real.cosh (a*t))^2 := by
  rw [g_deriv_eq]
  exact (g_hasDeriv2 a t).deriv

lemma gaussian_mixture_bump_convex (a : ℝ) :
    ConvexOn ℝ (Set.Icc 0 1) (fun t => f a t - BabelScalar.bump 1 t) := by
  have hconv : ConvexOn ℝ (Set.Icc 0 1) (fun t => Real.log (Real.cosh (a*t)) - a^2/2 - t/2) := by
    apply convexOn_of_deriv2_nonneg (convex_Icc 0 1) (g_cont a).continuousOn
    · intro x hx; exact ((g_hasDeriv a x).differentiableAt).differentiableWithinAt
    · rw [g_deriv_eq]
      intro x hx; exact ((g_hasDeriv2 a x).differentiableAt).differentiableWithinAt
    · intro x hx
      change deriv (deriv (fun t => Real.log (Real.cosh (a*t)) - a^2/2 - t/2)) x ≥ 0
      rw [g_deriv2_eq]
      exact div_nonneg (sq_nonneg a) (sq_nonneg _)
  convert hconv using 1
  funext t; exact (g_eq a t)

theorem gaussian_mixture_shape (a : ℝ) (ha : |a| ≤ 1) : BabelScalar.Shape 1 (f a) := by
  exact ⟨f_cont a, gaussian_mixture_log_concave a ha, gaussian_mixture_bump_convex a⟩

theorem gaussian_mixture_scalar_K (a : ℝ) (ha : |a| ≤ 1) :
    BabelScalar.LM (f a 0) (f a 1) ≤
        BabelScalar.avg (fun t => Real.exp (f a t)) ∧
      BabelScalar.avg (fun t => Real.exp (f a t)) ≤
        BabelScalar.K 1 * BabelScalar.LM (f a 0) (f a 1) := by
  exact BabelScalar.scalar_K 1 (f a) (gaussian_mixture_shape a ha)

end BabelMixture
