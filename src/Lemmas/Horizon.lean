module

public import Mathlib

@[expose] public section

noncomputable section
namespace BabelHorizon
open Matrix
open scoped BigOperators Matrix
variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

def energy (Q : Matrix n n ℝ) (d : n → ℝ) : ℝ := dotProduct (Q⁻¹ *ᵥ d) d
def blockCov (Q : Matrix n n ℝ) (H : Matrix m n ℝ) : Matrix m m ℝ := H * Q * Hᵀ

private theorem solve {Q : Matrix n n ℝ} (hq : Q.PosDef) (d : n → ℝ) :
    Q *ᵥ (Q⁻¹ *ᵥ d) = d := by
  have hu : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hq.isUnit
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Q hu, Matrix.one_mulVec]

omit [DecidableEq n] in
private theorem psd_eval {Q : Matrix n n ℝ} (h : Q.PosSemidef) (x : n → ℝ) :
    0 ≤ dotProduct x (Q *ᵥ x) := by
  simpa only [star_trivial] using h.dotProduct_mulVec_nonneg x

omit [DecidableEq n] [DecidableEq m] in
private theorem block_psd {Q : Matrix n n ℝ} (hq : Q.PosDef) (H : Matrix m n ℝ) :
    (blockCov Q H).PosSemidef := by
  simpa only [blockCov, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hq.posSemidef.mul_mul_conjTranspose_same H

def response {T : ℕ} (A : Matrix n n ℝ) (c : n → ℝ) (j : Fin (T+1)) :
    Matrix (Fin (T+1)) n ℝ :=
  Matrix.of fun i k => if j ≤ i then (c ᵥ* (A ^ (i.val-j.val))) k else 0

variable {T : ℕ}

def pathCov (T : ℕ) (A Q : Matrix n n ℝ) (c : n → ℝ) : Matrix (Fin (T+1)) (Fin (T+1)) ℝ :=
  ∑ j : Fin (T+1), blockCov Q (response A c j)

private theorem partial_psd (A Q : Matrix n n ℝ) (c : n → ℝ)
    (hq : Q.PosDef) (s : Finset (Fin (T+1))) :
    (∑ j ∈ s, blockCov Q (response A c j)).PosSemidef := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Matrix.PosSemidef.zero
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (block_psd hq _).add ih

private theorem last_response (A : Matrix n n ℝ) (c : n → ℝ) (hc : c ≠ 0)
    (w : Fin (T+1) → ℝ) (hw : w ≠ 0) :
    ∃ j : Fin (T+1), (response A c j)ᵀ *ᵥ w ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
  let s := Finset.univ.filter (fun j : Fin (T+1) => w j ≠ 0)
  have hs : s.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let j := s.max' hs
  have hj : w j ≠ 0 := (Finset.mem_filter.mp (s.max'_mem hs)).2
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hc
  change c k ≠ 0 at hk
  refine ⟨j, ?_⟩
  intro he
  have hz := congrFun he k
  change (∑ l : Fin (T+1), response A c j l k * w l) = 0 at hz
  rw [Finset.sum_eq_single j] at hz
  · have hd : response A c j j k = c k := by
      simp [response, Matrix.vecMul_one]
    rw [hd] at hz
    exact (mul_ne_zero hk hj) hz
  · intro l _ hlj
    by_cases hwl : w l = 0
    · rw [hwl, mul_zero]
    · have hle : l ≤ j :=
        Finset.le_max' s l (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwl⟩)
      have hn : ¬ j ≤ l := fun h => hlj (le_antisymm hle h)
      simp [response, hn]
  · intro hj'
    exact (hj' (Finset.mem_univ j)).elim

theorem pathCov_posDef (T : ℕ) (A Q : Matrix n n ℝ) (c : n → ℝ)
    (hq : Q.PosDef) (hc : c ≠ 0) : (pathCov T A Q c).PosDef := by
  have hps : (pathCov T A Q c).PosSemidef :=
    partial_psd A Q c hq (Finset.univ : Finset (Fin (T+1)))
  apply Matrix.PosDef.of_dotProduct_mulVec_pos hps.isHermitian
  intro w hw
  obtain ⟨j, hj⟩ := last_response A c hc w hw
  have hstrict : 0 < dotProduct w (blockCov Q (response A c j) *ᵥ w) := by
    unfold blockCov
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec w,
        Matrix.mulVec_transpose]
    simpa only [star_trivial, Matrix.mulVec_transpose] using hq.dotProduct_mulVec_pos hj
  have hrest := psd_eval (partial_psd A Q c hq (Finset.univ.erase j)) w
  rw [star_trivial]
  unfold pathCov
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      Matrix.add_mulVec, dotProduct_add]
  exact add_pos_of_pos_of_nonneg hstrict hrest

def observe (A : Matrix n n ℝ) (c : n → ℝ) (z : Fin (T+1) → n → ℝ) :=
  ∑ j, response A c j *ᵥ z j

private theorem dual_gap (Q : Matrix n n ℝ) (hq : Q.PosDef) (x u : n → ℝ) :
    2 * dotProduct u x - dotProduct u (Q *ᵥ u) ≤ energy Q x := by
  have h := psd_eval hq.posSemidef (Q⁻¹ *ᵥ x - u)
  have cross : dotProduct (Q⁻¹ *ᵥ x) (Q *ᵥ u) = dotProduct u x := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hq.isHermitian.isSymm,
        solve hq, dotProduct_comm]
  rw [Matrix.mulVec_sub, solve hq, sub_dotProduct, dotProduct_sub, dotProduct_sub, cross] at h
  unfold energy
  linarith

theorem path_minimum (T : ℕ) (A Q : Matrix n n ℝ) (c : n → ℝ)
    (hq : Q.PosDef) (hc : c ≠ 0) (y : Fin (T+1) → ℝ) :
    IsLeast {r : ℝ | ∃ z : Fin (T+1) → n → ℝ, observe A c z = y ∧
      (∑ j, energy Q (z j)) = r} (energy (pathCov T A Q c) y) := by
  let w := (pathCov T A Q c)⁻¹ *ᵥ y
  let u := fun j : Fin (T+1) => (response A c j)ᵀ *ᵥ w
  have hw : pathCov T A Q c *ᵥ w = y := solve (pathCov_posDef T A Q c hq hc) y
  have lift : observe A c (fun j => Q *ᵥ u j) = y := by
    unfold pathCov at hw
    rw [Matrix.sum_mulVec] at hw
    simpa only [blockCov, ← Matrix.mulVec_mulVec, observe, u] using hw
  have pairing (z : Fin (T+1) → n → ℝ) (hz : observe A c z = y) :
      (∑ j, dotProduct (u j) (z j)) = dotProduct w y := by
    rw [← hz, observe, dotProduct_sum]
    exact Finset.sum_congr rfl fun j _ => by
      unfold u
      rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
  constructor
  · refine ⟨fun j => Q *ᵥ u j, lift, ?_⟩
    have hu := (Matrix.isUnit_iff_isUnit_det Q).mp hq.isUnit
    simp only [energy, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Q hu, Matrix.one_mulVec]
    exact pairing _ lift
  · rintro _ ⟨z, hz, rfl⟩
    have h := Finset.sum_le_sum (s := Finset.univ) fun j _ => dual_gap Q hq (z j) (u j)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, pairing z hz, pairing _ lift] at h
    change dotProduct w y ≤ _
    linarith

def signal (T : ℕ) (A : Matrix n n ℝ) (c d : n → ℝ) :=
  response A c (0 : Fin (T+1)) *ᵥ d

private theorem energy_nonneg (Q : Matrix n n ℝ) (hq : Q.PosDef) (x : n → ℝ) :
    0 ≤ energy Q x := by
  simpa only [solve hq, energy] using psd_eval hq.posSemidef (Q⁻¹ *ᵥ x)

private theorem reroute (T : ℕ) (A Q : Matrix n n ℝ) (c d v : n → ℝ)
    (hq : Q.PosDef) (hc : c ≠ 0) (hv : dotProduct c v = 0) :
    energy (pathCov T A Q c) (signal T A c d) ≤ energy Q (d - v) + energy Q (A *ᵥ v) := by
  have h := (path_minimum T A Q c hq hc (signal T A c d)).2
  cases T with
  | zero =>
    refine le_trans (h (a := energy Q (d - v)) ⟨fun _ => d - v, ?_, ?_⟩)
      (le_add_of_nonneg_right (energy_nonneg Q hq _))
    · funext i
      fin_cases i
      simp [observe, signal, response, Matrix.mulVec, dotProduct_sub, hv]
    · simp
  | succ T =>
    let z : Fin (T+2) → n → ℝ := Fin.cons (d - v) (Fin.cons (A *ᵥ v) (fun _ => 0))
    refine h ⟨z, ?_, ?_⟩
    · have cancel : response A c (0 : Fin (T+2)) *ᵥ v =
          response A c (0 : Fin (T+1)).succ *ᵥ (A *ᵥ v) := by
        funext i
        cases i using Fin.cases with
        | zero => simp [response, Matrix.mulVec, hv]
        | succ i =>
          change dotProduct (response A c _ _) v = dotProduct (response A c _ _) (A *ᵥ v)
          have r0 : response A c (0 : Fin (T+2)) i.succ = c ᵥ* A ^ (i.val+1) := by
            funext k
            simp [response]
          have r1 : response A c (0 : Fin (T+1)).succ i.succ = c ᵥ* A ^ i.val := by
            funext k
            simp [response]
          rw [r0, r1, pow_succ, ← Matrix.dotProduct_mulVec, ← Matrix.dotProduct_mulVec,
              Matrix.mulVec_mulVec]
      unfold observe signal
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp [z, Matrix.mulVec_sub, cancel]
    · rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp [z, energy]

private theorem cost_pos (A Q : Matrix n n ℝ) (v : n → ℝ)
    (hq : Q.PosDef) (hne : v ≠ 0) :
    0 < energy Q v + energy Q (A *ᵥ v) := by
    apply add_pos_of_pos_of_nonneg _ (energy_nonneg Q hq _)
    have hn : Q⁻¹ *ᵥ v ≠ 0 := fun e => hne (by
      simpa only [e, Matrix.mulVec_zero] using (solve hq v).symm)
    simpa only [energy, star_trivial, solve hq] using hq.dotProduct_mulVec_pos hn

theorem hidden_direction_bound (T : ℕ) (A Q : Matrix n n ℝ) (c d v : n → ℝ)
    (hq : Q.PosDef) (hc : c ≠ 0) (hv : dotProduct c v = 0) (hne : v ≠ 0) :
    (dotProduct (Q⁻¹ *ᵥ d) v)^2 / (energy Q v + energy Q (A *ᵥ v)) ≤
      energy Q d - energy (pathCov T A Q c) (signal T A c d) := by
  have hpos := cost_pos A Q v hq hne
  let t := dotProduct (Q⁻¹ *ᵥ d) v / (energy Q v + energy Q (A *ᵥ v))
  have h := reroute T A Q c d (t • v) hq hc (by rw [dotProduct_smul, hv, smul_zero])
  have cross : dotProduct (Q⁻¹ *ᵥ v) d = dotProduct (Q⁻¹ *ᵥ d) v := by
    calc
      _ = dotProduct (Q⁻¹ *ᵥ v) (Q *ᵥ (Q⁻¹ *ᵥ d)) := by rw [solve hq]
      _ = _ := by rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        hq.isHermitian.isSymm, solve hq, dotProduct_comm]
  have expand : energy Q (d - t • v) + energy Q (A *ᵥ (t • v)) =
      energy Q d - 2 * t * dotProduct (Q⁻¹ *ᵥ d) v +
      t^2 * (energy Q v + energy Q (A *ᵥ v)) := by
    simp only [energy, Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct,
      dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, cross]
    ring
  rw [expand] at h
  have ht : t * (energy Q v + energy Q (A *ᵥ v)) = dotProduct (Q⁻¹ *ᵥ d) v :=
    div_mul_cancel₀ _ hpos.ne'
  rw [sq, mul_div_assoc]
  change dotProduct (Q⁻¹ *ᵥ d) v * t ≤ _
  linarith only [h, congrArg (fun x => t * x) ht]

theorem lossless_iff (T : ℕ) (A Q : Matrix n n ℝ) (c d : n → ℝ)
    (hq : Q.PosDef) (hc : c ≠ 0) :
    energy (pathCov T A Q c) (signal T A c d) = energy Q d ↔
      ∃ a : ℝ, Q⁻¹ *ᵥ d = a • c := by
  constructor
  · intro he
    have annihilate (v : n → ℝ) (hv : dotProduct c v = 0) :
        dotProduct (Q⁻¹ *ᵥ d) v = 0 := by
      by_cases hn : v = 0
      · simp [hn]
      by_contra h
      have hlt := div_pos (sq_pos_of_ne_zero h) (cost_pos A Q v hq hn)
      have hle := hidden_direction_bound T A Q c d v hq hc hv hn
      rw [he, sub_self] at hle
      exact (not_lt_of_ge hle) hlt
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hc
    change c i ≠ 0 at hi
    refine ⟨(Q⁻¹ *ᵥ d) i / c i, ?_⟩
    funext k
    have h := annihilate (c i • Pi.single k 1 - c k • Pi.single i 1) (by
      simp [dotProduct_sub, dotProduct_smul, mul_comm])
    simp [dotProduct_sub, dotProduct_smul] at h
    change (Q⁻¹ *ᵥ d) k = (Q⁻¹ *ᵥ d) i / c i * c k
    rw [div_mul_eq_mul_div, eq_div_iff hi]
    linarith
  · rintro ⟨a, ha⟩
    apply le_antisymm
    · simpa [energy] using reroute T A Q c d 0 hq hc (by simp)
    obtain ⟨z, hz, he⟩ := (path_minimum T A Q c hq hc (signal T A c d)).1
    have first : dotProduct c (z 0) = dotProduct c d := by
      have h := congrFun hz 0
      unfold observe signal at h
      rw [Fin.sum_univ_succ, Pi.add_apply, Finset.sum_apply] at h
      simpa [Matrix.mulVec, response] using h
    have hcross : dotProduct (Q⁻¹ *ᵥ d) (z 0) = dotProduct (Q⁻¹ *ᵥ d) d := by
      rw [ha, smul_dotProduct, first, smul_dotProduct]
    rw [← he, Fin.sum_univ_succ]
    refine le_add_of_le_of_nonneg ?_ (Finset.sum_nonneg fun _ _ => energy_nonneg Q hq _)
    have h := dual_gap Q hq (z 0) (Q⁻¹ *ᵥ d)
    rw [solve hq, hcross] at h
    unfold energy at *
    linarith

theorem sharp_channel (T : ℕ) (A : Matrix n n ℝ) (c v : n → ℝ) (b : ℝ)
    (hc : dotProduct c c = 1) (hv : dotProduct v v = 1) (ho : dotProduct c v = 0)
    (hf : A *ᵥ v = b • c) (hb : c ᵥ* A = b • v) :
    energy (pathCov (T+1) A 1 c) (signal (T+1) A c v) = b^2 / (1 + b^2) := by
  have hc0 : c ≠ 0 := by intro h; simp [h] at hc
  have hv0 : v ≠ 0 := by intro h; simp [h] at hv
  have hq : (1 : Matrix n n ℝ).PosDef := Matrix.PosDef.one
  have hp : 0 < 1 + b^2 := by positivity
  apply le_antisymm
  · have h := hidden_direction_bound (T+1) A 1 c v v hq hc0 ho hv0
    simp [energy, hf, smul_dotProduct, dotProduct_smul, hc, hv, ← sq] at h
    have hsum : 1 / (1 + b^2) + b^2 / (1 + b^2) = 1 := by
      rw [← add_div, div_self hp.ne']
    rw [one_div] at hsum
    unfold energy
    linarith
  · obtain ⟨z, hz, he⟩ := (path_minimum (T+1) A 1 c hq hc0 (signal (T+1) A c v)).1
    have second : b * dotProduct v (z 0) + dotProduct c (z 1) = b := by
      have h := congrFun hz 1
      unfold observe signal at h
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Pi.add_apply, Pi.add_apply,
          Finset.sum_apply] at h
      have r0 : response A c (0 : Fin (T+2)) 1 = b • v := by
        funext k
        simp [response, hb]
      have r1 : response A c (0 : Fin (T+1)).succ 1 = c := by
        funext k
        simp [response]
      have r2 (j : Fin T) : response A c j.succ.succ 1 = 0 := by
        have hj : ¬j.succ.succ ≤ (1 : Fin (T+2)) := by
          change ¬j.val + 1 + 1 ≤ 1
          omega
        funext k
        simp [response, hj]
      simp only [Matrix.mulVec, r0, r1, r2, zero_dotProduct, Finset.sum_const_zero,
        add_zero, smul_dotProduct, smul_eq_mul, hv, mul_one] at h
      exact h
    rw [← he, Fin.sum_univ_succ, Fin.sum_univ_succ, ← add_assoc]
    refine le_add_of_le_of_nonneg ?_ (Finset.sum_nonneg fun _ _ => energy_nonneg 1 hq _)
    let t := b / (1 + b^2)
    have h0 := dual_gap 1 hq (z 0) ((t*b) • v)
    have h1 := dual_gap 1 hq (z 1) (t • c)
    simp only [Matrix.one_mulVec, smul_dotProduct, dotProduct_smul, smul_eq_mul, hc, hv] at h0 h1
    have ht : t * (1 + b^2) = b := div_mul_cancel₀ _ hp.ne'
    rw [show b^2 / (1 + b^2) = b * t by unfold t; rw [← mul_div_assoc, ← sq]]
    change b * t ≤ energy 1 (z 0) + energy 1 (z 1)
    linarith only [h0, h1, congrArg (fun x => t * x) second, congrArg (fun x => t * x) ht]

end BabelHorizon
