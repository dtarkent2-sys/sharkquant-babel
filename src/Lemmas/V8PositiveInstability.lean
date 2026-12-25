module

public import Lemmas.V8Counterexamples

@[expose] public section


theorem v8_H_positive_disturbance_unbounded :
    ∀ R, ∃ n, R < |disturbedOrbit (5/4 : ℝ) 0 (fun _ => (1/4 : ℝ)) 1 n| := by
  have hclosed : ∀ n, 1 ≤ disturbedOrbit (5/4 : ℝ) 0 (fun _ => (1/4 : ℝ)) 1 n := by
    intro n
    induction n with
    | zero => norm_num [disturbedOrbit]
    | succ n ih =>
        rw [disturbedOrbit_succ]
        have hpos : 0 ≤ disturbedOrbit (5/4 : ℝ) 0 (fun _ => (1/4 : ℝ)) 1 n := le_trans zero_le_one ih
        nlinarith
  have hlower : ∀ n, (5/4 : ℝ) ^ n ≤ disturbedOrbit (5/4 : ℝ) 0 (fun _ => (1/4 : ℝ)) 1 n := by
    intro n
    induction n with
    | zero => norm_num [disturbedOrbit]
    | succ n ih =>
        rw [disturbedOrbit_succ]
        have hpow : (5/4 : ℝ) ^ (n+1) = (5/4) * (5/4 : ℝ)^n := by ring
        have hnon : 0 ≤ disturbedOrbit (5/4 : ℝ) 0 (fun _ => (1/4 : ℝ)) 1 n := le_trans zero_le_one (hclosed n)
        rw [hpow]
        nlinarith [pow_pos (by norm_num : (0:ℝ) < 5/4) n]
  have habs : ∀ n, (5/4 : ℝ)^n ≤ |disturbedOrbit (5/4 : ℝ) 0 (fun _ => (1/4 : ℝ)) 1 n| := by
    intro n
    rw [abs_of_nonneg (le_trans (by norm_num : (0:ℝ) ≤ 1) (hclosed n))]
    exact hlower n
  intro R
  have ht := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 5/4)
  have hev : ∀ᶠ n in Filter.atTop, R < (5/4 : ℝ)^n := by
    apply ht.eventually
    exact Filter.eventually_gt_atTop R
  obtain ⟨n, hn⟩ := hev.exists
  exact ⟨n, lt_of_lt_of_le hn (habs n)⟩
