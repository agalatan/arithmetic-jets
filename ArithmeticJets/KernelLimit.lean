-- ArithmeticJets/KernelLimit.lean
module

public import ArithmeticJets.KernelMass
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-! # Exact cancellation of the common harmonic divergence -/

@[expose] public section
noncomputable section
namespace ArithmeticJets.Kernel

open Finset Filter Topology

/-- Summing up to a finite endpoint leaves two explicit boundary terms. -/
theorem mass_ramp {k N : ℕ} (hk : 0 < k) (hle : k ≤ N) :
    mass N (ramp k) = 2 / (3 * (k : ℝ)) - 1 / (N : ℝ) + (k : ℝ)^2 / (3 * (N : ℝ)^3) := by
  induction N, hle using Nat.le_induction with
  | base =>
    have hzero : ∀ n ≤ k, ramp k n = 0 := by
      intro n hn
      rcases hn.eq_or_lt with rfl | h
      · simp [ramp]
      · simp [ramp, h.not_ge]
    have hm : mass k (ramp k) = 0 := by
      refine sum_eq_zero fun n hn ↦ ?_
      have hn' := (mem_Ico.mp hn).2
      rw [hzero n hn'.le, hzero (n + 1) hn']
      simp
    rw [hm]
    field_simp
    ring
  | succ N hN ih =>
    have h0 := hk.trans_le hN
    unfold mass at ih ⊢
    rw [sum_Ico_succ_top (show 1 ≤ N from h0), ih]
    simp only [left, right, ramp, ite_eq_left hN, ite_eq_left (Nat.le_succ_of_le hN),
      Nat.cast_succ]
    field_simp
    ring

/-- Pad a rampSum by ramps that still vanish at the evaluation point. -/
theorem rampSum_pad {d n N : ℕ} (hd : 0 < d) (hn : n ≤ N) :
    rampSum d n = ∑ j ∈ Icc 1 (N / d), ramp (d * j) n := by
  calc
    _ = ∑ j ∈ Icc 1 (n / d), ramp (d * j) n := by
      refine sum_congr rfl fun j hj ↦ ?_
      have h := (Nat.le_div_iff_mul_le hd).mp (mem_Icc.mp hj).2
      rw [Nat.mul_comm] at h
      simp only [ramp, ite_eq_left h, Nat.cast_mul]
    _ = _ := by
      refine sum_subset (Icc_subset_Icc le_rfl (Nat.div_le_div_right hn)) ?_
      intro j hj hout
      have h : ¬d * j ≤ n := by
        intro hle
        rw [Nat.mul_comm] at hle
        exact hout (mem_Icc.mpr ⟨(mem_Icc.mp hj).1, (Nat.le_div_iff_mul_le hd).mpr hle⟩)
      simp [ramp, h]

/-- Every sample in the finite mass uses the same padded list of ramps. -/
theorem mass_rampSum {d N : ℕ} (hd : 0 < d) :
    mass N (rampSum d) = ∑ j ∈ Icc 1 (N / d), mass N (ramp (d * j)) := by
  unfold mass
  rw [sum_comm (s := Icc 1 (N / d))]
  refine sum_congr rfl fun n hn ↦ ?_
  have h := (mem_Ico.mp hn).2
  rw [rampSum_pad hd h.le, rampSum_pad hd (show n + 1 ≤ N from h), mul_sum, mul_sum,
    sum_add_distrib]

/-- Summing the closed formulas for the first `k` ramps gives a harmonic term
and the polynomial corrections from the upper endpoint. -/
theorem sum_ramp_formula {d m : ℕ} (hd : 0 < d) (hm : 0 < m) (k : ℕ) :
    (∑ j ∈ Icc 1 k, (2 / (3 * ((d : ℝ) * j)) - 1 / ((d : ℝ) * m) +
      ((d : ℝ) * j) ^ 2 / (3 * ((d : ℝ) * m) ^ 3))) =
    (2 / 3 * (harmonic k : ℝ) - (k : ℝ) / m +
      (k : ℝ) * (k + 1) * (2 * k + 1) / (18 * (m : ℝ) ^ 3)) / d := by
  induction k with
  | zero => simp [harmonic_zero]
  | succ k ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ k + 1), ih, harmonic_succ]
    push_cast
    field_simp
    ring

/-- The non-harmonic part is a constant plus two explicitly decaying corrections. -/
theorem mass_rampSum_mul {d m : ℕ} (hd : 0 < d) (hm : 0 < m) :
    mass (d * m) (rampSum d) = (2 / 3 * (harmonic m : ℝ) - 8 / 9 +
      1 / (6 * (m : ℝ)) + 1 / (18 * (m : ℝ) ^ 2)) / d := by
  rw [mass_rampSum hd, Nat.mul_div_cancel_left _ hd]
  refine Eq.trans (sum_congr rfl fun j hj ↦ ?_) ((sum_ramp_formula hd hm m).trans ?_)
  · obtain ⟨hj, hjm⟩ := mem_Icc.mp hj
    rw [mass_ramp (Nat.mul_pos hd hj) (Nat.mul_le_mul_left d hjm)]
    push_cast
    rfl
  · field_simp
    ring

/-- The normalized cubic coefficient of the signed factorial estimate. -/
def coefficient (s : Finset ℕ) (a : ℕ → ℝ) : ℝ :=
  -(2 / 3 : ℝ) * (∑ d ∈ s, a d / d * Real.log d)

def center (n : ℕ) : ℝ :=
  2 / 3 * (Real.log n + Real.eulerMascheroniConstant) - 8 / 9

theorem mass_ramp_limit :
    Tendsto (fun n : ℕ ↦ mass n (ramp 1)) atTop (𝓝 (2 / 3 : ℝ)) := by
  have h : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have e := (tendsto_const_nhds (x := (2 / 3 : ℝ)) |>.sub h).add ((h.pow 3).div_const 3)
  norm_num at e
  apply e.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [mass_ramp (by norm_num) hn]
  push_cast
  ring

theorem mass_rampSum_limit {d : ℕ} (hd : 0 < d) :
    Tendsto (fun m : ℕ ↦ mass (d * m) (rampSum d) - center (d * m) / d)
      atTop (𝓝 (-(2 / 3 : ℝ) * Real.log d / d)) := by
  have h : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hlog := Real.tendsto_harmonic_sub_log.sub
    (tendsto_const_nhds (x := Real.eulerMascheroniConstant + Real.log d))
  have e := ((((hlog.const_mul (2 / 3 : ℝ)).add (h.div_const 6)).add
    ((h.pow 2).div_const 18)).div_const (d : ℝ))
  rw [show (2 / 3 * (Real.eulerMascheroniConstant -
      (Real.eulerMascheroniConstant + Real.log d)) + 0 / 6 + 0 ^ 2 / 18) / d =
      -(2 / 3 : ℝ) * Real.log d / d by ring] at e
  apply e.congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  rw [mass_rampSum_mul hd hm, center, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
  ring

/-- Exact limiting mass of the slack along arbitrary common multiples. -/
theorem mass_gap_limit {s : Finset ℕ} {a : ℕ → ℝ} {L : ℕ} (hL : 0 < L)
    (hd : ∀ d ∈ s, d ∣ L) (hz : ∑ d ∈ s, a d / d = 0) :
    Tendsto (fun m : ℕ ↦ mass (L * m) (gap s a)) atTop (𝓝 (2 / 3 - coefficient s a)) := by
  have grow (q : ℕ) (hq : 0 < q) : Tendsto (fun m : ℕ ↦ q * m) atTop atTop :=
    tendsto_atTop_mono (fun m ↦ Nat.le_mul_of_pos_left m hq) tendsto_id
  have hsum : Tendsto (fun m : ℕ ↦ ∑ d ∈ s,
      a d * (mass (L * m) (rampSum d) - center (L * m) / d))
      atTop (𝓝 (∑ d ∈ s, a d * (-(2 / 3 : ℝ) * Real.log d / d))) := by
    refine tendsto_finsetSum s fun d hds ↦ ?_
    obtain ⟨q, hq⟩ := hd d hds
    have hpos := Nat.pos_of_mul_pos_left (hq ▸ hL : 0 < d * q)
    have hdpos := Nat.pos_of_mul_pos_right (hq ▸ hL : 0 < d * q)
    rw [hq]
    simpa only [Function.comp_def, mul_assoc] using
      ((mass_rampSum_limit hdpos).comp (grow q hpos)).const_mul (a d)
  have he : (∑ d ∈ s, a d * (-(2 / 3 : ℝ) * Real.log d / d)) = coefficient s a := by
    rw [coefficient, mul_sum]
    exact sum_congr rfl fun d _ ↦ by ring
  rw [he] at hsum
  apply ((mass_ramp_limit.comp (grow L hL)).sub hsum).congr
  intro m
  rw [mass_gap]
  simp only [Function.comp_apply, mul_sub, sum_sub_distrib]
  have hc : ∑ d ∈ s, a d * (center (L * m) / d) = 0 := by
    rw [show (∑ d ∈ s, a d * (center (L * m) / d)) =
        (∑ d ∈ s, a d / d) * center (L * m) by
      rw [sum_mul]
      exact sum_congr rfl fun d _ ↦ by ring]
    rw [hz, zero_mul]
  rw [hc, sub_zero]

end ArithmeticJets.Kernel
end
