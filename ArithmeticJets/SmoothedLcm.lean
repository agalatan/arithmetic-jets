-- ArithmeticJets/SmoothedLcm.lean
module

public import ArithmeticJets.SimultaneousMinima
public import ArithmeticJets.SmoothedError
public import ArithmeticJets.SmoothedTransform
public import ArithmeticJets.SmoothedKernel

/-! # A direct cubic bound and the strict weighted LCM test through 21513 -/

@[expose] public section
namespace ArithmeticJets.Smoothed

open Finset SimultaneousMinima

/-- The cubic coefficient from a signed quadratic kernel, with explicit error. -/
theorem weighted_log_lcm_cubic (s : Finset ℕ) (a : ℕ → ℝ) (Q : ℝ) (t : ℕ)
    (ht : 0 < t) (hs : ∀ d ∈ s, 0 < d ∧ d ≤ t) (hz : ∑ d ∈ s, a d / d = 0)
    (h : ∀ u : ℕ, 0 < u → u ≤ t →
      ∑ d ∈ s, a d * (∑ j ∈ Icc 1 (t / (u * d)),
        ((t : ℝ) ^ 2 - ((u : ℝ) * d * j) ^ 2)) ≤ Q * ((t : ℝ) ^ 2 - (u : ℝ) ^ 2)) :
    -(2 / 3 : ℝ) * (∑ d ∈ s, a d / d * Real.log d) * (t : ℝ) ^ 3 -
      ((∑ d ∈ s, |a d|) * (3 / 16) - (∑ d ∈ s, a d) * (15 / 16)) * (t : ℝ) ^ 2 ≤
      Q * ∑ j ∈ range t, (2 * (j : ℝ) + 1) * Real.log (Nat.lcmUpto j) := by
  refine le_trans ?_ (weighted_log_lcm_lower s a Q t h)
  calc
    _ = ∑ d ∈ s, (a d / d * ((t : ℝ) ^ 3 * (2 / 3 * Real.log t - 8 / 9)) -
        a d / d * Real.log d * (2 / 3 * (t : ℝ) ^ 3) +
        a d * ((t : ℝ) ^ 2 * (15 / 16)) - |a d| * ((t : ℝ) ^ 2 * (3 / 16))) := by
      rw [sum_sub_distrib, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul,
        ← sum_mul, ← sum_mul, hz]
      ring
    _ ≤ _ := by
      refine sum_le_sum fun d hd ↦ ?_
      obtain ⟨hd0, hdt⟩ := hs d hd
      have he := mul_le_mul_of_nonneg_left (weighted_log_uniform hd0 hdt) (abs_nonneg (a d))
      rw [← abs_mul, Real.log_div (by positivity) (by positivity)] at he
      simp only [div_eq_mul_inv] at he ⊢
      linarith only [(abs_le.mp he).1]

/-- A fixed factorial kernel gives an unconditional cubic with quadratic error. -/
theorem smoothed_lcm_lower {t : ℕ} (ht : 16 ≤ t) :
    (33 : ℝ) / 50 * (t : ℝ) ^ 3 - 1301 / 400 * (t : ℝ) ^ 2 ≤
      ∑ j ∈ Ico 1 t, (2 * (j : ℝ) + 1) * Real.log (Nat.lcmUpto j) := by
  obtain ⟨hz, hsum, habs, _⟩ := weight_moments
  have hs : ∀ d ∈ Icc 1 16, 0 < d ∧ d ≤ t := fun d hd =>
    ⟨(mem_Icc.mp hd).1, (mem_Icc.mp hd).2.trans ht⟩
  have h := weighted_log_lcm_cubic _ _ _ t (by omega) hs hz (kernel_dilated t)
  rw [habs, hsum] at h
  rw [sum_Ico_eq_sum_range_weighted_lcm]
  linarith only [h, mul_le_mul_of_nonneg_right log_margin (pow_nonneg (Nat.cast_nonneg t) 3)]

/-- Concavity of the squared comparison reduces the full interval to its endpoints. -/
theorem sqrt_margin {x : ℝ} (hl : 16 ≤ x) (hu : x ≤ 21513) :
    x / 150 + 1301 / 400 < Real.sqrt x := by
  have hs : (x / 150 + 1301 / 400) ^ 2 < x := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]
  nlinarith [Real.sqrt_nonneg x, Real.sq_sqrt (by linarith : 0 ≤ x)]

/-- The strict exponent-one target, without enumerating LCM values beyond the base cases. -/
theorem smoothed_lcm_target {t : ℕ} (ht : 1 ≤ t) (hu : t ≤ 21513) :
    (2 : ℝ) / 3 * (t : ℝ) ^ 3 - (t : ℝ) ^ 2 * Real.sqrt t <
      ∑ j ∈ Ico 1 t, (2 * (j : ℝ) + 1) * Real.log (Nat.lcmUpto j) := by
  by_cases h : 16 ≤ t
  · have hm := sqrt_margin (x := t) (by exact_mod_cast h) (by exact_mod_cast hu)
    refine lt_of_lt_of_le ?_ (smoothed_lcm_lower h)
    linarith only [mul_lt_mul_of_pos_left hm (by positivity : 0 < (t : ℝ) ^ 2)]
  · exact lcm_rh_target_one_to_twentyFive ht (by omega)

end ArithmeticJets.Smoothed
