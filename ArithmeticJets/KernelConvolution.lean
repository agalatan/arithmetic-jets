-- ArithmeticJets/KernelConvolution.lean
module

public import ArithmeticJets.KernelSlope
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-! # A weighted estimate for elementary Möbius inversion -/

@[expose] public section
namespace ArithmeticJets.Kernel

open Finset ArithmeticFunction

/-- After the first term, the reciprocal cubes are dominated by consecutive
differences of reciprocals. Retain the final reciprocal in the finite sum. -/
theorem reciprocal_cubes {n : ℕ} (hn : 1 ≤ n) :
    (∑ k ∈ Icc 1 n, 1 / (k : ℝ) ^ 3) ≤ 5 / 4 - 1 / (4 * (n : ℝ)) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    push_cast
    have hk0 : 0 < (k : ℝ) := by exact_mod_cast hk
    have h : 1 / ((k : ℝ) + 1) ^ 3 ≤ 1 / (4 * k) - 1 / (4 * (k + 1)) := by
      rw [show 1 / (4 * (k : ℝ)) - 1 / (4 * (k + 1)) = 1 / (4 * k * (k + 1)) by
        field_simp
        ring]
      apply one_div_le_one_div_of_le (by positivity)
      linarith only [mul_nonneg (sq_nonneg ((k : ℝ) - 1))
        (by positivity : 0 ≤ (k : ℝ) + 1)]
    linarith

/-- Each term occurs once at every multiple of its index. The reciprocal cubes
of the positive multipliers have sum at most five quarters. -/
theorem sum_divisor_bound (b : ℕ → ℝ) (hb : ∀ n : ℕ, 0 ≤ b n) (N : ℕ) :
    (∑ n ∈ Icc 1 N, (∑ d ∈ n.divisors, b d) / (n : ℝ) ^ 3) ≤
      5 / 4 * ∑ d ∈ Icc 1 N, b d / (d : ℝ) ^ 3 := by
  calc
    _ = ∑ n ∈ Icc 1 N, ∑ d ∈ Icc 1 N, if d ∣ n then b d / (n : ℝ) ^ 3 else 0 := by
      refine sum_congr rfl fun n hn ↦ ?_
      obtain ⟨hl, hu⟩ := mem_Icc.mp hn
      have hdiv : (Icc 1 N).filter (· ∣ n) = n.divisors := by
        ext d
        rw [mem_filter]
        exact ⟨fun h ↦ Nat.mem_divisors.mpr ⟨h.2, by omega⟩, fun h ↦
          ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors h, (Nat.divisor_le h).trans hu⟩,
            Nat.dvd_of_mem_divisors h⟩⟩
      rw [← sum_filter, hdiv, Finset.sum_div]
    _ ≤ _ := by
      rw [sum_comm, mul_sum]
      refine sum_le_sum fun d hd ↦ ?_
      obtain ⟨hd0, hdN⟩ := mem_Icc.mp hd
      rw [← sum_filter]
      calc
        _ = (∑ k ∈ Icc 1 (N / d), 1 / (k : ℝ) ^ 3) * (b d / (d : ℝ) ^ 3) := by
          rw [sum_mul]
          symm
          refine sum_bij (fun k _ ↦ k * d) ?_ ?_ ?_ ?_
          · intro k hk
            obtain ⟨hk0, hkN⟩ := mem_Icc.mp hk
            exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hk0 hd0,
              (Nat.le_div_iff_mul_le hd0).mp hkN⟩, dvd_mul_left _ _⟩
          · exact fun _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_right hd0 h
          · intro n hn
            obtain ⟨hn, hdvd⟩ := mem_filter.mp hn
            obtain ⟨hn0, hnN⟩ := mem_Icc.mp hn
            exact ⟨n / d, mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn0 hdvd) hd0,
              Nat.div_le_div_right hnN⟩, Nat.div_mul_cancel hdvd⟩
          · intro k _
            rw [Nat.cast_mul, mul_pow, div_mul_div_comm, one_mul]
        _ ≤ _ := by
          have h := reciprocal_cubes (Nat.div_pos hdN hd0)
          exact mul_le_mul_of_nonneg_right (h.trans (sub_le_self _ (by positivity)))
            (div_nonneg (hb d) (by positivity))

/-- Möbius inversion transfers the divisor-sum errors to a coefficient error.
Every divisor contributes with a multiplier of absolute value at most one. -/
theorem inversion_bound {s : Finset ℕ} {a : ℕ → ℝ} {n : ℕ} (hn : 0 < n) :
    |weightAt s a n - (moebius n : ℝ)| ≤
      ∑ d ∈ n.divisors, |(∑ k ∈ d.divisors, weightAt s a k) - (if d = 1 then 1 else 0)| := by
  let g (d : ℕ) := (∑ k ∈ d.divisors, weightAt s a k) - (if d = 1 then 1 else 0)
  have he : ∀ d > 0, (∑ k ∈ d.divisors, (weightAt s a k - (moebius k : ℝ))) = g d := by
    intro d _
    unfold g
    rw [sum_sub_distrib, ← Int.cast_sum, ← coe_mul_zeta_apply, moebius_mul_coe_zeta,
      ArithmeticFunction.one_apply]
    simp
  have hi := sum_eq_iff_sum_mul_moebius_eq.mp he n hn
  rw [Nat.sum_divisorsAntidiagonal' (fun i j ↦ (moebius i : ℝ) * g j)] at hi
  rw [← hi]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine sum_le_sum fun d hd ↦ ?_
  rw [abs_mul]
  have hμ : |(moebius (n / d) : ℝ)| ≤ 1 := by
    exact_mod_cast abs_moebius_le_one (n := n / d)
  exact mul_le_of_le_one_left (abs_nonneg _) hμ

end ArithmeticJets.Kernel
