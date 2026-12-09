-- ArithmeticJets/PhaseMean.lean
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Tactic

/-! # Finite means for resonant and nonresonant frequencies -/

@[expose] public section
namespace ArithmeticJets.PhaseBox

open scoped ComplexConjugate

/-- Subtract the part at frequency one. The error is uniform over translated blocks,
including when the base lies strictly inside the disk. -/
theorem mean_bound (N m : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) {E : ℝ} (hE : 0 ≤ E)
    (hg : z ≠ 1 → 1 ≤ E * ‖z - 1‖) :
    ‖(∑ n ∈ Finset.range N, z ^ (m + n)) - (N : ℂ) * (if z = 1 then 1 else 0)‖ ≤
      2 * E := by
  by_cases he : z = 1
  · subst z
    simpa using (show 0 ≤ 2 * E by positivity)
  rw [ite_eq_right he, mul_zero, sub_zero]
  have hp (n : ℕ) : ‖z ^ n‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hz
  simp_rw [pow_add, ← Finset.mul_sum]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr (sub_ne_zero.mpr he))
  rw [← norm_mul, mul_assoc, geom_sum_mul, norm_mul, mul_assoc]
  calc
    _ ≤ ‖z ^ N - 1‖ := mul_le_of_le_one_left (norm_nonneg _) (hp m)
    _ ≤ ‖z ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ ≤ 2 := by rw [norm_one]; linarith [hp N]
    _ ≤ _ := le_mul_of_one_le_right (by norm_num) (hg he)

/-- A twist by unit phases resonates exactly when multiplication by the original
frequency sends the first phase to the second. -/
theorem twist_bound (N m : ℕ) (b x y : ℂ) (hb : ‖b‖ ≤ 1) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    {E : ℝ} (hE : 0 ≤ E) (hg : b * x ≠ y → 1 ≤ E * ‖b * x - y‖) :
    ‖(∑ n ∈ Finset.range N, (b * x * conj y) ^ (m + n)) -
      (N : ℂ) * (if b * x = y then 1 else 0)‖ ≤ 2 * E := by
  have hnorm : ‖b * x * conj y - 1‖ = ‖b * x - y‖ := by
    have hc : y * conj y = 1 := by rw [Complex.mul_conj', hy]; simp
    rw [← hc, ← sub_mul, norm_mul, Complex.norm_conj, hy, mul_one]
  have he : b * x * conj y = 1 ↔ b * x = y := by
    rw [← sub_eq_zero, ← norm_eq_zero, hnorm, norm_eq_zero, sub_eq_zero]
  simp only [← he]
  apply mean_bound N m _ hE
  · intro hn
    rw [hnorm]
    exact hg (mt he.mpr hn)
  · simpa only [norm_mul, Complex.norm_conj, hx, hy, mul_one] using hb

end ArithmeticJets.PhaseBox
