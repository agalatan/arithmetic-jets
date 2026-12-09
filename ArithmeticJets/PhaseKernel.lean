-- ArithmeticJets/PhaseKernel.lean
module

public import ArithmeticJets.PhaseMean

/-!
# A positive kernel on distinct phase products

An exact resonance sends x to y = b x. For an orbit target t every such
pair contributes the same phase b^t. Nonresonant pairs cost at most twice
the inverse separation, uniformly in the start of the observed block.
-/

@[expose] public section
noncomputable section
namespace ArithmeticJets.PhaseBox

open scoped ComplexConjugate
open Finset

def weight (A : Finset ℂ) (t n : ℕ) : ℝ := ‖∑ x ∈ A, conj (x ^ t) * x ^ n‖ ^ 2

def hits (A : Finset ℂ) (b : ℂ) := (A.filter fun x ↦ b * x ∈ A).card

theorem expand_weight (A : Finset ℂ) (t n : ℕ) (b : ℂ) :
    (weight A t n : ℂ) * b ^ n =
      ∑ x ∈ A, ∑ y ∈ A, (conj (x ^ t) * y ^ t) * (b * x * conj y) ^ n := by
  unfold weight
  rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, sum_mul_sum, sum_mul]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [sum_mul]
  refine sum_congr rfl fun y _ ↦ ?_
  simp only [map_mul, map_pow, starRingEnd_self_apply, mul_pow]
  ring

/-- All resonant pairs for one frequency have the same phase. -/
theorem resonance_sum (A : Finset ℂ) (ha : ∀ x ∈ A, ‖x‖ = 1) (t N : ℕ) (b : ℂ) :
    (∑ x ∈ A, ∑ y ∈ A, (conj (x ^ t) * y ^ t) *
      ((N : ℂ) * (if b * x = y then 1 else 0))) = (N : ℂ) * hits A b * b ^ t := by
  have step (x : ℂ) (hx : x ∈ A) :
      (∑ y ∈ A, (conj (x ^ t) * y ^ t) * ((N : ℂ) * (if b * x = y then 1 else 0))) =
      if b * x ∈ A then (N : ℂ) * b ^ t else 0 := by
    have hu : x ^ t * conj (x ^ t) = 1 := by
      rw [Complex.mul_conj', norm_pow, ha x hx]
      simp
    simp only [mul_ite, mul_one, mul_zero, sum_ite_eq, mul_pow]
    split
    · linear_combination (N : ℂ) * b ^ t * hu
    · rfl
  rw [sum_congr rfl step, ← sum_filter, sum_const, nsmul_eq_mul]
  unfold hits
  ring

/-- One observed Fourier coefficient and its resonant contribution. -/
theorem kernel_mean (A : Finset ℂ) (ha : ∀ x ∈ A, ‖x‖ = 1) (t N m : ℕ)
    (b : ℂ) (hb : ‖b‖ ≤ 1) {E : ℝ} (hE : 0 ≤ E)
    (hg : ∀ x ∈ A, ∀ y ∈ A, b * x ≠ y → 1 ≤ E * ‖b * x - y‖) :
    ‖(∑ n ∈ range N, (weight A t (m + n) : ℂ) * b ^ (m + n)) -
      (N : ℂ) * hits A b * b ^ t‖ ≤ A.card * (A.card * (2 * E)) := by
  simp_rw [expand_weight]
  rw [sum_comm, ← resonance_sum A ha, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  suffices hh : ∀ x ∈ A,
      ‖(∑ n ∈ range N, ∑ y ∈ A, (conj (x ^ t) * y ^ t) *
        (b * x * conj y) ^ (m + n)) -
        ∑ y ∈ A, (conj (x ^ t) * y ^ t) * ((N : ℂ) * (if b * x = y then 1 else 0))‖ ≤
        A.card * (2 * E) by
    simpa only [sum_const, nsmul_eq_mul] using sum_le_sum hh
  intro x hx
  rw [sum_comm, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun y hy ↦ ?_
  rw [← mul_sum, ← mul_sub, norm_mul, norm_mul, Complex.norm_conj, norm_pow,
    norm_pow, ha x hx, ha y hy, one_pow, one_mul, one_mul]
  exact twist_bound N m b x y hb (ha x hx) (ha y hy) hE (hg x hx y hy)

end ArithmeticJets.PhaseBox
