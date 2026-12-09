-- ArithmeticJets/SkolemWave.lean
module

public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Tactic
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.RingTheory.Polynomial.Pochhammer

/-! # The shift, its generalized eigenvectors and exact annihilation orders -/

@[expose] public section
noncomputable section
namespace ArithmeticJets.Skolem
open Polynomial Module
abbrev SeqC := ℕ → ℂ

def shift : Module.End ℂ SeqC where
  toFun f n := f (n + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def wave (b : ℂ) (P : ℂ[X]) : SeqC := fun n ↦ P.eval (n : ℂ) * b ^ n

end ArithmeticJets.Skolem

namespace ArithmeticJets.Skolem
open Polynomial Module

/-- Subtracting the frequency from the shift differentiates the coefficient by one step. -/
theorem wave_difference (b : ℂ) (P : ℂ[X]) (k n : ℕ) :
    ((shift - b • (1 : Module.End ℂ SeqC)) ^ k) (wave b P) n =
      ((fwdDiff (1 : ℂ))^[k] P.eval) (n : ℂ) * b ^ (n + k) := by
  induction k generalizing n with
  | zero => simp [wave]
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply,
      one_apply_eq_self, Pi.sub_apply, Pi.smul_apply]
    change ((shift - b • (1 : Module.End ℂ SeqC)) ^ k) (wave b P) (n + 1) - _ = _
    rw [ih, ih, Function.iterate_succ_apply', fwdDiff, Nat.cast_add, Nat.cast_one,
      smul_eq_mul, Nat.add_right_comm n 1 k, Nat.add_succ, pow_succ]
    ring

/-- The order is exactly one more than the degree, including a nonzero constant. -/
theorem wave_order {b : ℂ} (hb : b ≠ 0) {P : ℂ[X]} (hp : P ≠ 0) :
    ((shift - b • (1 : Module.End ℂ SeqC)) ^ (P.natDegree + 1)) (wave b P) = 0 ∧
    ((shift - b • (1 : Module.End ℂ SeqC)) ^ P.natDegree) (wave b P) ≠ 0 := by
  constructor
  · funext n
    rw [wave_difference, P.fwdDiff_iter_degree_add_one_eq_zero, Pi.zero_apply, zero_mul,
      Pi.zero_apply]
  · intro h
    have hh := congrFun h 0
    rw [wave_difference, P.fwdDiff_iter_degree_eq_factorial, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] at hh
    exact (mul_ne_zero (mul_ne_zero (leadingCoeff_ne_zero.mpr hp)
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))) (pow_ne_zero _ hb)) hh

end ArithmeticJets.Skolem

namespace ArithmeticJets.Skolem
open Polynomial Finset

/-- A nonzero frequency gives an ordinary polynomial times a geometric sequence. -/
theorem exists_wave {b : ℂ} (hb : b ≠ 0) {f : SeqC} {d : ℕ}
    (h : ((shift - b • (1 : Module.End ℂ SeqC)) ^ d) f = 0) :
    ∃ P : ℂ[X], f = wave b P := by
  let T := shift - b • (1 : Module.End ℂ SeqC)
  let g : SeqC := fun n ↦ f n / b ^ n
  let D := fwdDiff (G := ℂ) (1 : ℕ)
  have twist (j n : ℕ) : (T ^ j) f n = D^[j] g n * b ^ n * b ^ j := by
    induction j generalizing n with
    | zero => simp [g, div_mul_cancel₀ _ (pow_ne_zero _ hb)]
    | succ j ih =>
      rw [pow_succ', mul_apply_eq_comp, Function.iterate_succ_apply']
      change (T ^ j) f (n + 1) - b * (T ^ j) f n =
        (D^[j] g (n + 1) - D^[j] g n) * b ^ n * b ^ (j + 1)
      rw [ih, ih, pow_succ, pow_succ]
      ring
  have vanish (j : ℕ) (hj : d ≤ j) : D^[j] g 0 = 0 := by
    have hz : (T ^ j) f = 0 := by
      rw [← Nat.sub_add_cancel hj, pow_add, mul_apply_eq_comp, show (T ^ d) f = 0 from h]
      exact map_zero _
    have ht := twist j 0
    rw [hz, Pi.zero_apply, pow_zero, mul_one] at ht
    exact (mul_eq_zero.mp ht.symm).resolve_right (pow_ne_zero j hb)
  refine ⟨∑ j ∈ range d, descPochhammer ℂ j *
    C ((j.factorial : ℂ)⁻¹) * C (D^[j] g 0), ?_⟩
  funext n
  have trunc : g n = ∑ j ∈ range d, n.choose j • D^[j] g 0 := by
    have hn : g n = ∑ j ∈ range (n + 1), n.choose j • D^[j] g 0 := by
      simpa using shift_eq_sum_fwdDiff_iter 1 g n 0
    rw [hn]
    rcases le_total (n + 1) d with hnd | hdn
    · refine sum_subset (range_mono hnd) ?_
      intro j _ hj
      rw [Nat.choose_eq_zero_of_lt (by simp at hj; omega), zero_smul]
    · symm
      refine sum_subset (range_mono hdn) ?_
      intro j _ hj
      rw [vanish j (by simpa using hj), smul_zero]
  have hv : f n = g n * b ^ n := (div_mul_cancel₀ _ (pow_ne_zero _ hb)).symm
  rw [hv, trunc, wave, eval_finsetSum]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [eval_mul, eval_mul, eval_C, eval_C, nsmul_eq_mul, Nat.cast_choose_eq_descPochhammer_div,
    div_eq_mul_inv]

end ArithmeticJets.Skolem
