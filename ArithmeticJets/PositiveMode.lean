-- ArithmeticJets/PositiveMode.lean
module

public import ArithmeticJets.SkolemWindow
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# A positive mode is necessary for a long nonnegative block

The positive real part of an amplitude matters. A root that does not occur in the
solution, or has a negative amplitude, cannot support a nonnegative block by itself.
-/

@[expose] public section
noncomputable section
namespace ArithmeticJets.SignGap

open Polynomial ArithmeticJets.Skolem ArithmeticJets.ExplicitBounds
variable {k H : ℕ} {a : Fin k → ℤ} {u : ℕ → ℤ}

/-- Coefficients in a pure exponential representation of a simple solution. -/
theorem amplitudes (h : IsLinearRecurrence a u) {b : Fin k → ℂ}
    (hb : Function.Injective b) (hr : ∀ i, (characteristic a).IsRoot (b i)) :
    ∃ c : Fin k → ℂ, ∀ n : ℕ, (u n : ℂ) = ∑ i, c i * b i ^ n := by
  have hv : IsUnit (Matrix.vandermonde b) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
      Matrix.det_vandermonde_ne_zero_iff]
    exact hb
  obtain ⟨c, hc⟩ := Matrix.vecMul_surjective_iff_isUnit.mpr hv (fun j ↦ (u j : ℂ))
  refine ⟨c, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < k
    · exact (congrFun hc ⟨n, hn⟩).symm
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (le_of_not_gt hn)
    rw [h m]
    push_cast
    have prev (j : Fin k) : (u (m + j) : ℂ) = ∑ i, c i * b i ^ (m + j) :=
      ih (m + j) (Nat.add_lt_add_left j.isLt m)
    have he := fun i ↦ (characteristic_root a _).mp (hr i)
    simp_rw [prev, pow_add, he, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring

/-- Eliminate all frequencies except the positive real ones. If the total contribution
of those is nonpositive throughout the block, the entire solution vanishes. -/
theorem zero_of_projection (h : IsSimpleRecurrence k H a u)
    {b c : Fin k → ℂ} (hb : Function.Injective b)
    (hr : ∀ i, (characteristic a).IsRoot (b i))
    (hc : ∀ n : ℕ, (u n : ℂ) = ∑ i, c i * b i ^ n)
    (T : Finset (Fin k)) (ht : ∀ i ∈ T, ∀ t : ℝ, 0 < t → b i ≠ (t : ℂ))
    (m : ℕ) (hw : ∀ j < signLength k H, 0 ≤ u (m + j))
    (hn : ∀ j < signLength k H, ∑ i ∈ Tᶜ, (c i * b i ^ (m + j)).re ≤ 0) :
    ∀ n, u n = 0 := by
  classical
  let q := ∏ i ∈ T, (X - C (b i))
  have hd : q ∣ characteristic a :=
    Finset.prod_dvd_of_coprime (fun i _ j _ hij ↦ pairwise_coprime_X_sub_C hb hij)
      (fun i _ ↦ dvd_iff_isRoot.mpr (hr i))
  have hp : NoPositive q := by
    intro t ht' he
    rw [IsRoot] at he
    unfold q at he
    rw [eval_prod] at he
    obtain ⟨i, hi, hz⟩ := Finset.prod_eq_zero_iff.mp he
    exact ht i hi t ht' (sub_eq_zero.mp (show (t : ℂ) - b i = 0 by simpa using hz)).symm
  let v : SeqC := ∑ i ∈ T, fun n : ℕ ↦ c i * b i ^ n
  have hv : aeval shift q v = 0 := by
    unfold v
    rw [map_sum]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have he : shift (fun n : ℕ ↦ c i * b i ^ n) = b i • (fun n : ℕ ↦ c i * b i ^ n) := by
      funext n
      change c i * b i ^ (n + 1) = b i * (c i * b i ^ n)
      ring
    have hq : q.eval (b i) = 0 := by
      unfold q
      rw [eval_prod]
      exact Finset.prod_eq_zero hi (by simp)
    rw [Module.End.aeval_apply_of_mem_apply_eq_smul he, hq, zero_smul]
  have hwq := factor_window h.2.1 h.2.2.1 h.2.2.2.1 (monic_prod_X_sub_C b T) hd hp
  apply zero_of_majorant h.1 h.2.2.1 hwq v hv m
  intro j hj
  have hj' : j < signLength k H := by
    apply lt_of_lt_of_le hj
    unfold signLength
    gcongr
    simpa [q, characteristic_degree] using natDegree_le_of_dvd hd (characteristic_monic a).ne_zero
  refine ⟨hw j hj', ?_⟩
  have he := congrArg Complex.re (hc (m + j))
  rw [← T.sum_add_sum_compl, Complex.add_re, Complex.intCast_re, Complex.re_sum,
    Complex.re_sum] at he
  unfold v
  rw [Finset.sum_apply, Complex.re_sum]
  exact he.le.trans (add_le_of_nonpos_right (hn j hj'))

/-- There is a positive real root whose amplitude has positive real part. -/
def PositiveMode (a : Fin k → ℤ) (u : ℕ → ℤ) : Prop :=
  ∃ b c : Fin k → ℂ, Function.Injective b ∧ (∀ i, (characteristic a).IsRoot (b i)) ∧
    (∀ n : ℕ, (u n : ℂ) = ∑ i, c i * b i ^ n) ∧
    ∃ i, ∃ t : ℝ, 0 < t ∧ b i = (t : ℂ) ∧ 0 < (c i).re

theorem positive_mode_of_block (h : IsSimpleRecurrence k H a u)
    (hu : ¬∀ n, u n = 0) (m : ℕ) (hw : ∀ j < signLength k H, 0 ≤ u (m + j)) :
    PositiveMode a u := by
  classical
  obtain ⟨b, hb, hr, _⟩ := enumerate_roots h.2.1
  obtain ⟨c, hc⟩ := amplitudes h.1 hb hr
  refine ⟨b, c, hb, hr, hc, ?_⟩
  by_contra hn
  let T := Finset.univ.filter fun i ↦ ¬∃ t : ℝ, 0 < t ∧ b i = (t : ℂ)
  have ht : ∀ i ∈ T, ∀ t : ℝ, 0 < t → b i ≠ (t : ℂ) :=
    fun i hi t hp he ↦ (Finset.mem_filter.mp hi).2 ⟨t, hp, he⟩
  apply hu
  refine zero_of_projection h hb hr hc T ht m hw fun j _ ↦ Finset.sum_nonpos fun i hi ↦ ?_
  have hi' := Finset.mem_compl.mp hi
  simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi'
  obtain ⟨t, hp, he⟩ := hi'
  have hci : (c i).re ≤ 0 := le_of_not_gt fun hgt ↦ hn ⟨i, t, hp, he, hgt⟩
  rw [he, ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.ofReal_re]
  exact mul_nonpos_of_nonpos_of_nonneg hci (pow_nonneg hp.le _)

end ArithmeticJets.SignGap
