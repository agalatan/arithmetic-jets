-- ArithmeticJets/PositiveRoots.lean
module

public import Mathlib.Tactic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

/-! # Exact sign criteria for two positive roots, including a double root -/

@[expose] public section
namespace ArithmeticJets.OrderTwo

/-- After division by the smaller root to the power n, successive differences
are geometric with ratio at least one. Their first sign controls the tail. -/
theorem roots_test {A B : ℝ} (hB : 0 < B) (hA : B ≤ A) (y : ℕ → ℝ)
    (hy : ∀ n, y (n + 2) = (A + B) * y (n + 1) - A * B * y n) :
    ((∀ n, 0 ≤ y n) ↔ 0 ≤ y 0 ∧ 0 ≤ y 1 - B * y 0) ∧
    ((∀ᶠ n in Filter.atTop, 0 ≤ y n) ↔
      0 < y 1 - B * y 0 ∨ (0 ≤ y 0 ∧ 0 ≤ y 1 - B * y 0)) := by
  let z := y 1 - B * y 0
  let w (n : ℕ) := B * y n / B ^ n
  have hw (n : ℕ) : 0 ≤ w n ↔ 0 ≤ y n := by
    rw [show w n = B * y n / B ^ n by rfl, le_div_iff₀ (pow_pos hB _), zero_mul,
      mul_nonneg_iff_of_pos_left hB]
  have hz (n : ℕ) : y (n + 1) - B * y n = A ^ n * z := by
    induction n with
    | zero => simp [z]
    | succ n ih =>
      rw [hy, pow_succ, mul_right_comm (A ^ n) A z, ← ih]
      ring
  have step (n : ℕ) : w (n + 1) - w n = (A / B) ^ n * z := by
    dsimp [w]
    rw [pow_succ, div_pow]
    field_simp
    linear_combination hz n
  have hq (n : ℕ) : 1 ≤ (A / B) ^ n :=
    one_le_pow₀ ((one_le_div hB).mpr hA)
  have lin (v : ℕ → ℝ) (c : ℝ) (hv : ∀ n, c ≤ v (n + 1) - v n) (n : ℕ) :
      v 0 + n * c ≤ v n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ]; linarith [hv n]
  have large (a c : ℝ) (hc : 0 < c) : ∀ᶠ n : ℕ in Filter.atTop, a < n * c := by
    obtain ⟨N, hN⟩ := exists_nat_gt (a / c)
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    exact (div_lt_iff₀ hc).mp (hN.trans_le (by exact_mod_cast hn))
  have below (hh : 0 ≤ z) (n : ℕ) : w 0 + n * z ≤ w n := by
    apply lin w z _ n
    intro i
    rw [step]
    exact le_mul_of_one_le_left hh (hq i)
  have higher (hh : z ≤ 0) (n : ℕ) : -w 0 + n * -z ≤ -w n := by
    apply lin (fun i ↦ -w i) (-z) _ n
    intro i
    rw [neg_sub_neg, ← neg_sub, step, ← mul_neg]
    exact le_mul_of_one_le_left (neg_nonneg.mpr hh) (hq i)
  have all_nonneg (h : 0 ≤ y 0 ∧ 0 ≤ z) (n : ℕ) : 0 ≤ y n :=
    (hw n).mp ((add_nonneg ((hw 0).mpr h.1) (mul_nonneg (Nat.cast_nonneg n) h.2)).trans
      (below h.2 n))
  have need (h : ∀ᶠ n in Filter.atTop, 0 ≤ y n) (hn : z ≤ 0) :
      0 ≤ y 0 ∧ 0 ≤ z := by
    constructor
    · obtain ⟨i, hi⟩ := h.exists
      apply (hw 0).mp
      linarith [higher hn i, (hw i).mpr hi, mul_nonneg (Nat.cast_nonneg i) (neg_nonneg.mpr hn)]
    · by_contra! hneg
      obtain ⟨i, hi, hlt⟩ := (h.and (large (w 0) (-z) (neg_pos.mpr hneg))).exists
      linarith [higher hn i, (hw i).mpr hi]
  constructor
  · refine ⟨fun h ↦ ⟨h 0, ?_⟩, fun h ↦ all_nonneg h⟩
    by_contra! hn
    exact (not_le.mpr hn) (need (Filter.Eventually.of_forall h) hn.le).2
  · constructor
    · intro h
      exact or_iff_not_imp_left.mpr fun hn ↦ need h (le_of_not_gt hn)
    · rintro (hh | hh)
      · filter_upwards [large (-w 0) z hh] with n hn
        exact (hw n).mp (by linarith [below hh.le n])
      · exact Filter.Eventually.of_forall (all_nonneg hh)

end ArithmeticJets.OrderTwo
