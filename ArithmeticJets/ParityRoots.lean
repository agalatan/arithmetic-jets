-- ArithmeticJets/ParityRoots.lean
module

public import ArithmeticJets.PositiveRoots
public import Mathlib.Analysis.Real.Sqrt

/-! # Squaring the transition to test each parity separately -/

@[expose] public section
noncomputable section
namespace ArithmeticJets.OrderTwo

open Filter

theorem parity_all (x : ℕ → ℝ) :
    (∀ n, 0 ≤ x n) ↔ (∀ n, 0 ≤ x (2 * n)) ∧ (∀ n, 0 ≤ x (2 * n + 1)) := by
  refine ⟨fun h ↦ ⟨fun n ↦ h _, fun n ↦ h _⟩, ?_⟩
  rintro ⟨h, g⟩ n
  rcases Nat.mod_two_eq_zero_or_one n with he | ho
  · rw [show n = 2 * (n / 2) by omega]
    exact h _
  · rw [show n = 2 * (n / 2) + 1 by omega]
    exact g _

theorem parity_late (x : ℕ → ℝ) :
    (∀ᶠ n in atTop, 0 ≤ x n) ↔
      (∀ᶠ n in atTop, 0 ≤ x (2 * n)) ∧ (∀ᶠ n in atTop, 0 ≤ x (2 * n + 1)) := by
  simp only [eventually_atTop]
  constructor
  · rintro ⟨N, h⟩
    exact ⟨⟨N, fun n hn ↦ h _ (by omega)⟩, ⟨N, fun n hn ↦ h _ (by omega)⟩⟩
  · rintro ⟨⟨N, h⟩, ⟨M, g⟩⟩
    refine ⟨2 * (M + N), fun n hn ↦ ?_⟩
    rcases Nat.mod_two_eq_zero_or_one n with he | ho
    · rw [show n = 2 * (n / 2) by omega]
      exact h _ (by omega)
    · rw [show n = 2 * (n / 2) + 1 by omega]
      exact g _ (by omega)

/-- The trace and determinant of the squared transition are t and a².
Both of its characteristic roots are positive, even for opposite original roots. -/
theorem parity_roots {a b t D : ℝ} (ha : a ≠ 0) (hd : 0 ≤ b ^ 2 + 4 * a)
    (ht : t = b ^ 2 + 2 * a) (hD : D = t ^ 2 - 4 * a ^ 2)
    (x : ℕ → ℝ) (hx : ∀ n, x (n + 2) = a * x n + b * x (n + 1)) (r : ℕ) :
    let B := (t - Real.sqrt D) / 2
    let y := fun n : ℕ ↦ x (2 * n + r)
    ((∀ n, 0 ≤ y n) ↔ 0 ≤ y 0 ∧ 0 ≤ y 1 - B * y 0) ∧
    ((∀ᶠ n in atTop, 0 ≤ y n) ↔ 0 < y 1 - B * y 0 ∨
      (0 ≤ y 0 ∧ 0 ≤ y 1 - B * y 0)) := by
  have hD0 : 0 ≤ D := by
    rw [hD, ht, show (b ^ 2 + 2 * a) ^ 2 - 4 * a ^ 2 = b ^ 2 * (b ^ 2 + 4 * a) by ring]
    exact mul_nonneg (sq_nonneg _) hd
  have hs := Real.sq_sqrt hD0
  have ht0 : 0 ≤ t := by nlinarith [sq_nonneg b]
  have hlt : Real.sqrt D < t := by
    by_contra! h
    nlinarith [sq_pos_of_ne_zero ha, pow_le_pow_left₀ ht0 h 2]
  let A := (t + Real.sqrt D) / 2
  let B := (t - Real.sqrt D) / 2
  have hb : 0 < B := by unfold B; linarith
  have hab : B ≤ A := by unfold A B; linarith [Real.sqrt_nonneg D]
  have add : A + B = t := by unfold A B; ring
  have mul : A * B = a ^ 2 := by unfold A B; nlinarith
  apply roots_test hb hab
  intro n
  rw [add, mul, ht]
  let j := 2 * n + r
  change x (2 * (n + 2) + r) =
    (b ^ 2 + 2 * a) * x (2 * (n + 1) + r) - a ^ 2 * x j
  rw [show 2 * (n + 2) + r = j + 2 + 2 by unfold j; omega,
    show 2 * (n + 1) + r = j + 2 by unfold j; omega,
    hx (j + 2), show j + 2 + 1 = j + 1 + 2 by omega, hx (j + 1), hx j]
  ring

end ArithmeticJets.OrderTwo
