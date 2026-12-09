-- ArithmeticJets/OrderTwoPositivity.lean
module

public import ArithmeticJets.OrderTwoLists
public import ArithmeticJets.OrderTwoSigns

/-! # Global and ultimate positivity on the archived lists of length at most two -/

@[expose] public section
namespace ArithmeticJets.OrderTwo

open Filter SkolemPositivity.Arithmetic.Roth.Subspace SkolemPositivity.Arithmetic.Roth.Positivity

/-- Each parity of a real-rooted solution requires just two signed quadratic comparisons. -/
theorem lane_test {a b t D : ℤ} (ha : a ≠ 0) (hd : 0 ≤ b ^ 2 + 4 * a)
    (ht : t = b ^ 2 + 2 * a) (hD : D = t ^ 2 - 4 * a ^ 2)
    (x : ℕ → ℤ) (hx : ∀ n, x (n + 2) = a * x n + b * x (n + 1)) (r : ℕ) :
    (lane false t D (x r) (x (2 + r)) = true ↔ ∀ n, 0 ≤ x (2 * n + r)) ∧
    (lane true t D (x r) (x (2 + r)) = true ↔ ∀ᶠ n in atTop, 0 ≤ x (2 * n + r)) := by
  have cast (z : ℤ) : 0 ≤ (z : ℝ) ↔ 0 ≤ z := by norm_cast
  have hD0 : 0 ≤ D := by
    rw [hD, ht, show (b ^ 2 + 2 * a) ^ 2 - 4 * a ^ 2 = b ^ 2 * (b ^ 2 + 4 * a) by ring]
    exact mul_nonneg (sq_nonneg _) hd
  have hp := parity_roots (a := (a : ℝ)) (b := (b : ℝ)) (t := (t : ℝ)) (D := (D : ℝ))
    (by exact_mod_cast ha) (by exact_mod_cast hd) (by exact_mod_cast ht) (by exact_mod_cast hD)
    (fun n ↦ (x n : ℝ)) (fun n ↦ by exact_mod_cast hx n) r
  have hl := lane_correct hD0 t (x r) (x (2 + r))
  simp only [mul_zero, zero_add, mul_one, cast] at hp hl
  exact ⟨hl.1.trans hp.1.symm, hl.2.trans hp.2.symm⟩

/-- No iteration, root approximation, or sign-threshold oracle enters these decisions. -/
theorem test_correct (a b : ℤ) (ha : a ≠ 0) (x : ℕ → ℤ)
    (hx : ∀ n, x (n + 2) = a * x n + b * x (n + 1)) :
    (test false a b (x 0) (x 1) = true ↔ ∀ n, 0 ≤ x n) ∧
    (test true a b (x 0) (x 1) = true ↔ ∀ᶠ n in atTop, 0 ≤ x n) := by
  have cast (z : ℤ) : 0 ≤ (z : ℝ) ↔ 0 ≤ z := by norm_cast
  by_cases hd : b ^ 2 + 4 * a < 0
  · have h := nonreal_test (a := (a : ℝ)) (b := (b : ℝ)) (by exact_mod_cast hd)
      (fun n ↦ (x n : ℝ)) (fun n ↦ by exact_mod_cast hx n)
    simp only [cast, Int.cast_eq_zero] at h
    simpa [test, hd] using And.intro h.1.symm h.2.symm
  have even := lane_test ha (le_of_not_gt hd) rfl rfl x hx 0
  have odd := lane_test ha (le_of_not_gt hd) rfl rfl x hx 1
  have h := parity_all (fun n ↦ (x n : ℝ))
  have g := parity_late (fun n ↦ (x n : ℝ))
  simp only [cast, Nat.add_zero] at h g even
  have hw : x 2 = a * x 0 + b * x 1 := hx 0
  have hz : x (2 + 1) = a * x 1 + b * x 2 := hx 1
  simp only [test, ite_eq_right hd, ← hw, ← hz, Bool.and_eq_true]
  exact ⟨(and_congr even.1 odd.1).trans h.symm, (and_congr even.2 odd.2).trans g.symm⟩

/-- The order-at-most-two specialization of the two decisions in PositivityOrderFive. -/
theorem positivityOrderTwo :
    ∃ f g : List ℤ × List ℤ → Bool, Computable f ∧ Computable g ∧
      ∀ a init : List ℤ, IsRecList a init → a.length ≤ 2 →
        (f (a, init) = true ↔ ∀ m, 0 ≤ listRecurrence a init m) ∧
          (g (a, init) = true ↔ ∀ᶠ m in Filter.atTop, 0 ≤ listRecurrence a init m) :=
  positivityOrderTwo_of_test test_correct

end ArithmeticJets.OrderTwo
