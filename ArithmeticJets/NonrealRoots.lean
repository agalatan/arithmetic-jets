-- ArithmeticJets/NonrealRoots.lean
module

public import Mathlib.Tactic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

/-! # The obstruction to eventual nonnegativity for a nonreal pair -/

@[expose] public section
namespace ArithmeticJets.OrderTwo

/-- A nonzero solution with negative discriminant has no nonnegative tail.
On a positive tail the successive ratios would decrease by a uniform positive amount. -/
theorem nonreal_test {a b : ℝ} (hd : b ^ 2 + 4 * a < 0) (x : ℕ → ℝ)
    (hx : ∀ n, x (n + 2) = a * x n + b * x (n + 1)) :
    ((∀ n, 0 ≤ x n) ↔ x 0 = 0 ∧ x 1 = 0) ∧
    ((∀ᶠ n in Filter.atTop, 0 ≤ x n) ↔ x 0 = 0 ∧ x 1 = 0) := by
  have ha : a < 0 := by nlinarith [sq_nonneg b]
  have zero (h : x 0 = 0 ∧ x 1 = 0) (n : ℕ) : 0 ≤ x n := by
    suffices x n = 0 ∧ x (n + 1) = 0 from this.1.ge
    induction n with
    | zero => exact h
    | succ n ih => exact ⟨ih.2, by rw [hx n, ih.1, ih.2, mul_zero, mul_zero, add_zero]⟩
  have tail (h : ∀ᶠ n in Filter.atTop, 0 ≤ x n) : x 0 = 0 ∧ x 1 = 0 := by
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h
    by_contra hn
    have pair (n : ℕ) : ¬(x n = 0 ∧ x (n + 1) = 0) := by
      induction n with
      | zero => exact hn
      | succ n ih =>
        rintro ⟨h₁, h₂⟩
        have h₃ : a * x n = 0 := by
          rw [hx n, h₁, mul_zero, add_zero] at h₂
          exact h₂
        exact ih ⟨(mul_eq_zero.mp h₃).resolve_left ha.ne, h₁⟩
    have pos (j : ℕ) : 0 < x (N + j + 1) := by
      refine lt_of_le_of_ne (hN _ (by omega)) fun he ↦ ?_
      have he' := he.symm
      have hp := hN (N + j + 2) (by omega)
      rw [hx, he', mul_zero, add_zero] at hp
      exact (mul_neg_of_neg_of_pos ha
        (lt_of_le_of_ne (hN (N + j) (by omega))
          (fun hz ↦ pair (N + j) ⟨hz.symm, he'⟩))).not_ge hp
    let r (j : ℕ) := x (N + j + 2) / x (N + j + 1)
    have hr (j : ℕ) : 0 < r j := div_pos (pos (j + 1)) (pos j)
    let d := -(b ^ 2 + 4 * a) / 4
    have hd' : 0 < d := by unfold d; linarith
    have step (j : ℕ) : d ≤ (r j - r (j + 1)) * r j := by
      have hprod : r (j + 1) * r j = a + b * r j := by
        have h₁ := (pos j).ne'
        have h₂ : x (N + j + 2) ≠ 0 := (pos (j + 1)).ne'
        unfold r
        rw [← Nat.add_assoc N j 1, hx (N + j + 1)]
        field_simp
      unfold d
      nlinarith [sq_nonneg (2 * r j - b)]
    have bound (j : ℕ) : r j + j * (d / r 0) ≤ r 0 := by
      induction j with
      | zero => simp
      | succ j ih =>
        have hj : r j ≤ r 0 := by
          exact le_trans (le_add_of_nonneg_right
            (mul_nonneg (Nat.cast_nonneg _) (div_pos hd' (hr 0)).le)) ih
        have hdiff : 0 < r j - r (j + 1) :=
          pos_of_mul_pos_left (hd'.trans_le (step j)) (hr j).le
        have hδ : d / r 0 ≤ r j - r (j + 1) :=
          (div_le_iff₀ (hr 0)).2 ((step j).trans (mul_le_mul_of_nonneg_left hj hdiff.le))
        rw [Nat.cast_succ, add_mul, one_mul]
        linarith
    obtain ⟨j, hj⟩ := exists_nat_gt (r 0 / (d / r 0))
    have hj' := (div_lt_iff₀ (div_pos hd' (hr 0))).1 hj
    linarith [bound j, hr j]
  exact ⟨⟨fun h ↦ tail (Filter.Eventually.of_forall h), zero⟩,
    ⟨tail, fun h ↦ Filter.Eventually.of_forall (zero h)⟩⟩

end ArithmeticJets.OrderTwo
