-- ArithmeticJets/RankTwoUniform.lean
module

public import ArithmeticJets.ExplicitBounds
public import ArithmeticJets.SkolemPositivity
public import ArithmeticJets.RankTwoIntegral

/-! # Dominant terms and a computable uniform threshold -/

@[expose] public section
noncomputable section
namespace ArithmeticJets.RankTwo

open SkolemPositivity.Arithmetic.Roth.Positivity Polynomial

/-- Select the contribution at the larger modulus, including both terms in a tie. -/
def dominantPair (a b z w : ℂ) : ℝ :=
  if ‖b‖ < ‖a‖ then z.re else if ‖a‖ < ‖b‖ then w.re else (z + w).re

theorem dominantPart_two (β : Fin 2 → ℂ) (Q : Fin 2 → ℂ[X]) (m : ℕ) :
    dominantPart β Q m m =
      dominantPair (β 0) (β 1) ((Q 0).eval (m : ℂ) * β 0 ^ m)
        ((Q 1).eval (m : ℂ) * β 1 ^ m) := by
  have hmax : dominantModulus β = max ‖β 0‖ ‖β 1‖ := by
    simp [dominantModulus, Finset.univ_fin2]
  rw [dominantPart, dominantIndices, Finset.sum_filter, Fin.sum_univ_two, hmax]
  rcases lt_trichotomy ‖β 0‖ ‖β 1‖ with h | h | h
  · simp [dominantPair, max_eq_right h.le, h, h.ne, h.not_gt]
  · simp [dominantPair, h]
  · simp [dominantPair, max_eq_left h.le, h, h.ne]

theorem dominantPart_one (β : Fin 1 → ℂ) (Q : Fin 1 → ℂ[X]) (m : ℕ) :
    dominantPart β Q m m = ((Q 0).eval (m : ℂ) * β 0 ^ m).re := by
  rw [dominantPart, dominantIndices, Finset.sum_filter, Fin.sum_univ_one]
  simp [dominantModulus, Finset.univ_unique]

open SkolemPositivity.Arithmetic.Roth.Subspace SkolemPositivity.Arithmetic.Roth.Positivity

/-- A common majorant for the first four values on every sampled progression. -/
def height (k H : ℕ) := max 1 H * (1 + k * H) ^ (4 * skolemPeriod k)

/-- The zero exclusion threshold expressed in the original recurrence parameters. -/
def threshold (k H : ℕ) := 2 * height k H + 2

/-- The uniform threshold is computable by primitive recursion. -/
theorem threshold_computable : Computable₂ threshold := by
  apply Primrec₂.to_comp
  unfold threshold height skolemPeriod torsionBound
  with_reducible repeat' first
    | exact Primrec₂.left
    | exact Primrec₂.right
    | exact Primrec₂.const _
    | apply Primrec.nat_max.comp₂
    | apply Primrec.nat_add.comp₂
    | apply Primrec.nat_mul.comp₂
    | apply ExplicitBounds.primrec_pow.comp₂
    | apply ExplicitBounds.primrec_factorial.comp₂

theorem height_pos (k H : ℕ) : 0 < height k H := by
  unfold height
  positivity

/-- The first four indices lie below four periods, including at the largest residue. -/
theorem samples_le_height {k H : ℕ} {a : Fin k → ℤ} {u : ℕ → ℤ}
    (hu : IsRecurrence k H a u) {r : ℕ} (hr : r < skolemPeriod k) :
    ∀ j : ℕ, j ≤ 3 → (u (skolemPeriod k * j + r)).natAbs ≤ height k H := by
  intro j hj
  refine (term_bound a u hu.1 hu.2.2.1 hu.2.2.2 _).trans ?_
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right (by omega)
  have := Nat.mul_le_mul_left (skolemPeriod k) hj
  omega

end ArithmeticJets.RankTwo
