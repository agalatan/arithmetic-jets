module

public import ArithmeticJets.DifferenceHeight.TripleBound
import Mathlib.Tactic.Linarith

/-!
# An unbounded gap between four-point and three-point difference heights

Every selection of three of the four entries misses at least one entry, even
when indices repeat. The height of the full tuple grows faster than all four
of the resulting upper bounds.
-/

@[expose] public section

set_option autoImplicit false

namespace ArithmeticJets.DifferenceHeight

/-- The bound for an omitted coordinate applies to every selection of three entries. -/
theorem quad_triple_le (p : ℕ) (hp : 2 ≤ p) (f : Fin 3 → Fin 4) :
    height (quad p ∘ f) ≤ Real.log (2 * (p : ℝ)) := by
  have hn : ¬ Function.Surjective f := by
    intro hs
    have hc := Fintype.card_le_of_surjective f hs
    simp at hc
  obtain ⟨i, hi⟩ := not_forall.mp hn
  have hf (j : Fin 3) : ∃ k, i.succAbove k = f j :=
    Fin.exists_succAbove_eq fun he ↦ hi ⟨j, he⟩
  obtain ⟨g, hg⟩ := Classical.axiomOfChoice hf
  have he : i.succAbove ∘ g = f := funext hg
  rw [← he]
  exact (restrict_le (quad p ∘ i.succAbove) g).trans (quad_omit_le p hp i)

/-- No additive constant makes the largest triple height control the quadruple height. -/
theorem unbounded_triple_gap (C : ℝ) :
    ∃ y : Fin 4 → ℚ, ∀ f : Fin 3 → Fin 4, height (y ∘ f) + C < height y := by
  obtain ⟨p, hp⟩ := exists_nat_gt (Real.exp C + 2)
  have hp₂ : (2 : ℝ) < p := by linarith [Real.exp_pos C]
  have hn : 2 ≤ p := by exact_mod_cast hp₂.le
  refine ⟨quad p, fun f ↦ ?_⟩
  refine (add_le_add (quad_triple_le p hn f) le_rfl).trans_lt ?_
  refine lt_of_lt_of_le ?_ (quad_lower p hn)
  have hpos : 0 < 2 * (p : ℝ) := by linarith
  rw [← Real.log_exp C, ← Real.log_mul hpos.ne' (Real.exp_pos C).ne']
  apply Real.log_lt_log (mul_pos hpos (Real.exp_pos C))
  rw [mul_comm 2 (p : ℝ), mul_assoc]
  exact mul_lt_mul_of_pos_left (by linarith) (by linarith)

end ArithmeticJets.DifferenceHeight
