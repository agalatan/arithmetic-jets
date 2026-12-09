module

public import ArithmeticJets.DifferenceHeight
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Difference height of a list of roots

Evaluating a product of monic linear factors recovers the range of its roots.
The difference height depends only on that range, even when roots repeat.
-/

@[expose] public section

set_option autoImplicit false

namespace ArithmeticJets.DifferenceHeight

open Polynomial

/-- Each value in the smaller range can be selected from the larger tuple. -/
theorem height_le_of_range_subset {K ι κ : Type} [Field K] [Height.AdmissibleAbsValues K]
    [Finite ι] [Finite κ] {x : ι → K} {y : κ → K} (h : Set.range x ⊆ Set.range y) :
    height x ≤ height y := by
  obtain ⟨f, rfl⟩ := Set.range_subset_range_iff_exists_comp.mp h
  exact restrict_le y f

/-- The zeros of the product are exactly the entries of the tuple. -/
theorem mem_range_iff_eval_prod_eq_zero {K ι : Type} [Field K] [Fintype ι]
    (x : ι → K) (a : K) :
    a ∈ Set.range x ↔ eval a (∏ i, (X - C (x i))) = 0 := by
  rw [eval_prod, Finset.prod_eq_zero_iff]
  simp only [Set.mem_range, Finset.mem_univ, true_and, eval_sub, eval_X, eval_C, sub_eq_zero]
  exact exists_congr fun _ ↦ eq_comm

/-- Two factorizations of a monic polynomial give the same difference height. -/
theorem height_eq_of_prod_eq {K ι κ : Type} [Field K] [NumberField K]
    [Fintype ι] [Fintype κ] (x : ι → K) (y : κ → K)
    (h : (∏ i, (X - C (x i))) = ∏ j, (X - C (y j))) :
    height x = height y := by
  have hr : Set.range x = Set.range y := by
    ext a
    rw [mem_range_iff_eval_prod_eq_zero, mem_range_iff_eval_prod_eq_zero, h]
  exact le_antisymm (height_le_of_range_subset hr.le) (height_le_of_range_subset hr.ge)

end ArithmeticJets.DifferenceHeight
