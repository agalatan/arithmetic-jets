module

public import ArithmeticJets.DifferenceHeight.Centered
import Mathlib.Tactic.FinCases

/-!
# Comparing a configuration with its anchored triples

Normalize two distinct entries to zero and one. The remaining coordinates are a projection
of the Segre product of the normalized pairs. Thus their joint height costs at most the sum
of the individual heights. Passing from those coordinates to all differences introduces
the archimedean error only once.
-/

@[expose] public section

set_option autoImplicit false

namespace ArithmeticJets.DifferenceHeight

open Height Height.AdmissibleAbsValues Finset

variable {K ι : Type*} [Field K] [AdmissibleAbsValues K] [Fintype ι]

/-- Project the Segre product of the pairs `[z i, 1]` onto the singleton coordinates. -/
theorem logHeight_le_sum_logHeight₁ (z : ι → K) :
    logHeight z ≤ ∑ i, logHeight₁ (z i) := by
  classical
  let x (i : ι) : Fin 2 → K := ![z i, 1]
  let T (a : ι → Fin 2) := ∏ i, x i (a i)
  let f (j i : ι) : Fin 2 := if j = i then 0 else 1
  have he : T ∘ f = z := by
    funext j
    change ∏ i, x i (if j = i then 0 else 1) = z j
    simp_rw [apply_ite (x _) _ _ _]
    exact Fintype.prod_ite_eq j z
  have hx : ∀ i, x i ≠ 0 := by intro i; simp [x]
  have ht : logHeight T = ∑ i, logHeight (x i) :=
    logHeight_fun_prod_eq (ι := fun _ ↦ Fin 2) hx
  calc
    logHeight z = logHeight (T ∘ f) := congrArg logHeight he.symm
    _ ≤ logHeight T := logHeight_comp_le f T
    _ = ∑ i, logHeight₁ (z i) := by simp only [ht, logHeight₁_eq_logHeight, x]

/-- Two distinct anchor values give a bound by the sum of all anchored triple heights. -/
theorem anchored_sum (y : ι → K) (o j : ι) (h : y j ≠ y o) :
    height y ≤ (∑ i, height ![y o, y j, y i]) + totalWeight K * Real.log 2 := by
  let d := y j - y o
  have hd : d ≠ 0 := sub_ne_zero.mpr h
  let z (i : ι) := (y i - y o) / d
  have he : logHeight z = logHeight (fun i ↦ y i - y o) := by
    have hz : z = d⁻¹ • (fun i ↦ y i - y o) := by
      funext i
      exact div_eq_inv_mul _ _
    rw [hz, logHeight_smul_eq_logHeight _ (inv_ne_zero hd)]
  refine (centered_bounds y o).2.trans (add_le_add_left ?_ _)
  rw [← he]
  refine (logHeight_le_sum_logHeight₁ z).trans (sum_le_sum fun i _ ↦ ?_)
  exact ratio_le ![y o, y j, y i] 2 0 1 0

/-- Only indices other than the two anchors contribute to the sum. -/
theorem anchored_sum_erase [DecidableEq ι] (y : ι → K) (o j : ι) (h : y j ≠ y o) :
    height y ≤ (∑ i ∈ (univ.erase o).erase j, height ![y o, y j, y i]) +
      totalWeight K * Real.log 2 := by
  have hj : j ∈ univ.erase o := mem_erase.mpr ⟨ne_of_apply_ne y h, mem_univ _⟩
  have ho : height ![y o, y j, y o] = 0 := by
    apply two_values _ (y o) (y j)
    intro i
    fin_cases i <;> simp
  have hj' : height ![y o, y j, y j] = 0 := by
    apply two_values _ (y o) (y j)
    intro i
    fin_cases i <;> simp
  rw [sum_erase_eq_sub hj, sum_erase_eq_sub (mem_univ o), ho, hj', sub_zero, sub_zero]
  exact anchored_sum y o j h

end ArithmeticJets.DifferenceHeight
