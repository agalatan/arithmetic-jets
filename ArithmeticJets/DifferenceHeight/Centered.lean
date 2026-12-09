module

public import ArithmeticJets.DifferenceHeight
public import Mathlib.NumberTheory.Height.NumberField
import Mathlib.Tactic.Linarith

/-!
# Comparing all pairwise differences to differences from one fixed entry

Finite places give identical maxima by the ultrametric inequality. At each
infinite place the triangle inequality costs at most a factor of two.
-/

@[expose] public section

set_option autoImplicit false

namespace ArithmeticJets.DifferenceHeight

open Height Height.AdmissibleAbsValues

variable {K ι : Type*} [Field K] [Finite ι]

/-- At a nonarchimedean place all the differences have the same maximum
as the ones from any fixed base point. -/
theorem nonarch_max (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v) (y : ι → K) (o : ι) :
    (⨆ p : ι × ι, v (y p.1 - y p.2)) = ⨆ i, v (y i - y o) := by
  let : Nonempty ι := ⟨o⟩
  apply le_antisymm
  · apply ciSup_le
    rintro ⟨i, j⟩
    have h := hv (y i - y o) (-(y j - y o))
    rw [map_neg_eq_map, ← sub_eq_add_neg, sub_sub_sub_cancel_right] at h
    exact h.trans (max_le (Finite.le_ciSup_of_le i le_rfl)
      (Finite.le_ciSup_of_le j le_rfl))
  · exact ciSup_le fun i ↦ Finite.le_ciSup_of_le (i, o) le_rfl

/-- At an arbitrary place the diameter is at most twice the maximum distance
from the chosen entry. -/
theorem local_max_le (v : AbsoluteValue K ℝ) (y : ι → K) (o : ι) :
    (⨆ p : ι × ι, v (y p.1 - y p.2)) ≤ 2 * ⨆ i, v (y i - y o) := by
  let : Nonempty ι := ⟨o⟩
  rw [two_mul]
  apply ciSup_le
  rintro ⟨i, j⟩
  have h := v.add_le (y i - y o) (-(y j - y o))
  rw [map_neg_eq_map, ← sub_eq_add_neg, sub_sub_sub_cancel_right] at h
  exact h.trans (add_le_add (Finite.le_ciSup_of_le i le_rfl)
      (Finite.le_ciSup_of_le j le_rfl))

variable [AdmissibleAbsValues K]

/-- The comparison has no dependence on the length of the tuple. -/
theorem centered_bounds (y : ι → K) (o : ι) :
    logHeight (fun i ↦ y i - y o) ≤ height y ∧
    height y ≤ logHeight (fun i ↦ y i - y o) + totalWeight K * Real.log 2 := by
  let D := fun p : ι × ι ↦ y p.1 - y p.2
  let x := fun i ↦ y i - y o
  refine ⟨logHeight_comp_le (fun i ↦ (i, o)) D, ?_⟩
  change logHeight D ≤ logHeight x + _
  by_cases hd : D = 0
  · rw [hd, logHeight_zero]
    exact add_nonneg (logHeight_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
      (Real.log_nonneg (by norm_num)))
  have hx : x ≠ 0 := by
    intro h
    have e (i : ι) : y i = y o := sub_eq_zero.mp (congrFun h i)
    exact hd (funext fun p ↦ sub_eq_zero.mpr ((e p.1).trans (e p.2).symm))
  have hm : mulHeight D ≤ mulHeight x * 2 ^ totalWeight K := by
    have he (v : nonarchAbsVal (K := K)) : (⨆ p, v.val (D p)) = ⨆ i, v.val (x i) :=
      nonarch_max _ (isNonarchimedean _ v.prop) y o
    rw [mulHeight_eq hd, mulHeight_eq hx, mul_right_comm]
    simp_rw [he]
    refine mul_le_mul_of_nonneg_right ?_ (finprod_nonneg fun v ↦
      Real.iSup_nonneg_of_nonnegHomClass v.val x)
    rw [mul_comm, totalWeight, ← Multiset.prod_replicate, ← Multiset.map_const,
      ← Multiset.prod_map_mul]
    exact Multiset.prod_map_le_prod_map₀ _ _
      (fun v _ ↦ Real.iSup_nonneg_of_nonnegHomClass v _) fun v _ ↦ local_max_le v y o
  have h := Real.log_le_log (mulHeight_pos D) hm
  rw [Real.log_mul (mulHeight_ne_zero x) (by positivity), Real.log_pow] at h
  exact h

/-- For number fields, division by the field degree leaves at most log 2. -/
theorem normalized_bounds {F : Type*} [Field F] [NumberField F] (y : ι → F) (o : ι) :
    (height y - logHeight (fun i ↦ y i - y o)) / Module.finrank ℚ F ∈
      Set.Icc (0 : ℝ) (Real.log 2) := by
  obtain ⟨hl, hu⟩ := centered_bounds y o
  rw [NumberField.totalWeight_eq_finrank] at hu
  have hp : (0 : ℝ) < Module.finrank ℚ F := Nat.cast_pos.mpr Module.finrank_pos
  exact ⟨div_nonneg (sub_nonneg.mpr hl) hp.le, (div_le_iff₀ hp).mpr (by linarith)⟩

/-- The factor two is attained over the rationals with three distinct entries. -/
theorem sharp_example :
    height ![(0 : ℚ), 1, -1] - logHeight ![(0 : ℚ), 1, -1] = Real.log 2 := by
  let y := ![(0 : ℚ), 1, -1]
  have hl := ratio_le y 1 2 1 0
  have he : (y 1 - y 2) / (y 1 - y 0) = (↑(2 : ℕ) : ℚ) := by norm_num [y]
  rw [he, Rat.logHeight₁_natCast] at hl
  have hz : logHeight y = 0 := by
    apply le_antisymm _ (logHeight_nonneg _)
    refine (signed_le y ![(1 : ℚ)] ?_).trans_eq (logHeight_eq_zero_of_subsingleton _)
    intro i
    fin_cases i <;> simp [y]
  have hu := (centered_bounds y 0).2
  have h0 : y 0 = 0 := rfl
  simp only [h0, sub_zero, hz, NumberField.totalWeight_eq_finrank, Module.finrank_self,
    Nat.cast_one, one_mul, zero_add] at hu
  change height y - logHeight y = _
  rw [hz, sub_zero]
  exact le_antisymm hu (by simpa using hl)

end ArithmeticJets.DifferenceHeight
