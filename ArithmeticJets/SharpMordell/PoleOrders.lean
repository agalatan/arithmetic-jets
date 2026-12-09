module

public import ArithmeticJets.SharpMordell.Defs

/-!
# Normalized pole orders

A non-gap has a representative with leading coefficient one. Multiplying two such
representatives realizes the sum of their pole orders.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpMordellConjecture

open scoped LaurentSeries

/-- Normalize a representative of a non-gap, choosing one for pole order zero. -/
theorem normalize_pole {F : Type} [Field F] (A : Subalgebra F F⸨X⸩) {k : ℕ}
    (hk : k ∉ {k : ℕ | ∀ f ∈ A, f.order ≠ -k}) :
    ∃ f ∈ A, f.order = -(k : ℤ) ∧ f.leadingCoeff = 1 := by
  by_cases hk0 : k = 0
  · subst k
    exact ⟨1, A.one_mem, by simp, HahnSeries.leadingCoeff_one⟩
  simp only [Set.mem_ofPred_eq, ne_eq, not_forall, not_not, exists_prop] at hk
  obtain ⟨f, hf, ho⟩ := hk
  have hn : f ≠ 0 := by
    rintro rfl
    simp [hk0] at ho
  have hc := HahnSeries.leadingCoeff_ne_zero.mpr hn
  refine ⟨algebraMap F F⸨X⸩ f.leadingCoeff⁻¹ * f, A.mul_mem (A.algebraMap_mem _) hf, ?_⟩
  rw [LaurentSeries.algebraMap_apply,
    HahnSeries.order_mul (HahnSeries.C_ne_zero (inv_ne_zero hc)) hn,
    HahnSeries.order_C, zero_add, HahnSeries.leadingCoeff_mul,
    HahnSeries.C_apply, HahnSeries.leadingCoeff_of_single, inv_mul_cancel₀ hc]
  exact ⟨ho, rfl⟩

/-- The pole orders attained by a Laurent series subalgebra are closed under addition. -/
theorem pole_orders_add {F : Type} [Field F] (A : Subalgebra F F⸨X⸩) (i j : ℕ)
    (hi : i ∉ {k : ℕ | ∀ f ∈ A, f.order ≠ -k})
    (hj : j ∉ {k : ℕ | ∀ f ∈ A, f.order ≠ -k}) :
    i + j ∉ {k : ℕ | ∀ f ∈ A, f.order ≠ -k} := by
  obtain ⟨f, hf, hfi, hfc⟩ := normalize_pole A hi
  obtain ⟨g, hg, hgj, hgc⟩ := normalize_pole A hj
  intro h
  apply h (f * g) (A.mul_mem hf hg)
  rw [HahnSeries.order_mul_of_ne_zero (by simp [hfc, hgc]), hfi, hgj, Nat.cast_add, neg_add]

end SharpMordellConjecture
