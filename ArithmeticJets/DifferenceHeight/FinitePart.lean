module

public import Mathlib.NumberTheory.Height.NumberField
import Mathlib.RingTheory.Ideal.Norm.RelNorm

/-!
# Finite places under extension of the ground field

The integral coordinates generate an ideal whose absolute norm is the reciprocal
of the finite part of their height. Extending this ideal raises its absolute norm
to the degree of the field extension.
-/

@[expose] public section

set_option autoImplicit false

namespace ArithmeticJets.DifferenceHeight

open NumberField Module

/-- The nonarchimedean product of a nonzero integral tuple scales by the field degree. -/
theorem finite_part_map {ι K L : Type} [Finite ι] [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] (x : ι → 𝓞 K) (hx : x ≠ 0) :
    (∏ᶠ v : FinitePlace L, ⨆ i, v (algebraMap K L (x i))) =
      (∏ᶠ v : FinitePlace K, ⨆ i, v (x i)) ^ finrank K L := by
  let y := algebraMap (𝓞 K) (𝓞 L) ∘ x
  have hy : y ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    exact Function.ne_iff.mpr ⟨i,
      (map_ne_zero_iff _ (RingOfIntegers.algebraMap.injective K L)).mpr hi⟩
  have hcoe (i : ι) : (y i : L) = algebraMap K L (x i) := rfl
  have hspan : Ideal.span (Set.range y) =
      (Ideal.span (Set.range x)).map (algebraMap (𝓞 K) (𝓞 L)) := by
    rw [Ideal.map_span, Set.range_comp]
  have hK := absNorm_mul_finprod_finitePlace_eq_one hx
  have hL := absNorm_mul_finprod_finitePlace_eq_one hy
  simp_rw [hcoe] at hL
  rw [hspan, Ideal.absNorm_algebraMap, ← IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L,
    Nat.cast_pow] at hL
  apply mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hL)
  rw [hL, ← mul_pow, hK, one_pow]

end ArithmeticJets.DifferenceHeight
