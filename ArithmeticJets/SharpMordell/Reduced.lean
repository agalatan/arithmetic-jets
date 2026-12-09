module

public import ArithmeticJets.SharpMordell.Normal
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.FieldTheory.Perfect

/-!
# Reduced marked divisors

The same local argument gives squarefreeness in the polynomial presentation
and radicality in the Laurent series presentation.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpMordellConjecture

open Arithmetic Arithmetic.SmoothCurve Arithmetic.MilnorWood Polynomial
open scoped LaurentSeries

variable {F : Type} [Field F]

/-- At every point of the curve, vanishing of a positive power implies vanishing. -/
theorem vanishes_of_pow (C : SmoothCurve F) (y : C.X) {u : C.field} {n : ℕ} (hn : 0 < n)
    (hu : VanishesAt y (u ^ n)) : VanishesAt y u := by
  have : IsIntegrallyClosed (C.X.presheaf.stalk y) := stalk_integrally_closed C y
  obtain ⟨a, ha, he⟩ := hu
  have hi : IsIntegral (C.X.presheaf.stalk y) (u ^ n) := he ▸ isIntegral_algebraMap
  obtain ⟨b, hb⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow hn hi
  refine ⟨b, ?_, hb⟩
  have e : b ^ n = a := by
    apply IsFractionRing.injective (C.X.presheaf.stalk y) C.X.functionField
    rw [map_pow, hb, he]
  have hp : (IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).IsPrime := inferInstance
  exact hp.mem_of_pow_mem n (e.symm ▸ ha)

/-- Every polynomial in a marked presentation is squarefree. -/
theorem marked_squarefree {P : Pair F} {u : P.C.field} {f : F[X]}
    (hf : P.IsPolynomial u f) : Squarefree f := by
  apply IsRadical.squarefree hf.2.2.1.ne_zero
  apply (isRadical_iff_pow_one_lt 2 one_lt_two).mpr
  intro p hp
  refine (hf.2.2.2 p).mpr fun y hy ↦ vanishes_of_pow P.C y zero_lt_two ?_
  rw [← map_pow]
  exact (hf.2.2.2 _).mp hp y hy

/-- Even though the specification only requests a product of linear factors,
every such list is injective over a perfect base field. -/
theorem marked_roots_injective [PerfectField F] {E : Type} [Field E] [Algebra F E]
    {P : Pair F} {u : P.C.field} {f : F[X]} {n : ℕ} {α : Fin n → E}
    (hf : P.IsPolynomial u f)
    (hs : f.map (algebraMap F E) = ∏ i, (Polynomial.X - Polynomial.C (α i))) :
    Function.Injective α := by
  have h := (PerfectField.separable_iff_squarefree.mpr (marked_squarefree hf)).map
    (f := algebraMap F E)
  rw [hs] at h
  exact h.injective_of_prod_X_sub_C

/-- The ideal in a Laurent expansion of the marked divisor is radical. -/
theorem marked_ideal_radical {P : Pair F} {j : P.C.field →ₐ[F] F⸨X⸩}
    {I : Ideal (regularOff j)} (hI : P.IsIdeal j I) : I.IsRadical := by
  apply (Ideal.isRadical_iff_pow_one_lt 2 one_lt_two).mpr
  intro a ha
  have hr : regularOff j ≤ j.range :=
    Algebra.adjoin_le fun _ ⟨f, _, hf⟩ ↦ ⟨f, hf⟩
  obtain ⟨f, hf⟩ := hr a.2
  change j f = a.1 at hf
  refine (hI f a hf).mpr fun y hy ↦ vanishes_of_pow P.C y zero_lt_two ?_
  exact (hI (f ^ 2) (a ^ 2) (by rw [map_pow, hf]; rfl)).mp ha y hy

end SharpMordellConjecture
