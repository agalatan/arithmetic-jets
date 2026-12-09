module

public import ArithmeticJets.SharpMordell.Defs
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.RingHom.StandardSmooth
public import Mathlib.RingTheory.Unramified.LocalRing

/-!
# Normality of the curve in the Sharp Mordell specification

A relative-dimension-one standard smooth chart is étale over an affine line.
At each prime, unramifiedness identifies the maximal ideal of the localization
with the extension of a principal ideal in the polynomial ring.
-/

open CategoryTheory AlgebraicGeometry

namespace SharpMordellConjecture

public section

/-- Local rings of an étale domain over a principal ideal ring are integrally closed. -/
theorem etale_localization_integrally_closed {A B : Type} [CommRing A] [CommRing B]
    [IsPrincipalIdealRing A] [IsDomain B] (g : A →+* B) (hg : g.Etale)
    (q : Ideal B) [q.IsPrime] : IsIntegrallyClosed (Localization.AtPrime q) := by
  let := g.toAlgebra
  have : Algebra.Etale A B := hg
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing A B
  let p := q.under A
  let := Localization.AtPrime.algebraOfLiesOver p q
  have h : (IsLocalRing.maximalIdeal (Localization.AtPrime q)).IsPrincipal := by
    rw [← Algebra.IsUnramifiedAt.map_eq A p q]
    exact (IsPrincipalIdealRing.principal p).map_ringHom _
  have : IsPrincipalIdealRing (Localization.AtPrime q) :=
    ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain (Localization.AtPrime q)).out 5 1).mp h
  infer_instance

/-- A standard smooth chart of relative dimension one over a field has normal local rings. -/
theorem chart_localization_integrally_closed {K B : Type} [CommRing K] [CommRing B]
    [IsDomain B] (hK : IsField K) (f : K →+* B) (hf : f.IsStandardSmoothOfRelativeDimension 1)
    (q : Ideal B) [q.IsPrime] : IsIntegrallyClosed (Localization.AtPrime q) := by
  let := hK.toField
  let e := (MvPolynomial.uniqueAlgEquiv K (Fin 1)).symm
  have : IsPrincipalIdealRing (MvPolynomial (Fin 1) K) :=
    IsPrincipalIdealRing.of_surjective e.toRingHom e.surjective
  obtain ⟨g, _, hg⟩ := hf.exists_etale_mvPolynomial
  exact etale_localization_integrally_closed g hg q

/-- Every stalk on a curve in the specification is integrally closed. -/
theorem stalk_integrally_closed {F : Type} [Field F] (C : Arithmetic.SmoothCurve F) (y : C.X) :
    IsIntegrallyClosed (C.X.presheaf.stalk y) := by
  obtain ⟨U, _, V, hV, hy, e, hf⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (f := C.hom) (n := 1) y
  have hU : U = ⊤ := by
    apply top_unique
    intro z _
    rw [Subsingleton.elim z (C.hom y)]
    exact e hy
  subst U
  have hK : IsField Γ(Spec (.of F), ⊤) :=
    (Scheme.ΓSpecIso (.of F)).commRingCatIsoToRingEquiv.toMulEquiv.isField (Field.toIsField F)
  have : Nonempty V := ⟨⟨y, hy⟩⟩
  let q := (hV.primeIdealOf ⟨y, hy⟩).asIdeal
  have := chart_localization_integrally_closed hK _ hf q
  let := C.X.presheaf.algebra_section_stalk ⟨y, hy⟩
  have := hV.isLocalization_stalk ⟨y, hy⟩
  exact IsIntegrallyClosed.of_equiv
    (IsLocalization.algEquiv q.primeCompl (Localization.AtPrime q)
      (C.X.presheaf.stalk y)).toRingEquiv

end

end SharpMordellConjecture
