module

public import ArithmeticJets.SharpMordell.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.FieldTheory.Minpoly.Finite
public import Mathlib.RingTheory.Polynomial.Tower
public import Mathlib.Tactic.Choose

/-!
# Degree of the polynomial cutting out a marked divisor

Each closed mark contributes a minimal polynomial of degree at most its residue degree.
Their product vanishes at every mark, so the defining polynomial divides it.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpMordellConjecture

open Arithmetic Arithmetic.SmoothCurve AlgebraicGeometry CategoryTheory Module Polynomial

variable {F : Type} [Field F]

/-- At each closed mark the residue degree is positive and hence finite-dimensional. -/
theorem closed_residue_degree_pos (C : SmoothCurve F) (y : C.X) (hy : IsClosed {y}) :
    0 < C.hom.residueDegree y := by
  have hc := isClosed_singleton_iff_isClosedImmersion.mp hy
  have hf : AlgebraicGeometry.IsFinite
      (Spec.map (C.hom.residueFieldMap y) ≫
        (Spec (.of F)).fromSpecResidueField (C.hom y)) := by
    rw [Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
      isFinite_iff_locallyOfFiniteType_of_jacobsonSpace]
    infer_instance
  have h := (AlgebraicGeometry.IsFinite.SpecMap_iff _).mp
    (AlgebraicGeometry.IsFinite.of_comp (Spec.map (C.hom.residueFieldMap y))
      ((Spec (.of F)).fromSpecResidueField (C.hom y)))
  let := (C.hom.residueFieldMap y).hom.toAlgebra
  have : Module.Finite ((Spec (.of F)).residueField (C.hom y)) (C.X.residueField y) := h
  exact Module.finrank_pos

/-- The constants defined at the generic point factor through every stalk. -/
theorem stalk_constants (C : SmoothCurve F) (y : C.X) :
    let : Algebra F (C.X.presheaf.stalk y) :=
      ((Scheme.ΓSpecIso (.of F)).inv ≫ C.hom.appTop ≫ C.X.presheaf.germ ⊤ y trivial).hom.toAlgebra
    IsScalarTower F (C.X.presheaf.stalk y) C.field := by
  let ι := (Scheme.ΓSpecIso (.of F)).inv ≫ C.hom.appTop
  let : Algebra F (C.X.presheaf.stalk y) :=
    (ι ≫ C.X.presheaf.germ ⊤ y trivial).hom.toAlgebra
  apply IsScalarTower.of_algebraMap_eq
  intro x
  exact (C.X.algebraMap_germ_eq_germToFunctionField (U := ⊤) (x := y) trivial (ι x)).symm

/-- A regular function at a closed mark satisfies a monic relation in the residue field.
Every multiple of that relation vanishes at the mark. -/
theorem local_relation (C : SmoothCurve F) (y : C.X) (hy : IsClosed {y})
    (u : C.field) (hu : u ∈ localRing y) :
    ∃ p : F[X], p.Monic ∧ p.natDegree ≤ C.hom.residueDegree y ∧
      ∀ q : F[X], p ∣ q → VanishesAt y (aeval u q) := by
  let ι := (Scheme.ΓSpecIso (.of F)).inv ≫ C.hom.appTop
  let : Algebra F (C.X.presheaf.stalk y) :=
    (ι ≫ C.X.presheaf.germ ⊤ y trivial).hom.toAlgebra
  have : IsScalarTower F (C.X.presheaf.stalk y) C.field := stalk_constants C y
  let : Algebra F (C.X.residueField y) :=
    Algebra.compHom _ ((C.X.Γevaluation y).hom.comp ι.hom)
  have he : C.hom.residueDegree y = finrank F (C.X.residueField y) :=
    C.hom.residueDegree_eq_finrank y
  have : Module.Finite F (C.X.residueField y) :=
    Module.finite_of_finrank_pos (he ▸ closed_residue_degree_pos C y hy)
  let ρ : C.X.presheaf.stalk y →ₐ[F] C.X.residueField y :=
    { toRingHom := (C.X.residue y).hom
      commutes' := fun _ ↦ rfl }
  obtain ⟨a, rfl⟩ := hu
  refine ⟨minpoly F (ρ a), minpoly.monic (Algebra.IsIntegral.isIntegral _),
    (minpoly.natDegree_le _).trans_eq he.symm, ?_⟩
  intro q hq
  refine ⟨aeval a q, ?_, (aeval_algebraMap_apply C.field a q).symm⟩
  apply (IsLocalRing.residue_eq_zero_iff _).mp
  change ρ (aeval a q) = 0
  rw [← aeval_algHom_apply]
  obtain ⟨b, rfl⟩ := hq
  rw [map_mul, minpoly.aeval, zero_mul]

/-- The equation in the supplied specification has degree at most the marked degree
whenever the coordinate is regular along the marked divisor. -/
theorem polynomial_degree_le {P : Pair F} {u : P.C.field} {f : F[X]}
    (hf : P.IsPolynomial u f) (hu : ∀ y ∈ P.Δ, u ∈ localRing y) :
    f.natDegree ≤ P.degree := by
  classical
  choose! p hp hd hv using fun y hy ↦ local_relation P.C y (P.closed y hy) u (hu y hy)
  have hprod := monic_prod_of_monic P.Δ p hp
  have hdvd : f ∣ ∏ y ∈ P.Δ, p y :=
    (hf.2.2.2 _).mpr fun y hy ↦ hv y hy _ (Finset.dvd_prod_of_mem p hy)
  exact (hf.2.2.1.natDegree_le_of_dvd hprod.ne_zero hdvd).trans
    ((natDegree_prod_le P.Δ p).trans (Finset.sum_le_sum hd))

end SharpMordellConjecture
