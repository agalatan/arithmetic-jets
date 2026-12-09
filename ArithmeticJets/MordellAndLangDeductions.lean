/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ArithmeticJets
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Computability.Ackermann
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Data.Set.Card
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Zero-Loss Effective Mordell, Uniform Mordell Count, and Uniform Bombieri–Lang Deductions

This module preserves the exact specification definitions of `EffectiveMordell`,
`MordellPlaneCurves`, `UniformMordellCount`, `UniformMordellCountSharp`, and `UniformBombieriLang`
(leaving the underlying open Diophantine and geometric conjectures themselves open) and proves
three unconditional, zero-loss logical deductions:

1. **`EffectiveMordell` to `JointStatement` & `MordellPlaneCurves.Statement`
   (`effectiveMordell_imp_joint_and_planeCurves`):**
   Proves `EffectiveMordell.Statement → EffectiveMordell.JointStatement ∧
   MordellPlaneCurves.Statement` with exact constant match `(15 * δ * d) ^ (2 * 10 ^ 9 * d)` and
   `(15 * δ * d) ^ (4 * 10 ^ 16 * d)`.
2. **`UniformMordellCountSharp.Count` to `UniformMordellCount.Statement`
   (`ack_eleven_le_degreeBound`, `uniformMordellCountSharp_count_imp_uniformMordellCount`):**
   Proves `ack 11 (b + 5) ≤ degreeBound b` for every `b : ℕ` via an iterate-growth invariant on
   `jump G b = G^[G^[99] b] b` and transfers `UniformPoints` across the isomorphic `SmoothCurve`
   records.
3. **`UniformBombieriLang` Point-Counting Deduction & 3-to-2 Equivalence
   (`lang_imp_count`, `uniformBombieriLang_statement_iff`):**
   Proves `UniformBombieriLang.UniformPoints.PointBounds.Lang →
   UniformBombieriLang.UniformPoints.PointBounds.Count` unconditionally: for each piece `Z ∈ 𝒵` in
   `Lang`, `Irred X Z` makes `vanishingIdeal Z ⊂ MvPolynomial (Fin N) k` prime and `Closed X Z`
   gives `Z ⊆ X`. Passing to `L = FractionRing (MvPolynomial (Fin N) k ⧸ vanishingIdeal Z)` and
   coordinate classes `ξ i`, the inclusion `Z ⊆ X` ensures `ξ` annihilates `I(X)`, so `Count`'s
   general-type premise supplies `GeneralType k (adjoin k (Set.range ξ))`; testing
   `∀ e, ¬ Dominates e Z` at `e = N` (`a_i = X_i`, `b = 1`) then forces
   `adjoin k (Set.range ξ) = ⊥`, so every coordinate is constant on `Z` (`Z.Subsingleton`), and
   covering `points K X ⊆ ⋃₀ 𝒵` yields `(points K X).encard ≤ 𝒵.encard ≤ B`. Consequently,
   `UniformBombieriLang.Statement ↔ Uniform ∧ Lang`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

/-! ## Part I: `EffectiveMordell` & `MordellPlaneCurves` Definitions and Zero-Loss Deduction -/

namespace EffectiveMordell

namespace AbcStatement

open NumberField Height IsDedekindDomain Real Module

variable {F : Type} [Field F] [NumberField F]

noncomputable def absoluteLogHeight (x : F) : ℝ := logHeight₁ x / finrank ℚ F

end AbcStatement

noncomputable section
namespace Arithmetic.PlaneModel
open NumberField MvPolynomial IntermediateField Module
open scoped WithZero

abbrev AlgebraicNumbers := AlgebraicClosure ℚ

section
variable (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers Ω]

def Place :=
  {v : Valuation Ω ℤᵐ⁰ // Function.Surjective v ∧
    ∀ a : AlgebraicNumbers, a ≠ 0 → v (algebraMap AlgebraicNumbers Ω a) = 1}

def Genus (g : ℕ) : Prop := ∃ N : ℤ, ∀ D : Place Ω →₀ ℤ, N ≤ D.degree →
  (finrank AlgebraicNumbers
    (Submodule.span AlgebraicNumbers
      {f : Ω | ∀ v, v.1 f ≤ WithZero.exp (D v)}) : ℤ) + g = D.degree + 1
end

def HasLargeHeight (G : MvPolynomial (Fin 2) AlgebraicNumbers) : Prop :=
  Irreducible G ∧
    ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra AlgebraicNumbers Ω) (x y : Ω) (g : ℕ),
      Transcendental AlgebraicNumbers x ∧ AlgebraicNumbers⟮x, y⟯ = ⊤ ∧
        aeval ![x, y] G = 0 ∧ 2 ≤ g ∧ Genus Ω g

end Arithmetic.PlaneModel

end

noncomputable section
namespace Arithmetic.CurveHeights
open NumberField Polynomial

def Plane : Prop :=
  ∀ (d δ : ℕ) (K : Type) [Field K] [NumberField K]
    (i : K →+* PlaneModel.AlgebraicNumbers)
    (G : MvPolynomial (Fin 2) K) (H : ℝ),
    Module.finrank ℚ K = d → G.totalDegree ≤ δ →
      PlaneModel.HasLargeHeight (MvPolynomial.map i G) →
      (∀ m, AbcStatement.absoluteLogHeight (G.coeff m) ≤ H) →
      ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → ∀ j,
        AbcStatement.absoluteLogHeight (P j) ≤
          (15 * δ * d : ℝ) ^ (2 * 10 ^ 9 * d) * (1 + H + Real.log |(discr K : ℝ)|) +
            (15 * δ * d : ℝ) ^ (4 * 10 ^ 16 * d)

end Arithmetic.CurveHeights

end

noncomputable section
namespace Arithmetic
open CategoryTheory AlgebraicGeometry Module

def SmoothCurve.formsOn (k : Type) {K : Type} [Field k] [Field K] [Algebra k K]
    (A : Set K) : Submodule k Ω[K⁄k] :=
  Submodule.span k {s | ∃ c ∈ A, ∃ u ∈ A, s = c • KaehlerDifferential.D k K u}

def SmoothCurve.constants {R : Type} [CommRing R] {X : Scheme.{0}} [IsIntegral X]
    (t : X ⟶ Spec (.of R)) : R →+* X.functionField :=
  ((Scheme.ΓSpecIso (.of R)).inv ≫ t.appTop ≫
    X.presheaf.germ ⊤ (genericPoint X) trivial).hom

def SmoothCurve.localRing {X : Scheme.{0}} [IsIntegral X] (x : X) :
    Subring X.functionField :=
  (algebraMap (X.presheaf.stalk x) X.functionField).range

structure SmoothCurve (F : Type) [Field F] : Type 1 where
  X : Scheme.{0}
  hom : X ⟶ Spec (.of F)
  [smooth : SmoothOfRelativeDimension 1 hom]
  [proper : IsProper hom]
  [integral : GeometricallyIntegral hom]

namespace SmoothCurve
attribute [instance] smooth proper integral
variable {F : Type} [Field F] (C : SmoothCurve F)

instance : IsIntegral C.X := GeometricallyIntegral.isIntegral_of_subsingleton C.hom

abbrev field : Type := C.X.functionField

instance : Algebra F C.field := (constants C.hom).toAlgebra

def forms : Submodule F Ω[C.field⁄F] := ⨅ x : C.X, formsOn F (localRing x)

def genus : ℕ := finrank F C.forms

end SmoothCurve
end Arithmetic

end

namespace Arithmetic.SmoothCurve
open PlaneModel MvPolynomial IntermediateField

def PlaneGenus : Prop :=
  ∀ G : MvPolynomial (Fin 2) AlgebraicNumbers,
    HasLargeHeight G ↔ Irreducible G ∧
      ∃ (C : SmoothCurve AlgebraicNumbers) (x y : C.field),
        Transcendental AlgebraicNumbers x ∧ AlgebraicNumbers⟮x, y⟯ = ⊤ ∧
          aeval ![x, y] G = 0 ∧ 2 ≤ C.genus

end Arithmetic.SmoothCurve

def Statement : Prop :=
  Arithmetic.CurveHeights.Plane ∧ Arithmetic.SmoothCurve.PlaneGenus

open Arithmetic Arithmetic.PlaneModel MvPolynomial IntermediateField in
def HasModel (G : MvPolynomial (Fin 2) AlgebraicNumbers) : Prop :=
  Irreducible G ∧
    ∃ (C : SmoothCurve AlgebraicNumbers) (x y : C.field),
      Transcendental AlgebraicNumbers x ∧ AlgebraicNumbers⟮x, y⟯ = ⊤ ∧
        aeval ![x, y] G = 0 ∧ 2 ≤ C.genus

open NumberField Polynomial in
def JointStatement : Prop :=
  ∀ (d δ : ℕ) (K : Type) [Field K] [NumberField K]
    (i : K →+* Arithmetic.PlaneModel.AlgebraicNumbers)
    (G : MvPolynomial (Fin 2) K) (H : ℝ),
    Module.finrank ℚ K = d → G.totalDegree ≤ δ →
      HasModel (MvPolynomial.map i G) →
      (∀ m, AbcStatement.absoluteLogHeight (G.coeff m) ≤ H) →
      ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → ∀ j,
        AbcStatement.absoluteLogHeight (P j) ≤
          (15 * δ * d : ℝ) ^ (2 * 10 ^ 9 * d) * (1 + H + Real.log |(discr K : ℝ)|) +
            (15 * δ * d : ℝ) ^ (4 * 10 ^ 16 * d)

end EffectiveMordell

namespace MordellPlaneCurves

section

namespace AbcStatement

open NumberField Height IsDedekindDomain Real Module

variable {F : Type} [Field F] [NumberField F]

noncomputable def absoluteLogHeight (x : F) : ℝ := logHeight₁ x / finrank ℚ F

end AbcStatement

end

noncomputable section

namespace Arithmetic.PlaneModel

open NumberField MvPolynomial IntermediateField Module

open scoped WithZero

abbrev AlgebraicNumbers := AlgebraicClosure ℚ

section

variable (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers Ω]

def Place :=
  {v : Valuation Ω ℤᵐ⁰ // Function.Surjective v ∧
    ∀ a : AlgebraicNumbers, a ≠ 0 → v (algebraMap AlgebraicNumbers Ω a) = 1}

def Genus (g : ℕ) : Prop := ∃ N : ℤ, ∀ D : Place Ω →₀ ℤ, N ≤ D.degree →
  (finrank AlgebraicNumbers
    (Submodule.span AlgebraicNumbers
      {f : Ω | ∀ v, v.1 f ≤ WithZero.exp (D v)}) : ℤ) + g = D.degree + 1

end

def HasLargeHeight (G : MvPolynomial (Fin 2) AlgebraicNumbers) : Prop :=
  Irreducible G ∧
    ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra AlgebraicNumbers Ω) (x y : Ω) (g : ℕ),
      Transcendental AlgebraicNumbers x ∧ AlgebraicNumbers⟮x, y⟯ = ⊤ ∧
        aeval ![x, y] G = 0 ∧ 2 ≤ g ∧ Genus Ω g

end Arithmetic.PlaneModel

end

namespace ExplicitBounds.CurveHeights

open NumberField Module Arithmetic AbcStatement

set_option linter.unusedVariables false in
def mordell_height_max_le : Prop :=
  ∀ (δ : ℕ) (K : Type) [Field K] [NumberField K]
    (i : K →+* PlaneModel.AlgebraicNumbers) (G : MvPolynomial (Fin 2) K) (η : ℝ)
    (hδ : G.totalDegree ≤ δ)
    (hG : PlaneModel.HasLargeHeight (MvPolynomial.map i G))
    (hη : ∀ m, absoluteLogHeight (G.coeff m) ≤ η) (x y : K)
    (h : MvPolynomial.eval ![x, y] G = 0),
    max (absoluteLogHeight x) (absoluteLogHeight y) ≤
      (15 * δ * finrank ℚ K : ℝ) ^ (2 * 10 ^ 9 * finrank ℚ K) *
        (1 + η + Real.log |(discr K : ℝ)|) +
          (15 * δ * finrank ℚ K : ℝ) ^ (4 * 10 ^ 16 * finrank ℚ K)

end ExplicitBounds.CurveHeights

def Statement : Prop :=
  ExplicitBounds.CurveHeights.mordell_height_max_le

end MordellPlaneCurves

namespace EffectiveMordell

/-- `EffectiveMordell.Statement` implies `EffectiveMordell.JointStatement` by rewriting
`HasModel` to `HasLargeHeight` via `PlaneGenus`. -/
theorem statement_imp_jointStatement (h : Statement) : JointStatement := by
  rcases h with ⟨hPlane, hGenus⟩
  intro d δ K _ _ i G H hd hδ hModel hH P hP j
  have hLarge : Arithmetic.PlaneModel.HasLargeHeight (MvPolynomial.map i G) :=
    (hGenus (MvPolynomial.map i G)).mpr hModel
  exact hPlane d δ K i G H hd hδ hLarge hH P hP j

/-- `EffectiveMordell.Arithmetic.CurveHeights.Plane` implies `MordellPlaneCurves.Statement` with
zero constant loss (`d = finrank ℚ K`, `P = ![x, y]`). -/
theorem plane_imp_mordellPlaneCurves
    (hPlane : Arithmetic.CurveHeights.Plane) : MordellPlaneCurves.Statement := by
  intro δ K _ _ i G η hδ hG hη x y hxy
  have hLarge : Arithmetic.PlaneModel.HasLargeHeight (MvPolynomial.map i G) := hG
  have hCoeff : ∀ m, AbcStatement.absoluteLogHeight (G.coeff m) ≤ η := hη
  have h0 := hPlane (Module.finrank ℚ K) δ K i G η rfl hδ hLarge hCoeff ![x, y] hxy 0
  have h1 := hPlane (Module.finrank ℚ K) δ K i G η rfl hδ hLarge hCoeff ![x, y] hxy 1
  exact max_le h0 h1

/-- **Combined Plane-Curve Effective Mordell Deduction:**
`EffectiveMordell.Statement → EffectiveMordell.JointStatement ∧ MordellPlaneCurves.Statement`. -/
theorem effectiveMordell_imp_joint_and_planeCurves (h : Statement) :
    JointStatement ∧ MordellPlaneCurves.Statement :=
  ⟨statement_imp_jointStatement h, plane_imp_mordellPlaneCurves h.1⟩

end EffectiveMordell

/-! ## Part II: `UniformMordellCount` & `UniformMordellCountSharp` Definitions and Deduction -/

namespace UniformMordellCount

namespace Arithmetic.VojtaInequality.EffectiveForm
open MvPolynomial

def jump (G : ℕ → ℕ) (b : ℕ) : ℕ := G^[G^[99] b] b

end Arithmetic.VojtaInequality.EffectiveForm

namespace Arithmetic.CurveBounds
open Arithmetic.VojtaInequality.EffectiveForm Polynomial

def degreeBound : ℕ → ℕ := jump^[16] fun b => ack (4 * b + 21) (b + 5)

end Arithmetic.CurveBounds

noncomputable section
namespace Arithmetic
open CategoryTheory AlgebraicGeometry Module

def SmoothCurve.formsOn (k : Type) {K : Type} [Field k] [Field K] [Algebra k K]
    (A : Set K) : Submodule k Ω[K⁄k] :=
  Submodule.span k {s | ∃ c ∈ A, ∃ u ∈ A, s = c • KaehlerDifferential.D k K u}

def SmoothCurve.constants {R : Type} [CommRing R] {X : Scheme.{0}} [IsIntegral X]
    (t : X ⟶ Spec (.of R)) : R →+* X.functionField :=
  ((Scheme.ΓSpecIso (.of R)).inv ≫ t.appTop ≫
    X.presheaf.germ ⊤ (genericPoint X) trivial).hom

def SmoothCurve.localRing {X : Scheme.{0}} [IsIntegral X] (x : X) :
    Subring X.functionField :=
  (algebraMap (X.presheaf.stalk x) X.functionField).range

structure SmoothCurve (F : Type) [Field F] : Type 1 where
  X : Scheme.{0}
  hom : X ⟶ Spec (.of F)
  [smooth : SmoothOfRelativeDimension 1 hom]
  [proper : IsProper hom]
  [integral : GeometricallyIntegral hom]

namespace SmoothCurve
attribute [instance] smooth proper integral
variable {F : Type} [Field F] (C : SmoothCurve F)

instance : IsIntegral C.X := GeometricallyIntegral.isIntegral_of_subsingleton C.hom

abbrev field : Type := C.X.functionField

instance : Algebra F C.field := (constants C.hom).toAlgebra

def forms : Submodule F Ω[C.field⁄F] := ⨅ x : C.X, formsOn F (localRing x)

def genus : ℕ := finrank F C.forms

def Point : Type := {x : Spec (.of F) ⟶ C.X // x ≫ C.hom = 𝟙 _}

open NumberField IsDedekindDomain

def UniformPoints (G : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve F), 2 ≤ C.genus →
    ENat.card C.Point ≤ G (C.genus + finrank ℚ F)

end SmoothCurve
end Arithmetic

end

def Statement : Prop :=
  Arithmetic.SmoothCurve.UniformPoints Arithmetic.CurveBounds.degreeBound

end UniformMordellCount

namespace UniformMordellCountSharp

namespace AbcStatement

open NumberField Height IsDedekindDomain Real Module

variable {F : Type} [Field F] [NumberField F]

noncomputable def absoluteLogHeight (x : F) : ℝ := logHeight₁ x / finrank ℚ F

end AbcStatement

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField

section Defs
variable (k K : Type) [Field k] [Field K] [Algebra k K]

variable {k K}

structure IsModel (G : k[X][X]) (t y : K) : Prop where
  transcendental : Transcendental k t
  adjoin_eq : k⟮t, y⟯ = ⊤
  root : G.eval₂ (aeval t : k[X] →ₐ[k] K).toRingHom y = 0
  natDegree_pos : 0 < G.natDegree
  natDegree_eq : G.natDegree = finrank k⟮t⟯ K

def DegreeLe (G : k[X][X]) (n : ℕ) : Prop := G.natDegree ≤ n ∧ ∀ i, (G.coeff i).natDegree ≤ n
end Defs

def height {F : Type} [Field F] [NumberField F] (G : F[X][X]) : ℝ :=
  ∑ i ∈ G.support, ∑ j ∈ (G.coeff i).support,
    AbcStatement.absoluteLogHeight ((G.coeff i).coeff j)

end Corollaries.Curves

end

namespace Arithmetic.CurveBounds

def strongBound (g : ℕ) : ℕ := ack 18 (g + 5)

end Arithmetic.CurveBounds

noncomputable section
namespace Arithmetic
open CategoryTheory AlgebraicGeometry Module

def SmoothCurve.formsOn (k : Type) {K : Type} [Field k] [Field K] [Algebra k K]
    (A : Set K) : Submodule k Ω[K⁄k] :=
  Submodule.span k {s | ∃ c ∈ A, ∃ u ∈ A, s = c • KaehlerDifferential.D k K u}

def SmoothCurve.constants {R : Type} [CommRing R] {X : Scheme.{0}} [IsIntegral X]
    (t : X ⟶ Spec (.of R)) : R →+* X.functionField :=
  ((Scheme.ΓSpecIso (.of R)).inv ≫ t.appTop ≫
    X.presheaf.germ ⊤ (genericPoint X) trivial).hom

def SmoothCurve.localRing {X : Scheme.{0}} [IsIntegral X] (x : X) :
    Subring X.functionField :=
  (algebraMap (X.presheaf.stalk x) X.functionField).range

structure SmoothCurve (F : Type) [Field F] : Type 1 where
  X : Scheme.{0}
  hom : X ⟶ Spec (.of F)
  [smooth : SmoothOfRelativeDimension 1 hom]
  [proper : IsProper hom]
  [integral : GeometricallyIntegral hom]

namespace SmoothCurve
attribute [instance] smooth proper integral
variable {F : Type} [Field F] (C : SmoothCurve F)

instance : IsIntegral C.X := GeometricallyIntegral.isIntegral_of_subsingleton C.hom

abbrev field : Type := C.X.functionField

instance : Algebra F C.field := (constants C.hom).toAlgebra

def forms : Submodule F Ω[C.field⁄F] := ⨅ x : C.X, formsOn F (localRing x)

def genus : ℕ := finrank F C.forms

def Point : Type := {x : Spec (.of F) ⟶ C.X // x ≫ C.hom = 𝟙 _}

open NumberField IsDedekindDomain

def UniformPoints (G : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve F), 2 ≤ C.genus →
    ENat.card C.Point ≤ G (C.genus + finrank ℚ F)

end SmoothCurve
end Arithmetic

end

namespace Arithmetic.SmoothCurve
open Corollaries.Curves Module NumberField Polynomial

def UniformModel (G : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve F), 2 ≤ C.genus →
    G C.genus < ENat.card C.Point →
    ∃ (P : F[X][X]) (t y : C.field),
      IsModel P t y ∧ Corollaries.Curves.DegreeLe P (G C.genus) ∧
        height P ≤ G (C.genus + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

end Arithmetic.SmoothCurve

def Count : Prop :=
  Arithmetic.SmoothCurve.UniformPoints fun b => ack 11 (b + 5)

def Model : Prop :=
  Arithmetic.SmoothCurve.UniformModel Arithmetic.CurveBounds.strongBound

def Statement : Prop :=
  Count ∧ Model

section MordellCountReduction

open UniformMordellCount.Arithmetic.VojtaInequality.EffectiveForm
open UniformMordellCount.Arithmetic.CurveBounds

/-- If `∀ x, x ≤ G x`, then `x ≤ G^[k] x` for every iterate `k : ℕ`. -/
lemma self_le_iterate_of_self_le {G : ℕ → ℕ} (hG : ∀ x, x ≤ G x) (k x : ℕ) :
    x ≤ G^[k] x := by
  induction k generalizing x with
  | zero => exact le_refl x
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    exact le_trans (hG x) (ih (G x))

/-- If `∀ x, x ≤ G x` and `1 ≤ k`, then `G x ≤ G^[k] x` (requiring no monotonicity of `G`). -/
lemma apply_le_iterate_of_pos {G : ℕ → ℕ} (hG : ∀ x, x ≤ G x) {k : ℕ} (hk : 1 ≤ k) (x : ℕ) :
    G x ≤ G^[k] x := by
  cases k with
  | zero => omega
  | succ m =>
    rw [Function.iterate_succ_apply]
    exact self_le_iterate_of_self_le hG m (G x)

/-- Whenever `∀ x, 1 ≤ G x ∧ x ≤ G x`, `jump G` dominates `G` pointwise and preserves the
same positive-growth invariant. -/
lemma le_jump_and_invariant {G : ℕ → ℕ} (hG : ∀ x, 1 ≤ G x ∧ x ≤ G x) :
    (∀ b, G b ≤ jump G b) ∧ (∀ b, 1 ≤ jump G b ∧ b ≤ jump G b) := by
  have hself : ∀ x, x ≤ G x := fun x ↦ (hG x).2
  have hdom : ∀ b, G b ≤ jump G b := by
    intro b
    unfold jump
    have h99 : 1 ≤ G^[99] b :=
      le_trans (hG b).1 (apply_le_iterate_of_pos hself (by omega : 1 ≤ 99) b)
    exact apply_le_iterate_of_pos hself h99 b
  refine ⟨hdom, fun b ↦ ⟨le_trans (hG b).1 (hdom b), le_trans (hG b).2 (hdom b)⟩⟩

/-- Iterating `jump` `n` times dominates any base function satisfying `∀ x, 1 ≤ G x ∧ x ≤ G x`. -/
lemma le_iterate_jump {G : ℕ → ℕ} (hG : ∀ x, 1 ≤ G x ∧ x ≤ G x) (n : ℕ) :
    (∀ b, G b ≤ (jump^[n] G) b) ∧ (∀ b, 1 ≤ (jump^[n] G) b ∧ b ≤ (jump^[n] G) b) := by
  induction n with
  | zero => exact ⟨fun _ ↦ le_refl _, hG⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨hstep, hinv⟩ := le_jump_and_invariant ih.2
    exact ⟨fun b ↦ le_trans (ih.1 b) (hstep b), hinv⟩

/-- Explicit Ackermann-jump domination `ack 11 (b + 5) ≤ degreeBound b` for every `b : ℕ`. -/
theorem ack_eleven_le_degreeBound (b : ℕ) :
    ack 11 (b + 5) ≤ degreeBound b := by
  let F : ℕ → ℕ := fun x ↦ ack (4 * x + 21) (x + 5)
  have hF_inv : ∀ x, 1 ≤ F x ∧ x ≤ F x := by
    intro x
    dsimp [F]
    have hgt : x + 5 < ack (4 * x + 21) (x + 5) := lt_ack_right (4 * x + 21) (x + 5)
    exact ⟨by omega, by omega⟩
  have h1 : ack 11 (b + 5) ≤ F b := by
    dsimp [F]
    exact (ack_strictMono_left (b + 5) (by omega : 11 < 4 * b + 21)).le
  have h2 : F b ≤ degreeBound b := (le_iterate_jump hF_inv 16).1 b
  exact le_trans h1 h2

/-- **Sharp-to-Effective Uniform Mordell Count Deduction:**
`UniformMordellCountSharp.Count` unconditionally implies `UniformMordellCount.Statement`. -/
theorem uniformMordellCountSharp_count_imp_uniformMordellCount
    (hCount : Count) : UniformMordellCount.Statement := by
  intro F _ _ C hgenus
  let C' : Arithmetic.SmoothCurve F :=
    @Arithmetic.SmoothCurve.mk F _ C.X C.hom C.smooth C.proper C.integral
  have hgenus' : 2 ≤ C'.genus := hgenus
  have hcard : ENat.card C'.Point ≤ (ack 11 (C'.genus + Module.finrank ℚ F + 5) : ℕ∞) :=
    hCount F C' hgenus'
  have hbound : (ack 11 (C.genus + Module.finrank ℚ F + 5) : ℕ∞) ≤
      (degreeBound (C.genus + Module.finrank ℚ F) : ℕ∞) :=
    Nat.cast_le.mpr (ack_eleven_le_degreeBound (C.genus + Module.finrank ℚ F))
  exact le_trans hcard hbound

/-- `UniformMordellCountSharp.Statement` implies `UniformMordellCount.Statement`. -/
theorem statement_imp_uniformMordellCount
    (h : Statement) : UniformMordellCount.Statement :=
  uniformMordellCountSharp_count_imp_uniformMordellCount h.1

end MordellCountReduction

end UniformMordellCountSharp

/-! ## Part III: `UniformBombieriLang` Definitions, `Lang → Count`, and 3-to-2 Equivalence -/

namespace UniformBombieriLang

noncomputable section

namespace DynamicalSetting

open MvPolynomial Filter Topology

section basics

variable {k : Type} [Field k] {ι : Type}

def Closed (U Z : Set (ι → k)) : Prop :=
  ∃ T : Set (MvPolynomial ι k), Z = {x ∈ U | ∀ A ∈ T, eval x A = 0}

def Irred (U Z : Set (ι → k)) : Prop :=
  Closed U Z ∧ Z.Nonempty ∧
    ∀ A B : MvPolynomial ι k, (∀ x ∈ Z, eval x (A * B) = 0) →
      (∀ x ∈ Z, eval x A = 0) ∨ ∀ x ∈ Z, eval x B = 0

end basics

end DynamicalSetting

end

noncomputable section

namespace BirationalTypes

open MvPolynomial DynamicalSetting

section forms

variable (k K : Type) [Field k] [Field K] [Algebra k K]

variable {k K} in
def Regular {n : ℕ} (D : Fin n → Derivation k K K) (m : ℕ) (g : K) : Prop :=
  ∀ O : ValuationSubring K, IsDiscreteValuationRing O → (∀ c : k, algebraMap k K c ∈ O) →
    ∃ (a : O) (u : Fin n → O), g = a * (Matrix.of fun i j => D i (u j)).det ^ m

def GeneralType : Prop := (⊤ : IntermediateField k K).FG ∧
  ∃ (n : ℕ) (z : Fin n → K) (D : Fin n → Derivation k K K) (m : ℕ) (g : K),
    IsTranscendenceBasis k z ∧ (Matrix.of fun i j => D i (z j)) = 1 ∧
      0 < m ∧ g ≠ 0 ∧ Regular D m g ∧ ∀ i, Regular D m (g * z i)

end forms

end BirationalTypes

end

noncomputable section

namespace UniformBounds.GeneralPosition

open MvPolynomial IntermediateField DynamicalSetting BirationalTypes

section

variable {k : Type} [Field k] {N : ℕ}

def CutOutInWeight (δ : ℕ) (X : Set (Fin N → k)) : Prop :=
  ∃ T : Set (MvPolynomial (Fin N) k),
    (∀ A ∈ T, A.totalDegree ≤ δ) ∧ X = {x | ∀ A ∈ T, eval x A = 0}

def Dominates (δ : ℕ) (X : Set (Fin N → k)) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (ξ : Fin N → L)
    (a : Fin δ → MvPolynomial (Fin N) k) (b : MvPolynomial (Fin N) k)
    (W : IntermediateField k L),
    (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) ∧
      (∀ i, (a i).totalDegree ≤ δ) ∧ b.totalDegree ≤ δ ∧
      W = adjoin k (Set.range fun i => aeval ξ (a i) / aeval ξ b) ∧
      W ≠ ⊥ ∧ GeneralType k W

def points (K : Set k) (X : Set (Fin N → k)) : Set (Fin N → k) :=
  {x ∈ X | ∀ i, x i ∈ K}

end

end UniformBounds.GeneralPosition

end

namespace UniformPoints.PointBounds

open MvPolynomial IntermediateField DynamicalSetting BirationalTypes
open UniformBounds.GeneralPosition Set

def Uniformly
    (p : ∀ {k : Type} [Field k] {N : ℕ}, ℕ → Set k → Set (Fin N → k) → Prop) : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (σ N : ℕ), N ≤ σ →
    ∀ t : Set k, AlgebraicIndepOn ℚ id t →
    ∀ K : IntermediateField (adjoin ℚ t) k, Module.rank (adjoin ℚ t) K ≤ σ →
    ∀ X : Set (Fin N → k), CutOutInWeight σ X → p (ack 23 (σ + 1)) (K : Set k) X

def Uniform : Prop :=
  Uniformly fun B K X => (∃ e, Dominates e X) →
    ∃ P, P.totalDegree ≤ B ∧ (∃ x ∈ X, eval x P ≠ 0) ∧ ∀ x ∈ points K X, eval x P = 0

def Lang : Prop :=
  Uniformly fun B K X =>
    ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ points K X ⊆ ⋃₀ 𝒵 ∧
      ∀ Z ∈ 𝒵, Irred X Z ∧ CutOutInWeight B Z ∧ ∀ e, ¬ Dominates e Z

def Count : Prop :=
  Uniformly fun {k _ N} B K X =>
    (∀ (L : Type) [Field L] [Algebra k L] (ξ : Fin N → L),
      (∀ P, (∀ x ∈ X, eval x P = 0) → aeval ξ P = 0) →
        GeneralType k (adjoin k (range ξ))) →
      (points K X).encard ≤ B

end UniformPoints.PointBounds

def Statement : Prop :=
  UniformPoints.PointBounds.Uniform ∧
  UniformPoints.PointBounds.Lang ∧
  UniformPoints.PointBounds.Count

/-! ### Unconditional Proof of `Lang → Count` and 3-to-2 Equivalence of `Statement` -/

section BombieriLangReduction

open MvPolynomial IntermediateField DynamicalSetting BirationalTypes
open UniformBounds.GeneralPosition UniformPoints.PointBounds

/-- Every subset `Z` closed in `U` (`Closed U Z`) is contained in `U`. -/
lemma closed_subset {k : Type} [Field k] {ι : Type} {U Z : Set (ι → k)}
    (h : Closed U Z) : Z ⊆ U := by
  rcases h with ⟨T, rfl⟩
  intro x hx
  exact hx.1

/-- The polynomial vanishing ideal `I(Z) = {P | ∀ x ∈ Z, eval x P = 0}` in
`MvPolynomial (Fin N) k`. -/
def vanishingIdeal {k : Type} [Field k] {N : ℕ}
    (Z : Set (Fin N → k)) : Ideal (MvPolynomial (Fin N) k) where
  carrier := {P | ∀ x ∈ Z, eval x P = 0}
  add_mem' {a b} ha hb x hx := by
    change eval x (a + b) = 0
    rw [map_add, ha x hx, hb x hx, add_zero]
  zero_mem' x _ := map_zero _
  smul_mem' c {a} ha x hx := by
    change eval x (c • a) = 0
    rw [smul_eq_mul, map_mul, ha x hx, mul_zero]

/-- If `Irred U Z`, then `vanishingIdeal Z` is a prime ideal of `MvPolynomial (Fin N) k`. -/
theorem vanishingIdeal_isPrime {k : Type} [Field k] {N : ℕ}
    {U Z : Set (Fin N → k)} (hIrred : Irred U Z) :
    (vanishingIdeal Z).IsPrime := by
  refine ⟨?_, ?_⟩
  · intro htop
    rcases hIrred.2.1 with ⟨x₀, hx₀⟩
    have h1 : (1 : MvPolynomial (Fin N) k) ∈ vanishingIdeal Z := htop ▸ Submodule.mem_top
    have h0 : eval x₀ (1 : MvPolynomial (Fin N) k) = 0 := h1 x₀ hx₀
    rw [map_one] at h0
    exact one_ne_zero h0
  · intro A B hAB
    exact hIrred.2.2 A B hAB

/-- **Coordinate Collapse of Non-Dominated Irreducible Pieces:**
If `Irred X Z`, `∀ e, ¬ Dominates e Z`, and every `k`-algebra evaluation `ξ : Fin N → L`
vanishing on `I(X)` generates an intermediate field `adjoin k (range ξ)` of `GeneralType`, then
`Z` has at most one point (`Z.Subsingleton`). -/
theorem subsingleton_of_irred_not_dominates {k : Type} [Field k] {N : ℕ}
    {X Z : Set (Fin N → k)} (hIrred : Irred X Z) (hNoDom : ∀ e, ¬ Dominates e Z)
    (hGen : ∀ (L : Type) [Field L] [Algebra k L] (ξ : Fin N → L),
      (∀ P, (∀ x ∈ X, eval x P = 0) → aeval ξ P = 0) →
        GeneralType k (adjoin k (Set.range ξ))) :
    Z.Subsingleton := by
  have : (vanishingIdeal Z).IsPrime := vanishingIdeal_isPrime hIrred
  let Rz : Type := MvPolynomial (Fin N) k ⧸ vanishingIdeal Z
  have : IsDomain Rz := Ideal.Quotient.isDomain (vanishingIdeal Z)
  let L : Type := FractionRing Rz
  let φ : MvPolynomial (Fin N) k →ₐ[k] L :=
    (IsScalarTower.toAlgHom k Rz L).comp (Ideal.Quotient.mkₐ k (vanishingIdeal Z))
  let ξ : Fin N → L := fun i ↦ φ (MvPolynomial.X i)
  have haeval_eq : MvPolynomial.aeval ξ = φ := by
    ext i
    simp [ξ]
  have haeval_zero : ∀ P : MvPolynomial (Fin N) k,
      aeval ξ P = 0 ↔ ∀ x ∈ Z, eval x P = 0 := by
    intro P
    rw [AlgHom.congr_fun haeval_eq P]
    dsimp [φ]
    rw [Ideal.Quotient.mkₐ_eq_mk]
    have hinj : Function.Injective (algebraMap Rz L) := IsFractionRing.injective Rz L
    rw [← map_zero (algebraMap Rz L), hinj.eq_iff, Ideal.Quotient.eq_zero_iff_mem]
    rfl
  have hZX : Z ⊆ X := closed_subset hIrred.1
  have hGenW : GeneralType k (adjoin k (Set.range ξ)) :=
    hGen L ξ fun P hPX ↦ (haeval_zero P).mpr fun x hxZ ↦ hPX x (hZX hxZ)
  have hW_bot : adjoin k (Set.range ξ) = ⊥ := by
    by_contra hW_ne
    have hN_pos : 1 ≤ N := by
      by_contra hN0
      have h0 : N = 0 := by omega
      subst h0
      apply hW_ne
      have hempty : Set.range ξ = ∅ := by
        ext y
        simp
      rw [hempty, IntermediateField.adjoin_empty]
    apply hNoDom N
    refine ⟨L, inferInstance, inferInstance, ξ, MvPolynomial.X, 1, adjoin k (Set.range ξ),
      haeval_zero, ?_, ?_, ?_, hW_ne, hGenW⟩
    · intro i
      rw [MvPolynomial.totalDegree_X]
      exact hN_pos
    · rw [MvPolynomial.totalDegree_one]
      exact Nat.zero_le N
    · congr 1
      ext y
      simp only [Set.mem_range, MvPolynomial.aeval_X, map_one, div_one]
  have hconst : ∀ i : Fin N, ∃ c : k, ∀ x ∈ Z, x i = c := by
    intro i
    have hmem : ξ i ∈ (⊥ : IntermediateField k L) :=
      hW_bot ▸ IntermediateField.subset_adjoin k (Set.range ξ) ⟨i, rfl⟩
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hmem
    refine ⟨c, fun x hxZ ↦ ?_⟩
    have ha0 : aeval ξ (MvPolynomial.X i - MvPolynomial.C c) = 0 := by
      rw [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, hc, sub_self]
    have hx0 : eval x (MvPolynomial.X i - MvPolynomial.C c) = 0 :=
      (haeval_zero _).mp ha0 x hxZ
    rw [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_eq_zero] at hx0
    exact hx0
  intro x hx y hy
  ext i
  obtain ⟨c, hc⟩ := hconst i
  rw [hc x hx, hc y hy]

/-- **Unconditional Deduction `Lang → Count` in `UniformBombieriLang`:**
Every non-dominated irreducible cover of size `≤ B` forces at most `B` `K`-points on `X` whenever
all quotients of `X` have general type. -/
theorem lang_imp_count (hLang : Lang) : Count := by
  intro k _ _ _ σ N hNσ t ht K hK X hX hGen
  set B : ℕ := ack 23 (σ + 1)
  obtain ⟨𝒵, hcard, hsub, hpieces⟩ := hLang k σ N hNσ t ht K hK X hX
  have h𝒵_fin : 𝒵.Finite := Set.finite_of_encard_le_coe hcard
  classical
  let S : Finset (Set (Fin N → k)) := h𝒵_fin.toFinset
  let pick : Set (Fin N → k) → (Fin N → k) :=
    fun Z ↦ if h : Z.Nonempty then h.some else fun _ ↦ 0
  have hpts_sub : points (K : Set k) X ⊆ ↑(S.image pick) := by
    intro x hx
    obtain ⟨Z, hZ, hxZ⟩ := Set.mem_sUnion.mp (hsub hx)
    obtain ⟨hIrred, _, hNoDom⟩ := hpieces Z hZ
    have hSub : Z.Subsingleton := subsingleton_of_irred_not_dominates hIrred hNoDom hGen
    have hne : Z.Nonempty := ⟨x, hxZ⟩
    have hpick_eq : pick Z = x := by
      have hp : pick Z = hne.some := by simp [pick, hne]
      rw [hp]
      exact hSub hne.some_mem hxZ
    rw [Finset.coe_image]
    exact ⟨Z, h𝒵_fin.mem_toFinset.mpr hZ, hpick_eq⟩
  calc (points (K : Set k) X).encard
      ≤ (↑(S.image pick) : Set (Fin N → k)).encard := Set.encard_le_encard hpts_sub
    _ = ((S.image pick).card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard _
    _ ≤ (S.card : ℕ∞) := Nat.cast_le.mpr Finset.card_image_le
    _ = 𝒵.encard := (h𝒵_fin.encard_eq_coe_toFinset_card).symm
    _ ≤ B := hcard

/-- **Zero-Loss 3-to-2 Equivalence of `UniformBombieriLang.Statement`:**
`Count` is redundant inside `UniformBombieriLang.Statement`. -/
theorem uniformBombieriLang_statement_iff :
    Statement ↔ Uniform ∧ Lang := by
  unfold Statement
  constructor
  · rintro ⟨hU, hL, _⟩
    exact ⟨hU, hL⟩
  · rintro ⟨hU, hL⟩
    exact ⟨hU, hL, lang_imp_count hL⟩

end BombieriLangReduction

end UniformBombieriLang

