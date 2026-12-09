/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ArithmeticJets
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Geometrically.Reduced
public import Mathlib.AlgebraicGeometry.Group.Abelian
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import Mathlib.Computability.Ackermann
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.FractionalIdeal.Norm
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.Extension.Presentation.Basic
public import Mathlib.RingTheory.Unramified.Basic
public import Mathlib.Topology.KrullDimension

/-!
# Bogomolov–Miyaoka–Yau Section & Parshin–Zhang Reductions and Lang–Silverman Sublevel Monotonicity

This module preserves the exact specification definitions of `BogomolovMiyaokaYau` and
`LangSilvermanConjecture` side-by-side (leaving the open Arakelov, Néron, and Diophantine
conjectures themselves open) and proves three unconditional, zero-loss structural reductions:

1. **Unconditional `GlobalSections` Characterization & Local-Chart Specialization
   (`globalSections_mem_iff_forall_generator`, `exists_local_generator_of_mem_globalSections`,
   `sectionIdentities_iff_four`, `sectionIdentities_iff_gluing`):**
   Under `IsModel C f i`, pulling back constants `c : 𝓞 E` along
   `(Scheme.ΓSpecIso (.of (𝓞 E))).inv ≫ f.appTop` and restricting to `U` agrees under
   `restrict C i U h` with `algebraMap E C.field (algebraMap (𝓞 E) E c)` by `hModel.fibre.w` and
   the definition of `SmoothCurve.constants`. Consequently, every local generator range
   `Set.range (fun a : Γ(𝒳, U) ↦ restrict C i U h a • power E m ϑ)` is already closed under `0`,
   `+`, and `𝓞 E`-scalar multiplication, so its `𝓞 E`-span equals the range itself. This proves
   Conjunct 2 of `SectionIdentities` unconditionally and deduces the forward local-chart
   direction of Conjunct 3 from Conjunct 1 and `hModel.nodes`.
2. **Unconditional Sharp Parshin–Zhang Envelope & Zero-Loss 5-to-3 `BoundsWith` Reduction
   (`rho_nonneg_of_nonneg`, `rho_le_min`, `tau_nonneg`, `tau_le_two_mul_genus_sub_two`,
   `tau_le_min_toNat`, `boundsWith_iff_three`, `computableBounds_iff_three`):**
   Proves `0 ≤ rho g s ≤ min (2g - 2) (3s)` for all `1 ≤ g` and `s : ℝ`: on `3s ≤ g - 1`,
   `rho g s = 3s` directly without division (covering `s ≤ 0` and `s = 0`), while on `3s > g - 1`
   (`3s > 0`), `3s - (2g - 2 - (g - 1)^2 / (3s)) = (3s - (g - 1))^2 / (3s) ≥ 0`. Using
   `(1 : ℝ) / (m : ℝ) ≤ 1` for every `m : ℕ` (including `m = 0`) together with infimum attainment
   in `ℕ∞` when `nu C l < ⊤`, proves
   `0 ≤ tau C l ≤ ((min ((2 * C.genus - 2 : ℕ) : ℕ∞) (3 * nu C l)).toNat : ℝ)` and
   `tau C l ≤ 2 * (C.genus : ℝ) - 2` unconditionally (without `NodeIdentities`), deducing
   Conjuncts 2 and 3 of `BoundsWith` from Conjuncts 1 (`{l | nu C l ≠ 0}.Finite`), 4, and 5 with
   zero constant loss for all `2 ≤ g` and `0 ≤ ε`.
3. **Zero-Loss 3-to-2 Internal Reduction of `LangSilvermanConjecture.OverGround`
   (`module_mono`, `generates_mono`, `overGround_iff_two`,
   `langSilvermanConjecture_statement_iff`):**
   Proves monotonicity of endomorphism-orbit closures `module S` and generic-density generation
   `Generates S`, discharging Conjunct 1 of `OverGround` unconditionally from Conjunct 2 via the
   singleton-to-sublevel inclusion `{P} ⊆ {Q | c.canon Q ≤ c.canon P}`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

/-! ## Part 1: Verbatim Specification Definitions from `BogomolovMiyaokaYau` -/

namespace BogomolovMiyaokaYau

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

open NumberField IsDedekindDomain

end SmoothCurve

end Arithmetic

end

noncomputable section

namespace Arithmetic.SmoothCurve

open CategoryTheory AlgebraicGeometry Module NumberField MeasureTheory
  PiTensorProduct KaehlerDifferential

open scoped LaurentSeries TensorProduct ENNReal

section

variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (m : ℕ)

def power (ω : Ω[K⁄k]) : ⨂[K]^m Ω[K⁄k] := tprod K fun _ => ω

def pluriformsOn (A : Set K) : Submodule k (⨂[K]^m Ω[K⁄k]) :=
  Submodule.span k
    {ω | ∃ c ∈ A, ∃ u : Fin m → K, (∀ i, u i ∈ A) ∧ ω = c • tprod K fun i => D k K (u i)}

end

def HasValue {X : Scheme.{0}} [IsIntegral X] (p : Spec (.of ℂ) ⟶ X)
    (f : X.functionField) (z : ℂ) : Prop :=
  ∃ a, algebraMap _ X.functionField a = f ∧ Scheme.stalkClosedPointTo p a = z

variable {F : Type} [Field F] (C : SmoothCurve F)

def pluriforms (T : Set C.X) (m : ℕ) : Submodule F (⨂[C.field]^m Ω[C.field⁄F]) :=
  ⨅ y ∉ T, pluriformsOn F m (localRing y)

def mass (σ : F →+* ℂ) (m : ℕ) (s t : C.field) : ℝ≥0∞ :=
  ∫⁻ T : ℂ, ∑' q : {q : (Spec (.of ℂ) ⟶ C.X) × ℂ //
    q.1 ≫ C.hom = Spec.map (CommRingCat.ofHom σ) ∧ HasValue q.1 t T ∧ HasValue q.1 s q.2},
    ‖q.1.2‖ₑ ^ (2 / m : ℝ)

variable {C}

def IsBaseChange {E : Type} [Field E] [Algebra F E] {C' : SmoothCurve E}
    (p : C'.X ⟶ C.X) : Prop :=
  IsPullback p C'.hom C.hom (Spec.map (CommRingCat.ofHom (algebraMap F E)))

end Arithmetic.SmoothCurve

end

noncomputable section

namespace Arithmetic.SmoothCurve

open CategoryTheory AlgebraicGeometry Module NumberField MvPolynomial
  KaehlerDifferential Height IsDedekindDomain

section

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]

def jacobianWith {n : ℕ} (f : Fin n → MvPolynomial (Fin (n + 1)) A)
    (p : MvPolynomial (Fin (n + 1)) A) : MvPolynomial (Fin (n + 1)) A :=
  (Matrix.of fun i j => pderiv j (Fin.cons (α := fun _ => _) p f i)).det

def IsDualising (δ : Derivation A B B) : Prop :=
  ∃ (n : ℕ) (P : Algebra.Presentation A B (Fin (n + 1)) (Fin n)),
    ∀ p, δ (aeval P.val p) = aeval P.val (jacobianWith P.relation p)

def IsNodal (δ : Derivation A B B) : Prop :=
  Algebra.FormallyUnramified A (B ⧸ Ideal.span (Set.range δ))

end

section

variable {X T : Scheme.{0}} [IsIntegral X]

end

abbrev PlaneRing {A : Type} [CommRing A] (f : MvPolynomial (Fin 2) A) : Type :=
  MvPolynomial (Fin 2) A ⧸ Ideal.span {f}

end Arithmetic.SmoothCurve

end

noncomputable section

namespace Arithmetic.Parshin.SchemeSetting

open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential
  MeasureTheory SmoothCurve

open scoped ENNReal NNReal TensorProduct

def IsChart {𝒳 T : Scheme.{0}} (f : 𝒳 ⟶ T) (U : 𝒳.Opens)
    (δ : Γ(𝒳, U) → Γ(𝒳, U)) : Prop :=
  ∃ (V : T.Opens) (h : U ≤ f ⁻¹ᵁ V), IsAffineOpen U ∧ IsAffineOpen V ∧
    letI := (f.appLE V U h).hom.toAlgebra
    ∃ d : Derivation Γ(T, V) Γ(𝒳, U) Γ(𝒳, U), (∀ a, d a = δ a) ∧ IsDualising d ∧ IsNodal d

section

variable {E : Type} [Field E] (C : SmoothCurve E)

def restrict {𝒳 : Scheme.{0}} (i : C.X ⟶ 𝒳) (U : 𝒳.Opens)
    (h : genericPoint C.X ∈ i ⁻¹ᵁ U) : Γ(𝒳, U) →+* C.field :=
  (i.app U ≫ C.X.presheaf.germ _ _ h).hom

structure IsModel {R : Type} [CommRing R] [Algebra R E] {𝒳 : Scheme.{0}}
    (f : 𝒳 ⟶ Spec (.of R)) (i : C.X ⟶ 𝒳) : Prop where
  fibre : IsPullback i C.hom f (Spec.map (CommRingCat.ofHom (algebraMap R E)))
  proper : IsProper f
  flat : Flat f
  reduced : GeometricallyReduced f
  nodes : ∀ y, ∃ U δ, y ∈ U ∧ IsChart f U δ

def IsGenerator {𝒳 T : Scheme.{0}} (f : 𝒳 ⟶ T) (i : C.X ⟶ 𝒳) (U : 𝒳.Opens)
    (h : genericPoint C.X ∈ i ⁻¹ᵁ U) (ϑ : Ω[C.field⁄E]) : Prop :=
  ∃ δ, IsChart f U δ ∧ ∀ a, D E C.field (restrict C i U h a) = restrict C i U h (δ a) • ϑ

def IsStable {R : Type} [CommRing R] [Algebra R E] {𝒳 : Scheme.{0}}
    (f : 𝒳 ⟶ Spec (.of R)) (i : C.X ⟶ 𝒳) : Prop :=
  IsModel C f i ∧ ∀ y, ∃ n > 0, ∃ (ω : ⨂[C.field]^n Ω[C.field⁄E]) (W : 𝒳.Opens),
    y ∈ W ∧ IsAffineOpen W ∧ ∀ U h ϑ, IsGenerator C f i U h ϑ →
      ∃ a, ω = restrict C i U h a • power E n ϑ ∧ U ⊓ W = 𝒳.basicOpen a

def integral (a : ℝ≥0) (σ : E →+* ℂ) (m : ℕ) {n : ℕ} (s : Fin n → C.field)
    (t : C.field) (c : Fin n → ℂ) : ℝ≥0∞ :=
  ∫⁻ T : ℂ, ∑' q : {q : (Spec (.of ℂ) ⟶ C.X) × (Fin n → ℂ) //
    q.1 ≫ C.hom = Spec.map (CommRingCat.ofHom σ) ∧
      HasValue q.1 t T ∧ ∀ j, HasValue q.1 (s j) (q.2 j)},
    ‖∑ j, c j * q.1.2 j‖ₑ ^ (2 / m : ℝ) ∂(a • volume)

def wedgeNorm (a : ℝ≥0) (σ : E →+* ℂ) (m : ℕ) {n : ℕ} (s : Fin n → C.field)
    (t : C.field) : ℝ≥0∞ :=
  ⨅ (γ : Matrix (Fin n) (Fin n) ℂ) (_ : γ.det = 1),
    ∏ k, integral C a σ m s t (γ k) ^ (m / 2 : ℝ)

variable [NumberField E] {𝒳 : Scheme.{0}} (f : 𝒳 ⟶ Spec (.of (𝓞 E))) (i : C.X ⟶ 𝒳) (m : ℕ)

def GlobalSections : Submodule (𝓞 E) (⨂[C.field]^m Ω[C.field⁄E]) :=
  ⨅ (U : 𝒳.Opens) (h : genericPoint C.X ∈ i ⁻¹ᵁ U) (ϑ : Ω[C.field⁄E])
    (_ : IsGenerator C f i U h ϑ),
    .span (𝓞 E) (.range fun a => restrict C i U h a • power E m ϑ)

structure IsFrame {n : ℕ} (ξ : Fin n → GlobalSections C f i m)
    (s : Fin n → C.field) (t : C.field) : Prop where
  rank : finrank (𝓞 E) (GlobalSections C f i m) = n
  independent : LinearIndependent (𝓞 E) ξ
  coordinate : Transcendental E t
  eq : ∀ j, (ξ j).1 = s j • power E m (D E _ t)

end

def wedgeIndex (R : Type) {M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    {n : ℕ} (ξ : Fin n → M) : ℕ :=
  Nat.card (⋀[R]^n M ⧸ Submodule.span R {exteriorPower.ιMulti R n ξ})

def detDegree {E : Type} [Field E] [NumberField E] (C : SmoothCurve E) {𝒳 : Scheme.{0}}
    {f : 𝒳 ⟶ Spec (.of (𝓞 E))} {i : C.X ⟶ 𝒳} {m n : ℕ} (a : ℝ≥0)
    (ξ : Fin n → GlobalSections C f i m) (s : Fin n → C.field) (t : C.field) : ℝ :=
  Real.log (wedgeIndex (𝓞 E) ξ) - ∑ σ : E →+* ℂ, Real.log (wedgeNorm C a σ m s t).toReal

def ForModels
    (P : ∀ {E : Type} [Field E] [NumberField E] (C : SmoothCurve E) {𝒳 : Scheme.{0}}
      (_ : 𝒳 ⟶ Spec (.of (𝓞 E))) (_ : C.X ⟶ 𝒳) (_ : ℕ), Prop) : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] (C : SmoothCurve E) (𝒳 : Scheme.{0})
    (f : 𝒳 ⟶ Spec (.of (𝓞 E))) (i : C.X ⟶ 𝒳) (m : ℕ), IsModel C f i → 0 < m → P C f i m

def SectionIdentities : Prop := ForModels fun {E} _ _ C {𝒳} f i m =>
  (∀ U δ, IsChart f U δ → U ≠ ⊥ → ∃ h, Function.Injective (restrict C i U h) ∧
    ∃! ϑ : Ω[C.field⁄E],
      ∀ a, D E C.field (restrict C i U h a) = restrict C i U h (δ a) • ϑ) ∧
  (∀ ω, ω ∈ GlobalSections C f i m ↔
    ∀ U h ϑ, IsGenerator C f i U h ϑ → ∃ a, ω = restrict C i U h a • power E m ϑ) ∧
  (∀ ω, ω ∈ GlobalSections C f i m ↔ ∀ y : 𝒳, ∃ U h ϑ a,
    y ∈ U ∧ IsGenerator C f i U h ϑ ∧ ω = restrict C i U h a • power E m ϑ) ∧
  Module.Finite (𝓞 E) (GlobalSections C f i m) ∧
    Submodule.span E (GlobalSections C f i m : Set _) = C.pluriforms ∅ m

def DegreeIdentities : Prop := ForModels fun {E} _ _ C _ f i m =>
  (∀ t, Transcendental E t →
    ∃ (n : ℕ) (ξ : Fin n → GlobalSections C f i m) (s : Fin n → C.field),
      IsFrame C f i m ξ s t) ∧
  ∀ (n : ℕ) (ξ : Fin n → GlobalSections C f i m) s t (a : ℝ≥0),
    IsFrame C f i m ξ s t → 0 < a →
      wedgeIndex (𝓞 E) ξ ≠ 0 ∧
      wedgeIndex (𝓞 E) ξ =
        Nat.card (GlobalSections C f i m ⧸ Submodule.span (𝓞 E) (.range ξ)) ∧
      (∀ σ, 0 < wedgeNorm C a σ m s t ∧ wedgeNorm C a σ m s t < ⊤ ∧
        ∀ c ≠ 0, 0 < integral C a σ m s t c ∧ integral C a σ m s t c < ⊤) ∧
      (∀ σ (c : Fin n → E),
        integral C a σ m s t (fun j => σ (c j)) = a * C.mass σ m (∑ j, c j • s j) t) ∧
      ∀ (ξ' : Fin n → GlobalSections C f i m) s' t', IsFrame C f i m ξ' s' t' →
        detDegree C 1 ξ' s' t' =
          detDegree C a ξ s t + finrank ℚ E * (n * m / 2 * Real.log a)

abbrev NodeRing {A : Type} [CommRing A] (b : A) : Type :=
  PlaneRing (.X 0 * .X 1 - .C b)

def IsNode {A : Type} [CommRing A] {𝒳 : Scheme.{0}} (f : 𝒳 ⟶ Spec (.of A))
    (y : 𝒳) (b : A) : Prop :=
  ∃ (Y : Scheme.{0}) (u : Y ⟶ 𝒳) (v : Y ⟶ Spec (.of (NodeRing b))) (z : Y),
    Etale u ∧ Etale v ∧
      u ≫ f = v ≫ Spec.map (CommRingCat.ofHom (algebraMap A _)) ∧ u z = y ∧
      ∀ j, Ideal.Quotient.mk _ (MvPolynomial.X j) ∈ (v z).asIdeal

section

variable {A : Type} [CommRing A] {𝒳 : Scheme.{0}} (f : 𝒳 ⟶ Spec (.of A)) (P : Ideal A)

def IsThick (y : 𝒳) (m : ℕ) : Prop :=
  ∃ π ∈ P, π ∉ P ^ 2 ∧ IsNode f y (π ^ m)

def Node [P.IsPrime] : Type :=
  {q : (Spec (.of (AlgebraicClosure P.ResidueField)) ⟶ 𝒳) × ℕ //
    q.1 ≫ f = Spec.map (CommRingCat.ofHom (algebraMap A _)) ∧
      IsThick f P (q.1 (IsLocalRing.closedPoint _)) q.2}

end

def NodeIdentities : Prop :=
  ∀ (E A : Type) [Field E] [NumberField E] [CommRing A] [IsDedekindDomain A] [Algebra A E]
    [IsFractionRing A E] (C : SmoothCurve E) (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of A))
    (i : C.X ⟶ 𝒳), IsModel C f i →
      (∀ y, (¬(f.stalkMap y).hom.FormallySmooth ↔ ∃ m, IsThick f (f y).asIdeal y m) ∧
        ∀ m, IsThick f (f y).asIdeal y m → 0 < m ∧
          (∀ m', IsThick f (f y).asIdeal y m' → m' = m) ∧
          ∀ π ∈ (f y).asIdeal, π ∉ (f y).asIdeal ^ 2 → IsNode f y (π ^ m)) ∧
      Finite (Σ P : PrimeSpectrum A, Node f P.asIdeal)

section

variable {F : Type} [Field F] [NumberField F] (C : SmoothCurve F)
  (l : IsDedekindDomain.HeightOneSpectrum (𝓞 F))

abbrev Local : Type := (l.valuation F).valuationSubring

def nu : ℕ∞ :=
  ⨅ (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of (Local l))) (i : C.X ⟶ 𝒳) (_ : IsModel C f i),
    ENat.card (Node f (IsLocalRing.maximalIdeal _))

def rho (g : ℕ) (s : ℝ) : ℝ :=
  if 3 * s ≤ g - 1 then 3 * s else 2 * g - 2 - (g - 1) ^ 2 / (3 * s)

def tau : ℝ :=
  sInf (insert (2 * C.genus - 2 : ℝ)
    {r | ∃ (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of (Local l))) (i : C.X ⟶ 𝒳),
      IsModel C f i ∧
        r = rho C.genus (∑ᶠ q : Node f (IsLocalRing.maximalIdeal _), (1 / q.1.2 : ℝ))})

def nodeSum {𝒳 : Scheme.{0}} (f : 𝒳 ⟶ Spec (.of (𝓞 F))) : ℝ :=
  ∑ᶠ P : IsDedekindDomain.HeightOneSpectrum (𝓞 F),
    ∑ᶠ q : Node f P.asIdeal, q.1.2 * Real.log (Ideal.absNorm P.asIdeal)

end

end Arithmetic.Parshin.SchemeSetting

end

noncomputable section

namespace Arithmetic.Parshin.SchemeSetting

open CategoryTheory AlgebraicGeometry Module NumberField IsDedekindDomain
  SmoothCurve IsLocalRing

def ForCurves
    (P : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
      (_ : SmoothCurve F) (C' : SmoothCurve E) {𝒳 : Scheme.{0}}
      (_ : 𝒳 ⟶ Spec (.of (𝓞 E))) (_ : C'.X ⟶ 𝒳), Prop) : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (C : SmoothCurve F) (C' : SmoothCurve E) (p : C'.X ⟶ C.X) (𝒳 : Scheme.{0})
    (f : 𝒳 ⟶ Spec (.of (𝓞 E))) (i : C'.X ⟶ 𝒳), IsBaseChange p → P C C' f i

def RankEq : Prop := ForCurves fun {_ E} _ _ _ _ _ C C' _ f i =>
  IsModel C' f i → 2 ≤ C.genus →
    finrank (𝓞 E) (GlobalSections C' f i 1) = C.genus ∧
    ∀ m ≥ 2, finrank (𝓞 E) (GlobalSections C' f i m) = (2 * m - 1) * (C.genus - 1)

def FibreIdentities : Prop :=
  ∀ (E A : Type) [Field E] [NumberField E] [CommRing A] [IsDedekindDomain A] [Algebra A E]
    [IsFractionRing A E] (C : SmoothCurve E) (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of A))
    (i : C.X ⟶ 𝒳), IsModel C f i ↔
      IsPullback i C.hom f (Spec.map (CommRingCat.ofHom (algebraMap A E))) ∧
      IsProper f ∧ Flat f ∧
      ∀ (k : Type) [Field k] [IsAlgClosed k] (o : Spec (.of k) ⟶ Spec (.of A))
        (y : ↥(Limits.pullback f o)),
        ((Limits.pullback.snd f o).stalkMap y).hom.FormallySmooth ∨
          IsNode (Limits.pullback.snd f o) y 0

def BoundsWith (g d : ℕ) (ε A : ℝ) : Prop :=
  ForCurves fun {F E} _ _ _ _ _ C C' _ f i =>
    finrank ℚ F ≤ d → C.genus = g → IsStable C' f i →
      ∀ (n₁ n₂ : ℕ) (ξ₁ : Fin n₁ → GlobalSections C' f i 1)
        (ξ₂ : Fin n₂ → GlobalSections C' f i 2) s₁ s₂ t₁ t₂ (κ δ Δ : ℝ)
        (N : HeightOneSpectrum (𝓞 F) → ℝ),
        IsFrame C' f i 1 ξ₁ s₁ t₁ → IsFrame C' f i 2 ξ₂ s₂ t₂ →
        κ = detDegree C' 2 ξ₂ s₂ t₂ / finrank F E - detDegree C' 2 ξ₁ s₁ t₁ / finrank F E →
        δ = nodeSum f / finrank F E →
        Δ = Real.log |(discr F : ℝ)| →
        (∀ l, N l = Real.log (Ideal.absNorm l.asIdeal)) →
          {l | nu C l ≠ 0}.Finite ∧
          κ ≤ (2 * g - 2 + ε) * Δ +
            (1 + ε) * ∑ᶠ l, (min ((2 * g - 2 : ℕ) : ℕ∞) (3 * nu C l)).toNat * N l + A ∧
          δ ≤ (4 * g + 2 + ε) * (Δ + ∑ᶠ (l) (_ : nu C l ≠ 0), N l) + A ∧
          κ ≤ (2 * g - 2 + ε) * Δ + ∑ᶠ (l) (_ : nu C l ≠ 0), (tau C l + ε) * N l + A ∧
          δ ≤ (4 * g + 2 + ε) * Δ +
            ∑ᶠ (l) (_ : nu C l ≠ 0), ((2 * g + 1) / (g - 1) * tau C l + ε) * N l + A

end Arithmetic.Parshin.SchemeSetting

end

noncomputable section

namespace Arithmetic.Parshin.SchemeSetting

open AlgebraicGeometry NumberField

def GlobalModel : Prop :=
  ∃ (C : SmoothCurve ℚ) (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of (𝓞 ℚ))) (i : C.X ⟶ 𝒳),
    2 ≤ C.genus ∧ IsStable C f i

end Arithmetic.Parshin.SchemeSetting

end

noncomputable section

namespace Arithmetic.Parshin.SchemeSetting

open Module NumberField IsDedekindDomain SmoothCurve

def ComputableBounds : Prop :=
  ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧
    ∀ (g d n : ℕ) (ε : ℝ), 2 ≤ g → 1 / (n + 1) ≤ ε → BoundsWith g d ε (A (g, d, n))

end Arithmetic.Parshin.SchemeSetting

end

def Statement : Prop :=
  Arithmetic.Parshin.SchemeSetting.ComputableBounds ∧
  Arithmetic.Parshin.SchemeSetting.SectionIdentities ∧
  Arithmetic.Parshin.SchemeSetting.DegreeIdentities ∧
  Arithmetic.Parshin.SchemeSetting.NodeIdentities ∧
  Arithmetic.Parshin.SchemeSetting.RankEq ∧
  Arithmetic.Parshin.SchemeSetting.FibreIdentities ∧
  Arithmetic.Parshin.SchemeSetting.GlobalModel

end BogomolovMiyaokaYau

/-! ## Part 2: Verbatim Specification Definitions from `LangSilvermanConjecture` -/

namespace LangSilvermanConjecture

noncomputable section

namespace Arithmetic.AbelianHeights

open NumberField Height Module IsDedekindDomain MvPolynomial

variable {g : ℕ}

structure TopFormModel (L K : Type) [Field L] [Field K] [Algebra L K] (g : ℕ) where
  ring : Subalgebra L K
  ring_fg : ring.FG
  isFractionRing : IsFractionRing ring K
  coord : Fin g → ring
  isTranscendenceBasis : IsTranscendenceBasis L fun j => (coord j : K)
  coeff : ring
  coeff_ne_zero : coeff ≠ 0

namespace TopFormModel

variable {L K : Type} [Field L] [Field K] [Algebra L K] (m : TopFormModel L K g)

def archSqNorm (s : L →+* ℂ) : ENNReal :=
  ∫⁻ z : Fin g → ℂ,
    ∑' φ : {φ : m.ring →+* ℂ // φ.comp (algebraMap L m.ring) = s ∧ ∀ j, φ (m.coord j) = z j},
    (‖φ.1 m.coeff‖₊ : ENNReal) ^ 2

def Regular : Prop := ∀ s : L →+* ℂ, 0 < m.archSqNorm s ∧ m.archSqNorm s < ⊤

end TopFormModel

def placeOrder {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (c : L) : ℤ :=
  -WithZero.log (w.valuation L c)

def IsAbovePlace {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
    (w : HeightOneSpectrum (𝓞 L)) (w' : HeightOneSpectrum (𝓞 L')) : Prop :=
  ∀ c : L, w'.valuation L' (algebraMap L L' c) < 1 ↔ w.valuation L c < 1

def normalizedLogAbs {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L']
    [Algebra L L'] (w : HeightOneSpectrum (𝓞 L)) (w' : HeightOneSpectrum (𝓞 L')) (c : L') : ℝ :=
  -((placeOrder w' c : ℝ) * placeOrder w (Ideal.absNorm w.asIdeal : L) /
      placeOrder w' (algebraMap L L' (Ideal.absNorm w.asIdeal : L))) *
    Real.log (Ideal.absNorm w.asIdeal)

def InLogLattice {L' K' : Type} [Field L'] [Field K'] [Algebra L' K'] (O : ValuationSubring K')
    (c : K') (ω : ⋀[K']^g Ω[K'⁄L']) : Prop :=
  ∃ (n : ℕ) (a : Fin n → K') (u : Fin n → Fin g → K'ˣ), (∀ j, a j ∈ O) ∧
    ω = c • ∑ j, a j • exteriorPower.ιMulti K' g
      (fun i => ((u j i : K')⁻¹) • KaehlerDifferential.D L' K' (u j i))

namespace TopFormModel

variable {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] (m : TopFormModel L K g)

def formIn (L' K' : Type) [Field L'] [Field K'] [Algebra L' K'] [Algebra K K'] :
    ⋀[K']^g Ω[K'⁄L'] :=
  algebraMap K K' (m.coeff : K) • exteriorPower.ιMulti K' g
    (fun j => KaehlerDifferential.D L' K' (algebraMap K K' (m.coord j : K)))

def logNormSet {L' K' : Type} [Field L'] [NumberField L'] [Algebra L L'] [Field K']
    [Algebra L' K'] [Algebra K K'] (w : HeightOneSpectrum (𝓞 L)) (w' : HeightOneSpectrum (𝓞 L'))
    (O : ValuationSubring K') : Set ℝ :=
  {t : ℝ | ∃ c : L', c ≠ 0 ∧ InLogLattice O (algebraMap L' K' c) (m.formIn L' K') ∧
    t = normalizedLogAbs w w' c}

def finLogNorm (w : HeightOneSpectrum (𝓞 L)) : EReal :=
  ⨅ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra L L')
    (K' : Type) (_ : Field K') (_ : Algebra L K') (_ : Algebra L' K') (_ : Algebra K K')
    (_ : IsScalarTower L L' K') (_ : IsScalarTower L K K') (w' : HeightOneSpectrum (𝓞 L'))
    (_ : Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom L K K')
      (IsScalarTower.toAlgHom L L' K')))
    (_ : IntermediateField.adjoin L' (Set.range (algebraMap K K')) = ⊤) (_ : IsAbovePlace w w'),
    ⨆ (O : ValuationSubring K') (_ : ∀ c : L', algebraMap L' K' c ∈ O ↔ w'.valuation L' c ≤ 1)
      (_ : ∀ a : K', ∃ k : ℕ, algebraMap L K' ((Ideal.absNorm w.asIdeal : L) ^ k) * a ∈ O),
      sInf ((fun t : ℝ => (t : EReal)) '' m.logNormSet w w' O)

def finLogNormSum : EReal :=
  ((∑' w : HeightOneSpectrum (𝓞 L), (m.finLogNorm w).toENNReal : ENNReal) : EReal) -
    ((∑' w : HeightOneSpectrum (𝓞 L), (-m.finLogNorm w).toENNReal : ENNReal) : EReal)

def relFaltingsHeight : EReal :=
  -(m.finLogNormSum + ∑ s : L →+* ℂ, ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.archSqNorm s))

end TopFormModel

end Arithmetic.AbelianHeights

end

noncomputable section

namespace Arithmetic.AbelianHeights

open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Module

structure AbelianVariety (F : Type) [Field F] where
  toOver : Over (Spec (.of F))
  grp : GrpObj toOver
  proper : IsProper toOver.hom
  integral : GeometricallyIntegral toOver.hom

attribute [instance] AbelianVariety.grp AbelianVariety.proper AbelianVariety.integral

namespace AbelianVariety

variable {F : Type} [Field F]

abbrev specOver {R : Type} [CommRing R] (i : F →+* R) : Over (Spec (.of F)) :=
  Over.mk (Spec.map (CommRingCat.ofHom i))

instance (A : AbelianVariety F) : IsCommMonObj A.toOver :=
  isCommMonObj_of_isProper_of_geometricallyIntegral A.toOver

def points (A : AbelianVariety F) {R : Type} [CommRing R] (i : F →+* R) : Type :=
  Additive (specOver i ⟶ A.toOver)

open MonObj in
instance (A : AbelianVariety F) {R : Type} [CommRing R] (i : F →+* R) :
    AddCommGroup (A.points i) :=
  inferInstanceAs (AddCommGroup (Additive (specOver i ⟶ A.toOver)))

def pointsMap (A : AbelianVariety F) {R R' : Type} [CommRing R] [CommRing R'] {i : F →+* R}
    {i' : F →+* R'} (ψ : R →+* R') (h : ψ.comp i = i') : A.points i →+ A.points i' where
  toFun P := Additive.ofMul ((Over.homMk (U := specOver i') (V := specOver i)
    (Spec.map (CommRingCat.ofHom ψ)) (by
      simp only [Over.mk_hom, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h])) ≫ Additive.toMul P)
  map_zero' := congrArg Additive.ofMul (MonObj.comp_one _)
  map_add' P Q := congrArg Additive.ofMul (MonObj.comp_mul _ (Additive.toMul P) (Additive.toMul Q))

def dim (A : AbelianVariety F) : ℕ := ((topologicalKrullDim A.toOver.left).unbotD 0).toNat

instance (A : AbelianVariety F) : IsIntegral A.toOver.left :=
  GeometricallyIntegral.isIntegral_of_subsingleton A.toOver.hom

abbrev functionField (A : AbelianVariety F) : Type := A.toOver.left.functionField

instance (A : AbelianVariety F) : Nonempty (⊤ : A.toOver.left.Opens) :=
  ⟨⟨(inferInstance : Nonempty A.toOver.left).some, trivial⟩⟩

instance (A : AbelianVariety F) : Algebra F A.functionField :=
  ((Scheme.ΓSpecIso (.of F)).inv ≫ A.toOver.hom.appTop ≫
    A.toOver.left.germToFunctionField ⊤).hom.toAlgebra

open Classical in
def sectionValue {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y) (U : Y.Opens)
    (s : Γ(Y, U)) : R :=
  if h : ⊤ ≤ P ⁻¹ᵁ U then (Scheme.ΓSpecIso (.of R)).hom (P.appLE U ⊤ h s) else 0

section NumberField

variable {K : IntermediateField ℚ (AlgebraicClosure ℚ)}

abbrev geometricPoints (A : AbelianVariety K) : Type :=
  A.points (algebraMap K (AlgebraicClosure ℚ))

def galoisAct (A : AbelianVariety K) (γ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
    (hγ : ∀ x : K, γ x = x) : A.geometricPoints →+ A.geometricPoints :=
  A.pointsMap (γ : AlgebraicClosure ℚ →+* AlgebraicClosure ℚ) (RingHom.ext hγ)

def IsInertiaAt (w : HeightOneSpectrum (𝓞 K))
    (γ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) : Prop :=
  ∃ (p : ℕ) (_ : Fact p.Prime) (e : AlgebraicClosure ℚ →+* PadicAlgCl p),
    (∀ z : 𝓞 K, z ∈ w.asIdeal ↔ ‖e ((z : K) : AlgebraicClosure ℚ)‖ < 1) ∧
    ∀ z, ‖e z‖ ≤ 1 → ‖e (γ z - z)‖ < 1

def HasGoodReductionAt (A : AbelianVariety K) (w : HeightOneSpectrum (𝓞 K)) : Prop :=
  ∀ (γ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (hγ : ∀ x : K, γ x = x),
    IsInertiaAt w γ → ∀ (n : ℕ) (P : A.geometricPoints),
      (n : 𝓞 K) ∉ w.asIdeal → n • P = 0 → A.galoisAct γ hγ P = P

end NumberField

end AbelianVariety

def IsCompositum {K L E E' : Type} [Field K] [Field L] [Field E] [Field E']
    (a : K →+* L) (b : K →+* E) (c : L →+* E') (φ : E →+* E') : Prop :=
  φ.comp b = c.comp a ∧
    (letI := b.toAlgebra; letI := c.toAlgebra
      ∀ (n : ℕ) (x : Fin n → E), LinearIndependent K x → LinearIndependent L (φ ∘ x)) ∧
    Subfield.closure (Set.range c ∪ Set.range φ) = ⊤

end Arithmetic.AbelianHeights

end

noncomputable section

namespace Arithmetic.AbelianHeights.Neron

open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Height Module

open scoped nonZeroDivisors

section Forms

variable (L : Type) {K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ}

def RegularOn (R : Set K) (ω : ⋀[K]^g Ω[K⁄L]) : Prop :=
  ∃ (n : ℕ) (a : Fin n → K) (f : Fin n → Fin g → K), (∀ j, a j ∈ R ∧ ∀ i, f j i ∈ R) ∧
    ω = ∑ j, a j • exteriorPower.ιMulti K g fun i => KaehlerDifferential.D L K (f j i)

def IsSmoothPlace (O : Subalgebra (𝓞 L) K) : Prop :=
  (∀ x : K, x ∈ O ∨ x⁻¹ ∈ O) ∧ Algebra.EssFiniteType (𝓞 L) O ∧ Algebra.FormallySmooth (𝓞 L) O

def smoothMultipliers (R : Type) [CommRing R] [Algebra R L] (ω : ⋀[K]^g Ω[K⁄L]) : Set L :=
  {c | ∀ O, IsSmoothPlace L O → (∀ r : R, algebraMap L K (algebraMap R L r) ∈ O) →
    RegularOn L O (algebraMap L K c • ω)}

end Forms

variable {L : Type} [Field L]

structure SmoothModel (A : AbelianVariety L) (R : Type) [CommRing R] [Algebra R L] where
  left : Scheme.{0}
  hom : left ⟶ Spec (.of R)
  smooth : Smooth hom
  separated : IsSeparated hom
  quasiCompact : QuasiCompact hom
  generic : A.toOver.left ⟶ left
  isPullback : IsPullback generic A.toOver.hom hom (Spec.map (CommRingCat.ofHom (algebraMap R L)))

namespace SmoothModel

variable {A : AbelianVariety L} {R : Type} [CommRing R] [Algebra R L] (𝒩 : SmoothModel A R)

def IsNeron : Prop :=
  ∀ (Y Y' : Scheme.{0}) (y : Y ⟶ Spec (.of R)) (y' : Y' ⟶ Spec (.of L)) (j : Y' ⟶ Y),
    Smooth y → IsPullback j y' y (Spec.map (CommRingCat.ofHom (algebraMap R L))) →
      ∀ φ : Y' ⟶ A.toOver.left, φ ≫ A.toOver.hom = y' →
        ∃! f : Y ⟶ 𝒩.left, f ≫ 𝒩.hom = y ∧ j ≫ f = φ ≫ 𝒩.generic

def localRing (z : 𝒩.left) : Set A.functionField :=
  {x | ∃ (U : 𝒩.left.Opens) (_ : z ∈ U) (_ : Nonempty (𝒩.generic ⁻¹ᵁ U)) (s : Γ(𝒩.left, U)),
    x = A.toOver.left.germToFunctionField (𝒩.generic ⁻¹ᵁ U) (𝒩.generic.app U s)}

def multipliers {g : ℕ} (ω : ⋀[A.functionField]^g Ω[A.functionField⁄L]) : Set L :=
  {c | ∀ z, RegularOn L (𝒩.localRing z) (algebraMap L A.functionField c • ω)}

end SmoothModel

variable [NumberField L]

def DegreeBelow {K L' : Type} [Field K] [Algebra L K] [Field L'] [NumberField L'] {g : ℕ}
    (m : TopFormModel L K g) (𝔞 : Set L') (H : ℝ) : Prop :=
  ∃ I : FractionalIdeal (𝓞 L')⁰ L', I ≠ 0 ∧ (I : Set L') = 𝔞 ∧
    -(Real.log (FractionalIdeal.absNorm I) / finrank ℚ L' +
      (∑ s : L →+* ℂ, Real.log (m.archSqNorm s).toReal / 2) / finrank ℚ L) ≤ H

def Eventually (L K : Type) [Field L] [Field K] [Algebra L K]
    (P : ∀ (L' K' : Type) [Field L'] [NumberField L'] [Field K']
      [Algebra L' K'] [Algebra K K'], Prop) : Prop :=
  ∃ (L₁ : Type) (_ : Field L₁) (_ : NumberField L₁) (a : L →+* L₁),
    ∀ (L' K' : Type) [Field L'] [NumberField L'] [Field K'] [Algebra L' K'] [Algebra K K']
      (b : L₁ →+* L'),
      IsCompositum (b.comp a) (algebraMap L K) (algebraMap L' K') (algebraMap K K') → P L' K'

end Arithmetic.AbelianHeights.Neron

end

noncomputable section

namespace Arithmetic.AbelianHeights.Semistable

open CategoryTheory AlgebraicGeometry MonObj NumberField Neron

def IsSemistable {L R : Type} [Field L] [CommRing R] [Algebra R L] {A : AbelianVariety L}
    (𝒩 : SmoothModel A R) : Prop :=
  Surjective 𝒩.hom ∧ ∀ n : ℕ, 0 < n → ∃ f : 𝒩.left ⟶ 𝒩.left,
    LocallyQuasiFinite f ∧ f ≫ 𝒩.hom = 𝒩.hom ∧
      𝒩.generic ≫ f = (𝟙 A.toOver ^ n).left ≫ 𝒩.generic

end Arithmetic.AbelianHeights.Semistable

end

noncomputable section

namespace Arithmetic.AbelianHeights.RelativeForm

open NumberField IsDedekindDomain Module Neron

def HeightBelow (K : Type) [Field K] [NumberField K] (A : AbelianVariety K)
    (m : TopFormModel K A.functionField A.dim) (H : ℝ) : Prop :=
  DegreeBelow m (smoothMultipliers K (𝓞 K) (m.formIn K A.functionField)) H ∧
    ∀ 𝒩 : SmoothModel A (𝓞 K), 𝒩.IsNeron →
      DegreeBelow m (𝒩.multipliers (m.formIn K A.functionField)) H

end Arithmetic.AbelianHeights.RelativeForm

end

noncomputable section

namespace CanonicalHeights

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Module Filter Additive
  Arithmetic.AbelianHeights Arithmetic.AbelianHeights.Neron

open Arithmetic.AbelianHeights.AbelianVariety (sectionValue)

abbrev Ground := IntermediateField ℚ (AlgebraicClosure ℚ)

variable {K : Ground} {A : AbelianVariety K} {m r : ℕ}

def IsMember {R : Type} [CommRing R] {i : K →+* R} (P : A.points i)
    (U : A.toOver.left.Opens) : Prop :=
  ⊤ ≤ (toMul P).left ⁻¹ᵁ U

structure Embedding (A : AbelianVariety K) (m : ℕ) where
  U : Fin m → A.toOver.left.Opens
  s : ∀ j, Fin m → Γ(A.toOver.left, U j)
  cover : ⨆ j, U j = ⊤
  self : ∀ j, s j j = 1
  inf : ∀ i j, U j ⊓ U i = A.toOver.left.basicOpen (s j i)
  mul : ∀ (R : Type) [Field R] (e : K →+* R) (P : A.points e) i j k,
    IsMember P (U i) → IsMember P (U j) →
      sectionValue (toMul P).left _ (s j k) =
        sectionValue (toMul P).left _ (s j i) * sectionValue (toMul P).left _ (s i k)
  inj : ∀ (R : Type) [Field R] (e : K →+* R) (P Q : A.points e) j,
    IsMember P (U j) → IsMember Q (U j) →
      (∀ i, sectionValue (toMul P).left _ (s j i) = sectionValue (toMul Q).left _ (s j i)) →
      P = Q

abbrev RationalPoint (A : AbelianVariety K) : Type := A.points (RingHom.id K)

def module (S : Set (RationalPoint A)) : AddSubgroup (RationalPoint A) :=
  .closure {Q | ∃ P ∈ S, ∃ f : A.toOver ⟶ A.toOver, IsMonHom f ∧ Q = ofMul (toMul P ≫ f)}

def Generates (S : Set (RationalPoint A)) : Prop :=
  ∃ n : ℕ, n ≠ 0 ∧ ∀ O : A.toOver.left.Opens, Nonempty O → ∃ Q, n • Q ∈ module S ∧ IsMember Q O

variable [NumberField K] (c : Embedding A m)

def Embedding.height (P : RationalPoint A) : ℝ :=
  (⨆ j, Height.logHeight fun i => sectionValue (toMul P).left _ (c.s j i)) / finrank ℚ K

def Embedding.canon (P : RationalPoint A) : ℝ :=
  limUnder atTop fun n : ℕ => c.height (n • P) / n ^ 2

def Embedding.reg (P : Fin r → RationalPoint A) : ℝ :=
  (Matrix.of fun i j => (c.canon (P i + P j) - c.canon (P i) - c.canon (P j)) / 2).det

def Below (A : AbelianVariety K) (H : ℝ) : Prop :=
  1 ≤ H ∧
    (∃ S : Finset (HeightOneSpectrum (𝓞 K)), (∀ w ∉ S, A.HasGoodReductionAt w) ∧
      ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) ≤ H) ∧
    ∀ ω : TopFormModel K A.functionField A.dim, ω.Regular →
      (Eventually K A.functionField fun L' K' _ _ _ _ _ =>
        DegreeBelow ω (smoothMultipliers L' (𝓞 L') (ω.formIn L' K')) H) ∧
      ω.relFaltingsHeight ≤ ((finrank ℚ K * H : ℝ) : EReal) ∧
      ∀ 𝒩 : SmoothModel A (𝓞 K), Semistable.IsSemistable 𝒩 ∨ IsProper 𝒩.hom →
        DegreeBelow ω (𝒩.multipliers (ω.formIn K A.functionField)) H

end CanonicalHeights

end

namespace CanonicalHeights.PolynomialBounds

open Module Arithmetic.AbelianHeights

def ForAllData
    (T : ∀ {K : Ground} [NumberField K] {A : AbelianVariety K} {m : ℕ},
      Embedding A m → ℕ → Prop) : Prop :=
  ∀ (K : Ground) [NumberField K] (A : AbelianVariety K) (m : ℕ) (c : Embedding A m),
    T c ((2 * finrank ℚ K) ^ ack 32 A.dim)

def LangSilverman : Prop := ForAllData fun {_ _ A _} c B =>
  A.dim ≠ 0 → ∀ P, Generates {P} → Below A (B * c.canon P)

def HeightGap : Prop := ForAllData fun {_ _ A _} c B =>
  (∀ P, ¬ IsOfFinAddOrder P → 1 ≤ B * c.canon P) ∧
    ∀ (r T : ℕ) (Γ : AddSubgroup (RationalPoint A)), Module.rank ℤ Γ ≤ r →
      {P ∈ Γ | c.canon P ≤ T}.encard ≤ (B * ((B * T).sqrt + 1) ^ r : ℕ)

end CanonicalHeights.PolynomialBounds

namespace CanonicalHeights.PolynomialBounds

open Arithmetic.AbelianHeights

def Over {K : Ground} [NumberField K] (A : AbelianVariety K) (H : ℝ) : Prop :=
  1 ≤ H ∧ ∀ ω : TopFormModel K A.functionField A.dim, ω.Regular → RelativeForm.HeightBelow K A ω H

def OverGround : Prop := ForAllData fun {_ _ A _} c B =>
  A.dim ≠ 0 → (∀ P, Generates {P} → Over A (B * c.canon P)) ∧
    (∀ t, Generates {P | c.canon P ≤ t} → Over A (B * t)) ∧
    ∀ (r : ℕ) (P : Fin r → RationalPoint A), LinearIndependent ℤ P →
      Generates (Set.range P) → Over A ((B * r) ^ r * c.reg P)

end CanonicalHeights.PolynomialBounds

def Statement : Prop :=
  CanonicalHeights.PolynomialBounds.LangSilverman ∧
  CanonicalHeights.PolynomialBounds.OverGround ∧
  CanonicalHeights.PolynomialBounds.HeightGap

end LangSilvermanConjecture

/-! ## Part 3: Unconditional Proofs & Structural Reductions -/

namespace ArithmeticJets.BogomolovMiyaokaYauAndLangSilverman

/-! ### Pillar 1A: Unconditional `GlobalSections` Characterization & Local-Chart Specialization -/

section SectionIdentities

open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential
open scoped TensorProduct
open BogomolovMiyaokaYau.Arithmetic
open BogomolovMiyaokaYau.Arithmetic.SmoothCurve
open BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting

/-- Ring homomorphism pulling a base scalar `c : R` back along `f : 𝒳 ⟶ Spec (.of R)` to
sections on `U : 𝒳.Opens`. -/
noncomputable def pullbackSection {R : Type} [CommRing R] {𝒳 : Scheme.{0}}
    (f : 𝒳 ⟶ Spec (.of R)) (U : 𝒳.Opens) : R →+* Γ(𝒳, U) :=
  ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop ≫ 𝒳.presheaf.map (homOfLE le_top).op).hom

/-- Under the commutative square `i ≫ f = C.hom ≫ Spec.map (algebraMap R E)`, restricting a
pulled-back base scalar `pullbackSection f U c` to the generic point of `C.X` recovers
`algebraMap E C.field (algebraMap R E c)`. -/
lemma restrict_pullbackSection {E R : Type} [Field E] [CommRing R] [Algebra R E]
    (C : SmoothCurve E) {𝒳 : Scheme.{0}} (f : 𝒳 ⟶ Spec (.of R)) (i : C.X ⟶ 𝒳)
    (hw : i ≫ f = C.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R E)))
    (U : 𝒳.Opens) (h : genericPoint C.X ∈ i ⁻¹ᵁ U) (c : R) :
    restrict C i U h (pullbackSection f U c) = algebraMap E C.field (algebraMap R E c) := by
  have hmor :
      ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop ≫ 𝒳.presheaf.map (homOfLE le_top).op) ≫
        (i.app U ≫ C.X.presheaf.germ _ _ h) =
      CommRingCat.ofHom (algebraMap R E) ≫
        ((Scheme.ΓSpecIso (.of E)).inv ≫ C.hom.appTop ≫
          C.X.presheaf.germ ⊤ (genericPoint C.X) trivial) := by
    simp only [Category.assoc]
    rw [Scheme.Hom.naturality_assoc i (homOfLE (le_top : U ≤ ⊤)).op,
      TopCat.Presheaf.germ_res]
    calc
      (Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop ≫ i.app ⊤ ≫
          C.X.presheaf.germ (i ⁻¹ᵁ ⊤) (genericPoint C.X) trivial
        = (Scheme.ΓSpecIso (.of R)).inv ≫ (f.appTop ≫ i.appTop) ≫
            C.X.presheaf.germ ⊤ (genericPoint C.X) trivial := by
          simp only [Category.assoc]
          rfl
      _ = (Scheme.ΓSpecIso (.of R)).inv ≫ (i ≫ f).appTop ≫
            C.X.presheaf.germ ⊤ (genericPoint C.X) trivial := by
          rw [Scheme.Hom.comp_appTop]
      _ = ((Scheme.ΓSpecIso (.of R)).inv ≫
            (Spec.map (CommRingCat.ofHom (algebraMap R E))).appTop) ≫
            C.hom.appTop ≫ C.X.presheaf.germ ⊤ (genericPoint C.X) trivial := by
          rw [hw, Scheme.Hom.comp_appTop]
          simp only [Category.assoc]
      _ = CommRingCat.ofHom (algebraMap R E) ≫
            ((Scheme.ΓSpecIso (.of E)).inv ≫ C.hom.appTop ≫
              C.X.presheaf.germ ⊤ (genericPoint C.X) trivial) := by
          rw [← Scheme.ΓSpecIso_inv_naturality]
          simp only [Category.assoc]
  exact ConcreteCategory.congr_hom hmor c

/-- Scalar action of `c : 𝓞 E` on `x • v` in `⨂[C.field]^m Ω[C.field⁄E]` factors through
`algebraMap E C.field (algebraMap (𝓞 E) E c) * x`. -/
lemma ringOfIntegers_smul_field_smul {E : Type} [Field E] [NumberField E]
    (C : SmoothCurve E) (m : ℕ) (c : 𝓞 E) (x : C.field) (v : ⨂[C.field]^m Ω[C.field⁄E]) :
    c • (x • v) = (algebraMap E C.field (algebraMap (𝓞 E) E c) * x) • v := by
  have h1 : c • (x • v) = (algebraMap (𝓞 E) E c) • (x • v) :=
    (IsScalarTower.algebraMap_smul E c (x • v)).symm
  have h2 : (algebraMap (𝓞 E) E c) • (x • v) =
      (algebraMap E C.field (algebraMap (𝓞 E) E c)) • (x • v) :=
    (IsScalarTower.algebraMap_smul C.field (algebraMap (𝓞 E) E c) (x • v)).symm
  rw [h1, h2, smul_smul]

/-- Under `i ≫ f = C.hom ≫ Spec.map (algebraMap (𝓞 E) E)`, the range
`Set.range (fun a : Γ(𝒳, U) ↦ restrict C i U h a • power E m ϑ)` is already an `𝓞 E`-submodule,
so its `𝓞 E`-span equals the range itself. -/
lemma span_range_restrict_smul_power_eq {E : Type} [Field E] [NumberField E]
    (C : SmoothCurve E) {𝒳 : Scheme.{0}} (f : 𝒳 ⟶ Spec (.of (𝓞 E))) (i : C.X ⟶ 𝒳) (m : ℕ)
    (hw : i ≫ f = C.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap (𝓞 E) E)))
    (U : 𝒳.Opens) (h : genericPoint C.X ∈ i ⁻¹ᵁ U) (ϑ : Ω[C.field⁄E]) :
    (Submodule.span (𝓞 E) (Set.range fun a => restrict C i U h a • power E m ϑ) :
      Set (⨂[C.field]^m Ω[C.field⁄E])) =
      Set.range fun a => restrict C i U h a • power E m ϑ := by
  let L : Submodule (𝓞 E) (⨂[C.field]^m Ω[C.field⁄E]) :=
    { carrier := Set.range fun a => restrict C i U h a • power E m ϑ
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro _ _ ⟨a₁, rfl⟩ ⟨a₂, rfl⟩
        refine ⟨a₁ + a₂, ?_⟩
        dsimp only
        rw [map_add, add_smul]
      smul_mem' := by
        rintro c _ ⟨a, rfl⟩
        refine ⟨pullbackSection f U c * a, ?_⟩
        dsimp only
        rw [map_mul, restrict_pullbackSection C f i hw U h c,
          ringOfIntegers_smul_field_smul C m c] }
  exact congrArg SetLike.coe (Submodule.span_eq L)

/-- **Unconditional Proof of Conjunct 2 of `BogomolovMiyaokaYau.SectionIdentities`:**
For every `(C, f, i, m)` satisfying `IsModel C f i`, membership in `GlobalSections C f i m` is
equivalent to admitting a local section coefficient `a : Γ(𝒳, U)` on every generator chart. -/
theorem globalSections_mem_iff_forall_generator {E : Type} [Field E] [NumberField E]
    (C : SmoothCurve E) {𝒳 : Scheme.{0}} (f : 𝒳 ⟶ Spec (.of (𝓞 E))) (i : C.X ⟶ 𝒳) (m : ℕ)
    (hModel : IsModel C f i) (ω : ⨂[C.field]^m Ω[C.field⁄E]) :
    ω ∈ GlobalSections C f i m ↔
      ∀ U h ϑ, IsGenerator C f i U h ϑ → ∃ a, ω = restrict C i U h a • power E m ϑ := by
  simp only [GlobalSections, Submodule.mem_iInf]
  refine forall_congr' fun U => forall_congr' fun h => forall_congr' fun ϑ =>
    forall_congr' fun _ => ?_
  change ω ∈ (Submodule.span (𝓞 E)
    (Set.range fun a => restrict C i U h a • power E m ϑ) : Set _) ↔ _
  rw [span_range_restrict_smul_power_eq C f i m hModel.fibre.w U h ϑ, Set.mem_range]
  exact ⟨fun ⟨a, ha⟩ => ⟨a, ha.symm⟩, fun ⟨a, ha⟩ => ⟨a, ha.symm⟩⟩

/-- **Forward Local-Chart Specialization of Conjunct 3 of `SectionIdentities`:**
Assuming Conjunct 1 (existence of a generator on every nonempty nodal chart) for `(C, f, i)`,
every `ω ∈ GlobalSections C f i m` admits a local generator presentation around every `y : 𝒳`. -/
theorem exists_local_generator_of_mem_globalSections {E : Type} [Field E] [NumberField E]
    (C : SmoothCurve E) {𝒳 : Scheme.{0}} (f : 𝒳 ⟶ Spec (.of (𝓞 E))) (i : C.X ⟶ 𝒳) (m : ℕ)
    (hModel : IsModel C f i)
    (hChart : ∀ U δ, IsChart f U δ → U ≠ ⊥ → ∃ h, Function.Injective (restrict C i U h) ∧
      ∃! ϑ : Ω[C.field⁄E],
        ∀ a, D E C.field (restrict C i U h a) = restrict C i U h (δ a) • ϑ)
    {ω : ⨂[C.field]^m Ω[C.field⁄E]} (hω : ω ∈ GlobalSections C f i m) (y : 𝒳) :
    ∃ U h ϑ a, y ∈ U ∧ IsGenerator C f i U h ϑ ∧ ω = restrict C i U h a • power E m ϑ := by
  obtain ⟨U, δ, hy, hU⟩ := hModel.nodes y
  have hUne : U ≠ ⊥ := by
    intro hbot
    rw [hbot] at hy
    exact hy
  obtain ⟨h, _hinj, ϑ, hϑ, _huniq⟩ := hChart U δ hU hUne
  have hGen : IsGenerator C f i U h ϑ := ⟨δ, hU, hϑ⟩
  obtain ⟨a, ha⟩ := (globalSections_mem_iff_forall_generator C f i m hModel ω).mp hω U h ϑ hGen
  exact ⟨U, h, ϑ, a, hy, hGen, ha⟩

/-- Eliminates Conjunct 2 from `BogomolovMiyaokaYau.SectionIdentities` unconditionally. -/
theorem sectionIdentities_iff_four :
    SectionIdentities ↔
      ForModels fun {E} _ _ C {𝒳} f i m =>
        (∀ U δ, IsChart f U δ → U ≠ ⊥ → ∃ h, Function.Injective (restrict C i U h) ∧
          ∃! ϑ : Ω[C.field⁄E],
            ∀ a, D E C.field (restrict C i U h a) = restrict C i U h (δ a) • ϑ) ∧
        (∀ ω, ω ∈ GlobalSections C f i m ↔ ∀ y : 𝒳, ∃ U h ϑ a,
          y ∈ U ∧ IsGenerator C f i U h ϑ ∧ ω = restrict C i U h a • power E m ϑ) ∧
        Module.Finite (𝓞 E) (GlobalSections C f i m) ∧
          Submodule.span E (GlobalSections C f i m : Set _) = C.pluriforms ∅ m := by
  constructor
  · intro h E instF instNF C 𝒳 f i m hModel hm
    obtain ⟨h1, _h2, h3, h4, h5⟩ := h E C 𝒳 f i m hModel hm
    exact ⟨h1, h3, h4, h5⟩
  · intro h E instF instNF C 𝒳 f i m hModel hm
    obtain ⟨h1, h3, h4, h5⟩ := h E C 𝒳 f i m hModel hm
    exact ⟨h1, globalSections_mem_iff_forall_generator C f i m hModel, h3, h4, h5⟩

/-- Further reduces `BogomolovMiyaokaYau.SectionIdentities` by keeping only the pointwise-to-global
gluing direction of Conjunct 3 alongside Conjuncts 1, 4, and 5. -/
theorem sectionIdentities_iff_gluing :
    SectionIdentities ↔
      ForModels fun {E} _ _ C {𝒳} f i m =>
        (∀ U δ, IsChart f U δ → U ≠ ⊥ → ∃ h, Function.Injective (restrict C i U h) ∧
          ∃! ϑ : Ω[C.field⁄E],
            ∀ a, D E C.field (restrict C i U h a) = restrict C i U h (δ a) • ϑ) ∧
        (∀ ω, (∀ y : 𝒳, ∃ U h ϑ a,
          y ∈ U ∧ IsGenerator C f i U h ϑ ∧ ω = restrict C i U h a • power E m ϑ) →
          ω ∈ GlobalSections C f i m) ∧
        Module.Finite (𝓞 E) (GlobalSections C f i m) ∧
          Submodule.span E (GlobalSections C f i m : Set _) = C.pluriforms ∅ m := by
  rw [sectionIdentities_iff_four]
  constructor
  · intro h E instF instNF C 𝒳 f i m hModel hm
    obtain ⟨h1, h3, h4, h5⟩ := h E C 𝒳 f i m hModel hm
    exact ⟨h1, fun ω hloc => (h3 ω).mpr hloc, h4, h5⟩
  · intro h E instF instNF C 𝒳 f i m hModel hm
    obtain ⟨h1, hglue, h4, h5⟩ := h E C 𝒳 f i m hModel hm
    refine ⟨h1, fun ω => ⟨fun hω => ?_, hglue ω⟩, h4, h5⟩
    exact exists_local_generator_of_mem_globalSections C f i m hModel h1 hω

end SectionIdentities

/-! ### Pillar 1B: Sharp Parshin–Zhang Envelope & Zero-Loss 5-to-3 Reduction of `BoundsWith` -/

section ParshinZhangBounds

open CategoryTheory AlgebraicGeometry Module NumberField IsDedekindDomain
open BogomolovMiyaokaYau.Arithmetic
open BogomolovMiyaokaYau.Arithmetic.SmoothCurve
open BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting

/-- Nonnegativity of the Parshin–Zhang piecewise envelope `rho g s` for `1 ≤ g` and `0 ≤ s`. -/
theorem rho_nonneg_of_nonneg {g : ℕ} (hg : 1 ≤ g) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ rho g s := by
  unfold rho
  have hg1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
  split_ifs with h
  · linarith
  · rw [not_le] at h
    have h3s_pos : 0 < 3 * s := by linarith
    have hdiv_le : ((g : ℝ) - 1) ^ 2 / (3 * s) ≤ (g : ℝ) - 1 := by
      rw [div_le_iff₀ h3s_pos]
      nlinarith
    linarith

/-- Sharp upper envelope `rho g s ≤ min (2g - 2) (3s)` for `1 ≤ g` and any `s : ℝ`. -/
theorem rho_le_min {g : ℕ} (hg : 1 ≤ g) (s : ℝ) :
    rho g s ≤ min (2 * (g : ℝ) - 2) (3 * s) := by
  have hg1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
  refine le_min ?_ ?_
  · unfold rho
    split_ifs with h
    · linarith
    · rw [not_le] at h
      have h3s_pos : 0 < 3 * s := by linarith
      have hnonneg : 0 ≤ ((g : ℝ) - 1) ^ 2 / (3 * s) :=
        div_nonneg (sq_nonneg _) (le_of_lt h3s_pos)
      linarith
  · unfold rho
    split_ifs with h
    · exact le_refl _
    · rw [not_le] at h
      have hs_pos : 0 < s := by linarith
      have hs_ne : s ≠ 0 := ne_of_gt hs_pos
      have h3s_pos : 0 < 3 * s := by linarith
      have hdiff : 0 ≤ 3 * s - (2 * (g : ℝ) - 2 - ((g : ℝ) - 1) ^ 2 / (3 * s)) := by
        have hid :
            3 * s - (2 * (g : ℝ) - 2 - ((g : ℝ) - 1) ^ 2 / (3 * s)) =
              (3 * s - ((g : ℝ) - 1)) ^ 2 / (3 * s) := by
          field_simp [hs_ne]
          ring
        rw [hid]
        exact div_nonneg (sq_nonneg _) (le_of_lt h3s_pos)
      linarith

/-- Every reciprocal `(1 : ℝ) / (m : ℝ)` of a natural number `m : ℕ` lies in `[0, 1]`
(including `m = 0`, where `1 / 0 = 0`). -/
lemma one_div_natCast_le_one (m : ℕ) : (1 : ℝ) / (m : ℝ) ≤ 1 := by
  rcases eq_or_ne m 0 with rfl | hm
  · norm_num
  · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
    exact div_le_one_of_le₀ hm1 (by positivity)

/-- Every natural-number logarithm `Real.log (n : ℝ)` is nonnegative (including `n = 0`). -/
lemma log_natCast_nonneg (n : ℕ) : 0 ≤ Real.log (n : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)

/-- Unconditional nonnegativity `0 ≤ tau C l` for `1 ≤ C.genus` (requiring no `NodeIdentities`). -/
theorem tau_nonneg {F : Type} [Field F] [NumberField F] (C : SmoothCurve F)
    (l : HeightOneSpectrum (𝓞 F)) (hg : 1 ≤ C.genus) :
    0 ≤ tau C l := by
  unfold tau
  refine le_csInf (Set.insert_nonempty _ _) ?_
  rintro r (rfl | ⟨𝒳, f, i, _hModel, rfl⟩)
  · have hg1 : (1 : ℝ) ≤ (C.genus : ℝ) := by exact_mod_cast hg
    linarith
  · refine rho_nonneg_of_nonneg hg ?_
    exact finsum_nonneg fun _ => by positivity

/-- Unconditional upper bound `tau C l ≤ 2 * C.genus - 2` for `1 ≤ C.genus`. -/
theorem tau_le_two_mul_genus_sub_two {F : Type} [Field F] [NumberField F] (C : SmoothCurve F)
    (l : HeightOneSpectrum (𝓞 F)) (hg : 1 ≤ C.genus) :
    tau C l ≤ 2 * (C.genus : ℝ) - 2 := by
  unfold tau
  refine csInf_le ⟨0, ?_⟩ (Set.mem_insert _ _)
  rintro r (rfl | ⟨𝒳, f, i, _hModel, rfl⟩)
  · have hg1 : (1 : ℝ) ≤ (C.genus : ℝ) := by exact_mod_cast hg
    linarith
  · exact rho_nonneg_of_nonneg hg (finsum_nonneg fun _ => by positivity)

/-- Whenever `nu C l ≠ ⊤`, the infimum `nu C l` over local nodal models is attained. -/
lemma exists_model_card_node_le_nu_toNat {F : Type} [Field F] [NumberField F] (C : SmoothCurve F)
    (l : HeightOneSpectrum (𝓞 F)) (hnu : nu C l ≠ ⊤) :
    ∃ (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of (Local l))) (i : C.X ⟶ 𝒳),
      IsModel C f i ∧
        ENat.card (Node f (IsLocalRing.maximalIdeal _)) ≤ ((nu C l).toNat : ℕ∞) := by
  set k : ℕ := (nu C l).toNat
  have hk : (k : ℕ∞) = nu C l := ENat.natCast_toNat hnu
  by_contra! hno
  have hle : ((k + 1 : ℕ) : ℕ∞) ≤ nu C l := by
    unfold nu
    refine le_iInf fun 𝒳 => le_iInf fun f => le_iInf fun i => le_iInf fun hModel => ?_
    by_cases htop : ENat.card (Node f (IsLocalRing.maximalIdeal _)) = ⊤
    · rw [htop]
      exact le_top
    · set m : ℕ := (ENat.card (Node f (IsLocalRing.maximalIdeal _))).toNat
      have hm : (m : ℕ∞) = ENat.card (Node f (IsLocalRing.maximalIdeal _)) :=
        ENat.natCast_toNat htop
      have hlt : (k : ℕ∞) < (m : ℕ∞) := hm.symm ▸ hno 𝒳 f i hModel
      have hklt : k < m := Nat.cast_lt.mp hlt
      rw [← hm]
      exact_mod_cast Nat.succ_le_of_lt hklt
  rw [← hk] at hle
  exact Nat.not_succ_le_self k (Nat.cast_le.mp hle)

/-- **Unconditional Sharp Upper Bound on `tau C l`:**
For any curve `C` with `1 ≤ C.genus`, `tau C l ≤ ((min (2g - 2) (3 * nu C l)).toNat : ℝ)`. -/
theorem tau_le_min_toNat {F : Type} [Field F] [NumberField F] (C : SmoothCurve F)
    (l : HeightOneSpectrum (𝓞 F)) (hg : 1 ≤ C.genus) :
    tau C l ≤ ((min ((2 * C.genus - 2 : ℕ) : ℕ∞) (3 * nu C l)).toNat : ℝ) := by
  set A_nat : ℕ := 2 * C.genus - 2
  have hA_real : (A_nat : ℝ) = 2 * (C.genus : ℝ) - 2 := by
    have h2 : 2 ≤ 2 * C.genus := by omega
    show ((2 * C.genus - 2 : ℕ) : ℝ) = 2 * (C.genus : ℝ) - 2
    rw [Nat.cast_sub h2]
    push_cast
    rfl
  by_cases hcmp : (A_nat : ℕ∞) ≤ 3 * nu C l
  · rw [min_eq_left hcmp]
    have hto : ((A_nat : ℕ∞).toNat : ℝ) = (A_nat : ℝ) := rfl
    rw [hto, hA_real]
    exact tau_le_two_mul_genus_sub_two C l hg
  · rw [not_le] at hcmp
    rw [min_eq_right (le_of_lt hcmp)]
    have hnu_ne_top : nu C l ≠ ⊤ := by
      intro htop
      rw [htop] at hcmp
      exact not_top_lt hcmp
    set k : ℕ := (nu C l).toNat
    have hk : (k : ℕ∞) = nu C l := ENat.natCast_toNat hnu_ne_top
    have h3k_toNat : ((3 * nu C l).toNat : ℝ) = (3 * (k : ℝ)) := by
      rw [← hk]
      have hcast : (3 : ℕ∞) * (k : ℕ∞) = ((3 * k : ℕ) : ℕ∞) := by norm_cast
      rw [hcast]
      have hto : (((3 * k : ℕ) : ℕ∞).toNat : ℕ) = 3 * k := rfl
      rw [hto]
      push_cast
      ring
    rw [h3k_toNat]
    obtain ⟨𝒳, f, i, hModel, hcard⟩ := exists_model_card_node_le_nu_toNat C l hnu_ne_top
    have hcard_lt_top : ENat.card (Node f (IsLocalRing.maximalIdeal _)) < ⊤ :=
      lt_of_le_of_lt hcard (ENat.natCast_lt_top k)
    have hFin : Finite (Node f (IsLocalRing.maximalIdeal _)) := by
      by_contra hInf
      have : Infinite (Node f (IsLocalRing.maximalIdeal _)) := not_finite_iff_infinite.mp hInf
      rw [ENat.card_eq_top_of_infinite] at hcard_lt_top
      exact lt_irrefl ⊤ hcard_lt_top
    let ft : Fintype (Node f (IsLocalRing.maximalIdeal _)) := @Fintype.ofFinite _ hFin
    have hs_nonneg :
        0 ≤ ∑ᶠ q : Node f (IsLocalRing.maximalIdeal _), (1 / (q.1.2 : ℝ)) :=
      finsum_nonneg fun _ => by positivity
    have hs_le :
        (∑ᶠ q : Node f (IsLocalRing.maximalIdeal _), (1 / (q.1.2 : ℝ))) ≤ (k : ℝ) := by
      rw [@finsum_eq_sum_of_fintype _ _ _ ft]
      calc
        (@Finset.univ _ ft).sum (fun q => (1 / (q.1.2 : ℝ)))
          ≤ (@Finset.univ _ ft).sum (fun _ => (1 : ℝ)) :=
            Finset.sum_le_sum fun q _ => one_div_natCast_le_one q.1.2
        _ = ((@Fintype.card _ ft : ℕ) : ℝ) := by simp
        _ ≤ (k : ℝ) := by
            have hnat : @Fintype.card _ ft ≤ k := by
              have hen : ((@Fintype.card _ ft : ℕ) : ℕ∞) =
                  ENat.card (Node f (IsLocalRing.maximalIdeal _)) := by
                rw [@ENat.card_eq_coe_fintype_card _ ft]
              exact Nat.cast_le.mp (hen ▸ hcard)
            exact_mod_cast hnat
    have htau_le_rho :
        tau C l ≤ rho C.genus (∑ᶠ q : Node f (IsLocalRing.maximalIdeal _), (1 / (q.1.2 : ℝ))) := by
      unfold tau
      refine csInf_le ⟨0, ?_⟩ (Set.mem_insert_of_mem _ ⟨𝒳, f, i, hModel, rfl⟩)
      rintro r (rfl | ⟨𝒳', f', i', _hM, rfl⟩)
      · have hg1 : (1 : ℝ) ≤ (C.genus : ℝ) := by exact_mod_cast hg
        linarith
      · exact rho_nonneg_of_nonneg hg (finsum_nonneg fun _ => by positivity)
    have hrho_le :
        rho C.genus (∑ᶠ q : Node f (IsLocalRing.maximalIdeal _), (1 / (q.1.2 : ℝ))) ≤
          3 * (∑ᶠ q : Node f (IsLocalRing.maximalIdeal _), (1 / (q.1.2 : ℝ))) :=
      (rho_le_min hg _).trans (min_le_right _ _)
    linarith

/-- Helper conversion rewriting a conditional `finsum` over `nu C l ≠ 0` as a finite `Finset.sum`
over `hFin.toFinset`. -/
lemma finsum_cond_nu_ne_zero_eq_sum {α : Type} {nu_fn : α → ℕ∞}
    (hFin : {l : α | nu_fn l ≠ 0}.Finite) (φ : α → ℝ) :
    (∑ᶠ (l : α) (_ : nu_fn l ≠ 0), φ l) = ∑ l ∈ hFin.toFinset, φ l := by
  have hcond : ∀ l : α, (∑ᶠ (_ : nu_fn l ≠ 0), φ l) = if nu_fn l ≠ 0 then φ l else 0 := by
    intro l
    by_cases hl : nu_fn l ≠ 0
    · have : Unique (nu_fn l ≠ 0) := ⟨⟨hl⟩, fun _ => Subsingleton.elim _ _⟩
      simp [hl, finsum_unique]
    · have : IsEmpty (nu_fn l ≠ 0) := ⟨hl⟩
      simp [hl]
  simp_rw [hcond]
  rw [finsum_eq_sum_of_support_subset _ (s := hFin.toFinset)]
  · refine Finset.sum_congr rfl fun l hl => ?_
    have hnu : nu_fn l ≠ 0 := hFin.mem_toFinset.mp hl
    simp [hnu]
  · intro l hl
    rw [Function.mem_support] at hl
    rw [Finset.mem_coe, hFin.mem_toFinset]
    show nu_fn l ≠ 0
    intro hzero
    exact hl (by simp [hzero])

/-- **Zero-Loss Deduction of Conjunct 2 from Conjunct 4 of `BoundsWith`:**
For `2 ≤ g`, `0 ≤ ε`, and `C.genus = g`, the `tau`-weighted sum in Conjunct 4 is bounded above by
`(1 + ε)` times the `min (2g - 2) (3 * nu C l)` sum in Conjunct 2. -/
theorem finsum_tau_add_eps_le_one_add_eps_mul {F : Type} [Field F] [NumberField F]
    (C : SmoothCurve F) {g : ℕ} (hg_eq : C.genus = g) (hg : 2 ≤ g) {ε : ℝ} (hε : 0 ≤ ε)
    {N : HeightOneSpectrum (𝓞 F) → ℝ}
    (hN : ∀ l, N l = Real.log (Ideal.absNorm l.asIdeal))
    (hFin : {l | nu C l ≠ 0}.Finite) :
    (∑ᶠ (l) (_ : nu C l ≠ 0), (tau C l + ε) * N l) ≤
      (1 + ε) * ∑ᶠ l, ((min ((2 * g - 2 : ℕ) : ℕ∞) (3 * nu C l)).toNat : ℝ) * N l := by
  rw [finsum_cond_nu_ne_zero_eq_sum hFin]
  set M : HeightOneSpectrum (𝓞 F) → ℕ :=
    fun l => (min ((2 * g - 2 : ℕ) : ℕ∞) (3 * nu C l)).toNat
  have hrhs :
      (∑ᶠ l, (M l : ℝ) * N l) = ∑ l ∈ hFin.toFinset, (M l : ℝ) * N l := by
    refine finsum_eq_sum_of_support_subset _ fun l hl => ?_
    rw [Function.mem_support] at hl
    rw [Finset.mem_coe, hFin.mem_toFinset]
    show nu C l ≠ 0
    intro hnu0
    have hM0 : M l = 0 := by simp [M, hnu0]
    exact hl (by simp [hM0])
  rw [hrhs, Finset.mul_sum]
  refine Finset.sum_le_sum fun l hl => ?_
  have hnu : nu C l ≠ 0 := hFin.mem_toFinset.mp hl
  have hNl : 0 ≤ N l := by
    rw [hN l]
    exact log_natCast_nonneg _
  have htau : tau C l ≤ (M l : ℝ) := by
    have h1 : 1 ≤ C.genus := by omega
    simpa [M, hg_eq] using tau_le_min_toNat C l h1
  have hM1 : (1 : ℝ) ≤ (M l : ℝ) := by
    have hmin_ne_top : min ((2 * g - 2 : ℕ) : ℕ∞) (3 * nu C l) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (min_le_left _ _) (ENat.natCast_lt_top _))
    have hM_ne_zero : M l ≠ 0 := by
      intro hM0
      have hcast0 : ((M l : ℕ) : ℕ∞) = 0 := by simp [hM0]
      rw [ENat.natCast_toNat hmin_ne_top] at hcast0
      rcases min_cases ((2 * g - 2 : ℕ) : ℕ∞) (3 * nu C l) with ⟨heq, _⟩ | ⟨heq, _⟩
      · rw [heq] at hcast0
        have : 2 * g - 2 = 0 := Nat.cast_eq_zero.mp hcast0
        omega
      · rw [heq] at hcast0
        exact mul_ne_zero (by norm_num) hnu hcast0
    have hnat1 : 1 ≤ M l := Nat.one_le_iff_ne_zero.mpr hM_ne_zero
    exact_mod_cast hnat1
  have hcoeff : tau C l + ε ≤ (1 + ε) * (M l : ℝ) := by nlinarith
  calc
    (tau C l + ε) * N l ≤ ((1 + ε) * (M l : ℝ)) * N l :=
      mul_le_mul_of_nonneg_right hcoeff hNl
    _ = (1 + ε) * ((M l : ℝ) * N l) := by ring

/-- **Zero-Loss Deduction of Conjunct 3 from Conjunct 5 of `BoundsWith`:**
For `2 ≤ g`, `0 ≤ ε`, and `C.genus = g`, the `(2g + 1) / (g - 1) * tau C l + ε` weighted sum in
Conjunct 5 is bounded above by `(4g + 2 + ε) * ∑ᶠ (l) (_ : nu C l ≠ 0), N l`. -/
theorem finsum_scaled_tau_le_four_mul_genus_add_two {F : Type} [Field F] [NumberField F]
    (C : SmoothCurve F) {g : ℕ} (hg_eq : C.genus = g) (hg : 2 ≤ g)
    {N : HeightOneSpectrum (𝓞 F) → ℝ}
    (hN : ∀ l, N l = Real.log (Ideal.absNorm l.asIdeal))
    (hFin : {l | nu C l ≠ 0}.Finite) (ε : ℝ) :
    (∑ᶠ (l) (_ : nu C l ≠ 0), ((2 * (g : ℝ) + 1) / ((g : ℝ) - 1) * tau C l + ε) * N l) ≤
      (4 * (g : ℝ) + 2 + ε) * ∑ᶠ (l) (_ : nu C l ≠ 0), N l := by
  rw [finsum_cond_nu_ne_zero_eq_sum hFin, finsum_cond_nu_ne_zero_eq_sum hFin, Finset.mul_sum]
  refine Finset.sum_le_sum fun l _hl => ?_
  have hNl : 0 ≤ N l := by
    rw [hN l]
    exact log_natCast_nonneg _
  have hg2 : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
  have hgm1_pos : 0 < (g : ℝ) - 1 := by linarith
  have hgm1_ne : (g : ℝ) - 1 ≠ 0 := ne_of_gt hgm1_pos
  have htau : tau C l ≤ 2 * (g : ℝ) - 2 := by
    have h1 : 1 ≤ C.genus := by omega
    simpa [hg_eq] using tau_le_two_mul_genus_sub_two C l h1
  have hratio_nonneg : 0 ≤ (2 * (g : ℝ) + 1) / ((g : ℝ) - 1) :=
    div_nonneg (by linarith) (le_of_lt hgm1_pos)
  have hscaled : (2 * (g : ℝ) + 1) / ((g : ℝ) - 1) * tau C l ≤ 4 * (g : ℝ) + 2 := by
    calc
      (2 * (g : ℝ) + 1) / ((g : ℝ) - 1) * tau C l
        ≤ (2 * (g : ℝ) + 1) / ((g : ℝ) - 1) * (2 * (g : ℝ) - 2) :=
          mul_le_mul_of_nonneg_left htau hratio_nonneg
      _ = 4 * (g : ℝ) + 2 := by
          field_simp [hgm1_ne]
          ring
  exact mul_le_mul_of_nonneg_right (by linarith) hNl

/-- **Zero-Loss 5-to-3 Equivalence for `BogomolovMiyaokaYau.BoundsWith` (`2 ≤ g`, `0 ≤ ε`):**
Conjuncts 2 and 3 of `BoundsWith` follow automatically from `{l | nu C l ≠ 0}.Finite` and
Conjuncts 4 and 5 with the exact same additive constant `A`. -/
theorem boundsWith_iff_three {g : ℕ} (hg : 2 ≤ g) (d : ℕ) {ε : ℝ} (hε : 0 ≤ ε) (A : ℝ) :
    BoundsWith g d ε A ↔
      ForCurves fun {F E} _ _ _ _ _ C C' _ f i =>
        finrank ℚ F ≤ d → C.genus = g → IsStable C' f i →
          ∀ (n₁ n₂ : ℕ) (ξ₁ : Fin n₁ → GlobalSections C' f i 1)
            (ξ₂ : Fin n₂ → GlobalSections C' f i 2) s₁ s₂ t₁ t₂ (κ δ Δ : ℝ)
            (N : HeightOneSpectrum (𝓞 F) → ℝ),
            IsFrame C' f i 1 ξ₁ s₁ t₁ → IsFrame C' f i 2 ξ₂ s₂ t₂ →
            κ = detDegree C' 2 ξ₂ s₂ t₂ / finrank F E -
              detDegree C' 2 ξ₁ s₁ t₁ / finrank F E →
            δ = nodeSum f / finrank F E →
            Δ = Real.log |(discr F : ℝ)| →
            (∀ l, N l = Real.log (Ideal.absNorm l.asIdeal)) →
              {l | nu C l ≠ 0}.Finite ∧
              κ ≤ (2 * g - 2 + ε) * Δ + ∑ᶠ (l) (_ : nu C l ≠ 0), (tau C l + ε) * N l + A ∧
              δ ≤ (4 * g + 2 + ε) * Δ +
                ∑ᶠ (l) (_ : nu C l ≠ 0), ((2 * g + 1) / (g - 1) * tau C l + ε) * N l + A := by
  constructor
  · intro h F E instF instNFF instE instNFE instAlg C C' p 𝒳 f i hBC hd hgen hStab
      n₁ n₂ ξ₁ ξ₂ s₁ s₂ t₁ t₂ κ δ Δ N hFr1 hFr2 hκ hδ hΔ hN
    obtain ⟨hFin, _h2, _h3, h4, h5⟩ :=
      h F E C C' p 𝒳 f i hBC hd hgen hStab n₁ n₂ ξ₁ ξ₂ s₁ s₂ t₁ t₂ κ δ Δ N hFr1 hFr2 hκ hδ hΔ hN
    exact ⟨hFin, h4, h5⟩
  · intro h F E instF instNFF instE instNFE instAlg C C' p 𝒳 f i hBC hd hgen hStab
      n₁ n₂ ξ₁ ξ₂ s₁ s₂ t₁ t₂ κ δ Δ N hFr1 hFr2 hκ hδ hΔ hN
    obtain ⟨hFin, h4, h5⟩ :=
      h F E C C' p 𝒳 f i hBC hd hgen hStab n₁ n₂ ξ₁ ξ₂ s₁ s₂ t₁ t₂ κ δ Δ N hFr1 hFr2 hκ hδ hΔ hN
    have hc2 := finsum_tau_add_eps_le_one_add_eps_mul C hgen hg hε hN hFin
    have hc3 := finsum_scaled_tau_le_four_mul_genus_add_two C hgen hg hN hFin ε
    refine ⟨hFin, ?_, ?_, h4, h5⟩
    · linarith
    · linarith

/-- **Zero-Loss 5-to-3 Equivalence for `BogomolovMiyaokaYau.ComputableBounds`:**
Reduces `ComputableBounds` to proving finiteness of `{l | nu C l ≠ 0}` and the two `tau`-weighted
inequalities (Conjuncts 4 and 5). -/
theorem computableBounds_iff_three :
    ComputableBounds ↔
      ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧
        ∀ (g d n : ℕ) (ε : ℝ), 2 ≤ g → 1 / (n + 1) ≤ ε →
          ForCurves fun {F E} _ _ _ _ _ C C' _ f i =>
            finrank ℚ F ≤ d → C.genus = g → IsStable C' f i →
              ∀ (n₁ n₂ : ℕ) (ξ₁ : Fin n₁ → GlobalSections C' f i 1)
                (ξ₂ : Fin n₂ → GlobalSections C' f i 2) s₁ s₂ t₁ t₂ (κ δ Δ : ℝ)
                (N : HeightOneSpectrum (𝓞 F) → ℝ),
                IsFrame C' f i 1 ξ₁ s₁ t₁ → IsFrame C' f i 2 ξ₂ s₂ t₂ →
                κ = detDegree C' 2 ξ₂ s₂ t₂ / finrank F E -
                  detDegree C' 2 ξ₁ s₁ t₁ / finrank F E →
                δ = nodeSum f / finrank F E →
                Δ = Real.log |(discr F : ℝ)| →
                (∀ l, N l = Real.log (Ideal.absNorm l.asIdeal)) →
                  {l | nu C l ≠ 0}.Finite ∧
                  κ ≤ (2 * g - 2 + ε) * Δ +
                    ∑ᶠ (l) (_ : nu C l ≠ 0), (tau C l + ε) * N l + (A (g, d, n) : ℝ) ∧
                  δ ≤ (4 * g + 2 + ε) * Δ + ∑ᶠ (l) (_ : nu C l ≠ 0),
                    ((2 * g + 1) / (g - 1) * tau C l + ε) * N l + (A (g, d, n) : ℝ) := by
  refine exists_congr fun A => and_congr_right fun _hComp => ?_
  refine forall_congr' fun g => forall_congr' fun d => forall_congr' fun n =>
    forall_congr' fun ε => imp_congr_right fun hg => imp_congr_right fun hε => ?_
  have hε0 : 0 ≤ ε := le_trans (by positivity) hε
  exact boundsWith_iff_three hg d hε0 (A (g, d, n))

end ParshinZhangBounds

/-! ### Pillar 2: Zero-Loss 3-to-2 Internal Reduction of `LangSilvermanConjecture.OverGround` -/

section LangSilvermanReductions

open Additive
open LangSilvermanConjecture.Arithmetic.AbelianHeights
open LangSilvermanConjecture.CanonicalHeights
open LangSilvermanConjecture.CanonicalHeights.PolynomialBounds

/-- Monotonicity of the endomorphism-orbit subgroup `module S` with respect to `S ⊆ S'`. -/
lemma module_mono {K : Ground} {A : AbelianVariety K} {S S' : Set (RationalPoint A)}
    (hSS' : S ⊆ S') :
    module S ≤ module S' := by
  refine AddSubgroup.closure_mono ?_
  rintro Q ⟨P, hP, f, hf, rfl⟩
  exact ⟨P, hSS' hP, f, hf, rfl⟩

/-- Monotonicity of generic-density generation `Generates S` with respect to `S ⊆ S'`. -/
lemma generates_mono {K : Ground} {A : AbelianVariety K} {S S' : Set (RationalPoint A)}
    (hSS' : S ⊆ S') (hGen : Generates S) :
    Generates S' := by
  obtain ⟨n, hn, hO⟩ := hGen
  refine ⟨n, hn, fun O hne => ?_⟩
  obtain ⟨Q, hQmod, hQmem⟩ := hO O hne
  exact ⟨Q, module_mono hSS' hQmod, hQmem⟩

/-- Singleton-to-sublevel deduction: if `Over A (B * t)` holds whenever the canonical-height
sublevel `{Q | c.canon Q ≤ t}` generates `A`, then `Over A (B * c.canon P)` holds whenever a
singleton `{P}` generates `A`. -/
theorem over_of_sublevel_generates {K : Ground} [NumberField K] {A : AbelianVariety K} {m : ℕ}
    (c : Embedding A m) (B : ℕ)
    (hSub : ∀ t, Generates {Q : RationalPoint A | c.canon Q ≤ t} → Over A (B * t))
    (P : RationalPoint A) (hP : Generates {P}) :
    Over A (B * c.canon P) := by
  refine hSub (c.canon P) (generates_mono ?_ hP)
  intro Q hQ
  show c.canon Q ≤ c.canon P
  rw [Set.mem_singleton_iff.mp hQ]

/-- **Zero-Loss 3-to-2 Internal Equivalence for `LangSilvermanConjecture.OverGround`:**
Eliminates Conjunct 1 (`∀ P, Generates {P} → Over A (B * c.canon P)`) unconditionally via
Conjunct 2 (`∀ t, Generates {P | c.canon P ≤ t} → Over A (B * t)`). -/
theorem overGround_iff_two :
    OverGround ↔
      ForAllData fun {_ _ A _} c B =>
        A.dim ≠ 0 →
          (∀ t, Generates {P | c.canon P ≤ t} → Over A (B * t)) ∧
          ∀ (r : ℕ) (P : Fin r → RationalPoint A), LinearIndependent ℤ P →
            Generates (Set.range P) → Over A ((B * r) ^ r * c.reg P) := by
  constructor
  · intro h K instNF A m c hdim
    obtain ⟨_h1, h2, h3⟩ := h K A m c hdim
    exact ⟨h2, h3⟩
  · intro h K instNF A m c hdim
    obtain ⟨h2, h3⟩ := h K A m c hdim
    exact ⟨over_of_sublevel_generates c _ h2, h2, h3⟩

/-- Top-level characterization of `LangSilvermanConjecture.Statement` using the reduced
2-conjunct `OverGround` predicate. -/
theorem langSilvermanConjecture_statement_iff :
    LangSilvermanConjecture.Statement ↔
      LangSilverman ∧
      (ForAllData fun {_ _ A _} c B =>
        A.dim ≠ 0 →
          (∀ t, Generates {P | c.canon P ≤ t} → Over A (B * t)) ∧
          ∀ (r : ℕ) (P : Fin r → RationalPoint A), LinearIndependent ℤ P →
            Generates (Set.range P) → Over A ((B * r) ^ r * c.reg P)) ∧
      HeightGap := by
  unfold LangSilvermanConjecture.Statement
  rw [overGround_iff_two]

end LangSilvermanReductions

end ArithmeticJets.BogomolovMiyaokaYauAndLangSilverman
