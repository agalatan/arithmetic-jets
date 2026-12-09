module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Computability.Ackermann
public import Mathlib.FieldTheory.FinTrdeg
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.RingTheory.Kaehler.Polynomial
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Unconditional Proof of `BombieriLangHypersurface.SizedDataExist` and Cross-Archive Deductions

This module preserves the verbatim specification definitions of `BombieriLangHypersurface` and
`BombieriLangConjecture`, proves unconditionally the third top-level conjunct
`BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.SizedDataExist` of
`BombieriLangHypersurface.Statement`, and establishes the cross-archive deductions from
`BombieriLangHypersurface` (`DivisorialModels.OneHypersurface` / `WithForms`,
`ProjectiveHeights.OneHypersurfaceOver`, `ProjectiveHeights.GeneralOver`, and `FromEquations`)
to `BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.BombieriLang`,
`BombieriLangWith`, and `BombieriLangBound`:

1. **Coordinate ratio generation & transcendence-basis extraction:** For any projective variety
   `V : ProjVariety k` over a number field `k` and any relevant coordinate `X b ∉ V.ideal`, the
   affine ratios `u i = V.coord i / V.coord b` generate `V.functionField` over `k`. Whenever
   `HasTrdeg k V.functionField n`, extracting a transcendence basis inside `Set.range u` produces
   `T : Fin n → Fin (V.M + 1)` so that `t l = w (some (T l))` satisfies `IsTranscendenceBasis k t`
   and `AlgebraicIndependent ℚ t` (`algebraicIndependent_rat_iff_base`).
2. **One-dimensionality of `PluriForm k V.functionField n m`:** In characteristic zero,
   `IsTranscendenceBasis k t` induces a `K`-basis `l ↦ D k K (t l)` of `Ω[K⁄k]`, so `⋀[K]^n Ω[K⁄k]`
   is spanned by `wedgeD k n t` and `PluriForm k K n m` is spanned by
   `PiTensorProduct.tprod K (fun _ ↦ wedgeD k n t)`, expressing any general-type pluricanonical
   family `ω₀` in the normalized form `BigDivisorial k m t f`.
3. **Uniform polynomial size bounds (`AlgOfSize` & `QuotOfSize`):** Clearing rational denominators
   across a polynomial relation over `ℚ[t]` yields `AlgOfSize g t (w o)` for each `o`, while
   subfield closure of `ℤ[w]`-quotients alongside `IntermediateField.adjoin ℚ {θ} = ⊤` yields
   `QuotOfSize g w (f i)` for each `i`, completing `sizedDataExist` for all `g ≥ g₀`.
4. **Cross-archive `BombieriLangHypersurface → BombieriLangConjecture` bridges:** Combining
   `sizedDataExist` with either `OneHypersurface G` (`WithForms`) or `OneHypersurfaceOver G`
   (`FromEquations.2`) at `d = finrank ℚ F` and `D = (discr F).natAbs` produces an integer
   homogeneous hypersurface mapping under `Int.castRingHom k` to a witness for `V.PointsNotDense F`,
   proving `BombieriLang`; likewise `ProjectiveHeights.GeneralOver G` implies `BombieriLangWith G`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

@[expose] public section

/-! ## Part 1: Verbatim Specification Definitions from `BombieriLangHypersurface` -/

namespace BombieriLangHypersurface

namespace Arithmetic.VojtaInequality.EffectiveForm

open MvPolynomial

/-- Degree and `ℓ¹` coefficient size bound `deg P ≤ g` and `‖P‖₁ ≤ 2^g`. -/
def Bounded (g : ℕ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ g ∧ ∑ a ∈ P.support, (P.coeff a).natAbs ≤ 2 ^ g

/-- Existence of a nonzero `e`-bounded integer polynomial vanishing at `t`. -/
def Exceptional (e : ℕ) {σ F : Type} [CommRing F] (t : σ → F) : Prop :=
  ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ Bounded e H ∧ aeval t H = 0

/-- Algebraic dependence of `x` over `y` witnessed by a `g`-bounded integer polynomial. -/
def AlgOfSize (g : ℕ) {τ K : Type} [CommRing K] (y : τ → K) (x : K) : Prop :=
  Exceptional g fun o : Option τ => o.elim x y

/-- Representation `x = a(w) / b(w)` by `g`-bounded integer polynomials with `b(w) ≠ 0`. -/
def QuotOfSize (g : ℕ) {τ K : Type} [CommRing K] (w : τ → K) (x : K) : Prop :=
  ∃ a b : MvPolynomial τ ℤ, Bounded g a ∧ Bounded g b ∧ aeval w b ≠ 0 ∧ aeval w b * x = aeval w a

end Arithmetic.VojtaInequality.EffectiveForm

namespace Arithmetic.VojtaInequality.SchemeSetting

open MvPolynomial

/-- Integral projective variety in `ℙ^M_k` cut out by a relevant homogeneous prime ideal. -/
structure ProjVariety (k : Type) [Field k] where
  M : ℕ
  ideal : Ideal (MvPolynomial (Fin (M + 1)) k)
  [isPrime : ideal.IsPrime]
  homogeneous : ∀ p ∈ ideal, ∀ d, homogeneousComponent d p ∈ ideal
  relevant : ∃ b, X b ∉ ideal

attribute [instance] ProjVariety.isPrime

namespace ProjVariety

variable {k : Type} [Field k] (V : ProjVariety k)

/-- Ambient fraction field of the homogeneous coordinate ring `k[X₀, ..., X_M] / I(V)`. -/
abbrev FracField : Type := FractionRing (MvPolynomial (Fin (V.M + 1)) k ⧸ V.ideal)

/-- Image of the `i`-th homogeneous coordinate `X_i` in `V.FracField`. -/
noncomputable def coord (i : Fin (V.M + 1)) : V.FracField :=
  algebraMap _ V.FracField (Ideal.Quotient.mk V.ideal (X i))

/-- Degree-zero function field `k(V)` generated over `k` by ratios `coord i / coord j`. -/
noncomputable def functionField : IntermediateField k V.FracField :=
  IntermediateField.adjoin k {y | ∃ i j, X j ∉ V.ideal ∧ y = V.coord i / V.coord j}

/-- Nonzero tuple of `F`-coordinates vanishing on `V.ideal`. -/
def IsPoint {F : Type} [Field F] [Algebra k F] (x : Fin (V.M + 1) → F) : Prop :=
  x ≠ 0 ∧ ∀ p ∈ V.ideal, aeval x p = 0

instance [CharZero k] : CharZero V.functionField :=
  charZero_of_injective_algebraMap (algebraMap k V.functionField).injective

end ProjVariety

variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K]

/-- Top exterior wedge `dz₁ ∧ ⋯ ∧ dz_n` in `⋀[K]^n Ω[K⁄k]`. -/
noncomputable def wedgeD (n : ℕ) (z : Fin n → K) : ⋀[K]^n (Ω[K⁄k]) :=
  exteriorPower.ιMulti K n fun i => KaehlerDifferential.D k K (z i)

variable (K) in
/-- Weight-`m` pluricanonical `n`-form module `(⋀[K]^n Ω[K⁄k])^{⊗ m}`. -/
abbrev PluriForm (n m : ℕ) : Type := TensorPower K m (⋀[K]^n (Ω[K⁄k]))

/-- Regularity of a pluricanonical form on a subset `S ⊆ K`. -/
def IsRegularOn (n m : ℕ) (S : Set K) (ω : PluriForm k K n m) : Prop :=
  ∃ (t : ℕ) (c : Fin t → K) (z : Fin t → Fin m → Fin n → K), (∀ a, c a ∈ S) ∧
    (∀ a e i, z a e i ∈ S) ∧
      ω = ∑ a, c a • (PiTensorProduct.tprod K fun e => wedgeD k n (z a e) : PluriForm k K n m)

variable (K) in
/-- Existence of a transcendence basis of cardinality `n` over `k`. -/
def HasTrdeg (n : ℕ) : Prop := ∃ s : Fin n → K, IsTranscendenceBasis k s

/-- Divisorial valuation subring of transcendence dimension `n` over `k`. -/
def IsDivisorial (n : ℕ) (O : ValuationSubring K) : Prop :=
  (∀ a : k, algebraMap k K a ∈ O) ∧ O ≠ ⊤ ∧ ∃ z : Fin (n - 1) → K, (∀ i, z i ∈ O) ∧
    ∀ P : MvPolynomial (Fin (n - 1)) k, P ≠ 0 → O.valuation (aeval z P) = 1

/-- Algebraically independent ratios `ω₁ / ω₀, ..., ω_n / ω₀` over `k` with `ω₀ ≠ 0`. -/
def IndependentRatios (n m : ℕ) (ω : Fin (n + 1) → PluriForm k K n m) : Prop :=
  ω 0 ≠ 0 ∧ ∃ g : Fin n → K, AlgebraicIndependent k g ∧ ∀ i, ω i.succ = g i • ω 0

variable (K) in
/-- Birational general-type condition via divisorial pluricanonical forms of weight `m`. -/
def IsGeneralType (n : ℕ) : Prop :=
  HasTrdeg k K n ∧ ∃ (m : ℕ) (ω : Fin (n + 1) → PluriForm k K n m), IndependentRatios k n m ω ∧
    ∀ i (O : ValuationSubring K), IsDivisorial k n O → IsRegularOn k n m (O : Set K) (ω i)

end Arithmetic.VojtaInequality.SchemeSetting

noncomputable section

namespace Arithmetic.VojtaInequality.SchemeSetting

open NumberField Module MvPolynomial Arithmetic.VojtaInequality.EffectiveForm

/-- Evaluation tuple sending `none` to `θ ∈ k` and `some i` to `coord i / coord b ∈ k(V)`. -/
def indeterminateValues {k : Type} [Field k] (V : ProjVariety k) (θ : k)
    {b : Fin (V.M + 1)} (hb : X b ∉ V.ideal) :
    Option (Fin (V.M + 1)) → V.functionField := fun o => o.elim (algebraMap k _ θ) fun i =>
  ⟨V.coord i / V.coord b, IntermediateField.subset_adjoin _ _ ⟨i, b, hb, rfl⟩⟩

end Arithmetic.VojtaInequality.SchemeSetting

end

noncomputable section

namespace Arithmetic.VojtaInequality.SchemeSetting

open NumberField Module MvPolynomial Arithmetic.VojtaInequality.EffectiveForm

/-- Big divisorial pluricanonical tuple represented against `(dt₁ ∧ ⋯ ∧ dt_n)^{⊗ m}`. -/
def BigDivisorial (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (m : ℕ) {n : ℕ}
    (t : Fin n → K) (f : Fin (n + 1) → K) : Prop :=
  let ω : Fin (n + 1) → PluriForm k K n m := fun i =>
    f i • (PiTensorProduct.tprod K fun _ : Fin m => wedgeD k n t : PluriForm k K n m)
  IndependentRatios k n m ω ∧
    ∀ i (O : ValuationSubring K), IsDivisorial k n O → IsRegularOn k n m (O : Set K) (ω i)

end Arithmetic.VojtaInequality.SchemeSetting

end

namespace Arithmetic.DivisorialModels

open NumberField Module MvPolynomial Arithmetic.VojtaInequality
open Arithmetic.VojtaInequality.EffectiveForm Arithmetic.VojtaInequality.SchemeSetting

/-- Single-hypersurface non-density bound parameterized by sized divisorial form data. -/
def OneHypersurface (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (V : ProjVariety k)
    (b : Fin (V.M + 1)) (hb : X b ∉ V.ideal) (n m : ℕ) (T : Fin n → Fin (V.M + 1))
    (f : Fin (n + 1) → V.functionField),
    let w := indeterminateValues V θ hb
    let t := fun l => w (some (T l))
    IntermediateField.adjoin ℚ {θ} = ⊤ → V.M + m ≤ g → AlgebraicIndependent ℚ t →
      (∀ o, AlgOfSize g t (w o)) → (∀ i, QuotOfSize g w (f i)) → BigDivisorial k m t f →
      0 < n → ∀ d D : ℕ, ∃ (Ψ : MvPolynomial (Fin (V.M + 1)) ℤ) (e : ℕ), Ψ.IsHomogeneous e ∧
        EffectiveForm.Bounded
          (2 ^ (G g + 3) ^ (g + 2) +
            2 ^ (20 * (d + 1) ^ 2 * (d * G (g + d) * (Nat.log 2 D + 2) + 1))) Ψ ∧
        MvPolynomial.map (Int.castRingHom k) Ψ ∉ V.ideal ∧
        ∀ (F : Type) [Field F] [NumberField F] [Algebra k F],
          finrank ℚ F ≤ d → (discr F).natAbs ≤ D →
          ∀ x : Fin (V.M + 1) → F, V.IsPoint x → aeval x Ψ = 0

end Arithmetic.DivisorialModels

namespace Arithmetic.ProjectiveHeights

open NumberField Module MvPolynomial Arithmetic.VojtaInequality
open Arithmetic.VojtaInequality.EffectiveForm Arithmetic.VojtaInequality.SchemeSetting

/-- Projective log-height bound outside an exceptional locus from defining equations. -/
def GeneralOver (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (V : ProjVariety k)
    (b : Fin (V.M + 1)) (hb : X b ∉ V.ideal) (n : ℕ) (T : Fin n → Fin (V.M + 1)),
    let w := indeterminateValues V θ hb
    let t := fun l => w (some (T l))
    IntermediateField.adjoin ℚ {θ} = ⊤ → V.M ≤ g → AlgebraicIndependent ℚ t →
      (∀ o, AlgOfSize g t (w o)) → IsGeneralType k V.functionField n →
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (x : Fin (V.M + 1) → F),
        V.IsPoint x → x b = 0 ∨ (Exceptional (G g) fun l => x (T l) / x b) ∨
          Height.logHeight x ≤ G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

/-- Single-hypersurface non-density bound directly from `IsGeneralType` and equation size `g`. -/
def OneHypersurfaceOver (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (V : ProjVariety k)
    (b : Fin (V.M + 1)) (hb : X b ∉ V.ideal) (n : ℕ) (T : Fin n → Fin (V.M + 1)),
    let w := indeterminateValues V θ hb
    let t := fun l => w (some (T l))
    IntermediateField.adjoin ℚ {θ} = ⊤ → V.M ≤ g → AlgebraicIndependent ℚ t →
      (∀ o, AlgOfSize g t (w o)) → IsGeneralType k V.functionField n → 0 < n →
      ∀ d D : ℕ, ∃ (Ψ : MvPolynomial (Fin (V.M + 1)) ℤ) (e : ℕ), Ψ.IsHomogeneous e ∧
        EffectiveForm.Bounded
          (2 ^ (G g + 3) ^ (g + 2) +
            2 ^ (20 * (d + 1) ^ 2 * (G (g + d) * (Nat.log 2 D + 2) + 1))) Ψ ∧
        MvPolynomial.map (Int.castRingHom k) Ψ ∉ V.ideal ∧
        ∀ (F : Type) [Field F] [NumberField F] [Algebra k F],
          finrank ℚ F ≤ d → (discr F).natAbs ≤ D →
          ∀ x : Fin (V.M + 1) → F, V.IsPoint x → aeval x Ψ = 0

end Arithmetic.ProjectiveHeights

namespace Arithmetic.VojtaInequality.SchemeSetting

open MvPolynomial Module

/-- Existence of sized primitive element, coordinate transcendence basis, and divisorial forms. -/
def SizedDataExist : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : ProjVariety k) (n : ℕ),
    IsGeneralType k V.functionField n →
    ∃ (θ : k) (b : Fin (V.M + 1)) (hb : X b ∉ V.ideal) (m : ℕ) (T : Fin n → Fin (V.M + 1))
      (f : Fin (n + 1) → V.functionField) (g₀ : ℕ), ∀ g, g₀ ≤ g →
      let w := indeterminateValues V θ hb
      let t := fun l => w (some (T l))
      IntermediateField.adjoin ℚ {θ} = ⊤ ∧ V.M + m ≤ g ∧ AlgebraicIndependent ℚ t ∧
        (∀ o, EffectiveForm.AlgOfSize g t (w o)) ∧
        (∀ i, EffectiveForm.QuotOfSize g w (f i)) ∧ BigDivisorial k m t f

end Arithmetic.VojtaInequality.SchemeSetting

/-- Divisorial-form hypersurface bound with Ackermann growth `ack 17 (g + 5)`. -/
def WithForms : Prop := Arithmetic.DivisorialModels.OneHypersurface fun g => ack 17 (g + 5)

/-- Equation-parameterized height and hypersurface bounds with `ack 19 (g + 6)`. -/
def FromEquations : Prop :=
  (Arithmetic.ProjectiveHeights.GeneralOver fun g => ack 19 (g + 6)) ∧
    Arithmetic.ProjectiveHeights.OneHypersurfaceOver fun g => ack 19 (g + 6)

/-- Combined `BombieriLangHypersurface` specification statement. -/
def Statement : Prop :=
  WithForms ∧ FromEquations ∧ Arithmetic.VojtaInequality.SchemeSetting.SizedDataExist

end BombieriLangHypersurface

/-! ## Part 2: Verbatim Specification Definitions from `BombieriLangConjecture` -/

namespace BombieriLangConjecture

namespace Arithmetic.VojtaInequality.EffectiveForm

open MvPolynomial

/-- Degree and `ℓ¹` coefficient size bound `deg P ≤ g` and `‖P‖₁ ≤ 2^g`. -/
def Bounded (g : ℕ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ g ∧ ∑ a ∈ P.support, (P.coeff a).natAbs ≤ 2 ^ g

/-- Existence of a nonzero `e`-bounded integer polynomial vanishing at `t`. -/
def Exceptional (e : ℕ) {σ F : Type} [CommRing F] (t : σ → F) : Prop :=
  ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ Bounded e H ∧ aeval t H = 0

/-- Algebraic dependence of `x` over `y` witnessed by a `g`-bounded integer polynomial. -/
def AlgOfSize (g : ℕ) {τ K : Type} [CommRing K] (y : τ → K) (x : K) : Prop :=
  Exceptional g fun o : Option τ => o.elim x y

/-- Representation `x = a(w) / b(w)` by `g`-bounded integer polynomials with `b(w) ≠ 0`. -/
def QuotOfSize (g : ℕ) {τ K : Type} [CommRing K] (w : τ → K) (x : K) : Prop :=
  ∃ a b : MvPolynomial τ ℤ, Bounded g a ∧ Bounded g b ∧ aeval w b ≠ 0 ∧ aeval w b * x = aeval w a

end Arithmetic.VojtaInequality.EffectiveForm

namespace Arithmetic.VojtaInequality.SchemeSetting

open MvPolynomial

/-- Integral projective variety in `ℙ^M_k` cut out by a relevant homogeneous prime ideal. -/
structure ProjVariety (k : Type) [Field k] where
  M : ℕ
  ideal : Ideal (MvPolynomial (Fin (M + 1)) k)
  [isPrime : ideal.IsPrime]
  homogeneous : ∀ p ∈ ideal, ∀ d, homogeneousComponent d p ∈ ideal
  relevant : ∃ b, X b ∉ ideal

attribute [instance] ProjVariety.isPrime

namespace ProjVariety

variable {k : Type} [Field k] (V : ProjVariety k)

/-- Ambient fraction field of `k[X₀, ..., X_M] / I(V)`. -/
abbrev FracField : Type := FractionRing (MvPolynomial (Fin (V.M + 1)) k ⧸ V.ideal)

/-- Image of `X_i` in `V.FracField`. -/
noncomputable def coord (i : Fin (V.M + 1)) : V.FracField :=
  algebraMap _ V.FracField (Ideal.Quotient.mk V.ideal (X i))

/-- Degree-zero function field `k(V)`. -/
noncomputable def functionField : IntermediateField k V.FracField :=
  IntermediateField.adjoin k {y | ∃ i j, X j ∉ V.ideal ∧ y = V.coord i / V.coord j}

/-- Nonzero tuple of `F`-coordinates vanishing on `V.ideal`. -/
def IsPoint {F : Type} [Field F] [Algebra k F] (x : Fin (V.M + 1) → F) : Prop :=
  x ≠ 0 ∧ ∀ p ∈ V.ideal, aeval x p = 0

/-- Non-Zariski-density of `F`-rational points on `V`, witnessed by a homogeneous hypersurface. -/
def PointsNotDense (F : Type) [Field F] [Algebra k F] : Prop :=
  ∃ (G : MvPolynomial (Fin (V.M + 1)) k) (e : ℕ), G.IsHomogeneous e ∧ G ∉ V.ideal ∧
    ∀ x : Fin (V.M + 1) → F, V.IsPoint x → aeval x G = 0

instance [CharZero k] : CharZero V.functionField :=
  charZero_of_injective_algebraMap (algebraMap k V.functionField).injective

end ProjVariety

/-- Projective coordinate model of a finitely generated field extension `K / k`. -/
structure Model (k K : Type) [Field k] [Field K] [Algebra k K] where
  M : ℕ
  x : Fin (M + 1) → K
  x_zero : x 0 = 1
  x_ne : ∀ b, x b ≠ 0
  adjoin_x : IntermediateField.adjoin k (Set.range x) = ⊤

variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K]

/-- Top exterior wedge `dz₁ ∧ ⋯ ∧ dz_n` in `⋀[K]^n Ω[K⁄k]`. -/
noncomputable def wedgeD (n : ℕ) (z : Fin n → K) : ⋀[K]^n (Ω[K⁄k]) :=
  exteriorPower.ιMulti K n fun i => KaehlerDifferential.D k K (z i)

variable (K) in
/-- Weight-`m` pluricanonical `n`-form module `(⋀[K]^n Ω[K⁄k])^{⊗ m}`. -/
abbrev PluriForm (n m : ℕ) : Type := TensorPower K m (⋀[K]^n (Ω[K⁄k]))

/-- Regularity of a pluricanonical form on `S ⊆ K`. -/
def IsRegularOn (n m : ℕ) (S : Set K) (ω : PluriForm k K n m) : Prop :=
  ∃ (t : ℕ) (c : Fin t → K) (z : Fin t → Fin m → Fin n → K), (∀ a, c a ∈ S) ∧
    (∀ a e i, z a e i ∈ S) ∧
      ω = ∑ a, c a • (PiTensorProduct.tprod K fun e => wedgeD k n (z a e) : PluriForm k K n m)

variable (K) in
/-- Existence of a transcendence basis of cardinality `n` over `k`. -/
def HasTrdeg (n : ℕ) : Prop := ∃ s : Fin n → K, IsTranscendenceBasis k s

/-- Divisorial valuation subring of transcendence dimension `n` over `k`. -/
def IsDivisorial (n : ℕ) (O : ValuationSubring K) : Prop :=
  (∀ a : k, algebraMap k K a ∈ O) ∧ O ≠ ⊤ ∧ ∃ z : Fin (n - 1) → K, (∀ i, z i ∈ O) ∧
    ∀ P : MvPolynomial (Fin (n - 1)) k, P ≠ 0 → O.valuation (aeval z P) = 1

/-- Algebraically independent ratios `ω₁ / ω₀, ..., ω_n / ω₀` over `k` with `ω₀ ≠ 0`. -/
def IndependentRatios (n m : ℕ) (ω : Fin (n + 1) → PluriForm k K n m) : Prop :=
  ω 0 ≠ 0 ∧ ∃ g : Fin n → K, AlgebraicIndependent k g ∧ ∀ i, ω i.succ = g i • ω 0

variable (K) in
/-- Birational general-type condition via divisorial pluricanonical forms of weight `m`. -/
def IsGeneralType (n : ℕ) : Prop :=
  HasTrdeg k K n ∧ ∃ (m : ℕ) (ω : Fin (n + 1) → PluriForm k K n m), IndependentRatios k n m ω ∧
    ∀ i (O : ValuationSubring K), IsDivisorial k n O → IsRegularOn k n m (O : Set K) (ω i)

end Arithmetic.VojtaInequality.SchemeSetting

namespace Arithmetic.VojtaInequality.SchemeSetting

open MvPolynomial Module

/-- The qualitative Bombieri–Lang conjecture for projective varieties of general type. -/
def BombieriLang : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : ProjVariety k) (n : ℕ), 0 < n →
    IsGeneralType k V.functionField n →
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], V.PointsNotDense F

end Arithmetic.VojtaInequality.SchemeSetting

noncomputable section

namespace Arithmetic.VojtaInequality.SchemeSetting

open NumberField Module MvPolynomial Arithmetic.VojtaInequality.EffectiveForm

/-- Evaluation tuple sending `none` to `θ ∈ k` and `some i` to `coord i / coord b ∈ k(V)`. -/
def indeterminateValues {k : Type} [Field k] (V : ProjVariety k) (θ : k)
    {b : Fin (V.M + 1)} (hb : X b ∉ V.ideal) :
    Option (Fin (V.M + 1)) → V.functionField := fun o => o.elim (algebraMap k _ θ) fun i =>
  ⟨V.coord i / V.coord b, IntermediateField.subset_adjoin _ _ ⟨i, b, hb, rfl⟩⟩

end Arithmetic.VojtaInequality.SchemeSetting

end

noncomputable section

namespace Arithmetic.VojtaInequality.SchemeSetting

open NumberField Module MvPolynomial Arithmetic.VojtaInequality.EffectiveForm

/-- Big divisorial pluricanonical tuple represented against `(dt₁ ∧ ⋯ ∧ dt_n)^{⊗ m}`. -/
def BigDivisorial (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (m : ℕ) {n : ℕ}
    (t : Fin n → K) (f : Fin (n + 1) → K) : Prop :=
  let ω : Fin (n + 1) → PluriForm k K n m := fun i =>
    f i • (PiTensorProduct.tprod K fun _ : Fin m => wedgeD k n t : PluriForm k K n m)
  IndependentRatios k n m ω ∧
    ∀ i (O : ValuationSubring K), IsDivisorial k n O → IsRegularOn k n m (O : Set K) (ω i)

/-- Effective height-or-exceptional-hypersurface Bombieri–Lang bound with growth function `G`. -/
def BombieriLangWith (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (V : ProjVariety k)
    (b : Fin (V.M + 1)) (hb : X b ∉ V.ideal) (n m : ℕ) (T : Fin n → Fin (V.M + 1))
    (f : Fin (n + 1) → V.functionField),
    let w := indeterminateValues V θ hb
    let t := fun l => w (some (T l))
    IntermediateField.adjoin ℚ {θ} = ⊤ → V.M + m ≤ g → AlgebraicIndependent ℚ t →
      (∀ o, AlgOfSize g t (w o)) → (∀ i, QuotOfSize g w (f i)) → BigDivisorial k m t f →
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (x : Fin (V.M + 1) → F),
        V.IsPoint x → x b ≠ 0 → (Exceptional (G g) fun l => x (T l) / x b) ∨
          Height.logHeight x / finrank ℚ F ≤
            G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

end Arithmetic.VojtaInequality.SchemeSetting

end

noncomputable section

open MvPolynomial Arithmetic.VojtaInequality Arithmetic.VojtaInequality.SchemeSetting
open NumberField Module

namespace Arithmetic.Special

variable {k K : Type} [Field k] [Field K] [Algebra k K]

/-- Specialization of a projective coordinate model `Y` to an `F`-point `y`. -/
def IsPointOf (Y : Model k K) {F : Type} [Field F] [Algebra k F] (y : Fin (Y.M + 1) → F) : Prop :=
  y ≠ 0 ∧ ∀ (G : MvPolynomial (Fin (Y.M + 1)) k) (e : ℕ),
    G.IsHomogeneous e → aeval Y.x G = 0 → aeval y G = 0

end Arithmetic.Special

end

noncomputable section

open MvPolynomial Arithmetic.VojtaInequality.SchemeSetting Filter CategoryTheory AlgebraicGeometry

namespace Arithmetic.Hyperbolic

/-- Brody-hyperbolic projective varieties have finitely many `F`-rational points. -/
def HyperbolicFinite : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] [Algebra k ℂ] (N : ℕ)
    (G : Set (MvPolynomial (Fin N) k)), (∀ g ∈ G, ∃ e, g.IsHomogeneous e) →
    (∀ f : ℂ → Fin N → ℂ, Differentiable ℂ f → (∀ z, f z ≠ 0 ∧ ∀ g ∈ G, aeval (f z) g = 0) →
      ∀ z w i j, f z i * f w j = f z j * f w i) →
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F],
      {x : Projectivization F (Fin N → F) | ∀ g ∈ G, aeval x.rep g = 0}.Finite

end Arithmetic.Hyperbolic

end

noncomputable section

open MvPolynomial Arithmetic.VojtaInequality.SchemeSetting Filter CategoryTheory AlgebraicGeometry

namespace Arithmetic.Hyperbolic.Log

variable {k K : Type} [Field k] [Field K] [Algebra k K] {N s : ℕ}

/-- Valuation ring `O` avoids the homogeneous boundary divisor `g = 0` at `x`. -/
def OffBoundary (g : Fin s → MvPolynomial (Fin N) k) (d : ℕ) (x : Fin N → K)
    (O : ValuationSubring K) : Prop :=
  ∀ b, x b ≠ 0 → (∀ i, x i / x b ∈ O) → ∃ l, 1 ≤ O.valuation (aeval x (g l) / x b ^ d)

/-- Logarithmic regularity of a pluricanonical form along `(g, d)` at `O`. -/
def IsLogOn (g : Fin s → MvPolynomial (Fin N) k) (d : ℕ) (x : Fin N → K)
    (O : ValuationSubring K) {p m : ℕ} (ω : PluriForm k K p m) : Prop :=
  ∃ (t : ℕ) (c : Fin t → K) (z : Fin t → Fin m → Fin p → K), (∀ a, c a ∈ O) ∧
    (∀ a e i, z a e i ≠ 0 ∧ (OffBoundary g d x O → O.valuation (z a e i) = 1)) ∧
    ω = ∑ a, (c a / ∏ e, ∏ i, z a e i) •
      (PiTensorProduct.tprod K fun e => wedgeD k p (z a e) : PluriForm k K p m)

/-- Logarithmic general-type condition for a projective coordinate model `(x, g, d)`. -/
def IsLogGeneralType (g : Fin s → MvPolynomial (Fin N) k) (d : ℕ) (x : Fin N → K)
    (n : ℕ) : Prop :=
  HasTrdeg k K n ∧ ∃ (m : ℕ) (ω : Fin (n + 1) → PluriForm k K n m), IndependentRatios k n m ω ∧
    ∀ i (O : ValuationSubring K), (∀ a : k, algebraMap k K a ∈ O) → IsLogOn g d x O (ω i)

/-- Finitely generated Lang–Vojta finiteness for log-general-type quasi-projective models. -/
def LangVojtaGenerated : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (Y : Model k K)
    (n s d : ℕ) (g : Fin s → MvPolynomial (Fin (Y.M + 1)) k), 0 < n →
    (⊤ : IntermediateField ℚ k).FG → (∀ l, (g l).IsHomogeneous d) →
    (∃ l, aeval Y.x (g l) ≠ 0) → IsLogGeneralType g d Y.x n →
    ∃ (G : MvPolynomial (Fin (Y.M + 1)) k) (e : ℕ), G.IsHomogeneous e ∧ aeval Y.x G ≠ 0 ∧
      ∀ (F : Type) [Field F] [Algebra k F] (T : Finset F), (⊤ : IntermediateField k F).FG →
        {y : Projectivization F (Fin (Y.M + 1) → F) | Special.IsPointOf Y y.rep ∧
          aeval y.rep G ≠ 0 ∧ ∀ O : ValuationSubring F,
            (∀ c ∈ T, c ∈ O) → OffBoundary g d y.rep O}.Finite

end Arithmetic.Hyperbolic.Log

end

/-- Combined qualitative and effective Bombieri–Lang bound statement. -/
def BombieriLangBound : Prop :=
  Arithmetic.VojtaInequality.SchemeSetting.BombieriLang ∧
    Arithmetic.VojtaInequality.SchemeSetting.BombieriLangWith fun g => ack 17 (g + 5)

/-- Combined finitely generated log Lang–Vojta and Brody-hyperbolic finiteness statement. -/
def LangVojtaFiniteness : Prop :=
  Arithmetic.Hyperbolic.Log.LangVojtaGenerated ∧ Arithmetic.Hyperbolic.HyperbolicFinite

/-- Top-level `BombieriLangConjecture` specification statement. -/
def Statement : Prop :=
  BombieriLangBound ∧ LangVojtaFiniteness

end BombieriLangConjecture

/-! ## Part 3: Unconditional Proof of `SizedDataExist` and Cross-Archive Deductions -/

namespace ArithmeticJets.BombieriLangSizedData

open MvPolynomial
open BombieriLangHypersurface.Arithmetic.VojtaInequality.EffectiveForm
open BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting

/-! ### Step 1: Effective Polynomial Size Monotonicity & Universal Thresholds -/

/-- Explicit natural threshold `max (deg P) ‖P‖₁` forcing `Bounded g P` for every `g` above it. -/
noncomputable def polySizeThreshold {σ : Type} (P : MvPolynomial σ ℤ) : ℕ :=
  max P.totalDegree (∑ a ∈ P.support, (P.coeff a).natAbs)

/-- `Bounded g P` is monotone in the size parameter `g`. -/
lemma bounded_mono {g₁ g₂ : ℕ} (hg : g₁ ≤ g₂) {σ : Type} {P : MvPolynomial σ ℤ}
    (hP : Bounded g₁ P) : Bounded g₂ P :=
  ⟨hP.1.trans hg, hP.2.trans (Nat.pow_le_pow_right (by omega) hg)⟩

/-- Every integer multivariate polynomial `P` satisfies `Bounded g P` for all
`g ≥ polySizeThreshold P`. -/
lemma bounded_of_polySizeThreshold_le {g : ℕ} {σ : Type} (P : MvPolynomial σ ℤ)
    (hg : polySizeThreshold P ≤ g) : Bounded g P := by
  refine ⟨(le_max_left _ _).trans hg, ?_⟩
  have h1 : ∑ a ∈ P.support, (P.coeff a).natAbs ≤ g := (le_max_right _ _).trans hg
  exact h1.trans (Nat.lt_two_pow_self.le)

/-- `Exceptional e t` is monotone in `e`. -/
lemma exceptional_mono {e₁ e₂ : ℕ} (he : e₁ ≤ e₂) {σ F : Type} [CommRing F] {t : σ → F}
    (ht : Exceptional e₁ t) : Exceptional e₂ t := by
  rcases ht with ⟨H, hH_ne, hH_bd, hH_ev⟩
  exact ⟨H, hH_ne, bounded_mono he hH_bd, hH_ev⟩

/-- `AlgOfSize g y x` is monotone in `g`. -/
lemma algOfSize_mono {g₁ g₂ : ℕ} (hg : g₁ ≤ g₂) {τ K : Type} [CommRing K] {y : τ → K} {x : K}
    (h : AlgOfSize g₁ y x) : AlgOfSize g₂ y x :=
  exceptional_mono hg h

/-- `QuotOfSize g w x` is monotone in `g`. -/
lemma quotOfSize_mono {g₁ g₂ : ℕ} (hg : g₁ ≤ g₂) {τ K : Type} [CommRing K] {w : τ → K} {x : K}
    (h : QuotOfSize g₁ w x) : QuotOfSize g₂ w x := by
  rcases h with ⟨a, b, ha, hb, hb_ne, hbx⟩
  exact ⟨a, b, bounded_mono hg ha, bounded_mono hg hb, hb_ne, hbx⟩

/-! ### Step 2: Relevant Coordinate Ratios & Transcendence-Basis Extraction -/

/-- Any homogeneous coordinate `X j ∉ V.ideal` maps to a nonzero element `V.coord j ≠ 0`
in `V.FracField`. -/
lemma coord_ne_zero_of_not_mem {k : Type} [Field k] (V : ProjVariety k) {j : Fin (V.M + 1)}
    (hj : X j ∉ V.ideal) : V.coord j ≠ 0 := by
  intro hzero
  have hinj := IsFractionRing.injective (MvPolynomial (Fin (V.M + 1)) k ⧸ V.ideal) V.FracField
  have hmk : Ideal.Quotient.mk V.ideal (X j) = 0 := by
    apply hinj
    simpa [ProjVariety.coord] using hzero
  exact hj (Ideal.Quotient.eq_zero_iff_mem.mp hmk)

/-- For any relevant coordinate `X b ∉ V.ideal`, the affine coordinate ratios
`i ↦ V.coord i / V.coord b` generate the entire function field `V.functionField` over `k`. -/
lemma adjoin_indeterminateValues_some_eq_top {k : Type} [Field k] (V : ProjVariety k) (θ : k)
    {b : Fin (V.M + 1)} (hb : X b ∉ V.ideal) :
    IntermediateField.adjoin k
      (Set.range fun i : Fin (V.M + 1) ↦ indeterminateValues V θ hb (some i)) = ⊤ := by
  let u : Fin (V.M + 1) → V.functionField := fun i ↦ indeterminateValues V θ hb (some i)
  let E : IntermediateField k V.functionField := IntermediateField.adjoin k (Set.range u)
  let E' : IntermediateField k V.FracField := E.map V.functionField.val
  have hcb : V.coord b ≠ 0 := coord_ne_zero_of_not_mem V hb
  have hle : V.functionField ≤ E' := by
    unfold ProjVariety.functionField
    rw [IntermediateField.adjoin_le_iff]
    rintro y ⟨i, j, _hj, rfl⟩
    have hui : (u i : V.FracField) ∈ E' := by
      refine ⟨u i, IntermediateField.subset_adjoin k (Set.range u) ⟨i, rfl⟩, rfl⟩
    have huj : (u j : V.FracField) ∈ E' := by
      refine ⟨u j, IntermediateField.subset_adjoin k (Set.range u) ⟨j, rfl⟩, rfl⟩
    have hdiv : (u i : V.FracField) / (u j : V.FracField) ∈ E' := E'.div_mem hui huj
    have heq : (u i : V.FracField) / (u j : V.FracField) = V.coord i / V.coord j := by
      change (V.coord i / V.coord b) / (V.coord j / V.coord b) = V.coord i / V.coord j
      exact div_div_div_cancel_right₀ hcb (V.coord i) (V.coord j)
    rwa [heq] at hdiv
  rw [eq_top_iff]
  intro z _
  have hzE' : (z : V.FracField) ∈ E' := hle z.2
  rcases hzE' with ⟨z₀, hz₀E, hz₀_eq⟩
  have hzeq : z₀ = z := Subtype.ext hz₀_eq
  rwa [← hzeq]

/-- Any integral domain `A` inside a field has algebraic fraction ring `Algebra.IsAlgebraic A K`
whenever `IsFractionRing A K`. -/
lemma isAlgebraic_of_isFractionRing (A K : Type*) [CommRing A] [IsDomain A] [Field K]
    [Algebra A K] [IsFractionRing A K] : Algebra.IsAlgebraic A K := by
  refine ⟨fun z ↦ ?_⟩
  obtain ⟨a, b, hb, hdiv⟩ := IsFractionRing.div_surjective (A := A) z
  have hb_ne : (b : A) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  let P : Polynomial A := Polynomial.C b * Polynomial.X - Polynomial.C a
  refine ⟨P, ?_, ?_⟩
  · intro hP0
    have hc1 : P.coeff 1 = 0 := by rw [hP0, Polynomial.coeff_zero]
    have hcb : P.coeff 1 = b := by
      simp [P]
    exact hb_ne (hcb ▸ hc1)
  · have hbK_ne : algebraMap A K b ≠ 0 :=
      fun h0 ↦ hb_ne ((IsFractionRing.injective A K) (by simpa using h0))
    simp only [P, map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
    rw [← hdiv, mul_div_cancel₀ _ hbK_ne, sub_self]

open scoped IntermediateField.algebraAdjoinAdjoin in
/-- `V.functionField` is algebraic over the `k`-subalgebra generated by the affine coordinate
ratios `i ↦ indeterminateValues V θ hb (some i)`. -/
lemma isAlgebraic_over_adjoin_indeterminateValues {k : Type} [Field k] (V : ProjVariety k)
    (θ : k) {b : Fin (V.M + 1)} (hb : X b ∉ V.ideal) :
    Algebra.IsAlgebraic
      (Algebra.adjoin k
        (Set.range fun i : Fin (V.M + 1) ↦ indeterminateValues V θ hb (some i)))
      V.functionField := by
  let S : Set V.functionField :=
    Set.range fun i : Fin (V.M + 1) ↦ indeterminateValues V θ hb (some i)
  let A_S := Algebra.adjoin k S
  let E_S := IntermediateField.adjoin k S
  have hES_top : E_S = ⊤ := adjoin_indeterminateValues_some_eq_top V θ hb
  have halg_AE : Algebra.IsAlgebraic A_S E_S := isAlgebraic_of_isFractionRing A_S E_S
  refine ⟨fun z ↦ ?_⟩
  let zE : E_S := ⟨z, hES_top.symm ▸ trivial⟩
  obtain ⟨P, hP_ne, hP_ev⟩ := Algebra.IsAlgebraic.isAlgebraic (R := A_S) zE
  refine ⟨P, hP_ne, ?_⟩
  have hval : (Polynomial.aeval zE P : V.functionField) = Polynomial.aeval z P := by
    simp only [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
    push_cast
    rfl
  rw [← hval, hP_ev, ZeroMemClass.coe_zero]

/-- Whenever `HasTrdeg k V.functionField n`, one can select `n` coordinate indices
`T : Fin n → Fin (V.M + 1)` so that `l ↦ indeterminateValues V θ hb (some (T l))` is a
transcendence basis of `V.functionField` over `k`. -/
lemma exists_coord_transcendenceBasis {k : Type} [Field k] (V : ProjVariety k) (θ : k)
    {b : Fin (V.M + 1)} (hb : X b ∉ V.ideal) {n : ℕ}
    (htr : HasTrdeg k V.functionField n) :
    ∃ T : Fin n → Fin (V.M + 1),
      IsTranscendenceBasis k (fun l ↦ indeterminateValues V θ hb (some (T l))) := by
  classical
  let u : Fin (V.M + 1) → V.functionField := fun i ↦ indeterminateValues V θ hb (some i)
  let S : Set V.functionField := Set.range u
  have _hfaith : FaithfulSMul k V.functionField :=
    (faithfulSMul_iff_algebraMap_injective k V.functionField).mpr
      (algebraMap k V.functionField).injective
  have _halg_S : Algebra.IsAlgebraic (Algebra.adjoin k S) V.functionField :=
    isAlgebraic_over_adjoin_indeterminateValues V θ hb
  obtain ⟨s, hs_sub, hs_tb⟩ := exists_isTranscendenceBasis_subset (R := k) S
  have hs_fin : s.Finite := (Set.finite_range u).subset hs_sub
  let _ : Fintype s := hs_fin.fintype
  rcases htr with ⟨s₀, hs₀⟩
  have hcard_mk : Cardinal.mk s = Cardinal.mk (Fin n) := hs_tb.cardinalMk_eq hs₀
  rw [Cardinal.mk_fintype s, Cardinal.mk_fintype (Fin n), Fintype.card_fin] at hcard_mk
  have hcard : Fintype.card s = n := Nat.cast_inj.mp hcard_mk
  let e : Fin n ≃ s := (Fintype.equivFinOfCardEq hcard).symm
  let T : Fin n → Fin (V.M + 1) := fun l ↦ (hs_sub (e l).2).choose
  have hT_eq : (fun l ↦ u (T l)) = ((↑) : s → V.functionField) ∘ e := by
    funext l
    exact (hs_sub (e l).2).choose_spec
  refine ⟨T, ?_⟩
  rw [hT_eq, isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
  refine ⟨hs_tb.1.comp e e.injective, ?_⟩
  have hrange : Set.range (((↑) : s → V.functionField) ∘ e) =
      Set.range ((↑) : s → V.functionField) := by
    rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ]
  rw [hrange]
  exact hs_tb.isAlgebraic

/-! ### Step 3: Base-Change of Algebraic Independence (`ℚ ↔ k`) & Polynomial Size Witnesses -/

/-- Any characteristic-zero `k`-algebra `K` automatically forms a scalar tower `ℚ → k → K`
with respect to the canonical rational algebra structures. -/
lemma isScalarTower_rat (k K : Type*) [Field k] [CharZero k] [Field K] [CharZero K]
    [Algebra k K] : IsScalarTower ℚ k K :=
  IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)

/-- Over any number field `k`, a family `t : ι → K` in a `k`-algebra `K` is algebraically
independent over `ℚ` if and only if it is algebraically independent over `k`. -/
lemma algebraicIndependent_rat_iff_base {k K ι : Type*} [Field k] [NumberField k]
    [Field K] [CharZero K] [Algebra k K] (t : ι → K) :
    AlgebraicIndependent ℚ t ↔ AlgebraicIndependent k t := by
  have hst : IsScalarTower ℚ k K := isScalarTower_rat k K
  constructor
  · intro htQ
    rw [algebraicIndependent_iff] at htQ ⊢
    intro P hP_eval
    by_contra hP_ne
    let φ : MvPolynomial ι ℚ →+* MvPolynomial ι k := MvPolynomial.map (algebraMap ℚ k)
    let algPQ : Algebra (MvPolynomial ι ℚ) (MvPolynomial ι k) := φ.toAlgebra
    have h_all_int : ∀ R : MvPolynomial ι k,
        @IsIntegral (MvPolynomial ι ℚ) (MvPolynomial ι k) _ _ algPQ R := by
      let _ := algPQ
      intro R
      induction R using MvPolynomial.induction_on with
      | C c =>
        obtain ⟨p, hp_monic, hp_ev⟩ := Algebra.IsIntegral.isIntegral (R := ℚ) c
        refine ⟨p.map (MvPolynomial.C : ℚ →+* MvPolynomial ι ℚ),
          hp_monic.map (MvPolynomial.C : ℚ →+* MvPolynomial ι ℚ), ?_⟩
        rw [Polynomial.eval₂_map]
        have hcomp : (algebraMap (MvPolynomial ι ℚ) (MvPolynomial ι k)).comp
            (MvPolynomial.C : ℚ →+* MvPolynomial ι ℚ) =
            (MvPolynomial.C : k →+* MvPolynomial ι k).comp (algebraMap ℚ k) := by
          ext q m_exp
          change (φ (MvPolynomial.C q)).coeff m_exp =
            (MvPolynomial.C (algebraMap ℚ k q)).coeff m_exp
          simp [φ]
        rw [hcomp, ← Polynomial.hom_eval₂, hp_ev, map_zero]
      | add P₁ P₂ ih₁ ih₂ => exact ih₁.add ih₂
      | mul_X Q i ih =>
        have hX : IsIntegral (MvPolynomial ι ℚ) (MvPolynomial.X i : MvPolynomial ι k) := by
          have heq : (MvPolynomial.X i : MvPolynomial ι k) =
              algebraMap (MvPolynomial ι ℚ) (MvPolynomial ι k) (MvPolynomial.X i) := by
            change MvPolynomial.X i = φ (MvPolynomial.X i)
            simp [φ]
          rw [heq]
          exact isIntegral_algebraMap
        exact ih.mul hX
    let _ := algPQ
    obtain ⟨μ, hμ_monic, hμ_ev⟩ := h_all_int P
    suffices ∀ d : ℕ, ∀ ν : Polynomial (MvPolynomial ι ℚ),
        ν.natDegree = d → ν.Monic → Polynomial.eval₂ φ P ν = 0 → False from
      this μ.natDegree μ rfl hμ_monic hμ_ev
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro ν hdeg hmonic hev
      by_cases hc0 : ν.coeff 0 = 0
      · obtain ⟨ν', hdiv⟩ := Polynomial.X_dvd_iff.mpr hc0
        have hν_ne : ν ≠ 0 := hmonic.ne_zero
        have hν'_ne : ν' ≠ 0 := by
          intro h0
          apply hν_ne
          rw [hdiv, h0, mul_zero]
        have hmonic' : ν'.Monic := by
          have hlc : ν.leadingCoeff = (Polynomial.X * ν').leadingCoeff :=
            congrArg Polynomial.leadingCoeff hdiv
          rw [Polynomial.leadingCoeff_mul, Polynomial.monic_X.leadingCoeff, one_mul,
            hmonic.leadingCoeff] at hlc
          exact hlc.symm
        have hdeg_add : ν.natDegree = 1 + ν'.natDegree := by
          rw [hdiv, Polynomial.natDegree_mul Polynomial.X_ne_zero hν'_ne,
            Polynomial.natDegree_X]
        have hev' : Polynomial.eval₂ φ P ν' = 0 := by
          rw [hdiv, Polynomial.eval₂_mul, Polynomial.eval₂_X] at hev
          exact (mul_eq_zero.mp hev).resolve_left hP_ne
        exact ih ν'.natDegree (by omega) ν' rfl hmonic' hev'
      · have hsum : ∑ i ∈ Finset.range (ν.natDegree + 1), φ (ν.coeff i) * P ^ i = 0 := by
          simpa [Polynomial.eval₂_eq_sum_range] using hev
        have haev := congrArg (MvPolynomial.aeval t) hsum
        rw [map_zero, map_sum] at haev
        rw [Finset.sum_range_succ'] at haev
        have htail : ∑ k_idx ∈ Finset.range ν.natDegree,
            (MvPolynomial.aeval t) (φ (ν.coeff (k_idx + 1)) * P ^ (k_idx + 1)) = 0 := by
          refine Finset.sum_eq_zero fun k_idx _ ↦ ?_
          rw [map_mul, map_pow, hP_eval, zero_pow (Nat.succ_ne_zero _), mul_zero]
        rw [htail, zero_add, pow_zero, mul_one] at haev
        have haev_Q : MvPolynomial.aeval t (ν.coeff 0) = 0 := by
          have hmap : MvPolynomial.aeval t (φ (ν.coeff 0)) =
              MvPolynomial.aeval t (ν.coeff 0) := by
            simp [φ, MvPolynomial.aeval_map_algebraMap]
          rwa [← hmap]
        exact hc0 (htQ (ν.coeff 0) haev_Q)
  · intro htk
    rw [algebraicIndependent_iff] at htk ⊢
    intro Q hQ_eval
    have hmap : MvPolynomial.aeval t (MvPolynomial.map (algebraMap ℚ k) Q) = 0 := by
      simpa [MvPolynomial.aeval_map_algebraMap] using hQ_eval
    have hzero : MvPolynomial.map (algebraMap ℚ k) Q = 0 := htk _ hmap
    exact MvPolynomial.map_injective (algebraMap ℚ k) (algebraMap ℚ k).injective
      (by simpa using hzero)

open scoped IntermediateField.algebraAdjoinAdjoin in
/-- If `t : Fin n → K` is a transcendence basis of `K` over a number field `k`, then `K` is
algebraic over `Algebra.adjoin ℚ (Set.range t)`. -/
lemma isAlgebraic_over_rat_adjoin_of_transcendenceBasis {k K : Type*} [Field k] [NumberField k]
    [Field K] [CharZero K] [Algebra k K] {n : ℕ} (t : Fin n → K)
    (ht : IsTranscendenceBasis k t) :
    Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range t)) K := by
  have _hst : IsScalarTower ℚ k K := isScalarTower_rat k K
  let A_Q : Subalgebra ℚ K := Algebra.adjoin ℚ (Set.range t)
  let E_Q : IntermediateField ℚ K := IntermediateField.adjoin ℚ (Set.range t)
  let A_k : Subalgebra k K := Algebra.adjoin k (Set.range t)
  let E_k' : IntermediateField E_Q K := IntermediateField.adjoin E_Q (Set.range (algebraMap k K))
  have halg_AQ_EQ : Algebra.IsAlgebraic A_Q E_Q := isAlgebraic_of_isFractionRing A_Q E_Q
  have halg_EQ_Ek' : Algebra.IsAlgebraic E_Q E_k' := by
    apply IntermediateField.isAlgebraic_adjoin
    rintro y ⟨c, rfl⟩
    obtain ⟨p, hp_monic, hp_ev⟩ := Algebra.IsIntegral.isIntegral (R := ℚ) c
    refine ⟨p.map (algebraMap ℚ E_Q), hp_monic.map (algebraMap ℚ E_Q), ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp : (algebraMap E_Q K).comp (algebraMap ℚ E_Q) =
        (algebraMap k K).comp (algebraMap ℚ k) :=
      RingHom.ext_rat _ _
    rw [hcomp, ← Polynomial.hom_eval₂, hp_ev, map_zero]
  have hAk_sub : (A_k : Set K) ⊆ (E_k' : Set K) := by
    let E_k_alg : Subalgebra k K :=
      { E_k'.toSubring with
        algebraMap_mem' := fun c ↦
          IntermediateField.subset_adjoin E_Q (Set.range (algebraMap k K)) ⟨c, rfl⟩ }
    have hle : A_k ≤ E_k_alg := by
      rw [Algebra.adjoin_le_iff]
      rintro y ⟨l, rfl⟩
      have htl : t l ∈ E_Q := IntermediateField.subset_adjoin ℚ (Set.range t) ⟨l, rfl⟩
      exact E_k'.algebraMap_mem ⟨t l, htl⟩
    exact hle
  let ι : A_k →+* E_k' :=
    { toFun := fun x ↦ ⟨x.1, hAk_sub x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have hι_inj : Function.Injective ι :=
    fun x y hxy ↦ Subtype.ext (congrArg (fun z : E_k' ↦ z.1) hxy)
  have halg_Ek'_K : Algebra.IsAlgebraic E_k' K := by
    have _ := ht.isAlgebraic
    refine ⟨fun x ↦ ?_⟩
    obtain ⟨P, hP_ne, hP_ev⟩ := Algebra.IsAlgebraic.isAlgebraic (R := A_k) x
    refine ⟨P.map ι, (Polynomial.map_ne_zero_iff hι_inj).mpr hP_ne, ?_⟩
    simp only [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hcomp : (algebraMap E_k' K).comp ι = algebraMap A_k K := by
      ext a
      rfl
    rw [hcomp]
    exact hP_ev
  have _ : Algebra.IsAlgebraic A_Q E_Q := halg_AQ_EQ
  have _ : Algebra.IsAlgebraic E_Q E_k' := halg_EQ_Ek'
  have _ : Algebra.IsAlgebraic E_k' K := halg_Ek'_K
  have _ : Algebra.IsAlgebraic E_Q K := Algebra.IsAlgebraic.trans E_Q E_k' K
  exact Algebra.IsAlgebraic.trans A_Q E_Q K

/-- Clear rational denominators of a finite family of polynomials in `MvPolynomial σ ℚ`
simultaneously by multiplying by the positive product of all coefficient denominators. -/
lemma clear_denominators_mvPolynomial_family {σ : Type} (m_max : ℕ)
    (Q : ℕ → MvPolynomial σ ℚ) :
    ∃ (D_all : ℕ) (Z : ℕ → MvPolynomial σ ℤ), 0 < D_all ∧
      ∀ d ∈ Finset.range m_max,
        MvPolynomial.map (Int.castRingHom ℚ) (Z d) = (D_all : ℚ) • Q d := by
  classical
  let denOne : MvPolynomial σ ℚ → ℕ := fun R ↦ ∏ m ∈ R.support, (R.coeff m).den
  let D_all : ℕ := ∏ d ∈ Finset.range m_max, denOne (Q d)
  have hD_pos : 0 < D_all := by
    refine Finset.prod_pos fun d _ ↦ ?_
    exact Finset.prod_pos fun m _ ↦ (Q d).coeff m |>.den_pos
  let Z : ℕ → MvPolynomial σ ℤ := fun d ↦
    ∑ m ∈ (Q d).support,
      MvPolynomial.monomial m (((Q d).coeff m).num * ((D_all : ℤ) / ((Q d).coeff m).den))
  refine ⟨D_all, Z, hD_pos, fun d hd ↦ ?_⟩
  ext m
  rw [MvPolynomial.coeff_map, MvPolynomial.coeff_smul, smul_eq_mul]
  dsimp [Z]
  rw [coeff_sum]
  by_cases hm : m ∈ (Q d).support
  · rw [Finset.sum_eq_single m]
    · simp only [coeff_monomial, ↓reduceIte]
      have hdvd_one : ((Q d).coeff m).den ∣ denOne (Q d) := Finset.dvd_prod_of_mem _ hm
      have hdvd_all : ((Q d).coeff m).den ∣ D_all :=
        dvd_trans hdvd_one (Finset.dvd_prod_of_mem _ hd)
      have hdvd_int : (((Q d).coeff m).den : ℤ) ∣ (D_all : ℤ) := Int.ofNat_dvd.mpr hdvd_all
      rcases hdvd_int with ⟨u, hu⟩
      have hden_ne_int : (((Q d).coeff m).den : ℤ) ≠ 0 :=
        Nat.cast_ne_zero.mpr ((Q d).coeff m).den_pos.ne'
      have hden_ne_rat : (((Q d).coeff m).den : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr ((Q d).coeff m).den_pos.ne'
      have hdiv_eq : (D_all : ℤ) / (((Q d).coeff m).den : ℤ) = u := by
        rw [hu, Int.mul_ediv_cancel_left _ hden_ne_int]
      rw [hdiv_eq]
      change (((((Q d).coeff m).num * u : ℤ) : ℚ)) = (D_all : ℚ) * (Q d).coeff m
      have hD_rat : (D_all : ℚ) = (((Q d).coeff m).den : ℚ) * (u : ℚ) := by
        exact_mod_cast hu
      conv_rhs => rw [← Rat.num_div_den ((Q d).coeff m), hD_rat]
      push_cast
      field_simp [hden_ne_rat]
    · intro m' _ hm'
      simp only [coeff_monomial, hm', ↓reduceIte]
    · intro hnot
      exact False.elim (hnot hm)
  · rw [Finset.sum_eq_zero]
    · have h0 : (Q d).coeff m = 0 := MvPolynomial.notMem_support_iff.mp hm
      simp [h0]
    · intro m' hm'
      have hne : m' ≠ m := fun heq ↦ hm (heq ▸ hm')
      simp only [coeff_monomial, hne, ↓reduceIte]

/-- `MvPolynomial.optionEquivLeft` maps `rename some Z` to the constant polynomial `C Z`. -/
lemma optionEquivLeft_rename_some {R σ : Type*} [CommSemiring R] (Z : MvPolynomial σ R) :
    MvPolynomial.optionEquivLeft R σ (MvPolynomial.rename some Z) = Polynomial.C Z := by
  induction Z using MvPolynomial.induction_on with
  | C c => simp [MvPolynomial.optionEquivLeft_C]
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | mul_X p s ih => simp [map_mul, ih, MvPolynomial.optionEquivLeft_X_some]

/-- Every element `x : K` algebraic over `Algebra.adjoin ℚ (Set.range t)` (with
`AlgebraicIndependent ℚ t`) satisfies `AlgOfSize g t x` for all `g` above an explicit threshold. -/
lemma exists_algOfSize_of_isAlgebraic {K : Type} [Field K] [CharZero K] {n : ℕ}
    (t : Fin n → K) (htQ : AlgebraicIndependent ℚ t)
    [Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range t)) K] (x : K) :
    ∃ g₀ : ℕ, ∀ g, g₀ ≤ g → AlgOfSize g t x := by
  classical
  let A_Q : Subalgebra ℚ K := Algebra.adjoin ℚ (Set.range t)
  obtain ⟨P, hP_ne, hP_ev⟩ := Algebra.IsAlgebraic.isAlgebraic (R := A_Q) x
  let e_PA : MvPolynomial (Fin n) ℚ ≃ₐ[ℚ] A_Q := htQ.aevalEquiv
  let Q : ℕ → MvPolynomial (Fin n) ℚ := fun d ↦ e_PA.symm (P.coeff d)
  obtain ⟨D_all, Z, hD_pos, hZ⟩ := clear_denominators_mvPolynomial_family (P.natDegree + 1) Q
  let H : MvPolynomial (Option (Fin n)) ℤ :=
    ∑ d ∈ Finset.range (P.natDegree + 1),
      MvPolynomial.rename some (Z d) * (MvPolynomial.X none) ^ d
  have hH_ne : H ≠ 0 := by
    intro hH0
    have hd_mem : P.natDegree ∈ Finset.range (P.natDegree + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_self _)
    have hopt := congrArg (fun R ↦ (MvPolynomial.optionEquivLeft ℤ (Fin n) R).coeff P.natDegree) hH0
    simp only [map_zero, Polynomial.coeff_zero] at hopt
    have hlhs : (MvPolynomial.optionEquivLeft ℤ (Fin n) H).coeff P.natDegree = Z P.natDegree := by
      dsimp [H]
      rw [map_sum]
      change (Polynomial.lcoeff (MvPolynomial (Fin n) ℤ) P.natDegree)
        (∑ x_d ∈ Finset.range (P.natDegree + 1),
          (MvPolynomial.optionEquivLeft ℤ (Fin n))
            (MvPolynomial.rename some (Z x_d) * MvPolynomial.X none ^ x_d)) = Z P.natDegree
      rw [map_sum]
      rw [Finset.sum_eq_single P.natDegree]
      · change ((MvPolynomial.optionEquivLeft ℤ (Fin n))
            (MvPolynomial.rename some (Z P.natDegree) *
              MvPolynomial.X none ^ P.natDegree)).coeff P.natDegree = Z P.natDegree
        simp only [map_mul, map_pow, optionEquivLeft_rename_some,
          MvPolynomial.optionEquivLeft_X_none, Polynomial.coeff_C_mul_X_pow, ↓reduceIte]
      · intro d _ hd_ne
        have hd_ne' : P.natDegree ≠ d := hd_ne.symm
        change ((MvPolynomial.optionEquivLeft ℤ (Fin n))
            (MvPolynomial.rename some (Z d) *
              MvPolynomial.X none ^ d)).coeff P.natDegree = 0
        simp only [map_mul, map_pow, optionEquivLeft_rename_some,
          MvPolynomial.optionEquivLeft_X_none, Polynomial.coeff_C_mul_X_pow, hd_ne', ↓reduceIte]
      · intro hnot
        exact False.elim (hnot hd_mem)
    rw [hlhs] at hopt
    have hZd_map := hZ P.natDegree hd_mem
    rw [hopt, map_zero] at hZd_map
    have hD_rat_ne : (D_all : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
    have hQd0 : Q P.natDegree = 0 := (smul_eq_zero.mp hZd_map.symm).resolve_left hD_rat_ne
    have hcoeff0 : P.coeff P.natDegree = 0 := by
      have := congrArg e_PA hQd0
      simpa [Q] using this
    exact Polynomial.leadingCoeff_ne_zero.mpr hP_ne hcoeff0
  have hH_ev : MvPolynomial.aeval (fun opt : Option (Fin n) ↦ opt.elim x t) H = 0 := by
    dsimp [H]
    rw [map_sum]
    have hsum_eq : ∑ d ∈ Finset.range (P.natDegree + 1),
        (MvPolynomial.aeval (fun opt : Option (Fin n) ↦ opt.elim x t))
          (MvPolynomial.rename some (Z d) * (MvPolynomial.X none) ^ d) =
        (D_all : K) * ∑ d ∈ Finset.range (P.natDegree + 1), (P.coeff d : K) * x ^ d := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      rw [map_mul, map_pow, MvPolynomial.aeval_rename, MvPolynomial.aeval_X]
      have hcomp : (fun opt : Option (Fin n) ↦ opt.elim x t) ∘ some = t := rfl
      rw [hcomp]
      have hZ_rat : (MvPolynomial.aeval t (Z d) : K) =
          MvPolynomial.aeval t (MvPolynomial.map (Int.castRingHom ℚ) (Z d)) := by
        have hst : IsScalarTower ℤ ℚ K := IsScalarTower.of_algebraMap_eq' (RingHom.ext_int _ _)
        symm
        exact MvPolynomial.aeval_map_algebraMap ℚ t (Z d)
      rw [hZ_rat, hZ d hd, map_smul]
      have hQd_eval : MvPolynomial.aeval t (Q d) = (P.coeff d : K) := by
        change (htQ.aevalEquiv (e_PA.symm (P.coeff d)) : K) = (P.coeff d : K)
        simp [e_PA]
      rw [hQd_eval]
      change ((D_all : ℚ) • (P.coeff d : K)) * x ^ d = (D_all : K) * ((P.coeff d : K) * x ^ d)
      rw [Rat.smul_def, Rat.cast_natCast, mul_assoc]
    rw [hsum_eq]
    have hP_sum : ∑ d ∈ Finset.range (P.natDegree + 1), (P.coeff d : K) * x ^ d = 0 := by
      simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range] using hP_ev
    rw [hP_sum, mul_zero]
  refine ⟨polySizeThreshold H, fun g hg ↦ ⟨H, hH_ne, bounded_of_polySizeThreshold_le H hg, hH_ev⟩⟩

/-- When `θ` generates `k` over `ℚ` and `X b ∉ V.ideal`, every element `x : V.functionField` is an
integer polynomial quotient `a(w) / b(w)` (`b(w) ≠ 0`), hence satisfies `QuotOfSize g w x` for all
`g` above an explicit threshold. -/
lemma exists_quotOfSize_of_primitive_and_relevant {k : Type} [Field k] [NumberField k]
    (V : ProjVariety k) (θ : k) (hθ : IntermediateField.adjoin ℚ ({θ} : Set k) = ⊤)
    {b : Fin (V.M + 1)} (hb : X b ∉ V.ideal) (x : V.functionField) :
    ∃ g₀ : ℕ, ∀ g, g₀ ≤ g → QuotOfSize g (indeterminateValues V θ hb) x := by
  let w := indeterminateValues V θ hb
  let evZ : MvPolynomial (Option (Fin (V.M + 1))) ℤ →+* V.functionField :=
    MvPolynomial.eval₂Hom (Int.castRingHom V.functionField) w
  let IsIntQuot : V.functionField → Prop := fun z ↦
    ∃ a q : MvPolynomial (Option (Fin (V.M + 1))) ℤ,
      evZ q ≠ 0 ∧ evZ q * z = evZ a
  let F_quot : Subfield V.functionField :=
    { carrier := {z | IsIntQuot z}
      zero_mem' := ⟨0, 1, by simp [evZ], by simp [evZ]⟩
      one_mem' := ⟨1, 1, by simp [evZ], by simp [evZ]⟩
      add_mem' := by
        rintro z₁ z₂ ⟨a₁, q₁, hq₁, h₁⟩ ⟨a₂, q₂, hq₂, h₂⟩
        refine ⟨a₁ * q₂ + a₂ * q₁, q₁ * q₂, by simp [hq₁, hq₂], ?_⟩
        simp only [map_mul, map_add]
        calc (evZ q₁ * evZ q₂) * (z₁ + z₂)
            = (evZ q₁ * z₁) * evZ q₂ + evZ q₁ * (evZ q₂ * z₂) := by ring
          _ = evZ a₁ * evZ q₂ + evZ a₂ * evZ q₁ := by
              rw [h₁, h₂]
              ring
      neg_mem' := by
        rintro z ⟨a, q, hq, h⟩
        refine ⟨-a, q, hq, ?_⟩
        simp only [map_neg]
        rw [mul_neg, h]
      mul_mem' := by
        rintro z₁ z₂ ⟨a₁, q₁, hq₁, h₁⟩ ⟨a₂, q₂, hq₂, h₂⟩
        refine ⟨a₁ * a₂, q₁ * q₂, by simp [hq₁, hq₂], ?_⟩
        simp only [map_mul]
        calc (evZ q₁ * evZ q₂) * (z₁ * z₂)
            = (evZ q₁ * z₁) * (evZ q₂ * z₂) := by ring
          _ = evZ a₁ * evZ a₂ := by rw [h₁, h₂]
      inv_mem' := by
        rintro z ⟨a, q, hq, h⟩
        by_cases hz : z = 0
        · rw [hz, inv_zero]
          exact ⟨0, 1, by simp [evZ], by simp [evZ]⟩
        · have ha_ne : evZ a ≠ 0 := by
            rw [← h]
            exact mul_ne_zero hq hz
          refine ⟨q, a, ha_ne, ?_⟩
          rw [← h, mul_assoc, mul_inv_cancel₀ hz, mul_one] }
  have hw_mem : ∀ o : Option (Fin (V.M + 1)), w o ∈ F_quot := fun o ↦
    ⟨MvPolynomial.X o, 1, by simp [evZ], by simp [evZ]⟩
  have hst : IsScalarTower ℚ k V.functionField := isScalarTower_rat k V.functionField
  let F_k : IntermediateField ℚ k :=
    { F_quot.comap (algebraMap k V.functionField) with
      algebraMap_mem' := fun r ↦ by
        change algebraMap k V.functionField (algebraMap ℚ k r) ∈ F_quot
        rw [← IsScalarTower.algebraMap_apply ℚ k V.functionField]
        change (r : V.functionField) ∈ F_quot
        rw [← Rat.num_div_den r]
        push_cast
        exact F_quot.div_mem (intCast_mem F_quot r.num) (natCast_mem F_quot r.den) }
  have hθ_mem : θ ∈ F_k := hw_mem none
  have hFk_top : F_k = ⊤ :=
    top_unique (hθ ▸ IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hθ_mem))
  have hk_mem : ∀ c : k, algebraMap k V.functionField c ∈ F_quot := fun c ↦ by
    have : c ∈ F_k := hFk_top.symm ▸ trivial
    exact this
  let F_K : IntermediateField k V.functionField :=
    { F_quot with algebraMap_mem' := hk_mem }
  have hu_le : IntermediateField.adjoin k
      (Set.range fun i : Fin (V.M + 1) ↦ indeterminateValues V θ hb (some i)) ≤ F_K := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact hw_mem (some i)
  rw [adjoin_indeterminateValues_some_eq_top V θ hb] at hu_le
  have hx_mem : x ∈ F_quot := hu_le (trivial : x ∈ (⊤ : IntermediateField k V.functionField))
  rcases hx_mem with ⟨a, q, hq_ne, hqx⟩
  refine ⟨max (polySizeThreshold a) (polySizeThreshold q), fun g hg ↦ ?_⟩
  exact ⟨a, q, bounded_of_polySizeThreshold_le a ((le_max_left _ _).trans hg),
    bounded_of_polySizeThreshold_le q ((le_max_right _ _).trans hg), hq_ne, hqx⟩

/-! ### Step 4: Kähler Basis, `PluriForm` 1-Dimensionality, & Unconditional `SizedDataExist` -/

open scoped IntermediateField.algebraAdjoinAdjoin in
/-- Any transcendence basis `s : ι → K` over `k` in characteristic zero induces a `K`-basis
`i ↦ D k K (s i)` of `Ω[K⁄k]`. -/
noncomputable def kaehlerBasisOfTranscendenceBasis {k K ι : Type*} [Field k] [Field K]
    [CharZero K] [Algebra k K] (s : ι → K) (hs : IsTranscendenceBasis k s) :
    Module.Basis ι K Ω[K⁄k] :=
  let A_s := Algebra.adjoin k (Set.range s)
  let E := IntermediateField.adjoin k (Set.range s)
  let e_PA : MvPolynomial ι k ≃ₐ[k] A_s := hs.1.aevalEquiv
  let algPA : Algebra (MvPolynomial ι k) A_s := e_PA.toAlgHom.toRingHom.toAlgebra
  have _hst_kPA : @IsScalarTower k (MvPolynomial ι k) A_s _ algPA.toSMul _ :=
    letI := algPA
    IsScalarTower.of_algebraMap_eq fun c ↦ (e_PA.commutes c).symm
  letI := algPA
  let e_self : MvPolynomial ι k ≃ₐ[MvPolynomial ι k] A_s :=
    { e_PA.toRingEquiv with commutes' := fun _ ↦ rfl }
  have _het_PA : Algebra.FormallyEtale (MvPolynomial ι k) A_s :=
    Algebra.FormallyEtale.of_equiv e_self
  let B_A : Module.Basis ι A_s Ω[A_s⁄k] :=
    ((KaehlerDifferential.mvPolynomialBasis k ι).baseChange A_s).map
      (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k (MvPolynomial ι k) A_s)
  have _het_AE : Algebra.FormallyEtale A_s E :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors A_s)
  have _halg_EK : Algebra.IsAlgebraic E K := hs.isAlgebraic_field
  have _hint_EK : Algebra.IsIntegral E K := inferInstance
  have _hsep_EK : Algebra.IsSeparable E K := Algebra.IsSeparable.of_integral E K
  have _het_EK : Algebra.FormallyEtale E K := Algebra.FormallyEtale.of_isSeparable E K
  have _het_AK : Algebra.FormallyEtale A_s K := Algebra.FormallyEtale.comp A_s E K
  (B_A.baseChange K).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k A_s K)

open scoped IntermediateField.algebraAdjoinAdjoin in
/-- Basis vectors of `kaehlerBasisOfTranscendenceBasis` are `KaehlerDifferential.D k K (s i)`. -/
lemma kaehlerBasisOfTranscendenceBasis_apply {k K ι : Type*} [Field k] [Field K]
    [CharZero K] [Algebra k K] (s : ι → K) (hs : IsTranscendenceBasis k s) (i : ι) :
    kaehlerBasisOfTranscendenceBasis s hs i = KaehlerDifferential.D k K (s i) := by
  have hmv : KaehlerDifferential.mvPolynomialBasis k ι i =
      KaehlerDifferential.D k (MvPolynomial ι k) (MvPolynomial.X i) := by
    have h1 := KaehlerDifferential.mvPolynomialBasis_repr_symm_single k ι i (1 : MvPolynomial ι k)
    rw [one_smul] at h1
    exact h1
  unfold kaehlerBasisOfTranscendenceBasis
  dsimp only [Module.Basis.map_apply]
  rw [Module.Basis.baseChange_apply, Module.Basis.map_apply, Module.Basis.baseChange_apply, hmv,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
    KaehlerDifferential.mapBaseChange_tmul, one_smul,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
    KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D,
    KaehlerDifferential.map_D]
  congr 1
  change (hs.1.aevalEquiv (MvPolynomial.X i) : K) = s i
  simp

/-- When `t : Fin n → K` is a transcendence basis of `K / k` in characteristic zero, the top
exterior power `⋀[K]^n Ω[K⁄k]` is spanned over `K` by `wedgeD k n t`. -/
lemma wedgeD_span_eq_top {k K : Type} [Field k] [Field K] [CharZero K] [Algebra k K]
    {n : ℕ} (t : Fin n → K) (ht : IsTranscendenceBasis k t) :
    Submodule.span K ({wedgeD k n t} : Set (⋀[K]^n (Ω[K⁄k]))) = ⊤ := by
  classical
  let d : Fin n → Ω[K⁄k] := fun l ↦ KaehlerDifferential.D k K (t l)
  have hd_eq : (kaehlerBasisOfTranscendenceBasis t ht : Fin n → Ω[K⁄k]) = d := by
    funext l
    exact kaehlerBasisOfTranscendenceBasis_apply t ht l
  have hspan_d : Submodule.span K (Set.range d) = ⊤ := by
    rw [← hd_eq]
    exact (kaehlerBasisOfTranscendenceBasis t ht).span_eq
  have hspan_ext := exteriorPower.ιMulti_span_of_span K n (Ω[K⁄k]) hspan_d
  apply top_unique
  rw [← hspan_ext, Submodule.span_le]
  rintro _ ⟨a, ha, rfl⟩
  let α : Fin n → Fin n := fun i ↦ (ha (Set.mem_range_self i)).choose
  have hα : ∀ i : Fin n, d (α i) = a i := fun i ↦ (ha (Set.mem_range_self i)).choose_spec
  by_cases hinj : Function.Injective α
  · let σ : Equiv.Perm (Fin n) := Equiv.ofBijective α (Finite.injective_iff_bijective.mp hinj)
    have ha_comp : a = d ∘ σ := by
      funext i
      exact (hα i).symm
    rw [ha_comp, AlternatingMap.map_perm]
    change (σ.sign : ℤ) • wedgeD k n t ∈ Submodule.span K {wedgeD k n t}
    rw [← Int.cast_smul_eq_zsmul K (σ.sign : ℤ)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · simp only [Function.Injective, not_forall] at hinj
    rcases hinj with ⟨i, j, hij_eq, hij_ne⟩
    have haij : a i = a j := by rw [← hα i, ← hα j, hij_eq]
    have hzero : exteriorPower.ιMulti K n a = 0 :=
      (exteriorPower.ιMulti K n).map_eq_zero_of_eq a haij hij_ne
    rw [hzero]
    exact Submodule.zero_mem _

/-- Every pluricanonical form `η : PluriForm k K n m` is a `K`-scalar multiple of
`PiTensorProduct.tprod K (fun _ : Fin m ↦ wedgeD k n t)` whenever `IsTranscendenceBasis k t`. -/
lemma pluriForm_eq_smul_tprod_wedgeD {k K : Type} [Field k] [Field K] [CharZero K] [Algebra k K]
    {n m : ℕ} (t : Fin n → K) (ht : IsTranscendenceBasis k t) (η : PluriForm k K n m) :
    ∃ c : K, η = c •
      (PiTensorProduct.tprod K fun _ : Fin m ↦ wedgeD k n t : PluriForm k K n m) := by
  have hspan := wedgeD_span_eq_top t ht
  induction η using PiTensorProduct.induction_on' with
  | tprodCoeff r g =>
    have hg : ∀ e : Fin m, ∃ c : K, c • wedgeD k n t = g e := fun e ↦ by
      have hmem : g e ∈ Submodule.span K ({wedgeD k n t} : Set (⋀[K]^n (Ω[K⁄k]))) := by
        rw [hspan]
        trivial
      exact Submodule.mem_span_singleton.mp hmem
    choose c hc using hg
    refine ⟨r * ∏ e : Fin m, c e, ?_⟩
    rw [PiTensorProduct.tprodCoeff_eq_smul_tprod]
    have hge : g = fun e : Fin m ↦ c e • wedgeD k n t := funext fun e ↦ (hc e).symm
    rw [hge, MultilinearMap.map_smul_univ]
    simp [smul_smul]
  | add x y ihx ihy =>
    rcases ihx with ⟨cx, rfl⟩
    rcases ihy with ⟨cy, rfl⟩
    exact ⟨cx + cy, (add_smul cx cy _).symm⟩

/-- **Unconditional Proof of `BombieriLangHypersurface.SizedDataExist`:**
For every number field `k`, projective variety `V : ProjVariety k`, and dimension `n : ℕ` with
`IsGeneralType k V.functionField n`, there exist a primitive generator `θ : k`, a relevant
coordinate index `b`, a pluricanonical weight `m`, transcendence-basis coordinate indices `T`,
pluricanonical coefficients `f`, and a size threshold `g₀` satisfying all six sized-data
conditions uniformly for every `g ≥ g₀`. -/
theorem sizedDataExist : SizedDataExist := by
  classical
  intro k _ _ V n hgt
  have _ : Algebra.IsSeparable ℚ k := Algebra.IsSeparable.of_integral ℚ k
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element ℚ k
  obtain ⟨b, hb⟩ := V.relevant
  obtain ⟨T, hT⟩ := exists_coord_transcendenceBasis V θ hb hgt.1
  let w := indeterminateValues V θ hb
  let t : Fin n → V.functionField := fun l ↦ w (some (T l))
  have ht_Q : AlgebraicIndependent ℚ t := (algebraicIndependent_rat_iff_base t).mpr hT.1
  have _halg_Q : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range t)) V.functionField :=
    isAlgebraic_over_rat_adjoin_of_transcendenceBasis t hT
  rcases hgt.2 with ⟨m, ω₀, hω_indep, hω_reg⟩
  choose f hf using fun i : Fin (n + 1) ↦ pluriForm_eq_smul_tprod_wedgeD t hT (ω₀ i)
  have hω_eq : (fun i : Fin (n + 1) ↦
      f i • (PiTensorProduct.tprod V.functionField fun _ : Fin m ↦ wedgeD k n t :
        PluriForm k V.functionField n m)) = ω₀ :=
    funext fun i ↦ (hf i).symm
  have hbig : BigDivisorial k m t f := by
    let ω_f : Fin (n + 1) → PluriForm k V.functionField n m := fun i ↦
      f i • (PiTensorProduct.tprod V.functionField fun _ : Fin m ↦ wedgeD k n t :
        PluriForm k V.functionField n m)
    change IndependentRatios k n m ω_f ∧
      ∀ i (O : ValuationSubring V.functionField),
        IsDivisorial k n O → IsRegularOn k n m (O : Set V.functionField) (ω_f i)
    rw [show ω_f = ω₀ from hω_eq]
    exact ⟨hω_indep, hω_reg⟩
  choose g_alg hg_alg using fun o : Option (Fin (V.M + 1)) ↦
    exists_algOfSize_of_isAlgebraic t ht_Q (w o)
  choose g_quot hg_quot using fun i : Fin (n + 1) ↦
    exists_quotOfSize_of_primitive_and_relevant V θ hθ hb (f i)
  let g₀ : ℕ := max (V.M + m) (max (Finset.univ.sup g_alg) (Finset.univ.sup g_quot))
  refine ⟨θ, b, hb, m, T, f, g₀, fun g hg ↦ ?_⟩
  have hg1 : V.M + m ≤ g := (le_max_left _ _).trans hg
  have hg23 : max (Finset.univ.sup g_alg) (Finset.univ.sup g_quot) ≤ g :=
    (le_max_right _ _).trans hg
  have hg2 : Finset.univ.sup g_alg ≤ g := (le_max_left _ _).trans hg23
  have hg3 : Finset.univ.sup g_quot ≤ g := (le_max_right _ _).trans hg23
  refine ⟨hθ, hg1, ht_Q, fun o ↦ ?_, fun i ↦ ?_, hbig⟩
  · exact hg_alg o g ((Finset.le_sup (Finset.mem_univ o)).trans hg2)
  · exact hg_quot i g ((Finset.le_sup (Finset.mem_univ i)).trans hg3)

/-- Unconditional elimination of `SizedDataExist` from `BombieriLangHypersurface.Statement`. -/
theorem bombieriLangHypersurface_statement_iff :
    BombieriLangHypersurface.Statement ↔
      BombieriLangHypersurface.WithForms ∧ BombieriLangHypersurface.FromEquations :=
  ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, sizedDataExist⟩⟩

/-! ### Step 5: Cross-Archive `BombieriLangHypersurface → BombieriLangConjecture` Deductions -/

/-- Structural conversion of a `BombieriLangConjecture` projective variety to the identical
`BombieriLangHypersurface` projective variety, preserving `M`, `ideal`, and `functionField`
definitionally. -/
def toHypersurfaceVariety {k : Type} [Field k]
    (V : BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety k) :
    ProjVariety k where
  M := V.M
  ideal := V.ideal
  isPrime := V.isPrime
  homogeneous := V.homogeneous
  relevant := V.relevant

/-- `IsGeneralType` is preserved identically across `toHypersurfaceVariety`. -/
lemma isGeneralType_toHypersurfaceVariety_iff {k : Type} [Field k]
    (V : BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety k) (n : ℕ) :
    IsGeneralType k (toHypersurfaceVariety V).functionField n ↔
      BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.IsGeneralType k
        V.functionField n :=
  Iff.rfl

/-- Mapping an integer homogeneous hypersurface `Ψ ∉ V.ideal` vanishing on all `F`-points of `V`
along `Int.castRingHom k` establishes `V.PointsNotDense F`. -/
lemma pointsNotDense_of_int_hypersurface {k F : Type} [Field k] [Field F] [Algebra k F]
    (V : BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety k)
    (Ψ : MvPolynomial (Fin (V.M + 1)) ℤ) (e : ℕ) (hΨ_hom : Ψ.IsHomogeneous e)
    (hΨ_not_mem : MvPolynomial.map (Int.castRingHom k) Ψ ∉ V.ideal)
    (hΨ_vanish : ∀ x : Fin (V.M + 1) → F, (toHypersurfaceVariety V).IsPoint x →
      MvPolynomial.aeval x Ψ = 0) :
    V.PointsNotDense F := by
  refine ⟨MvPolynomial.map (Int.castRingHom k) Ψ, e, hΨ_hom.map (Int.castRingHom k),
    hΨ_not_mem, fun x hx ↦ ?_⟩
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
  have hcomp : (algebraMap k F).comp (Int.castRingHom k) = algebraMap ℤ F :=
    RingHom.ext_int _ _
  rw [hcomp, ← MvPolynomial.aeval_def]
  exact hΨ_vanish x hx

/-- **Cross-Archive Deduction from `DivisorialModels.OneHypersurface G`:**
For *any* growth function `G : ℕ → ℕ`, `OneHypersurface G` combined with our unconditional
`sizedDataExist` implies
`BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.BombieriLang`. -/
theorem bombieriLang_of_oneHypersurface {G : ℕ → ℕ}
    (hOne : BombieriLangHypersurface.Arithmetic.DivisorialModels.OneHypersurface G) :
    BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.BombieriLang := by
  intro k _ _ V n hn_pos hgt F _ _ _
  let V' : ProjVariety k := toHypersurfaceVariety V
  have hgt' : IsGeneralType k V'.functionField n :=
    (isGeneralType_toHypersurfaceVariety_iff V n).mpr hgt
  obtain ⟨θ, b, hb, m, T, f, g₀, hg₀⟩ := sizedDataExist k V' n hgt'
  obtain ⟨hθ, hMm, ht_Q, halg, hquot, hbig⟩ := hg₀ g₀ (le_refl g₀)
  obtain ⟨Ψ, e, hΨ_hom, _hΨ_bd, hΨ_not_mem, hΨ_vanish⟩ :=
    hOne g₀ k θ V' b hb n m T f hθ hMm ht_Q halg hquot hbig hn_pos
      (Module.finrank ℚ F) (NumberField.discr F).natAbs
  exact pointsNotDense_of_int_hypersurface V Ψ e hΨ_hom hΨ_not_mem fun x hx ↦
    hΨ_vanish F (le_refl _) (le_refl _) x hx

/-- `BombieriLangHypersurface.WithForms` unconditionally implies
`BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.BombieriLang`. -/
theorem bombieriLang_of_withForms (hWF : BombieriLangHypersurface.WithForms) :
    BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.BombieriLang :=
  bombieriLang_of_oneHypersurface hWF

/-- **Cross-Archive Deduction from `ProjectiveHeights.OneHypersurfaceOver G`:**
For *any* growth function `G : ℕ → ℕ`, `OneHypersurfaceOver G` combined with our unconditional
`sizedDataExist` implies
`BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.BombieriLang`. -/
theorem bombieriLang_of_oneHypersurfaceOver {G : ℕ → ℕ}
    (hOver : BombieriLangHypersurface.Arithmetic.ProjectiveHeights.OneHypersurfaceOver G) :
    BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.BombieriLang := by
  intro k _ _ V n hn_pos hgt F _ _ _
  let V' : ProjVariety k := toHypersurfaceVariety V
  have hgt' : IsGeneralType k V'.functionField n :=
    (isGeneralType_toHypersurfaceVariety_iff V n).mpr hgt
  obtain ⟨θ, b, hb, m, T, _f, g₀, hg₀⟩ := sizedDataExist k V' n hgt'
  obtain ⟨hθ, hMm, ht_Q, halg, _hquot, _hbig⟩ := hg₀ g₀ (le_refl g₀)
  have hM_le : V'.M ≤ g₀ := (Nat.le_add_right V'.M m).trans hMm
  obtain ⟨Ψ, e, hΨ_hom, _hΨ_bd, hΨ_not_mem, hΨ_vanish⟩ :=
    hOver g₀ k θ V' b hb n T hθ hM_le ht_Q halg hgt' hn_pos
      (Module.finrank ℚ F) (NumberField.discr F).natAbs
  exact pointsNotDense_of_int_hypersurface V Ψ e hΨ_hom hΨ_not_mem fun x hx ↦
    hΨ_vanish F (le_refl _) (le_refl _) x hx

/-- `BombieriLangHypersurface.FromEquations` unconditionally implies
`BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.BombieriLang`. -/
theorem bombieriLang_of_fromEquations (hFE : BombieriLangHypersurface.FromEquations) :
    BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.BombieriLang :=
  bombieriLang_of_oneHypersurfaceOver hFE.2

/-- Whenever `t` is `ℚ`-algebraically independent over a number field `k` and every affine
coordinate ratio `w (some i)` satisfies `AlgOfSize g t (w (some i))`, `t` is automatically a
transcendence basis of `V.functionField` over `k` (establishing `HasTrdeg k V.functionField n`). -/
lemma isTranscendenceBasis_of_algOfSize_coords {g n : ℕ} {k : Type} [Field k] [NumberField k]
    (V : ProjVariety k) (θ : k) {b : Fin (V.M + 1)} (hb : X b ∉ V.ideal)
    (T : Fin n → Fin (V.M + 1))
    (htQ : AlgebraicIndependent ℚ (fun l ↦ indeterminateValues V θ hb (some (T l))))
    (halg : ∀ o : Option (Fin (V.M + 1)),
      AlgOfSize g (fun l ↦ indeterminateValues V θ hb (some (T l)))
        (indeterminateValues V θ hb o)) :
    IsTranscendenceBasis k (fun l ↦ indeterminateValues V θ hb (some (T l))) := by
  let w := indeterminateValues V θ hb
  let t : Fin n → V.functionField := fun l ↦ w (some (T l))
  have htk : AlgebraicIndependent k t := (algebraicIndependent_rat_iff_base t).mp htQ
  rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
  refine ⟨htk, ?_⟩
  let A_t : Subalgebra k V.functionField := Algebra.adjoin k (Set.range t)
  let E_t : IntermediateField k V.functionField := IntermediateField.adjoin k (Set.range t)
  have hu_alg : ∀ i : Fin (V.M + 1), IsAlgebraic A_t (w (some i)) := fun i ↦ by
    rcases halg (some i) with ⟨H, hH_ne, _hH_bd, hH_ev⟩
    let H_k : MvPolynomial (Option (Fin n)) k := MvPolynomial.map (Int.castRingHom k) H
    have hHk_ne : H_k ≠ 0 := by
      intro h0
      have hinj : Function.Injective (Int.castRingHom k) := Int.cast_injective
      exact hH_ne (MvPolynomial.map_injective (Int.castRingHom k) hinj (by simpa [H_k] using h0))
    let P_mv : Polynomial (MvPolynomial (Fin n) k) := MvPolynomial.optionEquivLeft k (Fin n) H_k
    have hPmv_ne : P_mv ≠ 0 := by
      intro h0
      exact hHk_ne ((MvPolynomial.optionEquivLeft k (Fin n)).injective (by simpa [P_mv] using h0))
    let φ_t : MvPolynomial (Fin n) k →+* A_t := htk.aevalEquiv.toAlgHom.toRingHom
    have hφ_inj : Function.Injective φ_t := htk.aevalEquiv.injective
    let P_A : Polynomial A_t := P_mv.map φ_t
    have hPA_ne : P_A ≠ 0 := (Polynomial.map_ne_zero_iff hφ_inj).mpr hPmv_ne
    refine ⟨P_A, hPA_ne, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hcomp : (algebraMap A_t V.functionField).comp φ_t =
        (MvPolynomial.aeval t : MvPolynomial (Fin n) k →ₐ[k] V.functionField).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c
        change (htk.aevalEquiv (MvPolynomial.C c) : V.functionField) =
          MvPolynomial.aeval t (MvPolynomial.C c)
        simp
      · intro m_var
        change (htk.aevalEquiv (MvPolynomial.X m_var) : V.functionField) =
          MvPolynomial.aeval t (MvPolynomial.X m_var)
        simp
    rw [hcomp]
    have hev_eq : Polynomial.eval₂
        (MvPolynomial.aeval t : MvPolynomial (Fin n) k →ₐ[k] V.functionField).toRingHom
        (w (some i)) P_mv =
        MvPolynomial.aeval (fun opt : Option (Fin n) ↦ opt.elim (w (some i)) t) H_k := by
      dsimp [P_mv]
      induction H_k using MvPolynomial.induction_on with
      | C c =>
        simp [MvPolynomial.optionEquivLeft_C]
      | add R₁ R₂ ih₁ ih₂ =>
        simp [map_add, Polynomial.eval₂_add, ih₁, ih₂]
      | mul_X R opt ih =>
        cases opt with
        | none =>
          simp [map_mul, MvPolynomial.optionEquivLeft_X_none, Polynomial.eval₂_mul, ih]
        | some l =>
          simp [map_mul, MvPolynomial.optionEquivLeft_X_some, Polynomial.eval₂_mul, ih]
    rw [hev_eq]
    have hmap_Z : MvPolynomial.aeval (fun opt : Option (Fin n) ↦ opt.elim (w (some i)) t) H_k =
        @MvPolynomial.aeval ℤ V.functionField (Option (Fin n)) _ _
          (Ring.toIntAlgebra V.functionField)
          (fun opt : Option (Fin n) ↦ opt.elim (w (some i)) t) H := by
      simp only [H_k, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
      congr 1
      exact RingHom.ext_int _ _
    rw [hmap_Z, hH_ev]
  open scoped IntermediateField.algebraAdjoinAdjoin in
  have halg_At_Et : Algebra.IsAlgebraic A_t E_t := isAlgebraic_of_isFractionRing A_t E_t
  let E_all : IntermediateField E_t V.functionField :=
    IntermediateField.adjoin E_t (Set.range fun i : Fin (V.M + 1) ↦ w (some i))
  have halg_Et_Eall : Algebra.IsAlgebraic E_t E_all := by
    apply IntermediateField.isAlgebraic_adjoin
    rintro _ ⟨i, rfl⟩
    obtain ⟨P, hP_ne, hP_ev⟩ := hu_alg i
    let ι : A_t →+* E_t :=
      { toFun := fun a ↦ ⟨a.1, by
          have hsub : (A_t : Set V.functionField) ⊆ (E_t : Set V.functionField) :=
            Algebra.adjoin_le fun z hz ↦ IntermediateField.subset_adjoin k (Set.range t) hz
          exact hsub a.2⟩
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
    have hι_inj : Function.Injective ι :=
      fun a₁ a₂ h ↦ Subtype.ext (congrArg (fun z : E_t ↦ z.1) h)
    have halg_i : IsAlgebraic E_t (w (some i)) := by
      refine ⟨P.map ι, (Polynomial.map_ne_zero_iff hι_inj).mpr hP_ne, ?_⟩
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have hcomp : (algebraMap E_t V.functionField).comp ι = algebraMap A_t V.functionField := by
        ext a
        rfl
      rw [hcomp]
      exact hP_ev
    exact isAlgebraic_iff_isIntegral.mp halg_i
  have hEall_top : ∀ z : V.functionField, z ∈ E_all := by
    intro z
    let E_k_all : IntermediateField k V.functionField :=
      { E_all.toSubfield with
        algebraMap_mem' := fun c ↦
          E_all.algebraMap_mem ⟨algebraMap k V.functionField c, E_t.algebraMap_mem c⟩ }
    have hle : IntermediateField.adjoin k
        (Set.range fun i : Fin (V.M + 1) ↦ w (some i)) ≤ E_k_all := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      exact IntermediateField.subset_adjoin E_t _ ⟨i, rfl⟩
    rw [adjoin_indeterminateValues_some_eq_top V θ hb] at hle
    exact hle (trivial : z ∈ (⊤ : IntermediateField k V.functionField))
  have halg_Eall_K : Algebra.IsAlgebraic E_all V.functionField := by
    refine ⟨fun z ↦ ?_⟩
    let z_E : E_all := ⟨z, hEall_top z⟩
    refine ⟨Polynomial.X - Polynomial.C z_E, Polynomial.X_sub_C_ne_zero z_E, ?_⟩
    simp [z_E]
  have _ : Algebra.IsAlgebraic A_t E_t := halg_At_Et
  have _ : Algebra.IsAlgebraic E_t E_all := halg_Et_Eall
  have _ : Algebra.IsAlgebraic E_all V.functionField := halg_Eall_K
  have _ : Algebra.IsAlgebraic E_t V.functionField :=
    Algebra.IsAlgebraic.trans E_t E_all V.functionField
  exact Algebra.IsAlgebraic.trans A_t E_t V.functionField

/-- **Cross-Archive Deduction `ProjectiveHeights.GeneralOver G → BombieriLangWith G`:**
For *any* growth function `G : ℕ → ℕ`,
`BombieriLangHypersurface.Arithmetic.ProjectiveHeights.GeneralOver G` implies
`BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.BombieriLangWith G`. -/
theorem bombieriLangWith_of_generalOver {G : ℕ → ℕ}
    (hGen : BombieriLangHypersurface.Arithmetic.ProjectiveHeights.GeneralOver G) :
    BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.BombieriLangWith G := by
  intro g k _ _ θ V b hb n m T f _w _t hθ hMm htQ halg _hquot hbig F _ _ _ x hx hxb
  let V' : ProjVariety k := toHypersurfaceVariety V
  have hM_le : V'.M ≤ g := (Nat.le_add_right V'.M m).trans hMm
  have halg' : ∀ o : Option (Fin (V'.M + 1)),
      AlgOfSize g (fun l ↦ indeterminateValues V' θ hb (some (T l)))
        (indeterminateValues V' θ hb o) := halg
  have htb : IsTranscendenceBasis k (fun l ↦ indeterminateValues V' θ hb (some (T l))) :=
    isTranscendenceBasis_of_algOfSize_coords V' θ hb T htQ halg'
  let f' : Fin (n + 1) → V'.functionField := f
  let ω' : Fin (n + 1) → PluriForm k V'.functionField n m := fun i ↦
    f' i • (PiTensorProduct.tprod V'.functionField
      (fun _ : Fin m ↦ wedgeD k n (fun l ↦ indeterminateValues V' θ hb (some (T l)))) :
      PluriForm k V'.functionField n m)
  have hgt' : IsGeneralType k V'.functionField n :=
    ⟨⟨fun l ↦ indeterminateValues V' θ hb (some (T l)), htb⟩, m, ω', hbig.1, hbig.2⟩
  rcases hGen g k θ V' b hb n T hθ hM_le htQ halg' hgt' F x hx with h0 | hexc | hht
  · exact False.elim (hxb h0)
  · exact Or.inl hexc
  · right
    have hd_pos : 0 < (Module.finrank ℚ F : ℝ) :=
      Nat.cast_pos.mpr Module.finrank_pos
    have hd_ge1 : (1 : ℝ) ≤ (Module.finrank ℚ F : ℝ) :=
      Nat.one_le_cast.mpr Module.finrank_pos
    have hdiscr_ne : NumberField.discr F ≠ 0 := NumberField.discr_ne_zero F
    have hdiscr_ge1 : (1 : ℝ) ≤ |(NumberField.discr F : ℝ)| := by
      have hint : (1 : ℤ) ≤ |NumberField.discr F| :=
        Int.one_le_abs hdiscr_ne
      exact_mod_cast hint
    have hlog_nn : 0 ≤ Real.log |(NumberField.discr F : ℝ)| :=
      Real.log_nonneg hdiscr_ge1
    have hrhs_nn : 0 ≤ (G (g + Module.finrank ℚ F) : ℝ) *
        (1 + Real.log |(NumberField.discr F : ℝ)|) :=
      mul_nonneg (Nat.cast_nonneg _) (by linarith)
    rw [div_le_iff₀ hd_pos]
    exact hht.trans (le_mul_of_one_le_right hrhs_nn hd_ge1)

/-- Monotonicity of `BombieriLangWith G` with respect to pointwise dominance `G₁ ≤ G₂`. -/
theorem bombieriLangWith_mono {G₁ G₂ : ℕ → ℕ} (hG : ∀ g, G₁ g ≤ G₂ g)
    (h1 : BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.BombieriLangWith G₁) :
    BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.BombieriLangWith G₂ := by
  intro g k _ _ θ V b hb n m T f _w _t hθ hMm htQ halg hquot hbig F _ _ _ x hx hxb
  rcases h1 g k θ V b hb n m T f hθ hMm htQ halg hquot hbig F x hx hxb with hexc | hht
  · left
    rcases hexc with ⟨H, hH_ne, hH_bd, hH_ev⟩
    exact ⟨H, hH_ne, ⟨hH_bd.1.trans (hG g),
      hH_bd.2.trans (Nat.pow_le_pow_right (by omega) (hG g))⟩, hH_ev⟩
  · right
    have hdiscr_ge1 : (1 : ℝ) ≤ |(NumberField.discr F : ℝ)| := by
      have hint : (1 : ℤ) ≤ |NumberField.discr F| :=
        Int.one_le_abs (NumberField.discr_ne_zero F)
      exact_mod_cast hint
    have hfactor_nn : 0 ≤ 1 + Real.log |(NumberField.discr F : ℝ)| := by
      linarith [Real.log_nonneg hdiscr_ge1]
    have hG_cast : (G₁ (g + Module.finrank ℚ F) : ℝ) ≤ (G₂ (g + Module.finrank ℚ F) : ℝ) :=
      Nat.cast_le.mpr (hG _)
    exact hht.trans (mul_le_mul_of_nonneg_right hG_cast hfactor_nn)

/-- `BombieriLangHypersurface.FromEquations` implies both qualitative `BombieriLang` and
effective `BombieriLangWith (fun g ↦ ack 19 (g + 6))`. -/
theorem fromEquations_imp_bombieriLang_and_with (hFE : BombieriLangHypersurface.FromEquations) :
    BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.BombieriLang ∧
      BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.BombieriLangWith
        (fun g ↦ ack 19 (g + 6)) :=
  ⟨bombieriLang_of_fromEquations hFE, bombieriLangWith_of_generalOver hFE.1⟩

/-- Combining `BombieriLangHypersurface.WithForms` (or `OneHypersurfaceOver`) with
`ProjectiveHeights.GeneralOver (fun g ↦ ack 17 (g + 5))` yields the full top-level conjunct
`BombieriLangConjecture.BombieriLangBound`. -/
theorem bombieriLangBound_of_withForms_and_generalOver
    (hWF : BombieriLangHypersurface.WithForms)
    (hGen : BombieriLangHypersurface.Arithmetic.ProjectiveHeights.GeneralOver
      (fun g ↦ ack 17 (g + 5))) :
    BombieriLangConjecture.BombieriLangBound :=
  ⟨bombieriLang_of_withForms hWF, bombieriLangWith_of_generalOver hGen⟩

end ArithmeticJets.BombieriLangSizedData
