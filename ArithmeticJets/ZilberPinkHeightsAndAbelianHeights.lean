/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ArithmeticJets.ExplicitBounds
public import ArithmeticJets.ZilberPinkReductions
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Group.Abelian
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Over
public import Mathlib.Computability.Ackermann
public import Mathlib.Computability.Partrec
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.FractionalIdeal.Norm
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.RingTheory.RingHom.Smooth
public import Mathlib.Topology.KrullDimension

/-!
# Zilber–Pink Model-Height Reductions and Abelian/Semiabelian Height Bridges

This module preserves the exact specification definitions of `ZilberPinkHeights`
(`PureShimura`, `OptimalSubvarieties`, `MixedShimura`, `PureShimuraBounds`,
`MixedShimuraBounds`, `MixedShimuraBounds.Models`, and `Statement`) and `HeightConjecture`
(`Arithmetic.AbelianHeights`, `Neron`, `Dual`, `Semiabelian`, and `Statement`) without `sorry`
(leaving the open Zilber–Pink height bounds and Faltings–Bost–Künnemann abelian height conjectures
themselves open), and proves two unconditional theorem families:

1. **`ZilberPinkHeights` Monotonicity, Computability, and `ZilberPinkConjecture` Reductions:**
   - Upward parameter monotonicity of `PureShimuraBounds.Small`, `Index`, `SizeAtMost`,
     `CutOutOverIntegers`, and `ProjectiveModel`, and of `MixedShimuraBounds.HeightAtMost`,
     `Small`, `Index`, `Models.SizeAtMost`, `Models.AlgebraicOfSize`, `Models.CutOutOverIntegers`,
     and `Models.Model`.
   - Primitive recursiveness and computability of `iteratedTower`, `towerBound`,
     `PureShimuraBounds.ackermannBound`, its 12-fold iterate `(b, s) ↦ ackermannBound^[12] (b + s)`,
     and `MixedShimuraBounds.Models.ackermannBound`.
   - Exact structural bridge `ZilberPinkHeights.PureShimura` ↔ `ZilberPinkConjecture.PureShimura`
     proving `ZilberPinkHeights.PureShimuraBounds.ModelHeights →`
     finiteness of `{W | Optimal L J₀ Γ V W}` for every closed locus (and every subvariety) `V`
     via `s := max s₀ 3`, `M := 3`, and `e := 1` (`modelHeights_imp_closed_optFinite`,
     `modelHeights_imp_pure_optFinite`), and under `PureShimura.WellDefined` deducing
     `ZilberPinkConjecture.PureShimura.AtypFinite` (`modelHeights_imp_pure_atypFinite`).
   - Unconditional Noetherian datum size witness `exists_small_datum` and arithmeticity bridge
     `Index.toArithmetic`, proving that for every `μ₀ ∈ periodPoints D` and `N > 0`,
     `MixedShimuraBounds.Models.Heights` produces an arithmetic level-`N` subgroup `Λ` and finite
     coordinate map `θ : (Fin n → ℂ) → κ → ℂ` (`[Fintype κ]`) for which every `Γ ≥ Λ` with
     `MixedShimura.Arithmetic D μ₀ Γ` (in particular `Γ = Λ`) has `{W | OptimalWithin D μ₀ Γ V W}`
     finite for every `Closed` locus `V` cut out over the integers wrt `θ`
     (`heights_imp_exists_level_model_optFinite`).

2. **`HeightConjecture` Monotonicity, Computability, and Néron–Semiabelian Model-Independence:**
   - Upward monotonicity of `Neron.DegreeBelow`, `Neron.Eventually`, `Semiabelian.bounds`,
     `Semiabelian.StableHeightWith`, and `Dual.StableNeronHeightWith`, nonnegativity of the
     normalized bad-reduction and discriminant log factor (`conductorDiscrLog_nonneg`) with
     precision monotonicity (`forAllVarieties_mainTerm_antitone`), and primitive recursiveness /
     computability of `(g, n, d) ↦ ack 28 (g + n + d + 5)`.
   - Under `Semiabelian.DegreeIsStable`: for every regular `TopFormModel` and compositum base change
     admitting a semiabelian-reduction model `𝒢`, all models `𝒩₁, 𝒩₂ : SmoothModel A' (𝓞 L)`
     satisfying `𝒩ᵢ.IsNeron ∨ 𝒩ᵢ = 𝒢` share the identical `DegreeBelow` set
     `Set.Ici (stableHeight m)` (`degreeBelow_set_eq_Ici`, `degreeBelow_model_iff`), attaining
     their least element and `sInf` at `stableHeight m` (`isLeast_degreeBelow`,
     `sInf_degreeBelow_eq`), and `DegreeIsStable ∧ StableHeightWith C` implies the explicit
     Néron/semiabelian `DegreeBelow` upper bound across all base changes admitting semiabelian
     reduction (`degreeBelow_of_stable`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

/-! ## Shared Fixed-Slice Ackermann Primitive Recursiveness -/

namespace ArithmeticJets.AckermannPrimrec

/-- For every fixed level `m : ℕ`, the one-variable slice `ack m : ℕ → ℕ` is primitive recursive
(whereas the two-variable function `ack : ℕ → ℕ → ℕ` is `Computable₂` and not `Primrec₂`). -/
theorem primrec_ack_slice : ∀ m : ℕ, Primrec (ack m)
  | 0 => Primrec.succ.of_eq fun n ↦ (ack_zero n).symm
  | m + 1 => by
    have ih := primrec_ack_slice m
    refine (Primrec.nat_rec₁ (ack m 1) (ih.comp₂ Primrec₂.right)).of_eq ?_
    intro n
    induction n with
    | zero => exact (ack_succ_zero m).symm
    | succ k ihk =>
      dsimp only []
      rw [ihk, ← ack_succ_succ]

/-- Any fixed `k`-fold iterate `f^[k]` of a primitive recursive unary function `f : ℕ → ℕ` is
primitive recursive. -/
theorem primrec_iterate_const {f : ℕ → ℕ} (hf : Primrec f) : ∀ k : ℕ, Primrec (f^[k])
  | 0 => Primrec.id
  | k + 1 =>
    (hf.comp (primrec_iterate_const hf k)).of_eq fun a ↦ (Function.iterate_succ_apply' f k a).symm

end ArithmeticJets.AckermannPrimrec

/-! ## Part I: Verbatim `ZilberPinkHeights` Specification & `ZilberPinkConjecture` Bridges -/

noncomputable section

namespace ZilberPinkHeights

namespace PureShimura

open Matrix Complex

structure LieLattice (n : ℕ) where
  c : Fin n → Matrix (Fin n) (Fin n) ℤ
  alt : ∀ i j k, c i k j = - c j k i
  jac : ∀ i j, c i * c j - c j * c i = ∑ k, c i k j • c k

variable {n : ℕ} (L : LieLattice n)

def adjointMatrix (R : Type) [CommRing R] (x : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  ∑ i, x i • (L.c i).map (Int.cast : ℤ → R)

def killingMatrix (R : Type) [CommRing R] : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => (((L.c i * L.c j).trace : ℤ) : R)

def periodPoints : Set (Fin n → ℝ) :=
  {J | adjointMatrix L ℝ J ^ 3 = - adjointMatrix L ℝ J ∧
    (-(killingMatrix L ℝ * (1 + (2 : ℝ) • adjointMatrix L ℝ J ^ 2))).PosDef}

variable (J₀ : Fin n → ℝ)

def hermitianDomain : Set (Fin n → ℝ) := connectedComponentIn (periodPoints L) J₀

def complexDimension : ℕ := (adjointMatrix L ℝ J₀).rank / 2

abbrev FrameMatrix := Fin n → Fin (complexDimension L J₀) → ℂ

def IsFrame (J : Fin n → ℝ) (B : FrameMatrix L J₀) : Prop :=
  J ∈ hermitianDomain L J₀ ∧
    (adjointMatrix L ℝ J).map ofReal * Matrix.of B = I • Matrix.of B ∧
    (Matrix.of B).rank = complexDimension L J₀

def arithmeticAction (γ : GL (Fin n) ℤ) (J : Fin n → ℝ) : Fin n → ℝ :=
  (γ.1.map (Int.cast : ℤ → ℝ)) *ᵥ J

def IsAut (γ : GL (Fin n) ℤ) : Prop :=
  (∀ x, γ.1 * adjointMatrix L ℤ x = adjointMatrix L ℤ (γ.1 *ᵥ x) * γ.1) ∧
    arithmeticAction γ '' hermitianDomain L J₀ = hermitianDomain L J₀

variable (Γ : Subgroup (GL (Fin n) ℤ))

structure IsForm (k : ℕ) (f : FrameMatrix L J₀ → ℂ) : Prop where
  holo : AnalyticOn ℂ f {B | ∃ J, IsFrame L J₀ J B}
  wt : ∀ J B, IsFrame L J₀ J B →
    ∀ g : Matrix (Fin (complexDimension L J₀)) (Fin (complexDimension L J₀)) ℂ, g.det ≠ 0 →
      f (Matrix.of B * g) * g.det ^ k = f B
  inv : ∀ γ ∈ Γ, ∀ J B, IsFrame L J₀ J B →
    f (γ.1.map (Int.cast : ℤ → ℂ) * Matrix.of B) = f B
  bdd : ∃ C : ℝ, ∀ J B, IsFrame L J₀ J B →
    ‖f B‖ ^ 2 * ‖((Matrix.of B)ᴴ * killingMatrix L ℂ * Matrix.of B).det‖ ^ k ≤ C

def Closed (W : Set (Fin n → ℝ)) : Prop :=
  ∃ T : Set (FrameMatrix L J₀ → ℂ), (∀ f ∈ T, ∃ k, IsForm L J₀ Γ k f) ∧
    W = {J ∈ hermitianDomain L J₀ | ∀ f ∈ T, ∀ B, IsFrame L J₀ J B → f B = 0}

def Subvariety (W : Set (Fin n → ℝ)) : Prop :=
  Closed L J₀ Γ W ∧ W.Nonempty ∧
    ∀ A B, Closed L J₀ Γ A → Closed L J₀ Γ B → W ⊆ A ∪ B → W ⊆ A ∨ W ⊆ B

def chains (W : Set (Fin n → ℝ)) : Set ℕ :=
  {m | ∃ c : Fin (m + 1) → Set (Fin n → ℝ),
    StrictMono c ∧ ∀ i, Subvariety L J₀ Γ (c i) ∧ c i ⊆ W}

def krullDimension (W : Set (Fin n → ℝ)) : ℕ := sSup (chains L J₀ Γ W)

def domain (U : Submodule ℚ (Fin n → ℚ)) : Set (Fin n → ℝ) :=
  {J ∈ hermitianDomain L J₀ |
    J ∈ Submodule.span ℝ ((fun (x : Fin n → ℚ) (i : Fin n) => (x i : ℝ)) '' (U : Set (Fin n → ℚ)))}

def Special (S : Set (Fin n → ℝ)) : Prop :=
  ∃ U : Submodule ℚ (Fin n → ℚ), (∀ x ∈ U, ∀ y ∈ U, adjointMatrix L ℚ x *ᵥ y ∈ U) ∧
    (domain L J₀ U).Nonempty ∧
    S = {J | ∃ γ ∈ Γ, ∃ J' ∈ domain L J₀ U, J = arithmeticAction γ J'}

def defect (W : Set (Fin n → ℝ)) : ℤ :=
  (sInf {m | ∃ S, Special L J₀ Γ S ∧ W ⊆ S ∧ krullDimension L J₀ Γ S = m} : ℕ) -
    (krullDimension L J₀ Γ W : ℤ)

def Optimal (V W : Set (Fin n → ℝ)) : Prop :=
  Subvariety L J₀ Γ W ∧ W ⊆ V ∧
    ∀ W', Subvariety L J₀ Γ W' → W ⊂ W' → W' ⊆ V → defect L J₀ Γ W < defect L J₀ Γ W'

end PureShimura

namespace OptimalSubvarieties

open Matrix Complex

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section

variable {A : Type} (X : Set A) (𝓕 : Set (A → ℂ)) (SpecialSet : Set A → Prop)

def Closed (W : Set A) : Prop := ∃ T ⊆ 𝓕, W = {p ∈ X | ∀ f ∈ T, f p = 0}

def Subvariety (W : Set A) : Prop :=
  Closed X 𝓕 W ∧ W.Nonempty ∧
    ∀ Y Z, Closed X 𝓕 Y → Closed X 𝓕 Z → W ⊆ Y ∪ Z → W ⊆ Y ∨ W ⊆ Z

def chains (W : Set A) : Set ℕ :=
  {n | ∃ c : Fin (n + 1) → Set A, StrictMono c ∧ ∀ i, Subvariety X 𝓕 (c i) ∧ c i ⊆ W}

def krullDimension (W : Set A) : ℕ := sSup (chains X 𝓕 W)

def defect (W : Set A) : ℤ :=
  (sInf {n | ∃ S, SpecialSet S ∧ W ⊆ S ∧ krullDimension X 𝓕 S = n} : ℕ) -
    (krullDimension X 𝓕 W : ℤ)

def Optimal (V W : Set A) : Prop :=
  Subvariety X 𝓕 W ∧ W ⊆ V ∧
    ∀ W', Subvariety X 𝓕 W' → W ⊂ W' → W' ⊆ V →
      defect X 𝓕 SpecialSet W < defect X 𝓕 SpecialSet W'

def hull (R : A → A → Prop) (D : Set A) : Set A := {q | ∃ p ∈ D, R p q}

end

def exponentialCharacter (t : ℂ) : ℂ := exp (2 * Real.pi * I * t)

def spanOver (K : Type) [Field K] {ι : Type} (B : Set (ι → ℚ)) : Submodule K (ι → K) :=
  Submodule.span K ((fun b i => (b i : K)) '' B)

end OptimalSubvarieties

namespace MixedShimura

open Matrix Complex PureShimura

variable {n : ℕ}

def cast (R : Type) [Field R] (x : Fin n → ℚ) : Fin n → R := fun i => (x i : R)

def gradedPart (L : LieLattice n) (w : Fin n → ℚ) (R : Type) [Field R] (k : ℕ) :
    Set (Fin n → R) :=
  {x | adjointMatrix L R (cast R w) *ᵥ x = (k : R) • x}

structure Datum (n : ℕ) where
  L : LieLattice n
  w : Fin n → ℚ
  u : Submodule ℚ (Fin n → ℚ)
  deg : adjointMatrix L ℚ w * (adjointMatrix L ℚ w - 1) * (adjointMatrix L ℚ w - 2) = 0
  cen : ∀ x ∈ gradedPart L w ℚ 0, x ⬝ᵥ killingMatrix L ℚ *ᵥ w = 0 →
    ∀ s ∈ gradedPart L w ℚ 2, adjointMatrix L ℚ x *ᵥ s = 0
  low : (u : Set (Fin n → ℚ)) ⊆ gradedPart L w ℚ 2

variable (D : Datum n)

def Pure (J : Fin n → ℝ) : Prop :=
  J ∈ gradedPart D.L D.w ℝ 0 ∧
  (∀ x ∈ gradedPart D.L D.w ℝ 0,
    (adjointMatrix D.L ℝ J ^ 3) *ᵥ x = -(adjointMatrix D.L ℝ J *ᵥ x) ∧
    (x ≠ 0 → x ⬝ᵥ killingMatrix D.L ℝ *ᵥ cast ℝ D.w = 0 →
      x ⬝ᵥ (killingMatrix D.L ℝ * (1 + (2 : ℝ) • adjointMatrix D.L ℝ J ^ 2)) *ᵥ x < 0)) ∧
  (∃ χ : Fin n → ℝ, ∀ v ∈ gradedPart D.L D.w ℝ 1,
    ((4 : ℝ) • adjointMatrix D.L ℝ J ^ 2) *ᵥ v = -v ∧
    (v ≠ 0 → 0 < χ ⬝ᵥ adjointMatrix D.L ℝ v *ᵥ adjointMatrix D.L ℝ J *ᵥ v)) ∧
  ∀ s ∈ gradedPart D.L D.w ℝ 2, adjointMatrix D.L ℝ J *ᵥ s = 0

def periodPoints : Set (Fin n → ℂ) :=
  {μ | ∃ J v s, Pure D J ∧ v ∈ gradedPart D.L D.w ℝ 1 ∧ s ∈ gradedPart D.L D.w ℂ 2 ∧
    μ = ((1 + adjointMatrix D.L ℂ s) *
      (1 + adjointMatrix D.L ℝ v + (2 : ℝ)⁻¹ • adjointMatrix D.L ℝ v ^ 2).map ofReal) *ᵥ
        fun i => -I * J i - D.w i / 2}

variable (μ₀ : Fin n → ℂ)

def hermitianDomain : Set (Fin n → ℂ) := connectedComponentIn (periodPoints D) μ₀

def complexDimension : ℕ := n - (adjointMatrix D.L ℂ μ₀ + 1).rank

abbrev FrameMatrix := Fin n → Fin (complexDimension D μ₀) → ℂ

def IsFrame (μ : Fin n → ℂ) (B : FrameMatrix D μ₀) : Prop :=
  μ ∈ hermitianDomain D μ₀ ∧
    (adjointMatrix D.L ℂ μ)ᵀ * Matrix.of B = -Matrix.of B ∧
    (Matrix.of B).rank = complexDimension D μ₀

def IsAut (a : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  a.det ≠ 0 ∧
  (∀ x, a * adjointMatrix D.L ℝ x = adjointMatrix D.L ℝ (a *ᵥ x) * a) ∧
  (∀ s ∈ gradedPart D.L D.w ℝ 2, a *ᵥ s = s) ∧
  (fun μ => a.map ofReal *ᵥ μ) '' hermitianDomain D μ₀ = hermitianDomain D μ₀

def Arithmetic (Γ : Subgroup (GL (Fin n) ℤ)) : Prop :=
  (∀ γ ∈ Γ, IsAut D μ₀ (γ.1.map (Int.cast : ℤ → ℝ))) ∧
  ∃ T : Set (GL (Fin n) ℤ), T.Finite ∧
    ∀ γ : GL (Fin n) ℤ, IsAut D μ₀ (γ.1.map (Int.cast : ℤ → ℝ)) → ∃ t ∈ T, t⁻¹ * γ ∈ Γ

variable (Γ : Subgroup (GL (Fin n) ℤ))

structure IsForm (k : ℕ) (χ : Fin n → ℚ) (f : FrameMatrix D μ₀ → ℂ) : Prop where
  holo : AnalyticOn ℂ f {B | ∃ μ, IsFrame D μ₀ μ B}
  wt : ∀ μ B, IsFrame D μ₀ μ B →
    ∀ g : Matrix (Fin (complexDimension D μ₀)) (Fin (complexDimension D μ₀)) ℂ, g.det ≠ 0 →
      f (Matrix.of B * g) * g.det ^ k = f B
  inv : ∀ γ ∈ Γ, ∀ μ B, IsFrame D μ₀ μ B →
    f ((γ.1.map (Int.cast : ℤ → ℂ))ᵀ * Matrix.of B) = f B
  index : ∀ s ∈ gradedPart D.L D.w ℂ 2, ∀ μ B, IsFrame D μ₀ μ B →
    f ((1 + adjointMatrix D.L ℂ s)ᵀ * Matrix.of B) =
      OptimalSubvarieties.exponentialCharacter (cast ℂ χ ⬝ᵥ s) * f B
  bdd : ∀ μ B, IsFrame D μ₀ μ B → ∃ C : ℝ, ∀ a, IsAut D μ₀ a →
    ‖f ((a.map ofReal)ᵀ * Matrix.of B)‖ ≤ C

def forms : Set ((Fin n → ℂ) → ℂ) :=
  {F | ∃ (k : ℕ) (s : Finset (Fin n → ℚ)) (f : (Fin n → ℚ) → FrameMatrix D μ₀ → ℂ),
    (∀ χ ∈ s, IsForm D μ₀ Γ k χ (f χ) ∧ ∀ χ' ∈ s, ∀ x ∈ D.u, χ ⬝ᵥ x = χ' ⬝ᵥ x) ∧
      ∀ μ B, IsFrame D μ₀ μ B → (F μ = 0 ↔ ∑ χ ∈ s, f χ B = 0)}

def OrbitEquivalent (μ μ' : Fin n → ℂ) : Prop :=
  ∃ γ ∈ Γ, ∃ s ∈ OptimalSubvarieties.spanOver ℂ (D.u : Set (Fin n → ℚ)),
    μ' = (γ.1.map (Int.cast : ℤ → ℂ) * (1 + adjointMatrix D.L ℂ s)) *ᵥ μ

def domain (U : Submodule ℚ (Fin n → ℚ)) : Set (Fin n → ℂ) :=
  {μ ∈ hermitianDomain D μ₀ | μ ∈ OptimalSubvarieties.spanOver ℂ (U : Set (Fin n → ℚ))}

def Special (S : Set (Fin n → ℂ)) : Prop :=
  ∃ U : Submodule ℚ (Fin n → ℚ),
    (∀ x ∈ U, ∀ y ∈ U, adjointMatrix D.L ℚ x *ᵥ y ∈ U) ∧ D.u ≤ U ∧
    (domain D μ₀ U).Nonempty ∧ S = OptimalSubvarieties.hull (OrbitEquivalent D Γ) (domain D μ₀ U)

end MixedShimura

namespace PureShimuraBounds

open PureShimura MvPolynomial

def iteratedTower : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => 2 ^ iteratedTower k x

variable {n : ℕ} (L : LieLattice n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ))

def Small (s : ℕ) : Prop := n ≤ s ∧ ∀ i j k, |L.c i j k| ≤ s

def Index (s : ℕ) : Prop := (∀ γ ∈ Γ, IsAut L J₀ γ) ∧
  ∃ T : Finset (GL (Fin n) ℤ), T.card ≤ s ∧ ∀ γ, IsAut L J₀ γ → ∃ t ∈ T, t⁻¹ * γ ∈ Γ

def Comp (W Z : Set (Fin n → ℝ)) : Prop := Maximal (fun Y => Subvariety L J₀ Γ Y ∧ Y ⊆ Z) W

def congruenceSubgroup (M : ℕ) : Subgroup (GL (Fin n) ℤ) :=
  Subgroup.closure {γ | IsAut L J₀ γ ∧ ∀ i j, (M : ℤ) ∣ (γ.1 - 1) i j}

def SizeAtMost {κ : Type} (R : ℕ) (P : MvPolynomial κ ℤ) : Prop :=
  P.totalDegree ≤ R ∧ ∀ m, |P.coeff m| ≤ R

variable {r : ℕ} (θ : Fin r → FrameMatrix L J₀ → ℂ)

def cone (W : Set (Fin n → ℝ)) : Set (Fin r → ℂ) :=
  {x | ∃ J ∈ W, ∃ B, IsFrame L J₀ J B ∧ ∃ s : ℂ, s ≠ 0 ∧ x = fun i => s * θ i B}

def CutOutOverField (K : Set ℂ) (δ : ℝ) (V : Set (Fin n → ℝ)) : Prop :=
  ∃ 𝒢 : Set (MvPolynomial (Fin r) ℂ),
    (∀ P ∈ 𝒢, (P.totalDegree : ℝ) ≤ δ ∧ ∀ m, P.coeff m ∈ K) ∧
    V = {J ∈ hermitianDomain L J₀ | ∀ P ∈ 𝒢, ∀ x ∈ cone L J₀ θ {J}, eval x P = 0}

def FinitelyGeneratedOfDegree (D : ℕ) (K : IntermediateField ℚ ℂ) : Prop :=
  ∃ (m : ℕ) (t : Fin m → ℂ)
    (K₀ : IntermediateField (IntermediateField.adjoin ℚ (Set.range t)) ℂ),
    AlgebraicIndependent ℚ t ∧
      FiniteDimensional (IntermediateField.adjoin ℚ (Set.range t)) K₀ ∧
      Module.finrank (IntermediateField.adjoin ℚ (Set.range t)) K₀ ≤ D ∧
      K₀.restrictScalars ℚ = K

def ComplexityAtMost (ω : ℝ) (S : Set (Fin n → ℝ)) : Prop :=
  ∃ A : Set (Fin n → ℤ), (∀ a ∈ A, ∀ i, (|a i| : ℝ) ≤ ω) ∧
    let U := Submodule.span ℚ ((fun (a : Fin n → ℤ) i => (a i : ℚ)) '' A)
    (∀ x ∈ U, ∀ y ∈ U, Matrix.mulVec (adjointMatrix L ℚ x) y ∈ U) ∧
      S = {J | ∃ γ ∈ Γ, ∃ J' ∈ domain L J₀ U, J = arithmeticAction γ J'}

def FewOptimal (K : Set ℂ) (ω ω' : ℝ) (V : Set (Fin n → ℝ)) : Prop :=
  {W | Optimal L J₀ Γ V W}.Finite ∧ ({W | Optimal L J₀ Γ V W}.ncard : ℝ) ≤ ω ∧
    ∀ W, Optimal L J₀ Γ V W →
      (∃ Z, CutOutOverField L J₀ θ K ω Z ∧ Comp L J₀ Γ W Z) ∧
      ∃ S, IsLeast {S | Special L J₀ Γ S ∧ W ⊆ S} S ∧ ComplexityAtMost L J₀ Γ ω' S

def ackermannBound (s : ℕ) : ℕ := ack 20 (s + 9)

def towerBound (n κ δ e : ℕ) : ℕ := iteratedTower (n ^ 2 + 99) (δ + e + κ)

def ForAllData
    (P : ∀ {n : ℕ} (_ : LieLattice n) (_ : Fin n → ℝ) (_ _ : ℕ), Prop) : Prop :=
  ∀ (n : ℕ) (L : LieLattice n) (J₀ : Fin n → ℝ) (M s : ℕ),
    J₀ ∈ periodPoints L → Small L s → 0 < M → 3 ∣ M → M ≤ s → P L J₀ M s

end PureShimuraBounds

namespace PureShimuraBounds

open PureShimura MvPolynomial

variable {n : ℕ} (L : LieLattice n) (J₀ : Fin n → ℝ) {r : ℕ} (θ : Fin r → FrameMatrix L J₀ → ℂ)

def CutOutOverIntegers (b : ℕ) (S : Set (Fin n → ℝ)) : Prop :=
  ∃ η : ℂ,
    (∃ P : MvPolynomial Unit ℤ, P ≠ 0 ∧ SizeAtMost b P ∧ aeval (fun _ => η) P = 0) ∧
    ∃ 𝓔 : Set (MvPolynomial (Option (Fin r)) ℤ), (∀ P ∈ 𝓔, SizeAtMost b P) ∧
      S = {J ∈ hermitianDomain L J₀ |
        ∀ P ∈ 𝓔, ∀ x ∈ cone L J₀ θ {J}, aeval (fun o => o.elim η x) P = 0}

end PureShimuraBounds

namespace PureShimuraBounds

open PureShimura MvPolynomial

variable {n : ℕ} (L : LieLattice n) (J₀ : Fin n → ℝ) {r : ℕ} (θ : Fin r → FrameMatrix L J₀ → ℂ)
  (Γ : Subgroup (GL (Fin n) ℤ))

structure ProjectiveModel (R : ℕ) (ζ : ℂ) : Prop where
  card : r ≤ R
  form : ∃ k, 0 < k ∧ k ≤ R ∧ (∀ i, IsForm L J₀ Γ k (θ i)) ∧
    ∀ j f, IsForm L J₀ Γ (k * j) f →
      ∀ x ∈ cone L J₀ θ (hermitianDomain L J₀),
        ∃ (e : ℕ) (P Q : MvPolynomial (Fin r) ℂ),
          P.IsHomogeneous (e + j) ∧ Q.IsHomogeneous e ∧ eval x Q ≠ 0 ∧
            ∀ J B, IsFrame L J₀ J B → f B * eval (θ · B) Q = eval (θ · B) P
  ne : 0 ∉ cone L J₀ θ (hermitianDomain L J₀)
  sep : ∀ J ∈ hermitianDomain L J₀, ∀ J' ∈ hermitianDomain L J₀,
    cone L J₀ θ {J} = cone L J₀ θ {J'} → ∃ γ ∈ Γ, J' = arithmeticAction γ J
  alg : ∃ P : MvPolynomial Unit ℤ, P ≠ 0 ∧ SizeAtMost R P ∧ aeval (fun _ => ζ) P = 0
  eqn : ∃ 𝓔 𝓧 : Set (MvPolynomial (Option (Fin r)) ℤ),
    (∀ P ∈ 𝓔 ∪ 𝓧, SizeAtMost R P) ∧
    cone L J₀ θ (hermitianDomain L J₀) =
      {x | (∀ P ∈ 𝓔, aeval (fun o => o.elim ζ x) P = 0) ∧
        ∃ P ∈ 𝓧, aeval (fun o => o.elim ζ x) P ≠ 0}

def ModelBound (ζ : ℂ) (C : ℕ → ℕ → ℕ) (κ : ℕ) : Prop :=
  ∀ V, Closed L J₀ Γ V →
    (∃ (δ D : ℕ) (K : IntermediateField ℚ ℂ),
      FinitelyGeneratedOfDegree D K ∧ ζ ∈ K ∧ CutOutOverField L J₀ θ K δ V) ∧
    ∀ (δ D e : ℕ) (K : IntermediateField ℚ ℂ),
      0 < e → FinitelyGeneratedOfDegree D K → ζ ∈ K → CutOutOverField L J₀ θ K δ V →
        FewOptimal L J₀ Γ θ K (C δ e * (D : ℝ) ^ (1 / (e : ℝ))) ((C δ 1 * D : ℝ) ^ κ) V

end PureShimuraBounds

namespace PureShimuraBounds

open PureShimura MvPolynomial

variable {n : ℕ} (L : LieLattice n) (J₀ : Fin n → ℝ) {r : ℕ} (θ : Fin r → FrameMatrix L J₀ → ℂ)
  (Γ : Subgroup (GL (Fin n) ℤ))

def OptimalHeights (c : ℕ → ℕ) : Prop :=
  ∀ V, Closed L J₀ Γ V → ∀ b, CutOutOverIntegers L J₀ θ b V →
    {W | Optimal L J₀ Γ V W}.Finite ∧ {W | Optimal L J₀ Γ V W}.ncard ≤ c b ∧
    ∀ W, Optimal L J₀ Γ V W → CutOutOverIntegers L J₀ θ (c b) W ∧
      (krullDimension L J₀ Γ W = 0 → ∀ x ∈ cone L J₀ θ W, ∀ i j,
        ∃ P : MvPolynomial Unit ℤ, P ≠ 0 ∧ SizeAtMost (c b) P ∧
          aeval (fun _ => x i / x j) P = 0)

def ModelHeights : Prop :=
  ForAllData fun {n} L J₀ M s => ∀ Γ, Index L J₀ Γ s →
    ∃ (r : ℕ) (θ : Fin r → FrameMatrix L J₀ → ℂ), ∃ ζ,
      ProjectiveModel L J₀ θ (Γ ⊓ congruenceSubgroup L J₀ M) (ackermannBound s) ζ ∧
      ModelBound L J₀ θ Γ ζ
        (towerBound n (ackermannBound (ackermannBound s)))
        (ackermannBound (ackermannBound s)) ∧
      OptimalHeights L J₀ θ Γ fun b => ackermannBound^[12] (b + s)

end PureShimuraBounds

namespace PureShimuraBounds

open PureShimura

def AnyModelBounds : Prop :=
  ForAllData fun {n} L J₀ M s => ∀ Γ, Index L J₀ Γ s →
    ∀ (r : ℕ) (θ : Fin r → FrameMatrix L J₀ → ℂ) ζ,
      ProjectiveModel L J₀ θ (Γ ⊓ congruenceSubgroup L J₀ M) s ζ →
      ∃ ξ,
        ProjectiveModel L J₀ θ (Γ ⊓ congruenceSubgroup L J₀ M) (ackermannBound s) ξ ∧
        ModelBound L J₀ θ Γ ξ
          (towerBound n (ackermannBound (ackermannBound s)))
          (ackermannBound (ackermannBound s)) ∧
        OptimalHeights L J₀ θ Γ fun b => ackermannBound^[12] (b + s)

end PureShimuraBounds

namespace MixedShimuraBounds

open Matrix PureShimura MixedShimura

variable {n : ℕ}

def HeightAtMost (s : ℕ) (x : Fin n → ℚ) : Prop :=
  ∀ i, (x i).num.natAbs ≤ s ∧ (x i).den ≤ s

variable (D : Datum n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ))

def Small (s : ℕ) : Prop :=
  n ≤ s ∧ (∀ i j k, |D.L.c i j k| ≤ s) ∧ HeightAtMost s D.w ∧
    D.u ≤ Submodule.span ℚ {x ∈ D.u | HeightAtMost s x}

def Index (s : ℕ) : Prop :=
  (∀ γ ∈ Γ, MixedShimura.IsAut D μ₀ (γ.1.map (Int.cast : ℤ → ℝ))) ∧
  ∃ T : Finset (GL (Fin n) ℤ), T.card ≤ s ∧
    ∀ γ : GL (Fin n) ℤ, MixedShimura.IsAut D μ₀ (γ.1.map (Int.cast : ℤ → ℝ)) →
      ∃ t ∈ T, t⁻¹ * γ ∈ Γ

def OptimalWithin (V W : Set (Fin n → ℂ)) : Prop :=
  OptimalSubvarieties.Optimal
    (MixedShimura.hermitianDomain D μ₀) (MixedShimura.forms D μ₀ Γ)
    (MixedShimura.Special D μ₀ Γ) V W

end MixedShimuraBounds

namespace MixedShimuraBounds.Models

open Matrix PureShimura MixedShimura MvPolynomial

def SizeAtMost {κ : Type} (R : ℕ) (P : MvPolynomial κ ℤ) : Prop :=
  P.totalDegree ≤ R ∧ ∀ m, |P.coeff m| ≤ R

def AlgebraicOfSize (R : ℕ) (η : ℂ) : Prop :=
  ∃ P : MvPolynomial Unit ℤ, P ≠ 0 ∧ SizeAtMost R P ∧ aeval (fun _ => η) P = 0

variable {n : ℕ} (D : Datum n) (μ₀ : Fin n → ℂ) (Λ : Subgroup (GL (Fin n) ℤ))
  {κ : Type} [Fintype κ] (θ : (Fin n → ℂ) → κ → ℂ)

def cone (W : Set (Fin n → ℂ)) : Set (κ → ℂ) :=
  {x | ∃ μ ∈ W, ∃ s : ℂ, s ≠ 0 ∧ x = s • θ μ}

structure Model (R : ℕ) : Prop where
  card : Fintype.card κ ≤ R
  form : ∀ μ₁ ∈ MixedShimura.hermitianDomain D μ₀, ∃ k ≤ R,
    ∃ (χ : κ → Fin n → ℚ) (f : κ → MixedShimura.FrameMatrix D μ₀ → ℂ),
      (∀ i, HeightAtMost R (χ i) ∧ MixedShimura.IsForm D μ₀ Λ k (χ i) (f i)) ∧
      ∀ μ B, MixedShimura.IsFrame D μ₀ μ B → ∃ s : ℂ, (μ = μ₁ → s ≠ 0) ∧
        ∀ i, f i B = s * θ μ i
  ne : 0 ∉ cone θ (MixedShimura.hermitianDomain D μ₀)
  sep : ∀ μ ∈ MixedShimura.hermitianDomain D μ₀, ∀ μ' ∈ MixedShimura.hermitianDomain D μ₀,
    cone θ {μ} = cone θ {μ'} → ∃ γ ∈ Λ, μ' = γ.1.map Int.cast *ᵥ μ
  cl : ∀ V, OptimalSubvarieties.Closed
      (MixedShimura.hermitianDomain D μ₀) (MixedShimura.forms D μ₀ Λ) V →
    ∃ 𝒢 : Set (MvPolynomial κ ℂ),
      V = {μ ∈ MixedShimura.hermitianDomain D μ₀ | ∀ P ∈ 𝒢, ∀ x ∈ cone θ {μ}, eval x P = 0}
  eqn : ∃ ζ, AlgebraicOfSize R ζ ∧
    ∃ 𝓔 𝓧 : Set (MvPolynomial (Option κ) ℤ),
      (∀ P ∈ 𝓔 ∪ 𝓧, SizeAtMost R P) ∧
      cone θ (MixedShimura.hermitianDomain D μ₀) =
        {x | (∀ P ∈ 𝓔, aeval (fun o => o.elim ζ x) P = 0) ∧
          ∃ P ∈ 𝓧, aeval (fun o => o.elim ζ x) P ≠ 0}

def CutOutOverIntegers (b : ℕ) (S : Set (Fin n → ℂ)) : Prop :=
  ∃ η, AlgebraicOfSize b η ∧ ∃ 𝓔 : Set (MvPolynomial (Option κ) ℤ),
    (∀ P ∈ 𝓔, SizeAtMost b P) ∧
    S = {μ ∈ MixedShimura.hermitianDomain D μ₀ |
      ∀ P ∈ 𝓔, ∀ x ∈ cone θ {μ}, aeval (fun o => o.elim η x) P = 0}

def Eqns (c : ℕ → ℕ) : Prop :=
  ∀ (ω : ℕ) (U : Submodule ℚ (Fin n → ℚ)),
    (∀ x ∈ U, ∀ y ∈ U, adjointMatrix D.L ℚ x *ᵥ y ∈ U) →
    U ≤ Submodule.span ℚ {x ∈ U | HeightAtMost ω x} →
      CutOutOverIntegers D μ₀ θ (c ω)
        {μ | ∃ γ ∈ Λ, ∃ μ' ∈ MixedShimura.domain D μ₀ U, μ = γ.1.map Int.cast *ᵥ μ'}

def HeightsAtMost (c : ℕ → ℕ) : Prop :=
  ∀ Γ, Λ ≤ Γ → MixedShimura.Arithmetic D μ₀ Γ →
    ∀ V b, OptimalSubvarieties.Closed
        (MixedShimura.hermitianDomain D μ₀) (MixedShimura.forms D μ₀ Γ) V →
      CutOutOverIntegers D μ₀ θ b V →
        {W | OptimalWithin D μ₀ Γ V W}.Finite ∧
        {W | OptimalWithin D μ₀ Γ V W}.ncard ≤ c b ∧
        ∀ W, OptimalWithin D μ₀ Γ V W → CutOutOverIntegers D μ₀ θ (c b) W

def ackermannBound (s : ℕ) : ℕ := ack 26 (s + 1)

def Heights : Prop :=
  ∀ (n : ℕ) (D : Datum n) (μ₀ : Fin n → ℂ) (N s : ℕ),
    μ₀ ∈ MixedShimura.periodPoints D → Small D s → 0 < N → N ≤ s →
    ∃ (Λ : Subgroup (GL (Fin n) ℤ)) (κ : Type) (_ : Fintype κ) (θ : (Fin n → ℂ) → κ → ℂ),
      Index D μ₀ Λ (ackermannBound s) ∧
      (∀ γ ∈ Λ, ∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j) ∧
      Model D μ₀ Λ θ (ackermannBound s) ∧
      Eqns D μ₀ Λ θ (fun ω => ackermannBound (ω + s)) ∧
      HeightsAtMost D μ₀ Λ θ fun b => ackermannBound (b + s)

end MixedShimuraBounds.Models

def Statement : Prop :=
  PureShimuraBounds.ModelHeights ∧ PureShimuraBounds.AnyModelBounds ∧
    MixedShimuraBounds.Models.Heights

/-! ### Pillar 1A: Monotonicity & Primitive Recursiveness in `ZilberPinkHeights` -/

namespace PureShimuraBounds

open PureShimura MvPolynomial

theorem Small.mono {n : ℕ} {L : LieLattice n} {s s' : ℕ} (h : s ≤ s') (hS : Small L s) :
    Small L s' :=
  ⟨le_trans hS.1 h, fun i j k ↦ le_trans (hS.2 i j k) (Nat.cast_le.mpr h)⟩

theorem Index.mono {n : ℕ} {L : LieLattice n} {J₀ : Fin n → ℝ} {Γ : Subgroup (GL (Fin n) ℤ)}
    {s s' : ℕ} (h : s ≤ s') (hI : Index L J₀ Γ s) : Index L J₀ Γ s' := by
  rcases hI with ⟨hAut, T, hTcard, hTcov⟩
  exact ⟨hAut, T, le_trans hTcard h, hTcov⟩

theorem SizeAtMost.mono {κ : Type} {R R' : ℕ} {P : MvPolynomial κ ℤ}
    (h : R ≤ R') (hP : SizeAtMost R P) : SizeAtMost R' P :=
  ⟨le_trans hP.1 h, fun m ↦ le_trans (hP.2 m) (Nat.cast_le.mpr h)⟩

theorem CutOutOverIntegers.mono {n : ℕ} {L : LieLattice n} {J₀ : Fin n → ℝ} {r : ℕ}
    {θ : Fin r → FrameMatrix L J₀ → ℂ} {b b' : ℕ} {S : Set (Fin n → ℝ)}
    (h : b ≤ b') (hC : CutOutOverIntegers L J₀ θ b S) :
    CutOutOverIntegers L J₀ θ b' S := by
  rcases hC with ⟨η, ⟨P, hPne, hPsize, hP0⟩, 𝓔, h𝓔, hSeq⟩
  exact ⟨η, ⟨P, hPne, hPsize.mono h, hP0⟩, 𝓔, fun Q hQ ↦ (h𝓔 Q hQ).mono h, hSeq⟩

theorem ProjectiveModel.mono {n : ℕ} {L : LieLattice n} {J₀ : Fin n → ℝ} {r : ℕ}
    {θ : Fin r → FrameMatrix L J₀ → ℂ} {Γ : Subgroup (GL (Fin n) ℤ)} {R R' : ℕ} {ζ : ℂ}
    (h : R ≤ R') (hM : ProjectiveModel L J₀ θ Γ R ζ) :
    ProjectiveModel L J₀ θ Γ R' ζ where
  card := le_trans hM.card h
  form := by
    rcases hM.form with ⟨k, hk0, hkR, hθ, hrat⟩
    exact ⟨k, hk0, le_trans hkR h, hθ, hrat⟩
  ne := hM.ne
  sep := hM.sep
  alg := by
    rcases hM.alg with ⟨P, hPne, hPsize, hP0⟩
    exact ⟨P, hPne, hPsize.mono h, hP0⟩
  eqn := by
    rcases hM.eqn with ⟨𝓔, 𝓧, hsize, hcone⟩
    exact ⟨𝓔, 𝓧, fun Q hQ ↦ (hsize Q hQ).mono h, hcone⟩

lemma iteratedTower_eq_tower (k x : ℕ) :
    iteratedTower k x = ArithmeticJets.ExplicitBounds.tower k x := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [iteratedTower, ArithmeticJets.ExplicitBounds.tower, ih]

theorem primrec_iteratedTower : Primrec₂ iteratedTower :=
  ArithmeticJets.ExplicitBounds.primrec_tower.of_eq fun k x ↦ (iteratedTower_eq_tower k x).symm

theorem computable_iteratedTower : Computable₂ iteratedTower :=
  primrec_iteratedTower.to_comp

theorem primrec_towerBound :
    Primrec fun p : ℕ × ℕ × ℕ × ℕ ↦ towerBound p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  unfold towerBound
  have h1 : Primrec fun p : ℕ × ℕ × ℕ × ℕ ↦ p.1 ^ 2 + 99 :=
    Primrec.nat_add.comp
      (ArithmeticJets.ExplicitBounds.primrec_pow.comp Primrec.fst (Primrec.const 2))
      (Primrec.const 99)
  have h2 : Primrec fun p : ℕ × ℕ × ℕ × ℕ ↦ p.2.2.1 + p.2.2.2 + p.2.1 :=
    Primrec.nat_add.comp
      (Primrec.nat_add.comp
        (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.fst.comp Primrec.snd)
  exact primrec_iteratedTower.comp h1 h2

theorem computable_towerBound :
    Computable fun p : ℕ × ℕ × ℕ × ℕ ↦ towerBound p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  primrec_towerBound.to_comp

theorem primrec_ackermannBound : Primrec ackermannBound := by
  unfold ackermannBound
  exact (ArithmeticJets.AckermannPrimrec.primrec_ack_slice 20).comp
    (Primrec.nat_add.comp Primrec.id (Primrec.const 9))

theorem computable_ackermannBound : Computable ackermannBound :=
  primrec_ackermannBound.to_comp

theorem primrec_ackermannBound_iter12 :
    Primrec₂ fun b s : ℕ ↦ ackermannBound^[12] (b + s) :=
  ((ArithmeticJets.AckermannPrimrec.primrec_iterate_const primrec_ackermannBound 12).comp
    (Primrec.nat_add.comp Primrec.fst Primrec.snd)).to₂

theorem computable_ackermannBound_iter12 :
    Computable₂ fun b s : ℕ ↦ ackermannBound^[12] (b + s) :=
  primrec_ackermannBound_iter12.to_comp

end PureShimuraBounds

namespace MixedShimuraBounds

open PureShimura MixedShimura MvPolynomial

theorem HeightAtMost.mono {n s s' : ℕ} {x : Fin n → ℚ}
    (h : s ≤ s') (hx : HeightAtMost s x) : HeightAtMost s' x :=
  fun i ↦ ⟨le_trans (hx i).1 h, le_trans (hx i).2 h⟩

theorem Small.mono {n : ℕ} {D : Datum n} {s s' : ℕ}
    (h : s ≤ s') (hS : Small D s) : Small D s' := by
  rcases hS with ⟨hn, hc, hw, hu⟩
  refine ⟨le_trans hn h, fun i j k ↦ le_trans (hc i j k) (Nat.cast_le.mpr h), hw.mono h, ?_⟩
  exact le_trans hu (Submodule.span_mono fun x hx ↦ ⟨hx.1, hx.2.mono h⟩)

theorem Index.mono {n : ℕ} {D : Datum n} {μ₀ : Fin n → ℂ} {Γ : Subgroup (GL (Fin n) ℤ)}
    {s s' : ℕ} (h : s ≤ s') (hI : Index D μ₀ Γ s) : Index D μ₀ Γ s' := by
  rcases hI with ⟨hAut, T, hTcard, hTcov⟩
  exact ⟨hAut, T, le_trans hTcard h, hTcov⟩

/-- Every finite-index witness `Index D μ₀ Γ s` makes `Γ` an arithmetic subgroup
(`MixedShimura.Arithmetic D μ₀ Γ`). -/
theorem Index.toArithmetic {n : ℕ} {D : Datum n} {μ₀ : Fin n → ℂ}
    {Γ : Subgroup (GL (Fin n) ℤ)} {s : ℕ} (hI : Index D μ₀ Γ s) :
    MixedShimura.Arithmetic D μ₀ Γ := by
  rcases hI with ⟨hAut, T, _, hTcov⟩
  exact ⟨hAut, (T : Set (GL (Fin n) ℤ)), T.finite_toSet, hTcov⟩

namespace Models

theorem SizeAtMost.mono {κ : Type} {R R' : ℕ} {P : MvPolynomial κ ℤ}
    (h : R ≤ R') (hP : SizeAtMost R P) : SizeAtMost R' P :=
  ⟨le_trans hP.1 h, fun m ↦ le_trans (hP.2 m) (Nat.cast_le.mpr h)⟩

theorem AlgebraicOfSize.mono {R R' : ℕ} {η : ℂ}
    (h : R ≤ R') (hη : AlgebraicOfSize R η) : AlgebraicOfSize R' η := by
  rcases hη with ⟨P, hPne, hPsize, hP0⟩
  exact ⟨P, hPne, hPsize.mono h, hP0⟩

theorem CutOutOverIntegers.mono {n : ℕ} {D : Datum n} {μ₀ : Fin n → ℂ}
    {κ : Type} [Fintype κ] {θ : (Fin n → ℂ) → κ → ℂ} {b b' : ℕ} {S : Set (Fin n → ℂ)}
    (h : b ≤ b') (hC : CutOutOverIntegers D μ₀ θ b S) :
    CutOutOverIntegers D μ₀ θ b' S := by
  rcases hC with ⟨η, hη, 𝓔, h𝓔, hSeq⟩
  exact ⟨η, hη.mono h, 𝓔, fun Q hQ ↦ (h𝓔 Q hQ).mono h, hSeq⟩

theorem Model.mono {n : ℕ} {D : Datum n} {μ₀ : Fin n → ℂ} {Λ : Subgroup (GL (Fin n) ℤ)}
    {κ : Type} [Fintype κ] {θ : (Fin n → ℂ) → κ → ℂ} {R R' : ℕ}
    (h : R ≤ R') (hM : Model D μ₀ Λ θ R) : Model D μ₀ Λ θ R' where
  card := le_trans hM.card h
  form := fun μ₁ hμ₁ ↦ by
    obtain ⟨k, hkR, χ, f, hχf, heval⟩ := hM.form μ₁ hμ₁
    exact ⟨k, le_trans hkR h, χ, f, fun i ↦ ⟨(hχf i).1.mono h, (hχf i).2⟩, heval⟩
  ne := hM.ne
  sep := hM.sep
  cl := hM.cl
  eqn := by
    rcases hM.eqn with ⟨ζ, hζ, 𝓔, 𝓧, hsize, hcone⟩
    exact ⟨ζ, hζ.mono h, 𝓔, 𝓧, fun Q hQ ↦ (hsize Q hQ).mono h, hcone⟩

theorem primrec_ackermannBound : Primrec ackermannBound := by
  unfold ackermannBound
  exact (ArithmeticJets.AckermannPrimrec.primrec_ack_slice 26).comp
    (Primrec.nat_add.comp Primrec.id (Primrec.const 1))

theorem computable_ackermannBound : Computable ackermannBound :=
  primrec_ackermannBound.to_comp

end Models

end MixedShimuraBounds

/-! ### Pillar 1B: Cross-Archive `ZilberPinkHeights` → `ZilberPinkConjecture` Deductions -/

namespace ConjectureBridge

/-- Canonical structure identification from `ZilberPinkConjecture.PureShimura.LieLattice` to
`ZilberPinkHeights.PureShimura.LieLattice`. -/
def ofConjectureLattice {n : ℕ} (L : ZilberPinkConjecture.PureShimura.LieLattice n) :
    PureShimura.LieLattice n :=
  ⟨L.c, L.alt, L.jac⟩

/-- Canonical structure identification from `ZilberPinkHeights.PureShimura.LieLattice` to
`ZilberPinkConjecture.PureShimura.LieLattice`. -/
def toConjectureLattice {n : ℕ} (L : PureShimura.LieLattice n) :
    ZilberPinkConjecture.PureShimura.LieLattice n :=
  ⟨L.c, L.alt, L.jac⟩

lemma isForm_ofConjecture_iff {n : ℕ} (L : ZilberPinkConjecture.PureShimura.LieLattice n)
    (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)) (k : ℕ)
    (f : ZilberPinkConjecture.PureShimura.FrameMatrix L J₀ → ℂ) :
    PureShimura.IsForm (ofConjectureLattice L) J₀ Γ k f ↔
      ZilberPinkConjecture.PureShimura.IsForm L J₀ Γ k f :=
  ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

lemma closed_ofConjecture_iff {n : ℕ} (L : ZilberPinkConjecture.PureShimura.LieLattice n)
    (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)) (W : Set (Fin n → ℝ)) :
    PureShimura.Closed (ofConjectureLattice L) J₀ Γ W ↔
      ZilberPinkConjecture.PureShimura.Closed L J₀ Γ W := by
  constructor
  · rintro ⟨T, hT, rfl⟩
    refine ⟨T, fun f hf ↦ ?_, rfl⟩
    obtain ⟨k, hk⟩ := hT f hf
    exact ⟨k, (isForm_ofConjecture_iff L J₀ Γ k f).mp hk⟩
  · rintro ⟨T, hT, rfl⟩
    refine ⟨T, fun f hf ↦ ?_, rfl⟩
    obtain ⟨k, hk⟩ := hT f hf
    exact ⟨k, (isForm_ofConjecture_iff L J₀ Γ k f).mpr hk⟩

lemma subvariety_ofConjecture_iff {n : ℕ} (L : ZilberPinkConjecture.PureShimura.LieLattice n)
    (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)) (W : Set (Fin n → ℝ)) :
    PureShimura.Subvariety (ofConjectureLattice L) J₀ Γ W ↔
      ZilberPinkConjecture.PureShimura.Subvariety L J₀ Γ W := by
  unfold PureShimura.Subvariety ZilberPinkConjecture.PureShimura.Subvariety
  simp only [closed_ofConjecture_iff]

lemma chains_ofConjecture_eq {n : ℕ} (L : ZilberPinkConjecture.PureShimura.LieLattice n)
    (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)) (W : Set (Fin n → ℝ)) :
    PureShimura.chains (ofConjectureLattice L) J₀ Γ W =
      ZilberPinkConjecture.PureShimura.chains L J₀ Γ W := by
  ext m
  change (∃ c : Fin (m + 1) → Set (Fin n → ℝ),
      StrictMono c ∧ ∀ i, PureShimura.Subvariety (ofConjectureLattice L) J₀ Γ (c i) ∧ c i ⊆ W) ↔
    ∃ c : Fin (m + 1) → Set (Fin n → ℝ),
      StrictMono c ∧ ∀ i, ZilberPinkConjecture.PureShimura.Subvariety L J₀ Γ (c i) ∧ c i ⊆ W
  simp only [subvariety_ofConjecture_iff]

lemma krullDimension_ofConjecture_eq {n : ℕ}
    (L : ZilberPinkConjecture.PureShimura.LieLattice n)
    (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)) (W : Set (Fin n → ℝ)) :
    PureShimura.krullDimension (ofConjectureLattice L) J₀ Γ W =
      ZilberPinkConjecture.PureShimura.krullDimension L J₀ Γ W := by
  unfold PureShimura.krullDimension ZilberPinkConjecture.PureShimura.krullDimension
  rw [chains_ofConjecture_eq]

lemma defect_ofConjecture_eq {n : ℕ} (L : ZilberPinkConjecture.PureShimura.LieLattice n)
    (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)) (W : Set (Fin n → ℝ)) :
    PureShimura.defect (ofConjectureLattice L) J₀ Γ W =
      ZilberPinkConjecture.PureShimura.defect L J₀ Γ W := by
  unfold PureShimura.defect ZilberPinkConjecture.PureShimura.defect
  simp only [krullDimension_ofConjecture_eq]
  rfl

lemma optimal_ofConjecture_iff {n : ℕ} (L : ZilberPinkConjecture.PureShimura.LieLattice n)
    (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)) (V W : Set (Fin n → ℝ)) :
    PureShimura.Optimal (ofConjectureLattice L) J₀ Γ V W ↔
      ZilberPinkConjecture.PureShimura.Optimal L J₀ Γ V W := by
  unfold PureShimura.Optimal ZilberPinkConjecture.PureShimura.Optimal
  simp only [subvariety_ofConjecture_iff, defect_ofConjecture_eq]

/-- **`ZilberPinkHeights.PureShimuraBounds.ModelHeights` Implies Closed-Locus Optimal Finiteness:**
Specializing `ModelHeights` at `M := 3`, `s := max s₀ 3`, and `e := 1` proves that every `Closed`
locus `V` of any arithmetic pure Shimura variety contains only finitely many `Optimal`
subvarieties. -/
theorem modelHeights_imp_closed_optFinite (hMH : PureShimuraBounds.ModelHeights)
    {n : ℕ} (L : ZilberPinkConjecture.PureShimura.LieLattice n) (J₀ : Fin n → ℝ)
    (Γ : Subgroup (GL (Fin n) ℤ))
    (hJ₀ : J₀ ∈ ZilberPinkConjecture.PureShimura.periodPoints L)
    (hArith : ZilberPinkConjecture.PureShimura.Arithmetic L J₀ Γ) :
    ∀ V, ZilberPinkConjecture.PureShimura.Closed L J₀ Γ V →
      {W | ZilberPinkConjecture.PureShimura.Optimal L J₀ Γ V W}.Finite := by
  obtain ⟨s₀, hSmall₀, hIdx₀⟩ :=
    ZilberPinkConjecture.PureShimuraBounds.exists_small_and_index L J₀ Γ hArith
  let L' : PureShimura.LieLattice n := ofConjectureLattice L
  let s : ℕ := max s₀ 3
  have hSmall : PureShimuraBounds.Small L' s :=
    PureShimuraBounds.Small.mono (le_max_left s₀ 3) hSmall₀
  have hIdx : PureShimuraBounds.Index L' J₀ Γ s :=
    PureShimuraBounds.Index.mono (le_max_left s₀ 3) hIdx₀
  obtain ⟨r, θ, ζ, _, hMB, _⟩ :=
    hMH n L' J₀ 3 s hJ₀ hSmall (by omega) (dvd_refl 3) (le_max_right s₀ 3) Γ hIdx
  intro V hClosedV
  have hClosedV' : PureShimura.Closed L' J₀ Γ V :=
    (closed_ofConjecture_iff L J₀ Γ V).mpr hClosedV
  obtain ⟨⟨δ, D, K, hFG, hζK, hCut⟩, hFew⟩ := hMB V hClosedV'
  have hFin' : {W | PureShimura.Optimal L' J₀ Γ V W}.Finite :=
    (hFew δ D 1 K (by omega) hFG hζK hCut).1
  have hset_eq : {W | ZilberPinkConjecture.PureShimura.Optimal L J₀ Γ V W} =
      {W | PureShimura.Optimal L' J₀ Γ V W} := by
    ext W
    exact (optimal_ofConjecture_iff L J₀ Γ V W).symm
  rwa [hset_eq]

/-- **`ModelHeights` Implies `ZilberPinkConjecture.PureShimura` Optimal Finiteness:**
Every subvariety `V` of any arithmetic pure Shimura variety has finitely many optimal
subvarieties under `ZilberPinkHeights.PureShimuraBounds.ModelHeights`. -/
theorem modelHeights_imp_pure_optFinite (hMH : PureShimuraBounds.ModelHeights)
    {n : ℕ} (L : ZilberPinkConjecture.PureShimura.LieLattice n) (J₀ : Fin n → ℝ)
    (Γ : Subgroup (GL (Fin n) ℤ))
    (hJ₀ : J₀ ∈ ZilberPinkConjecture.PureShimura.periodPoints L)
    (hArith : ZilberPinkConjecture.PureShimura.Arithmetic L J₀ Γ) :
    ∀ V, ZilberPinkConjecture.PureShimura.Subvariety L J₀ Γ V →
      {W | ZilberPinkConjecture.PureShimura.Optimal L J₀ Γ V W}.Finite :=
  fun V hSubV ↦ modelHeights_imp_closed_optFinite hMH L J₀ Γ hJ₀ hArith V hSubV.1

/-- **`ModelHeights` Implies `ZilberPinkConjecture.PureShimura.AtypFinite` under `WellDefined`:**
Combining `modelHeights_imp_pure_optFinite` with `PureShimura.optFinite_imp_atypFinite` yields full
maximal atypical finiteness on pure Shimura varieties. -/
theorem modelHeights_imp_pure_atypFinite (hMH : PureShimuraBounds.ModelHeights)
    {n : ℕ} (L : ZilberPinkConjecture.PureShimura.LieLattice n) (J₀ : Fin n → ℝ)
    (Γ : Subgroup (GL (Fin n) ℤ))
    (hJ₀ : J₀ ∈ ZilberPinkConjecture.PureShimura.periodPoints L)
    (hArith : ZilberPinkConjecture.PureShimura.Arithmetic L J₀ Γ)
    (hWD : ZilberPinkConjecture.PureShimura.WellDefined L J₀ Γ) :
    ZilberPinkConjecture.PureShimura.AtypFinite L J₀ Γ :=
  ZilberPinkConjecture.PureShimura.optFinite_imp_atypFinite L J₀ Γ hWD
    (modelHeights_imp_pure_optFinite hMH L J₀ Γ hJ₀ hArith)

/-- `ZilberPinkHeights.Statement` together with `ZilberPinkConjecture.PureWellDefinedAll` implies
the full `ZilberPinkConjecture.PureShimura.ZilberPink` assertion. -/
theorem statement_imp_pure_zilberPink (hStmt : Statement)
    (hWD : ZilberPinkConjecture.PureWellDefinedAll) :
    ZilberPinkConjecture.PureShimura.ZilberPink := by
  intro n L J₀ Γ hJ₀ hArith
  have hwd := hWD n L J₀ Γ hJ₀ hArith
  exact ⟨hwd, modelHeights_imp_pure_optFinite hStmt.1 L J₀ Γ hJ₀ hArith,
    modelHeights_imp_pure_atypFinite hStmt.1 L J₀ Γ hJ₀ hArith hwd⟩

/-- Unconditional existence of a `MixedShimuraBounds.Small D s` size bound for every mixed Shimura
datum `D : MixedShimura.Datum n`, obtained from Noetherian finite generation of `D.u ≤ Fin n → ℚ`
without requiring any arithmetic group hypothesis. -/
theorem exists_small_datum {n : ℕ} (D : MixedShimura.Datum n) :
    ∃ s : ℕ, MixedShimuraBounds.Small D s := by
  have hFG : D.u.FG := IsNoetherian.noetherian D.u
  rcases hFG with ⟨B, hB⟩
  let cBound : ℕ := ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (D.L.c i j k).natAbs
  let bBound : ℕ := ∑ b ∈ B, ZilberPinkConjecture.MixedShimuraBounds.vecHeight b
  let s : ℕ := n + cBound + ZilberPinkConjecture.MixedShimuraBounds.vecHeight D.w + bBound
  have hvec : ∀ {x : Fin n → ℚ},
      ZilberPinkConjecture.MixedShimuraBounds.vecHeight x ≤ s →
        MixedShimuraBounds.HeightAtMost s x :=
    fun hle ↦ ZilberPinkConjecture.MixedShimuraBounds.heightAtMost_of_vecHeight_le hle
  refine ⟨s, by omega, ?_, hvec (by omega), ?_⟩
  · intro i j k
    have hc : |D.L.c i j k| ≤ (cBound : ℤ) :=
      ZilberPinkConjecture.PureShimuraBounds.abs_lie_coeff_le_triple_sum
        (toConjectureLattice D.L) i j k
    exact le_trans hc (by omega : (cBound : ℤ) ≤ (s : ℤ))
  · calc D.u = Submodule.span ℚ (B : Set (Fin n → ℚ)) := hB.symm
      _ ≤ Submodule.span ℚ {x ∈ D.u | MixedShimuraBounds.HeightAtMost s x} := by
          refine Submodule.span_mono fun b hb ↦ ?_
          have hb_mem : b ∈ D.u := hB ▸ Submodule.subset_span hb
          have hb_le : ZilberPinkConjecture.MixedShimuraBounds.vecHeight b ≤ bBound :=
            Finset.single_le_sum
              (f := ZilberPinkConjecture.MixedShimuraBounds.vecHeight)
              (fun _ _ ↦ Nat.zero_le _) hb
          exact ⟨hb_mem, hvec (by omega)⟩

/-- **`MixedShimuraBounds.Models.Heights` Level-`N` Optimal Finiteness Theorem:**
For every mixed Shimura datum `D : Datum n`, period point `μ₀ ∈ periodPoints D`, and congruence
level `N > 0`, `MixedShimuraBounds.Models.Heights` produces an arithmetic level-`N` subgroup `Λ`
(`MixedShimura.Arithmetic D μ₀ Λ`) and a finite coordinate map `(κ, _, θ)` such that for every
overgroup `Γ ≥ Λ` satisfying `MixedShimura.Arithmetic D μ₀ Γ` (and in particular for `Γ = Λ`
itself), every `Closed` locus `V` cut out over the integers (`CutOutOverIntegers D μ₀ θ b V`)
contains only finitely many optimal subvarieties `{W | OptimalWithin D μ₀ Γ V W}`. -/
theorem heights_imp_exists_level_model_optFinite (hH : MixedShimuraBounds.Models.Heights)
    {n : ℕ} (D : MixedShimura.Datum n) (μ₀ : Fin n → ℂ)
    (hμ₀ : μ₀ ∈ MixedShimura.periodPoints D) {N : ℕ} (hN : 0 < N) :
    ∃ (Λ : Subgroup (GL (Fin n) ℤ)) (κ : Type) (_ : Fintype κ) (θ : (Fin n → ℂ) → κ → ℂ),
      MixedShimura.Arithmetic D μ₀ Λ ∧
      (∀ γ ∈ Λ, ∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j) ∧
      (∀ Γ, Λ ≤ Γ → MixedShimura.Arithmetic D μ₀ Γ →
        ∀ V b, OptimalSubvarieties.Closed
            (MixedShimura.hermitianDomain D μ₀) (MixedShimura.forms D μ₀ Γ) V →
          MixedShimuraBounds.Models.CutOutOverIntegers D μ₀ θ b V →
            {W | MixedShimuraBounds.OptimalWithin D μ₀ Γ V W}.Finite) ∧
      (∀ V b, OptimalSubvarieties.Closed
          (MixedShimura.hermitianDomain D μ₀) (MixedShimura.forms D μ₀ Λ) V →
        MixedShimuraBounds.Models.CutOutOverIntegers D μ₀ θ b V →
          {W | MixedShimuraBounds.OptimalWithin D μ₀ Λ V W}.Finite) := by
  obtain ⟨s₀, hSmall₀⟩ := exists_small_datum D
  let s : ℕ := max s₀ N
  have hSmall : MixedShimuraBounds.Small D s := hSmall₀.mono (le_max_left s₀ N)
  obtain ⟨Λ, κ, hFinκ, θ, hIdx, hCong, _, _, hHeightsAtMost⟩ :=
    hH n D μ₀ N s hμ₀ hSmall hN (le_max_right s₀ N)
  have hArithΛ : MixedShimura.Arithmetic D μ₀ Λ := hIdx.toArithmetic
  refine ⟨Λ, κ, hFinκ, θ, hArithΛ, hCong, ?_, ?_⟩
  · intro Γ hΛΓ hArithΓ V b hClosed hCut
    exact (hHeightsAtMost Γ hΛΓ hArithΓ V b hClosed hCut).1
  · intro V b hClosed hCut
    exact (hHeightsAtMost Λ le_rfl hArithΛ V b hClosed hCut).1

end ConjectureBridge

end ZilberPinkHeights

end

/-! ## Part II: Verbatim `HeightConjecture` Specification & Néron–Semiabelian Bridges -/

namespace HeightConjecture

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
    ∑' φ : {φ : m.ring →+* ℂ //
        φ.comp (algebraMap L m.ring) = s ∧ ∀ j, φ (m.coord j) = z j},
      (‖φ.1 m.coeff‖₊ : ENNReal) ^ 2

def Regular : Prop := ∀ s : L →+* ℂ, 0 < m.archSqNorm s ∧ m.archSqNorm s < ⊤

end TopFormModel

namespace TopFormModel

variable {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] (m : TopFormModel L K g)

def formIn (L' K' : Type) [Field L'] [Field K'] [Algebra L' K'] [Algebra K K'] :
    ⋀[K']^g Ω[K'⁄L'] :=
  algebraMap K K' (m.coeff : K) • exteriorPower.ιMulti K' g
    (fun j => KaehlerDifferential.D L' K' (algebraMap K K' (m.coord j : K)))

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

def pointsMap (A : AbelianVariety F) {R R' : Type} [CommRing R] [CommRing R']
    {i : F →+* R} {i' : F →+* R'} (ψ : R →+* R') (h : ψ.comp i = i') :
    A.points i →+ A.points i' where
  toFun P := Additive.ofMul ((Over.homMk (U := specOver i') (V := specOver i)
    (Spec.map (CommRingCat.ofHom ψ)) (by
      simp only [Over.mk_hom, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h])) ≫
    Additive.toMul P)
  map_zero' := congrArg Additive.ofMul (MonObj.comp_one _)
  map_add' P Q :=
    congrArg Additive.ofMul (MonObj.comp_mul _ (Additive.toMul P) (Additive.toMul Q))

def dim (A : AbelianVariety F) : ℕ := ((topologicalKrullDim A.toOver.left).unbotD 0).toNat

instance (A : AbelianVariety F) : IsIntegral A.toOver.left :=
  GeometricallyIntegral.isIntegral_of_subsingleton A.toOver.hom

abbrev functionField (A : AbelianVariety F) : Type := A.toOver.left.functionField

instance (A : AbelianVariety F) : Nonempty (⊤ : A.toOver.left.Opens) :=
  ⟨⟨(inferInstance : Nonempty A.toOver.left).some, trivial⟩⟩

instance (A : AbelianVariety F) : Algebra F A.functionField :=
  ((Scheme.ΓSpecIso (.of F)).inv ≫ A.toOver.hom.appTop ≫
    A.toOver.left.germToFunctionField ⊤).hom.toAlgebra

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
  ∃ (n : ℕ) (a : Fin n → K) (f : Fin n → Fin g → K),
    (∀ j, a j ∈ R ∧ ∀ i, f j i ∈ R) ∧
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
    ∀ (L' K' : Type) [Field L'] [NumberField L'] [Field K']
      [Algebra L' K'] [Algebra K K'] (b : L₁ →+* L'),
      IsCompositum (b.comp a) (algebraMap L K) (algebraMap L' K') (algebraMap K K') → P L' K'

end Arithmetic.AbelianHeights.Neron

end

noncomputable section

namespace Arithmetic.AbelianHeights.Dual

open AlgebraicGeometry NumberField IsDedekindDomain Module Neron

def ForAllVarieties (C : ℕ → ℕ → ℕ → ℕ)
    (P : ∀ (K : Type) [Field K] [NumberField K] (A : AbelianVariety K),
      TopFormModel K A.functionField A.dim → ℝ → Prop) : Prop :=
  ∀ (n : ℕ) (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K]
    (A : AbelianVariety K) (S : Finset (HeightOneSpectrum (𝓞 K))),
    (∀ w ∉ S, A.HasGoodReductionAt w) →
    ∀ m : TopFormModel K A.functionField A.dim, m.Regular →
      P K A m (((A.dim : ℝ) / 2 + 1 / (n + 1 : ℝ)) *
        ((∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) /
          finrank ℚ K) + C A.dim n (finrank ℚ K))

def StableNeronHeightWith (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ForAllVarieties C fun K _ _ A m H =>
    ∃ (L₁ : Type) (_ : Field L₁) (_ : NumberField L₁) (a : K →+* L₁),
      ∀ (L' : Type) [Field L'] [NumberField L']
        (b : L₁ →+* L') (A' : AbelianVariety L') [Algebra A.functionField A'.functionField],
        IsCompositum (b.comp a) (algebraMap K _) (algebraMap L' _)
          (algebraMap A.functionField A'.functionField) →
        ∀ 𝒩 : SmoothModel A' (𝓞 L'), 𝒩.IsNeron ∨ IsProper 𝒩.hom →
          DegreeBelow m (𝒩.multipliers (m.formIn L' A'.functionField)) H

def AllVarietiesOccurInFamilies : Prop :=
  ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AbelianVariety K),
    (∃ S : Finset (HeightOneSpectrum (𝓞 K)), ∀ w ∉ S, A.HasGoodReductionAt w) ∧
    ∃ m : TopFormModel K A.functionField A.dim, m.Regular ∧
      ∀ m' : TopFormModel K A.functionField A.dim,
        m'.Regular ↔ ∃ a : K,
          m'.formIn K A.functionField =
            algebraMap K A.functionField a • m.formIn K A.functionField

end Arithmetic.AbelianHeights.Dual

end

noncomputable section

namespace Arithmetic.AbelianHeights.Semiabelian

open CategoryTheory AlgebraicGeometry Limits MonObj CartesianMonoidalCategory
open NumberField IsDedekindDomain Neron Arithmetic.AbelianHeights.Dual Module

abbrev GroupScheme (R : Type) [CommRing R] : Type 1 := Grp (Over (Spec (.of R)))

abbrev baseChange {R S : Type} [CommRing R] [CommRing S] (e : R →+* S)
    (G : GroupScheme R) : GroupScheme S :=
  (Over.pullback (Spec.map (CommRingCat.ofHom e))).mapGrp.obj G

def splitTorus (R : Type) [CommRing R] (r : ℕ) : GroupScheme R :=
  .mk ((Spec (.of (AddMonoidAlgebra R (Fin r → ℤ)))).asOver (Spec (.of R)))

variable {k : Type} [Field k]

def IsTorus (T : GroupScheme k) : Prop :=
  ∃ r, Nonempty (baseChange (algebraMap k (AlgebraicClosure k)) T ≅ splitTorus _ r)

def IsSemiabelian (G : GroupScheme k) : Prop :=
  ∃ (T : GroupScheme k) (B : AbelianVariety k) (i : T ⟶ G) (π : G ⟶ .mk B.toOver),
    IsTorus T ∧ Surjective π.hom.hom.left ∧ IsPullback i.hom.hom (toUnit _) π.hom.hom η

def HasSemiabelianComponent (G : GroupScheme k) : Prop :=
  ∃ (G₀ : GroupScheme k) (j : G₀ ⟶ G), IsOpenImmersion j.hom.hom.left ∧ IsSemiabelian G₀

variable {R : Type} [CommRing R] [Algebra R k] {A : AbelianVariety k}

def IsLaw (𝒩 : SmoothModel A R) (_ : GrpObj (Over.mk 𝒩.hom)) : Prop :=
  ∃ φ : Grp.mk A.toOver ⟶ baseChange (algebraMap R k) (.mk (Over.mk 𝒩.hom)),
    φ.hom.hom.left ≫ pullback.fst _ _ = 𝒩.generic

def HasSemiabelianReduction (𝒩 : SmoothModel A R) : Prop :=
  ∃ law : GrpObj (Over.mk 𝒩.hom), IsLaw 𝒩 law ∧
    ∀ (κ : Type) [Field κ] (e : R →+* κ), Function.Surjective e →
      HasSemiabelianComponent (baseChange e (.mk (Over.mk 𝒩.hom)))

def bounds [NumberField k] (m : TopFormModel k A.functionField A.dim) : Set ℝ :=
  {H | Eventually k A.functionField fun L' K' _ _ _ _ _ =>
    DegreeBelow m (smoothMultipliers L' (𝓞 L') (m.formIn L' K')) H}

def stableHeight [NumberField k] (m : TopFormModel k A.functionField A.dim) : ℝ :=
  sInf (bounds m)

def DegreeIsStable : Prop :=
  ∀ (K L : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] [NumberField L]
    (A : AbelianVariety K) (m : TopFormModel K A.functionField A.dim)
    (b : K →+* L) (A' : AbelianVariety L) [Algebra A.functionField A'.functionField],
    m.Regular →
    IsCompositum b (algebraMap K _) (algebraMap L _)
      (algebraMap A.functionField A'.functionField) →
    ∀ 𝒢 𝒩 : SmoothModel A' (𝓞 L), HasSemiabelianReduction 𝒢 → 𝒩.IsNeron ∨ 𝒩 = 𝒢 →
      ∀ H, DegreeBelow m (𝒩.multipliers (m.formIn L A'.functionField)) H ↔ stableHeight m ≤ H

def StableHeightWith (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ForAllVarieties C fun _ _ _ _ m H => IsGLB (bounds m) (stableHeight m) ∧ stableHeight m ≤ H

def SlopeSharp : Prop :=
  ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (g : ℕ) (a C : ℝ),
    0 < g → a < g / 2 →
    ∃ (A : AbelianVariety K) (S : Finset (HeightOneSpectrum (𝓞 K)))
      (m : TopFormModel K A.functionField A.dim),
      A.dim = g ∧ (∀ w ∉ S, A.HasGoodReductionAt w) ∧ m.Regular ∧
        a * ((∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) /
          finrank ℚ K) + C < stableHeight m

end Arithmetic.AbelianHeights.Semiabelian

end

def Statement : Prop :=
  Arithmetic.AbelianHeights.Semiabelian.StableHeightWith (fun g n d => ack 28 (g + n + d + 5)) ∧
  Arithmetic.AbelianHeights.Dual.StableNeronHeightWith (fun g n d => ack 28 (g + n + d + 5)) ∧
  Arithmetic.AbelianHeights.Semiabelian.DegreeIsStable ∧
  Arithmetic.AbelianHeights.Semiabelian.SlopeSharp ∧
  Arithmetic.AbelianHeights.Dual.AllVarietiesOccurInFamilies

/-! ### Pillar 2: `HeightConjecture` Structural, Computability, & Néron–Semiabelian Theorems -/

noncomputable section

namespace Arithmetic.AbelianHeights.Neron

theorem DegreeBelow.mono {L K L' : Type} [Field L] [NumberField L] [Field K] [Algebra L K]
    [Field L'] [NumberField L'] {g : ℕ} {m : TopFormModel L K g} {𝔞 : Set L'} {H H' : ℝ}
    (h : H ≤ H') (hd : DegreeBelow m 𝔞 H) : DegreeBelow m 𝔞 H' := by
  rcases hd with ⟨I, hI0, hIset, hle⟩
  exact ⟨I, hI0, hIset, le_trans hle h⟩

theorem Eventually.mono {L K : Type} [Field L] [Field K] [Algebra L K]
    {P Q : ∀ (L' K' : Type) [Field L'] [NumberField L'] [Field K']
      [Algebra L' K'] [Algebra K K'], Prop}
    (hPQ : ∀ (L' K' : Type) [Field L'] [NumberField L'] [Field K']
      [Algebra L' K'] [Algebra K K'], P L' K' → Q L' K')
    (hEv : Eventually L K P) : Eventually L K Q := by
  rcases hEv with ⟨L₁, hF₁, hNF₁, a, ha⟩
  exact ⟨L₁, hF₁, hNF₁, a, fun L' K' _ _ _ _ _ b hcomp ↦ hPQ L' K' (ha L' K' b hcomp)⟩

end Arithmetic.AbelianHeights.Neron

namespace Arithmetic.AbelianHeights.Dual

open AlgebraicGeometry NumberField IsDedekindDomain Module Neron

/-- Every prime ideal `w : HeightOneSpectrum (𝓞 K)` has `0 ≤ Real.log (Ideal.absNorm w.asIdeal)`
and every number field `K` has `0 ≤ Real.log |(discr K : ℝ)|`, so the normalized bad-reduction
plus discriminant logarithmic factor is unconditionally non-negative. -/
theorem conductorDiscrLog_nonneg (K : Type) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    0 ≤ (∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) /
      finrank ℚ K := by
  have hsum_nn : 0 ≤ ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) := by
    refine Finset.sum_nonneg fun w _ ↦ ?_
    have hw_pos : 0 < Ideal.absNorm w.asIdeal :=
      Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp w.ne_bot)
    exact Real.log_nonneg (by exact_mod_cast hw_pos)
  have hdiscr_nn : 0 ≤ Real.log |(discr K : ℝ)| := by
    have hd_int : (1 : ℤ) ≤ |discr K| := Int.one_le_abs (NumberField.discr_ne_zero K)
    have hd_abs : (1 : ℝ) ≤ |(discr K : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast hd_int
    exact Real.log_nonneg hd_abs
  have hdeg_nn : (0 : ℝ) ≤ (finrank ℚ K : ℝ) := Nat.cast_nonneg _
  exact div_nonneg (add_nonneg hsum_nn hdiscr_nn) hdeg_nn

/-- Precision monotonicity of the main slope `(g / 2 + 1 / (n + 1)) * L_S(K)` in `n : ℕ`. -/
theorem forAllVarieties_mainTerm_antitone (K : Type) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (g : ℕ) {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) :
    ((g : ℝ) / 2 + 1 / (n₂ + 1 : ℝ)) *
      ((∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) /
        finrank ℚ K) ≤
    ((g : ℝ) / 2 + 1 / (n₁ + 1 : ℝ)) *
      ((∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) /
        finrank ℚ K) := by
  refine mul_le_mul_of_nonneg_right ?_ (conductorDiscrLog_nonneg K S)
  have hpos1 : (0 : ℝ) < (n₁ : ℝ) + 1 := by positivity
  have hle12 : (n₁ : ℝ) + 1 ≤ (n₂ : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hn 1
  have hinv : 1 / ((n₂ : ℝ) + 1) ≤ 1 / ((n₁ : ℝ) + 1) :=
    one_div_le_one_div_of_le hpos1 hle12
  linarith

theorem ForAllVarieties.mono_const {C₁ C₂ : ℕ → ℕ → ℕ → ℕ}
    {P : ∀ (K : Type) [Field K] [NumberField K] (A : AbelianVariety K),
      TopFormModel K A.functionField A.dim → ℝ → Prop}
    (hC : ∀ g n d, C₁ g n d ≤ C₂ g n d)
    (hP : ∀ (K : Type) [Field K] [NumberField K] (A : AbelianVariety K)
      (m : TopFormModel K A.functionField A.dim) {H₁ H₂ : ℝ},
      H₁ ≤ H₂ → P K A m H₁ → P K A m H₂)
    (hAll : ForAllVarieties C₁ P) : ForAllVarieties C₂ P := by
  intro n K _ A S hgood m hreg
  refine hP K A m ?_ (hAll n K A S hgood m hreg)
  have hc : (C₁ A.dim n (finrank ℚ K) : ℝ) ≤ (C₂ A.dim n (finrank ℚ K) : ℝ) :=
    Nat.cast_le.mpr (hC A.dim n (finrank ℚ K))
  linarith

theorem StableNeronHeightWith.mono {C₁ C₂ : ℕ → ℕ → ℕ → ℕ}
    (hC : ∀ g n d, C₁ g n d ≤ C₂ g n d)
    (hS : StableNeronHeightWith C₁) : StableNeronHeightWith C₂ := by
  refine ForAllVarieties.mono_const hC ?_ hS
  intro K _ _ A m H₁ H₂ hH hEx
  rcases hEx with ⟨L₁, hF₁, hNF₁, a, ha⟩
  exact ⟨L₁, hF₁, hNF₁, a, fun L' _ _ b A' _ hcomp 𝒩 h𝒩 ↦
    (ha L' b A' hcomp 𝒩 h𝒩).mono hH⟩

end Arithmetic.AbelianHeights.Dual

namespace Arithmetic.AbelianHeights.Semiabelian

open AlgebraicGeometry NumberField IsDedekindDomain Neron Arithmetic.AbelianHeights.Dual Module

/-- The set `bounds m` of eventual smooth-multiplier degree upper bounds is upward-closed. -/
theorem bounds_upward_closed {k : Type} [Field k] [NumberField k] {A : AbelianVariety k}
    (m : TopFormModel k A.functionField A.dim) {H H' : ℝ}
    (hmem : H ∈ bounds m) (h : H ≤ H') : H' ∈ bounds m :=
  Eventually.mono (fun _ _ _ _ _ _ _ hd ↦ hd.mono h) hmem

theorem StableHeightWith.mono {C₁ C₂ : ℕ → ℕ → ℕ → ℕ}
    (hC : ∀ g n d, C₁ g n d ≤ C₂ g n d)
    (hS : StableHeightWith C₁) : StableHeightWith C₂ :=
  ForAllVarieties.mono_const hC
    (fun _ _ _ _ _ _ _ hle h ↦ ⟨h.1, le_trans h.2 hle⟩) hS

/-- **Exact `Set.Ici` Characterization of `DegreeBelow` under `DegreeIsStable`:**
Whenever `𝒢 : SmoothModel A' (𝓞 L)` has semiabelian reduction and `𝒩.IsNeron ∨ 𝒩 = 𝒢`, the set
of valid `DegreeBelow` thresholds on `𝒩` equals `Set.Ici (stableHeight m)`. -/
theorem degreeBelow_set_eq_Ici (hStab : DegreeIsStable)
    (K L : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] [NumberField L]
    (A : AbelianVariety K) (m : TopFormModel K A.functionField A.dim)
    (b : K →+* L) (A' : AbelianVariety L) [Algebra A.functionField A'.functionField]
    (hreg : m.Regular)
    (hcomp : IsCompositum b (algebraMap K _) (algebraMap L _)
      (algebraMap A.functionField A'.functionField))
    (𝒢 𝒩 : SmoothModel A' (𝓞 L)) (hSemi : HasSemiabelianReduction 𝒢)
    (h𝒩 : 𝒩.IsNeron ∨ 𝒩 = 𝒢) :
    {H : ℝ | DegreeBelow m (𝒩.multipliers (m.formIn L A'.functionField)) H} =
      Set.Ici (stableHeight m) := by
  ext H
  exact hStab K L A m b A' hreg hcomp 𝒢 𝒩 hSemi h𝒩 H

/-- **Néron–Semiabelian Model-Independence under `DegreeIsStable`:**
For any base change `(L, A')` admitting semiabelian-reduction models `𝒢₁, 𝒢₂`, any two smooth
models `𝒩₁, 𝒩₂ : SmoothModel A' (𝓞 L)` satisfying `𝒩₁.IsNeron ∨ 𝒩₁ = 𝒢₁` and
`𝒩₂.IsNeron ∨ 𝒩₂ = 𝒢₂` have identical `DegreeBelow` thresholds. -/
theorem degreeBelow_model_iff (hStab : DegreeIsStable)
    (K L : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] [NumberField L]
    (A : AbelianVariety K) (m : TopFormModel K A.functionField A.dim)
    (b : K →+* L) (A' : AbelianVariety L) [Algebra A.functionField A'.functionField]
    (hreg : m.Regular)
    (hcomp : IsCompositum b (algebraMap K _) (algebraMap L _)
      (algebraMap A.functionField A'.functionField))
    {𝒢₁ 𝒢₂ 𝒩₁ 𝒩₂ : SmoothModel A' (𝓞 L)}
    (hSemi₁ : HasSemiabelianReduction 𝒢₁) (hSemi₂ : HasSemiabelianReduction 𝒢₂)
    (h𝒩₁ : 𝒩₁.IsNeron ∨ 𝒩₁ = 𝒢₁) (h𝒩₂ : 𝒩₂.IsNeron ∨ 𝒩₂ = 𝒢₂) (H : ℝ) :
    DegreeBelow m (𝒩₁.multipliers (m.formIn L A'.functionField)) H ↔
      DegreeBelow m (𝒩₂.multipliers (m.formIn L A'.functionField)) H :=
  (hStab K L A m b A' hreg hcomp 𝒢₁ 𝒩₁ hSemi₁ h𝒩₁ H).trans
    (hStab K L A m b A' hreg hcomp 𝒢₂ 𝒩₂ hSemi₂ h𝒩₂ H).symm

/-- **Least-Element Attainment of `stableHeight m` on Néron and Semiabelian Models:**
Under `DegreeIsStable`, `stableHeight m` is the least `DegreeBelow` bound of `𝒩` whenever
`HasSemiabelianReduction 𝒢` and `𝒩.IsNeron ∨ 𝒩 = 𝒢`. -/
theorem isLeast_degreeBelow (hStab : DegreeIsStable)
    (K L : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] [NumberField L]
    (A : AbelianVariety K) (m : TopFormModel K A.functionField A.dim)
    (b : K →+* L) (A' : AbelianVariety L) [Algebra A.functionField A'.functionField]
    (hreg : m.Regular)
    (hcomp : IsCompositum b (algebraMap K _) (algebraMap L _)
      (algebraMap A.functionField A'.functionField))
    (𝒢 𝒩 : SmoothModel A' (𝓞 L)) (hSemi : HasSemiabelianReduction 𝒢)
    (h𝒩 : 𝒩.IsNeron ∨ 𝒩 = 𝒢) :
    IsLeast {H : ℝ | DegreeBelow m (𝒩.multipliers (m.formIn L A'.functionField)) H}
      (stableHeight m) := by
  rw [degreeBelow_set_eq_Ici hStab K L A m b A' hreg hcomp 𝒢 𝒩 hSemi h𝒩]
  exact isLeast_Ici

/-- **Infimum Recovery of `stableHeight m` on Néron and Semiabelian Models:**
Under `DegreeIsStable`, `sInf {H | DegreeBelow m (𝒩.multipliers ...) H} = stableHeight m`. -/
theorem sInf_degreeBelow_eq (hStab : DegreeIsStable)
    (K L : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] [NumberField L]
    (A : AbelianVariety K) (m : TopFormModel K A.functionField A.dim)
    (b : K →+* L) (A' : AbelianVariety L) [Algebra A.functionField A'.functionField]
    (hreg : m.Regular)
    (hcomp : IsCompositum b (algebraMap K _) (algebraMap L _)
      (algebraMap A.functionField A'.functionField))
    (𝒢 𝒩 : SmoothModel A' (𝓞 L)) (hSemi : HasSemiabelianReduction 𝒢)
    (h𝒩 : 𝒩.IsNeron ∨ 𝒩 = 𝒢) :
    sInf {H : ℝ | DegreeBelow m (𝒩.multipliers (m.formIn L A'.functionField)) H} =
      stableHeight m :=
  (isLeast_degreeBelow hStab K L A m b A' hreg hcomp 𝒢 𝒩 hSemi h𝒩).csInf_eq

/-- **`DegreeIsStable ∧ StableHeightWith C` Implies Néron/Semiabelian `DegreeBelow` Bounds:**
Combining `DegreeIsStable` with `StableHeightWith C` yields the explicit `DegreeBelow` upper bound
on `𝒩` (`𝒩.IsNeron ∨ 𝒩 = 𝒢`) for every compositum base change `(L, A')` admitting a semiabelian
reduction model `𝒢`. -/
theorem degreeBelow_of_stable {C : ℕ → ℕ → ℕ → ℕ}
    (hStab : DegreeIsStable) (hSH : StableHeightWith C)
    (n : ℕ) (K L : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] [NumberField L]
    (A : AbelianVariety K) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hgood : ∀ w ∉ S, A.HasGoodReductionAt w)
    (m : TopFormModel K A.functionField A.dim) (hreg : m.Regular)
    (b : K →+* L) (A' : AbelianVariety L) [Algebra A.functionField A'.functionField]
    (hcomp : IsCompositum b (algebraMap K _) (algebraMap L _)
      (algebraMap A.functionField A'.functionField))
    (𝒢 𝒩 : SmoothModel A' (𝓞 L)) (hSemi : HasSemiabelianReduction 𝒢)
    (h𝒩 : 𝒩.IsNeron ∨ 𝒩 = 𝒢) :
    DegreeBelow m (𝒩.multipliers (m.formIn L A'.functionField))
      (((A.dim : ℝ) / 2 + 1 / (n + 1 : ℝ)) *
        ((∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) /
          finrank ℚ K) + C A.dim n (finrank ℚ K)) :=
  (hStab K L A m b A' hreg hcomp 𝒢 𝒩 hSemi h𝒩 _).mpr (hSH n K A S hgood m hreg).2

end Arithmetic.AbelianHeights.Semiabelian

end

/-- Primitive recursiveness of `HeightConjecture`'s explicit constant
`(g, n, d) ↦ ack 28 (g + n + d + 5)`. -/
theorem primrec_heightConjectureConst :
    Primrec fun p : ℕ × ℕ × ℕ ↦ ack 28 (p.1 + p.2.1 + p.2.2 + 5) :=
  (ArithmeticJets.AckermannPrimrec.primrec_ack_slice 28).comp
    (Primrec.nat_add.comp
      (Primrec.nat_add.comp
        (Primrec.nat_add.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd))
      (Primrec.const 5))

/-- Computability of `HeightConjecture`'s explicit constant `(g, n, d) ↦ ack 28 (g + n + d + 5)`. -/
theorem computable_heightConjectureConst :
    Computable fun p : ℕ × ℕ × ℕ ↦ ack 28 (p.1 + p.2.1 + p.2.2 + 5) :=
  primrec_heightConjectureConst.to_comp

end HeightConjecture
