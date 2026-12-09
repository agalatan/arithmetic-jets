/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ArithmeticJets
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Computability.Ackermann
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Order.Minimal
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.Topology.Connected.Basic

/-!
# Zilber–Pink Effective-to-Qualitative and Combinatorial Habegger–Pila Reductions

This module preserves the exact specification definitions of `ZilberPinkConjecture`
(`PureShimura`, `OptimalSubvarieties`, `MixedShimura`, `PureShimuraBounds`,
`MixedShimuraBounds`, and `Statement`, leaving the open geometric `WellDefined` axioms and the open
effective Ackermann bounds `PureShimuraBounds.EffectiveBound` / `MixedShimuraBounds.EffectiveBound`
themselves open) and proves three unconditional reductions:

1. **Effective-to-Qualitative Pure Shimura Reduction
   (`PureShimuraBounds.exists_small_and_index`, `PureShimuraBounds.effectiveBound_imp_optFinite`):**
   For any `L : LieLattice n`, `J₀ ∈ periodPoints L`, and arithmetic subgroup `Γ` satisfying
   `PureShimura.Arithmetic L J₀ Γ`, constructs an explicit parameter `s : ℕ` proving
   `PureShimuraBounds.Small L s ∧ PureShimuraBounds.Index L J₀ Γ s` unconditionally, and deduces
   `PureShimuraBounds.EffectiveBound → ∀ V, Subvariety L J₀ Γ V → {W | Optimal L J₀ Γ V W}.Finite`.
2. **Effective-to-Qualitative Mixed Shimura Reduction
   (`MixedShimuraBounds.exists_small_and_index`,
   `MixedShimuraBounds.effectiveBound_imp_optFinite`):**
   For any `D : MixedShimura.Datum n`, `μ₀ ∈ MixedShimura.periodPoints D`, and `Γ` satisfying
   `MixedShimura.Arithmetic D μ₀ Γ`, combines Noetherian finite generation of `D.u ≤ Fin n → ℚ`
   with explicit rational numerator/denominator height bounds on `D.w` and the generators of `D.u`
   to construct `s : ℕ` satisfying `MixedShimuraBounds.Small D s ∧
   MixedShimuraBounds.Index D μ₀ Γ s` unconditionally, deducing `OptimalSubvarieties.OptFinite` for
   `(hermitianDomain D μ₀, forms D μ₀ Γ, Special D μ₀ Γ)` from `MixedShimuraBounds.EffectiveBound`.
3. **Combinatorial Habegger–Pila `OptFinite → AtypFinite` Theorem
   (`OptimalSubvarieties.optFinite_imp_atypFinite`, `PureShimura.optFinite_imp_atypFinite`,
   `zilberPink_statement_iff`):**
   From the existing `WellDefined` chain/hull axioms (`∀ S, SpecialSet S → Subvariety S`,
   `IsGreatest (chains X) N`, and `∀ W, Subvariety W → ∃ S, IsLeast {S | SpecialSet S ∧ W ⊆ S} S`)
   alone, proves strict Krull-dimension monotonicity `Y ⊂ Z → krullDimension Y < krullDimension Z`
   by appending `Z` to a maximal chain in `Y`, enlarges any atypical component `W` to a
   maximal-dimension subvariety `Q ⊆ V` with `defect Q ≤ defect W`, proves `Q` is both `Optimal`
   in `V` and `Atypical` in `(S, V)` via its special hull `⟨Q⟩`, and deduces
   `OptFinite → AtypFinite` unconditionally in both `OptimalSubvarieties` and `PureShimura`.
   Combining (1)–(3) eliminates all four qualitative finiteness conjuncts (`Pure OptFinite`,
   `Pure AtypFinite`, `Mixed OptFinite`, `Mixed AtypFinite`) from `ZilberPinkConjecture.Statement`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace ZilberPinkConjecture

/-! ## Part I: Verbatim Specification Definitions of `ZilberPinkConjecture` -/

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

def Arithmetic (Γ : Subgroup (GL (Fin n) ℤ)) : Prop :=
  (∀ γ ∈ Γ, IsAut L J₀ γ) ∧ ∃ T : Set (GL (Fin n) ℤ), T.Finite ∧
    ∀ γ, IsAut L J₀ γ → ∃ t ∈ T, t⁻¹ * γ ∈ Γ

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
    J ∈ Submodule.span ℝ
      ((fun (x : Fin n → ℚ) (i : Fin n) => (x i : ℝ)) '' (U : Set (Fin n → ℚ)))}

def Special (S : Set (Fin n → ℝ)) : Prop :=
  ∃ U : Submodule ℚ (Fin n → ℚ),
    (∀ x ∈ U, ∀ y ∈ U, adjointMatrix L ℚ x *ᵥ y ∈ U) ∧
    (domain L J₀ U).Nonempty ∧
    S = {J | ∃ γ ∈ Γ, ∃ J' ∈ domain L J₀ U, J = arithmeticAction γ J'}

def defect (W : Set (Fin n → ℝ)) : ℤ :=
  (sInf {m | ∃ S, Special L J₀ Γ S ∧ W ⊆ S ∧ krullDimension L J₀ Γ S = m} : ℕ) -
    (krullDimension L J₀ Γ W : ℤ)

def Optimal (V W : Set (Fin n → ℝ)) : Prop :=
  Subvariety L J₀ Γ W ∧ W ⊆ V ∧
    ∀ W', Subvariety L J₀ Γ W' → W ⊂ W' → W' ⊆ V → defect L J₀ Γ W < defect L J₀ Γ W'

def Atypical (S V W : Set (Fin n → ℝ)) : Prop :=
  ∃ T, Special L J₀ Γ T ∧ T ⊆ S ∧
    Maximal (fun Y => Subvariety L J₀ Γ Y ∧ Y ⊆ V ∩ T) W ∧
    krullDimension L J₀ Γ V + krullDimension L J₀ Γ T <
      krullDimension L J₀ Γ W + krullDimension L J₀ Γ S

def AtypFinite : Prop :=
  ∀ S V, Special L J₀ Γ S → Subvariety L J₀ Γ V → V ⊆ S →
    ∃ 𝒬 : Set (Set (Fin n → ℝ)), 𝒬.Finite ∧
      (∀ Q ∈ 𝒬, Atypical L J₀ Γ S V Q) ∧
      ∀ W, Atypical L J₀ Γ S V W → ∃ Q ∈ 𝒬, W ⊆ Q

def WellDefined : Prop :=
  (∀ J ∈ hermitianDomain L J₀,
    Subvariety L J₀ Γ {J' | ∃ γ ∈ Γ, J' = arithmeticAction γ J}) ∧
  (∀ S, Special L J₀ Γ S → Subvariety L J₀ Γ S) ∧
  IsGreatest (chains L J₀ Γ (hermitianDomain L J₀)) (complexDimension L J₀) ∧
  ∀ W, Subvariety L J₀ Γ W → ∃ S, IsLeast {S | Special L J₀ Γ S ∧ W ⊆ S} S

def ZilberPink : Prop :=
  ∀ (n : ℕ) (L : LieLattice n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)),
    J₀ ∈ periodPoints L → Arithmetic L J₀ Γ →
      WellDefined L J₀ Γ ∧
      (∀ V, Subvariety L J₀ Γ V → {W | Optimal L J₀ Γ V W}.Finite) ∧
      AtypFinite L J₀ Γ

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

def Atypical (S V W : Set A) : Prop :=
  ∃ T, SpecialSet T ∧ T ⊆ S ∧
    Maximal (fun Y => Subvariety X 𝓕 Y ∧ Y ⊆ V ∩ T) W ∧
    krullDimension X 𝓕 V + krullDimension X 𝓕 T <
      krullDimension X 𝓕 W + krullDimension X 𝓕 S

def OptFinite : Prop := ∀ V, Subvariety X 𝓕 V → {W | Optimal X 𝓕 SpecialSet V W}.Finite

def AtypFinite : Prop :=
  ∀ S V, SpecialSet S → Subvariety X 𝓕 V → V ⊆ S →
    ∃ 𝒬 : Set (Set A), 𝒬.Finite ∧
      (∀ Q ∈ 𝒬, Atypical X 𝓕 SpecialSet S V Q) ∧
      ∀ W, Atypical X 𝓕 SpecialSet S V W → ∃ Q ∈ 𝒬, W ⊆ Q

def hull (R : A → A → Prop) (D : Set A) : Set A := {q | ∃ p ∈ D, R p q}

def ZilberPinkHolds (R : A → A → Prop) (N : ℕ) : Prop :=
  ((∀ p ∈ X, Subvariety X 𝓕 (hull R {p})) ∧
    (∀ W, Closed X 𝓕 W → hull R W = W) ∧
    (∀ S, SpecialSet S → Subvariety X 𝓕 S) ∧
    IsGreatest (chains X 𝓕 X) N ∧
    ∀ W, Subvariety X 𝓕 W → ∃ S, IsLeast {S | SpecialSet S ∧ W ⊆ S} S) ∧
  OptFinite X 𝓕 SpecialSet ∧ AtypFinite X 𝓕 SpecialSet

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

def ZilberPink : Prop :=
  ∀ (n : ℕ) (D : Datum n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ)),
    μ₀ ∈ periodPoints D → Arithmetic D μ₀ Γ →
      OptimalSubvarieties.ZilberPinkHolds
        (hermitianDomain D μ₀) (forms D μ₀ Γ) (Special D μ₀ Γ)
        (OrbitEquivalent D Γ) (complexDimension D μ₀ - Module.finrank ℚ D.u)

end MixedShimura

namespace PureShimuraBounds

open PureShimura MvPolynomial

variable {n : ℕ} (L : LieLattice n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ))

def Small (s : ℕ) : Prop := n ≤ s ∧ ∀ i j k, |L.c i j k| ≤ s

def Index (s : ℕ) : Prop := (∀ γ ∈ Γ, IsAut L J₀ γ) ∧
  ∃ T : Finset (GL (Fin n) ℤ), T.card ≤ s ∧ ∀ γ, IsAut L J₀ γ → ∃ t ∈ T, t⁻¹ * γ ∈ Γ

def Comp (W Z : Set (Fin n → ℝ)) : Prop := Maximal (fun Y => Subvariety L J₀ Γ Y ∧ Y ⊆ Z) W

def CutOutInWeight (δ : ℕ) (V : Set (Fin n → ℝ)) : Prop :=
  ∃ T : Set (FrameMatrix L J₀ → ℂ), (∀ f ∈ T, ∃ k ≤ δ, IsForm L J₀ Γ k f) ∧
    V = {J ∈ hermitianDomain L J₀ | ∀ f ∈ T, ∀ B, IsFrame L J₀ J B → f B = 0}

def OptimalBound (C : ℕ → ℕ) : Prop :=
  ∀ V, Closed L J₀ Γ V → (∃ δ, CutOutInWeight L J₀ Γ δ V) ∧
    ∀ δ, CutOutInWeight L J₀ Γ δ V →
      {W | Optimal L J₀ Γ V W}.Finite ∧ {W | Optimal L J₀ Γ V W}.ncard ≤ C δ ∧
        ∀ W, Optimal L J₀ Γ V W → ∃ Z, CutOutInWeight L J₀ Γ (C δ) Z ∧ Comp L J₀ Γ W Z

def EffectiveBound : Prop :=
  ∀ (n : ℕ) (L : LieLattice n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)) (s : ℕ),
    J₀ ∈ periodPoints L → Small L s → Index L J₀ Γ s →
      OptimalBound L J₀ Γ fun δ => ack 22 (δ + s + 1)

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

def formsLe (δ : ℕ) : Set ((Fin n → ℂ) → ℂ) :=
  {F | ∃ k ≤ δ,
    ∃ (s : Finset (Fin n → ℚ)) (f : (Fin n → ℚ) → MixedShimura.FrameMatrix D μ₀ → ℂ),
      (∀ χ ∈ s, HeightAtMost δ χ ∧ MixedShimura.IsForm D μ₀ Γ k χ (f χ) ∧
        ∀ χ' ∈ s, ∀ x ∈ D.u, χ ⬝ᵥ x = χ' ⬝ᵥ x) ∧
      ∀ μ B, MixedShimura.IsFrame D μ₀ μ B → (F μ = 0 ↔ ∑ χ ∈ s, f χ B = 0)}

def CutOutInWeight (δ : ℕ) (V : Set (Fin n → ℂ)) : Prop :=
  OptimalSubvarieties.Closed (MixedShimura.hermitianDomain D μ₀) (formsLe D μ₀ Γ δ) V

def OptimalWithin (V W : Set (Fin n → ℂ)) : Prop :=
  OptimalSubvarieties.Optimal
    (MixedShimura.hermitianDomain D μ₀) (MixedShimura.forms D μ₀ Γ)
    (MixedShimura.Special D μ₀ Γ) V W

def Comp (W Z : Set (Fin n → ℂ)) : Prop :=
  Maximal (fun Y =>
    OptimalSubvarieties.Subvariety
      (MixedShimura.hermitianDomain D μ₀) (MixedShimura.forms D μ₀ Γ) Y ∧ Y ⊆ Z) W

def OptimalBound (C : ℕ → ℕ) : Prop :=
  ∀ V, OptimalSubvarieties.Closed
      (MixedShimura.hermitianDomain D μ₀) (MixedShimura.forms D μ₀ Γ) V →
    (∃ δ, CutOutInWeight D μ₀ Γ δ V) ∧
    ∀ δ, CutOutInWeight D μ₀ Γ δ V →
      {W | OptimalWithin D μ₀ Γ V W}.Finite ∧
      {W | OptimalWithin D μ₀ Γ V W}.ncard ≤ C δ ∧
      ∀ W, OptimalWithin D μ₀ Γ V W →
        ∃ Z, CutOutInWeight D μ₀ Γ (C δ) Z ∧ Comp D μ₀ Γ W Z

def EffectiveBound : Prop :=
  ∀ (n : ℕ) (D : Datum n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ)) (s : ℕ),
    μ₀ ∈ MixedShimura.periodPoints D → Small D s → Index D μ₀ Γ s →
      OptimalBound D μ₀ Γ fun δ => ack 26 (δ + s + 1)

end MixedShimuraBounds

def Statement : Prop :=
  PureShimura.ZilberPink ∧ MixedShimura.ZilberPink ∧
  PureShimuraBounds.EffectiveBound ∧ MixedShimuraBounds.EffectiveBound

/-! ## Part II: Effective-to-Qualitative Pure and Mixed Shimura Reductions -/

namespace PureShimuraBounds

open PureShimura

/-- Helper bound: each structure constant `|L.c i j k|` is bounded by the triple sum of
`(L.c i j k).natAbs`. -/
lemma abs_lie_coeff_le_triple_sum {n : ℕ} (L : LieLattice n) (i j k : Fin n) :
    |L.c i j k| ≤
      ((∑ i' : Fin n, ∑ j' : Fin n, ∑ k' : Fin n, (L.c i' j' k').natAbs : ℕ) : ℤ) := by
  rw [Int.abs_eq_natAbs]
  have h1 : (L.c i j k).natAbs ≤ ∑ k' : Fin n, (L.c i j k').natAbs :=
    Finset.single_le_sum (f := fun k' : Fin n ↦ (L.c i j k').natAbs)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
  have h2 : (∑ k' : Fin n, (L.c i j k').natAbs) ≤
      ∑ j' : Fin n, ∑ k' : Fin n, (L.c i j' k').natAbs :=
    Finset.single_le_sum (f := fun j' : Fin n ↦ ∑ k' : Fin n, (L.c i j' k').natAbs)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  have h3 : (∑ j' : Fin n, ∑ k' : Fin n, (L.c i j' k').natAbs) ≤
      ∑ i' : Fin n, ∑ j' : Fin n, ∑ k' : Fin n, (L.c i' j' k').natAbs :=
    Finset.single_le_sum
      (f := fun i' : Fin n ↦ ∑ j' : Fin n, ∑ k' : Fin n, (L.c i' j' k').natAbs)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  exact_mod_cast le_trans h1 (le_trans h2 h3)

/-- **Unconditional Existence of Pure Shimura Size & Index Bound `s`:**
Every `L : LieLattice n` and arithmetic subgroup `Γ` (`PureShimura.Arithmetic L J₀ Γ`) admits an
explicit `s : ℕ` satisfying `Small L s ∧ Index L J₀ Γ s`. -/
theorem exists_small_and_index {n : ℕ} (L : LieLattice n) (J₀ : Fin n → ℝ)
    (Γ : Subgroup (GL (Fin n) ℤ)) (hArith : PureShimura.Arithmetic L J₀ Γ) :
    ∃ s : ℕ, Small L s ∧ Index L J₀ Γ s := by
  rcases hArith with ⟨hAut, T_set, hT_fin, hT_cov⟩
  classical
  let T : Finset (GL (Fin n) ℤ) := hT_fin.toFinset
  let cBound : ℕ := ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (L.c i j k).natAbs
  let s : ℕ := n + T.card + cBound
  refine ⟨s, ⟨by omega, ?_⟩, ⟨hAut, T, by omega, ?_⟩⟩
  · intro i j k
    have hc : |L.c i j k| ≤ (cBound : ℤ) := abs_lie_coeff_le_triple_sum L i j k
    have hs : (cBound : ℤ) ≤ (s : ℤ) := by omega
    exact le_trans hc hs
  · intro γ hγ
    obtain ⟨t, ht, htγ⟩ := hT_cov γ hγ
    exact ⟨t, hT_fin.mem_toFinset.mpr ht, htγ⟩

/-- **Effective-to-Qualitative Pure Shimura `OptFinite` Deduction:**
`PureShimuraBounds.EffectiveBound` unconditionally implies finiteness of `{W | Optimal L J₀ Γ V W}`
for every subvariety `V` of any arithmetic pure Shimura variety. -/
theorem effectiveBound_imp_optFinite (hEff : EffectiveBound)
    {n : ℕ} (L : LieLattice n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ))
    (hJ₀ : J₀ ∈ periodPoints L) (hArith : PureShimura.Arithmetic L J₀ Γ) :
    ∀ V, Subvariety L J₀ Γ V → {W | Optimal L J₀ Γ V W}.Finite := by
  obtain ⟨s, hSmall, hIdx⟩ := exists_small_and_index L J₀ Γ hArith
  intro V hSubV
  obtain ⟨⟨δ, hCut⟩, hBound⟩ := hEff n L J₀ Γ s hJ₀ hSmall hIdx V hSubV.1
  exact (hBound δ hCut).1

end PureShimuraBounds

namespace MixedShimuraBounds

open PureShimura MixedShimura

/-- Additive rational vector height `∑ i, (|num(x i)| + den(x i))`. -/
def vecHeight {n : ℕ} (x : Fin n → ℚ) : ℕ :=
  ∑ i : Fin n, ((x i).num.natAbs + (x i).den)

lemma heightAtMost_of_vecHeight_le {n s : ℕ} {x : Fin n → ℚ} (h : vecHeight x ≤ s) :
    HeightAtMost s x := by
  intro i
  have hi : (x i).num.natAbs + (x i).den ≤ vecHeight x := by
    unfold vecHeight
    exact Finset.single_le_sum (f := fun i' : Fin n ↦ (x i').num.natAbs + (x i').den)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  exact ⟨by omega, by omega⟩

/-- **Unconditional Existence of Mixed Shimura Size & Index Bound `s`:**
Every `D : MixedShimura.Datum n` and arithmetic subgroup `Γ` (`MixedShimura.Arithmetic D μ₀ Γ`)
admits an explicit `s : ℕ` satisfying `MixedShimuraBounds.Small D s ∧ Index D μ₀ Γ s` via
Noetherian finite generation of `D.u ≤ Fin n → ℚ`. -/
theorem exists_small_and_index {n : ℕ} (D : Datum n) (μ₀ : Fin n → ℂ)
    (Γ : Subgroup (GL (Fin n) ℤ)) (hArith : MixedShimura.Arithmetic D μ₀ Γ) :
    ∃ s : ℕ, Small D s ∧ Index D μ₀ Γ s := by
  rcases hArith with ⟨hAut, T_set, hT_fin, hT_cov⟩
  have hFG : D.u.FG := IsNoetherian.noetherian D.u
  rcases hFG with ⟨B, hB⟩
  classical
  let T : Finset (GL (Fin n) ℤ) := hT_fin.toFinset
  let cBound : ℕ := ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (D.L.c i j k).natAbs
  let bBound : ℕ := ∑ b ∈ B, vecHeight b
  let s : ℕ := n + T.card + cBound + vecHeight D.w + bBound
  refine ⟨s, ⟨by omega, ?_, ?_, ?_⟩, ⟨hAut, T, by omega, ?_⟩⟩
  · intro i j k
    have hc : |D.L.c i j k| ≤ (cBound : ℤ) :=
      PureShimuraBounds.abs_lie_coeff_le_triple_sum D.L i j k
    have hs : (cBound : ℤ) ≤ (s : ℤ) := by omega
    exact le_trans hc hs
  · exact heightAtMost_of_vecHeight_le (by omega : vecHeight D.w ≤ s)
  · calc D.u = Submodule.span ℚ (B : Set (Fin n → ℚ)) := hB.symm
      _ ≤ Submodule.span ℚ {x ∈ D.u | HeightAtMost s x} := by
          refine Submodule.span_mono fun b hb ↦ ?_
          have hb_mem : b ∈ D.u := hB ▸ Submodule.subset_span hb
          have hb_le : vecHeight b ≤ bBound :=
            Finset.single_le_sum (f := vecHeight) (fun _ _ ↦ Nat.zero_le _) hb
          exact ⟨hb_mem, heightAtMost_of_vecHeight_le (by omega : vecHeight b ≤ s)⟩
  · intro γ hγ
    obtain ⟨t, ht, htγ⟩ := hT_cov γ hγ
    exact ⟨t, hT_fin.mem_toFinset.mpr ht, htγ⟩

/-- **Effective-to-Qualitative Mixed Shimura `OptFinite` Deduction:**
`MixedShimuraBounds.EffectiveBound` unconditionally implies `OptimalSubvarieties.OptFinite` on any
arithmetic mixed Shimura variety `(hermitianDomain D μ₀, forms D μ₀ Γ, Special D μ₀ Γ)`. -/
theorem effectiveBound_imp_optFinite (hEff : EffectiveBound)
    {n : ℕ} (D : Datum n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ))
    (hμ₀ : μ₀ ∈ MixedShimura.periodPoints D) (hArith : MixedShimura.Arithmetic D μ₀ Γ) :
    OptimalSubvarieties.OptFinite
      (MixedShimura.hermitianDomain D μ₀) (MixedShimura.forms D μ₀ Γ)
      (MixedShimura.Special D μ₀ Γ) := by
  obtain ⟨s, hSmall, hIdx⟩ := exists_small_and_index D μ₀ Γ hArith
  intro V hSubV
  obtain ⟨⟨δ, hCut⟩, hBound⟩ := hEff n D μ₀ Γ s hμ₀ hSmall hIdx V hSubV.1
  exact (hBound δ hCut).1

end MixedShimuraBounds

/-! ## Part III: Combinatorial Habegger–Pila `OptFinite → AtypFinite` Engine & Full Reduction -/

namespace HabeggerPila

section AbstractCombinatorics

variable {α : Type*} {X : Set α} {Subvar SpecialSet : Set α → Prop}

def chains (Subvar : Set α → Prop) (W : Set α) : Set ℕ :=
  {m | ∃ c : Fin (m + 1) → Set α, StrictMono c ∧ ∀ i, Subvar (c i) ∧ c i ⊆ W}

def krullDim (Subvar : Set α → Prop) (W : Set α) : ℕ :=
  sSup (chains Subvar W)

def defect (Subvar SpecialSet : Set α → Prop) (W : Set α) : ℤ :=
  (sInf {m | ∃ S, SpecialSet S ∧ W ⊆ S ∧ krullDim Subvar S = m} : ℕ) -
    (krullDim Subvar W : ℤ)

def Optimal (Subvar SpecialSet : Set α → Prop) (V W : Set α) : Prop :=
  Subvar W ∧ W ⊆ V ∧
    ∀ W', Subvar W' → W ⊂ W' → W' ⊆ V →
      defect Subvar SpecialSet W < defect Subvar SpecialSet W'

def Atypical (Subvar SpecialSet : Set α → Prop) (S V W : Set α) : Prop :=
  ∃ T, SpecialSet T ∧ T ⊆ S ∧
    Maximal (fun Y => Subvar Y ∧ Y ⊆ V ∩ T) W ∧
    krullDim Subvar V + krullDim Subvar T < krullDim Subvar W + krullDim Subvar S

lemma chains_mono {Y Z : Set α} (hYZ : Y ⊆ Z) :
    chains Subvar Y ⊆ chains Subvar Z := by
  rintro m ⟨c, hmono, hc⟩
  exact ⟨c, hmono, fun i ↦ ⟨(hc i).1, (hc i).2.trans hYZ⟩⟩

lemma chains_subset_ambient (hSubX : ∀ W, Subvar W → W ⊆ X) (W : Set α) :
    chains Subvar W ⊆ chains Subvar X := by
  rintro m ⟨c, hmono, hc⟩
  exact ⟨c, hmono, fun i ↦ ⟨(hc i).1, hSubX (c i) (hc i).1⟩⟩

lemma chains_bddAbove {N : ℕ} (hSubX : ∀ W, Subvar W → W ⊆ X)
    (hGreatest : IsGreatest (chains Subvar X) N) (W : Set α) :
    BddAbove (chains Subvar W) :=
  ⟨N, fun _ hm ↦ hGreatest.2 (chains_subset_ambient hSubX W hm)⟩

lemma krullDim_le_top {N : ℕ} (hSubX : ∀ W, Subvar W → W ⊆ X)
    (hGreatest : IsGreatest (chains Subvar X) N) (W : Set α) :
    krullDim Subvar W ≤ N := by
  unfold krullDim
  by_cases hne : (chains Subvar W).Nonempty
  · exact csSup_le hne fun _ hm ↦ hGreatest.2 (chains_subset_ambient hSubX W hm)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]
    exact Nat.zero_le N

lemma zero_mem_chains {W : Set α} (hW : Subvar W) :
    0 ∈ chains Subvar W := by
  refine ⟨fun _ ↦ W, ?_, fun _ ↦ ⟨hW, Set.Subset.rfl⟩⟩
  intro i j hij
  omega

lemma krullDim_mem_chains {N : ℕ} (hSubX : ∀ W, Subvar W → W ⊆ X)
    (hGreatest : IsGreatest (chains Subvar X) N) {W : Set α} (hW : Subvar W) :
    krullDim Subvar W ∈ chains Subvar W :=
  Nat.sSup_mem ⟨0, zero_mem_chains hW⟩ (chains_bddAbove hSubX hGreatest W)

lemma krullDim_mono {N : ℕ} (hSubX : ∀ W, Subvar W → W ⊆ X)
    (hGreatest : IsGreatest (chains Subvar X) N) {Y Z : Set α}
    (hY : Subvar Y) (hYZ : Y ⊆ Z) :
    krullDim Subvar Y ≤ krullDim Subvar Z :=
  le_csSup (chains_bddAbove hSubX hGreatest Z)
    (chains_mono hYZ (krullDim_mem_chains hSubX hGreatest hY))

/-- Appending `Z` to a maximal chain in `Y` proves `krullDim Y + 1 ≤ krullDim Z` whenever
`Y ⊂ Z` are subvarieties. -/
theorem krullDim_strictMono {N : ℕ} (hSubX : ∀ W, Subvar W → W ⊆ X)
    (hGreatest : IsGreatest (chains Subvar X) N) {Y Z : Set α}
    (hY : Subvar Y) (hZ : Subvar Z) (hYZ : Y ⊂ Z) :
    krullDim Subvar Y + 1 ≤ krullDim Subvar Z := by
  set d : ℕ := krullDim Subvar Y
  obtain ⟨c, hmono, hc⟩ := krullDim_mem_chains hSubX hGreatest hY
  let c' : Fin (d + 2) → Set α :=
    fun i ↦ if h : (i : ℕ) < d + 1 then c ⟨i, h⟩ else Z
  have hmem : d + 1 ∈ chains Subvar Z := by
    refine ⟨c', ?_, ?_⟩
    · intro i j hij
      have hi : (i : ℕ) < d + 1 := by omega
      have hci : c' i = c ⟨i, hi⟩ := by
        dsimp only [c']
        exact dite_eq_left_of_eq_true (eq_true hi)
      rw [hci]
      by_cases hj : (j : ℕ) < d + 1
      · have hcj : c' j = c ⟨j, hj⟩ := by
          dsimp only [c']
          exact dite_eq_left_of_eq_true (eq_true hj)
        rw [hcj]
        exact hmono (Fin.mk_lt_mk.mpr hij)
      · have hcj : c' j = Z := by
          dsimp only [c']
          exact dite_eq_right_of_eq_false (eq_false hj)
        rw [hcj]
        exact Set.ssubset_of_subset_of_ssubset (hc ⟨i, hi⟩).2 hYZ
    · intro i
      by_cases hi : (i : ℕ) < d + 1
      · have hci : c' i = c ⟨i, hi⟩ := by
          dsimp only [c']
          exact dite_eq_left_of_eq_true (eq_true hi)
        rw [hci]
        exact ⟨(hc ⟨i, hi⟩).1, (hc ⟨i, hi⟩).2.trans hYZ.subset⟩
      · have hci : c' i = Z := by
          dsimp only [c']
          exact dite_eq_right_of_eq_false (eq_false hi)
        rw [hci]
        exact ⟨hZ, Set.Subset.rfl⟩
  exact le_csSup (chains_bddAbove hSubX hGreatest Z) hmem

/-- When `S₀` is the least special set containing `W`, `defect W = dim S₀ - dim W`. -/
lemma defect_eq_of_isLeast {N : ℕ} (hSubX : ∀ W, Subvar W → W ⊆ X)
    (hSpecSub : ∀ S, SpecialSet S → Subvar S)
    (hGreatest : IsGreatest (chains Subvar X) N)
    {W S₀ : Set α} (hLeastS₀ : IsLeast {S | SpecialSet S ∧ W ⊆ S} S₀) :
    defect Subvar SpecialSet W =
      (krullDim Subvar S₀ : ℤ) - (krullDim Subvar W : ℤ) := by
  unfold defect
  congr 2
  apply le_antisymm
  · exact Nat.sInf_le ⟨S₀, hLeastS₀.1.1, hLeastS₀.1.2, rfl⟩
  · refine le_csInf ⟨krullDim Subvar S₀, S₀, hLeastS₀.1.1, hLeastS₀.1.2, rfl⟩ ?_
    rintro m ⟨S', hSpecS', hWS', rfl⟩
    exact krullDim_mono hSubX hGreatest (hSpecSub S₀ hLeastS₀.1.1)
      (hLeastS₀.2 ⟨hSpecS', hWS'⟩)

/-- Every subvariety `W ⊆ V` enlarges to an `Optimal` subvariety `Q` of `V` with `W ⊆ Q` and
`defect Q ≤ defect W` by choosing `Q` of maximal Krull dimension among `{U | W ⊆ U ⊆ V ∧
defect U ≤ defect W}`. -/
theorem exists_optimal_superset {N : ℕ} (hSubX : ∀ W, Subvar W → W ⊆ X)
    (hGreatest : IsGreatest (chains Subvar X) N)
    {V W : Set α} (hSubW : Subvar W) (hWV : W ⊆ V) :
    ∃ Q, Optimal Subvar SpecialSet V Q ∧ W ⊆ Q ∧
      defect Subvar SpecialSet Q ≤ defect Subvar SpecialSet W := by
  let D : Set ℕ :=
    {d | ∃ U, Subvar U ∧ W ⊆ U ∧ U ⊆ V ∧
      defect Subvar SpecialSet U ≤ defect Subvar SpecialSet W ∧ krullDim Subvar U = d}
  have hD_ne : D.Nonempty :=
    ⟨krullDim Subvar W, W, hSubW, Set.Subset.rfl, hWV, le_refl _, rfl⟩
  have hD_bdd : BddAbove D := by
    refine ⟨N, ?_⟩
    rintro d ⟨U, _, _, _, _, rfl⟩
    exact krullDim_le_top hSubX hGreatest U
  obtain ⟨Q, hSubQ, hWQ, hQV, hdefQW, hdimQ⟩ := Nat.sSup_mem hD_ne hD_bdd
  refine ⟨Q, ⟨hSubQ, hQV, fun W' hSubW' hQW' hW'V ↦ ?_⟩, hWQ, hdefQW⟩
  by_contra hnot
  push Not at hnot
  have hmem' : krullDim Subvar W' ∈ D :=
    ⟨W', hSubW', hWQ.trans hQW'.subset, hW'V, le_trans hnot hdefQW, rfl⟩
  have hle : krullDim Subvar W' ≤ krullDim Subvar Q := by
    rw [hdimQ]
    exact le_csSup hD_bdd hmem'
  have hgt : krullDim Subvar Q + 1 ≤ krullDim Subvar W' :=
    krullDim_strictMono hSubX hGreatest hSubQ hSubW' hQW'
  omega

/-- **Abstract Habegger–Pila `OptFinite → AtypFinite` Theorem:**
Under the ambient chain bound `IsGreatest (chains X) N`, subvarietyhood of special sets, and
existence of special hulls `⟨W⟩`, finiteness of optimal subvarieties implies finiteness of maximal
atypical subvarieties (`𝒬 = {Q | Optimal V Q ∧ Atypical S V Q}`). -/
theorem optFinite_imp_atypFinite {N : ℕ}
    (hSubX : ∀ W, Subvar W → W ⊆ X)
    (hSpecSub : ∀ S, SpecialSet S → Subvar S)
    (hGreatest : IsGreatest (chains Subvar X) N)
    (hLeast : ∀ W, Subvar W → ∃ S, IsLeast {S | SpecialSet S ∧ W ⊆ S} S)
    (hOptFin : ∀ V, Subvar V → {W | Optimal Subvar SpecialSet V W}.Finite) :
    ∀ S V, SpecialSet S → Subvar V → V ⊆ S →
      ∃ 𝒬 : Set (Set α), 𝒬.Finite ∧
        (∀ Q ∈ 𝒬, Atypical Subvar SpecialSet S V Q) ∧
        ∀ W, Atypical Subvar SpecialSet S V W → ∃ Q ∈ 𝒬, W ⊆ Q := by
  intro S V hSpecS hSubV hVS
  let 𝒬 : Set (Set α) :=
    {Q | Optimal Subvar SpecialSet V Q ∧ Atypical Subvar SpecialSet S V Q}
  have h𝒬_fin : 𝒬.Finite :=
    (hOptFin V hSubV).subset fun _ hQ ↦ hQ.1
  refine ⟨𝒬, h𝒬_fin, fun _ hQ ↦ hQ.2, fun W hAtypW ↦ ?_⟩
  rcases hAtypW with ⟨T, hSpecT, hTS, hMaxW, hDimLt⟩
  have hSubW : Subvar W := hMaxW.1.1
  have hWV : W ⊆ V := hMaxW.1.2.trans Set.inter_subset_left
  have hWT : W ⊆ T := hMaxW.1.2.trans Set.inter_subset_right
  obtain ⟨SW, hLeastW⟩ := hLeast W hSubW
  have hSW_le_T : krullDim Subvar SW ≤ krullDim Subvar T :=
    krullDim_mono hSubX hGreatest (hSpecSub SW hLeastW.1.1) (hLeastW.2 ⟨hSpecT, hWT⟩)
  have hdefW_eq : defect Subvar SpecialSet W =
      (krullDim Subvar SW : ℤ) - (krullDim Subvar W : ℤ) :=
    defect_eq_of_isLeast hSubX hSpecSub hGreatest hLeastW
  have hdefW_lt : defect Subvar SpecialSet W <
      (krullDim Subvar S : ℤ) - (krullDim Subvar V : ℤ) := by
    omega
  obtain ⟨Q, hOptQ, hWQ, hdefQW⟩ := exists_optimal_superset hSubX hGreatest hSubW hWV
  obtain ⟨TQ, hLeastQ⟩ := hLeast Q hOptQ.1
  have hdefQ_eq : defect Subvar SpecialSet Q =
      (krullDim Subvar TQ : ℤ) - (krullDim Subvar Q : ℤ) :=
    defect_eq_of_isLeast hSubX hSpecSub hGreatest hLeastQ
  have hAtypQ : Atypical Subvar SpecialSet S V Q := by
    refine ⟨TQ, hLeastQ.1.1, hLeastQ.2 ⟨hSpecS, hOptQ.2.1.trans hVS⟩, ?_, ?_⟩
    · refine ⟨⟨hOptQ.1, Set.subset_inter hOptQ.2.1 hLeastQ.1.2⟩,
        fun Y ⟨hSubY, hYVT⟩ hQY ↦ ?_⟩
      by_contra hnot
      have hssub : Q ⊂ Y := ⟨hQY, hnot⟩
      have hOptLt : defect Subvar SpecialSet Q < defect Subvar SpecialSet Y :=
        hOptQ.2.2 Y hSubY hssub (hYVT.trans Set.inter_subset_left)
      obtain ⟨SY, hLeastY⟩ := hLeast Y hSubY
      have hSY_le_TQ : krullDim Subvar SY ≤ krullDim Subvar TQ :=
        krullDim_mono hSubX hGreatest (hSpecSub SY hLeastY.1.1)
          (hLeastY.2 ⟨hLeastQ.1.1, hYVT.trans Set.inter_subset_right⟩)
      have hdefY_eq : defect Subvar SpecialSet Y =
          (krullDim Subvar SY : ℤ) - (krullDim Subvar Y : ℤ) :=
        defect_eq_of_isLeast hSubX hSpecSub hGreatest hLeastY
      have hdimQY : krullDim Subvar Q + 1 ≤ krullDim Subvar Y :=
        krullDim_strictMono hSubX hGreatest hOptQ.1 hSubY hssub
      omega
    · omega
  exact ⟨Q, ⟨hOptQ, hAtypQ⟩, hWQ⟩

end AbstractCombinatorics

end HabeggerPila

namespace OptimalSubvarieties

lemma subvariety_subset_ambient {A : Type} {X : Set A} {𝓕 : Set (A → ℂ)} {W : Set A}
    (hW : Subvariety X 𝓕 W) : W ⊆ X := by
  rcases hW.1 with ⟨_, _, rfl⟩
  intro p hp
  exact hp.1

/-- **Combinatorial Habegger–Pila `OptFinite → AtypFinite` in `OptimalSubvarieties`:**
Under the chain and special-hull clauses of `ZilberPinkHolds`, `OptFinite` implies `AtypFinite`
with zero extra hypotheses. -/
theorem optFinite_imp_atypFinite {A : Type} (X : Set A) (𝓕 : Set (A → ℂ))
    (SpecialSet : Set A → Prop) {N : ℕ}
    (hSpecSub : ∀ S, SpecialSet S → Subvariety X 𝓕 S)
    (hGreatest : IsGreatest (chains X 𝓕 X) N)
    (hLeast : ∀ W, Subvariety X 𝓕 W → ∃ S, IsLeast {S | SpecialSet S ∧ W ⊆ S} S)
    (hOpt : OptFinite X 𝓕 SpecialSet) :
    AtypFinite X 𝓕 SpecialSet :=
  HabeggerPila.optFinite_imp_atypFinite
    (fun _ hW ↦ subvariety_subset_ambient hW) hSpecSub hGreatest hLeast hOpt

/-- Equivalence eliminating `AtypFinite` from `OptimalSubvarieties.ZilberPinkHolds`. -/
theorem zilberPinkHolds_iff_optFinite {A : Type} (X : Set A) (𝓕 : Set (A → ℂ))
    (SpecialSet : Set A → Prop) (R : A → A → Prop) (N : ℕ) :
    ZilberPinkHolds X 𝓕 SpecialSet R N ↔
      ((∀ p ∈ X, Subvariety X 𝓕 (hull R {p})) ∧
        (∀ W, Closed X 𝓕 W → hull R W = W) ∧
        (∀ S, SpecialSet S → Subvariety X 𝓕 S) ∧
        IsGreatest (chains X 𝓕 X) N ∧
        ∀ W, Subvariety X 𝓕 W → ∃ S, IsLeast {S | SpecialSet S ∧ W ⊆ S} S) ∧
      OptFinite X 𝓕 SpecialSet := by
  unfold ZilberPinkHolds
  constructor
  · rintro ⟨hW, hOpt, _⟩
    exact ⟨hW, hOpt⟩
  · rintro ⟨hW, hOpt⟩
    exact ⟨hW, hOpt,
      optFinite_imp_atypFinite X 𝓕 SpecialSet hW.2.2.1 hW.2.2.2.1 hW.2.2.2.2 hOpt⟩

end OptimalSubvarieties

namespace PureShimura

lemma subvariety_subset_hermitianDomain {n : ℕ} {L : LieLattice n} {J₀ : Fin n → ℝ}
    {Γ : Subgroup (GL (Fin n) ℤ)} {W : Set (Fin n → ℝ)}
    (hW : Subvariety L J₀ Γ W) : W ⊆ hermitianDomain L J₀ := by
  rcases hW.1 with ⟨_, _, rfl⟩
  intro J hJ
  exact hJ.1

/-- **Combinatorial Habegger–Pila `OptFinite → AtypFinite` in `PureShimura`:**
Under `PureShimura.WellDefined L J₀ Γ`, finiteness of optimal subvarieties implies
`PureShimura.AtypFinite L J₀ Γ`. -/
theorem optFinite_imp_atypFinite {n : ℕ} (L : LieLattice n) (J₀ : Fin n → ℝ)
    (Γ : Subgroup (GL (Fin n) ℤ)) (hWD : WellDefined L J₀ Γ)
    (hOpt : ∀ V, Subvariety L J₀ Γ V → {W | Optimal L J₀ Γ V W}.Finite) :
    AtypFinite L J₀ Γ :=
  HabeggerPila.optFinite_imp_atypFinite
    (fun _ hW ↦ subvariety_subset_hermitianDomain hW)
    hWD.2.1 hWD.2.2.1 hWD.2.2.2 hOpt

end PureShimura

/-- Structural well-definedness of pure Shimura subvarieties across all arithmetic data. -/
def PureWellDefinedAll : Prop :=
  ∀ (n : ℕ) (L : PureShimura.LieLattice n) (J₀ : Fin n → ℝ)
    (Γ : Subgroup (GL (Fin n) ℤ)),
    J₀ ∈ PureShimura.periodPoints L → PureShimura.Arithmetic L J₀ Γ →
      PureShimura.WellDefined L J₀ Γ

/-- Structural well-definedness of mixed Shimura subvarieties across all arithmetic data. -/
def MixedWellDefinedAll : Prop :=
  ∀ (n : ℕ) (D : MixedShimura.Datum n) (μ₀ : Fin n → ℂ)
    (Γ : Subgroup (GL (Fin n) ℤ)),
    μ₀ ∈ MixedShimura.periodPoints D → MixedShimura.Arithmetic D μ₀ Γ →
      (∀ p ∈ MixedShimura.hermitianDomain D μ₀,
        OptimalSubvarieties.Subvariety
          (MixedShimura.hermitianDomain D μ₀) (MixedShimura.forms D μ₀ Γ)
          (OptimalSubvarieties.hull (MixedShimura.OrbitEquivalent D Γ) {p})) ∧
      (∀ W, OptimalSubvarieties.Closed
          (MixedShimura.hermitianDomain D μ₀) (MixedShimura.forms D μ₀ Γ) W →
        OptimalSubvarieties.hull (MixedShimura.OrbitEquivalent D Γ) W = W) ∧
      (∀ S, MixedShimura.Special D μ₀ Γ S →
        OptimalSubvarieties.Subvariety
          (MixedShimura.hermitianDomain D μ₀) (MixedShimura.forms D μ₀ Γ) S) ∧
      IsGreatest
        (OptimalSubvarieties.chains
          (MixedShimura.hermitianDomain D μ₀) (MixedShimura.forms D μ₀ Γ)
          (MixedShimura.hermitianDomain D μ₀))
        (MixedShimura.complexDimension D μ₀ - Module.finrank ℚ D.u) ∧
      ∀ W, OptimalSubvarieties.Subvariety
          (MixedShimura.hermitianDomain D μ₀) (MixedShimura.forms D μ₀ Γ) W →
        ∃ S, IsLeast {S | MixedShimura.Special D μ₀ Γ S ∧ W ⊆ S} S

/-- **Top-Level `ZilberPinkConjecture.Statement` Equivalence:**
In the presence of `PureShimuraBounds.EffectiveBound` and `MixedShimuraBounds.EffectiveBound`,
all four qualitative finiteness assertions (`Pure OptFinite`, `Pure AtypFinite`,
`Mixed OptFinite`, `Mixed AtypFinite`) are redundant. -/
theorem zilberPink_statement_iff :
    Statement ↔
      PureWellDefinedAll ∧ MixedWellDefinedAll ∧
      PureShimuraBounds.EffectiveBound ∧ MixedShimuraBounds.EffectiveBound := by
  unfold Statement
  constructor
  · rintro ⟨hPure, hMixed, hEffP, hEffM⟩
    refine ⟨?_, ?_, hEffP, hEffM⟩
    · intro n L J₀ Γ hJ₀ hArith
      exact (hPure n L J₀ Γ hJ₀ hArith).1
    · intro n D μ₀ Γ hμ₀ hArith
      exact (hMixed n D μ₀ Γ hμ₀ hArith).1
  · rintro ⟨hPureWD, hMixedWD, hEffP, hEffM⟩
    refine ⟨?_, ?_, hEffP, hEffM⟩
    · intro n L J₀ Γ hJ₀ hArith
      have hWD := hPureWD n L J₀ Γ hJ₀ hArith
      have hOpt := PureShimuraBounds.effectiveBound_imp_optFinite hEffP L J₀ Γ hJ₀ hArith
      exact ⟨hWD, hOpt, PureShimura.optFinite_imp_atypFinite L J₀ Γ hWD hOpt⟩
    · intro n D μ₀ Γ hμ₀ hArith
      have hWD := hMixedWD n D μ₀ Γ hμ₀ hArith
      have hOpt := MixedShimuraBounds.effectiveBound_imp_optFinite hEffM D μ₀ Γ hμ₀ hArith
      exact (OptimalSubvarieties.zilberPinkHolds_iff_optFinite _ _ _ _ _).mpr ⟨hWD, hOpt⟩

end ZilberPinkConjecture

end
