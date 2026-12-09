/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ArithmeticJets
public import ArithmeticJets.AbcAndRidoutBridges
public import Mathlib.Computability.Partrec
public import Mathlib.Data.Nat.Log
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic

/-!
# Relative `abc` All-Degrees Diagonal Deductions and Effective Subspace-to-Roth Bridges

This module imports the verbatim specification of `AbcInequalityRelative` and
`AbcInequalityRationals` from `ArithmeticJets.AbcAndRidoutBridges`, formalizes the verbatim
specification of `EffectiveSubspace` (`infiniteNorm`, `finiteNorm`, `relativeLogHeight`,
`affineHeight`, `formHeight`, `listHeight`, `leftHandSide`, `Frames`, `singleBound`,
`exists_hyperplane_of_singleBound`, and `Statement`, leaving the open Diophantine conjectures
themselves open), and proves two families of unconditional theorems and cross-archive deductions:

1. **`AbcInequalityRelative` `r = 1` Diagonal All-Degrees `SlopeOneWith` Deduction, Monotonicity,
   Computability, & Rational `abc` Specialization:**
   - **Diagonal `r = 1` Specialization (`relativeAt_one_imp_allFieldsAt_tight`,
     `relativeAt_one_imp_allFieldsAt`, `abcRelativeFixedDegree_imp_slopeOneWith`):**
     Specializing `RelativeForm.RelativeAt 1 n C E` along the identity algebra `k := F`
     (`Algebra.id F`, `Module.finrank F F = 1`) across *every* number field `F` of arbitrary degree
     `[F : ℚ]` yields `ConstantSlope.AllFieldsAt (1 + 1 / ((n : ℝ) + 1)) (C + 2) C E`
     unconditionally (using `0 ≤ Real.log |(discr F : ℝ)|` from `1 ≤ |discr F|` in `ℤ` and
     `1 + 1 / ((n : ℝ) + 1) + C ≤ C + 2`). Consequently, the `r = 1` slice of
     `FixedDegree.AbcRelativeFixedDegree` alone implies uniform all-degrees `SlopeOneWith`.
   - **Four-Parameter Monotonicity, Tower Computability, & Rational `abc`
     (`allFieldsAt_mono`, `slopeOneWith_mono`, `slopeTwoWith_mono`,
     `computable_abcRelative_towers`, `allFieldsAt_imp_naturalInequalityAt`,
     `relativeAt_one_imp_naturalInequalityAt`):**
     Proves upward monotonicity of `AllFieldsAt A B C E` in all four parameters, primitive
     recursiveness and computability of all six explicit tower functions in
     `AbcInequalityRelative`, and direct specialization of `AllFieldsAt (1 + ε) B C E` and
     `RelativeAt 1 n C E` at `F = ℚ` (`finrank ℚ ℚ = 1`, `discr ℚ = 1`) to
     `AbcInequalityRationals.AbcStatement.NaturalInequalityAt` and
     `AbcInequalityFields.AbcStatement.SharpInequalityAt 1`.

2. **`EffectiveSubspace` Computability, Adelic Height Identities, & `r = 2` Subspace-to-Roth
   Hyperplane Height and Northcott Finiteness Deduction:**
   - **Primitive Recursiveness of `Nat.log 2` & `singleBound`
     (`primrec_nat_log2`, `primrec_singleBound_uncurried`, `computable_singleBound_uncurried`,
     `primrec₂_singleBound`, `computable₂_singleBound`):**
     Proves `Primrec (Nat.log 2)` via a one-step power-threshold recurrence and deduces `Primrec`
     and `Computable` for `EffectiveSubspace.Arithmetic.Roth.Subspace.singleBound`.
   - **Positivity, Nonnegativity, & `Height.mulHeight` / `Height.logHeight` Comparison
     (`infiniteNorm_nonneg`, `infiniteNorm_pos_of_ne_zero`, `finiteNorm_nonneg`,
     `finiteNorm_pos_of_ne_zero`, `relativeLogHeight_eq_mulHeight`,
     `one_le_relativeLogHeight_of_ne_zero`, `relativeLogHeight_nonneg`,
     `affineHeight_eq_logHeight_div`, `affineHeight_nonneg`, `formHeight_nonneg`,
     `listHeight_nonneg`):**
     Identifies `relativeLogHeight x = Height.mulHeight x` for all `x ≠ 0` and proves `0` at
     `x = 0` via infinite-place multiplicity weight `∑ w, w.mult = [K : ℚ] > 0`, establishing
     unconditional nonnegativity of `affineHeight`, `formHeight`, and `listHeight` for all `n, R`.
   - **`r = 2` Subspace-to-Roth Hyperplane Height & Northcott Finiteness Bridge
     (`hyperplane_orth_ratio_logHeight₁_eq`, `hyperplane_orth_ratio_logHeight₁_le`,
     `finite_ratios_of_hyperplane_bound`, `effectiveSubspace_r2_imp_finite_approx_ratios`):**
     For `x : Fin 2 → K` with `x 0 ≠ 0`, any nonzero orthogonal `y : Fin 2 → K` (`y ⬝ᵥ x = 0`) has
     `y 1 ≠ 0`, `x 1 / x 0 = -y 0 / y 1`, and exact height identity
     `Height.logHeight₁ (x 1 / x 0) = (Module.finrank ℚ K : ℝ) * affineHeight y`. Combining the
     small-height regime (`affineHeight x ≤ singleBound ...`) with the hyperplane regime
     (`singleBound ... < affineHeight x`) proves that under `EffectiveSubspace.Statement`, for any
     `r = 2` frame `(L, T, fI, fF)`, the entire set of projective ratios `x 1 / x 0 ∈ K` of nonzero
     solutions `x` (`x 0 ≠ 0`) to the `r = 2` Subspace inequality is Northcott-finite.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

/-! ## Part 1: Verbatim Specification Definitions from `EffectiveSubspace` -/

namespace EffectiveSubspace

section

noncomputable section

namespace Arithmetic.Roth.Subspace

open NumberField

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def infiniteNorm (w : InfinitePlace K) (x : Fin n → K) : ℝ := ⨆ i : Fin n, w (x i)

def finiteNorm (v : FinitePlace K) (x : Fin n → K) : ℝ := ⨆ i : Fin n, v (x i)

def relativeLogHeight (x : Fin n → K) : ℝ :=
  (∏ w : InfinitePlace K, infiniteNorm w x ^ w.mult) * ∏ᶠ v : FinitePlace K, finiteNorm v x

def affineHeight (x : Fin n → K) : ℝ := Real.log (relativeLogHeight x) / (Module.finrank ℚ K : ℝ)

def formHeight (l : Fin n → K) : ℝ := affineHeight (Fin.cons 1 l : Fin (n + 1) → K)

def listHeight {R : ℕ} (L : Fin R → Fin n → K) : ℝ := ⨆ r : Fin R, formHeight (L r)

def leftHandSide {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (fI : InfinitePlace K → Fin n → Fin R) (fF : FinitePlace K → Fin n → Fin R)
    (x : Fin n → K) : ℝ :=
  (∏ w : InfinitePlace K, ∏ i : Fin n, (w (L (fI w i) ⬝ᵥ x) / infiniteNorm w x) ^ w.mult) *
    ∏ v ∈ T, ∏ i : Fin n, v (L (fF v i) ⬝ᵥ x) / finiteNorm v x

def Frames {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (fI : InfinitePlace K → Fin n → Fin R) (fF : FinitePlace K → Fin n → Fin R) : Prop :=
  (∀ w, LinearIndependent K fun i => L (fI w i)) ∧
    ∀ v ∈ T, LinearIndependent K fun i => L (fF v i)

end Arithmetic.Roth.Subspace

end

end

namespace Arithmetic.Roth.Subspace

def singleBound (n R d t : ℕ) : ℕ :=
  2 ^ ((16 * (n + R + 1)) ^ (3 * n + 70) *
    ((d + 1) ^ 7 * (t + 1) ^ 6 * (Nat.log 2 ((d + 1) * (t + 1)) + 1) ^ 7))

end Arithmetic.Roth.Subspace

namespace ExplicitBounds.SubspaceTheorem

open Arithmetic Arithmetic.Roth Arithmetic.Roth.Subspace

open _root_.NumberField Module

set_option linter.unusedVariables false in
def exists_hyperplane_of_singleBound : Prop :=
  ∀ (r R n : ℕ) (K : Type) [Field K] [NumberField K]
    (L : Fin R → Fin r → K) (T : Finset (FinitePlace K)) (fI : InfinitePlace K → Fin r → Fin R)
    (fF : FinitePlace K → Fin r → Fin R) (hr : 2 ≤ r) (hF : Frames L T fI fF) (x : Fin r → K)
    (hx : x ≠ 0)
    (hle : leftHandSide L T fI fF x ≤
      Real.exp (-(r + 1 / ((n : ℝ) + 1)) * finrank ℚ K * affineHeight x))
    (hlt : singleBound r R (finrank ℚ K) n * (1 + listHeight L + Real.log |(discr K : ℝ)| +
        ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)) < affineHeight x),
    ∃ y : Fin r → K, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ affineHeight y ≤ 4 ^ r * (r + 1) ^ 2 * (1 + listHeight L)

end ExplicitBounds.SubspaceTheorem

def Statement : Prop :=
  ExplicitBounds.SubspaceTheorem.exists_hyperplane_of_singleBound

end EffectiveSubspace

/-! ## Part 2: `AbcInequalityRelative` Diagonal `r = 1` All-Degrees `SlopeOneWith` & Bridges -/

namespace ArithmeticJets.RelativeAbcAndSubspaceBridges

section RelativeAbc

open NumberField Height IsDedekindDomain Module
open AbcInequalityRelative
open AbcInequalityRelative.AbcStatement
open AbcInequalityRelative.Arithmetic.RelativeForm
open AbcInequalityRelative.Arithmetic.FixedDegree
open AbcInequalityRelative.Arithmetic.ConstantSlope

/-- Every natural-number logarithm `Real.log (m : ℝ)` is nonnegative (including `m = 0`). -/
lemma log_natCast_nonneg (m : ℕ) : 0 ≤ Real.log (m : ℝ) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm)

/-- Nonnegativity of `logarithmicRadical x` on any number field `F`. -/
lemma logarithmicRadical_nonneg {F : Type} [Field F] [NumberField F] (x : F) :
    0 ≤ logarithmicRadical x := by
  unfold logarithmicRadical
  refine div_nonneg ?_ (Nat.cast_nonneg _)
  refine finsum_nonneg fun v => finsum_nonneg fun _ => ?_
  exact log_natCast_nonneg _

/-- For every number field `F`, `1 ≤ |(discr F : ℝ)|`, so
`0 ≤ Real.log |(discr F : ℝ)| / [F : ℚ]`. -/
lemma discrLogRatio_nonneg (F : Type) [Field F] [NumberField F] :
    0 ≤ Real.log |(discr F : ℝ)| / (finrank ℚ F : ℝ) := by
  have hne : discr F ≠ 0 := NumberField.discr_ne_zero F
  have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs hne
  exact div_nonneg (Real.log_nonneg h1) (Nat.cast_nonneg _)

/-- For every number field `F`, `1 ≤ 1 + Real.log (finrank ℚ F)`. -/
lemma one_le_one_add_log_finrank (F : Type) [Field F] [NumberField F] :
    (1 : ℝ) ≤ 1 + Real.log (finrank ℚ F : ℝ) := by
  have hpos : 1 ≤ finrank ℚ F := Module.finrank_pos (R := ℚ) (M := F)
  have hlog : 0 ≤ Real.log (finrank ℚ F : ℝ) := Real.log_nonneg (by exact_mod_cast hpos)
  linarith

/-- **Tight `r = 1` Diagonal Specialization (`k := F`, `Algebra.id F`):**
Specializing `RelativeAt 1 n C E` to the trivial degree-1 extension `F / F` (`finrank F F = 1`)
yields `AllFieldsAt (1 + 1 / ((n : ℝ) + 1)) (1 + 1 / ((n : ℝ) + 1) + C) C E` across all number
fields `F` of arbitrary degree `[F : ℚ]`. -/
theorem relativeAt_one_imp_allFieldsAt_tight {n C E : ℕ} (hRel : RelativeAt 1 n C E) :
    AllFieldsAt (1 + 1 / ((n : ℝ) + 1)) (1 + 1 / ((n : ℝ) + 1) + (C : ℝ)) C E := by
  intro F instF instNF x hx0 hx1
  let _ : Algebra F F := Algebra.id F
  have hfin : finrank F F = 1 := Module.finrank_self F
  have hbound := hRel F F hfin x hx0 hx1
  linarith

/-- **Unconditional `r = 1` Diagonal Specialization to Integer Discriminant Slope `C + 2`:**
`RelativeAt 1 n C E` unconditionally implies `AllFieldsAt (1 + 1 / ((n : ℝ) + 1)) (C + 2) C E`
across all number fields `F` of arbitrary degree. -/
theorem relativeAt_one_imp_allFieldsAt {n C E : ℕ} (hRel : RelativeAt 1 n C E) :
    AllFieldsAt (1 + 1 / ((n : ℝ) + 1)) ((C + 2 : ℕ) : ℝ) C E := by
  intro F instF instNF x hx0 hx1
  have htight := relativeAt_one_imp_allFieldsAt_tight hRel F x hx0 hx1
  have hdisc := discrLogRatio_nonneg F
  have hfrac : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  have hB : 1 + 1 / ((n : ℝ) + 1) + (C : ℝ) ≤ ((C + 2 : ℕ) : ℝ) := by
    push_cast
    linarith
  have hmul := mul_le_mul_of_nonneg_right hB hdisc
  linarith

/-- Explicit tower `C`-parameter from the `r = 1` slice of `AbcRelativeFixedDegree`. -/
def diagSlopeOneC (t : ℕ) : ℕ :=
  2 ^ 2 ^ ((1 + 3).factorial ^ 160 * (t + 2) ^ 2)

/-- Explicit tower `E`-parameter from the `r = 1` slice of `AbcRelativeFixedDegree`. -/
def diagSlopeOneE (t : ℕ) : ℕ :=
  2 ^ ((1 + 3).factorial ^ 160 * (t + 2) ^ 2)

/-- Explicit tower `B`-parameter `C₁(t) + 2` for the `r = 1` all-degrees `SlopeOneWith`
deduction. -/
def diagSlopeOneB (t : ℕ) : ℕ :=
  diagSlopeOneC t + 2

/-- **Unconditional Deduction `AbcRelativeFixedDegree → SlopeOneWith`:**
The `r = 1` slice of `FixedDegree.AbcRelativeFixedDegree` unconditionally implies uniform
all-degrees `ConstantSlope.SlopeOneWith diagSlopeOneB diagSlopeOneC diagSlopeOneE` across all
number fields `F` of arbitrary degree `[F : ℚ]`. -/
theorem abcRelativeFixedDegree_imp_slopeOneWith (hFixed : AbcRelativeFixedDegree) :
    SlopeOneWith diagSlopeOneB diagSlopeOneC diagSlopeOneE := by
  intro t
  have h1 : RelativeAt 1 t (diagSlopeOneC t) (diagSlopeOneE t) := hFixed 1 t
  exact relativeAt_one_imp_allFieldsAt h1

/-- **Four-Parameter Monotonicity of `ConstantSlope.AllFieldsAt`:**
`AllFieldsAt A B C E` is upward monotone in `A`, `B`, `C`, and `E`. -/
theorem allFieldsAt_mono {A₁ A₂ B₁ B₂ : ℝ} {C₁ C₂ E₁ E₂ : ℕ}
    (hA : A₁ ≤ A₂) (hB : B₁ ≤ B₂) (hC : C₁ ≤ C₂) (hE : E₁ ≤ E₂)
    (h : AllFieldsAt A₁ B₁ C₁ E₁) :
    AllFieldsAt A₂ B₂ C₂ E₂ := by
  intro F instF instNF x hx0 hx1
  have h0 := h F x hx0 hx1
  have hrad := logarithmicRadical_nonneg x
  have hdisc := discrLogRatio_nonneg F
  have hbase := one_le_one_add_log_finrank F
  have hpow :
      (1 + Real.log (finrank ℚ F : ℝ)) ^ E₁ ≤ (1 + Real.log (finrank ℚ F : ℝ)) ^ E₂ :=
    pow_le_pow_right₀ hbase hE
  have hpow_nonneg : 0 ≤ (1 + Real.log (finrank ℚ F : ℝ)) ^ E₁ := by positivity
  have hC_real : (C₁ : ℝ) ≤ (C₂ : ℝ) := by exact_mod_cast hC
  have h1 : A₁ * logarithmicRadical x ≤ A₂ * logarithmicRadical x :=
    mul_le_mul_of_nonneg_right hA hrad
  have h2 :
      B₁ * (Real.log |(discr F : ℝ)| / (finrank ℚ F : ℝ)) ≤
        B₂ * (Real.log |(discr F : ℝ)| / (finrank ℚ F : ℝ)) :=
    mul_le_mul_of_nonneg_right hB hdisc
  have h3 :
      (C₁ : ℝ) * (1 + Real.log (finrank ℚ F : ℝ)) ^ E₁ ≤
        (C₂ : ℝ) * (1 + Real.log (finrank ℚ F : ℝ)) ^ E₂ := by
    calc
      (C₁ : ℝ) * (1 + Real.log (finrank ℚ F : ℝ)) ^ E₁
        ≤ (C₂ : ℝ) * (1 + Real.log (finrank ℚ F : ℝ)) ^ E₁ :=
          mul_le_mul_of_nonneg_right hC_real hpow_nonneg
      _ ≤ (C₂ : ℝ) * (1 + Real.log (finrank ℚ F : ℝ)) ^ E₂ :=
          mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
  linarith

/-- Monotonicity of `SlopeOneWith B C E` with respect to pointwise growth of `B, C, E`. -/
theorem slopeOneWith_mono {B₁ B₂ C₁ C₂ E₁ E₂ : ℕ → ℕ}
    (hB : ∀ t, B₁ t ≤ B₂ t) (hC : ∀ t, C₁ t ≤ C₂ t) (hE : ∀ t, E₁ t ≤ E₂ t)
    (h : SlopeOneWith B₁ C₁ E₁) :
    SlopeOneWith B₂ C₂ E₂ :=
  fun t => allFieldsAt_mono le_rfl (by exact_mod_cast hB t) (hC t) (hE t) (h t)

/-- Monotonicity of `SlopeTwoWith C E` with respect to `(∀ t, C₁ t ≤ C₂ t)` and `E₁ ≤ E₂`. -/
theorem slopeTwoWith_mono {C₁ C₂ : ℕ → ℕ} {E₁ E₂ : ℕ}
    (hC : ∀ t, C₁ t ≤ C₂ t) (hE : E₁ ≤ E₂) (h : SlopeTwoWith C₁ E₁) :
    SlopeTwoWith C₂ E₂ :=
  fun t => allFieldsAt_mono le_rfl le_rfl (hC t) hE (h t)

/-- Two-variable tower `C(r, n)` in `AbcInequalityRelative.Arithmetic.FixedDegree`. -/
def relFixedConstC (r n : ℕ) : ℕ :=
  2 ^ 2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2)

/-- Two-variable exponent `E(r, n)` in `AbcInequalityRelative.Arithmetic.FixedDegree`. -/
def relFixedConstE (r n : ℕ) : ℕ :=
  2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2)

/-- Explicit tower `C(t)` in `SlopeTwoExplicit`. -/
def slopeTwoExplicitC (t : ℕ) : ℕ :=
  2 ^ (4096 * (t + 1)) ^ 864

/-- Explicit tower `B(t)` in `SlopeOneExplicit`. -/
def slopeOneExplicitB (t : ℕ) : ℕ :=
  2 ^ (2 ^ 13 * (t + 2))

/-- Explicit tower `C(t)` in `SlopeOneExplicit`. -/
def slopeOneExplicitC (t : ℕ) : ℕ :=
  2 ^ 2 ^ (2 ^ 16 * (t + 2))

/-- Primitive recursiveness of `(r, n) ↦ relFixedConstE r n`. -/
theorem primrec_relFixedConstE : Primrec₂ relFixedConstE := by
  unfold relFixedConstE
  with_reducible repeat' first
    | exact Primrec₂.left
    | exact Primrec₂.right
    | exact Primrec₂.const _
    | apply Primrec.nat_add.comp₂
    | apply Primrec.nat_mul.comp₂
    | apply ArithmeticJets.ExplicitBounds.primrec_pow.comp₂
    | apply ArithmeticJets.ExplicitBounds.primrec_factorial.comp₂

/-- Primitive recursiveness of `(r, n) ↦ relFixedConstC r n`. -/
theorem primrec_relFixedConstC : Primrec₂ relFixedConstC :=
  ArithmeticJets.ExplicitBounds.primrec_pow.comp₂ (.const 2) primrec_relFixedConstE

/-- Primitive recursiveness of `slopeTwoExplicitC`. -/
theorem primrec_slopeTwoExplicitC : Primrec slopeTwoExplicitC := by
  unfold slopeTwoExplicitC
  have hexp : Primrec fun t : ℕ => (4096 * (t + 1)) ^ 864 :=
    ArithmeticJets.ExplicitBounds.primrec_pow.comp
      (Primrec.nat_mul.comp (Primrec.const 4096)
        (Primrec.nat_add.comp Primrec.id (Primrec.const 1)))
      (Primrec.const 864)
  exact ArithmeticJets.ExplicitBounds.primrec_pow.comp (Primrec.const 2) hexp

/-- Primitive recursiveness of `slopeOneExplicitB` (coinciding with `SlopeOneExplicit`'s `E`). -/
theorem primrec_slopeOneExplicitB : Primrec slopeOneExplicitB := by
  unfold slopeOneExplicitB
  have hexp : Primrec fun t : ℕ => 2 ^ 13 * (t + 2) :=
    Primrec.nat_mul.comp (Primrec.const (2 ^ 13))
      (Primrec.nat_add.comp Primrec.id (Primrec.const 2))
  exact ArithmeticJets.ExplicitBounds.primrec_pow.comp (Primrec.const 2) hexp

/-- Primitive recursiveness of `slopeOneExplicitC`. -/
theorem primrec_slopeOneExplicitC : Primrec slopeOneExplicitC := by
  unfold slopeOneExplicitC
  have hexp1 : Primrec fun t : ℕ => 2 ^ (2 ^ 16 * (t + 2)) :=
    ArithmeticJets.ExplicitBounds.primrec_pow.comp (Primrec.const 2)
      (Primrec.nat_mul.comp (Primrec.const (2 ^ 16))
        (Primrec.nat_add.comp Primrec.id (Primrec.const 2)))
  exact ArithmeticJets.ExplicitBounds.primrec_pow.comp (Primrec.const 2) hexp1

/-- Computability package for all explicit tower functions in `AbcInequalityRelative`. -/
theorem computable_abcRelative_towers :
    Computable₂ relFixedConstC ∧
    Computable₂ relFixedConstE ∧
    Computable slopeTwoExplicitC ∧
    Computable slopeOneExplicitB ∧
    Computable slopeOneExplicitC :=
  ⟨primrec_relFixedConstC.to_comp, primrec_relFixedConstE.to_comp,
    primrec_slopeTwoExplicitC.to_comp, primrec_slopeOneExplicitB.to_comp,
    primrec_slopeOneExplicitC.to_comp⟩

/-- **Specialization of `AllFieldsAt (1 + ε) B C E` at `F = ℚ` to Rational `abc`:**
Evaluating `AllFieldsAt (1 + ε) B C E` at `F = ℚ` (`finrank ℚ ℚ = 1`, `discr ℚ = 1`) yields
`AbcInequalityRationals.AbcStatement.NaturalInequalityAt ε (Real.exp C)` (independent of `B` and
`E`), and hence also `AbcInequalityFields.AbcStatement.SharpInequalityAt 1 ε C`. -/
theorem allFieldsAt_imp_naturalInequalityAt {ε B : ℝ} {C E : ℕ}
    (hAll : AllFieldsAt (1 + ε) B C E) :
    AbcInequalityRationals.AbcStatement.NaturalInequalityAt ε (Real.exp (C : ℝ)) ∧
      AbcInequalityFields.AbcStatement.SharpInequalityAt 1 ε (C : ℝ) := by
  have hNat : AbcInequalityRationals.AbcStatement.NaturalInequalityAt ε (Real.exp (C : ℝ)) := by
    intro a b c ha hb hab hs
    have hc_pos : 0 < c := by omega
    let q : ℚ := (a : ℚ) / (c : ℚ)
    have hq0 : q ≠ 0 :=
      div_ne_zero (Nat.cast_ne_zero.mpr ha.ne') (Nat.cast_ne_zero.mpr hc_pos.ne')
    have hq1 : q ≠ 1 := by
      intro heq
      have hac : (a : ℚ) = (c : ℚ) :=
        (div_eq_one_iff_eq (Nat.cast_ne_zero.mpr hc_pos.ne')).mp heq
      have : a = c := by exact_mod_cast hac
      omega
    have hcop_ac : IsCoprime (a : ℤ) (c : ℤ) := by
      have hnc : a.Coprime c := by
        rw [← hs, add_comm]
        exact Nat.coprime_add_self_right.mpr hab
      exact hnc.isCoprime
    have hq_num : q.num = (a : ℤ) :=
      (ArithmeticJets.AbcAndRidoutBridges.rat_div_num_den_of_isCoprime hc_pos hcop_ac).1
    have hq_den : q.den = c :=
      (ArithmeticJets.AbcAndRidoutBridges.rat_div_num_den_of_isCoprime hc_pos hcop_ac).2
    let eQ := ArithmeticJets.AbcAndRidoutBridges.ratEquivOfFinrankOne ℚ (Module.finrank_self ℚ)
    have heQ : eQ q = q := by
      show algebraMap ℚ ℚ q = q
      rfl
    have hht : absoluteLogHeight q = Real.log (c : ℝ) := by
      have h1 :=
        ArithmeticJets.AbcAndRidoutBridges.absoluteLogHeight_ratEquiv ℚ (Module.finrank_self ℚ) q
      rw [heQ, hq_num, hq_den, Int.natAbs_natCast, max_eq_right (by omega)] at h1
      change AbcInequalityFields.AbcStatement.absoluteLogHeight q = Real.log (c : ℝ)
      simpa using h1
    have hrad :
        logarithmicRadical q =
          Real.log (AbcInequalityRationals.AbcStatement.naturalRadical (a * b * c) : ℝ) := by
      have h2 :=
        ArithmeticJets.AbcAndRidoutBridges.logarithmicRadical_ratEquiv ℚ
          (Module.finrank_self ℚ) q hq0 hq1
      have hsub : ((a : ℤ) - (c : ℤ)).natAbs = b := by omega
      rw [heQ, hq_num, hq_den, Int.natAbs_natCast, hsub] at h2
      change AbcInequalityFields.AbcStatement.logarithmicRadical q = _
      simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h2
    have hQ := hAll ℚ q hq0 hq1
    have hdiscr : (discr ℚ : ℝ) = 1 := by exact_mod_cast NumberField.discr_rat
    have hfin : (finrank ℚ ℚ : ℝ) = 1 := by simp
    rw [hht, hrad, hdiscr, abs_one, Real.log_one, zero_div, mul_zero, add_zero,
      hfin, Real.log_one, add_zero, one_pow, mul_one] at hQ
    have hrad_pos :
        (0 : ℝ) < (AbcInequalityRationals.AbcStatement.naturalRadical (a * b * c) : ℝ) := by
      have hprod_ne : a * b * c ≠ 0 :=
        mul_ne_zero (mul_ne_zero ha.ne' hb.ne') hc_pos.ne'
      have hrad_nat_pos :
          0 < AbcInequalityRationals.AbcStatement.naturalRadical (a * b * c) := by
        unfold AbcInequalityRationals.AbcStatement.naturalRadical
        exact Finset.prod_pos fun p hp => Nat.pos_of_mem_primeFactors hp
      exact_mod_cast hrad_nat_pos
    have hc_real_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc_pos
    calc
      (c : ℝ) = Real.exp (Real.log (c : ℝ)) := (Real.exp_log hc_real_pos).symm
      _ ≤ Real.exp ((1 + ε) *
            Real.log (AbcInequalityRationals.AbcStatement.naturalRadical (a * b * c) : ℝ) +
            (C : ℝ)) := Real.exp_le_exp.mpr hQ
      _ = Real.exp (C : ℝ) *
            (AbcInequalityRationals.AbcStatement.naturalRadical (a * b * c) : ℝ) ^ (1 + ε) := by
          rw [add_comm, Real.exp_add, Real.rpow_def_of_pos hrad_pos, mul_comm (Real.log _) (1 + ε)]
  exact ⟨hNat, (ArithmeticJets.AbcAndRidoutBridges.sharpInequalityAt_one_iff ε (C : ℝ)).mpr hNat⟩

/-- Direct deduction of rational `NaturalInequalityAt` from `RelativeAt 1 n C E`. -/
theorem relativeAt_one_imp_naturalInequalityAt {n C E : ℕ} (hRel : RelativeAt 1 n C E) :
    AbcInequalityRationals.AbcStatement.NaturalInequalityAt
      (1 / ((n : ℝ) + 1)) (Real.exp (C : ℝ)) :=
  (allFieldsAt_imp_naturalInequalityAt (relativeAt_one_imp_allFieldsAt hRel)).1

end RelativeAbc

/-! ## Part 3: `EffectiveSubspace` Computability, Height Identities, & `r = 2` Roth Bridge -/

section SubspaceComputability

open EffectiveSubspace.Arithmetic.Roth.Subspace

/-- One-step power-threshold recurrence computing `Nat.log 2`. -/
def log2Rec : ℕ → ℕ
  | 0 => 0
  | m + 1 => if m = 0 then 0 else if 2 ^ (log2Rec m + 1) ≤ m + 1 then log2Rec m + 1 else log2Rec m

/-- `log2Rec m` agrees with `Nat.log 2 m` for every `m : ℕ`. -/
lemma log2Rec_eq_nat_log2 (m : ℕ) : log2Rec m = Nat.log 2 m := by
  induction m with
  | zero => simp [log2Rec]
  | succ m ih =>
    unfold log2Rec
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · simp only [hm, ↓reduceIte, ih]
      set k : ℕ := Nat.log 2 m
      have hlow : 2 ^ k ≤ m := Nat.pow_log_le_self 2 hm
      have hhigh : m < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) m
      split_ifs with hpow
      · have heq : m + 1 = 2 ^ (k + 1) := le_antisymm hhigh hpow
        rw [heq, Nat.log_pow (by norm_num : 1 < 2)]
      · rw [not_le] at hpow
        symm
        rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, by omega⟩)]
        exact ⟨by omega, hpow⟩

/-- **`Nat.log 2` is Primitive Recursive:** proved via `log2Rec` and `Primrec.nat_rec₁`. -/
theorem primrec_nat_log2 : Primrec (Nat.log 2) := by
  have hstep :
      Primrec₂ fun m prev : ℕ =>
        if m = 0 then 0 else if 2 ^ (prev + 1) ≤ m + 1 then prev + 1 else prev := by
    have hcond1 : PrimrecPred fun p : ℕ × ℕ => p.1 = 0 :=
      Primrec.eq.comp Primrec.fst (Primrec.const 0)
    have hpow : Primrec fun p : ℕ × ℕ => 2 ^ (p.2 + 1) :=
      ArithmeticJets.ExplicitBounds.primrec_pow.comp (Primrec.const 2)
        (Primrec.succ.comp Primrec.snd)
    have hcond2 : PrimrecPred fun p : ℕ × ℕ => 2 ^ (p.2 + 1) ≤ p.1 + 1 :=
      Primrec.nat_le.comp hpow (Primrec.succ.comp Primrec.fst)
    have hinner : Primrec fun p : ℕ × ℕ => if 2 ^ (p.2 + 1) ≤ p.1 + 1 then p.2 + 1 else p.2 :=
      Primrec.ite hcond2 (Primrec.succ.comp Primrec.snd) Primrec.snd
    exact Primrec.ite hcond1 (Primrec.const 0) hinner
  refine (Primrec.nat_rec₁ 0 hstep).of_eq fun m => ?_
  rw [← log2Rec_eq_nat_log2 m]
  induction m with
  | zero => rfl
  | succ m ih =>
    change (if m = 0 then 0 else if 2 ^ (Nat.rec 0 _ m + 1) ≤ m + 1 then _ + 1 else _) =
      log2Rec (m + 1)
    rw [ih]
    rfl

/-- **`EffectiveSubspace.singleBound` is Primitive Recursive (4-tuple uncurried form):** -/
theorem primrec_singleBound_uncurried :
    Primrec fun p : (ℕ × ℕ) × (ℕ × ℕ) => singleBound p.1.1 p.1.2 p.2.1 p.2.2 := by
  unfold singleBound
  have hn : Primrec fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.1.1 := Primrec.fst.comp Primrec.fst
  have hR : Primrec fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.1.2 := Primrec.snd.comp Primrec.fst
  have hd1 : Primrec fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.2.1 + 1 :=
    Primrec.succ.comp (Primrec.fst.comp Primrec.snd)
  have ht1 : Primrec fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.2.2 + 1 :=
    Primrec.succ.comp (Primrec.snd.comp Primrec.snd)
  have hpow := ArithmeticJets.ExplicitBounds.primrec_pow
  have hleft : Primrec fun p : (ℕ × ℕ) × (ℕ × ℕ) =>
      (16 * (p.1.1 + p.1.2 + 1)) ^ (3 * p.1.1 + 70) :=
    hpow.comp
      (Primrec.nat_mul.comp (Primrec.const 16) (Primrec.succ.comp (Primrec.nat_add.comp hn hR)))
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 3) hn) (Primrec.const 70))
  have hlog : Primrec fun p : (ℕ × ℕ) × (ℕ × ℕ) =>
      (Nat.log 2 ((p.2.1 + 1) * (p.2.2 + 1)) + 1) ^ 7 :=
    hpow.comp
      (Primrec.succ.comp (primrec_nat_log2.comp (Primrec.nat_mul.comp hd1 ht1)))
      (Primrec.const 7)
  have hright : Primrec fun p : (ℕ × ℕ) × (ℕ × ℕ) =>
      (p.2.1 + 1) ^ 7 * (p.2.2 + 1) ^ 6 * (Nat.log 2 ((p.2.1 + 1) * (p.2.2 + 1)) + 1) ^ 7 :=
    Primrec.nat_mul.comp
      (Primrec.nat_mul.comp (hpow.comp hd1 (Primrec.const 7)) (hpow.comp ht1 (Primrec.const 6)))
      hlog
  exact hpow.comp (Primrec.const 2) (Primrec.nat_mul.comp hleft hright)

/-- `EffectiveSubspace.singleBound` is `Computable` on `(n, R, d, t)`. -/
theorem computable_singleBound_uncurried :
    Computable fun p : (ℕ × ℕ) × (ℕ × ℕ) => singleBound p.1.1 p.1.2 p.2.1 p.2.2 :=
  primrec_singleBound_uncurried.to_comp

/-- For any fixed dimension `n` and form count `R`, `(d, t) ↦ singleBound n R d t` is `Primrec₂`. -/
theorem primrec₂_singleBound (n R : ℕ) : Primrec₂ (singleBound n R) := by
  have hpair : Primrec fun q : ℕ × ℕ => ((n, R), q) :=
    Primrec.pair (Primrec.const (n, R)) Primrec.id
  exact (primrec_singleBound_uncurried.comp hpair).of_eq fun ⟨_, _⟩ => rfl

/-- For any fixed `(n, R)`, `(d, t) ↦ singleBound n R d t` is `Computable₂`. -/
theorem computable₂_singleBound (n R : ℕ) : Computable₂ (singleBound n R) :=
  (primrec₂_singleBound n R).to_comp

end SubspaceComputability

section SubspaceHeightsAndRothBridge

open NumberField Height Module IsDedekindDomain
open EffectiveSubspace
open EffectiveSubspace.Arithmetic.Roth.Subspace

/-- Nonnegativity of `infiniteNorm w x` for all `n : ℕ` (including `n = 0`) and all `x`. -/
theorem infiniteNorm_nonneg {K : Type} [Field K] [NumberField K] {n : ℕ}
    (w : InfinitePlace K) (x : Fin n → K) :
    0 ≤ infiniteNorm w x := by
  unfold infiniteNorm
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact le_trans (apply_nonneg w (x ⟨0, hn⟩)) (Finite.le_ciSup (fun i => w (x i)) ⟨0, hn⟩)

/-- Strict positivity of `infiniteNorm w x` whenever `x ≠ 0`. -/
theorem infiniteNorm_pos_of_ne_zero {K : Type} [Field K] [NumberField K] {n : ℕ}
    (w : InfinitePlace K) {x : Fin n → K} (hx : x ≠ 0) :
    0 < infiniteNorm w x := by
  have hex : ∃ i : Fin n, x i ≠ 0 := by
    by_contra! hall
    exact hx (funext hall)
  obtain ⟨i, hi⟩ := hex
  have hne : w (x i) ≠ 0 := by simpa using hi
  have hpos : 0 < w (x i) := lt_of_le_of_ne (apply_nonneg w (x i)) hne.symm
  exact lt_of_lt_of_le hpos (Finite.le_ciSup (fun j => w (x j)) i)

/-- Nonnegativity of `finiteNorm v x` for all `n : ℕ` (including `n = 0`) and all `x`. -/
theorem finiteNorm_nonneg {K : Type} [Field K] [NumberField K] {n : ℕ}
    (v : FinitePlace K) (x : Fin n → K) :
    0 ≤ finiteNorm v x := by
  unfold finiteNorm
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact le_trans (apply_nonneg v (x ⟨0, hn⟩)) (Finite.le_ciSup (fun i => v (x i)) ⟨0, hn⟩)

/-- Strict positivity of `finiteNorm v x` whenever `x ≠ 0`. -/
theorem finiteNorm_pos_of_ne_zero {K : Type} [Field K] [NumberField K] {n : ℕ}
    (v : FinitePlace K) {x : Fin n → K} (hx : x ≠ 0) :
    0 < finiteNorm v x := by
  have hex : ∃ i : Fin n, x i ≠ 0 := by
    by_contra! hall
    exact hx (funext hall)
  obtain ⟨i, hi⟩ := hex
  have hne : v (x i) ≠ 0 := by simpa using hi
  have hpos : 0 < v (x i) := lt_of_le_of_ne (apply_nonneg v (x i)) hne.symm
  exact lt_of_lt_of_le hpos (Finite.le_ciSup (fun j => v (x j)) i)

/-- For every nonzero tuple `x : Fin n → K`, `relativeLogHeight x` coincides with Mathlib's
multiplicative projective height `Height.mulHeight x`. -/
theorem relativeLogHeight_eq_mulHeight {K : Type} [Field K] [NumberField K] {n : ℕ}
    {x : Fin n → K} (hx : x ≠ 0) :
    relativeLogHeight x = Height.mulHeight x :=
  (NumberField.mulHeight_eq hx).symm

/-- For every nonzero tuple `x : Fin n → K`, `1 ≤ relativeLogHeight x`. -/
theorem one_le_relativeLogHeight_of_ne_zero {K : Type} [Field K] [NumberField K] {n : ℕ}
    {x : Fin n → K} (hx : x ≠ 0) :
    1 ≤ relativeLogHeight x := by
  rw [relativeLogHeight_eq_mulHeight hx]
  exact Height.one_le_mulHeight x

/-- Strict positivity `0 < relativeLogHeight x` for `x ≠ 0`. -/
theorem relativeLogHeight_pos_of_ne_zero {K : Type} [Field K] [NumberField K] {n : ℕ}
    {x : Fin n → K} (hx : x ≠ 0) :
    0 < relativeLogHeight x := by
  rw [relativeLogHeight_eq_mulHeight hx]
  exact Height.mulHeight_pos x

/-- On the zero tuple `0 : Fin n → K`, `relativeLogHeight 0 = 0` (`∑ w, w.mult = [K : ℚ] > 0`
supplies an infinite place with positive multiplicity where `infiniteNorm w 0 = 0`). -/
lemma relativeLogHeight_zero {K : Type} [Field K] [NumberField K] (n : ℕ) :
    relativeLogHeight (0 : Fin n → K) = 0 := by
  unfold relativeLogHeight
  have hsum_pos : 0 < ∑ w : InfinitePlace K, w.mult := by
    rw [← NumberField.totalWeight_eq_sum_mult, NumberField.totalWeight_eq_finrank]
    exact Module.finrank_pos (R := ℚ) (M := K)
  obtain ⟨w₀, hw₀_mem, hw₀_ne⟩ : ∃ w₀ ∈ (Finset.univ : Finset (InfinitePlace K)), w₀.mult ≠ 0 := by
    by_contra! hall
    have h0 : (∑ w : InfinitePlace K, w.mult) = 0 :=
      Finset.sum_eq_zero fun w hw => hall w hw
    omega
  have hnorm0 : infiniteNorm w₀ (0 : Fin n → K) = 0 := by
    unfold infiniteNorm
    simp [Real.iSup_const_zero]
  have hprod0 : (∏ w : InfinitePlace K, infiniteNorm w (0 : Fin n → K) ^ w.mult) = 0 :=
    Finset.prod_eq_zero hw₀_mem (by rw [hnorm0, zero_pow hw₀_ne])
  rw [hprod0, zero_mul]

/-- Unconditional nonnegativity `0 ≤ relativeLogHeight x` for all `x : Fin n → K`. -/
theorem relativeLogHeight_nonneg {K : Type} [Field K] [NumberField K] {n : ℕ} (x : Fin n → K) :
    0 ≤ relativeLogHeight x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [relativeLogHeight_zero]
  · exact le_of_lt (relativeLogHeight_pos_of_ne_zero hx)

/-- For every nonzero tuple `x : Fin n → K`, `affineHeight x` equals
`Height.logHeight x / (Module.finrank ℚ K : ℝ)`. -/
theorem affineHeight_eq_logHeight_div {K : Type} [Field K] [NumberField K] {n : ℕ}
    {x : Fin n → K} (hx : x ≠ 0) :
    affineHeight x = Height.logHeight x / (finrank ℚ K : ℝ) := by
  unfold affineHeight
  rw [relativeLogHeight_eq_mulHeight hx, Height.logHeight_eq_log_mulHeight]

/-- Unconditional nonnegativity `0 ≤ affineHeight x` for all `x : Fin n → K` (including `x = 0`). -/
theorem affineHeight_nonneg {K : Type} [Field K] [NumberField K] {n : ℕ} (x : Fin n → K) :
    0 ≤ affineHeight x := by
  rcases eq_or_ne x 0 with rfl | hx
  · unfold affineHeight
    rw [relativeLogHeight_zero, Real.log_zero, zero_div]
  · rw [affineHeight_eq_logHeight_div hx]
    exact div_nonneg (Height.logHeight_nonneg x) (Nat.cast_nonneg _)

/-- Unconditional nonnegativity `0 ≤ formHeight l` for every linear form `l : Fin n → K`. -/
theorem formHeight_nonneg {K : Type} [Field K] [NumberField K] {n : ℕ} (l : Fin n → K) :
    0 ≤ formHeight l :=
  affineHeight_nonneg (Fin.cons 1 l)

/-- Unconditional nonnegativity `0 ≤ listHeight L` for every family `L : Fin R → Fin n → K`
(including `R = 0`). -/
theorem listHeight_nonneg {K : Type} [Field K] [NumberField K] {n R : ℕ}
    (L : Fin R → Fin n → K) :
    0 ≤ listHeight L := by
  unfold listHeight
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · simp
  · exact le_trans (formHeight_nonneg (L ⟨0, hR⟩))
      (Finite.le_ciSup (fun r => formHeight (L r)) ⟨0, hR⟩)

/-- For any `x : Fin 2 → K` with `x 0 ≠ 0`, `Height.logHeight₁ (x 1 / x 0)` equals
`(finrank ℚ K : ℝ) * affineHeight x`. -/
lemma logHeight₁_ratio_eq_finrank_mul_affineHeight {K : Type} [Field K] [NumberField K]
    {x : Fin 2 → K} (hx0 : x 0 ≠ 0) :
    Height.logHeight₁ (x 1 / x 0) = (finrank ℚ K : ℝ) * affineHeight x := by
  have hx_ne : x ≠ 0 := fun h => hx0 (congrFun h 0)
  have hfin_ne : (finrank ℚ K : ℝ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K)).ne'
  have hvec : ![x 0, x 1] = x := by
    ext i
    fin_cases i <;> rfl
  rw [Height.logHeight₁_div_eq_logHeight, Height.logHeight_swap, hvec,
    affineHeight_eq_logHeight_div hx_ne, mul_div_cancel₀ _ hfin_ne]

/-- **Exact `r = 2` Hyperplane-Orthogonality Height Identity:**
If `x : Fin 2 → K` has `x 0 ≠ 0` and `y : Fin 2 → K` satisfies `y ≠ 0` and `y ⬝ᵥ x = 0`, then
`y 1 ≠ 0`, `x 1 / x 0 = -y 0 / y 1`, and
`Height.logHeight₁ (x 1 / x 0) = (finrank ℚ K : ℝ) * affineHeight y`. -/
theorem hyperplane_orth_ratio_logHeight₁_eq {K : Type} [Field K] [NumberField K]
    {x y : Fin 2 → K} (hx0 : x 0 ≠ 0) (hy_ne : y ≠ 0) (hdot : y ⬝ᵥ x = 0) :
    y 1 ≠ 0 ∧ x 1 / x 0 = -y 0 / y 1 ∧
      Height.logHeight₁ (x 1 / x 0) = (finrank ℚ K : ℝ) * affineHeight y := by
  have hsum : y 0 * x 0 + y 1 * x 1 = 0 := by
    simpa [dotProduct, Fin.sum_univ_two] using hdot
  have hy1 : y 1 ≠ 0 := by
    intro hy1_zero
    rw [hy1_zero, zero_mul, add_zero] at hsum
    have hy0_zero : y 0 = 0 := (mul_eq_zero.mp hsum).resolve_right hx0
    apply hy_ne
    ext i
    fin_cases i
    · exact hy0_zero
    · exact hy1_zero
  have hratio : x 1 / x 0 = -y 0 / y 1 := by
    rw [div_eq_div_iff hx0 hy1]
    linear_combination hsum
  have hfin_ne : (finrank ℚ K : ℝ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K)).ne'
  have hy_vec : ![y 0, y 1] = y := by
    ext i
    fin_cases i <;> rfl
  have hht : Height.logHeight₁ (x 1 / x 0) = (finrank ℚ K : ℝ) * affineHeight y := by
    rw [hratio, neg_div, Height.logHeight₁_neg, Height.logHeight₁_div_eq_logHeight, hy_vec,
      affineHeight_eq_logHeight_div hy_ne, mul_div_cancel₀ _ hfin_ne]
  exact ⟨hy1, hratio, hht⟩

/-- Hyperplane height transfer inequality: if `x 0 ≠ 0` and
`∃ y ≠ 0, y ⬝ᵥ x = 0 ∧ affineHeight y ≤ B`, then
`Height.logHeight₁ (x 1 / x 0) ≤ (finrank ℚ K : ℝ) * B`. -/
theorem hyperplane_orth_ratio_logHeight₁_le {K : Type} [Field K] [NumberField K]
    {x : Fin 2 → K} (hx0 : x 0 ≠ 0) {B : ℝ}
    (hy : ∃ y : Fin 2 → K, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ affineHeight y ≤ B) :
    Height.logHeight₁ (x 1 / x 0) ≤ (finrank ℚ K : ℝ) * B := by
  obtain ⟨y, hy_ne, hdot, hyB⟩ := hy
  obtain ⟨_, _, hht⟩ := hyperplane_orth_ratio_logHeight₁_eq hx0 hy_ne hdot
  rw [hht]
  exact mul_le_mul_of_nonneg_left hyB (Nat.cast_nonneg _)

/-- **Northcott Finiteness of Bounded-Height `r = 2` Hyperplane Ratios:**
Across all `x : Fin 2 → K` (`x 0 ≠ 0`) admitting a nonzero orthogonal form `y` with
`affineHeight y ≤ B`, the set of projective ratios `x 1 / x 0 ∈ K` is finite. -/
theorem finite_ratios_of_hyperplane_bound (K : Type) [Field K] [NumberField K] (B : ℝ) :
    {q : K | ∃ x : Fin 2 → K, x 0 ≠ 0 ∧ q = x 1 / x 0 ∧
      ∃ y : Fin 2 → K, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ affineHeight y ≤ B}.Finite := by
  refine (NumberField.finite_setOfPred_logHeight₁_le (K := K) ((finrank ℚ K : ℝ) * B)).subset ?_
  rintro q ⟨x, hx0, rfl, hy⟩
  exact hyperplane_orth_ratio_logHeight₁_le hx0 hy

/-- **`r = 2` Effective Subspace to Qualitative Roth/Ridout Projective-Ratio Finiteness:**
Assuming `EffectiveSubspace.Statement`, for any number field `K`, integer `n : ℕ`, finite set of
places `T`, and `r = 2` linearly independent frame `(L, T, fI, fF)`, the entire set of projective
ratios `x 1 / x 0 ∈ K` of nonzero tuples `x : Fin 2 → K` (`x 0 ≠ 0`) satisfying the `r = 2`
Subspace approximation inequality is finite. -/
theorem effectiveSubspace_r2_imp_finite_approx_ratios
    (hSub : EffectiveSubspace.Statement) (R n : ℕ) (K : Type) [Field K] [NumberField K]
    (L : Fin R → Fin 2 → K) (T : Finset (FinitePlace K))
    (fI : InfinitePlace K → Fin 2 → Fin R) (fF : FinitePlace K → Fin 2 → Fin R)
    (hF : Frames L T fI fF) :
    {q : K | ∃ x : Fin 2 → K, x 0 ≠ 0 ∧ q = x 1 / x 0 ∧
      leftHandSide L T fI fF x ≤
        Real.exp (-(2 + 1 / ((n : ℝ) + 1)) * finrank ℚ K * affineHeight x)}.Finite := by
  let B₁ : ℝ :=
    singleBound 2 R (finrank ℚ K) n * (1 + listHeight L + Real.log |(discr K : ℝ)| +
      ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal))
  let B₂ : ℝ := (4 : ℝ) ^ (2 : ℕ) * ((2 : ℝ) + 1) ^ (2 : ℕ) * (1 + listHeight L)
  let B : ℝ := max B₁ B₂
  refine (NumberField.finite_setOfPred_logHeight₁_le (K := K) ((finrank ℚ K : ℝ) * B)).subset ?_
  rintro q ⟨x, hx0, rfl, hle⟩
  show Height.logHeight₁ (x 1 / x 0) ≤ (finrank ℚ K : ℝ) * B
  by_cases hlt : B₁ < affineHeight x
  · have hx_ne : x ≠ 0 := fun h => hx0 (congrFun h 0)
    have h2 : 2 ≤ 2 := le_rfl
    have hy := hSub 2 R n K L T fI fF h2 hF x hx_ne (by simpa using hle) hlt
    have hle2 : Height.logHeight₁ (x 1 / x 0) ≤ (finrank ℚ K : ℝ) * B₂ :=
      hyperplane_orth_ratio_logHeight₁_le hx0 (by simpa [B₂] using hy)
    exact le_trans hle2 (mul_le_mul_of_nonneg_left (le_max_right B₁ B₂) (Nat.cast_nonneg _))
  · rw [not_lt] at hlt
    rw [logHeight₁_ratio_eq_finrank_mul_affineHeight hx0]
    exact mul_le_mul_of_nonneg_left (le_trans hlt (le_max_left B₁ B₂)) (Nat.cast_nonneg _)

end SubspaceHeightsAndRothBridge

end ArithmeticJets.RelativeAbcAndSubspaceBridges
