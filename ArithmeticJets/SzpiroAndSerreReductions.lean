/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ArithmeticJets
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic

/-!
# Zero-Loss `SzpiroConjectureSharp.OverField` and `SerreUniformityQuestion` Reductions

This module formalizes exact, zero-loss logical reductions on two Diophantine specifications:

1. **`SzpiroConjectureSharp.OverField` 3-to-1 Zero-Loss Reduction (`szpiro_three_iff_generalised`,
   `overField_iff_generalised`):**
   Preserves the exact definitions through `OverField` from `SzpiroConjectureSharp.lean`, proves
   `logMinDisc W ≤ naiveCurveHeight W` for every Weierstrass curve over a number field `F`, and
   proves `absoluteLogHeight (jInv W) ≤ naiveCurveHeight W` whenever `W.Δ ≠ 0` by invariance of
   `jInv` under `WeierstrassCurve.VariableChange`, existence of local integral models clearing
   denominators, finite support of `minDiscOrd`, local `v`-adic valuation bounds at minimal models,
   and fiberwise grouping of `F →+* ℂ` into `InfinitePlace F`. Consequently, all three field-level
   assertions of `OverField` reduce to `GeneralisedSzpiroFieldSharpWith` with **zero constant
   loss**.
2. **`SerreUniformityQuestion.Statement` 4-to-3 Reduction & Rational Specializations
   (`largeImageAbove_imp_strongUniformity`, `serre_statement_iff`,
   `largeImageAbove_imp_serreUniformityRatAbove`, `strongUniformity_imp_serreUniformityRatAbove`,
   `serreUniformity_imp_serreUniformityRatAbove`):**
   Preserves all definitions of `SerreUniformityQuestion.lean` verbatim, proves
   `2 ^ 2 ^ 2 ^ 20 * d ^ 4 < 2 ^ 2 ^ 2 ^ (360 * d ^ 2 + 13)` for all `d ≥ 1`, deduces
   `LargeImageAbove (2 ^ 2 ^ 2 ^ 20) → StrongUniformity` (reducing the 4-way `Statement` to 3
   conjuncts), and establishes the rational (`F = ℚ`) specializations and threshold hierarchy.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

/-! ## Part I: `SzpiroConjectureSharp.OverField` Zero-Loss 3-to-1 Reduction -/

namespace SzpiroConjectureSharp

namespace AbcStatement

def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

end AbcStatement

namespace AbcStatement

open NumberField Height IsDedekindDomain Real Module

variable {F : Type} [Field F] [NumberField F]

noncomputable def absoluteLogHeight (x : F) : ℝ := logHeight₁ x / finrank ℚ F

end AbcStatement

namespace Arithmetic.ExplicitConstantsForm

open AbcStatement

def integerConstant (n : ℕ) : ℕ := tower 3 (12 * n + 90)

end Arithmetic.ExplicitConstantsForm

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module

def IsGloballyMinimal (W : WeierstrassCurve ℤ) : Prop :=
  ∀ (C : WeierstrassCurve.VariableChange ℚ) (W' : WeierstrassCurve ℤ),
    W'.baseChange ℚ = C • W.baseChange ℚ → |W.Δ| ≤ |W'.Δ|

section NumberField

variable {F : Type} [Field F] [NumberField F]

def DivAt (v : HeightOneSpectrum (𝓞 F)) (x : F) (n : ℕ) : Prop :=
  v.valuation F x ≤ WithZero.exp (-(n : ℤ))

def IntegralAt (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : Prop :=
  DivAt v W.a₁ 0 ∧ DivAt v W.a₂ 0 ∧ DivAt v W.a₃ 0 ∧ DivAt v W.a₄ 0 ∧ DivAt v W.a₆ 0

def IsModelAt (v : HeightOneSpectrum (𝓞 F)) (W W' : WeierstrassCurve F) : Prop :=
  (∃ C : WeierstrassCurve.VariableChange F, W' = C • W) ∧ IntegralAt v W'

noncomputable def minDiscOrd (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : ℕ :=
  sInf {n : ℕ | ∃ W', IsModelAt v W W' ∧ ¬ DivAt v W'.Δ (n + 1)}

open scoped Classical in
noncomputable def condExp (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : ℕ :=
  if minDiscOrd v W = 0 then 0
  else if ∃ W', IsModelAt v W W' ∧
      ¬ DivAt v W'.Δ (minDiscOrd v W + 1) ∧ ¬ DivAt v W'.c₄ 1 then 1
  else 2

noncomputable def logMinDisc (W : WeierstrassCurve F) : ℝ :=
  (∑ᶠ v : HeightOneSpectrum (𝓞 F), (minDiscOrd v W : ℝ) * log (Ideal.absNorm v.asIdeal)) /
    finrank ℚ F

noncomputable def logTameCond (W : WeierstrassCurve F) : ℝ :=
  (∑ᶠ v : HeightOneSpectrum (𝓞 F), (condExp v W : ℝ) * log (Ideal.absNorm v.asIdeal)) /
    finrank ℚ F

def jInv (W : WeierstrassCurve F) : F := W.c₄ ^ 3 / W.Δ

end NumberField

end Corollaries

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module MeasureTheory

def twoCubic {R : Type} [CommRing R] (W : WeierstrassCurve R) (x : R) : R :=
  4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆

noncomputable def curveArea (W : WeierstrassCurve ℂ) : ℝ := 2 * ∫ x : ℂ, ‖twoCubic W x‖⁻¹

noncomputable def faltingsHeightInt (W : WeierstrassCurve ℤ) : ℝ :=
  -(1 / 2) * log (curveArea (W.map (Int.castRingHom ℂ)))

section NumberField

variable {F : Type} [Field F] [NumberField F]

noncomputable def naiveCurveHeight (W : WeierstrassCurve F) : ℝ :=
  logMinDisc W + (∑ σ : F →+* ℂ, log (max 1 ‖σ (jInv W)‖)) / finrank ℚ F

end NumberField

end Corollaries

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module

def SzpiroFieldSharpWith (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      logMinDisc W ≤
        (6 + 1 / ((m : ℝ) + 1)) * (logTameCond W + log |(discr F : ℝ)| / d) + C d m

def JInvariantHeightFieldSharpWith (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      absoluteLogHeight (jInv W) ≤
        (6 + 1 / ((m : ℝ) + 1)) * (logTameCond W + log |(discr F : ℝ)| / d) + C d m

def GeneralisedSzpiroFieldSharpWith (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      naiveCurveHeight W ≤
        (6 + 1 / ((m : ℝ) + 1)) * (logTameCond W + log |(discr F : ℝ)| / d) + C d m

end Corollaries

open Corollaries in
def OverField : Prop :=
  ∀ C, (C = fun d m : ℕ => 7 * 2 ^ 2 ^ ((d + 3).factorial ^ 160 * (36 * m + 42) ^ 2) + 72) →
    SzpiroFieldSharpWith C ∧ JInvariantHeightFieldSharpWith C ∧ GeneralisedSzpiroFieldSharpWith C

/-! ### Proofs of `logMinDisc ≤ naiveCurveHeight` & `absoluteLogHeight ∘ jInv ≤ naiveCurveHeight` -/

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Height Real Module

section ReductionProofs

variable {F : Type} [Field F] [NumberField F]

/-- Every archimedean `log (max 1 ‖σ (jInv W)‖)` summand is nonnegative, so
`logMinDisc W ≤ naiveCurveHeight W`. -/
theorem logMinDisc_le_naiveCurveHeight (W : WeierstrassCurve F) :
    logMinDisc W ≤ naiveCurveHeight W := by
  unfold naiveCurveHeight
  have hsum : 0 ≤ ∑ σ : F →+* ℂ, Real.log (max 1 ‖σ (jInv W)‖) :=
    Finset.sum_nonneg fun _ _ ↦ Real.log_nonneg (le_max_left 1 _)
  have hd : (0 : ℝ) ≤ (finrank ℚ F : ℝ) := Nat.cast_nonneg _
  linarith [div_nonneg hsum hd]

omit [NumberField F] in
/-- Invariance of `jInv W = W.c₄ ^ 3 / W.Δ` under any `WeierstrassCurve.VariableChange`. -/
theorem jInv_variableChange (C : WeierstrassCurve.VariableChange F) (W : WeierstrassCurve F) :
    jInv (C • W) = jInv W := by
  unfold jInv
  rw [WeierstrassCurve.variableChange_c₄, WeierstrassCurve.variableChange_Δ]
  have hu : ((C.u⁻¹ : Fˣ) : F) ^ 12 ≠ 0 := pow_ne_zero 12 (Units.ne_zero _)
  have hpow : (((C.u⁻¹ : Fˣ) : F) ^ 4 * W.c₄) ^ 3 = ((C.u⁻¹ : Fˣ) : F) ^ 12 * W.c₄ ^ 3 := by
    ring
  rw [hpow]
  exact mul_div_mul_left (W.c₄ ^ 3) W.Δ hu

lemma posLog_eq_log_max_one {x : ℝ} (hx : 0 ≤ x) :
    Real.posLog x = Real.log (max 1 x) := by
  rw [Real.posLog_def, Pi.sup_apply, Pi.zero_apply]
  by_cases h1 : x ≤ 1
  · rw [max_eq_left h1, Real.log_one]
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · simp
    · exact max_eq_left (Real.log_nonpos hx_pos.le h1)
  · push Not at h1
    rw [max_eq_right h1.le]
    exact max_eq_right (Real.log_nonneg h1.le)

/-- Grouping complex embeddings `σ : F →+* ℂ` into fibers of `InfinitePlace.mk` matches
`NumberField.logHeight₁`'s archimedean sum identically. -/
theorem arch_sum_log_max_eq_sum_infinitePlace (x : F) :
    (∑ σ : F →+* ℂ, Real.log (max 1 ‖σ x‖)) =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w x) := by
  classical
  rw [← Finset.univ.sum_fiberwise (fun σ : F →+* ℂ ↦ InfinitePlace.mk σ)]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hfiber : (∑ σ ∈ Finset.univ with InfinitePlace.mk σ = w, Real.log (max 1 ‖σ x‖)) =
      ∑ _σ ∈ Finset.univ with InfinitePlace.mk _σ = w, Real.posLog (w x) := by
    refine Finset.sum_congr rfl fun σ hσ ↦ ?_
    have hmk : InfinitePlace.mk σ = w := (Finset.mem_filter.mp hσ).2
    have hnorm : ‖σ x‖ = w x := by
      rw [← hmk]
      rfl
    rw [← posLog_eq_log_max_one (norm_nonneg (σ x)), hnorm]
  rw [hfiber, Finset.sum_const, InfinitePlace.card_filter_mk_eq, nsmul_eq_mul]

/-- If `W` has `v`-integral coefficients `a₁, a₂, a₃, a₄, a₆`, then both `W.c₄` and `W.Δ` lie in
the valuation ring of `v` (`v.valuation F ≤ 1`). -/
theorem integralAt_c₄_and_Δ (v : HeightOneSpectrum (𝓞 F)) {W : WeierstrassCurve F}
    (hW : IntegralAt v W) :
    v.valuation F W.c₄ ≤ 1 ∧ v.valuation F W.Δ ≤ 1 := by
  let R₀ : Subring F := (v.valuation F).integer
  have hmem : ∀ {y : F}, DivAt v y 0 → y ∈ R₀ := by
    intro y hy
    change v.valuation F y ≤ 1
    simpa [DivAt] using hy
  obtain ⟨ha₁, ha₂, ha₃, ha₄, ha₆⟩ := hW
  have m₁ : W.a₁ ∈ R₀ := hmem ha₁
  have m₂ : W.a₂ ∈ R₀ := hmem ha₂
  have m₃ : W.a₃ ∈ R₀ := hmem ha₃
  have m₄ : W.a₄ ∈ R₀ := hmem ha₄
  have m₆ : W.a₆ ∈ R₀ := hmem ha₆
  have mb₂ : W.b₂ ∈ R₀ := by
    unfold WeierstrassCurve.b₂
    exact R₀.add_mem (R₀.pow_mem m₁ 2) (R₀.mul_mem (natCast_mem R₀ 4) m₂)
  have mb₄ : W.b₄ ∈ R₀ := by
    unfold WeierstrassCurve.b₄
    exact R₀.add_mem (R₀.mul_mem (natCast_mem R₀ 2) m₄) (R₀.mul_mem m₁ m₃)
  have mb₆ : W.b₆ ∈ R₀ := by
    unfold WeierstrassCurve.b₆
    exact R₀.add_mem (R₀.pow_mem m₃ 2) (R₀.mul_mem (natCast_mem R₀ 4) m₆)
  have mb₈' : W.b₈ ∈ R₀ := by
    have hb8_eq : W.b₈ = W.a₁ ^ 2 * W.a₆ + 4 * W.a₂ * W.a₆ - W.a₁ * W.a₃ * W.a₄ +
        W.a₂ * W.a₃ ^ 2 - W.a₄ ^ 2 := by
      unfold WeierstrassCurve.b₈
      ring
    rw [hb8_eq]
    exact R₀.sub_mem
      (R₀.add_mem
        (R₀.sub_mem
          (R₀.add_mem
            (R₀.mul_mem (R₀.pow_mem m₁ 2) m₆)
            (R₀.mul_mem (R₀.mul_mem (natCast_mem R₀ 4) m₂) m₆))
          (R₀.mul_mem (R₀.mul_mem m₁ m₃) m₄))
        (R₀.mul_mem m₂ (R₀.pow_mem m₃ 2)))
      (R₀.pow_mem m₄ 2)
  have mc₄ : W.c₄ ∈ R₀ := by
    unfold WeierstrassCurve.c₄
    exact R₀.sub_mem (R₀.pow_mem mb₂ 2) (R₀.mul_mem (natCast_mem R₀ 24) mb₄)
  have mΔ : W.Δ ∈ R₀ := by
    have hΔ_eq : W.Δ = -(W.b₂ ^ 2 * W.b₈) - 8 * W.b₄ ^ 3 - 27 * W.b₆ ^ 2 +
        9 * W.b₂ * W.b₄ * W.b₆ := by
      unfold WeierstrassCurve.Δ
      ring
    rw [hΔ_eq]
    exact R₀.add_mem
      (R₀.sub_mem
        (R₀.sub_mem
          (R₀.neg_mem (R₀.mul_mem (R₀.pow_mem mb₂ 2) mb₈'))
          (R₀.mul_mem (natCast_mem R₀ 8) (R₀.pow_mem mb₄ 3)))
        (R₀.mul_mem (natCast_mem R₀ 27) (R₀.pow_mem mb₆ 2)))
      (R₀.mul_mem (R₀.mul_mem (R₀.mul_mem (natCast_mem R₀ 9) mb₂) mb₄) mb₆)
  exact ⟨mc₄, mΔ⟩

/-- Whenever `W.Δ ≠ 0`, clearing denominators produces a `v`-integral model `W' = C • W` with
`W'.Δ ≠ 0`, so the set defining `minDiscOrd v W` is nonempty. -/
theorem exists_model_not_divAt (v : HeightOneSpectrum (𝓞 F)) {W : WeierstrassCurve F}
    (hΔ : W.Δ ≠ 0) :
    {n : ℕ | ∃ W', IsModelAt v W W' ∧ ¬ DivAt v W'.Δ (n + 1)}.Nonempty := by
  obtain ⟨n₁, d₁, hd₁, h₁⟩ := IsFractionRing.div_surjective (A := 𝓞 F) W.a₁
  obtain ⟨n₂, d₂, hd₂, h₂⟩ := IsFractionRing.div_surjective (A := 𝓞 F) W.a₂
  obtain ⟨n₃, d₃, hd₃, h₃⟩ := IsFractionRing.div_surjective (A := 𝓞 F) W.a₃
  obtain ⟨n₄, d₄, hd₄, h₄⟩ := IsFractionRing.div_surjective (A := 𝓞 F) W.a₄
  obtain ⟨n₆, d₆, hd₆, h₆⟩ := IsFractionRing.div_surjective (A := 𝓞 F) W.a₆
  let D : 𝓞 F := d₁ * d₂ * d₃ * d₄ * d₆
  have hD_mem : D ∈ nonZeroDivisors (𝓞 F) :=
    Submonoid.mul_mem _
      (Submonoid.mul_mem _
        (Submonoid.mul_mem _ (Submonoid.mul_mem _ hd₁ hd₂) hd₃) hd₄) hd₆
  have hD_ne : (algebraMap (𝓞 F) F D) ≠ 0 := by
    exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hD_mem
  have hd₁_ne : (algebraMap (𝓞 F) F d₁) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hd₁
  have hd₂_ne : (algebraMap (𝓞 F) F d₂) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hd₂
  have hd₃_ne : (algebraMap (𝓞 F) F d₃) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hd₃
  have hd₄_ne : (algebraMap (𝓞 F) F d₄) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hd₄
  have hd₆_ne : (algebraMap (𝓞 F) F d₆) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hd₆
  let u : Fˣ := Units.mk0 (algebraMap (𝓞 F) F D)⁻¹ (inv_ne_zero hD_ne)
  let C : WeierstrassCurve.VariableChange F := ⟨u, 0, 0, 0⟩
  have hu_inv : ((C.u⁻¹ : Fˣ) : F) = algebraMap (𝓞 F) F D := by
    dsimp [C, u]
    simp
  have hint_elem : ∀ r : 𝓞 F, DivAt v (algebraMap (𝓞 F) F r) 0 := by
    intro r
    simpa [DivAt] using v.valuation_le_one r
  have hint : IntegralAt v (C • W) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [WeierstrassCurve.variableChange_a₁]
      dsimp [C]
      rw [hu_inv, ← h₁]
      have heq : algebraMap (𝓞 F) F D * (algebraMap (𝓞 F) F n₁ / algebraMap (𝓞 F) F d₁ + 2 * 0) =
          algebraMap (𝓞 F) F (n₁ * (d₂ * d₃ * d₄ * d₆)) := by
        dsimp [D]; push_cast; field_simp; ring
      rw [heq]; exact hint_elem _
    · rw [WeierstrassCurve.variableChange_a₂]
      dsimp [C]
      rw [hu_inv, ← h₂]
      have heq : algebraMap (𝓞 F) F D ^ 2 *
          (algebraMap (𝓞 F) F n₂ / algebraMap (𝓞 F) F d₂ - 0 * W.a₁ + 3 * 0 - 0 ^ 2) =
          algebraMap (𝓞 F) F (D * (n₂ * (d₁ * d₃ * d₄ * d₆))) := by
        dsimp [D]; push_cast; field_simp; ring
      rw [heq]; exact hint_elem _
    · rw [WeierstrassCurve.variableChange_a₃]
      dsimp [C]
      rw [hu_inv, ← h₃]
      have heq : algebraMap (𝓞 F) F D ^ 3 *
          (algebraMap (𝓞 F) F n₃ / algebraMap (𝓞 F) F d₃ + 0 * W.a₁ + 2 * 0) =
          algebraMap (𝓞 F) F (D ^ 2 * (n₃ * (d₁ * d₂ * d₄ * d₆))) := by
        dsimp [D]; push_cast; field_simp; ring
      rw [heq]; exact hint_elem _
    · rw [WeierstrassCurve.variableChange_a₄]
      dsimp [C]
      rw [hu_inv, ← h₄]
      have heq : algebraMap (𝓞 F) F D ^ 4 *
          (algebraMap (𝓞 F) F n₄ / algebraMap (𝓞 F) F d₄ - 0 * W.a₃ + 2 * 0 * W.a₂ -
            (0 + 0 * 0) * W.a₁ + 3 * 0 ^ 2 - 2 * 0 * 0) =
          algebraMap (𝓞 F) F (D ^ 3 * (n₄ * (d₁ * d₂ * d₃ * d₆))) := by
        dsimp [D]; push_cast; field_simp; ring
      rw [heq]; exact hint_elem _
    · rw [WeierstrassCurve.variableChange_a₆]
      dsimp [C]
      rw [hu_inv, ← h₆]
      have heq : algebraMap (𝓞 F) F D ^ 6 *
          (algebraMap (𝓞 F) F n₆ / algebraMap (𝓞 F) F d₆ + 0 * W.a₄ + 0 ^ 2 * W.a₂ + 0 ^ 3 -
            0 * W.a₃ - 0 ^ 2 - 0 * 0 * W.a₁) =
          algebraMap (𝓞 F) F (D ^ 5 * (n₆ * (d₁ * d₂ * d₃ * d₄))) := by
        dsimp [D]; push_cast; field_simp; ring
      rw [heq]; exact hint_elem _
  have hΔ' : (C • W).Δ ≠ 0 := by
    rw [WeierstrassCurve.variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero 12 (Units.ne_zero _)) hΔ
  have hval_ne : v.valuation F (C • W).Δ ≠ 0 := (Valuation.ne_zero_iff _).mpr hΔ'
  have hval_le1 : v.valuation F (C • W).Δ ≤ 1 := (integralAt_c₄_and_Δ v hint).2
  obtain ⟨a, ha⟩ := WithZero.ne_zero_iff_exists.mp hval_ne
  let k : ℤ := Multiplicative.toAdd a
  have hexp : v.valuation F (C • W).Δ = WithZero.exp k := by
    rw [← ha]
    rfl
  have hk_le0 : k ≤ 0 := by
    rw [hexp, ← WithZero.exp_zero, WithZero.exp_le_exp] at hval_le1
    exact hval_le1
  let n : ℕ := (-k).toNat
  have hnk : -(n : ℤ) = k := by
    dsimp [n]
    omega
  refine ⟨n, C • W, ⟨⟨C, rfl⟩, hint⟩, ?_⟩
  unfold DivAt
  rw [hexp, ← hnk, WithZero.exp_le_exp]
  omega

/-- Local non-archimedean comparison: at every prime ideal `v` of `𝓞 F`, the positive logarithmic
`v`-adic absolute value of `jInv W` is bounded above by `minDiscOrd v W * log (absNorm v)`. -/
theorem posLog_adicAbv_jInv_le_minDiscOrd (v : HeightOneSpectrum (𝓞 F))
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) :
    Real.posLog ((FinitePlace.equivHeightOneSpectrum.symm v) (jInv W)) ≤
      (minDiscOrd v W : ℝ) * Real.log (Ideal.absNorm v.asIdeal) := by
  have hmem := Nat.sInf_mem (exists_model_not_divAt v hΔ)
  change ∃ W', IsModelAt v W W' ∧ ¬ DivAt v W'.Δ (minDiscOrd v W + 1) at hmem
  rcases hmem with ⟨W', ⟨⟨C, rfl⟩, hint⟩, hndiv⟩
  rw [← jInv_variableChange C W]
  obtain ⟨hc₄_le, hΔ_le⟩ := integralAt_c₄_and_Δ v hint
  have hΔ' : (C • W).Δ ≠ 0 := by
    rw [WeierstrassCurve.variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero 12 (Units.ne_zero _)) hΔ
  have hval_ne : v.valuation F (C • W).Δ ≠ 0 := (Valuation.ne_zero_iff _).mpr hΔ'
  obtain ⟨a, ha⟩ := WithZero.ne_zero_iff_exists.mp hval_ne
  let k : ℤ := Multiplicative.toAdd a
  have hexp_Δ : v.valuation F (C • W).Δ = WithZero.exp k := by
    rw [← ha]; rfl
  have hk_gt : -((minDiscOrd v W + 1 : ℕ) : ℤ) < k := by
    unfold DivAt at hndiv
    rw [hexp_Δ, WithZero.exp_le_exp, not_le] at hndiv
    exact hndiv
  have hk_ge : -(minDiscOrd v W : ℤ) ≤ k := by omega
  have hval_Δ_ge : WithZero.exp (-(minDiscOrd v W : ℤ)) ≤ v.valuation F (C • W).Δ := by
    rw [hexp_Δ, WithZero.exp_le_exp]
    exact hk_ge
  -- Translate through the strictly monotone map `WithZeroMulInt.toNNReal`
  let e : NNReal := (Ideal.absNorm v.asIdeal : NNReal)
  have he_gt1 : (1 : NNReal) < e := HeightOneSpectrum.one_lt_absNorm_nnreal v
  have he_ne0 : e ≠ 0 := HeightOneSpectrum.absNorm_ne_zero v
  have hmono := (WithZeroMulInt.toNNReal_strictMono he_gt1).monotone
  have habv_eq : ∀ y : F,
      (FinitePlace.equivHeightOneSpectrum.symm v) y =
        ((WithZeroMulInt.toNNReal he_ne0 (v.valuation F y) : NNReal) : ℝ) := by
    intro y
    rw [FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.norm_embedding,
      HeightOneSpectrum.adicAbv_def]
  have habv_c₄ : (FinitePlace.equivHeightOneSpectrum.symm v) ((C • W).c₄ ^ 3) ≤ 1 := by
    have hc43 : v.valuation F ((C • W).c₄ ^ 3) ≤ 1 := by
      rw [map_pow]
      exact pow_le_one₀ zero_le hc₄_le
    rw [habv_eq]
    have hnn := hmono hc43
    rw [map_one] at hnn
    exact_mod_cast hnn
  have habv_Δ : ((e : ℝ) ^ (-(minDiscOrd v W : ℤ))) ≤
      (FinitePlace.equivHeightOneSpectrum.symm v) (C • W).Δ := by
    rw [habv_eq]
    have hnn := hmono hval_Δ_ge
    have hexp_eval : WithZeroMulInt.toNNReal he_ne0 (WithZero.exp (-(minDiscOrd v W : ℤ))) =
        e ^ (-(minDiscOrd v W : ℤ)) := by
      rw [WithZeroMulInt.toNNReal_neg_apply he_ne0 WithZero.exp_ne_zero]
      simp
    rw [hexp_eval] at hnn
    exact_mod_cast hnn
  have he_real_gt1 : (1 : ℝ) < (e : ℝ) := by exact_mod_cast he_gt1
  have he_real_pos : (0 : ℝ) < (e : ℝ) := lt_trans zero_lt_one he_real_gt1
  have hzpow_pos : 0 < (e : ℝ) ^ (-(minDiscOrd v W : ℤ)) := zpow_pos he_real_pos _
  have habv_Δ_pos : 0 < (FinitePlace.equivHeightOneSpectrum.symm v) (C • W).Δ :=
    lt_of_lt_of_le hzpow_pos habv_Δ
  have hj_le : (FinitePlace.equivHeightOneSpectrum.symm v) (jInv (C • W)) ≤
      (e : ℝ) ^ (minDiscOrd v W) := by
    unfold jInv
    rw [map_div₀]
    have hdiv1 : (FinitePlace.equivHeightOneSpectrum.symm v) ((C • W).c₄ ^ 3) /
        (FinitePlace.equivHeightOneSpectrum.symm v) (C • W).Δ ≤
        1 / ((e : ℝ) ^ (-(minDiscOrd v W : ℤ))) := by
      have h1 : (FinitePlace.equivHeightOneSpectrum.symm v) ((C • W).c₄ ^ 3) /
          (FinitePlace.equivHeightOneSpectrum.symm v) (C • W).Δ ≤
          1 / (FinitePlace.equivHeightOneSpectrum.symm v) (C • W).Δ :=
        div_le_div_of_nonneg_right habv_c₄ habv_Δ_pos.le
      exact le_trans h1 (one_div_le_one_div_of_le hzpow_pos habv_Δ)
    have hinv_zpow : 1 / ((e : ℝ) ^ (-(minDiscOrd v W : ℤ))) = (e : ℝ) ^ (minDiscOrd v W) := by
      rw [one_div, zpow_neg, inv_inv, zpow_natCast]
    rwa [hinv_zpow] at hdiv1
  have hj_nn : 0 ≤ (FinitePlace.equivHeightOneSpectrum.symm v) (jInv (C • W)) :=
    AbsoluteValue.nonneg _ _
  rw [posLog_eq_log_max_one hj_nn]
  have hpow_ge1 : (1 : ℝ) ≤ (e : ℝ) ^ (minDiscOrd v W) :=
    one_le_pow₀ he_real_gt1.le
  have hmax_le : max 1 ((FinitePlace.equivHeightOneSpectrum.symm v) (jInv (C • W))) ≤
      (e : ℝ) ^ (minDiscOrd v W) := max_le hpow_ge1 hj_le
  have hlog := Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left 1 _)) hmax_le
  rw [Real.log_pow] at hlog
  simpa [e] using hlog

lemma finite_gt_one_places (x : F) :
    {v : HeightOneSpectrum (𝓞 F) |
      1 < (FinitePlace.equivHeightOneSpectrum.symm v) x}.Finite := by
  rcases eq_or_ne x 0 with rfl | hx
  · have hempty : {v : HeightOneSpectrum (𝓞 F) |
        1 < (FinitePlace.equivHeightOneSpectrum.symm v) 0} = ∅ := by
      ext v
      simp
    rw [hempty]
    exact Set.finite_empty
  · have hfin : (fun w : FinitePlace F ↦ w x).mulSupport.Finite :=
      FinitePlace.hasFiniteMulSupport hx
    refine (hfin.image FinitePlace.equivHeightOneSpectrum).subset ?_
    intro v hv
    refine ⟨FinitePlace.equivHeightOneSpectrum.symm v, ?_, by simp⟩
    change (FinitePlace.equivHeightOneSpectrum.symm v) x ≠ 1
    exact ne_of_gt hv

/-- `minDiscOrd · W` vanishes outside finitely many prime ideals of `𝓞 F` whenever `W.Δ ≠ 0`. -/
theorem finite_support_minDiscOrd {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) :
    (Function.support fun v : HeightOneSpectrum (𝓞 F) ↦
      (minDiscOrd v W : ℝ) * Real.log (Ideal.absNorm v.asIdeal)).Finite := by
  have hΔ_supp : {v : HeightOneSpectrum (𝓞 F) |
      (FinitePlace.equivHeightOneSpectrum.symm v) W.Δ ≠ 1}.Finite := by
    have hfin : (fun w : FinitePlace F ↦ w W.Δ).mulSupport.Finite :=
      FinitePlace.hasFiniteMulSupport hΔ
    refine (hfin.image FinitePlace.equivHeightOneSpectrum).subset ?_
    intro v hv
    exact ⟨FinitePlace.equivHeightOneSpectrum.symm v, hv, by simp⟩
  let bad :=
    {v : HeightOneSpectrum (𝓞 F) | 1 < (FinitePlace.equivHeightOneSpectrum.symm v) W.a₁} ∪
    {v : HeightOneSpectrum (𝓞 F) | 1 < (FinitePlace.equivHeightOneSpectrum.symm v) W.a₂} ∪
    {v : HeightOneSpectrum (𝓞 F) | 1 < (FinitePlace.equivHeightOneSpectrum.symm v) W.a₃} ∪
    {v : HeightOneSpectrum (𝓞 F) | 1 < (FinitePlace.equivHeightOneSpectrum.symm v) W.a₄} ∪
    {v : HeightOneSpectrum (𝓞 F) | 1 < (FinitePlace.equivHeightOneSpectrum.symm v) W.a₆} ∪
    {v : HeightOneSpectrum (𝓞 F) | (FinitePlace.equivHeightOneSpectrum.symm v) W.Δ ≠ 1}
  have hbad_fin : bad.Finite :=
    (((((finite_gt_one_places W.a₁).union (finite_gt_one_places W.a₂)).union
      (finite_gt_one_places W.a₃)).union (finite_gt_one_places W.a₄)).union
      (finite_gt_one_places W.a₆)).union hΔ_supp
  refine hbad_fin.subset fun v hv ↦ ?_
  by_contra hnot
  simp only [bad, Set.mem_union, Set.mem_ofPred, not_or, not_lt, not_ne_iff] at hnot
  rcases hnot with ⟨⟨⟨⟨⟨ha₁, ha₂⟩, ha₃⟩, ha₄⟩, ha₆⟩, hΔ1⟩
  have hle_val : ∀ {y : F}, (FinitePlace.equivHeightOneSpectrum.symm v) y ≤ 1 → DivAt v y 0 := by
    intro y hy
    unfold DivAt
    rw [FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.norm_embedding,
      HeightOneSpectrum.adicAbv_def] at hy
    have he_gt1 : (1 : NNReal) < (Ideal.absNorm v.asIdeal : NNReal) :=
      HeightOneSpectrum.one_lt_absNorm_nnreal v
    have hy_nn : WithZeroMulInt.toNNReal (HeightOneSpectrum.absNorm_ne_zero v) (v.valuation F y) ≤
        WithZeroMulInt.toNNReal (HeightOneSpectrum.absNorm_ne_zero v) 1 := by
      rw [map_one]
      exact_mod_cast hy
    have hval := (WithZeroMulInt.toNNReal_strictMono he_gt1).le_iff_le.mp hy_nn
    simpa using hval
  have hintW : IntegralAt v W :=
    ⟨hle_val ha₁, hle_val ha₂, hle_val ha₃, hle_val ha₄, hle_val ha₆⟩
  have hmodW : IsModelAt v W W := ⟨⟨1, (one_smul _ W).symm⟩, hintW⟩
  have hval_Δ_eq1 : v.valuation F W.Δ = 1 := by
    rw [FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.norm_embedding,
      HeightOneSpectrum.adicAbv_def] at hΔ1
    have he_gt1 : (1 : NNReal) < (Ideal.absNorm v.asIdeal : NNReal) :=
      HeightOneSpectrum.one_lt_absNorm_nnreal v
    have hnn : WithZeroMulInt.toNNReal (HeightOneSpectrum.absNorm_ne_zero v) (v.valuation F W.Δ) =
        WithZeroMulInt.toNNReal (HeightOneSpectrum.absNorm_ne_zero v) 1 := by
      rw [map_one]
      exact_mod_cast hΔ1
    exact (WithZeroMulInt.toNNReal_strictMono he_gt1).injective hnn
  have hndiv0 : ¬ DivAt v W.Δ (0 + 1) := by
    unfold DivAt
    rw [hval_Δ_eq1, ← WithZero.exp_zero, WithZero.exp_le_exp]
    omega
  have hzero_mem : (0 : ℕ) ∈ {n : ℕ | ∃ W', IsModelAt v W W' ∧ ¬ DivAt v W'.Δ (n + 1)} :=
    ⟨W, hmodW, hndiv0⟩
  have hmin0 : minDiscOrd v W = 0 := Nat.eq_zero_of_le_zero (Nat.sInf_le hzero_mem)
  apply hv
  simp [hmin0]

/-- **Main Inequality (`absoluteLogHeight (jInv W) ≤ naiveCurveHeight W`):**
For every Weierstrass curve `W` with `W.Δ ≠ 0` over a number field `F`, the absolute logarithmic
Weil height of its `j`-invariant is at most `naiveCurveHeight W`. -/
theorem absoluteLogHeight_jInv_le_naiveCurveHeight {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) :
    absoluteLogHeight (jInv W) ≤ naiveCurveHeight W := by
  unfold absoluteLogHeight naiveCurveHeight logMinDisc
  rw [NumberField.logHeight₁_eq, ← arch_sum_log_max_eq_sum_infinitePlace (jInv W),
    add_div, add_comm]
  have hd : (0 : ℝ) ≤ (finrank ℚ F : ℝ) := Nat.cast_nonneg _
  suffices hfin_le : (∑ᶠ w : FinitePlace F, Real.posLog (w (jInv W))) ≤
      ∑ᶠ v : HeightOneSpectrum (𝓞 F),
        (minDiscOrd v W : ℝ) * Real.log (Ideal.absNorm v.asIdeal) by
    linarith [div_le_div_of_nonneg_right hfin_le hd]
  rw [← finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
  have hsupp_lhs : (Function.support fun v : HeightOneSpectrum (𝓞 F) ↦
      Real.posLog ((FinitePlace.equivHeightOneSpectrum.symm v) (jInv W))).Finite := by
    refine (finite_gt_one_places (jInv W)).subset fun v hv ↦ ?_
    change Real.posLog ((FinitePlace.equivHeightOneSpectrum.symm v) (jInv W)) ≠ 0 at hv
    rw [Ne, Real.posLog_eq_zero_iff,
      abs_of_nonneg (AbsoluteValue.nonneg _ _), not_le] at hv
    exact hv
  have hsupp_rhs := finite_support_minDiscOrd hΔ
  classical
  let S : Finset (HeightOneSpectrum (𝓞 F)) := hsupp_lhs.toFinset ∪ hsupp_rhs.toFinset
  have hsub_l : (Function.support fun v : HeightOneSpectrum (𝓞 F) ↦
      Real.posLog ((FinitePlace.equivHeightOneSpectrum.symm v) (jInv W))) ⊆ ↑S :=
    fun v hv ↦ Finset.mem_union_left _ (hsupp_lhs.mem_toFinset.mpr hv)
  have hsub_r : (Function.support fun v : HeightOneSpectrum (𝓞 F) ↦
      (minDiscOrd v W : ℝ) * Real.log (Ideal.absNorm v.asIdeal)) ⊆ ↑S :=
    fun v hv ↦ Finset.mem_union_right _ (hsupp_rhs.mem_toFinset.mpr hv)
  rw [finsum_eq_sum_of_support_subset _ hsub_l, finsum_eq_sum_of_support_subset _ hsub_r]
  exact Finset.sum_le_sum fun v _ ↦ posLog_adicAbv_jInv_le_minDiscOrd v hΔ

/-- `GeneralisedSzpiroFieldSharpWith C` implies `SzpiroFieldSharpWith C` with zero constant loss. -/
theorem generalisedSzpiro_imp_szpiro {C : ℕ → ℕ → ℕ}
    (h : GeneralisedSzpiroFieldSharpWith C) : SzpiroFieldSharpWith C := by
  intro d m F _ _ hd W hΔ
  exact le_trans (logMinDisc_le_naiveCurveHeight W) (h d m F hd W hΔ)

/-- `GeneralisedSzpiroFieldSharpWith C` implies `JInvariantHeightFieldSharpWith C` with zero
constant loss. -/
theorem generalisedSzpiro_imp_jInvariantHeight {C : ℕ → ℕ → ℕ}
    (h : GeneralisedSzpiroFieldSharpWith C) : JInvariantHeightFieldSharpWith C := by
  intro d m F _ _ hd W hΔ
  exact le_trans (absoluteLogHeight_jInv_le_naiveCurveHeight hΔ) (h d m F hd W hΔ)

/-- **Zero-Loss 3-to-1 Equivalence for Any Constant Function `C : ℕ → ℕ → ℕ`:**
All three field-level Szpiro bounds with constant `C` hold if and only if
`GeneralisedSzpiroFieldSharpWith C` holds. -/
theorem szpiro_three_iff_generalised (C : ℕ → ℕ → ℕ) :
    (SzpiroFieldSharpWith C ∧ JInvariantHeightFieldSharpWith C ∧
      GeneralisedSzpiroFieldSharpWith C) ↔ GeneralisedSzpiroFieldSharpWith C :=
  ⟨fun h ↦ h.2.2, fun h ↦
    ⟨generalisedSzpiro_imp_szpiro h, generalisedSzpiro_imp_jInvariantHeight h, h⟩⟩

end ReductionProofs

end Corollaries

/-- **Top-Level `SzpiroConjectureSharp.OverField` 3-to-1 Equivalence:**
`OverField` is equivalent to its single generalised curve-height conjunct at the explicit two-step
exponential factorial constant. -/
theorem overField_iff_generalised :
    OverField ↔ Corollaries.GeneralisedSzpiroFieldSharpWith
      (fun d m : ℕ ↦ 7 * 2 ^ 2 ^ ((d + 3).factorial ^ 160 * (36 * m + 42) ^ 2) + 72) := by
  unfold OverField
  constructor
  · intro h
    exact (h _ rfl).2.2
  · intro h C hC
    subst hC
    exact (Corollaries.szpiro_three_iff_generalised _).mpr h

end SzpiroConjectureSharp

/-! ## Part II: `SerreUniformityQuestion.Statement` 4-to-3 Reduction & Rational Specializations -/

namespace SerreUniformityQuestion

section

open NumberField IsDedekindDomain Module WeierstrassCurve Height Matrix Real

open scoped Classical MatrixGroups

namespace GaloisImages

variable {F : Type} [Field F]

abbrev Points (W : WeierstrassCurve F) := (W.baseChange (AlgebraicClosure F)).toAffine.Point

noncomputable def arithmeticAction (W : WeierstrassCurve F)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :
    Points W →+ Points W :=
  Affine.Point.map (W' := W) (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F)

def WithoutComplexMultiplication (W : WeierstrassCurve F) : Prop :=
  ∀ (σ : F →+* ℂ) (L : PeriodPair),
    L.g₂ = (W.map σ).c₄ / 12 ∧ L.g₃ = (W.map σ).c₆ / 216 → ∀ α : ℂ,
      (∀ ω ∈ L.lattice, α * ω ∈ L.lattice) → ∃ n : ℤ, α = n

def ContainsSpecialLinear (W : WeierstrassCurve F) (p : ℕ) : Prop :=
  ∃ e : (Fin 2 → ZMod p) →+ Points W, Function.Injective e ∧ (∀ T, p • T = 0 → T ∈ e.range) ∧
    ∀ g : SL(2, ZMod p), ∃ σ, ∀ v, arithmeticAction W σ (e v) = e (g.1 *ᵥ v)

def Full (W : WeierstrassCurve F) (p : ℕ) : Prop :=
  ∃ e : (Fin 2 → ZMod p) →+ Points W, Function.Injective e ∧ (∀ T, p • T = 0 → T ∈ e.range) ∧
    ∀ g : GL (Fin 2) (ZMod p), ∃ σ, ∀ v, arithmeticAction W σ (e v) = e (g.1 *ᵥ v)

end GaloisImages

end

section

open NumberField Module WeierstrassCurve

open scoped Classical

def StrongUniformity : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 →
    (∀ (σ : F →+* ℂ) (L : PeriodPair), L.g₂ = (W.map σ).c₄ / 12 ∧ L.g₃ = (W.map σ).c₆ / 216 →
      ∀ α : ℂ, (∀ ω ∈ L.lattice, α * ω ∈ L.lattice) → ∃ n : ℤ, α = n) →
    p.Prime → 2 ^ 2 ^ 2 ^ (360 * finrank ℚ F ^ 2 + 13) < p →
      ∃ e : (Fin 2 → ZMod p) →+ (W.baseChange (AlgebraicClosure F)).toAffine.Point,
        (Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range) ∧
        ∀ g : GL (Fin 2) (ZMod p),
          (g : Matrix (Fin 2) (Fin 2) (ZMod p)).det = 1 ∨ ¬ (p : ℤ) ∣ discr F →
          ∃ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, ∀ v,
            Affine.Point.map (W' := W) (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F) (e v) =
              e ((g : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v)

end

section

open NumberField Module WeierstrassCurve

open scoped Classical

def SerreUniformity : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 →
    (∀ (σ : F →+* ℂ) (L : PeriodPair), L.g₂ = (W.map σ).c₄ / 12 ∧ L.g₃ = (W.map σ).c₆ / 216 →
      ∀ α : ℂ, (∀ ω ∈ L.lattice, α * ω ∈ L.lattice) → ∃ n : ℤ, α = n) →
    p.Prime → 2 ^ 2 ^ (252500 * 2 ^ finrank ℚ F + 8) * (2 + Nat.log 2 (discr F).natAbs) ^ 120 < p →
    ¬ (p : ℤ) ∣ discr F →
      ∃ e : (Fin 2 → ZMod p) →+ (W.baseChange (AlgebraicClosure F)).toAffine.Point,
        (Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range) ∧
        ∀ g : GL (Fin 2) (ZMod p), ∃ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, ∀ v,
          Affine.Point.map (W' := W) (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F) (e v) =
            e ((g : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v)

end

section

open WeierstrassCurve Polynomial

open scoped Classical

def SerreUniformityRatAbove (B : ℕ) : Prop :=
  ∀ (W : WeierstrassCurve ℚ) (p : ℕ), W.Δ ≠ 0 →
    (∀ (σ : ℚ →+* ℂ) (L : PeriodPair), L.g₂ = (W.map σ).c₄ / 12 ∧ L.g₃ = (W.map σ).c₆ / 216 →
      ∀ α : ℂ, (∀ ω ∈ L.lattice, α * ω ∈ L.lattice) → ∃ n : ℤ, α = n) →
    p.Prime → B < p →
      ∃ e : (Fin 2 → ZMod p) →+ (W.baseChange (AlgebraicClosure ℚ)).toAffine.Point,
        (Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range) ∧
        ∀ g : GL (Fin 2) (ZMod p), ∃ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, ∀ v,
          Affine.Point.map (W' := W) (σ : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ) (e v) =
            e ((g : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v)

end

open NumberField Module GaloisImages in
def LargeImageAbove (c : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) [W.IsElliptic],
    WithoutComplexMultiplication W → ∀ p : ℕ, p.Prime →
      c * finrank ℚ F ^ 4 < p → ContainsSpecialLinear W p ∧ (¬(p : ℤ) ∣ discr F → Full W p)

def Statement : Prop :=
  LargeImageAbove (2 ^ 2 ^ 2 ^ 20) ∧
  StrongUniformity ∧
  SerreUniformity ∧
  SerreUniformityRatAbove (2 ^ 2 ^ 161)

/-! ### Proofs of `LargeImageAbove → StrongUniformity`, 4-to-3 Equivalence, and `ℚ`-Deductions -/

section SerreReductions

open NumberField Module WeierstrassCurve GaloisImages

open scoped MatrixGroups

/-- Full `GL₂(𝔽_p)` Galois surjectivity restricts immediately to `SL₂(𝔽_p)` surjectivity. -/
theorem full_imp_containsSpecialLinear {F : Type} [Field F] (W : WeierstrassCurve F) (p : ℕ)
    (h : Full W p) : ContainsSpecialLinear W p := by
  rcases h with ⟨e, hinj, hsurj, hact⟩
  refine ⟨e, hinj, hsurj, fun g ↦ ?_⟩
  obtain ⟨σ, hσ⟩ := hact (Matrix.SpecialLinearGroup.toGL g)
  refine ⟨σ, fun v ↦ ?_⟩
  simpa [Matrix.SpecialLinearGroup.coe_GL_coe_matrix] using hσ v

lemma pow2_lt_pow2 (m n : ℕ) (h : m < n) : 2 ^ m < 2 ^ n :=
  @Nat.pow_lt_pow_right 2 m n Nat.one_lt_two h

lemma pow2_le_pow2 (m n : ℕ) (h : m ≤ n) : 2 ^ m ≤ 2 ^ n :=
  @Nat.pow_le_pow_right 2 Nat.zero_lt_two m n h

lemma tower_mul_self_lt_next (x y k k1 : ℕ)
    (hx : x ≤ 2 ^ 2 ^ 2 ^ k) (hy : y ≤ 2 ^ 2 ^ 2 ^ k)
    (hk : 1 ≤ k) (hk1 : k + 1 = k1) :
    x * y < 2 ^ 2 ^ 2 ^ k1 := by
  subst hk1
  have hmul : x * y ≤ 2 ^ (2 ^ (2 ^ k + 1)) := by
    have h1 : x * y ≤ 2 ^ 2 ^ 2 ^ k * 2 ^ 2 ^ 2 ^ k := Nat.mul_le_mul hx hy
    have h2 : 2 ^ 2 ^ 2 ^ k * 2 ^ 2 ^ 2 ^ k = 2 ^ (2 ^ 2 ^ k + 2 ^ 2 ^ k) :=
      (pow_add 2 (2 ^ 2 ^ k) (2 ^ 2 ^ k)).symm
    have h3 : 2 ^ 2 ^ k + 2 ^ 2 ^ k = 2 ^ (2 ^ k + 1) := by
      rw [pow_succ, mul_two]
    rw [h3] at h2
    exact h2 ▸ h1
  have h2k : 1 < 2 ^ k :=
    lt_of_lt_of_le (by norm_num : 1 < 2 ^ 1) (pow2_le_pow2 1 k hk)
  have hexp : 2 ^ k + 1 < 2 ^ (k + 1) := by
    rw [pow_succ]
    omega
  exact lt_of_le_of_lt hmul (pow2_lt_pow2 (2 ^ (2 ^ k + 1)) (2 ^ (2 ^ (k + 1)))
    (pow2_lt_pow2 (2 ^ k + 1) (2 ^ (k + 1)) hexp))

/-- Tower-height domination `(2 ^ 2 ^ 2 ^ 20) * d ^ 4 < 2 ^ 2 ^ 2 ^ (360 * d ^ 2 + 13)` for every
degree `d ≥ 1`. -/
theorem serre_threshold_lt_strong_threshold {d : ℕ} (hd : 1 ≤ d) :
    2 ^ 2 ^ 2 ^ 20 * d ^ 4 < 2 ^ 2 ^ 2 ^ (360 * d ^ 2 + 13) := by
  let M : ℕ := 360 * d ^ 2 + 12
  have hM_ge : 372 ≤ M := by
    dsimp [M]
    nlinarith
  have h20_le : 20 ≤ M := le_trans (by norm_num : 20 ≤ 372) hM_ge
  have hd4_le_M : d * 4 ≤ M := by
    dsimp [M]
    nlinarith
  have h1 : 2 ^ 2 ^ 2 ^ 20 ≤ 2 ^ 2 ^ 2 ^ M :=
    pow2_le_pow2 (2 ^ 2 ^ 20) (2 ^ 2 ^ M)
      (pow2_le_pow2 (2 ^ 20) (2 ^ M) (pow2_le_pow2 20 M h20_le))
  have hd_le : d ≤ 2 ^ d := (Nat.lt_two_pow_self (n := d)).le
  have hM_le : M ≤ 2 ^ M := (Nat.lt_two_pow_self (n := M)).le
  have hd4_le : d ^ 4 ≤ 2 ^ 2 ^ 2 ^ M :=
    @le_trans ℕ _ (d ^ 4) ((2 ^ d) ^ 4) (2 ^ 2 ^ 2 ^ M) (Nat.pow_le_pow_left hd_le 4)
      (@le_trans ℕ _ ((2 ^ d) ^ 4) (2 ^ (d * 4)) (2 ^ 2 ^ 2 ^ M) (le_of_eq (pow_mul 2 d 4).symm)
        (@le_trans ℕ _ (2 ^ (d * 4)) (2 ^ M) (2 ^ 2 ^ 2 ^ M) (pow2_le_pow2 (d * 4) M hd4_le_M)
          (pow2_le_pow2 M (2 ^ 2 ^ M)
            (le_trans hM_le (pow2_le_pow2 M (2 ^ M) hM_le)))))
  exact tower_mul_self_lt_next (2 ^ 2 ^ 2 ^ 20) (d ^ 4) M (360 * d ^ 2 + 13)
    h1 hd4_le (le_trans (by norm_num : 1 ≤ 372) hM_ge) rfl

/-- **Unconditional Implication `LargeImageAbove (2 ^ 2 ^ 2 ^ 20) → StrongUniformity`:**
The polynomial-in-degree large-image bound implies the triple-exponential `StrongUniformity`
bound across all number fields `F` and non-CM elliptic curves `W / F`. -/
theorem largeImageAbove_imp_strongUniformity
    (hlarge : LargeImageAbove (2 ^ 2 ^ 2 ^ 20)) : StrongUniformity := by
  intro F _ _ W p hΔ hncm hp hp_gt
  have : W.IsElliptic := (WeierstrassCurve.isElliptic_iff W).mpr (IsUnit.mk0 W.Δ hΔ)
  have hd_pos : 1 ≤ finrank ℚ F := Module.finrank_pos
  have hp_large : 2 ^ 2 ^ 2 ^ 20 * finrank ℚ F ^ 4 < p :=
    lt_trans (serre_threshold_lt_strong_threshold hd_pos) hp_gt
  obtain ⟨hSL, hFull⟩ := hlarge F W hncm p hp hp_large
  by_cases hdiv : (p : ℤ) ∣ discr F
  · rcases hSL with ⟨e, hinj, hsurj, hact⟩
    refine ⟨e, ⟨hinj, hsurj⟩, fun g hg ↦ ?_⟩
    have hdet : (g : Matrix (Fin 2) (Fin 2) (ZMod p)).det = 1 :=
      hg.resolve_right (not_not.mpr hdiv)
    let gSL : SL(2, ZMod p) := ⟨(g : Matrix (Fin 2) (Fin 2) (ZMod p)), hdet⟩
    obtain ⟨σ, hσ⟩ := hact gSL
    exact ⟨σ, hσ⟩
  · rcases hFull hdiv with ⟨e, hinj, hsurj, hact⟩
    exact ⟨e, ⟨hinj, hsurj⟩, fun g _ ↦ hact g⟩

/-- **4-to-3 Equivalence of `SerreUniformityQuestion.Statement`:**
`StrongUniformity` is redundant inside `SerreUniformityQuestion.Statement`. -/
theorem serre_statement_iff :
    Statement ↔
      LargeImageAbove (2 ^ 2 ^ 2 ^ 20) ∧
      SerreUniformity ∧
      SerreUniformityRatAbove (2 ^ 2 ^ 161) := by
  unfold Statement
  constructor
  · rintro ⟨h1, _, h3, h4⟩
    exact ⟨h1, h3, h4⟩
  · rintro ⟨h1, h3, h4⟩
    exact ⟨h1, largeImageAbove_imp_strongUniformity h1, h3, h4⟩

lemma prime_not_dvd_discr_rat {p : ℕ} (hp : p.Prime) : ¬ (p : ℤ) ∣ discr ℚ := by
  rw [Rat.numberField_discr]
  intro hdvd
  have hle : (p : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one hdvd
  have hp2 : 2 ≤ p := hp.two_le
  omega

/-- Specializing `LargeImageAbove c` to `F = ℚ` (`finrank ℚ ℚ = 1`, `discr ℚ = 1`) yields
`SerreUniformityRatAbove c` with zero constant loss. -/
theorem largeImageAbove_imp_serreUniformityRatAbove {c : ℕ}
    (hlarge : LargeImageAbove c) : SerreUniformityRatAbove c := by
  intro W p hΔ hncm hp hp_gt
  have : W.IsElliptic := (WeierstrassCurve.isElliptic_iff W).mpr (IsUnit.mk0 W.Δ hΔ)
  have hrank : finrank ℚ ℚ = 1 := Module.finrank_self ℚ
  have hp_c : c * finrank ℚ ℚ ^ 4 < p := by
    rw [hrank, one_pow, mul_one]
    exact hp_gt
  obtain ⟨_, hFull⟩ := hlarge ℚ W hncm p hp hp_c
  rcases hFull (prime_not_dvd_discr_rat hp) with ⟨e, hinj, hsurj, hact⟩
  exact ⟨e, ⟨hinj, hsurj⟩, hact⟩

/-- Specializing `StrongUniformity` to `F = ℚ` yields
`SerreUniformityRatAbove (2 ^ 2 ^ 2 ^ 373)`. -/
theorem strongUniformity_imp_serreUniformityRatAbove
    (hstrong : StrongUniformity) : SerreUniformityRatAbove (2 ^ 2 ^ 2 ^ 373) := by
  intro W p hΔ hncm hp hp_gt
  have hrank : finrank ℚ ℚ = 1 := Module.finrank_self ℚ
  have hexp : 360 * finrank ℚ ℚ ^ 2 + 13 = 373 := by
    rw [hrank]
    norm_num
  have hp' : 2 ^ 2 ^ 2 ^ (360 * finrank ℚ ℚ ^ 2 + 13) < p := by
    rw [hexp]
    exact hp_gt
  obtain ⟨e, he, hact⟩ := hstrong ℚ W p hΔ hncm hp hp'
  exact ⟨e, he, fun g ↦ hact g (Or.inr (prime_not_dvd_discr_rat hp))⟩

/-- Specializing `SerreUniformity` to `F = ℚ` yields
`SerreUniformityRatAbove (2 ^ 2 ^ 505008 * 2 ^ 120)`. -/
theorem serreUniformity_imp_serreUniformityRatAbove
    (hserre : SerreUniformity) :
    SerreUniformityRatAbove (2 ^ 2 ^ 505008 * 2 ^ 120) := by
  intro W p hΔ hncm hp hp_gt
  have hrank : finrank ℚ ℚ = 1 := Module.finrank_self ℚ
  have hdiscr : (discr ℚ).natAbs = 1 := by
    rw [Rat.numberField_discr]
    rfl
  have hexp1 : 252500 * 2 ^ finrank ℚ ℚ + 8 = 505008 := by
    rw [hrank]
    norm_num
  have hexp2 : 2 + Nat.log 2 (discr ℚ).natAbs = 2 := by
    rw [hdiscr, Nat.log_one_right]
  have hp' : 2 ^ 2 ^ (252500 * 2 ^ finrank ℚ ℚ + 8) *
      (2 + Nat.log 2 (discr ℚ).natAbs) ^ 120 < p := by
    rw [hexp1, hexp2]
    exact hp_gt
  exact hserre ℚ W p hΔ hncm hp hp' (prime_not_dvd_discr_rat hp)

lemma two_pow_two_pow_lt_mul (a b c : ℕ) (hab : a < b) :
    2 ^ 2 ^ a < 2 ^ 2 ^ b * 2 ^ c :=
  lt_of_lt_of_le (pow2_lt_pow2 (2 ^ a) (2 ^ b) (pow2_lt_pow2 a b hab))
    (Nat.le_mul_of_pos_right (2 ^ 2 ^ b) (Nat.two_pow_pos c))

lemma two_pow_two_pow_mul_lt (a b d : ℕ) (hba : b < a) (had : a + 1 ≤ 2 ^ d) :
    2 ^ 2 ^ a * 2 ^ b < 2 ^ 2 ^ 2 ^ d := by
  have hb2 : b < 2 ^ a := lt_trans hba Nat.lt_two_pow_self
  have hsum : 2 ^ a + b < 2 ^ (a + 1) := by
    rw [pow_succ]
    omega
  exact lt_of_le_of_lt (le_of_eq (pow_add 2 (2 ^ a) b).symm)
    (lt_of_lt_of_le (pow2_lt_pow2 (2 ^ a + b) (2 ^ (a + 1)) hsum)
      (pow2_le_pow2 (2 ^ (a + 1)) (2 ^ 2 ^ d) (pow2_le_pow2 (a + 1) (2 ^ d) had)))

lemma tower3_lt_tower3 (a b : ℕ) (hab : a < b) :
    2 ^ 2 ^ 2 ^ a < 2 ^ 2 ^ 2 ^ b :=
  pow2_lt_pow2 (2 ^ 2 ^ a) (2 ^ 2 ^ b)
    (pow2_lt_pow2 (2 ^ a) (2 ^ b) (pow2_lt_pow2 a b hab))

/-- Strict hierarchy among the four rational prime thresholds in `SerreUniformityQuestion`:
`2 ^ 2 ^ 161 < 2 ^ 2 ^ 505008 * 2 ^ 120 < 2 ^ 2 ^ 2 ^ 20 < 2 ^ 2 ^ 2 ^ 373`. -/
theorem serre_rat_threshold_hierarchy :
    2 ^ 2 ^ 161 < 2 ^ 2 ^ 505008 * 2 ^ 120 ∧
      2 ^ 2 ^ 505008 * 2 ^ 120 < 2 ^ 2 ^ 2 ^ 20 ∧
      2 ^ 2 ^ 2 ^ 20 < 2 ^ 2 ^ 2 ^ 373 :=
  ⟨two_pow_two_pow_lt_mul 161 505008 120 (by norm_num),
   two_pow_two_pow_mul_lt 505008 120 20 (by norm_num) (by norm_num),
   tower3_lt_tower3 20 373 (by norm_num)⟩

end SerreReductions

end SerreUniformityQuestion
