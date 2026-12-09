module

public import ArithmeticJets.ExplicitBounds
public import ArithmeticJets.RationalAbc
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.NumberTheory.Padics.PadicNorm
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation

/-!
# Diophantine Bridges Across Relative, Number-Field, and Rational `abc` & Ridout-to-Roth

This module establishes exact, unconditional cross-archive implications and equivalences linking
five
archived problem formulations (`AbcInequalityRelative`, `AbcInequalityFields`,
`AbcInequalityRationals`, `EffectiveRidout`, and `EffectiveRoth`), as well as connecting the
degree-one number-field `abc` inequality directly to our global three-site Wronskian jet criterion
(`ArithmeticJets.RationalAbc.Fits`):

1. **`AbcInequalityRelative.Statement → AbcInequalityFields.Statement`**:
   Specializing `RelativeForm` to the ground field `ℚ` (`discr ℚ = 1`, `finrank ℚ ℚ = 1`) recovers
   `SharpInequalityFixedDegree` with identical double-exponential constant; positivity of
   `finrank ℚ F` and tower monotonicity yield `SharpInequalityAllDegrees` (so
   `AbcInequalityFields.Statement ↔ SharpInequalityFixedDegree ∧ InequalityFixedDegree`); and
   `1 ≤ |discr F|` yields `SlopeOneExplicit → InequalityFixedDegree`.
2. **Exact Zero-Loss Degree-1 Equivalence**:
   `AbcInequalityFields.AbcStatement.SharpInequalityAt 1 ε C ↔
    AbcInequalityRationals.AbcStatement.NaturalInequalityAt ε (Real.exp C)` for all `ε, C : ℝ`,
   together with `AbcInequalityRationals.Statement → ∀ n, SharpInequalityAt 1 (1 / (n + 1)) ...`
   and `sharpInequalityAt_one_iff_fits`.
3. **Quantitative `EffectiveRidout` to `EffectiveRoth` Reduction**:
   `RidoutWith C → RothWith (fun d n ↦ (d + 1) * (C d n + 3))` for all `C : ℕ → ℕ → ℕ` (and
   `RothWith (fun d n ↦ max 2 ((d + 1) * C d n))` when `2 ≤ C d n`, handling `x = 0` and
   non-coprime `(x, y)` uniformly via an algebraic Liouville bound), plus primitive recursiveness
   of `ridoutExplicit` yielding `EffectiveRidout.Statement → ∃ C, Computable₂ C ∧ RothWith C`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

/-! ## Verbatim Archived Predicates (`AbcInequalityFields`, `AbcInequalityRelative`,
`AbcInequalityRationals`, `EffectiveRidout`, `EffectiveRoth`) -/

namespace AbcInequalityFields

section
namespace AbcStatement
open NumberField Height IsDedekindDomain Real Module
variable {F : Type} [Field F] [NumberField F]

noncomputable def absoluteLogHeight (x : F) : ℝ := logHeight₁ x / finrank ℚ F

noncomputable def logarithmicRadical (x : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

end AbcStatement
end

section
namespace AbcStatement

def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

end AbcStatement
end

section
namespace AbcStatement
open NumberField Real Module

def SharpInequalityAt (d : ℕ) (ε C : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : F, x ≠ 0 → x ≠ 1 →
    absoluteLogHeight x ≤ (1 + ε) * (logarithmicRadical x + log |(discr F : ℝ)| / d) + C

def SharpInequalityAllDegrees : Prop := ∀ d n : ℕ,
  SharpInequalityAt d (1 / (n + 1))
    (2 ^ 2 ^ 2 ^ ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1)) : ℕ)

end AbcStatement
end

namespace Arithmetic.FixedDegree
open AbcStatement NumberField

def SharpInequalityFixedDegree : Prop := ∀ d n : ℕ,
  SharpInequalityAt d (1 / (n + 1)) (2 ^ 2 ^ ((d + 3).factorial ^ 160 * (n + 2) ^ 2) : ℕ)

end Arithmetic.FixedDegree

namespace Arithmetic.AllDegreesForm.BoundedDegree
open NumberField Module AbcStatement

def InequalityFixedDegree : Prop :=
  ∀ (t : ℕ) (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 → x ≠ 1 →
    absoluteLogHeight x ≤ (1 + 1 / ((t : ℝ) + 1)) * logarithmicRadical x +
      (tower 2 (2 ^ 16 * (t + 2)) : ℕ) *
        (Real.log |(discr F : ℝ)| / finrank ℚ F +
          (1 + Real.log (finrank ℚ F)) ^ 2 ^ (2 ^ 13 * (t + 2)))

end Arithmetic.AllDegreesForm.BoundedDegree

def Statement : Prop :=
  AbcStatement.SharpInequalityAllDegrees ∧
  Arithmetic.FixedDegree.SharpInequalityFixedDegree ∧
  Arithmetic.AllDegreesForm.BoundedDegree.InequalityFixedDegree

end AbcInequalityFields

noncomputable section
namespace AbcInequalityRelative

namespace AbcStatement
open NumberField Height IsDedekindDomain Real Module
variable {F : Type} [Field F] [NumberField F]

noncomputable def absoluteLogHeight (x : F) : ℝ := logHeight₁ x / finrank ℚ F

noncomputable def logarithmicRadical (x : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

end AbcStatement

namespace Arithmetic.RelativeForm
open NumberField Module AbcStatement

def RelativeAt (r n C E : ℕ) : Prop :=
  ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F],
    finrank k F = r → ∀ x : F, x ≠ 0 → x ≠ 1 →
      absoluteLogHeight x ≤
        (1 + 1 / ((n : ℝ) + 1)) * (logarithmicRadical x + Real.log |(discr F : ℝ)| / finrank ℚ F) +
          C * (Real.log |(discr k : ℝ)| / finrank ℚ k + (1 + Real.log (finrank ℚ k)) ^ E)

end Arithmetic.RelativeForm

namespace Arithmetic.FixedDegree
open AbcStatement NumberField

def AbcRelativeFixedDegree : Prop := ∀ r n : ℕ,
  RelativeForm.RelativeAt r n
    (2 ^ 2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2))
    (2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2))

end Arithmetic.FixedDegree

namespace Arithmetic.ConstantSlope
open NumberField Module

def AllFieldsAt (A B : ℝ) (C E : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 → x ≠ 1 →
    AbcStatement.absoluteLogHeight x ≤
      A * AbcStatement.logarithmicRadical x + B * (Real.log |(discr F : ℝ)| / finrank ℚ F) +
        C * (1 + Real.log (finrank ℚ F)) ^ E

def SlopeTwoWith (C : ℕ → ℕ) (E : ℕ) : Prop :=
  ∀ t : ℕ, AllFieldsAt (2 + 1 / (t + 1)) (2 + 1 / (t + 1)) (C t) E

def SlopeOneWith (B C E : ℕ → ℕ) : Prop :=
  ∀ t : ℕ, AllFieldsAt (1 + 1 / (t + 1)) (B t) (C t) (E t)

def SlopeTwoExplicit : Prop := SlopeTwoWith (fun t => 2 ^ (4096 * (t + 1)) ^ 864) (2 ^ 60)

def SlopeOneExplicit : Prop :=
  SlopeOneWith (fun t => 2 ^ (2 ^ 13 * (t + 2)))
    (fun t => 2 ^ 2 ^ (2 ^ 16 * (t + 2))) fun t => 2 ^ (2 ^ 13 * (t + 2))

end Arithmetic.ConstantSlope

def RelativeForm : Prop := Arithmetic.FixedDegree.AbcRelativeFixedDegree

def AllDegrees : Prop :=
  Arithmetic.ConstantSlope.SlopeTwoExplicit ∧ Arithmetic.ConstantSlope.SlopeOneExplicit

def Statement : Prop := RelativeForm ∧ AllDegrees

end AbcInequalityRelative
end

namespace AbcInequalityRationals

namespace AbcStatement

def naturalRadical (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p

def NaturalInequalityAt (ε K : ℝ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    (c : ℝ) ≤ K * (naturalRadical (a * b * c) : ℝ) ^ (1 + ε)

def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

def AbcInequality : Prop := ∀ n : ℕ, NaturalInequalityAt (1 / (n + 1)) (tower 3 (12 * n + 90) : ℕ)

end AbcStatement

def Statement : Prop := AbcStatement.AbcInequality

end AbcInequalityRationals

namespace EffectiveRidout

noncomputable section
namespace Arithmetic.Roth

def coefficientNorm (f : Polynomial ℤ) : ℝ := ∑ i ∈ f.support, |(f.coeff i : ℝ)|

def logSum (S : Finset ℕ) : ℝ := ∑ l ∈ S, Real.log l

def RidoutBound (d : ℕ) (ε C : ℝ) : Prop :=
  ∀ f : Polynomial ℤ, f.natDegree = d → Irreducible (f.map (Int.castRingHom ℚ)) →
    ∀ α : ℝ, Polynomial.aeval α f = 0 → ∀ S : Finset ℕ, (∀ l ∈ S, l.Prime) →
      ∀ x y : ℤ, x ≠ 0 → 0 < y → IsCoprime x y →
        C * (1 + Real.log (coefficientNorm f) + logSum S) ≤ Real.log y →
          (y : ℝ) ^ (-2 - ε) <
            |α - x / y| * ∏ l ∈ S, ((padicNorm l (x : ℚ) * padicNorm l (y : ℚ) : ℚ) : ℝ)

def RidoutWith (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ d t : ℕ, 2 ≤ d → RidoutBound d (1 / ((t : ℝ) + 1)) (C d t)

end Arithmetic.Roth
end

namespace Arithmetic.Roth

def ridoutExplicit (d t : ℕ) : ℕ :=
  2 ^ ((d + t + 2) ^ (2 * d + 4) ^ (24 * (t + 1) ^ 2 + 2) + 2) ^ 16000

def ridoutWith_explicit : Prop := RidoutWith ridoutExplicit

end Arithmetic.Roth

def Statement : Prop := Arithmetic.Roth.ridoutWith_explicit

end EffectiveRidout

namespace EffectiveRoth

namespace ExplicitBounds.RothTheorem

def rothExplicitThreshold (e n : ℕ) : ℕ :=
  2 ^ (2 ^ 64 * (n + 1) ^ 6 * (Nat.log 2 (e * (n + 1)) + 2) ^ 5)

def rpow_lt_abs_sub_of_rothExplicitThreshold : Prop :=
  ∀ (n : ℕ) (f : Polynomial ℤ), 2 ≤ f.natDegree →
    Irreducible (f.map (Int.castRingHom ℚ)) → ∀ α : ℝ, Polynomial.aeval α f = 0 →
      ∀ x y : ℤ, 0 < y →
        rothExplicitThreshold f.natDegree n *
          (1 + Real.log (∑ i ∈ f.support, |(f.coeff i : ℝ)|)) ≤ Real.log y →
          (y : ℝ) ^ (-2 - 1 / ((n : ℝ) + 1)) < |α - x / y|

end ExplicitBounds.RothTheorem

def Statement : Prop := ExplicitBounds.RothTheorem.rpow_lt_abs_sub_of_rothExplicitThreshold

end EffectiveRoth

/-! ## Bridge Proofs -/

namespace ArithmeticJets.AbcAndRidoutBridges

open NumberField Module Real Polynomial Finset

/-- Monotonicity of `SharpInequalityAt` in the additive constant `C`. -/
theorem sharpInequalityAt_mono {d : ℕ} {ε C₁ C₂ : ℝ} (hC : C₁ ≤ C₂)
    (h : AbcInequalityFields.AbcStatement.SharpInequalityAt d ε C₁) :
    AbcInequalityFields.AbcStatement.SharpInequalityAt d ε C₂ := by
  intro F _ _ hd x hx0 hx1
  exact (h F hd x hx0 hx1).trans (by linarith)

/-- Specializing `AbcInequalityRelative.RelativeForm` to `k = ℚ` yields
`AbcInequalityFields.Arithmetic.FixedDegree.SharpInequalityFixedDegree` with zero constant loss. -/
theorem sharpFixed_of_relative (h : AbcInequalityRelative.RelativeForm) :
    AbcInequalityFields.Arithmetic.FixedDegree.SharpInequalityFixedDegree := by
  intro d n F _ _ hd x hx0 hx1
  have hrel := h d n ℚ F hd x hx0 hx1
  have hdiscr : (discr ℚ : ℝ) = 1 := by exact_mod_cast NumberField.discr_rat
  have hfin : (finrank ℚ ℚ : ℝ) = 1 := by simp
  rw [hdiscr, abs_one, Real.log_one, zero_div, zero_add, hfin, Real.log_one, add_zero, one_pow,
    mul_one, hd] at hrel
  exact hrel

/-- `SharpInequalityFixedDegree` implies `SharpInequalityAllDegrees`: `d = 0` is vacuous because
`0 < finrank ℚ F`, and for `d ≥ 1` the triple-exponential constant dominates the
double-exponential one. -/
theorem sharpAll_of_sharpFixed
    (h : AbcInequalityFields.Arithmetic.FixedDegree.SharpInequalityFixedDegree) :
    AbcInequalityFields.AbcStatement.SharpInequalityAllDegrees := by
  intro d n
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · intro F _ _ h0
    have hpos : 0 < finrank ℚ F := Module.finrank_pos
    omega
  · refine sharpInequalityAt_mono ?_ (h d n)
    exact_mod_cast Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) (by
      have hf : 1 ≤ (d + 3).factorial := Nat.factorial_pos _
      have h1 : (d + 3).factorial ^ 160 * (n + 2) ^ 2 ≤
          (d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1) :=
        Nat.mul_le_mul (Nat.pow_le_pow_right hf (by omega))
          (Nat.pow_le_pow_right (by omega) (by omega))
      exact h1.trans (Nat.le_of_lt Nat.lt_two_pow_self)))

/-- The three-conjunct `AbcInequalityFields.Statement` is equivalent to its last two conjuncts. -/
theorem abcFields_statement_iff :
    AbcInequalityFields.Statement ↔
      AbcInequalityFields.Arithmetic.FixedDegree.SharpInequalityFixedDegree ∧
        AbcInequalityFields.Arithmetic.AllDegreesForm.BoundedDegree.InequalityFixedDegree := by
  constructor
  · exact fun ⟨_, h2, h3⟩ ↦ ⟨h2, h3⟩
  · exact fun ⟨h2, h3⟩ ↦ ⟨sharpAll_of_sharpFixed h2, h2, h3⟩

/-- `SlopeOneExplicit` in `AbcInequalityRelative` implies `InequalityFixedDegree` in
`AbcInequalityFields` since `1 ≤ |discr F|` gives `0 ≤ log |discr F| / [F : ℚ]`. -/
theorem inequalityFixed_of_slopeOne
    (h : AbcInequalityRelative.Arithmetic.ConstantSlope.SlopeOneExplicit) :
    AbcInequalityFields.Arithmetic.AllDegreesForm.BoundedDegree.InequalityFixedDegree := by
  intro t F _ _ x hx0 hx1
  have hsl := h t F x hx0 hx1
  have hdisc_pos : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have hne : (discr F) ≠ 0 := NumberField.discr_ne_zero F
    have h1 : (1 : ℤ) ≤ |discr F| := Int.one_le_abs hne
    exact_mod_cast h1
  have hlog_nonneg : 0 ≤ Real.log |(discr F : ℝ)| / (finrank ℚ F : ℝ) :=
    div_nonneg (Real.log_nonneg hdisc_pos) (Nat.cast_nonneg _)
  have hpow_le : (2 ^ (2 ^ 13 * (t + 2)) : ℕ) ≤
      AbcInequalityFields.AbcStatement.tower 2 (2 ^ 16 * (t + 2)) := by
    dsimp only [AbcInequalityFields.AbcStatement.tower]
    refine Nat.pow_le_pow_right (by omega) ?_
    have h13 : 2 ^ 13 * (t + 2) ≤ 2 ^ 16 * (t + 2) :=
      Nat.mul_le_mul_right _ (by norm_num)
    exact h13.trans (Nat.le_of_lt Nat.lt_two_pow_self)
  have hcoef : ((2 ^ (2 ^ 13 * (t + 2)) : ℕ) : ℝ) ≤
      (AbcInequalityFields.AbcStatement.tower 2 (2 ^ 16 * (t + 2)) : ℕ) := by
    exact_mod_cast hpow_le
  have hC_eq : ((2 ^ 2 ^ (2 ^ 16 * (t + 2)) : ℕ) : ℝ) =
      (AbcInequalityFields.AbcStatement.tower 2 (2 ^ 16 * (t + 2)) : ℕ) := by
    dsimp only [AbcInequalityFields.AbcStatement.tower]
  refine hsl.trans ?_
  dsimp only at hsl ⊢
  have hmul := mul_le_mul_of_nonneg_right hcoef hlog_nonneg
  rw [hC_eq, mul_add (AbcInequalityFields.AbcStatement.tower 2 (2 ^ 16 * (t + 2)) : ℝ), add_assoc]
  exact add_le_add le_rfl (add_le_add hmul le_rfl)

/-- Top-level cross-archive implication: `AbcInequalityRelative.Statement` unconditionally implies
all three conjuncts of `AbcInequalityFields.Statement`. -/
theorem abcFields_of_abcRelative (h : AbcInequalityRelative.Statement) :
    AbcInequalityFields.Statement :=
  abcFields_statement_iff.mpr ⟨sharpFixed_of_relative h.1, inequalityFixed_of_slopeOne h.2.2⟩

/-! ### Degree-One Equivalence (`SharpInequalityAt 1` ↔ `NaturalInequalityAt`) -/

/-- Any number field of degree `1` over `ℚ` is canonically ring-isomorphic to `ℚ`. -/
noncomputable def ratEquivOfFinrankOne (F : Type) [Field F] [NumberField F]
    (hd : finrank ℚ F = 1) : ℚ ≃+* F :=
  RingEquiv.ofBijective (algebraMap ℚ F)
    ⟨(algebraMap ℚ F).injective,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := Algebra.linearMap ℚ F) (by simp [hd])).mp (algebraMap ℚ F).injective⟩

/-- In a degree-1 number field `F`, `Int.castRingHom (𝓞 F) : ℤ →+* 𝓞 F` is a ring isomorphism. -/
noncomputable def intEquivRingOfIntegersOfFinrankOne (F : Type) [Field F] [NumberField F]
    (hd : finrank ℚ F = 1) : ℤ ≃+* 𝓞 F := by
  let e := ratEquivOfFinrankOne F hd
  refine RingEquiv.ofBijective (Int.castRingHom (𝓞 F)) ⟨Int.cast_injective, ?_⟩
  intro z
  have hz_int : IsIntegral ℤ (e.symm (z : F)) := by
    obtain ⟨P, hP_monic, hP_eval⟩ := RingOfIntegers.isIntegral z
    refine ⟨P, hP_monic, ?_⟩
    have hF := congrArg (algebraMap (𝓞 F) F) hP_eval
    rw [map_zero, Polynomial.hom_eval₂] at hF
    have hQ := congrArg e.symm.toRingHom hF
    rw [map_zero, Polynomial.hom_eval₂] at hQ
    convert hQ using 2
    · ext m
      simp
    · rfl
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hz_int
  refine ⟨m, RingOfIntegers.ext ?_⟩
  have he : e (m : ℚ) = (z : F) := by
    rw [show (m : ℚ) = algebraMap ℤ ℚ m from rfl, hm, e.apply_symm_apply]
  simpa [e, ratEquivOfFinrankOne] using he

/-- Universal rational height invariance: in any number field `F` of degree `1` over `ℚ`, the
absolute logarithmic height of `algebraMap ℚ F q` is `log (max |q.num| q.den)`. -/
lemma absoluteLogHeight_ratEquiv (F : Type) [Field F] [NumberField F]
    (hd : finrank ℚ F = 1) (q : ℚ) :
    AbcInequalityFields.AbcStatement.absoluteLogHeight (ratEquivOfFinrankOne F hd q) =
      Real.log (max q.num.natAbs q.den : ℕ) := by
  let e := ratEquivOfFinrankOne F hd
  unfold AbcInequalityFields.AbcStatement.absoluteLogHeight
  rw [hd, Nat.cast_one, div_one]
  have hden_ne : ((q.den : F)) ≠ 0 := by exact_mod_cast q.den_nz
  have hvec : ![e q, (1 : F)] = (q.den : F)⁻¹ • ![(q.num : F), (q.den : F)] := by
    ext i
    fin_cases i
    · simp only [Pi.smul_apply, smul_eq_mul]
      have hq : e q = (q.num : F) / (q.den : F) := by
        conv_lhs => rw [← q.num_div_den]
        simp [e, ratEquivOfFinrankOne]
      change e q = (q.den : F)⁻¹ * (q.num : F)
      rw [hq, div_eq_inv_mul]
    · simp [hden_ne]
  have hne : (![(q.num : F), (q.den : F)] : Fin 2 → F) ≠ 0 := by
    intro h0
    exact hden_ne (congrFun h0 1)
  rw [Height.logHeight₁_eq_logHeight, hvec,
    Height.logHeight_smul_eq_logHeight _ (inv_ne_zero hden_ne),
    Height.logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hne]
  have hfin_one : ∀ v : FinitePlace F, ⨆ i, v (![(q.num : F), (q.den : F)] i) = 1 := by
    intro v
    have hv : IsNonarchimedean (v ·) := FinitePlace.add_le v
    have H (n : ℤ) : v (n : F) ≤ 1 :=
      hv.apply_intCast_le_one (map_zero_le v 1) (map_one v) (map_neg_eq_map v)
    obtain ⟨a, b, hab⟩ := q.isCoprime_num_den
    have h1 : (1 : ℝ) ≤ max (v (q.num : F)) (v (q.den : F)) := by
      have hcast : ((a * q.num + b * (q.den : ℤ) : ℤ) : F) = 1 := by exact_mod_cast hab
      have hv1 : (1 : ℝ) = v ((a * q.num + b * (q.den : ℤ) : ℤ) : F) := by rw [hcast, map_one]
      rw [hv1]
      push_cast
      refine (hv (a * q.num) (b * q.den)).trans (max_le_max ?_ ?_)
      · dsimp only; rw [map_mul]; exact mul_le_of_le_one_left (apply_nonneg v _) (H a)
      · dsimp only; rw [map_mul]; exact mul_le_of_le_one_left (apply_nonneg v _) (H b)
    have hsup : (⨆ i, v (![(q.num : F), (q.den : F)] i)) =
        max (v (q.num : F)) (v (q.den : F)) := by
      refine le_antisymm (ciSup_le fun i ↦ ?_) (max_le ?_ ?_)
      · fin_cases i <;> simp
      · exact Finite.le_ciSup_of_le 0 (by simp)
      · exact Finite.le_ciSup_of_le 1 (by simp)
    rw [hsup]
    exact le_antisymm (max_le (H q.num) (by simpa using H (q.den : ℤ))) h1
  have hinf_eq : ∀ v : InfinitePlace F,
      ⨆ i, v (![(q.num : F), (q.den : F)] i) = (max q.num.natAbs q.den : ℕ) := by
    intro v
    have hv_int (n : ℤ) : v (n : F) = (n.natAbs : ℝ) := by
      rw [← InfinitePlace.norm_embedding_eq v (n : F), map_intCast, Complex.norm_intCast]
      rcases Int.natAbs_eq n with hn | hn
      · conv_lhs => rw [hn]
        rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
      · conv_lhs => rw [hn]
        rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
    have hsup : (⨆ i, v (![(q.num : F), (q.den : F)] i)) =
        max (v (q.num : F)) (v (q.den : F)) := by
      refine le_antisymm (ciSup_le fun i ↦ ?_) (max_le ?_ ?_)
      · fin_cases i <;> simp
      · exact Finite.le_ciSup_of_le 0 (by simp)
      · exact Finite.le_ciSup_of_le 1 (by simp)
    rw [hsup, hv_int q.num, show (q.den : F) = ((q.den : ℤ) : F) by simp, hv_int (q.den : ℤ),
      Int.natAbs_natCast]
    push_cast
    rfl
  rw [finprod_eq_one_of_forall_eq_one hfin_one, mul_one]
  simp_rw [hinf_eq, Finset.prod_pow_eq_pow_sum, ← NumberField.totalWeight_eq_sum_mult,
    NumberField.totalWeight_eq_finrank, hd, pow_one]

/-- Height-one primes of `𝓞 F` (when `finrank ℚ F = 1`) correspond bijectively to `Nat.Primes`. -/
noncomputable def heightOneEquivPrimesOfFinrankOne (F : Type) [Field F] [NumberField F]
    (hd : finrank ℚ F = 1) : IsDedekindDomain.HeightOneSpectrum (𝓞 F) ≃ Nat.Primes :=
  let φ := intEquivRingOfIntegersOfFinrankOne F hd
  { toFun := fun v ↦
      let I : Ideal ℤ := v.asIdeal.comap φ.toRingHom
      let p : ℕ := (Submodule.IsPrincipal.generator I).natAbs
      ⟨p, by
        have hne : v.asIdeal.comap φ.toRingHom ≠ ⊥ := by
          intro hbot
          apply v.ne_bot
          ext x
          obtain ⟨m, rfl⟩ := φ.surjective x
          simpa [Ideal.mem_comap] using Ideal.ext_iff.mp hbot m
        have hprime : (v.asIdeal.comap φ.toRingHom).IsPrime := v.isPrime.comap φ.toRingHom
        exact Int.prime_iff_natAbs_prime.mp
          (Submodule.IsPrincipal.prime_generator_of_isPrime _ hne)⟩
    invFun := fun p ↦
      { asIdeal := Ideal.span {(p.1 : 𝓞 F)}
        isPrime := by
          have hp_z : (Ideal.span {(p.1 : ℤ)}).IsPrime :=
            (Ideal.span_singleton_prime (by exact_mod_cast p.2.ne_zero)).mpr
              (Nat.prime_iff_prime_int.mp p.2)
          have heq : Ideal.span {(p.1 : 𝓞 F)} =
              (Ideal.span {(p.1 : ℤ)}).comap φ.symm.toRingHom := by
            ext x
            obtain ⟨m, rfl⟩ := φ.surjective x
            simp only [Ideal.mem_comap, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
              RingEquiv.symm_apply_apply, Ideal.mem_span_singleton]
            have hφp : (p.1 : 𝓞 F) = φ (p.1 : ℤ) := by
              simp [φ, intEquivRingOfIntegersOfFinrankOne]
            rw [hφp]
            exact ⟨fun ⟨k, hk⟩ ↦ ⟨φ.symm k, φ.injective (by
                rw [map_mul, φ.apply_symm_apply, hk])⟩,
              fun ⟨k, hk⟩ ↦ ⟨φ k, by rw [← map_mul, hk]⟩⟩
          rw [heq]
          exact hp_z.comap φ.symm.toRingHom
        ne_bot := by
          rw [ne_eq, Ideal.span_singleton_eq_bot]
          exact_mod_cast p.2.ne_zero }
    left_inv := fun v ↦ by
      ext x
      obtain ⟨m, rfl⟩ := φ.surjective x
      let t : ℤ := Submodule.IsPrincipal.generator (v.asIdeal.comap φ.toRingHom)
      let g : ℕ := t.natAbs
      change φ m ∈ Ideal.span {(g : 𝓞 F)} ↔ φ m ∈ v.asIdeal
      have hfg : (g : 𝓞 F) = φ (g : ℤ) := by simp [φ, intEquivRingOfIntegersOfFinrankOne]
      have hmem (a b : ℤ) : φ a ∈ Ideal.span {φ b} ↔ a ∈ Ideal.span {b} := by
        simp only [Ideal.mem_span_singleton]
        exact ⟨fun ⟨k, hk⟩ ↦ ⟨φ.symm k, φ.injective (by
            rw [map_mul, φ.apply_symm_apply, hk])⟩,
          fun ⟨k, hk⟩ ↦ ⟨φ k, by rw [← map_mul, hk]⟩⟩
      have hspan_abs : Ideal.span {(g : ℤ)} = Ideal.span {t} := by
        ext u
        simp only [Ideal.mem_span_singleton, g]
        rcases Int.natAbs_eq t with ht | ht
        · conv_rhs => rw [ht]
        · conv_rhs => rw [ht]
          exact neg_dvd.symm
      rw [hfg, hmem, hspan_abs]
      dsimp only [t]
      change m ∈ _ ∙ _ ↔ _
      rw [Submodule.IsPrincipal.span_singleton_generator]
      rfl
    right_inv := fun p ↦ by
      apply Subtype.ext
      change (Submodule.IsPrincipal.generator
        ((Ideal.span {(p.1 : 𝓞 F)}).comap φ.toRingHom)).natAbs = p.1
      have hcomap : (Ideal.span {(p.1 : 𝓞 F)}).comap φ.toRingHom = Ideal.span {(p.1 : ℤ)} := by
        ext m
        simp only [Ideal.mem_comap, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
          Ideal.mem_span_singleton]
        have hφp : (p.1 : 𝓞 F) = φ (p.1 : ℤ) := by
          simp [φ, intEquivRingOfIntegersOfFinrankOne]
        rw [hφp]
        exact ⟨fun ⟨k, hk⟩ ↦ ⟨φ.symm k, φ.injective (by
            rw [map_mul, φ.apply_symm_apply, hk])⟩,
          fun ⟨k, hk⟩ ↦ ⟨φ k, by rw [← map_mul, hk]⟩⟩
      rw [hcomap]
      exact Int.associated_iff_natAbs.mp
        (Submodule.IsPrincipal.associated_generator_span_self (p.1 : ℤ)) }

/-- Helper: reduced numerator and denominator of `(a : ℚ) / (b : ℚ)` for coprime `a : ℤ` and
`b : ℕ` (`0 < b`). -/
lemma rat_div_num_den_of_isCoprime {a : ℤ} {b : ℕ} (hb : 0 < b) (hcop : IsCoprime a (b : ℤ)) :
    ((a : ℚ) / (b : ℚ)).num = a ∧ ((a : ℚ) / (b : ℚ)).den = b := by
  let r : ℚ := (a : ℚ) / (b : ℚ)
  have hcross : r.num * (b : ℤ) = a * (r.den : ℤ) := by
    have h1 : (r.num : ℚ) / (r.den : ℚ) = (a : ℚ) / (b : ℚ) := r.num_div_den
    rw [div_eq_div_iff (by exact_mod_cast r.den_nz) (by exact_mod_cast hb.ne')] at h1
    exact_mod_cast h1
  have hdvd1 : (r.den : ℤ) ∣ (b : ℤ) :=
    r.isCoprime_num_den.symm.dvd_of_dvd_mul_left ⟨a, by linarith⟩
  have hdvd2 : (b : ℤ) ∣ (r.den : ℤ) :=
    hcop.symm.dvd_of_dvd_mul_left ⟨r.num, by linarith⟩
  have hden : r.den = b := Nat.dvd_antisymm (Int.ofNat_dvd.mp hdvd1) (Int.ofNat_dvd.mp hdvd2)
  have hnum : r.num = a := by
    rw [hden] at hcross
    exact mul_right_cancel₀ (by exact_mod_cast hb.ne') hcross
  exact ⟨hnum, hden⟩

/-- In a degree-1 number field `F`, the absolute norm of the prime ideal above `p` is `p`, and
the `v`-adic valuation of `ratEquiv q` differs from `1` iff `p ∣ q.num.natAbs ∨ p ∣ q.den`. -/
lemma heightOneOfFinrankOne_absNorm_and_val (F : Type) [Field F] [NumberField F]
    (hd : finrank ℚ F = 1) (p : Nat.Primes) (q : ℚ) (hq0 : q ≠ 0) :
    let v := (heightOneEquivPrimesOfFinrankOne F hd).symm p
    let e := ratEquivOfFinrankOne F hd
    Ideal.absNorm v.asIdeal = p.1 ∧
      (v.valuation F (e q) ≠ 1 ↔ p.1 ∣ q.num.natAbs ∨ p.1 ∣ q.den) := by
  let φ := intEquivRingOfIntegersOfFinrankOne F hd
  let v := (heightOneEquivPrimesOfFinrankOne F hd).symm p
  let e := ratEquivOfFinrankOne F hd
  have hv_ideal : v.asIdeal = Ideal.span {(p.1 : 𝓞 F)} := rfl
  have hnorm : Ideal.absNorm v.asIdeal = p.1 := by
    have hfin_int : finrank ℤ (𝓞 F) = 1 := by
      rw [NumberField.RingOfIntegers.rank, hd]
    rw [hv_ideal, Ideal.absNorm_span_singleton, Algebra.norm_natCast, hfin_int, pow_one,
      Int.natAbs_natCast]
  refine ⟨hnorm, ?_⟩
  have hint_lt_one (m : ℤ) : v.intValuation (m : 𝓞 F) < 1 ↔ (p.1 : ℤ) ∣ m := by
    rw [v.intValuation_lt_one_iff_mem, hv_ideal]
    simp only [Ideal.mem_span_singleton]
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨φ.symm k, φ.injective ?_⟩
      have hφm : φ m = (m : 𝓞 F) := rfl
      have hφp : φ (p.1 : ℤ) = (p.1 : 𝓞 F) := by simp [φ, intEquivRingOfIntegersOfFinrankOne]
      rw [map_mul, φ.apply_symm_apply, hφm, hφp, hk]
    · rintro ⟨k, hk⟩
      exact ⟨(k : 𝓞 F), by exact_mod_cast hk⟩
  have hval_int (m : ℤ) : v.valuation F (m : F) = v.intValuation (m : 𝓞 F) := by
    have h := v.valuation_of_algebraMap (K := F) (m : 𝓞 F)
    simpa using h
  have hnum_ne : q.num ≠ 0 := Rat.num_ne_zero.mpr hq0
  have heq_div : e q = (q.num : F) / ((q.den : ℤ) : F) := by
    conv_lhs => rw [← q.num_div_den]
    simp [e, ratEquivOfFinrankOne]
  rw [heq_div, map_div₀, hval_int q.num, hval_int (q.den : ℤ)]
  have hle_num : v.intValuation (q.num : 𝓞 F) ≤ 1 := v.intValuation_le_one _
  have hle_den : v.intValuation ((q.den : ℤ) : 𝓞 F) ≤ 1 := v.intValuation_le_one _
  have hpos_den : v.intValuation ((q.den : ℤ) : 𝓞 F) ≠ 0 :=
    v.intValuation_ne_zero' ⟨((q.den : ℤ) : 𝓞 F),
      mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast q.den_nz)⟩
  have hnot_both : ¬ ((p.1 : ℤ) ∣ q.num ∧ (p.1 : ℤ) ∣ (q.den : ℤ)) := by
    rintro ⟨h1, h2⟩
    have hu : IsUnit (p.1 : ℤ) := q.isCoprime_num_den.isUnit_of_dvd' h1 h2
    exact (Nat.prime_iff_prime_int.mp p.2).not_isUnit hu
  have hdvd_num_iff : (p.1 : ℤ) ∣ q.num ↔ p.1 ∣ q.num.natAbs := Int.ofNat_dvd_left
  have hdvd_den_iff : (p.1 : ℤ) ∣ (q.den : ℤ) ↔ p.1 ∣ q.den := Int.ofNat_dvd
  constructor
  · intro hne1
    by_contra! hneither
    have hn1 : ¬ (p.1 : ℤ) ∣ q.num := fun h ↦ hneither.1 (hdvd_num_iff.mp h)
    have hd1 : ¬ (p.1 : ℤ) ∣ (q.den : ℤ) := fun h ↦ hneither.2 (hdvd_den_iff.mp h)
    have hv_num : v.intValuation (q.num : 𝓞 F) = 1 :=
      le_antisymm hle_num (not_lt.mp ((hint_lt_one q.num).not.mpr hn1))
    have hv_den : v.intValuation ((q.den : ℤ) : 𝓞 F) = 1 :=
      le_antisymm hle_den (not_lt.mp ((hint_lt_one (q.den : ℤ)).not.mpr hd1))
    exact hne1 (by rw [hv_num, hv_den, div_one])
  · intro hdvd hdiv1
    have heq_v : v.intValuation (q.num : 𝓞 F) = v.intValuation ((q.den : ℤ) : 𝓞 F) :=
      (div_eq_one_iff_eq hpos_den).mp hdiv1
    rcases hdvd with h1 | h2
    · have h1' : (p.1 : ℤ) ∣ q.num := hdvd_num_iff.mpr h1
      have hlt : v.intValuation ((q.den : ℤ) : 𝓞 F) < 1 :=
        heq_v ▸ (hint_lt_one q.num).mpr h1'
      exact hnot_both ⟨h1', (hint_lt_one (q.den : ℤ)).mp hlt⟩
    · have h2' : (p.1 : ℤ) ∣ (q.den : ℤ) := hdvd_den_iff.mpr h2
      have hlt : v.intValuation (q.num : 𝓞 F) < 1 :=
        heq_v.symm ▸ (hint_lt_one (q.den : ℤ)).mpr h2'
      exact hnot_both ⟨(hint_lt_one q.num).mp hlt, h2'⟩

/-- In a degree-1 number field `F`, `logarithmicRadical (ratEquiv q)` equals
`log (naturalRadical (|q.num| * |q.num - q.den| * q.den))` for all `q ∈ ℚ \ {0, 1}`. -/
lemma logarithmicRadical_ratEquiv (F : Type) [Field F] [NumberField F]
    (hd : finrank ℚ F = 1) (q : ℚ) (hq0 : q ≠ 0) (hq1 : q ≠ 1) :
    AbcInequalityFields.AbcStatement.logarithmicRadical (ratEquivOfFinrankOne F hd q) =
      Real.log (AbcInequalityRationals.AbcStatement.naturalRadical
        (q.num.natAbs * (q.num - q.den).natAbs * q.den)) := by
  let e := ratEquivOfFinrankOne F hd
  let eqv := heightOneEquivPrimesOfFinrankOne F hd
  unfold AbcInequalityFields.AbcStatement.logarithmicRadical
  rw [hd, Nat.cast_one, div_one]
  have hqm1_ne : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
  have hcop_sub : IsCoprime (q.num - q.den) (q.den : ℤ) := by
    obtain ⟨a, b, hab⟩ := q.isCoprime_num_den
    exact ⟨a, a + b, by linear_combination hab⟩
  have hdiv_sub : q - 1 = ((q.num - q.den : ℤ) : ℚ) / (q.den : ℚ) := by
    have hd_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    conv_lhs => rw [← q.num_div_den]
    rw [Int.cast_sub, Int.cast_natCast, sub_div, div_self hd_ne]
  have hqm1_num : (q - 1).num = q.num - q.den :=
    hdiv_sub ▸ (rat_div_num_den_of_isCoprime q.den_pos hcop_sub).1
  have hqm1_den : (q - 1).den = q.den :=
    hdiv_sub ▸ (rat_div_num_den_of_isCoprime q.den_pos hcop_sub).2
  let m : ℕ := q.num.natAbs * (q.num - q.den).natAbs * q.den
  have hm_ne : m ≠ 0 := by
    have h1 : q.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq0)
    have h2 : (q.num - q.den).natAbs ≠ 0 :=
      Int.natAbs_ne_zero.mpr (hqm1_num ▸ Rat.num_ne_zero.mpr hqm1_ne)
    exact mul_ne_zero (mul_ne_zero h1 h2) q.den_nz
  rw [← finsum_comp_equiv eqv.symm]
  have hterm (p : Nat.Primes) :
      (∑ᶠ (_ : (eqv.symm p).valuation F (e q) ≠ 1 ∨ (eqv.symm p).valuation F (e q - 1) ≠ 1),
        Real.log (Ideal.absNorm (eqv.symm p).asIdeal)) =
        if p.1 ∈ m.primeFactors then Real.log p.1 else 0 := by
    obtain ⟨hn_eq, hv_q⟩ := heightOneOfFinrankOne_absNorm_and_val F hd p q hq0
    obtain ⟨_, hv_qm1⟩ := heightOneOfFinrankOne_absNorm_and_val F hd p (q - 1) hqm1_ne
    have he_sub : e q - 1 = e (q - 1) := by simp [map_sub]
    have hcond : ((eqv.symm p).valuation F (e q) ≠ 1 ∨
        (eqv.symm p).valuation F (e q - 1) ≠ 1) ↔ p.1 ∈ m.primeFactors := by
      rw [he_sub, hv_q, hv_qm1, hqm1_num, hqm1_den, Nat.mem_primeFactors]
      simp only [p.2, hm_ne, true_and, ne_eq, not_false_eq_true, and_true,
        p.2.dvd_mul, m]
      tauto
    by_cases hp : p.1 ∈ m.primeFactors
    · have hP : (eqv.symm p).valuation F (e q) ≠ 1 ∨
          (eqv.symm p).valuation F (e q - 1) ≠ 1 := hcond.mpr hp
      simp only [hp, ↓reduceIte]
      rw [finsum_eq_single _ hP, hn_eq]
      intro h' hne; exact (hne (Subsingleton.elim _ _)).elim
    · have hP : ¬ ((eqv.symm p).valuation F (e q) ≠ 1 ∨
          (eqv.symm p).valuation F (e q - 1) ≠ 1) := fun h ↦ hp (hcond.mp h)
      have : IsEmpty ((eqv.symm p).valuation F (e q) ≠ 1 ∨
          (eqv.symm p).valuation F (e q - 1) ≠ 1) := ⟨hP⟩
      simp only [hp, ↓reduceIte]
      rw [finsum_of_isEmpty]
  rw [finsum_congr hterm]
  let emb : {x // x ∈ m.primeFactors} ↪ Nat.Primes :=
    ⟨fun p ↦ (⟨p.1, Nat.prime_of_mem_primeFactors p.2⟩ : Nat.Primes),
      fun a b h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  let S : Finset Nat.Primes := m.primeFactors.attach.map emb
  rw [finsum_eq_sum_of_support_subset (s := S)]
  · have hsum_eq : (∑ p ∈ S, if p.1 ∈ m.primeFactors then Real.log p.1 else 0) =
        ∑ p ∈ m.primeFactors, Real.log p := by
      rw [Finset.sum_map, ← Finset.sum_attach m.primeFactors]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      change (if x.1 ∈ m.primeFactors then Real.log x.1 else 0) = Real.log x.1
      simp only [x.2, ↓reduceIte]
    rw [hsum_eq, AbcInequalityRationals.AbcStatement.naturalRadical, Nat.cast_prod,
      Real.log_prod (fun n hn ↦ Nat.cast_ne_zero.mpr (Nat.pos_of_mem_primeFactors hn).ne')]
  · intro p hp
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hp
    rw [Finset.mem_coe]
    simp only [S, emb, Finset.mem_map, Finset.mem_attach, true_and]
    exact ⟨⟨p.1, hp.1⟩, Subtype.ext rfl⟩

/-- Exact zero-loss equivalence between the degree-1 number-field `abc` inequality
(`SharpInequalityAt 1 ε C`) and the rational/natural `abc` inequality
(`NaturalInequalityAt ε (Real.exp C)`). -/
theorem sharpInequalityAt_one_iff (ε C : ℝ) :
    AbcInequalityFields.AbcStatement.SharpInequalityAt 1 ε C ↔
      AbcInequalityRationals.AbcStatement.NaturalInequalityAt ε (Real.exp C) := by
  constructor
  · intro h a b c ha hb hab hs
    have hc_pos_nat : 0 < c := by omega
    have h0 : ((a : ℚ) / c) ≠ 0 :=
      div_ne_zero (Nat.cast_ne_zero.mpr ha.ne') (Nat.cast_ne_zero.mpr hc_pos_nat.ne')
    have h1 : ((a : ℚ) / c) ≠ 1 := by
      intro heq
      have hac : (a : ℚ) = c :=
        (div_eq_one_iff_eq (Nat.cast_ne_zero.mpr hc_pos_nat.ne')).mp heq
      have : a = c := by exact_mod_cast hac
      omega
    have hcop_ac : IsCoprime (a : ℤ) (c : ℤ) := by
      have hnc : a.Coprime c := by
        rw [← hs, add_comm]
        exact Nat.coprime_add_self_right.mpr hab
      exact hnc.isCoprime
    let q : ℚ := (a : ℚ) / c
    have hq_num : q.num = a :=
      (rat_div_num_den_of_isCoprime hc_pos_nat hcop_ac).1
    have hq_den : q.den = c :=
      (rat_div_num_den_of_isCoprime hc_pos_nat hcop_ac).2
    have hq0 : q ≠ 0 := h0
    have hq1 : q ≠ 1 := h1
    have hF := h ℚ (Module.finrank_self ℚ) (ratEquivOfFinrankOne ℚ (Module.finrank_self ℚ) q)
      (fun hz ↦ hq0 ((ratEquivOfFinrankOne ℚ (Module.finrank_self ℚ)).injective
        (hz.trans (map_zero _).symm)))
      (fun ho ↦ hq1 ((ratEquivOfFinrankOne ℚ (Module.finrank_self ℚ)).injective
        (ho.trans (map_one _).symm)))
    rw [absoluteLogHeight_ratEquiv, logarithmicRadical_ratEquiv _ _ _ hq0 hq1, hq_num, hq_den] at hF
    have hdiscr : (discr ℚ : ℝ) = 1 := by exact_mod_cast NumberField.discr_rat
    rw [hdiscr, abs_one, Real.log_one, zero_div, add_zero] at hF
    have hmax : max (a : ℤ).natAbs c = c := by
      rw [Int.natAbs_natCast]; exact max_eq_right (by omega)
    have hsub : ((a : ℤ) - c).natAbs = b := by omega
    rw [hmax, Int.natAbs_natCast, hsub] at hF
    have hrad_pos : (0 : ℝ) < AbcInequalityRationals.AbcStatement.naturalRadical (a * b * c) := by
      rw [AbcInequalityRationals.AbcStatement.naturalRadical]
      exact_mod_cast Finset.prod_pos fun p hp ↦ Nat.pos_of_mem_primeFactors hp
    have hc_pos : (0 : ℝ) < c := by exact_mod_cast hc_pos_nat
    have hexp := Real.exp_le_exp.mpr hF
    rw [Real.exp_log hc_pos, Real.exp_add, mul_comm _ (Real.exp C),
      mul_comm (1 + ε), Real.exp_mul, Real.exp_log hrad_pos] at hexp
    exact hexp
  · intro h F _ _ hd x hx0 hx1
    let e := ratEquivOfFinrankOne F hd
    let q : ℚ := e.symm x
    have hxeq : x = e q := (e.apply_symm_apply x).symm
    have hq0 : q ≠ 0 := fun h0 ↦ hx0 (by rw [hxeq, h0, map_zero])
    have hq1 : q ≠ 1 := fun h1 ↦ hx1 (by rw [hxeq, h1, map_one])
    have hdiscr : discr F = 1 := by
      rw [← NumberField.discr_eq_discr_of_ringEquiv ℚ e, NumberField.discr_rat]
    rw [hxeq, absoluteLogHeight_ratEquiv, logarithmicRadical_ratEquiv _ _ _ hq0 hq1,
      hdiscr, Int.cast_one, abs_one, Real.log_one, zero_div, add_zero]
    let u : ℤ := q.num
    let w : ℕ := q.den
    have hw_pos : 0 < w := q.den_pos
    have hu_ne : u ≠ 0 := Rat.num_ne_zero.mpr hq0
    have huw_ne : u ≠ (w : ℤ) := fun he ↦ hq1 (by
      rw [← q.num_div_den, show q.num = u from rfl, show q.den = w from rfl, he]
      exact div_self (by exact_mod_cast hw_pos.ne'))
    have hcop_uw : IsCoprime u (w : ℤ) := q.isCoprime_num_den
    -- Reduce all three sign regimes (`0 < u < w`, `u > w`, `u < 0`) to a positive coprime triple
    obtain ⟨a, b, c, ha, hb, hab, hs, hmax_le, hprod_eq⟩ :
        ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ a.Coprime b ∧ a + b = c ∧
          max u.natAbs w ≤ c ∧ a * b * c = u.natAbs * (u - w).natAbs * w := by
      rcases lt_trichotomy u 0 with hu_neg | hu0 | hu_pos
      · refine ⟨u.natAbs, w, u.natAbs + w, Int.natAbs_pos.mpr hu_ne, hw_pos, ?_, rfl,
          max_le (by omega) (by omega), ?_⟩
        · exact Nat.coprime_iff_gcd_eq_one.mpr (by
            have := Int.isCoprime_iff_gcd_eq_one.mp hcop_uw
            simpa [Int.gcd] using this)
        · have hsub : (u - w).natAbs = u.natAbs + w := by omega
          rw [hsub]; ring
      · exact (hu_ne hu0).elim
      · rcases lt_trichotomy u (w : ℤ) with hu_lt | h_eq | hu_gt
        · refine ⟨u.natAbs, (w - u.natAbs), w, Int.natAbs_pos.mpr hu_ne, by omega, ?_, by omega,
            max_le (by omega) le_rfl, ?_⟩
          · have hcw : u.natAbs.Coprime w := Nat.coprime_iff_gcd_eq_one.mpr (by
              have := Int.isCoprime_iff_gcd_eq_one.mp hcop_uw
              simpa [Int.gcd] using this)
            exact Nat.coprime_add_self_right.mp (by rwa [Nat.sub_add_cancel (by omega)])
          · have hsub : (u - w).natAbs = w - u.natAbs := by omega
            rw [hsub]
        · exact (huw_ne h_eq).elim
        · refine ⟨w, u.natAbs - w, u.natAbs, hw_pos, by omega, ?_, by omega,
            max_le le_rfl (by omega), ?_⟩
          · have hcw : w.Coprime u.natAbs := (Nat.coprime_iff_gcd_eq_one.mpr (by
              have := Int.isCoprime_iff_gcd_eq_one.mp hcop_uw
              simpa [Int.gcd] using this)).symm
            exact Nat.coprime_add_self_right.mp (by rwa [Nat.sub_add_cancel (by omega)])
          · have hsub : (u - w).natAbs = u.natAbs - w := by omega
            rw [hsub]; ring
    have hnat := h a b c ha hb hab hs
    have hrad_pos : (0 : ℝ) < AbcInequalityRationals.AbcStatement.naturalRadical (a * b * c) := by
      rw [AbcInequalityRationals.AbcStatement.naturalRadical]
      exact_mod_cast Finset.prod_pos fun p hp ↦ Nat.pos_of_mem_primeFactors hp
    have hmax_pos : 0 < max u.natAbs w := lt_of_lt_of_le hw_pos (le_max_right _ _)
    have hle_c : ((max u.natAbs w : ℕ) : ℝ) ≤ (c : ℝ) := by exact_mod_cast hmax_le
    have hbound := hle_c.trans hnat
    have hlog := Real.log_le_log (by exact_mod_cast hmax_pos) hbound
    rw [Real.log_mul (Real.exp_ne_zero C) (Real.rpow_pos_of_pos hrad_pos _).ne',
      Real.log_exp, Real.log_rpow hrad_pos, add_comm C, hprod_eq] at hlog
    exact hlog

/-- `AbcInequalityRationals.Statement` implies the `d = 1` slice of
`AbcInequalityFields.Arithmetic.FixedDegree.SharpInequalityFixedDegree`. -/
theorem sharpAt_one_of_abcRationals (h : AbcInequalityRationals.Statement) (n : ℕ) :
    AbcInequalityFields.AbcStatement.SharpInequalityAt 1 (1 / (n + 1))
      (2 ^ 2 ^ ((1 + 3).factorial ^ 160 * (n + 2) ^ 2) : ℕ) := by
  rw [sharpInequalityAt_one_iff]
  intro a b c ha hb hab hs
  refine (h n a b c ha hb hab hs).trans ?_
  have hrad_nonneg : 0 ≤
      (AbcInequalityRationals.AbcStatement.naturalRadical (a * b * c) : ℝ) ^
        (1 + (1 : ℝ) / (n + 1)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  refine mul_le_mul_of_nonneg_right ?_ hrad_nonneg
  have hexp_le : ∀ m : ℕ, ((2 ^ m : ℕ) : ℝ) ≤ Real.exp m := by
    intro m
    calc
      ((2 ^ m : ℕ) : ℝ) = ((2 : ℝ) ^ m) := by norm_cast
      _ ≤ (Real.exp 1) ^ m := by
        gcongr
        have := Real.add_one_le_exp (1 : ℝ)
        linarith
      _ = Real.exp m := by rw [← Real.exp_nat_mul, mul_one]
  have h24_gen (d : ℕ) : 12 * n + 90 ≤ (d + 3).factorial ^ 160 * (n + 2) ^ 2 := by
    have h6 : 6 ≤ (d + 3).factorial := by
      have hpos : 1 ≤ (d + 1) * d.factorial := Nat.mul_pos (by omega) (Nat.factorial_pos d)
      simp only [Nat.factorial_succ]
      exact le_trans (show 6 ≤ 3 * (2 * 1) by omega)
        (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) hpos))
    have h100 : 100 ≤ (d + 3).factorial ^ 160 :=
      le_trans (show 100 ≤ 6 ^ 3 by norm_num)
        (le_trans (Nat.pow_le_pow_left h6 3) (Nat.pow_le_pow_right (by omega) (by omega)))
    have hquad : 12 * n + 90 ≤ 100 * (n + 2) ^ 2 := by ring_nf; omega
    exact le_trans hquad (Nat.mul_le_mul_right ((n + 2) ^ 2) h100)
  have htower : 2 ^ 2 ^ (12 * n + 90) ≤ 2 ^ 2 ^ ((1 + 3).factorial ^ 160 * (n + 2) ^ 2) :=
    Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) (h24_gen 1))
  dsimp only [AbcInequalityRationals.AbcStatement.tower]
  refine (hexp_le (2 ^ 2 ^ (12 * n + 90))).trans (Real.exp_le_exp.mpr ?_)
  exact_mod_cast htower

/-- Direct equivalence between the degree-1 number-field `abc` inequality and our global three-site
Wronskian jet approximation criterion (`ArithmeticJets.RationalAbc.Fits`). -/
theorem sharpInequalityAt_one_iff_fits (ε C : ℝ) :
    AbcInequalityFields.AbcStatement.SharpInequalityAt 1 ε C ↔
      ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
        ArithmeticJets.RationalAbc.Fits a c
          (Real.exp C * a * b * (ArithmeticJets.RationalAbc.naturalRadical (a * b * c) : ℝ) ^ ε /
            (2 * c)) :=
  (sharpInequalityAt_one_iff ε C).trans (ArithmeticJets.RationalAbc.naturalInequalityAt_iff ε _)

/-! ### Quantitative `EffectiveRidout` to `EffectiveRoth` Bridge -/

/-- Parameterized quantitative Roth predicate matching `EffectiveRoth.Statement` at
`rothExplicitThreshold`. -/
def RothWith (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (f : Polynomial ℤ), 2 ≤ f.natDegree →
    Irreducible (f.map (Int.castRingHom ℚ)) → ∀ α : ℝ, Polynomial.aeval α f = 0 →
      ∀ x y : ℤ, 0 < y →
        (C f.natDegree n : ℝ) *
          (1 + Real.log (∑ i ∈ f.support, |(f.coeff i : ℝ)|)) ≤ Real.log y →
          (y : ℝ) ^ (-2 - 1 / ((n : ℝ) + 1)) < |α - x / y|

/-- `EffectiveRoth.Statement` is definitionally `RothWith rothExplicitThreshold`. -/
theorem effectiveRoth_statement_iff :
    EffectiveRoth.Statement ↔
      RothWith EffectiveRoth.ExplicitBounds.RothTheorem.rothExplicitThreshold :=
  Iff.rfl

/-- Threshold inflation factor accounting for Liouville's algebraic bound when `y / gcd(x, y)`
falls below the Ridout threshold (including `x = 0`). -/
def rothFromRidoutThreshold (C : ℕ → ℕ → ℕ) (d n : ℕ) : ℕ := (d + 1) * (C d n + 3)

/-- Cauchy root bound: any real root `α` of a nonzero integer polynomial `f` satisfies
`|α| ≤ 1 + coefficientNorm f`. -/
lemma abs_root_le_one_add_coefficientNorm {f : Polynomial ℤ} (hf : f ≠ 0) {α : ℝ}
    (hα : Polynomial.aeval α f = 0) :
    |α| ≤ 1 + EffectiveRidout.Arithmetic.Roth.coefficientNorm f := by
  have hnorm_nonneg : 0 ≤ EffectiveRidout.Arithmetic.Roth.coefficientNorm f :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  by_cases h1 : |α| ≤ 1
  · linarith
  · push Not at h1
    let d := f.natDegree
    have hd_mem : d ∈ f.support :=
      Polynomial.mem_support_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hf)
    have hlead_ge : (1 : ℝ) ≤ |(f.coeff d : ℝ)| := by
      have hne : f.coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf
      exact_mod_cast Int.one_le_abs hne
    have heval : ∑ i ∈ f.support, (f.coeff i : ℝ) * α ^ i = 0 := by
      simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def] using hα
    have hiso : (f.coeff d : ℝ) * α ^ d = - ∑ i ∈ f.support.erase d, (f.coeff i : ℝ) * α ^ i :=
      eq_neg_of_add_eq_zero_left
        ((Finset.add_sum_erase f.support (fun i ↦ (f.coeff i : ℝ) * α ^ i) hd_mem).trans heval)
    rcases Nat.eq_zero_or_pos d with hd0 | hd_pos
    · have herase : f.support.erase d = ∅ := by
        ext i
        simp only [Finset.mem_erase, Polynomial.mem_support_iff, Finset.notMem_empty, iff_false,
          not_and]
        intro hne hci
        have hi_le : i ≤ d := Polynomial.le_natDegree_of_ne_zero hci
        omega
      rw [herase, Finset.sum_empty, neg_zero, hd0, pow_zero, mul_one] at hiso
      rw [hd0, hiso, abs_zero] at hlead_ge
      linarith
    · have habs := congrArg abs hiso
      rw [abs_mul, abs_pow, abs_neg] at habs
      have hsum_le : |∑ i ∈ f.support.erase d, (f.coeff i : ℝ) * α ^ i| ≤
          |α| ^ (d - 1) * EffectiveRidout.Arithmetic.Roth.coefficientNorm f := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc
          ∑ i ∈ f.support.erase d, |(f.coeff i : ℝ) * α ^ i|
            ≤ ∑ i ∈ f.support.erase d, |(f.coeff i : ℝ)| * |α| ^ (d - 1) := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              rw [abs_mul, abs_pow]
              have hi_lt : i < d := lt_of_le_of_ne
                (Polynomial.le_natDegree_of_mem_supp _ (Finset.mem_of_mem_erase hi))
                (Finset.ne_of_mem_erase hi)
              exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1.le (by omega)) (abs_nonneg _)
          _ ≤ (∑ i ∈ f.support, |(f.coeff i : ℝ)|) * |α| ^ (d - 1) := by
              rw [← Finset.sum_mul]
              exact mul_le_mul_of_nonneg_right
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
                  fun _ _ _ ↦ abs_nonneg _) (by positivity)
          _ = |α| ^ (d - 1) * EffectiveRidout.Arithmetic.Roth.coefficientNorm f := by
              rw [mul_comm]; rfl
      have hpow_split : |α| ^ d = |α| ^ (d - 1) * |α| := by
        rw [← pow_succ, Nat.sub_add_cancel hd_pos]
      have hmul : |α| ^ (d - 1) * |α| ≤
          |α| ^ (d - 1) * EffectiveRidout.Arithmetic.Roth.coefficientNorm f := by
        calc
          |α| ^ (d - 1) * |α| = 1 * (|α| ^ (d - 1) * |α|) := (one_mul _).symm
          _ ≤ |(f.coeff d : ℝ)| * |α| ^ d := by rw [hpow_split]; gcongr
          _ ≤ |α| ^ (d - 1) * EffectiveRidout.Arithmetic.Roth.coefficientNorm f :=
            habs ▸ hsum_le
      have hle_norm : |α| ≤ EffectiveRidout.Arithmetic.Roth.coefficientNorm f :=
        le_of_mul_le_mul_left hmul (pow_pos (by linarith) _)
      linarith

/-- Algebraic (calculus-free) Liouville inequality: for any irreducible `f ∈ ℤ[X]` over `ℚ` of
degree `d ≥ 2` with real root `α`, and any `x', y' ∈ ℤ` with `0 < y'`, either `1 ≤ |α - x'/y'|` or
`1 ≤ d * (2 + ‖f‖₁)^d * (y')^d * |α - x'/y'|`. -/
lemma liouville_algebraic_bound {f : Polynomial ℤ} (hd : 2 ≤ f.natDegree)
    (hirr : Irreducible (f.map (Int.castRingHom ℚ))) {α : ℝ} (hα : Polynomial.aeval α f = 0)
    (x' y' : ℤ) (hy' : 0 < y') :
    1 ≤ |α - (x' : ℝ) / y'| ∨
      1 ≤ (f.natDegree : ℝ) *
        (2 + EffectiveRidout.Arithmetic.Roth.coefficientNorm f) ^ f.natDegree *
        (y' : ℝ) ^ f.natDegree * |α - (x' : ℝ) / y'| := by
  by_cases hfar : 1 ≤ |α - (x' : ℝ) / y'|
  · exact Or.inl hfar
  · push Not at hfar
    refine Or.inr ?_
    let d := f.natDegree
    let q : ℚ := (x' : ℚ) / y'
    have hf_ne : f ≠ 0 := fun h0 ↦ by simp [h0] at hd
    -- `f(q) ≠ 0` because `f` is irreducible of degree `≥ 2` over `ℚ`
    have hfq_ne : Polynomial.eval q (f.map (Int.castRingHom ℚ)) ≠ 0 := by
      intro hroot
      obtain ⟨g, hg⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
      rcases hirr.isUnit_or_isUnit hg with hu | hu
      · exact Polynomial.not_isUnit_X_sub_C q hu
      · have hdeg := congrArg Polynomial.natDegree hg
        rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero q)
          (fun h0 ↦ by simp [h0] at hu), Polynomial.natDegree_X_sub_C,
          Polynomial.natDegree_eq_zero_of_isUnit hu, add_zero,
          f.natDegree_map_eq_of_injective Int.cast_injective] at hdeg
        have : d = 1 := hdeg
        omega
    -- Clearing denominator `(y')^d` produces a nonzero integer
    let N_int : ℤ := ∑ i ∈ f.support, f.coeff i * x' ^ i * y' ^ (d - i)
    have hN_cast : (N_int : ℚ) = (y' : ℚ) ^ d * Polynomial.eval q (f.map (Int.castRingHom ℚ)) := by
      rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def, Finset.mul_sum]
      unfold N_int
      push_cast
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_le : i ≤ d := Polynomial.le_natDegree_of_mem_supp _ hi
      have hy_ne : (y' : ℚ) ≠ 0 := by exact_mod_cast hy'.ne'
      have hpow : (y' : ℚ) ^ d = (y' : ℚ) ^ i * (y' : ℚ) ^ (d - i) := by
        rw [← pow_add, Nat.add_sub_of_le hi_le]
      simp only [q, div_pow, hpow, eq_intCast]
      field_simp [hy_ne]
    have hN_ne : N_int ≠ 0 := fun h0 ↦ by
      have : (y' : ℚ) ^ d * Polynomial.eval q (f.map (Int.castRingHom ℚ)) = 0 := by
        rw [← hN_cast, h0, Int.cast_zero]
      exact (mul_eq_zero.mp this).elim
        (pow_ne_zero d (by exact_mod_cast hy'.ne')) hfq_ne
    have hN_ge_one : (1 : ℝ) ≤ |(N_int : ℝ)| := by
      exact_mod_cast Int.one_le_abs hN_ne
    have hN_real : (N_int : ℝ) = (y' : ℝ) ^ d * Polynomial.aeval ((x' : ℝ) / y') f := by
      have hq_real := congrArg (Rat.cast : ℚ → ℝ) hN_cast
      rw [Rat.cast_intCast, Rat.cast_mul, Rat.cast_pow, Rat.cast_intCast] at hq_real
      rw [hq_real]
      congr 1
      rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def,
        Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def, Rat.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [q]
    -- Bound `|f(x'/y')| = |f(α) - f(x'/y')|` via `geom_sum₂_mul`
    let B : ℝ := 2 + EffectiveRidout.Arithmetic.Roth.coefficientNorm f
    have hB_pos : 0 < B := by
      have : 0 ≤ EffectiveRidout.Arithmetic.Roth.coefficientNorm f :=
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      linarith
    have hα_le1 : |α| ≤ 1 + EffectiveRidout.Arithmetic.Roth.coefficientNorm f :=
      abs_root_le_one_add_coefficientNorm hf_ne hα
    have hα_le : |α| ≤ B := by unfold B; linarith
    have hq_le : |(x' : ℝ) / y'| ≤ B := by
      have : |(x' : ℝ) / y'| ≤ |α| + |α - (x' : ℝ) / y'| := by
        calc |(x' : ℝ) / y'| = |α - (α - (x' : ℝ) / y')| := by ring_nf
        _ ≤ |α| + |α - (x' : ℝ) / y'| := abs_sub _ _
      unfold B; linarith
    have hdiff : - Polynomial.aeval ((x' : ℝ) / y') f =
        (α - (x' : ℝ) / y') * ∑ i ∈ f.support, (f.coeff i : ℝ) *
          ∑ j ∈ Finset.range i, α ^ j * ((x' : ℝ) / y') ^ (i - 1 - j) := by
      have ha0 : Polynomial.aeval α f - Polynomial.aeval ((x' : ℝ) / y') f =
          - Polynomial.aeval ((x' : ℝ) / y') f := by rw [hα, zero_sub]
      rw [← ha0, Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_eq_sum,
        Polynomial.sum_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def,
        ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hgeom := (geom_sum₂_mul α ((x' : ℝ) / y') i).symm
      simp only [eq_intCast]
      calc
        (f.coeff i : ℝ) * α ^ i - (f.coeff i : ℝ) * ((x' : ℝ) / y') ^ i
          = (f.coeff i : ℝ) * (α ^ i - ((x' : ℝ) / y') ^ i) := by ring
        _ = (α - (x' : ℝ) / y') * ((f.coeff i : ℝ) *
            ∑ j ∈ Finset.range i, α ^ j * ((x' : ℝ) / y') ^ (i - 1 - j)) := by
          rw [hgeom]; ring
    have hf_le : |Polynomial.aeval ((x' : ℝ) / y') f| ≤
        |α - (x' : ℝ) / y'| * ((d : ℝ) * B ^ d) := by
      rw [← abs_neg (Polynomial.aeval ((x' : ℝ) / y') f), hdiff, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have h1B : 1 ≤ B := by
        have : 0 ≤ EffectiveRidout.Arithmetic.Roth.coefficientNorm f :=
          Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        linarith
      calc
        |∑ i ∈ f.support, (f.coeff i : ℝ) *
            ∑ j ∈ Finset.range i, α ^ j * ((x' : ℝ) / y') ^ (i - 1 - j)|
          ≤ ∑ i ∈ f.support, |(f.coeff i : ℝ) *
              ∑ j ∈ Finset.range i, α ^ j * ((x' : ℝ) / y') ^ (i - 1 - j)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ f.support, |(f.coeff i : ℝ)| * ((d : ℝ) * B ^ (d - 1)) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            rw [abs_mul]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have hi_le : i ≤ d := Polynomial.le_natDegree_of_mem_supp _ hi
            calc
              |∑ j ∈ Finset.range i, α ^ j * ((x' : ℝ) / y') ^ (i - 1 - j)|
                ≤ ∑ j ∈ Finset.range i, |α ^ j * ((x' : ℝ) / y') ^ (i - 1 - j)| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _j ∈ Finset.range i, B ^ (d - 1) := by
                  refine Finset.sum_le_sum fun j hj ↦ ?_
                  rw [Finset.mem_range] at hj
                  rw [abs_mul, abs_pow, abs_pow]
                  calc
                    |α| ^ j * |(x' : ℝ) / y'| ^ (i - 1 - j)
                      ≤ B ^ j * B ^ (i - 1 - j) :=
                        mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hα_le _)
                          (pow_le_pow_left₀ (abs_nonneg _) hq_le _) (by positivity) (by positivity)
                    _ = B ^ (i - 1) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
                    _ ≤ B ^ (d - 1) := pow_le_pow_right₀ h1B (by omega)
              _ = (i : ℝ) * B ^ (d - 1) := by simp
              _ ≤ (d : ℝ) * B ^ (d - 1) := by gcongr
        _ = EffectiveRidout.Arithmetic.Roth.coefficientNorm f * ((d : ℝ) * B ^ (d - 1)) := by
            rw [← Finset.sum_mul]; rfl
        _ ≤ B * ((d : ℝ) * B ^ (d - 1)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            unfold B; linarith
        _ = (d : ℝ) * B ^ d := by
            have hd_pos : 1 ≤ d := by omega
            calc B * ((d : ℝ) * B ^ (d - 1)) = (d : ℝ) * (B ^ (d - 1) * B) := by ring
            _ = (d : ℝ) * B ^ d := by rw [← pow_succ, Nat.sub_add_cancel hd_pos]
    have hy_pow_pos : (0 : ℝ) ≤ (y' : ℝ) ^ d := by positivity
    calc
      (1 : ℝ) ≤ |(N_int : ℝ)| := hN_ge_one
      _ = (y' : ℝ) ^ d * |Polynomial.aeval ((x' : ℝ) / y') f| := by
          rw [hN_real, abs_mul, abs_of_nonneg hy_pow_pos]
      _ ≤ (y' : ℝ) ^ d * (|α - (x' : ℝ) / y'| * ((d : ℝ) * B ^ d)) :=
          mul_le_mul_of_nonneg_left hf_le hy_pow_pos
      _ = (d : ℝ) * B ^ d * (y' : ℝ) ^ d * |α - (x' : ℝ) / y'| := by ring

/-- General quantitative `EffectiveRidout` to `EffectiveRoth` transfer under any threshold bound
`C'` satisfying `1 ≤ C' d n` and `d * (C d n + 2) ≤ 2 * C' d n` for `d ≥ 2`. -/
theorem rothWith_of_ridoutWith_bound {C C' : ℕ → ℕ → ℕ}
    (h1 : ∀ d n, 2 ≤ d → 1 ≤ C' d n)
    (h2 : ∀ d n, 2 ≤ d → d * (C d n + 2) ≤ 2 * C' d n)
    (hRid : EffectiveRidout.Arithmetic.Roth.RidoutWith C) :
    RothWith C' := by
  intro n f hd hirr α hα x y hy hlog_y
  let d := f.natDegree
  have hf_ne : f ≠ 0 := fun h0 ↦ by simp [h0] at hd
  -- Norm `‖f‖₁ ≥ 2` since `f` is irreducible of degree `≥ 2` (`f_d ≠ 0` and `f_0 ≠ 0`)
  have hnorm_ge_two : 2 ≤ EffectiveRidout.Arithmetic.Roth.coefficientNorm f := by
    have hd_mem : d ∈ f.support :=
      Polynomial.mem_support_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hf_ne)
    have h0_ne : f.coeff 0 ≠ 0 := by
      intro h0
      have hdvd : Polynomial.X ∣ f.map (Int.castRingHom ℚ) := by
        rw [Polynomial.X_dvd_iff, Polynomial.coeff_map, h0, map_zero]
      obtain ⟨g, hg⟩ := hdvd
      rcases hirr.isUnit_or_isUnit hg with hu | hu
      · exact Polynomial.not_isUnit_X hu
      · have hdeg := congrArg Polynomial.natDegree hg
        rw [Polynomial.natDegree_mul Polynomial.X_ne_zero (fun h ↦ by simp [h] at hu),
          Polynomial.natDegree_X, Polynomial.natDegree_eq_zero_of_isUnit hu, add_zero,
          f.natDegree_map_eq_of_injective Int.cast_injective] at hdeg
        omega
    have h0_mem : (0 : ℕ) ∈ f.support := Polynomial.mem_support_iff.mpr h0_ne
    have h0_ne_d : (0 : ℕ) ≠ d := by omega
    have hsub : ({0, d} : Finset ℕ) ⊆ f.support := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> assumption
    have h1_0 : (1 : ℝ) ≤ |(f.coeff 0 : ℝ)| := by exact_mod_cast Int.one_le_abs h0_ne
    have h1_d : (1 : ℝ) ≤ |(f.coeff d : ℝ)| := by
      exact_mod_cast Int.one_le_abs (Polynomial.leadingCoeff_ne_zero.mpr hf_ne)
    calc
      (2 : ℝ) ≤ |(f.coeff 0 : ℝ)| + |(f.coeff d : ℝ)| := by linarith
      _ = ∑ i ∈ ({0, d} : Finset ℕ), |(f.coeff i : ℝ)| := by
          rw [Finset.sum_pair h0_ne_d]
      _ ≤ EffectiveRidout.Arithmetic.Roth.coefficientNorm f :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ abs_nonneg _
  let Lf : ℝ := 1 + Real.log (EffectiveRidout.Arithmetic.Roth.coefficientNorm f)
  have hLf_pos : 1 < Lf := by
    have : 0 < Real.log (EffectiveRidout.Arithmetic.Roth.coefficientNorm f) :=
      Real.log_pos (by linarith)
    unfold Lf; linarith
  have hy_gt_one : (1 : ℝ) < (y : ℝ) := by
    have hthr : (1 : ℝ) ≤ (C' d n : ℝ) := by exact_mod_cast h1 d n hd
    have hlog_pos : 0 < Real.log (y : ℝ) := by
      have : (1 : ℝ) * 1 < (C' d n : ℝ) * Lf :=
        mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hthr hLf_pos (by norm_num) (by linarith)
      change (C' d n : ℝ) * Lf ≤ Real.log y at hlog_y
      linarith
    have hy_pos : (0 : ℝ) < y := by exact_mod_cast hy
    by_contra! hle
    exact not_le_of_gt hlog_pos (Real.log_nonpos hy_pos.le hle)
  -- Reduce `(x, y)` to coprime `(x', y')` via `g = Int.gcd x y ≥ 1`
  let g : ℕ := Int.gcd x y
  have hg_pos : 0 < g := Int.gcd_pos_of_ne_zero_right x hy.ne'
  let x' : ℤ := x / (g : ℤ)
  let y' : ℤ := y / (g : ℤ)
  have hx_eq : x = (g : ℤ) * x' := (Int.mul_ediv_cancel' (Int.gcd_dvd_left x y)).symm
  have hy_eq : y = (g : ℤ) * y' := (Int.mul_ediv_cancel' (Int.gcd_dvd_right x y)).symm
  have hy'_pos : 0 < y' := by
    by_contra! hle
    have : y ≤ 0 := by rw [hy_eq]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
    omega
  have hy'_le_y : y' ≤ y := by
    rw [hy_eq]
    have hg1 : (1 : ℤ) ≤ g := by omega
    nlinarith
  have hdiv_eq : (x : ℝ) / y = (x' : ℝ) / y' := by
    have hg_ne : ((g : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hg_pos.ne'
    rw [hx_eq, hy_eq]
    push_cast
    exact mul_div_mul_left (x' : ℝ) (y' : ℝ) hg_ne
  have hcop : IsCoprime x' y' := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have hgcd := Int.gcd_mul_left (g : ℤ) x' y'
    rw [← hx_eq, ← hy_eq, Int.natAbs_natCast] at hgcd
    exact (Nat.mul_eq_left hg_pos.ne').mp hgcd.symm
  -- Branch on whether `x' ≠ 0 ∧ C(d, n) * Lf ≤ log y'` (Ridout at `S = ∅`) or the Liouville regime
  by_cases hbig : x' ≠ 0 ∧ (C d n : ℝ) * Lf ≤ Real.log (y' : ℝ)
  · have hrid := hRid d n hd f rfl hirr α hα ∅ (by simp) x' y' hbig.1 hy'_pos hcop (by
      simpa [EffectiveRidout.Arithmetic.Roth.logSum, Lf] using hbig.2)
    simp only [Finset.prod_empty, mul_one, ← hdiv_eq] at hrid
    have hexp_neg : -2 - 1 / ((n : ℝ) + 1) ≤ 0 := by
      have : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
      linarith
    have hrpow_le : (y : ℝ) ^ (-2 - 1 / ((n : ℝ) + 1)) ≤ (y' : ℝ) ^ (-2 - 1 / ((n : ℝ) + 1)) :=
      Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hy'_pos) (by exact_mod_cast hy'_le_y) hexp_neg
    exact hrpow_le.trans_lt hrid
  · rw [hdiv_eq]
    have hlog_y'_le : Real.log (y' : ℝ) ≤ (C d n : ℝ) * Lf := by
      by_cases hx'0 : x' = 0
      · have hy'1 : y' = 1 := by
          have h1' := Int.isCoprime_iff_gcd_eq_one.mp hcop
          rw [hx'0, Int.gcd_zero_left] at h1'
          omega
        rw [hy'1, Int.cast_one, Real.log_one]
        positivity
      · have hnot : ¬ ((C d n : ℝ) * Lf ≤ Real.log (y' : ℝ)) := fun h ↦ hbig ⟨hx'0, h⟩
        push Not at hnot
        exact hnot.le
    have heps_pos : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have hy_rpow_lt_one : (y : ℝ) ^ (-2 - 1 / ((n : ℝ) + 1)) < (y : ℝ) ^ (-2 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt hy_gt_one (by linarith)
    have hy_m2_lt_one : (y : ℝ) ^ (-2 : ℝ) < 1 := by
      rw [← Real.rpow_zero (y : ℝ)]
      exact Real.rpow_lt_rpow_of_exponent_lt hy_gt_one (by norm_num)
    rcases liouville_algebraic_bound hd hirr hα x' y' hy'_pos with hfar | hliouv
    · exact (hy_rpow_lt_one.trans hy_m2_lt_one).trans_le hfar
    · let B : ℝ := 2 + EffectiveRidout.Arithmetic.Roth.coefficientNorm f
      have hB_pos : 0 < B := by linarith
      have hlog_B : Real.log B ≤ Lf := by
        have hB_le : B ≤ Real.exp 1 * EffectiveRidout.Arithmetic.Roth.coefficientNorm f := by
          have he : (2 : ℝ) ≤ Real.exp 1 := by
            have := Real.add_one_le_exp (1 : ℝ); linarith
          unfold B
          nlinarith
        calc
          Real.log B ≤ Real.log (Real.exp 1 * EffectiveRidout.Arithmetic.Roth.coefficientNorm f) :=
            Real.log_le_log hB_pos hB_le
          _ = 1 + Real.log (EffectiveRidout.Arithmetic.Roth.coefficientNorm f) := by
            rw [Real.log_mul (Real.exp_ne_zero 1) (by linarith), Real.log_exp]
          _ = Lf := rfl
      have hlog_d : Real.log (d : ℝ) < (d : ℝ) := by
        have hd_pos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
        have := Real.add_one_le_exp (d : ℝ)
        exact (Real.log_lt_iff_lt_exp hd_pos).mpr (by linarith)
      let M : ℝ := (d : ℝ) * B ^ d * (y' : ℝ) ^ d
      have hM_pos : 0 < M := by positivity
      have hlog_M : Real.log M < 2 * Real.log (y : ℝ) := by
        have h1' : Real.log M = Real.log (d : ℝ) + (d : ℝ) * Real.log B +
            (d : ℝ) * Real.log (y' : ℝ) := by
          unfold M
          rw [Real.log_mul (by positivity) (by positivity),
            Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
        have hd_pos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
        have h2' : Real.log M < ((d : ℝ) * (C d n + 2 : ℝ)) * Lf := by
          rw [h1']
          have hB_mul : (d : ℝ) * Real.log B ≤ (d : ℝ) * Lf :=
            mul_le_mul_of_nonneg_left hlog_B hd_pos.le
          have hy'_mul : (d : ℝ) * Real.log (y' : ℝ) ≤ (d : ℝ) * ((C d n : ℝ) * Lf) :=
            mul_le_mul_of_nonneg_left hlog_y'_le hd_pos.le
          have hd_Lf : Real.log (d : ℝ) < (d : ℝ) * Lf := by
            calc Real.log (d : ℝ) < d := hlog_d
            _ < (d : ℝ) * Lf := lt_mul_of_one_lt_right hd_pos hLf_pos
          linarith
        have h3' : ((d : ℝ) * (C d n + 2 : ℝ)) * Lf ≤ 2 * ((C' d n : ℝ) * Lf) := by
          have hnat : ((d * (C d n + 2) : ℕ) : ℝ) ≤ ((2 * C' d n : ℕ) : ℝ) := by
            exact_mod_cast h2 d n hd
          push_cast at hnat
          nlinarith
        change (C' d n : ℝ) * Lf ≤ Real.log y at hlog_y
        linarith
      have hM_lt_y2 : M < (y : ℝ) ^ (2 : ℝ) := by
        have hy_pos : (0 : ℝ) < y := by linarith
        rw [← Real.exp_log hM_pos, Real.rpow_def_of_pos hy_pos, mul_comm (Real.log (y : ℝ)) 2]
        exact Real.exp_lt_exp.mpr hlog_M
      have hinv_gt : (y : ℝ) ^ (-2 : ℝ) < M⁻¹ := by
        have hy_pos : (0 : ℝ) < y := by linarith
        rw [Real.rpow_neg hy_pos.le]
        exact inv_strictAnti₀ hM_pos hM_lt_y2
      have hM_inv_le : M⁻¹ ≤ |α - (x' : ℝ) / y'| :=
        (inv_le_iff_one_le_mul₀' hM_pos).mpr hliouv
      exact (hy_rpow_lt_one.trans hinv_gt).trans_le hM_inv_le

/-- Quantitative `EffectiveRidout` to `EffectiveRoth` reduction: for any threshold function `C`
(even `C ≡ 0`), `RidoutWith C` implies `RothWith (rothFromRidoutThreshold C)` across all `(x, y)`
(including `x = 0` and non-coprime pairs). -/
theorem rothWith_of_ridoutWith {C : ℕ → ℕ → ℕ}
    (hRid : EffectiveRidout.Arithmetic.Roth.RidoutWith C) :
    RothWith (rothFromRidoutThreshold C) :=
  rothWith_of_ridoutWith_bound
    (fun d n _ ↦ by unfold rothFromRidoutThreshold; nlinarith)
    (fun d n _ ↦ by unfold rothFromRidoutThreshold; nlinarith)
    hRid

/-- When `2 ≤ C d n`, no `+ 3` offset is needed: `RidoutWith C` directly implies
`RothWith (fun d n ↦ max 2 ((d + 1) * C d n))` (which equals `(d + 1) * C d n`). -/
theorem rothWith_max_two_mul_of_ridoutWith {C : ℕ → ℕ → ℕ} (hC : ∀ d n, 2 ≤ C d n)
    (hRid : EffectiveRidout.Arithmetic.Roth.RidoutWith C) :
    RothWith (fun d n ↦ max 2 ((d + 1) * C d n)) :=
  rothWith_of_ridoutWith_bound
    (fun _ _ _ ↦ le_trans (by omega) (le_max_left 2 _))
    (fun d n _ ↦ by
      have hc := hC d n
      have hmul : d * (C d n + 2) ≤ 2 * ((d + 1) * C d n) := by nlinarith
      exact hmul.trans (Nat.mul_le_mul_left 2 (le_max_right 2 _)))
    hRid

/-- `ridoutExplicit` is primitive recursive. -/
theorem primrec_ridoutExplicit : Primrec₂ EffectiveRidout.Arithmetic.Roth.ridoutExplicit := by
  unfold EffectiveRidout.Arithmetic.Roth.ridoutExplicit
  with_reducible repeat' first
    | exact Primrec₂.left
    | exact Primrec₂.right
    | exact Primrec₂.const _
    | apply Primrec.nat_add.comp₂
    | apply Primrec.nat_mul.comp₂
    | apply ArithmeticJets.ExplicitBounds.primrec_pow.comp₂

/-- `EffectiveRidout.Statement` unconditionally implies quantitative `RothWith` with a computable
(in fact primitive recursive) explicit threshold. -/
theorem computable_roth_of_effectiveRidout (h : EffectiveRidout.Statement) :
    ∃ C : ℕ → ℕ → ℕ, Computable₂ C ∧ RothWith C := by
  refine ⟨rothFromRidoutThreshold EffectiveRidout.Arithmetic.Roth.ridoutExplicit, ?_,
    rothWith_of_ridoutWith h⟩
  have hprim :
      Primrec₂ (rothFromRidoutThreshold EffectiveRidout.Arithmetic.Roth.ridoutExplicit) := by
    unfold rothFromRidoutThreshold
    exact Primrec.nat_mul.comp₂ (Primrec.nat_add.comp₂ .left (.const 1))
      (Primrec.nat_add.comp₂ primrec_ridoutExplicit (.const 3))
  exact hprim.to_comp

end ArithmeticJets.AbcAndRidoutBridges

