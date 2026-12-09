/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Computability.Ackermann
public import Mathlib.FieldTheory.RatFunc.IntermediateField
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm

/-!
# Function-Field `abc` Height-Transfer Site, Quadratic Fueter–Pólya, & Four-Term Reductions

This module formalizes in Lean 4 the function-field height-transfer architecture and unconditional
Fueter–Pólya / four-term Diophantine reductions for Issue #32, matching the predicates of
Alpöge's `BombieriLangHeights.lean`, `FueterPolyaConjecture.lean`, `PolynomialValues.lean`,
`FourTermEquation.lean`, and `FueterPolyaExplicit.lean` character-for-character:

1. **Function-Field `abc` Site & Bounded Rational-Root Transfer (`abcSite`, `abcSite_size_iff`,
   `abcSite_specialises`, `abcSite_bounded_eval_zero_iff`)**:
   Constructs the explicit function-field site `abcSite : Site 2` over `RatFunc ℚ` with
   `x = ![1, X, 1 - X]`, `T = ![1]`, and dual derivation basis `d/dX`; proves the sharp size
   threshold `abcSite.Size g ↔ 2 ≤ g`; and establishes that for every `Bounded g P` and coprime
   triple `a + b = c` with `4^g < |c|`, `P(1, a/c, b/c) = 0 ↔ P(1, X, 1 - X) = 0`.
2. **Unconditional Quadratic Fueter–Pólya & `[0, π/2]` Sector Deduction (`fueter_polya_quadratic`,
   `sector_zero_pi_div_two_iff`, `degreeTwo_imp_pairingUnique`)**:
   Proves unconditionally via an explicit polynomial Cayley-rotation collision identity and
   lattice-rectangle packing that any degree-`≤ 2` polynomial `f : MvPolynomial (Fin 2) ℝ`
   inducing a bijection `ℕ × ℕ ≃ ℕ` is one of the two Cantor pairing polynomials, and deduces
   `FueterPolyaConjecture...PairingUnique` from `PolynomialValues...DegreeTwo`.
3. **Four-Term `OffLines` Reduction to `FueterPolyaExplicit` (`offLines_imp_injectiveFrom`,
   `offLines_imp_exists_injectiveFrom`, `offLines_imp_exists_ratInjective`)**:
   Specializes `FourTermEquation...OffLines` over `ℚ` at `c = ![1, 3, -1, -3]`, proving
   irrationality of `3^(1/n)` (`n ≥ 2`), nonvanishing of all six pairwise subsums, projective
   collision height `logHeight ≥ log 2` via balanced-ternary injectivity on `{-1, 0, 1}^2`, and
   `OffLines → InjectiveFrom (ack 13 30)`.
-/

@[expose] public section

namespace ArithmeticJets.HeightTransfer

open MvPolynomial NumberField Module Height IsDedekindDomain
open scoped BigOperators Polynomial Matrix

/-! ## Section 1: Alpöge `BombieriLangHeights` Predicates & the Function-Field `abc` Site -/

/-- Exact `BombieriLangHeights.Arithmetic.VojtaInequality.EffectiveForm.Bounded` predicate. -/
def Bounded (g : ℕ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ g ∧ ∑ a ∈ P.support, (P.coeff a).natAbs ≤ 2 ^ g

/-- Exact `BombieriLangHeights.Arithmetic.VojtaInequality.EffectiveForm.Exceptional` predicate. -/
def Exceptional (e : ℕ) {σ F : Type} [CommRing F] (t : σ → F) : Prop :=
  ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ Bounded e H ∧ aeval t H = 0

/-- Exact `BombieriLangHeights.Arithmetic.VojtaInequality.EffectiveForm.AlgOfSize` predicate. -/
def AlgOfSize (g : ℕ) {τ K : Type} [CommRing K] (y : τ → K) (x : K) : Prop :=
  Exceptional g fun o : Option τ ↦ o.elim x y

/-- Exact `BombieriLangHeights.Arithmetic.VojtaInequality.EffectiveForm.QuotOfSize` predicate. -/
def QuotOfSize (g : ℕ) {τ K : Type} [CommRing K] (w : τ → K) (x : K) : Prop :=
  ∃ a b : MvPolynomial τ ℤ,
    Bounded g a ∧ Bounded g b ∧ aeval w b ≠ 0 ∧ aeval w b * x = aeval w a

/-- Exact `BombieriLangHeights.Arithmetic.VojtaInequality.EffectiveForm.Specialises` predicate. -/
def Specialises {τ K F : Type} [CommRing K] [CommRing F] (w : τ → K) (w' : τ → F) : Prop :=
  ∀ f : MvPolynomial τ ℤ, aeval w f = 0 → aeval w' f = 0

/-- Exact `BombieriLangHeights.Arithmetic.HeightTransfer.Site` structure. -/
structure Site (M : ℕ) : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  n : ℕ
  x : Fin (M + 1) → K
  T : Fin n → Fin (M + 1)
  D : Basis (Fin n) K (Derivation ℚ K K)
  one : x 0 = 1
  top : IntermediateField.adjoin ℚ (Set.range x) = ⊤
  basis : IsTranscendenceBasis ℚ (x ∘ T)
  dual : ∀ i j, D i (x (T j)) = if i = j then 1 else 0

attribute [instance] Site.field Site.charZero

/-- Exact `BombieriLangHeights.Arithmetic.HeightTransfer.Site.Size` predicate. -/
def Site.Size {M : ℕ} (X : Site M) (g : ℕ) : Prop :=
  ∀ b, AlgOfSize g (X.x ∘ X.T) (X.x b)

/-- Exact `BombieriLangHeights.Arithmetic.HeightTransfer.Site.volume` logarithmic Jacobian. -/
noncomputable def Site.volume {M : ℕ} (X : Site M) (u : Fin X.n → X.K) : X.K :=
  (Matrix.of fun i j ↦ X.D j (u i) / u i).det

/-- Compatibility between `RatFunc.C` and `algebraMap ℚ (RatFunc ℚ)` across `Algebra ℚ`
instances. -/
lemma ratFunc_C_eq {inst : Algebra ℚ (RatFunc ℚ)} (c : ℚ) :
    RatFunc.C c = (@algebraMap ℚ (RatFunc ℚ) _ _ inst) c :=
  (eq_ratCast RatFunc.C c).trans (eq_ratCast _ c).symm

/-- Underlying quotient-rule derivative map on `RatFunc ℚ`. -/
noncomputable def ratFuncDerivFun (f : RatFunc ℚ) : RatFunc ℚ :=
  (algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.derivative f.num) *
      algebraMap ℚ[X] (RatFunc ℚ) f.denom -
    algebraMap ℚ[X] (RatFunc ℚ) f.num *
      algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.derivative f.denom)) /
    algebraMap ℚ[X] (RatFunc ℚ) f.denom ^ 2

/-- Well-definedness of `ratFuncDerivFun` on arbitrary polynomial fractions `p / q`. -/
lemma ratFuncDerivFun_div (p q : ℚ[X]) (hq : q ≠ 0) :
    ratFuncDerivFun (algebraMap ℚ[X] (RatFunc ℚ) p / algebraMap ℚ[X] (RatFunc ℚ) q) =
      (algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.derivative p) * algebraMap ℚ[X] (RatFunc ℚ) q -
        algebraMap ℚ[X] (RatFunc ℚ) p * algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.derivative q)) /
        algebraMap ℚ[X] (RatFunc ℚ) q ^ 2 := by
  let ι := algebraMap ℚ[X] (RatFunc ℚ)
  set f : RatFunc ℚ := ι p / ι q
  have hdf : ι f.denom ≠ 0 := RatFunc.algebraMap_ne_zero f.denom_ne_zero
  have hqf : ι q ≠ 0 := RatFunc.algebraMap_ne_zero hq
  have hdiv : ι f.num / ι f.denom = ι p / ι q := RatFunc.num_div_denom f
  have hcross_rf : ι (f.num * q) = ι (p * f.denom) := by
    rw [map_mul, map_mul]
    exact (div_eq_div_iff hdf hqf).mp hdiv
  have hcross : f.num * q = p * f.denom :=
    RatFunc.algebraMap_injective ℚ hcross_rf
  have hderiv := congrArg Polynomial.derivative hcross
  simp only [Polynomial.derivative_mul] at hderiv
  have hderiv_rf :
      ι (Polynomial.derivative f.num) * ι q + ι f.num * ι (Polynomial.derivative q) =
        ι (Polynomial.derivative p) * ι f.denom + ι p * ι (Polynomial.derivative f.denom) := by
    simpa only [map_add, map_mul] using congrArg ι hderiv
  have hcross_mul : ι f.num * ι q = ι p * ι f.denom := by
    simpa only [map_mul] using hcross_rf
  unfold ratFuncDerivFun
  change (ι (Polynomial.derivative f.num) * ι f.denom -
      ι f.num * ι (Polynomial.derivative f.denom)) / ι f.denom ^ 2 =
    (ι (Polynomial.derivative p) * ι q - ι p * ι (Polynomial.derivative q)) / ι q ^ 2
  rw [div_eq_div_iff (pow_ne_zero 2 hdf) (pow_ne_zero 2 hqf)]
  calc
    (ι (Polynomial.derivative f.num) * ι f.denom -
        ι f.num * ι (Polynomial.derivative f.denom)) * ι q ^ 2
      = (ι (Polynomial.derivative f.num) * ι q) * (ι f.denom * ι q) -
          (ι f.num * ι q) * (ι (Polynomial.derivative f.denom) * ι q) := by ring
    _ = (ι p * ι (Polynomial.derivative f.denom) +
          ι (Polynomial.derivative p) * ι f.denom -
          ι f.num * ι (Polynomial.derivative q)) * (ι f.denom * ι q) -
          (ι p * ι f.denom) * (ι (Polynomial.derivative f.denom) * ι q) := by
        rw [show ι (Polynomial.derivative f.num) * ι q =
            ι p * ι (Polynomial.derivative f.denom) +
              ι (Polynomial.derivative p) * ι f.denom -
              ι f.num * ι (Polynomial.derivative q) by
          linear_combination hderiv_rf, hcross_mul]
    _ = ι (Polynomial.derivative p) * ι q * ι f.denom ^ 2 -
          (ι f.num * ι q) * ι (Polynomial.derivative q) * ι f.denom := by ring
    _ = (ι (Polynomial.derivative p) * ι q - ι p * ι (Polynomial.derivative q)) *
          ι f.denom ^ 2 := by
        rw [hcross_mul]; ring

/-- Standard rational-function derivation `d/dX : Derivation ℚ (RatFunc ℚ) (RatFunc ℚ)`. -/
noncomputable def ratFuncDeriv : Derivation ℚ (RatFunc ℚ) (RatFunc ℚ) where
  toFun := ratFuncDerivFun
  map_add' f g := by
    have hdf : algebraMap ℚ[X] (RatFunc ℚ) f.denom ≠ 0 :=
      RatFunc.algebraMap_ne_zero f.denom_ne_zero
    have hdg : algebraMap ℚ[X] (RatFunc ℚ) g.denom ≠ 0 :=
      RatFunc.algebraMap_ne_zero g.denom_ne_zero
    have hf_eq := (RatFunc.num_div_denom f).symm
    have hg_eq := (RatFunc.num_div_denom g).symm
    have hsum : f + g =
        algebraMap ℚ[X] (RatFunc ℚ) (f.num * g.denom + g.num * f.denom) /
          algebraMap ℚ[X] (RatFunc ℚ) (f.denom * g.denom) := by
      calc f + g
          = algebraMap ℚ[X] (RatFunc ℚ) f.num / algebraMap ℚ[X] (RatFunc ℚ) f.denom +
              algebraMap ℚ[X] (RatFunc ℚ) g.num / algebraMap ℚ[X] (RatFunc ℚ) g.denom :=
            congrArg₂ (· + ·) hf_eq hg_eq
        _ = (algebraMap ℚ[X] (RatFunc ℚ) f.num * algebraMap ℚ[X] (RatFunc ℚ) g.denom +
              algebraMap ℚ[X] (RatFunc ℚ) f.denom * algebraMap ℚ[X] (RatFunc ℚ) g.num) /
              (algebraMap ℚ[X] (RatFunc ℚ) f.denom * algebraMap ℚ[X] (RatFunc ℚ) g.denom) :=
            div_add_div _ _ hdf hdg
        _ = algebraMap ℚ[X] (RatFunc ℚ) (f.num * g.denom + g.num * f.denom) /
              algebraMap ℚ[X] (RatFunc ℚ) (f.denom * g.denom) := by
            simp only [map_add, map_mul]; ring
    rw [hsum, ratFuncDerivFun_div _ _ (mul_ne_zero f.denom_ne_zero g.denom_ne_zero)]
    unfold ratFuncDerivFun
    simp only [Polynomial.derivative_mul, map_add, map_mul]
    field_simp [hdf, hdg]
    ring
  map_smul' c f := by
    dsimp only [RingHom.id_apply]
    rw [Algebra.smul_def, Algebra.smul_def]
    have hf_eq := (RatFunc.num_div_denom f).symm
    have hsmul : algebraMap ℚ (RatFunc ℚ) c * f =
        algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.C c * f.num) /
          algebraMap ℚ[X] (RatFunc ℚ) f.denom := by
      calc algebraMap ℚ (RatFunc ℚ) c * f
          = algebraMap ℚ (RatFunc ℚ) c *
              (algebraMap ℚ[X] (RatFunc ℚ) f.num / algebraMap ℚ[X] (RatFunc ℚ) f.denom) :=
            congrArg _ hf_eq
        _ = algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.C c * f.num) /
              algebraMap ℚ[X] (RatFunc ℚ) f.denom := by
            rw [map_mul, RatFunc.algebraMap_C, ratFunc_C_eq, mul_div_assoc]
    rw [hsmul, ratFuncDerivFun_div _ _ f.denom_ne_zero]
    unfold ratFuncDerivFun
    simp only [Polynomial.derivative_C_mul, map_mul, RatFunc.algebraMap_C, ratFunc_C_eq,
      div_eq_mul_inv]
    ring
  map_one_eq_zero' := by
    change ratFuncDerivFun 1 = 0
    have h1 : (1 : RatFunc ℚ) =
        algebraMap ℚ[X] (RatFunc ℚ) 1 / algebraMap ℚ[X] (RatFunc ℚ) 1 := by simp
    rw [h1, ratFuncDerivFun_div 1 1 one_ne_zero]
    simp
  leibniz' f g := by
    have hdf : algebraMap ℚ[X] (RatFunc ℚ) f.denom ≠ 0 :=
      RatFunc.algebraMap_ne_zero f.denom_ne_zero
    have hdg : algebraMap ℚ[X] (RatFunc ℚ) g.denom ≠ 0 :=
      RatFunc.algebraMap_ne_zero g.denom_ne_zero
    have hf_eq := (RatFunc.num_div_denom f).symm
    have hg_eq := (RatFunc.num_div_denom g).symm
    have hmul : f * g =
        algebraMap ℚ[X] (RatFunc ℚ) (f.num * g.num) /
          algebraMap ℚ[X] (RatFunc ℚ) (f.denom * g.denom) := by
      calc f * g
          = (algebraMap ℚ[X] (RatFunc ℚ) f.num / algebraMap ℚ[X] (RatFunc ℚ) f.denom) *
              (algebraMap ℚ[X] (RatFunc ℚ) g.num / algebraMap ℚ[X] (RatFunc ℚ) g.denom) :=
            congrArg₂ (· * ·) hf_eq hg_eq
        _ = algebraMap ℚ[X] (RatFunc ℚ) (f.num * g.num) /
              algebraMap ℚ[X] (RatFunc ℚ) (f.denom * g.denom) := by
            rw [div_mul_div_comm, map_mul, map_mul]
    change ratFuncDerivFun (f * g) = f * ratFuncDerivFun g + g * ratFuncDerivFun f
    rw [hmul, ratFuncDerivFun_div _ _ (mul_ne_zero f.denom_ne_zero g.denom_ne_zero)]
    calc (algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.derivative (f.num * g.num)) *
            algebraMap ℚ[X] (RatFunc ℚ) (f.denom * g.denom) -
          algebraMap ℚ[X] (RatFunc ℚ) (f.num * g.num) *
            algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.derivative (f.denom * g.denom))) /
          algebraMap ℚ[X] (RatFunc ℚ) (f.denom * g.denom) ^ 2
        = (algebraMap ℚ[X] (RatFunc ℚ) f.num / algebraMap ℚ[X] (RatFunc ℚ) f.denom) *
            ratFuncDerivFun g +
          (algebraMap ℚ[X] (RatFunc ℚ) g.num / algebraMap ℚ[X] (RatFunc ℚ) g.denom) *
            ratFuncDerivFun f := by
          unfold ratFuncDerivFun
          simp only [Polynomial.derivative_mul, map_add, map_mul]
          field_simp [hdf, hdg]
          ring
      _ = f * ratFuncDerivFun g + g * ratFuncDerivFun f := by
          rw [← hf_eq, ← hg_eq]

@[simp]
theorem ratFuncDeriv_X : ratFuncDeriv (RatFunc.X : RatFunc ℚ) = 1 := by
  change ratFuncDerivFun RatFunc.X = 1
  have hX : (RatFunc.X : RatFunc ℚ) =
      algebraMap ℚ[X] (RatFunc ℚ) Polynomial.X / algebraMap ℚ[X] (RatFunc ℚ) 1 := by
    simp [RatFunc.algebraMap_X]
  rw [hX, ratFuncDerivFun_div Polynomial.X 1 one_ne_zero]
  simp

/-- Every `ℚ`-derivation of `RatFunc ℚ` is uniquely `D(X) • d/dX`. -/
theorem derivation_ratFunc_eq_smul (D : Derivation ℚ (RatFunc ℚ) (RatFunc ℚ)) :
    D = D RatFunc.X • ratFuncDeriv := by
  let Δ : Derivation ℚ (RatFunc ℚ) (RatFunc ℚ) := D - D RatFunc.X • ratFuncDeriv
  have hΔX : Δ RatFunc.X = 0 := by simp [Δ]
  have hΔ_poly : ∀ p : ℚ[X], Δ (algebraMap ℚ[X] (RatFunc ℚ) p) = 0 := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add, map_add, hp, hq, add_zero]
    | monomial k c =>
      have hpow : ∀ m : ℕ, Δ ((RatFunc.X : RatFunc ℚ) ^ m) = 0 := by
        intro m
        induction m with
        | zero => simp
        | succ m' ihm =>
          rw [pow_succ, Δ.leibniz, smul_eq_mul, smul_eq_mul, hΔX, ihm]
          simp
      have hmon : algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.monomial k c) =
          algebraMap ℚ (RatFunc ℚ) c * (RatFunc.X : RatFunc ℚ) ^ k := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
          RatFunc.algebraMap_X, RatFunc.algebraMap_C, ratFunc_C_eq]
      rw [hmon, Δ.leibniz, smul_eq_mul, smul_eq_mul, Δ.map_algebraMap, hpow k]
      simp
  ext f
  have hdf : algebraMap ℚ[X] (RatFunc ℚ) f.denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero f.denom_ne_zero
  have hprod : f * algebraMap ℚ[X] (RatFunc ℚ) f.denom =
      algebraMap ℚ[X] (RatFunc ℚ) f.num :=
    ((div_eq_iff hdf).mp (RatFunc.num_div_denom f)).symm
  have h0 : Δ (f * algebraMap ℚ[X] (RatFunc ℚ) f.denom) = 0 := by
    rw [hprod, hΔ_poly]
  rw [Δ.leibniz, smul_eq_mul, smul_eq_mul, hΔ_poly f.denom, mul_zero, zero_add] at h0
  have hΔf : Δ f = 0 := (mul_eq_zero.mp h0).resolve_left hdf
  have hsub : D f - D RatFunc.X * ratFuncDeriv f = 0 := by
    simpa [Δ] using hΔf
  simpa using sub_eq_zero.mp hsub

/-- Singleton `RatFunc ℚ`-basis of `Derivation ℚ (RatFunc ℚ) (RatFunc ℚ)` spanned by `d/dX`. -/
noncomputable def ratFuncDerivBasis :
    Basis (Fin 1) (RatFunc ℚ) (Derivation ℚ (RatFunc ℚ) (RatFunc ℚ)) :=
  Basis.ofRepr
    { toFun := fun D ↦ Finsupp.single 0 (D RatFunc.X)
      invFun := fun v ↦ v 0 • ratFuncDeriv
      left_inv := fun D ↦ by
        simp only [Finsupp.single_eq_same]
        exact (derivation_ratFunc_eq_smul D).symm
      right_inv := fun v ↦ by
        refine Finsupp.ext fun i ↦ ?_
        fin_cases i
        simp
      map_add' := fun D₁ D₂ ↦ by simp
      map_smul' := fun c D ↦ by simp }

@[simp]
lemma ratFuncDerivBasis_zero : ratFuncDerivBasis 0 = ratFuncDeriv := by
  simp [ratFuncDerivBasis]

/-- `(fun _ : Fin 1 ↦ RatFunc.X)` is a transcendence basis of `RatFunc ℚ` over `ℚ`. -/
theorem isTranscendenceBasis_ratFunc_X :
    IsTranscendenceBasis ℚ (fun _ : Fin 1 ↦ (RatFunc.X : RatFunc ℚ)) := by
  have halg : AlgebraicIndependent ℚ (fun _ : Fin 1 ↦ (RatFunc.X : RatFunc ℚ)) := by
    rw [algebraicIndependent_iff]
    intro P hP
    let p : ℚ[X] := aeval (fun _ : Fin 1 ↦ (Polynomial.X : ℚ[X])) P
    have hp_eval :
        algebraMap ℚ[X] (RatFunc ℚ) p = aeval (fun _ : Fin 1 ↦ (RatFunc.X : RatFunc ℚ)) P := by
      have hcomp : (IsScalarTower.toAlgHom ℚ ℚ[X] (RatFunc ℚ)).comp
          (aeval (fun _ : Fin 1 ↦ (Polynomial.X : ℚ[X]))) =
          aeval (fun _ : Fin 1 ↦ (RatFunc.X : RatFunc ℚ)) := by
        ext i
        simp [RatFunc.algebraMap_X]
      exact AlgHom.congr_fun hcomp P
    have hp0 : p = 0 := RatFunc.algebraMap_injective ℚ (by rw [hp_eval, hP, map_zero])
    have hback : Polynomial.aeval (MvPolynomial.X (0 : Fin 1)) p = P := by
      have hcomp2 : (Polynomial.aeval (MvPolynomial.X (0 : Fin 1))).comp
          (aeval (fun _ : Fin 1 ↦ (Polynomial.X : ℚ[X]))) = AlgHom.id ℚ _ := by
        ext i
        fin_cases i
        simp
      exact AlgHom.congr_fun hcomp2 P
    rw [← hback, hp0, map_zero]
  refine ⟨halg, fun s hs hrange ↦ ?_⟩
  refine Set.Subset.antisymm hrange fun g hg ↦ ?_
  by_contra hg_not
  classical
  have hX_mem : (RatFunc.X : RatFunc ℚ) ∈ s := hrange ⟨0, rfl⟩
  let uX : s := ⟨RatFunc.X, hX_mem⟩
  let ug : s := ⟨g, hg⟩
  have hne : ug ≠ uX := fun h ↦ hg_not ⟨0, (congrArg Subtype.val h).symm⟩
  let polyEmbed : ℚ[X] →ₐ[ℚ] MvPolynomial s ℚ := Polynomial.aeval (MvPolynomial.X uX)
  let H : MvPolynomial s ℚ := polyEmbed g.denom * MvPolynomial.X ug - polyEmbed g.num
  have hH_eval : aeval ((↑) : s → RatFunc ℚ) H = 0 := by
    have hcomp : ∀ r : ℚ[X],
        aeval ((↑) : s → RatFunc ℚ) (polyEmbed r) = algebraMap ℚ[X] (RatFunc ℚ) r := by
      intro r
      have hc : (aeval ((↑) : s → RatFunc ℚ)).comp polyEmbed =
          IsScalarTower.toAlgHom ℚ ℚ[X] (RatFunc ℚ) := by
        ext
        simp [polyEmbed, uX, RatFunc.algebraMap_X]
      exact AlgHom.congr_fun hc r
    simp only [H, map_sub, map_mul, hcomp, aeval_X]
    have hdg : algebraMap ℚ[X] (RatFunc ℚ) g.denom ≠ 0 :=
      RatFunc.algebraMap_ne_zero g.denom_ne_zero
    have hmul : algebraMap ℚ[X] (RatFunc ℚ) g.denom * g =
        algebraMap ℚ[X] (RatFunc ℚ) g.num := by
      rw [mul_comm]
      exact ((div_eq_iff hdg).mp (RatFunc.num_div_denom g)).symm
    exact sub_eq_zero.mpr hmul
  have hH0 : H = 0 := (algebraicIndependent_iff.mp hs) H hH_eval
  let φ₁ : MvPolynomial s ℚ →ₐ[ℚ] ℚ[X] :=
    aeval fun z : s ↦ if z = uX then Polynomial.X else if z = ug then 1 else 0
  let φ₀ : MvPolynomial s ℚ →ₐ[ℚ] ℚ[X] :=
    aeval fun z : s ↦ if z = uX then Polynomial.X else 0
  have hφ₁_emb : ∀ r : ℚ[X], φ₁ (polyEmbed r) = r := fun r ↦ by
    have hc : φ₁.comp polyEmbed = AlgHom.id ℚ ℚ[X] := by ext; simp [φ₁, polyEmbed]
    exact AlgHom.congr_fun hc r
  have hφ₀_emb : ∀ r : ℚ[X], φ₀ (polyEmbed r) = r := fun r ↦ by
    have hc : φ₀.comp polyEmbed = AlgHom.id ℚ ℚ[X] := by ext; simp [φ₀, polyEmbed]
    exact AlgHom.congr_fun hc r
  have hφ₁H : φ₁ H = g.denom - g.num := by
    change φ₁ (polyEmbed g.denom * MvPolynomial.X ug - polyEmbed g.num) = _
    rw [map_sub, map_mul, hφ₁_emb, hφ₁_emb]
    simp only [φ₁, aeval_X, hne, ↓reduceIte, mul_one]
  have hφ₀H : φ₀ H = -g.num := by
    change φ₀ (polyEmbed g.denom * MvPolynomial.X ug - polyEmbed g.num) = _
    rw [map_sub, map_mul, hφ₀_emb, hφ₀_emb]
    simp only [φ₀, aeval_X, hne, ↓reduceIte, mul_zero, zero_sub]
  have hdiff : φ₁ H - φ₀ H = g.denom := by
    rw [hφ₁H, hφ₀H]
    ring
  rw [hH0, map_zero, map_zero, sub_self] at hdiff
  exact g.denom_ne_zero hdiff.symm

/-- Explicit function-field `abc` site `X = ℙ¹ \ {0, 1, ∞}` over `RatFunc ℚ` with homogeneous
coordinates `![1, X, 1 - X]`, parameter index `T = ![1]`, and dual derivation `d/dX`. -/
noncomputable abbrev abcSite : Site 2 where
  K := RatFunc ℚ
  n := 1
  x := ![1, RatFunc.X, 1 - RatFunc.X]
  T := ![1]
  D := ratFuncDerivBasis
  one := rfl
  top := by
    refine eq_top_iff.mpr fun f _ ↦ ?_
    let L := IntermediateField.adjoin ℚ
      (Set.range (![1, (RatFunc.X : RatFunc ℚ), 1 - RatFunc.X] : Fin 3 → RatFunc ℚ))
    change f ∈ L
    have hX : (RatFunc.X : RatFunc ℚ) ∈ L := IntermediateField.subset_adjoin ℚ _ ⟨1, rfl⟩
    have hpoly : ∀ p : ℚ[X], algebraMap ℚ[X] (RatFunc ℚ) p ∈ L := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p q hp hq =>
        rw [map_add]
        exact L.add_mem hp hq
      | monomial k c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
          RatFunc.algebraMap_X, RatFunc.algebraMap_C, ratFunc_C_eq]
        exact L.mul_mem (L.algebraMap_mem c) (L.pow_mem hX k)
    rw [← RatFunc.num_div_denom f]
    exact L.div_mem (hpoly f.num) (hpoly f.denom)
  basis := by
    have hfun : (![1, (RatFunc.X : RatFunc ℚ), 1 - RatFunc.X] ∘ ![1]) =
        fun _ : Fin 1 ↦ (RatFunc.X : RatFunc ℚ) := by
      funext i
      rw [Subsingleton.elim i 0]
      rfl
    rw [hfun]
    exact isTranscendenceBasis_ratFunc_X
  dual := fun i j ↦ by
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp [ratFuncDerivBasis_zero]

/-- **Sharp `Site.Size` Threshold for `abcSite`:** `abcSite.Size g` holds if and only if `2 ≤ g`
(reflecting the sharp `L¹` norm `3 ≤ 2^g` of the relation `X_0 + X_1 - 1 = 0` for `1 - X`). -/
theorem abcSite_size_iff (g : ℕ) : abcSite.Size g ↔ 2 ≤ g := by
  constructor
  · intro hsize
    by_contra hlt
    have hg_le1 : g ≤ 1 := by omega
    obtain ⟨H, hH_ne, ⟨hdeg, hnorm⟩, heval⟩ := hsize 2
    have hdeg1 : H.totalDegree ≤ 1 := le_trans hdeg hg_le1
    have hpow : 2 ^ g ≤ 2 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hg_le1 with rfl | rfl <;> norm_num
    have hnorm2 : ∑ a ∈ H.support, (H.coeff a).natAbs ≤ 2 := le_trans hnorm hpow
    let m0 : Option (Fin 1) →₀ ℕ := 0
    let m1 : Option (Fin 1) →₀ ℕ := Finsupp.single none 1
    let m2 : Option (Fin 1) →₀ ℕ := Finsupp.single (some 0) 1
    have hne01 : m0 ≠ m1 := fun h ↦ by
      have := Finsupp.ext_iff.mp h none; simp [m0, m1] at this
    have hne02 : m0 ≠ m2 := fun h ↦ by
      have := Finsupp.ext_iff.mp h (some 0); simp [m0, m2] at this
    have hne12 : m1 ≠ m2 := fun h ↦ by
      have := Finsupp.ext_iff.mp h none; simp [m1, m2] at this
    have hsupp : H.support ⊆ ({m0, m1, m2} : Finset (Option (Fin 1) →₀ ℕ)) := by
      intro a ha
      have ha_deg : a.sum (fun _ k ↦ k) ≤ 1 :=
        le_trans (MvPolynomial.le_totalDegree ha) hdeg1
      have hsum_eq : a.sum (fun _ k ↦ k) = a none + a (some 0) := by
        have hsub : a.support ⊆ ({none, some 0} : Finset (Option (Fin 1))) := by
          intro o _
          cases o with
          | none => simp
          | some i => fin_cases i; simp
        rw [Finsupp.sum_of_support_subset a hsub _ (fun _ _ ↦ rfl)]
        simp
      rw [hsum_eq] at ha_deg
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases Nat.eq_zero_or_pos (a none) with h0 | h0
      · rcases Nat.eq_zero_or_pos (a (some 0)) with h1 | h1
        · left
          ext o; cases o with | none => simpa [m0] using h0 | some i => fin_cases i; simpa [m0]
        · right; right
          have ha1 : a (some 0) = 1 := by omega
          ext o; cases o with | none => simpa [m2] using h0 | some i => fin_cases i; simpa [m2]
      · right; left
        have ha0 : a none = 1 := by omega
        have ha1 : a (some 0) = 0 := by omega
        ext o; cases o with | none => simpa [m1] using ha0 | some i => fin_cases i; simpa [m1]
    have hadd_c : ∀ (p q : MvPolynomial (Option (Fin 1)) ℤ) (k : Option (Fin 1) →₀ ℕ),
        (p + q).coeff k = p.coeff k + q.coeff k := fun _ _ _ ↦ rfl
    have h01 : (0 : Option (Fin 1) →₀ ℕ) ≠ m1 := hne01
    have h02 : (0 : Option (Fin 1) →₀ ℕ) ≠ m2 := hne02
    have h10 : m1 ≠ (0 : Option (Fin 1) →₀ ℕ) := hne01.symm
    have h20 : m2 ≠ (0 : Option (Fin 1) →₀ ℕ) := hne02.symm
    have hH_expand : H =
        MvPolynomial.C (H.coeff m0) +
          MvPolynomial.C (H.coeff m1) * MvPolynomial.X none +
          MvPolynomial.C (H.coeff m2) * MvPolynomial.X (some 0) := by
      ext a
      simp only [hadd_c, MvPolynomial.coeff_C, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
      change _ = (if (0 : Option (Fin 1) →₀ ℕ) = a then H.coeff m0 else 0) +
        H.coeff m1 * (if m1 = a then 1 else 0) +
        H.coeff m2 * (if m2 = a then 1 else 0)
      by_cases ha : a ∈ ({m0, m1, m2} : Finset _)
      · simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl
        · change H.coeff m0 = (if (0 : Option (Fin 1) →₀ ℕ) = 0 then H.coeff m0 else 0) +
            H.coeff m1 * (if m1 = 0 then 1 else 0) + H.coeff m2 * (if m2 = 0 then 1 else 0)
          simp [h10, h20]
        · simp [h01, hne12.symm]
        · simp [h02, hne12]
      · have hnot : a ∉ H.support := fun hs ↦ ha (hsupp hs)
        rw [MvPolynomial.notMem_support_iff.mp hnot]
        have ha0 : (0 : Option (Fin 1) →₀ ℕ) ≠ a := fun h ↦ ha (by simp [m0, ← h])
        have ha1 : m1 ≠ a := fun h ↦ ha (by simp [← h])
        have ha2 : m2 ≠ a := fun h ↦ ha (by simp [← h])
        simp [ha0, ha1, ha2]
    have hsum3 : (H.coeff m0).natAbs + (H.coeff m1).natAbs + (H.coeff m2).natAbs ≤ 2 := by
      have heq : ∑ a ∈ ({m0, m1, m2} : Finset _), (H.coeff a).natAbs =
          ∑ a ∈ H.support, (H.coeff a).natAbs :=
        (Finset.sum_subset hsupp fun a _ hnot ↦ by
          rw [MvPolynomial.notMem_support_iff.mp hnot]; rfl).symm
      rw [Finset.sum_insert (by simp [hne01, hne02]),
        Finset.sum_insert (by simp [hne12]), Finset.sum_singleton, ← add_assoc] at heq
      exact heq.trans_le hnorm2
    have hv2 : (![1, (RatFunc.X : RatFunc ℚ), 1 - RatFunc.X] : Fin 3 → RatFunc ℚ) 2 =
        1 - RatFunc.X := rfl
    have hxT0 : (![1, (RatFunc.X : RatFunc ℚ), 1 - RatFunc.X] ∘ ![1]) 0 =
        (RatFunc.X : RatFunc ℚ) := rfl
    have haeval_C : ∀ [inst : Algebra ℤ (RatFunc ℚ)] (f : Option (Fin 1) → RatFunc ℚ) (z : ℤ),
        @aeval ℤ (RatFunc ℚ) _ _ _ inst f (MvPolynomial.C z) = (z : RatFunc ℚ) :=
      fun f z ↦ by rw [MvPolynomial.aeval_C, eq_intCast]
    rw [hH_expand] at heval
    simp only [map_add, map_mul, haeval_C, aeval_X, Option.elim, hv2, hxT0] at heval
    let p0 : ℚ := ((H.coeff m0 + H.coeff m1 : ℤ) : ℚ)
    let p1 : ℚ := ((H.coeff m2 - H.coeff m1 : ℤ) : ℚ)
    have hpoly_eq :
        algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.C p0 + Polynomial.C p1 * Polynomial.X) =
        algebraMap ℚ[X] (RatFunc ℚ) 0 := by
      rw [map_zero, map_add, map_mul, RatFunc.algebraMap_X, RatFunc.algebraMap_C,
        RatFunc.algebraMap_C, eq_ratCast RatFunc.C p0, eq_ratCast RatFunc.C p1]
      dsimp only [p0, p1]
      push_cast
      linear_combination heval
    have hp0 := RatFunc.algebraMap_injective ℚ hpoly_eq
    have hc0 := congrArg (fun q : ℚ[X] ↦ q.coeff 0) hp0
    have hc1 := congrArg (fun q : ℚ[X] ↦ q.coeff 1) hp0
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_zero, Polynomial.coeff_X_one, mul_zero, mul_one, add_zero,
      Polynomial.coeff_zero] at hc0 hc1
    have hc0' : p0 = 0 := hc0
    have hc1' : p1 = 0 := by
      have h0c1 : (Polynomial.C p0).coeff 1 = 0 := by
        rw [Polynomial.coeff_C]
        simp
      rw [h0c1, zero_add] at hc1
      exact hc1
    have hz0 : H.coeff m0 + H.coeff m1 = 0 := Int.cast_eq_zero.mp hc0'
    have hz1 : H.coeff m2 - H.coeff m1 = 0 := Int.cast_eq_zero.mp hc1'
    have hall0 : H.coeff m0 = 0 ∧ H.coeff m1 = 0 ∧ H.coeff m2 = 0 := by omega
    apply hH_ne
    rw [hH_expand, hall0.1, hall0.2.1, hall0.2.2]
    simp
  · intro hg b
    have hpow4 : 4 ≤ 2 ^ g :=
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ g := Nat.pow_le_pow_right (by omega) hg
    let m0 : Option (Fin 1) →₀ ℕ := 0
    let m1 : Option (Fin 1) →₀ ℕ := Finsupp.single none 1
    let m2 : Option (Fin 1) →₀ ℕ := Finsupp.single (some 0) 1
    let Xn : MvPolynomial (Option (Fin 1)) ℤ := MvPolynomial.X none
    let X0 : MvPolynomial (Option (Fin 1)) ℤ := MvPolynomial.X (some 0)
    have hadd_c : ∀ (p q : MvPolynomial (Option (Fin 1)) ℤ) (k : Option (Fin 1) →₀ ℕ),
        (p + q).coeff k = p.coeff k + q.coeff k := fun _ _ _ ↦ rfl
    have hsub_c : ∀ (p q : MvPolynomial (Option (Fin 1)) ℤ) (k : Option (Fin 1) →₀ ℕ),
        (p - q).coeff k = p.coeff k - q.coeff k := fun _ _ _ ↦ rfl
    have hne01 : m0 ≠ m1 := fun h ↦ by
      have := Finsupp.ext_iff.mp h none; simp [m0, m1] at this
    have hne02 : m0 ≠ m2 := fun h ↦ by
      have := Finsupp.ext_iff.mp h (some 0); simp [m0, m2] at this
    have hne12 : m1 ≠ m2 := fun h ↦ by
      have := Finsupp.ext_iff.mp h none; simp [m1, m2] at this
    have h01 : (0 : Option (Fin 1) →₀ ℕ) ≠ m1 := hne01
    have h02 : (0 : Option (Fin 1) →₀ ℕ) ≠ m2 := hne02
    have h10 : m1 ≠ (0 : Option (Fin 1) →₀ ℕ) := hne01.symm
    have h20 : m2 ≠ (0 : Option (Fin 1) →₀ ℕ) := hne02.symm
    have hb_cases : b = 0 ∨ b = 1 ∨ b = 2 := by fin_cases b <;> simp
    rcases hb_cases with rfl | rfl | rfl
    · refine ⟨Xn - 1, ?_, ⟨?_, ?_⟩, ?_⟩
      · intro h0
        have := congrArg (MvPolynomial.eval (fun _ ↦ (0 : ℤ))) h0
        simp [Xn] at this
      · refine le_trans ?_ (by omega : 1 ≤ g)
        calc (Xn - 1).totalDegree
            ≤ max Xn.totalDegree (1 : MvPolynomial (Option (Fin 1)) ℤ).totalDegree :=
              MvPolynomial.totalDegree_sub _ _
          _ ≤ 1 := by simp [Xn]
      · have hle : ∑ a ∈ (Xn - 1).support, ((Xn - 1).coeff a).natAbs ≤
            ∑ a ∈ ({m1, m0} : Finset _), ((Xn - 1).coeff a).natAbs := by
          refine Finset.sum_le_sum_of_subset fun a ha ↦ ?_
          rw [MvPolynomial.mem_support_iff] at ha
          by_contra hnot
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          apply ha
          dsimp only [Xn]
          simp only [hsub_c, MvPolynomial.coeff_X, MvPolynomial.coeff_one]
          change (if m1 = a then (1 : ℤ) else 0) -
            (if (0 : Option (Fin 1) →₀ ℕ) = a then 1 else 0) = 0
          have h1 : m1 ≠ a := Ne.symm hnot.1
          have h2 : (0 : Option (Fin 1) →₀ ℕ) ≠ a := Ne.symm hnot.2
          simp [h1, h2]
        refine le_trans hle (le_trans ?_ hpow4)
        rw [Finset.sum_insert (by simp [hne01.symm]), Finset.sum_singleton]
        dsimp only [Xn]
        simp only [hsub_c, MvPolynomial.coeff_X, MvPolynomial.coeff_one]
        change ((if m1 = m1 then (1 : ℤ) else 0) -
            (if (0 : Option (Fin 1) →₀ ℕ) = m1 then 1 else 0)).natAbs +
          ((if m1 = 0 then (1 : ℤ) else 0) -
            (if (0 : Option (Fin 1) →₀ ℕ) = 0 then 1 else 0)).natAbs ≤ 4
        simp [h01, h10]
      · simp only [Xn, map_sub, map_one, aeval_X, Option.elim]
        exact sub_self 1
    · refine ⟨Xn - X0, ?_, ⟨?_, ?_⟩, ?_⟩
      · intro h0
        have := congrArg (MvPolynomial.eval (fun o : Option (Fin 1) ↦ o.elim (1 : ℤ) (fun _ ↦ 0)))
          h0
        simp [Xn, X0] at this
      · refine le_trans ?_ (by omega : 1 ≤ g)
        calc (Xn - X0).totalDegree ≤ max Xn.totalDegree X0.totalDegree :=
              MvPolynomial.totalDegree_sub _ _
          _ ≤ 1 := by simp [Xn, X0]
      · have hle : ∑ a ∈ (Xn - X0).support, ((Xn - X0).coeff a).natAbs ≤
            ∑ a ∈ ({m1, m2} : Finset _), ((Xn - X0).coeff a).natAbs := by
          refine Finset.sum_le_sum_of_subset fun a ha ↦ ?_
          rw [MvPolynomial.mem_support_iff] at ha
          by_contra hnot
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          apply ha
          dsimp only [Xn, X0]
          simp only [hsub_c, MvPolynomial.coeff_X]
          change (if m1 = a then (1 : ℤ) else 0) - (if m2 = a then 1 else 0) = 0
          have h1 : m1 ≠ a := Ne.symm hnot.1
          have h2 : m2 ≠ a := Ne.symm hnot.2
          simp [h1, h2]
        refine le_trans hle (le_trans ?_ hpow4)
        rw [Finset.sum_insert (by simp [hne12]), Finset.sum_singleton]
        dsimp only [Xn, X0]
        simp only [hsub_c, MvPolynomial.coeff_X]
        change ((if m1 = m1 then (1 : ℤ) else 0) - (if m2 = m1 then 1 else 0)).natAbs +
          ((if m1 = m2 then (1 : ℤ) else 0) - (if m2 = m2 then 1 else 0)).natAbs ≤ 4
        simp [hne12, hne12.symm]
      · have hxT0 : (![1, (RatFunc.X : RatFunc ℚ), 1 - RatFunc.X] ∘ ![1]) 0 =
            (RatFunc.X : RatFunc ℚ) := rfl
        simp only [Xn, X0, map_sub, aeval_X, Option.elim, hxT0]
        exact sub_self _
    · refine ⟨Xn + X0 - 1, ?_, ⟨?_, ?_⟩, ?_⟩
      · intro h0
        have := congrArg (MvPolynomial.eval (fun _ ↦ (0 : ℤ))) h0
        simp [Xn, X0] at this
      · refine le_trans ?_ (by omega : 1 ≤ g)
        calc (Xn + X0 - 1).totalDegree
            ≤ max (Xn + X0).totalDegree (1 : MvPolynomial (Option (Fin 1)) ℤ).totalDegree :=
              MvPolynomial.totalDegree_sub _ _
          _ ≤ max (max Xn.totalDegree X0.totalDegree) 0 :=
              max_le_max (MvPolynomial.totalDegree_add _ _) (by simp)
          _ ≤ 1 := by simp [Xn, X0]
      · let H2 : MvPolynomial (Option (Fin 1)) ℤ := Xn + X0 - 1
        have hle : ∑ a ∈ H2.support, (H2.coeff a).natAbs ≤
            ∑ a ∈ ({m0, m1, m2} : Finset _), (H2.coeff a).natAbs := by
          refine Finset.sum_le_sum_of_subset fun a ha ↦ ?_
          rw [MvPolynomial.mem_support_iff] at ha
          by_contra hnot
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          apply ha
          dsimp only [H2, Xn, X0]
          simp only [hsub_c, hadd_c, MvPolynomial.coeff_X, MvPolynomial.coeff_one]
          change (if m1 = a then (1 : ℤ) else 0) + (if m2 = a then 1 else 0) -
            (if (0 : Option (Fin 1) →₀ ℕ) = a then 1 else 0) = 0
          have h0 : (0 : Option (Fin 1) →₀ ℕ) ≠ a := Ne.symm hnot.1
          have h1 : m1 ≠ a := Ne.symm hnot.2.1
          have h2 : m2 ≠ a := Ne.symm hnot.2.2
          simp [h0, h1, h2]
        refine le_trans hle (le_trans ?_ hpow4)
        rw [Finset.sum_insert (by simp [hne01, hne02]),
          Finset.sum_insert (by simp [hne12]), Finset.sum_singleton]
        dsimp only [H2, Xn, X0]
        simp only [hsub_c, hadd_c, MvPolynomial.coeff_X, MvPolynomial.coeff_one]
        change ((if m1 = 0 then (1 : ℤ) else 0) + (if m2 = 0 then 1 else 0) -
            (if (0 : Option (Fin 1) →₀ ℕ) = 0 then 1 else 0)).natAbs +
          (((if m1 = m1 then (1 : ℤ) else 0) + (if m2 = m1 then 1 else 0) -
              (if (0 : Option (Fin 1) →₀ ℕ) = m1 then 1 else 0)).natAbs +
            ((if m1 = m2 then (1 : ℤ) else 0) + (if m2 = m2 then 1 else 0) -
              (if (0 : Option (Fin 1) →₀ ℕ) = m2 then 1 else 0)).natAbs) ≤ 4
        simp [h01, h02, h10, h20, hne12, hne12.symm]
      · have hv2 : (![1, (RatFunc.X : RatFunc ℚ), 1 - RatFunc.X] : Fin 3 → RatFunc ℚ) 2 =
            1 - RatFunc.X := rfl
        have hxT0 : (![1, (RatFunc.X : RatFunc ℚ), 1 - RatFunc.X] ∘ ![1]) 0 =
            (RatFunc.X : RatFunc ℚ) := rfl
        simp only [Xn, X0, map_sub, map_add, map_one, aeval_X, Option.elim, hv2, hxT0]
        ring

/-- Ring-homomorphism functoriality for `aeval` of `ℤ`-coefficients across arbitrary `Algebra ℤ`
instances, avoiding `Algebra ℤ` diamonds on `ℤ[X]` and `RatFunc ℚ`. -/
lemma ringHom_aeval_int {σ R₁ R₂ : Type*} [CommRing R₁] [Algebra ℤ R₁]
    [CommRing R₂] [Algebra ℤ R₂] (φ : R₁ →+* R₂) (u : σ → R₁) (P : MvPolynomial σ ℤ) :
    φ (aeval u P) = aeval (φ ∘ u) P :=
  @MvPolynomial.induction_on ℤ σ _ (fun Q ↦ φ (aeval u Q) = aeval (φ ∘ u) Q) P
    (fun z ↦ by simp)
    (fun p q hp hq ↦ by simp only [map_add, hp, hq])
    (fun p i ih ↦ by simp only [map_mul, aeval_X, Function.comp_apply, ih])

/-- Independence of `aeval` on `MvPolynomial σ ℤ` from the `Algebra ℤ R` instance. -/
lemma aeval_int_irrel {σ R : Type*} [CommRing R] (inst₁ inst₂ : Algebra ℤ R)
    (u : σ → R) (P : MvPolynomial σ ℤ) :
    @aeval ℤ R σ _ _ inst₁ u P = @aeval ℤ R σ _ _ inst₂ u P :=
  @ringHom_aeval_int σ R R _ inst₁ _ inst₂ (RingHom.id R) u P

/-- Every nonzero `abc` triple `a + b = c` (`c ≠ 0`) specializes `abcSite.x` to
`![1, a / c, b / c]`. -/
theorem abcSite_specialises {a b c : ℤ} (habc : a + b = c) (hc : c ≠ 0) :
    Specialises abcSite.x ![1, (a : ℚ) / c, (b : ℚ) / c] := by
  intro P hP
  have hc_q : (c : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc
  have hbc : 1 - (a : ℚ) / c = (b : ℚ) / c := by
    rw [one_sub_div hc_q]
    congr 1
    have : (a : ℚ) + b = c := by exact_mod_cast habc
    linarith
  let q : ℤ[X] := aeval (![1, Polynomial.X, 1 - Polynomial.X] : Fin 3 → ℤ[X]) P
  have hq_rf : algebraMap ℚ[X] (RatFunc ℚ) (q.map (Int.castRingHom ℚ)) = aeval abcSite.x P := by
    let φ : ℤ[X] →+* RatFunc ℚ :=
      (algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ))
    have h1 : algebraMap ℚ[X] (RatFunc ℚ) (q.map (Int.castRingHom ℚ)) =
        φ (aeval (![1, Polynomial.X, 1 - Polynomial.X] : Fin 3 → ℤ[X]) P) := rfl
    have h2 : (φ ∘ (![1, Polynomial.X, 1 - Polynomial.X] : Fin 3 → ℤ[X])) = abcSite.x := by
      funext i
      fin_cases i
      · simp [φ]
      · simp [φ, RatFunc.algebraMap_X]
      · simp [φ, RatFunc.algebraMap_X]
    rw [h1, ringHom_aeval_int, h2]
  have hP' : aeval abcSite.x P = 0 := (aeval_int_irrel _ _ abcSite.x P).trans hP
  have hq_map0 : q.map (Int.castRingHom ℚ) = 0 :=
    RatFunc.algebraMap_injective ℚ (by rw [hq_rf, hP', map_zero])
  have hq_eval : (q.map (Int.castRingHom ℚ)).eval ((a : ℚ) / c) =
      aeval ![1, (a : ℚ) / c, (b : ℚ) / c] P := by
    let ψ : ℤ[X] →+* ℚ :=
      (Polynomial.evalRingHom ((a : ℚ) / c)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ))
    have h1 : (q.map (Int.castRingHom ℚ)).eval ((a : ℚ) / c) =
        ψ (aeval (![1, Polynomial.X, 1 - Polynomial.X] : Fin 3 → ℤ[X]) P) := rfl
    have h2 : (ψ ∘ (![1, Polynomial.X, 1 - Polynomial.X] : Fin 3 → ℤ[X])) =
        (![1, (a : ℚ) / c, (b : ℚ) / c] : Fin 3 → ℚ) := by
      funext i
      fin_cases i <;> simp [ψ, hbc]
    rw [h1, ringHom_aeval_int, h2]
  rw [← hq_eval, hq_map0, Polynomial.eval_zero]

/-- `L¹` coefficient norm on `ℤ[X]`. -/
def polyL1 (r : ℤ[X]) : ℕ :=
  ∑ i ∈ r.support, (r.coeff i).natAbs

lemma polyL1_zero : polyL1 0 = 0 := by
  simp [polyL1]

lemma polyL1_add_le (r₁ r₂ : ℤ[X]) : polyL1 (r₁ + r₂) ≤ polyL1 r₁ + polyL1 r₂ := by
  classical
  calc ∑ i ∈ (r₁ + r₂).support, ((r₁ + r₂).coeff i).natAbs
      ≤ ∑ i ∈ r₁.support ∪ r₂.support, ((r₁ + r₂).coeff i).natAbs :=
        Finset.sum_le_sum_of_subset Polynomial.support_add
    _ ≤ ∑ i ∈ r₁.support ∪ r₂.support, ((r₁.coeff i).natAbs + (r₂.coeff i).natAbs) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [Polynomial.coeff_add]
        exact Int.natAbs_add_le _ _
    _ = (∑ i ∈ r₁.support ∪ r₂.support, (r₁.coeff i).natAbs) +
          ∑ i ∈ r₁.support ∪ r₂.support, (r₂.coeff i).natAbs := Finset.sum_add_distrib
    _ = polyL1 r₁ + polyL1 r₂ := by
        congr 1
        · exact (Finset.sum_subset Finset.subset_union_left fun i _ hi ↦ by
            rw [Polynomial.notMem_support_iff.mp hi]; rfl).symm
        · exact (Finset.sum_subset Finset.subset_union_right fun i _ hi ↦ by
            rw [Polynomial.notMem_support_iff.mp hi]; rfl).symm

lemma polyL1_neg (r : ℤ[X]) : polyL1 (-r) = polyL1 r := by
  unfold polyL1
  rw [Polynomial.support_neg]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

lemma polyL1_C_mul_le (z : ℤ) (r : ℤ[X]) :
    polyL1 (Polynomial.C z * r) ≤ z.natAbs * polyL1 r := by
  calc ∑ i ∈ (Polynomial.C z * r).support, ((Polynomial.C z * r).coeff i).natAbs
      ≤ ∑ i ∈ r.support, ((Polynomial.C z * r).coeff i).natAbs := by
        refine Finset.sum_le_sum_of_subset fun i hi ↦ ?_
        rw [Polynomial.mem_support_iff] at hi ⊢
        intro hr0
        apply hi
        rw [Polynomial.coeff_C_mul, hr0, mul_zero]
    _ = z.natAbs * polyL1 r := by
        unfold polyL1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Polynomial.coeff_C_mul, Int.natAbs_mul]

lemma polyL1_X_mul_le (r : ℤ[X]) : polyL1 (Polynomial.X * r) ≤ polyL1 r := by
  have hsub : (Polynomial.X * r).support ⊆ r.support.image (· + 1) := by
    intro i hi
    rw [Polynomial.mem_support_iff] at hi
    rcases i with _ | j
    · simp at hi
    · rw [Finset.mem_image]
      refine ⟨j, Polynomial.mem_support_iff.mpr ?_, rfl⟩
      simpa [Polynomial.coeff_X_mul] using hi
  calc polyL1 (Polynomial.X * r)
      ≤ ∑ i ∈ r.support.image (· + 1), ((Polynomial.X * r).coeff i).natAbs :=
        Finset.sum_le_sum_of_subset hsub
    _ = ∑ j ∈ r.support, ((Polynomial.X * r).coeff (j + 1)).natAbs :=
        Finset.sum_image fun a _ b _ h ↦ Nat.succ.inj h
    _ = polyL1 r := by
        unfold polyL1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Polynomial.coeff_X_mul]

lemma polyL1_X_pow_one_sub_X_pow (j k : ℕ) :
    polyL1 (Polynomial.X ^ j * (1 - Polynomial.X) ^ k) ≤ 2 ^ k := by
  have h1 : ∀ m : ℕ, polyL1 ((1 - Polynomial.X) ^ m) ≤ 2 ^ m := by
    intro m
    induction m with
    | zero =>
      have hsub : (1 : ℤ[X]).support ⊆ {0} := by
        intro i hi
        rw [Polynomial.mem_support_iff] at hi
        by_cases hi0 : i = 0
        · simp [hi0]
        · exfalso
          apply hi
          rw [← Polynomial.C_1, Polynomial.coeff_C]
          simp [hi0]
      calc polyL1 ((1 - Polynomial.X) ^ 0) = polyL1 1 := by simp
        _ ≤ ∑ i ∈ ({0} : Finset ℕ), ((1 : ℤ[X]).coeff i).natAbs :=
            Finset.sum_le_sum_of_subset hsub
        _ = 1 := by simp
    | succ m' ihm =>
      have hdecomp : (1 - (Polynomial.X : ℤ[X])) ^ (m' + 1) =
          (1 - Polynomial.X) ^ m' + (-(Polynomial.X * (1 - Polynomial.X) ^ m')) := by ring
      rw [hdecomp]
      calc polyL1 ((1 - Polynomial.X) ^ m' + -(Polynomial.X * (1 - Polynomial.X) ^ m'))
          ≤ polyL1 ((1 - Polynomial.X) ^ m') +
              polyL1 (-(Polynomial.X * (1 - Polynomial.X) ^ m')) := polyL1_add_le _ _
        _ = polyL1 ((1 - Polynomial.X) ^ m') +
              polyL1 (Polynomial.X * (1 - Polynomial.X) ^ m') := by rw [polyL1_neg]
        _ ≤ 2 ^ m' + 2 ^ m' := add_le_add ihm (le_trans (polyL1_X_mul_le _) ihm)
        _ = 2 ^ (m' + 1) := by ring
  have h2 : ∀ (m : ℕ) (r : ℤ[X]), polyL1 (Polynomial.X ^ m * r) ≤ polyL1 r := by
    intro m
    induction m with
    | zero => intro r; simp
    | succ m' ihm =>
      intro r
      rw [pow_succ', mul_assoc]
      exact le_trans (polyL1_X_mul_le _) (ihm r)
  exact le_trans (h2 j ((1 - Polynomial.X) ^ k)) (h1 k)

/-- **Bounded Rational-Root Equivalence on `abcSite`:** For every `Bounded g P` and coprime integer
triple `a + b = c` with `4^g < |c|`, `P` vanishes at `![1, a / c, b / c]` if and only if `P`
vanishes identically on the function-field site `abcSite`. -/
theorem abcSite_bounded_eval_zero_iff {g : ℕ} {P : MvPolynomial (Fin 3) ℤ}
    (hP : Bounded g P) {a b c : ℤ} (habc : a + b = c)
    (hgcd : Int.gcd a c = 1) (hc : (4 : ℤ) ^ g < |c|) :
    aeval ![1, (a : ℚ) / c, (b : ℚ) / c] P = 0 ↔ aeval abcSite.x P = 0 := by
  have hc_ne : c ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hc
    have : (0 : ℤ) < (4 : ℤ) ^ g := by positivity
    omega
  refine ⟨fun heval0 ↦ ?_,
    fun hsite0 ↦ abcSite_specialises habc hc_ne P ((aeval_int_irrel _ _ abcSite.x P).trans hsite0)⟩
  let q : ℤ[X] := aeval (![1, Polynomial.X, 1 - Polynomial.X] : Fin 3 → ℤ[X]) P
  have hq_rf : algebraMap ℚ[X] (RatFunc ℚ) (q.map (Int.castRingHom ℚ)) = aeval abcSite.x P := by
    let φ : ℤ[X] →+* RatFunc ℚ :=
      (algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ))
    have h1 : algebraMap ℚ[X] (RatFunc ℚ) (q.map (Int.castRingHom ℚ)) =
        φ (aeval (![1, Polynomial.X, 1 - Polynomial.X] : Fin 3 → ℤ[X]) P) := rfl
    have h2 : (φ ∘ (![1, Polynomial.X, 1 - Polynomial.X] : Fin 3 → ℤ[X])) = abcSite.x := by
      funext i
      fin_cases i
      · simp [φ]
      · simp [φ, RatFunc.algebraMap_X]
      · simp [φ, RatFunc.algebraMap_X]
    rw [h1, ringHom_aeval_int, h2]
  suffices hq0 : q = 0 by
    rw [← hq_rf, hq0, Polynomial.map_zero, map_zero]
  by_contra hq_ne
  have hq_sum : q =
      ∑ m ∈ P.support,
        Polynomial.C (P.coeff m) *
          (Polynomial.X ^ (m 1) * (1 - Polynomial.X) ^ (m 2)) := by
    change aeval ![1, Polynomial.X, 1 - Polynomial.X] P = _
    conv_lhs => rw [P.as_sum]
    simp only [map_sum, aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Fin.prod_univ_three]
    simp
  have hpolyL1_sum : ∀ (S : Finset (Fin 3 →₀ ℕ)) (f : (Fin 3 →₀ ℕ) → ℤ[X]),
      polyL1 (∑ m ∈ S, f m) ≤ ∑ m ∈ S, polyL1 (f m) := by
    intro S f
    classical
    induction S using Finset.induction_on with
    | empty => simp [polyL1_zero]
    | @insert m S' hm ih =>
      rw [Finset.sum_insert hm, Finset.sum_insert hm]
      exact le_trans (polyL1_add_le _ _) (Nat.add_le_add_left ih _)
  have hq_L1 : polyL1 q ≤ 4 ^ g := by
    rw [hq_sum]
    refine le_trans (hpolyL1_sum P.support _) ?_
    have hterm_le : ∀ m ∈ P.support,
        polyL1 (Polynomial.C (P.coeff m) *
          (Polynomial.X ^ (m 1) * (1 - Polynomial.X) ^ (m 2))) ≤
          (P.coeff m).natAbs * 2 ^ g := by
      intro m hm
      have hm_deg : m 2 ≤ g := by
        have htot : m.sum (fun _ k ↦ k) ≤ g := le_trans (MvPolynomial.le_totalDegree hm) hP.1
        have hle2 : m 2 ≤ m.sum (fun _ k ↦ k) := by
          by_cases hm2 : m 2 = 0
          · omega
          · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
              (Finsupp.mem_support_iff.mpr hm2)
        omega
      calc polyL1 (Polynomial.C (P.coeff m) *
            (Polynomial.X ^ (m 1) * (1 - Polynomial.X) ^ (m 2)))
          ≤ (P.coeff m).natAbs *
              polyL1 (Polynomial.X ^ (m 1) * (1 - Polynomial.X) ^ (m 2)) := polyL1_C_mul_le _ _
        _ ≤ (P.coeff m).natAbs * 2 ^ (m 2) :=
            Nat.mul_le_mul_left _ (polyL1_X_pow_one_sub_X_pow (m 1) (m 2))
        _ ≤ (P.coeff m).natAbs * 2 ^ g :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hm_deg)
    calc ∑ m ∈ P.support,
          polyL1 (Polynomial.C (P.coeff m) *
            (Polynomial.X ^ (m 1) * (1 - Polynomial.X) ^ (m 2)))
        ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * 2 ^ g := Finset.sum_le_sum hterm_le
      _ = (∑ m ∈ P.support, (P.coeff m).natAbs) * 2 ^ g := (Finset.sum_mul _ _ _).symm
      _ ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul_right _ hP.2
      _ = 4 ^ g := by rw [← mul_pow]; norm_num
  have hc_q : (c : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc_ne
  have hbc : 1 - (a : ℚ) / c = (b : ℚ) / c := by
    rw [one_sub_div hc_q]
    congr 1
    have : (a : ℚ) + b = c := by exact_mod_cast habc
    linarith
  have hq_eval0 : (q.map (Int.castRingHom ℚ)).eval ((a : ℚ) / c) = 0 := by
    let ψ : ℤ[X] →+* ℚ :=
      (Polynomial.evalRingHom ((a : ℚ) / c)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ))
    have h1 : (q.map (Int.castRingHom ℚ)).eval ((a : ℚ) / c) =
        ψ (aeval ![1, Polynomial.X, 1 - Polynomial.X] P) := rfl
    have h2 : ψ ∘ ![1, Polynomial.X, 1 - Polynomial.X] = ![1, (a : ℚ) / c, (b : ℚ) / c] := by
      funext i
      fin_cases i <;> simp [ψ, hbc]
    rw [h1, ringHom_aeval_int, h2, heval0]
  let d := q.natDegree
  have hlead_ne : q.coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq_ne
  have hlead_le : (q.coeff d).natAbs ≤ 4 ^ g := by
    refine le_trans ?_ hq_L1
    unfold polyL1
    exact Finset.single_le_sum (f := fun i ↦ (q.coeff i).natAbs) (fun _ _ ↦ Nat.zero_le _)
      (Polynomial.mem_support_iff.mpr hlead_ne)
  rcases Nat.eq_zero_or_pos d with hd0 | hd_pos
  · have hqC : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
    rw [hqC] at hq_eval0
    simp at hq_eval0
    rw [hd0] at hlead_ne
    exact hlead_ne hq_eval0
  · have hclear_q :
        (∑ i ∈ Finset.range (d + 1), (q.coeff i : ℚ) * (a : ℚ) ^ i * (c : ℚ) ^ (d - i)) = 0 := by
      have hdeg_le : (q.map (Int.castRingHom ℚ)).natDegree ≤ d := Polynomial.natDegree_map_le
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg_le)] at hq_eval0
      have hmul := congrArg (fun x : ℚ ↦ x * (c : ℚ) ^ d) hq_eval0
      simp only [zero_mul, Finset.sum_mul] at hmul
      rw [← hmul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [Polynomial.coeff_map, eq_intCast, div_pow]
      have hpow_split : (c : ℚ) ^ d = (c : ℚ) ^ i * (c : ℚ) ^ (d - i) := by
        rw [← pow_add, Nat.add_sub_of_le hi_le]
      have hci_ne : (c : ℚ) ^ i ≠ 0 := pow_ne_zero i hc_q
      rw [hpow_split]
      field_simp [hci_ne]
    have hclear : ∑ i ∈ Finset.range (d + 1), q.coeff i * a ^ i * c ^ (d - i) = 0 := by
      exact_mod_cast hclear_q
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one] at hclear
    have hdvd_sum : c ∣ ∑ i ∈ Finset.range d, q.coeff i * a ^ i * c ^ (d - i) := by
      refine Finset.dvd_sum fun i hi ↦ ?_
      have hi_lt : i < d := Finset.mem_range.mp hi
      have hsub_pos : d - i = (d - 1 - i) + 1 := by omega
      rw [hsub_pos, pow_succ]
      exact dvd_mul_of_dvd_right (dvd_mul_left c _) _
    have hdvd_top : c ∣ q.coeff d * a ^ d := by
      have hneg : q.coeff d * a ^ d =
          -(∑ i ∈ Finset.range d, q.coeff i * a ^ i * c ^ (d - i)) := by linarith
      rw [hneg]
      exact dvd_neg.mpr hdvd_sum
    have hcop : IsCoprime c (a ^ d) :=
      (Int.isCoprime_iff_gcd_eq_one.mpr (Int.gcd_comm c a ▸ hgcd)).pow_right
    have hdvd_lead : c ∣ q.coeff d := by
      rw [mul_comm] at hdvd_top
      exact hcop.dvd_of_dvd_mul_left hdvd_top
    have hc_le : c.natAbs ≤ (q.coeff d).natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hlead_ne) (Int.natAbs_dvd_natAbs.mpr hdvd_lead)
    have hc_le_4g : |c| ≤ (4 : ℤ) ^ g := by
      have h1 : (c.natAbs : ℤ) ≤ (4 : ℤ) ^ g := by exact_mod_cast le_trans hc_le hlead_le
      rwa [Int.natCast_natAbs] at h1
    omega

/-! ## Section 2: Unconditional Quadratic Fueter–Pólya & `[0, π/2]` Sector Deduction -/

/-- Exact `FueterPolyaConjecture.Arithmetic.Deduction.BinaryValues.PairingUnique` predicate. -/
def PairingUnique : Prop :=
  ∀ (f : MvPolynomial (Fin 2) ℝ) (e : ℕ × ℕ ≃ ℕ),
    (∀ x y : ℕ, eval ![(x : ℝ), (y : ℝ)] f = (e (x, y) : ℝ)) →
      2 * f = (X 0 + X 1) ^ 2 + 3 * X 0 + X 1 ∨ 2 * f = (X 0 + X 1) ^ 2 + X 0 + 3 * X 1

/-- Exact `PolynomialValues.Arithmetic.Deduction.AnySector.sector` closed polar sector. -/
def sector (s t : ℝ) : Set (ℝ × ℝ) :=
  {z | ∃ r θ : ℝ, 0 ≤ r ∧ s ≤ θ ∧ θ ≤ t ∧ z = (r * Real.cos θ, r * Real.sin θ)}

/-- Exact `PolynomialValues.Arithmetic.Deduction.AnySector.DegreeTwo` predicate. -/
def DegreeTwo : Prop :=
  ∀ (s t : ℝ) (f : MvPolynomial (Fin 2) ℝ), s < t →
    Set.BijOn (fun z : ℤ × ℤ ↦ eval ![(z.1 : ℝ), (z.2 : ℝ)] f)
      {z | ((z.1 : ℝ), (z.2 : ℝ)) ∈ sector s t}
      (Set.range (Nat.cast : ℕ → ℝ)) → f.totalDegree = 2

/-- Integer twice-quadratic form `a x^2 + 2 B₀ x y + c y^2 + d x + e' y + 2 F₀`. -/
def quadFormInt (a B₀ c d e' F₀ x y : ℤ) : ℤ :=
  a * x ^ 2 + 2 * B₀ * x * y + c * y ^ 2 + d * x + e' * y + 2 * F₀

lemma quintic_nonneg_of_large {K₅ : ℤ} (hK₅ : 1 ≤ K₅) (A₄ A₃ A₂ A₁ A₀ : ℤ) :
    ∃ M₀ : ℤ, 1 ≤ M₀ ∧ ∀ M : ℤ, M₀ ≤ M →
      0 ≤ 4 * K₅ * M ^ 5 + A₄ * M ^ 4 + A₃ * M ^ 3 + A₂ * M ^ 2 + A₁ * M + A₀ := by
  let B : ℤ := |A₄| + |A₃| + |A₂| + |A₁| + |A₀| + 1
  have hB1 : 1 ≤ B := by
    have : 0 ≤ |A₄| + |A₃| + |A₂| + |A₁| + |A₀| := by positivity
    dsimp [B]; omega
  refine ⟨B, hB1, fun M hM ↦ ?_⟩
  have hM1 : 1 ≤ M := le_trans hB1 hM
  have hp1 : M ≤ M ^ 2 := by nlinarith
  have hp2 : M ^ 2 ≤ M ^ 3 := by nlinarith
  have hp3 : M ^ 3 ≤ M ^ 4 := by nlinarith
  have hp4 : B * M ^ 4 ≤ M ^ 5 := by
    have : B * M ^ 4 ≤ M * M ^ 4 := mul_le_mul_of_nonneg_right hM (by positivity)
    linarith [show M * M ^ 4 = M ^ 5 by ring]
  have hK : 4 * M ^ 5 ≤ 4 * K₅ * M ^ 5 := by
    have hM5 : 0 ≤ M ^ 5 := by positivity
    nlinarith
  have h4 : -(|A₄| * M ^ 4) ≤ A₄ * M ^ 4 := by
    have := neg_abs_le A₄; nlinarith [show (0 : ℤ) ≤ M ^ 4 by positivity]
  have h3 : -(|A₃| * M ^ 4) ≤ A₃ * M ^ 3 := by
    have := neg_abs_le A₃
    have hle : |A₃| * M ^ 3 ≤ |A₃| * M ^ 4 := mul_le_mul_of_nonneg_left hp3 (abs_nonneg _)
    nlinarith [show (0 : ℤ) ≤ M ^ 3 by positivity]
  have h2 : -(|A₂| * M ^ 4) ≤ A₂ * M ^ 2 := by
    have := neg_abs_le A₂
    have hle : |A₂| * M ^ 2 ≤ |A₂| * M ^ 4 :=
      mul_le_mul_of_nonneg_left (le_trans hp2 hp3) (abs_nonneg _)
    nlinarith [show (0 : ℤ) ≤ M ^ 2 by positivity]
  have h1 : -(|A₁| * M ^ 4) ≤ A₁ * M := by
    have := neg_abs_le A₁
    have hle : |A₁| * M ≤ |A₁| * M ^ 4 :=
      mul_le_mul_of_nonneg_left (le_trans hp1 (le_trans hp2 hp3)) (abs_nonneg _)
    nlinarith
  have h0 : -(|A₀| * M ^ 4) ≤ A₀ := by
    have := neg_abs_le A₀
    have hM4 : 1 ≤ M ^ 4 := by nlinarith
    have hle : |A₀| * 1 ≤ |A₀| * M ^ 4 := mul_le_mul_of_nonneg_left hM4 (abs_nonneg _)
    linarith
  dsimp [B] at hp4
  nlinarith

lemma quartic_ne_zero_of_large (B₄ B₃ B₁ B₀ : ℤ) (hlead : B₄ ≠ 0 ∨ B₃ ≠ 0) :
    ∃ M₀ : ℤ, 1 ≤ M₀ ∧ ∀ M : ℤ, M₀ ≤ M →
      B₄ * M ^ 4 + B₃ * M ^ 3 + B₁ * M + B₀ ≠ 0 := by
  let K : ℤ := |B₃| + |B₁| + |B₀| + 2
  have hK1 : 1 ≤ K := by
    have : 0 ≤ |B₃| + |B₁| + |B₀| := by positivity
    dsimp [K]; omega
  refine ⟨K, hK1, fun M hM hzero ↦ ?_⟩
  have hM1 : 1 ≤ M := le_trans hK1 hM
  have hp1 : M ≤ M ^ 2 := by nlinarith
  have hp2 : M ^ 2 ≤ M ^ 3 := by nlinarith
  have h1_ub : B₁ * M ≤ |B₁| * M ^ 2 := by
    have := le_abs_self B₁
    have := mul_le_mul_of_nonneg_left hp1 (abs_nonneg B₁)
    nlinarith
  have h1_lb : -(|B₁| * M ^ 2) ≤ B₁ * M := by
    have := neg_abs_le B₁
    have := mul_le_mul_of_nonneg_left hp1 (abs_nonneg B₁)
    nlinarith
  have h0_ub : B₀ ≤ |B₀| * M ^ 2 := by
    have := le_abs_self B₀
    have hM2 : 1 ≤ M ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_left hM2 (abs_nonneg B₀)
    linarith
  have h0_lb : -(|B₀| * M ^ 2) ≤ B₀ := by
    have := neg_abs_le B₀
    have hM2 : 1 ≤ M ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_left hM2 (abs_nonneg B₀)
    linarith
  by_cases hB4 : B₄ = 0
  · rcases hlead with h4 | hB3
    · exact h4 hB4
    · rw [hB4, zero_mul, zero_add] at hzero
      have hKM2 : K * M ^ 2 ≤ M ^ 3 := by
        have := mul_le_mul_of_nonneg_right hM (by positivity : 0 ≤ M ^ 2)
        linarith [show M * M ^ 2 = M ^ 3 by ring]
      have hM2_pos : 1 ≤ M ^ 2 := by nlinarith
      dsimp [K] at hKM2
      rcases lt_or_gt_of_ne hB3 with hneg | hpos
      · have : B₃ * M ^ 3 ≤ -1 * M ^ 3 :=
          mul_le_mul_of_nonneg_right (by omega) (by positivity)
        nlinarith [abs_nonneg B₃]
      · have : 1 * M ^ 3 ≤ B₃ * M ^ 3 :=
          mul_le_mul_of_nonneg_right (by omega) (by positivity)
        nlinarith [abs_nonneg B₃]
  · have hKM3 : K * M ^ 3 ≤ M ^ 4 := by
      have := mul_le_mul_of_nonneg_right hM (by positivity : 0 ≤ M ^ 3)
      linarith [show M * M ^ 3 = M ^ 4 by ring]
    have h3_ub : B₃ * M ^ 3 ≤ |B₃| * M ^ 3 :=
      mul_le_mul_of_nonneg_right (le_abs_self B₃) (by positivity)
    have h3_lb : -(|B₃| * M ^ 3) ≤ B₃ * M ^ 3 := by
      have := mul_le_mul_of_nonneg_right (neg_abs_le B₃) (by positivity : 0 ≤ M ^ 3)
      linarith
    have h1_ub3 : |B₁| * M ^ 2 ≤ |B₁| * M ^ 3 :=
      mul_le_mul_of_nonneg_left hp2 (abs_nonneg B₁)
    have h0_ub3 : |B₀| * M ^ 2 ≤ |B₀| * M ^ 3 :=
      mul_le_mul_of_nonneg_left hp2 (abs_nonneg B₀)
    have hM3_pos : 1 ≤ M ^ 3 := by nlinarith
    dsimp [K] at hKM3
    rcases lt_or_gt_of_ne hB4 with hneg | hpos
    · have : B₄ * M ^ 4 ≤ -1 * M ^ 4 :=
        mul_le_mul_of_nonneg_right (by omega) (by positivity)
      nlinarith
    · have : 1 * M ^ 4 ≤ B₄ * M ^ 4 :=
        mul_le_mul_of_nonneg_right (by omega) (by positivity)
      nlinarith

/-- Finite-difference integrality of `2 * f` for any degree-`≤ 2` polynomial `f` mapping `ℕ²` into
`ℕ` via `e`. -/
lemma mvPoly_fin2_deg2_eq_quadForm (f : MvPolynomial (Fin 2) ℝ) (hf_deg : f.totalDegree ≤ 2)
    (e : ℕ × ℕ ≃ ℕ) (he : ∀ x y : ℕ, eval ![(x : ℝ), (y : ℝ)] f = (e (x, y) : ℝ)) :
    ∃ a B₀ c d e' F₀ : ℤ,
      (∀ x y : ℕ, quadFormInt a B₀ c d e' F₀ x y = 2 * (e (x, y) : ℤ)) ∧
      2 * f = C (a : ℝ) * X 0 ^ 2 + 2 * C (B₀ : ℝ) * X 0 * X 1 + C (c : ℝ) * X 1 ^ 2 +
        C (d : ℝ) * X 0 + C (e' : ℝ) * X 1 + 2 * C (F₀ : ℝ) := by
  let m00 : Fin 2 →₀ ℕ := 0
  let m10 : Fin 2 →₀ ℕ := Finsupp.single 0 1
  let m01 : Fin 2 →₀ ℕ := Finsupp.single 1 1
  let m20 : Fin 2 →₀ ℕ := Finsupp.single 0 2
  let m11 : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  let m02 : Fin 2 →₀ ℕ := Finsupp.single 1 2
  have hf_expand : f =
      C (f.coeff m20) * X 0 ^ 2 + C (f.coeff m11) * X 0 * X 1 +
        C (f.coeff m02) * X 1 ^ 2 + C (f.coeff m10) * X 0 +
        C (f.coeff m01) * X 1 + C (f.coeff m00) := by
    have hmon_eq : ∀ (a b : ℕ),
        ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ a * X 1 ^ b) =
          monomial (Finsupp.single 0 a + Finsupp.single 1 b) 1 := by
      intro a b
      rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
    have hrhs :
        C (f.coeff m20) * X 0 ^ 2 + C (f.coeff m11) * X 0 * X 1 +
          C (f.coeff m02) * X 1 ^ 2 + C (f.coeff m10) * X 0 +
          C (f.coeff m01) * X 1 + C (f.coeff m00) =
        monomial m20 (f.coeff m20) + monomial m11 (f.coeff m11) +
          monomial m02 (f.coeff m02) + monomial m10 (f.coeff m10) +
          monomial m01 (f.coeff m01) + monomial m00 (f.coeff m00) := by
      have h20 := hmon_eq 2 0; simp at h20
      have h11 := hmon_eq 1 1; simp at h11
      have h02 := hmon_eq 0 2; simp at h02
      rw [mul_assoc (C (f.coeff m11)), h20, h11, h02, X, X,
        C_mul_monomial, C_mul_monomial, C_mul_monomial, C_mul_monomial, C_mul_monomial,
        mul_one, mul_one, mul_one, mul_one, mul_one]
      rfl
    rw [hrhs]
    ext m
    have hadd : ∀ (p q : MvPolynomial (Fin 2) ℝ), (p + q).coeff m = p.coeff m + q.coeff m :=
      fun _ _ ↦ rfl
    simp only [hadd, coeff_monomial]
    have hne : ∀ (u v : Fin 2 →₀ ℕ), (u 0 ≠ v 0 ∨ u 1 ≠ v 1) → u ≠ v := by
      intro u v hor h
      rcases hor with h0 | h1
      · exact h0 (Finsupp.ext_iff.mp h 0)
      · exact h1 (Finsupp.ext_iff.mp h 1)
    by_cases hm_deg : m 0 + m 1 ≤ 2
    · have hm_cases : m = m20 ∨ m = m11 ∨ m = m02 ∨ m = m10 ∨ m = m01 ∨ m = m00 := by
        rcases (by omega :
            (m 0 = 2 ∧ m 1 = 0) ∨ (m 0 = 1 ∧ m 1 = 1) ∨ (m 0 = 0 ∧ m 1 = 2) ∨
            (m 0 = 1 ∧ m 1 = 0) ∨ (m 0 = 0 ∧ m 1 = 1) ∨ (m 0 = 0 ∧ m 1 = 0)) with
          ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
        · left; ext i; fin_cases i <;> simp [m20, h0, h1]
        · right; left; ext i; fin_cases i <;> simp [m11, h0, h1]
        · right; right; left; ext i; fin_cases i <;> simp [m02, h0, h1]
        · right; right; right; left; ext i; fin_cases i <;> simp [m10, h0, h1]
        · right; right; right; right; left; ext i; fin_cases i <;> simp [m01, h0, h1]
        · right; right; right; right; right; ext i; fin_cases i <;> simp [m00, h0, h1]
      rcases hm_cases with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [m00, m10, m01, m20, m11, m02, Finsupp.ext_iff, Fin.forall_fin_two]
    · have hnot : m ∉ f.support := by
        intro hs
        have htot : m.sum (fun _ k ↦ k) ≤ 2 := le_trans (le_totalDegree hs) hf_deg
        have hsum2 : m.sum (fun _ k ↦ k) = m 0 + m 1 := by
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
        omega
      rw [notMem_support_iff.mp hnot]
      have h1 : m20 ≠ m := hne _ _ (by simp [m20]; omega)
      have h2 : m11 ≠ m := hne _ _ (by simp [m11]; omega)
      have h3 : m02 ≠ m := hne _ _ (by simp [m02]; omega)
      have h4 : m10 ≠ m := hne _ _ (by simp [m10]; omega)
      have h5 : m01 ≠ m := hne _ _ (by simp [m01]; omega)
      have h6 : m00 ≠ m := hne _ _ (by simp [m00]; omega)
      simp [h1, h2, h3, h4, h5, h6]
  let F₀ : ℤ := (e (0, 0) : ℤ)
  let a : ℤ := (e (2, 0) : ℤ) - 2 * (e (1, 0) : ℤ) + (e (0, 0) : ℤ)
  let c : ℤ := (e (0, 2) : ℤ) - 2 * (e (0, 1) : ℤ) + (e (0, 0) : ℤ)
  let d : ℤ := 2 * ((e (1, 0) : ℤ) - (e (0, 0) : ℤ)) - a
  let e' : ℤ := 2 * ((e (0, 1) : ℤ) - (e (0, 0) : ℤ)) - c
  let B₀ : ℤ := (e (1, 1) : ℤ) - (e (1, 0) : ℤ) - (e (0, 1) : ℤ) + (e (0, 0) : ℤ)
  have heval_real : ∀ x y : ℕ,
      (e (x, y) : ℝ) =
        f.coeff m20 * (x : ℝ) ^ 2 + f.coeff m11 * (x : ℝ) * (y : ℝ) +
          f.coeff m02 * (y : ℝ) ^ 2 + f.coeff m10 * (x : ℝ) +
          f.coeff m01 * (y : ℝ) + f.coeff m00 := by
    intro x y
    rw [← he x y]
    conv_lhs => rw [hf_expand]
    simp
  have hc00 : f.coeff m00 = (F₀ : ℝ) := by
    have h00 := heval_real 0 0; simp [F₀] at h00 ⊢; linarith
  have hc20 : 2 * f.coeff m20 = (a : ℝ) := by
    have h00 := heval_real 0 0; have h10 := heval_real 1 0; have h20 := heval_real 2 0
    simp [a] at h00 h10 h20 ⊢; linarith
  have hc02 : 2 * f.coeff m02 = (c : ℝ) := by
    have h00 := heval_real 0 0; have h01 := heval_real 0 1; have h02 := heval_real 0 2
    simp [c] at h00 h01 h02 ⊢; linarith
  have hc10 : 2 * f.coeff m10 = (d : ℝ) := by
    have h00 := heval_real 0 0; have h10 := heval_real 1 0; have h20 := heval_real 2 0
    simp [d, a] at h00 h10 h20 ⊢; linarith
  have hc01 : 2 * f.coeff m01 = (e' : ℝ) := by
    have h00 := heval_real 0 0; have h01 := heval_real 0 1; have h02 := heval_real 0 2
    simp [e', c] at h00 h01 h02 ⊢; linarith
  have hc11 : f.coeff m11 = (B₀ : ℝ) := by
    have h00 := heval_real 0 0; have h10 := heval_real 1 0
    have h01 := heval_real 0 1; have h11 := heval_real 1 1
    simp [B₀] at h00 h10 h01 h11 ⊢; linarith
  refine ⟨a, B₀, c, d, e', F₀, fun x y ↦ ?_, ?_⟩
  · have hreal : (quadFormInt a B₀ c d e' F₀ x y : ℝ) = (2 * (e (x, y) : ℤ) : ℝ) := by
      simp only [quadFormInt, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
        Int.cast_natCast]
      rw [← hc20, ← hc11, ← hc02, ← hc10, ← hc01, ← hc00, heval_real x y]
      ring
    exact_mod_cast hreal
  · conv_lhs => rw [hf_expand]
    rw [← hc20, ← hc11, ← hc02, ← hc10, ← hc01, ← hc00]
    simp only [map_mul, map_ofNat]
    ring

/-- Nonnegativity and injectivity of `quadFormInt` on `ℕ²` force `1 ≤ a` and `1 ≤ c`. -/
lemma quadFormInt_pos_lead {a B₀ c d e' F₀ : ℤ}
    (hQ_nn : ∀ x y : ℕ, 0 ≤ quadFormInt a B₀ c d e' F₀ x y)
    (hQ_inj : ∀ {x₁ y₁ x₂ y₂ : ℕ},
      quadFormInt a B₀ c d e' F₀ x₁ y₁ = quadFormInt a B₀ c d e' F₀ x₂ y₂ →
        x₁ = x₂ ∧ y₁ = y₂) :
    1 ≤ a ∧ 1 ≤ c := by
  have ha_nn : 0 ≤ a := by
    by_contra hlt
    let x : ℕ := 2 * d.natAbs + 2 * F₀.natAbs + 2
    have hnn := hQ_nn x 0
    unfold quadFormInt at hnn
    push_cast at hnn
    have hd_le : d * (x : ℤ) ≤ |d| * (x : ℤ) :=
      mul_le_mul_of_nonneg_right (le_abs_self d) (by positivity)
    have hF_le : F₀ ≤ |F₀| := le_abs_self F₀
    have hx_eq : (x : ℤ) = 2 * |d| + 2 * |F₀| + 2 := by simp [x]
    nlinarith [abs_nonneg d, abs_nonneg F₀]
  have hc_nn : 0 ≤ c := by
    by_contra hlt
    let y : ℕ := 2 * e'.natAbs + 2 * F₀.natAbs + 2
    have hnn := hQ_nn 0 y
    unfold quadFormInt at hnn
    push_cast at hnn
    have he_le : e' * (y : ℤ) ≤ |e'| * (y : ℤ) :=
      mul_le_mul_of_nonneg_right (le_abs_self e') (by positivity)
    have hF_le : F₀ ≤ |F₀| := le_abs_self F₀
    have hy_eq : (y : ℤ) = 2 * |e'| + 2 * |F₀| + 2 := by simp [y]
    nlinarith [abs_nonneg e', abs_nonneg F₀]
  refine ⟨?_, ?_⟩
  · by_contra hle0
    have ha0 : a = 0 := by omega
    have hd_pos : 1 ≤ d := by
      by_contra hd0
      rcases (by omega : d = 0 ∨ d ≤ -1) with hd_z | hd_neg
      · have h01 : quadFormInt a B₀ c d e' F₀ (0 : ℕ) (0 : ℕ) =
            quadFormInt a B₀ c d e' F₀ (1 : ℕ) (0 : ℕ) := by
          unfold quadFormInt; rw [ha0, hd_z]; ring
        exact absurd (hQ_inj h01).1 (by omega)
      · let x : ℕ := 2 * F₀.natAbs + 2
        have hnn := hQ_nn x 0
        unfold quadFormInt at hnn
        push_cast at hnn
        rw [ha0] at hnn
        have hF_le : F₀ ≤ |F₀| := le_abs_self F₀
        have hx_eq : (x : ℤ) = 2 * |F₀| + 2 := by simp [x]
        nlinarith [abs_nonneg F₀]
    have hB_nn : 0 ≤ B₀ := by
      by_contra hB_neg
      let y : ℕ := d.natAbs + 2
      have hslope_neg : 2 * B₀ * (y : ℤ) + d ≤ -1 := by
        have hd_le : d ≤ |d| := le_abs_self d
        have hy_eq : (y : ℤ) = |d| + 2 := by simp [y]
        nlinarith [abs_nonneg d]
      let C_y : ℤ := c * (y : ℤ) ^ 2 + e' * (y : ℤ) + 2 * F₀
      let x : ℕ := C_y.natAbs + 2
      have hnn := hQ_nn x y
      have hQ_lin : quadFormInt a B₀ c d e' F₀ x y = (2 * B₀ * (y : ℤ) + d) * (x : ℤ) + C_y := by
        unfold quadFormInt; rw [ha0]; ring
      rw [hQ_lin] at hnn
      have hC_le : C_y ≤ |C_y| := le_abs_self C_y
      have hx_eq : (x : ℤ) = |C_y| + 2 := by simp [x]
      nlinarith [abs_nonneg C_y]
    let x₁ : ℕ := 2 * e'.natAbs + 1
    let y₁ : ℕ := 2 * d.toNat
    have hy₁_cast : (y₁ : ℤ) = 2 * d := by
      simp [y₁, Int.toNat_of_nonneg (by omega : 0 ≤ d)]
    let x₀_int : ℤ := (4 * B₀ + 1) * (x₁ : ℤ) + 4 * c * d + 2 * e'
    have hx₀_nn : 0 ≤ x₀_int := by
      have he_ge : -|e'| ≤ e' := neg_abs_le e'
      have hx₁_eq : (x₁ : ℤ) = 2 * |e'| + 1 := by simp [x₁]
      dsimp [x₀_int]
      nlinarith [abs_nonneg e']
    let x₀ : ℕ := x₀_int.toNat
    have hx₀_cast : (x₀ : ℤ) = x₀_int := Int.toNat_of_nonneg hx₀_nn
    have hcoll : quadFormInt a B₀ c d e' F₀ x₀ (0 : ℕ) = quadFormInt a B₀ c d e' F₀ x₁ y₁ := by
      unfold quadFormInt
      push_cast
      rw [ha0, hy₁_cast, hx₀_cast]
      dsimp [x₀_int]
      ring
    have hy_ne : (0 : ℕ) ≠ y₁ := by dsimp [y₁]; omega
    exact hy_ne (hQ_inj hcoll).2
  · by_contra hle0
    have hc0 : c = 0 := by omega
    have he_pos : 1 ≤ e' := by
      by_contra he0
      rcases (by omega : e' = 0 ∨ e' ≤ -1) with he_z | he_neg
      · have h01 : quadFormInt a B₀ c d e' F₀ (0 : ℕ) (0 : ℕ) =
            quadFormInt a B₀ c d e' F₀ (0 : ℕ) (1 : ℕ) := by
          unfold quadFormInt; rw [hc0, he_z]; ring
        exact absurd (hQ_inj h01).2 (by omega)
      · let y : ℕ := 2 * F₀.natAbs + 2
        have hnn := hQ_nn 0 y
        unfold quadFormInt at hnn
        push_cast at hnn
        rw [hc0] at hnn
        have hF_le : F₀ ≤ |F₀| := le_abs_self F₀
        have hy_eq : (y : ℤ) = 2 * |F₀| + 2 := by simp [y]
        nlinarith [abs_nonneg F₀]
    have hB_nn : 0 ≤ B₀ := by
      by_contra hB_neg
      let x : ℕ := e'.natAbs + 2
      have hslope_neg : 2 * B₀ * (x : ℤ) + e' ≤ -1 := by
        have he_le : e' ≤ |e'| := le_abs_self e'
        have hx_eq : (x : ℤ) = |e'| + 2 := by simp [x]
        nlinarith [abs_nonneg e']
      let C_x : ℤ := a * (x : ℤ) ^ 2 + d * (x : ℤ) + 2 * F₀
      let y : ℕ := C_x.natAbs + 2
      have hnn := hQ_nn x y
      have hQ_lin : quadFormInt a B₀ c d e' F₀ x y = (2 * B₀ * (x : ℤ) + e') * (y : ℤ) + C_x := by
        unfold quadFormInt; rw [hc0]; ring
      rw [hQ_lin] at hnn
      have hC_le : C_x ≤ |C_x| := le_abs_self C_x
      have hy_eq : (y : ℤ) = |C_x| + 2 := by simp [y]
      nlinarith [abs_nonneg C_x]
    let y₁ : ℕ := 2 * d.natAbs + 1
    let x₁ : ℕ := 2 * e'.toNat
    have hx₁_cast : (x₁ : ℤ) = 2 * e' := by
      simp [x₁, Int.toNat_of_nonneg (by omega : 0 ≤ e')]
    let y₀_int : ℤ := (4 * B₀ + 1) * (y₁ : ℤ) + 4 * a * e' + 2 * d
    have hy₀_nn : 0 ≤ y₀_int := by
      have hd_ge : -|d| ≤ d := neg_abs_le d
      have hy₁_eq : (y₁ : ℤ) = 2 * |d| + 1 := by simp [y₁]
      dsimp [y₀_int]
      nlinarith [abs_nonneg d]
    let y₀ : ℕ := y₀_int.toNat
    have hy₀_cast : (y₀ : ℤ) = y₀_int := Int.toNat_of_nonneg hy₀_nn
    have hcoll : quadFormInt a B₀ c d e' F₀ (0 : ℕ) y₀ = quadFormInt a B₀ c d e' F₀ x₁ y₁ := by
      unfold quadFormInt
      push_cast
      rw [hc0, hx₁_cast, hy₀_cast]
      dsimp [y₀_int]
      ring
    have hx_ne : (0 : ℕ) ≠ x₁ := by dsimp [x₁]; omega
    exact hx_ne (hQ_inj hcoll).1

/-- Completed-square difference identity for `4 * Δ^2 * (Q x₁ y₁ - Q x₂ y₂)`. -/
lemma quadFormInt_completed_diff (a B₀ c d e' F₀ x₁ y₁ x₂ y₂ : ℤ) :
    4 * (a * c - B₀ ^ 2) ^ 2 *
        (quadFormInt a B₀ c d e' F₀ x₁ y₁ - quadFormInt a B₀ c d e' F₀ x₂ y₂) =
      (a * (2 * (a * c - B₀ ^ 2) * x₁ + (c * d - B₀ * e')) ^ 2 +
        2 * B₀ * (2 * (a * c - B₀ ^ 2) * x₁ + (c * d - B₀ * e')) *
          (2 * (a * c - B₀ ^ 2) * y₁ + (-B₀ * d + a * e')) +
        c * (2 * (a * c - B₀ ^ 2) * y₁ + (-B₀ * d + a * e')) ^ 2) -
      (a * (2 * (a * c - B₀ ^ 2) * x₂ + (c * d - B₀ * e')) ^ 2 +
        2 * B₀ * (2 * (a * c - B₀ ^ 2) * x₂ + (c * d - B₀ * e')) *
          (2 * (a * c - B₀ ^ 2) * y₂ + (-B₀ * d + a * e')) +
        c * (2 * (a * c - B₀ ^ 2) * y₂ + (-B₀ * d + a * e')) ^ 2) := by
  unfold quadFormInt
  ring

/-- Polynomial Cayley-rotation identity: for any `Δ ≠ 0`, `quadFormInt` collides at the explicit
degree-5 polynomial family `(x₁(M), y₁(M))` and `(x₂(M), y₂(M))`. -/
lemma quadFormInt_cayley_collision (a B₀ c d e' F₀ : ℤ) (hΔ_ne : a * c - B₀ ^ 2 ≠ 0)
    (Δ C₁ C₂ M : ℤ) (hΔ : Δ = a * c - B₀ ^ 2)
    (hC₁ : C₁ = c * d - B₀ * e') (hC₂ : C₂ = -B₀ * d + a * e') :
    let m := Δ * M
    let r := 2 * Δ * m + 1
    let W := 2 * Δ * m ^ 2 + 2 * m + 2 * Δ ^ 2
    let D := 1 + 2 * Δ * W
    let WU := 2 * Δ * m ^ 2 + 2 * m - 2 * Δ ^ 2
    let p := M ^ 3
    let P₁ := C₁ + 2 * Δ * p
    let P₂ := C₂ + 2 * Δ * p
    let x₁ := C₁ * W + p * D
    let y₁ := C₂ * W + p * D
    let x₂ := p + (WU + 2 * B₀ * r) * P₁ + 2 * c * r * P₂
    let y₂ := p - 2 * a * r * P₁ + (WU - 2 * B₀ * r) * P₂
    x₁ = 4 * Δ ^ 4 * M ^ 5 + (4 * Δ ^ 2) * M ^ 4 + (4 * Δ ^ 3 + 1) * M ^ 3 +
        (2 * C₁ * Δ ^ 3) * M ^ 2 + (2 * C₁ * Δ) * M + 2 * C₁ * Δ ^ 2 ∧
      y₁ = 4 * Δ ^ 4 * M ^ 5 + (4 * Δ ^ 2) * M ^ 4 + (4 * Δ ^ 3 + 1) * M ^ 3 +
        (2 * C₂ * Δ ^ 3) * M ^ 2 + (2 * C₂ * Δ) * M + 2 * C₂ * Δ ^ 2 ∧
      x₂ = 4 * Δ ^ 4 * M ^ 5 +
        (4 * Δ ^ 2 + 8 * B₀ * Δ ^ 3 + 8 * c * Δ ^ 3) * M ^ 4 +
        (-4 * Δ ^ 3 + 4 * B₀ * Δ + 4 * c * Δ + 1) * M ^ 3 +
        (2 * C₁ * Δ ^ 3) * M ^ 2 +
        (2 * C₁ * Δ + 4 * B₀ * C₁ * Δ ^ 2 + 4 * c * C₂ * Δ ^ 2) * M +
        (-2 * C₁ * Δ ^ 2 + 2 * B₀ * C₁ + 2 * c * C₂) ∧
      y₂ = 4 * Δ ^ 4 * M ^ 5 +
        (4 * Δ ^ 2 - 8 * a * Δ ^ 3 - 8 * B₀ * Δ ^ 3) * M ^ 4 +
        (-4 * Δ ^ 3 - 4 * a * Δ - 4 * B₀ * Δ + 1) * M ^ 3 +
        (2 * C₂ * Δ ^ 3) * M ^ 2 +
        (2 * C₂ * Δ - 4 * a * C₁ * Δ ^ 2 - 4 * B₀ * C₂ * Δ ^ 2) * M +
        (-2 * C₂ * Δ ^ 2 - 2 * a * C₁ - 2 * B₀ * C₂) ∧
      x₂ - x₁ = (8 * (B₀ + c) * Δ ^ 3) * M ^ 4 + (-8 * Δ ^ 3 + 4 * (B₀ + c) * Δ) * M ^ 3 +
        (4 * (B₀ * C₁ + c * C₂) * Δ ^ 2) * M +
        (-4 * C₁ * Δ ^ 2 + 2 * B₀ * C₁ + 2 * c * C₂) ∧
      quadFormInt a B₀ c d e' F₀ x₁ y₁ = quadFormInt a B₀ c d e' F₀ x₂ y₂ := by
  intro m r W D WU p P₁ P₂ x₁ y₁ x₂ y₂
  refine ⟨by dsimp [x₁, D, W, m, p]; ring,
    by dsimp [y₁, D, W, m, p]; ring,
    by dsimp [x₂, WU, r, m, P₁, P₂, p]; ring,
    by dsimp [y₂, WU, r, m, P₁, P₂, p]; ring,
    by dsimp [x₁, x₂, D, W, WU, r, m, P₁, P₂, p]; ring, ?_⟩
  let U : ℤ := 1 + 2 * Δ * WU
  let V : ℤ := 4 * Δ * r
  have hX₁ : 2 * Δ * x₁ + C₁ = D * P₁ := by dsimp [x₁, D, P₁]; ring
  have hY₁ : 2 * Δ * y₁ + C₂ = D * P₂ := by dsimp [y₁, D, P₂]; ring
  have hX₂ : 2 * Δ * x₂ + C₁ = (U + B₀ * V) * P₁ + c * V * P₂ := by
    dsimp [x₂, U, V, P₁]; ring
  have hY₂ : 2 * Δ * y₂ + C₂ = -a * V * P₁ + (U - B₀ * V) * P₂ := by
    dsimp [y₂, U, V, P₂]; ring
  have hbrahma :
      a * ((U + B₀ * V) * P₁ + c * V * P₂) ^ 2 +
        2 * B₀ * ((U + B₀ * V) * P₁ + c * V * P₂) * (-a * V * P₁ + (U - B₀ * V) * P₂) +
        c * (-a * V * P₁ + (U - B₀ * V) * P₂) ^ 2 =
      (U ^ 2 + (a * c - B₀ ^ 2) * V ^ 2) * (a * P₁ ^ 2 + 2 * B₀ * P₁ * P₂ + c * P₂ ^ 2) := by
    ring
  have hnorm : U ^ 2 + Δ * V ^ 2 = D ^ 2 := by
    dsimp [U, V, D, W, WU, r]; ring
  have hdiff0 : 4 * (a * c - B₀ ^ 2) ^ 2 *
      (quadFormInt a B₀ c d e' F₀ x₁ y₁ - quadFormInt a B₀ c d e' F₀ x₂ y₂) = 0 := by
    rw [quadFormInt_completed_diff, ← hΔ, ← hC₁, ← hC₂, hX₁, hY₁, hX₂, hY₂,
      hbrahma, ← hΔ, hnorm]
    ring
  have h4Δ_ne : 4 * (a * c - B₀ ^ 2) ^ 2 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 2 hΔ_ne)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff0).resolve_left h4Δ_ne)

/-- Injectivity of `quadFormInt` on `ℕ²` kills every nondegenerate discriminant `Δ ≠ 0`. -/
lemma quadFormInt_cayley_disc_zero {a B₀ c d e' F₀ : ℤ}
    (hQ_inj : ∀ {x₁ y₁ x₂ y₂ : ℕ},
      quadFormInt a B₀ c d e' F₀ x₁ y₁ = quadFormInt a B₀ c d e' F₀ x₂ y₂ →
        x₁ = x₂ ∧ y₁ = y₂) :
    a * c - B₀ ^ 2 = 0 := by
  by_contra hΔ_ne
  let Δ : ℤ := a * c - B₀ ^ 2
  have hΔ4_pos : 1 ≤ Δ ^ 4 := by
    have h1 : 1 ≤ |Δ| := Int.one_le_abs hΔ_ne
    have h2 : 1 ≤ |Δ| ^ 4 := one_le_pow₀ h1
    rwa [← abs_pow, abs_of_nonneg (by positivity : (0 : ℤ) ≤ Δ ^ 4)] at h2
  let C₁ : ℤ := c * d - B₀ * e'
  let C₂ : ℤ := -B₀ * d + a * e'
  obtain ⟨M₁, _, hM₁⟩ := quintic_nonneg_of_large hΔ4_pos
    (4 * Δ ^ 2) (4 * Δ ^ 3 + 1) (2 * C₁ * Δ ^ 3) (2 * C₁ * Δ) (2 * C₁ * Δ ^ 2)
  obtain ⟨M₂, _, hM₂⟩ := quintic_nonneg_of_large hΔ4_pos
    (4 * Δ ^ 2) (4 * Δ ^ 3 + 1) (2 * C₂ * Δ ^ 3) (2 * C₂ * Δ) (2 * C₂ * Δ ^ 2)
  obtain ⟨M₃, _, hM₃⟩ := quintic_nonneg_of_large hΔ4_pos
    (4 * Δ ^ 2 + 8 * B₀ * Δ ^ 3 + 8 * c * Δ ^ 3) (-4 * Δ ^ 3 + 4 * B₀ * Δ + 4 * c * Δ + 1)
    (2 * C₁ * Δ ^ 3) (2 * C₁ * Δ + 4 * B₀ * C₁ * Δ ^ 2 + 4 * c * C₂ * Δ ^ 2)
    (-2 * C₁ * Δ ^ 2 + 2 * B₀ * C₁ + 2 * c * C₂)
  obtain ⟨M₄, _, hM₄⟩ := quintic_nonneg_of_large hΔ4_pos
    (4 * Δ ^ 2 - 8 * a * Δ ^ 3 - 8 * B₀ * Δ ^ 3) (-4 * Δ ^ 3 - 4 * a * Δ - 4 * B₀ * Δ + 1)
    (2 * C₂ * Δ ^ 3) (2 * C₂ * Δ - 4 * a * C₁ * Δ ^ 2 - 4 * B₀ * C₂ * Δ ^ 2)
    (-2 * C₂ * Δ ^ 2 - 2 * a * C₁ - 2 * B₀ * C₂)
  have hlead_dx : 8 * (B₀ + c) * Δ ^ 3 ≠ 0 ∨ -8 * Δ ^ 3 + 4 * (B₀ + c) * Δ ≠ 0 := by
    have hΔ3_ne : Δ ^ 3 ≠ 0 := pow_ne_zero 3 hΔ_ne
    by_cases hBc : B₀ + c = 0
    · right; rw [hBc]; simp [hΔ3_ne]
    · left; exact mul_ne_zero (mul_ne_zero (by norm_num) hBc) hΔ3_ne
  obtain ⟨M₅, _, hM₅⟩ := quartic_ne_zero_of_large
    (8 * (B₀ + c) * Δ ^ 3) (-8 * Δ ^ 3 + 4 * (B₀ + c) * Δ)
    (4 * (B₀ * C₁ + c * C₂) * Δ ^ 2) (-4 * C₁ * Δ ^ 2 + 2 * B₀ * C₁ + 2 * c * C₂) hlead_dx
  let M : ℤ := max M₁ (max M₂ (max M₃ (max M₄ M₅)))
  let m : ℤ := Δ * M
  let r : ℤ := 2 * Δ * m + 1
  let W : ℤ := 2 * Δ * m ^ 2 + 2 * m + 2 * Δ ^ 2
  let D : ℤ := 1 + 2 * Δ * W
  let WU : ℤ := 2 * Δ * m ^ 2 + 2 * m - 2 * Δ ^ 2
  let p : ℤ := M ^ 3
  let P₁ : ℤ := C₁ + 2 * Δ * p
  let P₂ : ℤ := C₂ + 2 * Δ * p
  let x₁ : ℤ := C₁ * W + p * D
  let y₁ : ℤ := C₂ * W + p * D
  let x₂ : ℤ := p + (WU + 2 * B₀ * r) * P₁ + 2 * c * r * P₂
  let y₂ : ℤ := p - 2 * a * r * P₁ + (WU - 2 * B₀ * r) * P₂
  obtain ⟨hx₁_id, hy₁_id, hx₂_id, hy₂_id, hdx_id, hQ_ident⟩ :=
    quadFormInt_cayley_collision a B₀ c d e' F₀ hΔ_ne Δ C₁ C₂ M rfl rfl rfl
  have hx₁_nn : 0 ≤ x₁ := by
    have h := hM₁ M (le_max_left _ _)
    rw [← hx₁_id] at h
    exact h
  have hy₁_nn : 0 ≤ y₁ := by
    have h := hM₂ M (le_trans (le_max_left _ _) (le_max_right _ _))
    rw [← hy₁_id] at h
    exact h
  have hx₂_nn : 0 ≤ x₂ := by
    have h := hM₃ M (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    rw [← hx₂_id] at h
    exact h
  have hy₂_nn : 0 ≤ y₂ := by
    have h := hM₄ M (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
    rw [← hy₂_id] at h
    exact h
  have hdx_ne : x₂ - x₁ ≠ 0 := by
    have h := hM₅ M (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
    rw [← hdx_id] at h
    exact h
  have hcoll_nat : quadFormInt a B₀ c d e' F₀ (x₁.toNat : ℤ) (y₁.toNat : ℤ) =
      quadFormInt a B₀ c d e' F₀ (x₂.toNat : ℤ) (y₂.toNat : ℤ) := by
    rwa [Int.toNat_of_nonneg hx₁_nn, Int.toNat_of_nonneg hy₁_nn,
      Int.toNat_of_nonneg hx₂_nn, Int.toNat_of_nonneg hy₂_nn]
  have hx_eq_nat : x₁.toNat = x₂.toNat := (hQ_inj hcoll_nat).1
  have hx_eq : x₁ = x₂ := by
    rw [← Int.toNat_of_nonneg hx₁_nn, ← Int.toNat_of_nonneg hx₂_nn, hx_eq_nat]
  exact hdx_ne (sub_eq_zero.mpr hx_eq.symm)

/-- Pure quadratic archimedean contradiction for the rectangle-packing bound `(8 A L)^2 - 9 (A L)^2
> 50 (A L)^2`. -/
lemma quad_packing_contradiction {S AL Q : ℤ} (hAL : 3 ≤ AL) (hS : 8 * AL < S)
    (hub : Q < 50 * AL ^ 2) (hlb : S ^ 2 - AL * (S + 2) ≤ Q) : False := by
  nlinarith

/-- Disjointness of `m`-blocks `[m * x, m * x + m)`. -/
lemma ico_block_eq {m x y u : ℕ} (h1 : m * x ≤ u ∧ u < m * x + m)
    (h2 : m * y ≤ u ∧ u < m * y + m) : x = y := by
  nlinarith

/-- When `a * c = B₀^2` (`a, c ≥ 1`), ray-collision and `a × B₀` rectangle-packing force
`a = B₀ = c = 1`. -/
lemma quadFormInt_lead_eq_one {a B₀ c d e' F₀ : ℤ} {e : ℕ × ℕ ≃ ℕ}
    (ha_pos : 1 ≤ a) (hc_pos : 1 ≤ c) (hac_eq : a * c = B₀ ^ 2)
    (hQ_eq : ∀ x y : ℕ, quadFormInt a B₀ c d e' F₀ x y = 2 * (e (x, y) : ℤ))
    (hQ_nn : ∀ x y : ℕ, 0 ≤ quadFormInt a B₀ c d e' F₀ x y)
    (hQ_inj : ∀ {x₁ y₁ x₂ y₂ : ℕ},
      quadFormInt a B₀ c d e' F₀ x₁ y₁ = quadFormInt a B₀ c d e' F₀ x₂ y₂ →
        x₁ = x₂ ∧ y₁ = y₂) :
    a = 1 ∧ B₀ = 1 ∧ c = 1 := by
  have hB_pos : 1 ≤ B₀ := by
    have hB_sq : 1 ≤ B₀ ^ 2 := by nlinarith
    by_contra hlt
    have hB_neg : B₀ ≤ -1 := by nlinarith
    let u : ℕ := (-B₀).toNat
    let v : ℕ := a.toNat
    have hu_cast : (u : ℤ) = -B₀ := Int.toNat_of_nonneg (by omega)
    have hv_cast : (v : ℤ) = a := Int.toNat_of_nonneg (by omega)
    have hv_pos : 1 ≤ v := by omega
    let L : ℤ := d * (u : ℤ) + e' * (v : ℤ)
    have hray : ∀ t : ℕ,
        quadFormInt a B₀ c d e' F₀ ((u * t : ℕ) : ℤ) ((v * t : ℕ) : ℤ) = L * (t : ℤ) + 2 * F₀ := by
      intro t
      unfold quadFormInt
      dsimp [L]
      rw [hu_cast, hv_cast]
      linear_combination (a * (t : ℤ) ^ 2) * hac_eq
    rcases lt_trichotomy L 0 with hL_neg | hL0 | hL_pos
    · let t : ℕ := 2 * F₀.natAbs + 2
      have hnn := hQ_nn (u * t) (v * t)
      rw [hray t] at hnn
      have hF_le : F₀ ≤ |F₀| := le_abs_self F₀
      have ht_eq : (t : ℤ) = 2 * |F₀| + 2 := by simp [t]
      nlinarith [abs_nonneg F₀]
    · have h01 : quadFormInt a B₀ c d e' F₀ ((u * 0 : ℕ) : ℤ) ((v * 0 : ℕ) : ℤ) =
          quadFormInt a B₀ c d e' F₀ ((u * 1 : ℕ) : ℤ) ((v * 1 : ℕ) : ℤ) := by
        rw [hray 0, hray 1, hL0]; ring
      have hv0 := (hQ_inj h01).2
      simp at hv0
      omega
    · let k : ℕ := d.natAbs + 1
      let x_int : ℤ := L * (k : ℤ)
      have hk_eq : (k : ℤ) = |d| + 1 := by simp [k]
      have hx_pos : 1 ≤ x_int := by dsimp [x_int]; rw [hk_eq]; nlinarith [abs_nonneg d]
      let t_int : ℤ := a * L * (k : ℤ) ^ 2 + d * (k : ℤ)
      have ht_pos : 1 ≤ t_int := by
        have hd_ge : -|d| ≤ d := neg_abs_le d
        have haL : 1 ≤ a * L := by nlinarith
        have hsq_nn : 0 ≤ (|d| + 1) ^ 2 := by positivity
        have hlead : (|d| + 1) ^ 2 ≤ a * L * (|d| + 1) ^ 2 := by
          have := mul_le_mul_of_nonneg_right haL hsq_nn
          linarith
        dsimp [t_int]
        rw [hk_eq]
        nlinarith [abs_nonneg d]
      let x₀ : ℕ := x_int.toNat
      let t₀ : ℕ := t_int.toNat
      have hx₀_cast : (x₀ : ℤ) = x_int := Int.toNat_of_nonneg (by omega)
      have ht₀_cast : (t₀ : ℤ) = t_int := Int.toNat_of_nonneg (by omega)
      have hcoll : quadFormInt a B₀ c d e' F₀ (x₀ : ℤ) ((0 : ℕ) : ℤ) =
          quadFormInt a B₀ c d e' F₀ ((u * t₀ : ℕ) : ℤ) ((v * t₀ : ℕ) : ℤ) := by
        rw [hray t₀]
        unfold quadFormInt
        push_cast
        rw [hx₀_cast, ht₀_cast]
        dsimp [x_int, t_int]
        ring
      have hy_eq := (hQ_inj hcoll).2
      have ht₀_pos : 1 ≤ t₀ := by omega
      nlinarith
  suffices hB1 : B₀ = 1 by
    have hac1 : a * c = 1 := by rw [hac_eq, hB1]; norm_num
    exact ⟨by nlinarith, hB1, by nlinarith⟩
  by_contra hB_ne1
  have hB_ge2 : 2 ≤ B₀ := by omega
  let aN : ℕ := a.toNat
  let bN : ℕ := B₀.toNat
  have haN_cast : (aN : ℤ) = a := Int.toNat_of_nonneg (by omega)
  have hbN_cast : (bN : ℤ) = B₀ := Int.toNat_of_nonneg (by omega)
  have haN_pos : 1 ≤ aN := by omega
  have hbN_ge2 : 2 ≤ bN := by omega
  let K : ℕ := d.natAbs + e'.natAbs + F₀.natAbs + 1
  let L : ℕ := K + aN + bN + 2
  let N : ℕ := 25 * aN * L ^ 2
  let R : ℕ := 8 * aN * L
  let M' : ℕ := R + aN + bN
  let P_N : Finset (ℕ × ℕ) := (Finset.range N).image e.symm
  have hPN_card : P_N.card = N := by
    rw [Finset.card_image_of_injective _ e.symm.injective, Finset.card_range]
  have hS_le_R : ∀ p ∈ P_N, aN * p.1 + bN * p.2 ≤ R := by
    intro p hp
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hp
    have hk_lt : k < N := Finset.mem_range.mp hk
    let x := (e.symm k).1
    let y := (e.symm k).2
    have hQ_lt : quadFormInt a B₀ c d e' F₀ x y < 2 * (N : ℤ) := by
      rw [hQ_eq, Equiv.apply_symm_apply]
      exact_mod_cast Nat.mul_lt_mul_of_pos_left hk_lt (by omega : 0 < 2)
    have haQ_id : a * quadFormInt a B₀ c d e' F₀ x y =
        (a * (x : ℤ) + B₀ * (y : ℤ)) ^ 2 + a * (d * (x : ℤ) + e' * (y : ℤ) + 2 * F₀) := by
      unfold quadFormInt
      linear_combination ((y : ℤ) ^ 2) * hac_eq
    by_contra hgt
    push Not at hgt
    let S : ℕ := aN * x + bN * y
    have hS_gt : (R : ℤ) < (S : ℤ) := by exact_mod_cast hgt
    have hS_cast : (S : ℤ) = a * (x : ℤ) + B₀ * (y : ℤ) := by
      dsimp [S]; rw [haN_cast, hbN_cast]
    have hxy_le : (x : ℤ) + (y : ℤ) ≤ (S : ℤ) := by
      have hx_le : x ≤ aN * x := Nat.le_mul_of_pos_left x haN_pos
      have hy_le : y ≤ bN * y := Nat.le_mul_of_pos_left y (by omega)
      dsimp [S]
      exact_mod_cast Nat.add_le_add hx_le hy_le
    have hlin_ge : -(K : ℤ) * ((S : ℤ) + 2) ≤ d * (x : ℤ) + e' * (y : ℤ) + 2 * F₀ := by
      have hd_ge : -|d| ≤ d := neg_abs_le d
      have he_ge : -|e'| ≤ e' := neg_abs_le e'
      have hF_ge : -|F₀| ≤ F₀ := neg_abs_le F₀
      have hK_eq : (K : ℤ) = |d| + |e'| + |F₀| + 1 := by simp [K, add_assoc]
      have hx_nn : (0 : ℤ) ≤ x := Nat.cast_nonneg x
      have hy_nn : (0 : ℤ) ≤ y := Nat.cast_nonneg y
      nlinarith [abs_nonneg d, abs_nonneg e', abs_nonneg F₀]
    have haQ_lt : a * quadFormInt a B₀ c d e' F₀ x y < 50 * a ^ 2 * (L : ℤ) ^ 2 := by
      have hN_cast : (N : ℤ) = 25 * a * (L : ℤ) ^ 2 := by
        dsimp [N]; rw [haN_cast]
      nlinarith
    have hR_cast : (R : ℤ) = 8 * a * (L : ℤ) := by
      dsimp [R]; rw [haN_cast]
    have hK_le_L : (K : ℤ) ≤ (L : ℤ) := by
      have : K ≤ L := by dsimp [L]; omega
      exact_mod_cast this
    have hL_ge : (3 : ℤ) ≤ (L : ℤ) := by
      have : 3 ≤ L := by dsimp [L]; omega
      exact_mod_cast this
    rw [← hS_cast] at haQ_id
    rw [hR_cast] at hS_gt
    have hS_nn : (0 : ℤ) ≤ (S : ℤ) + 2 := by positivity
    have h1 : -a * ((K : ℤ) * ((S : ℤ) + 2)) ≤ a * (d * (x : ℤ) + e' * (y : ℤ) + 2 * F₀) := by
      have := mul_le_mul_of_nonneg_left hlin_ge (by omega : 0 ≤ a)
      linarith
    have h2 : a * ((K : ℤ) * ((S : ℤ) + 2)) ≤ (a * (L : ℤ)) * ((S : ℤ) + 2) := by
      have hKL_S : (K : ℤ) * ((S : ℤ) + 2) ≤ (L : ℤ) * ((S : ℤ) + 2) :=
        mul_le_mul_of_nonneg_right hK_le_L hS_nn
      have := mul_le_mul_of_nonneg_left hKL_S (by omega : 0 ≤ a)
      linarith
    let AL : ℤ := a * (L : ℤ)
    have hAL_ge : 3 ≤ AL := by dsimp [AL]; nlinarith
    have hS_AL : 8 * AL < (S : ℤ) := by dsimp [AL]; linarith
    have haQ_AL : a * quadFormInt a B₀ c d e' F₀ x y < 50 * AL ^ 2 := by
      dsimp [AL]; linarith [show 50 * (a * (L : ℤ)) ^ 2 = 50 * a ^ 2 * (L : ℤ) ^ 2 by ring]
    have haQ_lb : (S : ℤ) ^ 2 - AL * ((S : ℤ) + 2) ≤ a * quadFormInt a B₀ c d e' F₀ x y := by
      dsimp [AL] at h2 ⊢
      linarith
    exact quad_packing_contradiction hAL_ge hS_AL haQ_AL haQ_lb
  let rect : ℕ × ℕ → Finset (ℕ × ℕ) := fun p ↦
    Finset.Ico (aN * p.1) (aN * p.1 + aN) ×ˢ Finset.Ico (bN * p.2) (bN * p.2 + bN)
  have hrect_card : ∀ p, (rect p).card = aN * bN := fun p ↦ by simp [rect]
  have hrect_disj : (P_N : Set (ℕ × ℕ)).PairwiseDisjoint rect := by
    intro p₁ _ p₂ _ hne
    change Disjoint (rect p₁) (rect p₂)
    rw [Finset.disjoint_left]
    intro uv h1 h2
    obtain ⟨hu1, hv1⟩ := Finset.mem_product.mp h1
    obtain ⟨hu2, hv2⟩ := Finset.mem_product.mp h2
    rw [Finset.mem_Ico] at hu1 hv1 hu2 hv2
    exact hne (Prod.ext (ico_block_eq hu1 hu2) (ico_block_eq hv1 hv2))
  let T : Finset (ℕ × ℕ) :=
    (Finset.range M' ×ˢ Finset.range M').filter fun uv ↦ uv.1 + uv.2 < M'
  have hbiU_sub : P_N.biUnion rect ⊆ T := by
    intro uv huv
    obtain ⟨p, hp, hp_uv⟩ := Finset.mem_biUnion.mp huv
    obtain ⟨hu, hv⟩ := Finset.mem_product.mp hp_uv
    rw [Finset.mem_Ico] at hu hv
    have hS := hS_le_R p hp
    have hsum_lt : uv.1 + uv.2 < M' := by dsimp [M']; omega
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
        Finset.mem_range.mpr (by omega)⟩, hsum_lt⟩
  have hbiU_card : (P_N.biUnion rect).card = aN * bN * N := by
    rw [Finset.card_biUnion hrect_disj]
    simp only [hrect_card, Finset.sum_const, hPN_card, smul_eq_mul]
    ring
  let T' : Finset (ℕ × ℕ) := T.image fun uv ↦ (M' - 1 - uv.1, M' - uv.2)
  have hT'_card : T'.card = T.card := by
    refine Finset.card_image_of_injOn fun uv₁ h1 uv₂ h2 heq ↦ ?_
    have hlt1 := (Finset.mem_filter.mp h1).2
    have hlt2 := (Finset.mem_filter.mp h2).2
    have heq1 := congrArg Prod.fst heq
    have heq2 := congrArg Prod.snd heq
    dsimp at heq1 heq2
    ext <;> omega
  have hTT'_disj : Disjoint T T' := by
    rw [Finset.disjoint_left]
    intro uv huv1 huv2
    have hlt1 := (Finset.mem_filter.mp huv1).2
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp huv2
    have hltw := (Finset.mem_filter.mp hw).2
    dsimp at hlt1
    omega
  have hTT'_sub : T ∪ T' ⊆ Finset.range M' ×ˢ Finset.range (M' + 1) := by
    intro uv huv
    rcases Finset.mem_union.mp huv with h1 | h2
    · have hlt := (Finset.mem_filter.mp h1).2
      exact Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp h2
      have hlt := (Finset.mem_filter.mp hw).2
      exact Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
  have h2T_le : 2 * T.card ≤ M' * (M' + 1) := by
    have hle := Finset.card_le_card hTT'_sub
    rw [Finset.card_union_of_disjoint hTT'_disj, hT'_card, Finset.card_product,
      Finset.card_range, Finset.card_range] at hle
    omega
  have hlow : 2 * (aN * bN * N) ≤ M' * (M' + 1) := by
    rw [← hbiU_card]
    exact le_trans (Nat.mul_le_mul_left 2 (Finset.card_le_card hbiU_sub)) h2T_le
  have hM'_lt : M' + 1 ≤ 9 * aN * L := by
    have h1 : aN + bN + 1 ≤ L := by dsimp [L]; omega
    have h2 : L ≤ aN * L := Nat.le_mul_of_pos_left L haN_pos
    calc M' + 1 = 8 * (aN * L) + (aN + bN + 1) := by dsimp [M', R]; ring
      _ ≤ 8 * (aN * L) + L := Nat.add_le_add_left h1 _
      _ ≤ 8 * (aN * L) + aN * L := Nat.add_le_add_left h2 _
      _ = 9 * aN * L := by ring
  have hupp : M' * (M' + 1) ≤ 81 * aN ^ 2 * L ^ 2 := by
    calc M' * (M' + 1) ≤ (9 * aN * L) * (9 * aN * L) :=
          Nat.mul_le_mul (by omega) hM'_lt
      _ = 81 * aN ^ 2 * L ^ 2 := by ring
  have h100 : 100 * aN ^ 2 * L ^ 2 ≤ 2 * (aN * bN * N) := by
    dsimp [N]
    calc 100 * aN ^ 2 * L ^ 2 = 2 * (aN * 2 * (25 * aN * L ^ 2)) := by ring
      _ ≤ 2 * (aN * bN * (25 * aN * L ^ 2)) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left aN hbN_ge2))
  have hL_pos : 1 ≤ L := by dsimp [L]; omega
  have hcomb : 100 * (aN * L) ^ 2 ≤ 81 * (aN * L) ^ 2 :=
    calc 100 * (aN * L) ^ 2 = 100 * aN ^ 2 * L ^ 2 := by ring
      _ ≤ 81 * aN ^ 2 * L ^ 2 := le_trans h100 (le_trans hlow hupp)
      _ = 81 * (aN * L) ^ 2 := by ring
  have hsq_pos : 1 ≤ (aN * L) ^ 2 := Nat.one_le_pow 2 (aN * L) (Nat.mul_pos haN_pos hL_pos)
  omega

/-- **Unconditional Quadratic Fueter–Pólya Theorem:** Any polynomial `f : MvPolynomial (Fin 2) ℝ`
of total degree `≤ 2` inducing a bijection `ℕ × ℕ ≃ ℕ` is one of the two Cantor pairing
polynomials `((X_0 + X_1)^2 + 3 X_0 + X_1) / 2` or `((X_0 + X_1)^2 + X_0 + 3 X_1) / 2`. -/
theorem fueter_polya_quadratic (f : MvPolynomial (Fin 2) ℝ) (hf_deg : f.totalDegree ≤ 2)
    (e : ℕ × ℕ ≃ ℕ) (he : ∀ x y : ℕ, eval ![(x : ℝ), (y : ℝ)] f = (e (x, y) : ℝ)) :
    2 * f = (X 0 + X 1) ^ 2 + 3 * X 0 + X 1 ∨
      2 * f = (X 0 + X 1) ^ 2 + X 0 + 3 * X 1 := by
  obtain ⟨a, B₀, c, d, e', F₀, hQ_eq, hf_two⟩ := mvPoly_fin2_deg2_eq_quadForm f hf_deg e he
  have hQ_nn : ∀ x y : ℕ, 0 ≤ quadFormInt a B₀ c d e' F₀ x y := fun x y ↦ by
    rw [hQ_eq]; positivity
  have hQ_inj : ∀ {x₁ y₁ x₂ y₂ : ℕ},
      quadFormInt a B₀ c d e' F₀ x₁ y₁ = quadFormInt a B₀ c d e' F₀ x₂ y₂ →
        x₁ = x₂ ∧ y₁ = y₂ := by
    intro x₁ y₁ x₂ y₂ hqq
    rw [hQ_eq, hQ_eq] at hqq
    have he_eq : e (x₁, y₁) = e (x₂, y₂) := by omega
    have hp := e.injective he_eq
    exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩
  obtain ⟨ha_pos, hc_pos⟩ := quadFormInt_pos_lead hQ_nn hQ_inj
  have hac_eq : a * c = B₀ ^ 2 := sub_eq_zero.mp (quadFormInt_cayley_disc_zero hQ_inj)
  obtain ⟨ha1, hB1, hc1⟩ := quadFormInt_lead_eq_one ha_pos hc_pos hac_eq hQ_eq hQ_nn hQ_inj
  have hQ_simp : ∀ x y : ℕ,
      2 * (e (x, y) : ℤ) = ((x : ℤ) + (y : ℤ)) ^ 2 + d * (x : ℤ) + e' * (y : ℤ) + 2 * F₀ := by
    intro x y
    rw [← hQ_eq]
    unfold quadFormInt
    rw [ha1, hB1, hc1]
    ring
  have hd_odd : (1 + d) % 2 = 0 := by have := hQ_simp 1 0; omega
  have he_odd : (1 + e') % 2 = 0 := by have := hQ_simp 0 1; omega
  have hd_ge1 : 1 ≤ d := by
    by_contra hlt
    have hd_neg : d ≤ -1 := by omega
    let x₀ : ℕ := (-d).toNat
    have hx₀_cast : (x₀ : ℤ) = -d := Int.toNat_of_nonneg (by omega)
    have hcoll : quadFormInt a B₀ c d e' F₀ x₀ (0 : ℕ) =
        quadFormInt a B₀ c d e' F₀ (0 : ℕ) (0 : ℕ) := by
      unfold quadFormInt; push_cast; rw [ha1, hB1, hc1, hx₀_cast]; ring
    have hx_eq := (hQ_inj hcoll).1
    omega
  have he_ge1 : 1 ≤ e' := by
    by_contra hlt
    have he_neg : e' ≤ -1 := by omega
    let y₀ : ℕ := (-e').toNat
    have hy₀_cast : (y₀ : ℤ) = -e' := Int.toNat_of_nonneg (by omega)
    have hcoll : quadFormInt a B₀ c d e' F₀ (0 : ℕ) y₀ =
        quadFormInt a B₀ c d e' F₀ (0 : ℕ) (0 : ℕ) := by
      unfold quadFormInt; push_cast; rw [ha1, hB1, hc1, hy₀_cast]; ring
    have hy_eq := (hQ_inj hcoll).2
    omega
  have hF0 : F₀ = 0 := by
    have hF_nn : 0 ≤ F₀ := by
      have h00 := hQ_simp 0 0
      push_cast at h00
      omega
    let p0 := e.symm 0
    have hp0 := hQ_simp p0.1 p0.2
    rw [Prod.mk.eta, Equiv.apply_symm_apply] at hp0
    push_cast at hp0
    nlinarith [Nat.cast_nonneg (α := ℤ) p0.1, Nat.cast_nonneg (α := ℤ) p0.2]
  have hde_ne : d ≠ e' := by
    intro hde
    have hcoll : quadFormInt a B₀ c d e' F₀ (1 : ℕ) (0 : ℕ) =
        quadFormInt a B₀ c d e' F₀ (0 : ℕ) (1 : ℕ) := by
      unfold quadFormInt; rw [ha1, hB1, hc1, hde]; ring
    exact absurd (hQ_inj hcoll).1 (by omega)
  rcases lt_or_gt_of_ne hde_ne with hlt | hgt
  · right
    have he_ge3 : 3 ≤ e' := by omega
    let p1 := e.symm 1
    have hp1 := hQ_simp p1.1 p1.2
    rw [Prod.mk.eta, Equiv.apply_symm_apply, hF0] at hp1
    push_cast at hp1
    have hp1_y0 : p1.2 = 0 := by
      by_contra hy
      have hy1 : 1 ≤ (p1.2 : ℤ) := by
        have : 1 ≤ p1.2 := by omega
        exact_mod_cast this
      nlinarith [Nat.cast_nonneg (α := ℤ) p1.1]
    rw [hp1_y0] at hp1
    push_cast at hp1
    have hp1_x1 : p1.1 = 1 := by
      by_contra hx
      rcases (by omega : p1.1 = 0 ∨ 2 ≤ p1.1) with hx0 | hx2
      · rw [hx0] at hp1; push_cast at hp1; omega
      · have : 2 ≤ (p1.1 : ℤ) := by exact_mod_cast hx2
        nlinarith
    rw [hp1_x1] at hp1
    push_cast at hp1
    have hd1 : d = 1 := by linarith
    let p2 := e.symm 2
    have hp2 := hQ_simp p2.1 p2.2
    rw [Prod.mk.eta, Equiv.apply_symm_apply, hF0, hd1] at hp2
    push_cast at hp2
    have hp2_y1 : 1 ≤ p2.2 := by
      by_contra hy0
      have hyz : p2.2 = 0 := by omega
      rw [hyz] at hp2
      push_cast at hp2
      rcases (by omega : p2.1 = 0 ∨ p2.1 = 1 ∨ 2 ≤ p2.1) with hx0 | hx1 | hx2
      · rw [hx0] at hp2; push_cast at hp2; omega
      · rw [hx1] at hp2; push_cast at hp2; omega
      · have : 2 ≤ (p2.1 : ℤ) := by exact_mod_cast hx2
        nlinarith
    have hp2_sum1 : p2.1 + p2.2 ≤ 1 := by
      by_contra hsum2
      have h1 : 2 ≤ (p2.1 : ℤ) + (p2.2 : ℤ) := by
        have : 2 ≤ p2.1 + p2.2 := by omega
        exact_mod_cast this
      have h2 : 1 ≤ (p2.2 : ℤ) := by exact_mod_cast hp2_y1
      nlinarith [Nat.cast_nonneg (α := ℤ) p2.1]
    have hp2_x0 : p2.1 = 0 := by omega
    have hp2_yeq1 : p2.2 = 1 := by omega
    rw [hp2_x0, hp2_yeq1] at hp2
    push_cast at hp2
    have he3 : e' = 3 := by linarith
    rw [hf_two, ha1, hB1, hc1, hd1, he3, hF0]
    simp only [Int.cast_one, Int.cast_zero, Int.cast_ofNat, map_one, map_zero, map_ofNat]
    ring
  · left
    have hd_ge3 : 3 ≤ d := by omega
    let p1 := e.symm 1
    have hp1 := hQ_simp p1.1 p1.2
    rw [Prod.mk.eta, Equiv.apply_symm_apply, hF0] at hp1
    push_cast at hp1
    have hp1_x0 : p1.1 = 0 := by
      by_contra hx
      have hx1 : 1 ≤ (p1.1 : ℤ) := by
        have : 1 ≤ p1.1 := by omega
        exact_mod_cast this
      nlinarith [Nat.cast_nonneg (α := ℤ) p1.2]
    rw [hp1_x0] at hp1
    push_cast at hp1
    have hp1_y1 : p1.2 = 1 := by
      by_contra hy
      rcases (by omega : p1.2 = 0 ∨ 2 ≤ p1.2) with hy0 | hy2
      · rw [hy0] at hp1; push_cast at hp1; omega
      · have : 2 ≤ (p1.2 : ℤ) := by exact_mod_cast hy2
        nlinarith
    rw [hp1_y1] at hp1
    push_cast at hp1
    have he1 : e' = 1 := by linarith
    let p2 := e.symm 2
    have hp2 := hQ_simp p2.1 p2.2
    rw [Prod.mk.eta, Equiv.apply_symm_apply, hF0, he1] at hp2
    push_cast at hp2
    have hp2_x1 : 1 ≤ p2.1 := by
      by_contra hx0
      have hxz : p2.1 = 0 := by omega
      rw [hxz] at hp2
      push_cast at hp2
      rcases (by omega : p2.2 = 0 ∨ p2.2 = 1 ∨ 2 ≤ p2.2) with hy0 | hy1 | hy2
      · rw [hy0] at hp2; push_cast at hp2; omega
      · rw [hy1] at hp2; push_cast at hp2; omega
      · have : 2 ≤ (p2.2 : ℤ) := by exact_mod_cast hy2
        nlinarith
    have hp2_sum1 : p2.1 + p2.2 ≤ 1 := by
      by_contra hsum2
      have h1 : 2 ≤ (p2.1 : ℤ) + (p2.2 : ℤ) := by
        have : 2 ≤ p2.1 + p2.2 := by omega
        exact_mod_cast this
      have h2 : 1 ≤ (p2.1 : ℤ) := by exact_mod_cast hp2_x1
      nlinarith [Nat.cast_nonneg (α := ℤ) p2.2]
    have hp2_xeq1 : p2.1 = 1 := by omega
    have hp2_y0 : p2.2 = 0 := by omega
    rw [hp2_xeq1, hp2_y0] at hp2
    push_cast at hp2
    have hd3 : d = 3 := by linarith
    rw [hf_two, ha1, hB1, hc1, hd3, he1, hF0]
    simp only [Int.cast_one, Int.cast_zero, Int.cast_ofNat, map_one, map_zero, map_ofNat]
    ring

/-- Closed polar sector `[0, π / 2]` equals the closed first quadrant `0 ≤ u ∧ 0 ≤ v`. -/
theorem sector_zero_pi_div_two_iff (u v : ℝ) :
    (u, v) ∈ sector 0 (Real.pi / 2) ↔ 0 ≤ u ∧ 0 ≤ v := by
  constructor
  · rintro ⟨r, θ, hr, hθ1, hθ2, huv⟩
    have hcos : 0 ≤ Real.cos θ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθ2⟩
    have hsin : 0 ≤ Real.sin θ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hθ1 (by linarith [Real.pi_pos])
    rw [Prod.mk.injEq] at huv
    exact ⟨huv.1 ▸ mul_nonneg hr hcos, huv.2 ▸ mul_nonneg hr hsin⟩
  · rintro ⟨hu, hv⟩
    by_cases huv0 : u = 0 ∧ v = 0
    · refine ⟨0, 0, le_rfl, le_rfl, by positivity, ?_⟩
      simp [huv0.1, huv0.2]
    · have hsum_pos : 0 < u ^ 2 + v ^ 2 := by
        by_contra hle
        apply huv0
        exact ⟨by nlinarith, by nlinarith⟩
      let r : ℝ := √(u ^ 2 + v ^ 2)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hsum_pos
      have hr_sq : r ^ 2 = u ^ 2 + v ^ 2 := Real.sq_sqrt hsum_pos.le
      have hur_le1 : u / r ≤ 1 := by
        rw [div_le_one hr_pos]
        have hu_sq : √(u ^ 2) = u := Real.sqrt_sq hu
        rw [← hu_sq]
        exact Real.sqrt_le_sqrt (by nlinarith)
      have hur_ge : -1 ≤ u / r := by
        have : 0 ≤ u / r := div_nonneg hu hr_pos.le
        linarith
      let θ : ℝ := Real.arccos (u / r)
      refine ⟨r, θ, hr_pos.le, Real.arccos_nonneg _,
        Real.arccos_le_pi_div_two.mpr (div_nonneg hu hr_pos.le), ?_⟩
      rw [Prod.mk.injEq]
      refine ⟨?_, ?_⟩
      · dsimp [θ]
        rw [Real.cos_arccos hur_ge hur_le1, mul_div_cancel₀ _ hr_pos.ne']
      · dsimp [θ]
        rw [Real.sin_arccos]
        have h1_sub : 0 ≤ 1 - (u / r) ^ 2 := by
          have : (u / r) ^ 2 ≤ 1 := by nlinarith [div_nonneg hu hr_pos.le]
          linarith
        have hlhs_nn : 0 ≤ r * √(1 - (u / r) ^ 2) :=
          mul_nonneg hr_pos.le (Real.sqrt_nonneg _)
        have hsq_eq : (r * √(1 - (u / r) ^ 2)) ^ 2 = v ^ 2 := by
          rw [mul_pow, Real.sq_sqrt h1_sub, div_pow, mul_sub, mul_one,
            mul_div_cancel₀ _ (pow_ne_zero 2 hr_pos.ne'), hr_sq]
          ring
        nlinarith

/-- **`PolynomialValues.DegreeTwo` Implies `FueterPolyaConjecture.PairingUnique`:**
Specializing `DegreeTwo` to the first-quadrant sector `[0, π / 2]` yields `f.totalDegree = 2`,
and `fueter_polya_quadratic` classifies `f` unconditionally. -/
theorem degreeTwo_imp_pairingUnique : DegreeTwo → PairingUnique := by
  intro hDeg f e he
  have hbij : Set.BijOn (fun z : ℤ × ℤ ↦ eval ![(z.1 : ℝ), (z.2 : ℝ)] f)
      {z | ((z.1 : ℝ), (z.2 : ℝ)) ∈ sector 0 (Real.pi / 2)}
      (Set.range (Nat.cast : ℕ → ℝ)) := by
    have hset : {z : ℤ × ℤ | ((z.1 : ℝ), (z.2 : ℝ)) ∈ sector 0 (Real.pi / 2)} =
        {z : ℤ × ℤ | 0 ≤ z.1 ∧ 0 ≤ z.2} := by
      ext ⟨x, y⟩
      change ((x : ℝ), (y : ℝ)) ∈ sector 0 (Real.pi / 2) ↔ 0 ≤ x ∧ 0 ≤ y
      rw [sector_zero_pi_div_two_iff]
      exact_mod_cast Iff.rfl
    rw [hset]
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨x, y⟩ ⟨hx, hy⟩
      dsimp at hx hy ⊢
      have hx_cast : (x : ℝ) = (x.toNat : ℝ) := by
        exact_mod_cast (Int.toNat_of_nonneg hx).symm
      have hy_cast : (y : ℝ) = (y.toNat : ℝ) := by
        exact_mod_cast (Int.toNat_of_nonneg hy).symm
      rw [hx_cast, hy_cast, he x.toNat y.toNat]
      exact ⟨e (x.toNat, y.toNat), rfl⟩
    · rintro ⟨x₁, y₁⟩ ⟨hx₁, hy₁⟩ ⟨x₂, y₂⟩ ⟨hx₂, hy₂⟩ hfeq
      dsimp at hx₁ hy₁ hx₂ hy₂ hfeq
      have hx1c : (x₁ : ℝ) = (x₁.toNat : ℝ) := by exact_mod_cast (Int.toNat_of_nonneg hx₁).symm
      have hy1c : (y₁ : ℝ) = (y₁.toNat : ℝ) := by exact_mod_cast (Int.toNat_of_nonneg hy₁).symm
      have hx2c : (x₂ : ℝ) = (x₂.toNat : ℝ) := by exact_mod_cast (Int.toNat_of_nonneg hx₂).symm
      have hy2c : (y₂ : ℝ) = (y₂.toNat : ℝ) := by exact_mod_cast (Int.toNat_of_nonneg hy₂).symm
      rw [hx1c, hy1c, hx2c, hy2c, he, he] at hfeq
      have he_eq : e (x₁.toNat, y₁.toNat) = e (x₂.toNat, y₂.toNat) := by exact_mod_cast hfeq
      have hp := e.injective he_eq
      have hp1 : x₁.toNat = x₂.toNat := (Prod.mk.inj hp).1
      have hp2 : y₁.toNat = y₂.toNat := (Prod.mk.inj hp).2
      have h1 : x₁ = x₂ := by
        rw [← Int.toNat_of_nonneg hx₁, ← Int.toNat_of_nonneg hx₂, hp1]
      have h2 : y₁ = y₂ := by
        rw [← Int.toNat_of_nonneg hy₁, ← Int.toNat_of_nonneg hy₂, hp2]
      exact Prod.ext h1 h2
    · rintro _ ⟨m, rfl⟩
      let xy := e.symm m
      refine ⟨((xy.1 : ℤ), (xy.2 : ℤ)), ⟨by positivity, by positivity⟩, ?_⟩
      dsimp
      push_cast
      rw [he xy.1 xy.2, Prod.mk.eta, Equiv.apply_symm_apply]
  have hdeg2 : f.totalDegree = 2 := hDeg 0 (Real.pi / 2) f (by positivity) hbij
  exact fueter_polya_quadratic f hdeg2.le e he

/-! ## Section 3: Four-Term `OffLines` Reduction to `FueterPolyaExplicit` -/

/-- Exact `FourTermEquation.Arithmetic.LevelSeven.NumberFieldForm.count` prime-norm sum
(disambiguated as `primeLogCount`, matching `FueterSearch.lean`, to distinguish it from
`BombieriLangHeights`'s truncated point-counting function `count`). -/
noncomputable def primeLogCount {F : Type} [Field F] [NumberField F]
    (P : HeightOneSpectrum (𝓞 F) → Prop) : ℝ :=
  ∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : P v), Real.log (Ideal.absNorm v.asIdeal)

/-- Exact `FourTermEquation.Arithmetic.PlaneOctic.HeightLe` predicate. -/
def HeightLe {F : Type} [Field F] [NumberField F] (n N : ℕ) (c x : Fin 4 → F) : Prop :=
  N * logHeight x ≤ logHeight c⁻¹ +
    (ack 13 28 * (primeLogCount fun v : HeightOneSpectrum (𝓞 F) ↦
      ∃ i, v.valuation F (c i) ≠ 1) +
      ack 13 (finrank ℚ F + n) * (1 + Real.log |(discr F : ℝ)|))

/-- Exact `FourTermEquation.Arithmetic.PlaneOctic.OffLines` predicate. -/
def OffLines : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (N : ℕ), 7 ≤ N → N ≠ 8 → ∀ c x : Fin 4 → F,
    (∀ i, c i ≠ 0) → ∑ i, c i * x i ^ N = 0 →
      (∀ i j, i ≠ j → c i * x i ^ N + c j * x j ^ N ≠ 0) → HeightLe 29 N c x

/-- Exact `FueterPolyaExplicit.Arithmetic.Deduction.RationalValues.InjectiveFrom` predicate. -/
def InjectiveFrom (z : ℕ) : Prop :=
  ∀ n : ℕ, Odd n → (fun x : ℕ ↦ 2 ^ x)^[6] z ≤ n →
    Function.Injective fun p : ℚ × ℚ ↦ p.1 ^ n + 3 * p.2 ^ n

/-- Exact `FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.RatInjective` predicate. -/
def RatInjective (N : ℕ) : Prop :=
  ∀ n : ℕ, Odd n → N < n → Function.Injective fun z : ℚ × ℚ ↦ z.1 ^ n + 3 * z.2 ^ n

lemma nat_pow_eq_three_mul_pow_zero {n : ℕ} (hn : 2 ≤ n) :
    ∀ A B : ℕ, A ^ n = 3 * B ^ n → A = 0 ∧ B = 0 := by
  intro A
  induction A using Nat.strong_induction_on with
  | ind A ih =>
    intro B hAB
    rcases Nat.eq_zero_or_pos B with rfl | hB_pos
    · simp only [zero_pow (by omega : n ≠ 0), mul_zero] at hAB
      exact ⟨eq_zero_of_pow_eq_zero hAB, rfl⟩
    · have hdvdA : 3 ∣ A := Nat.prime_three.dvd_of_dvd_pow (⟨B ^ n, hAB⟩ : 3 ∣ A ^ n)
      obtain ⟨A', rfl⟩ := hdvdA
      have hA_pos : 0 < 3 * A' := by
        by_contra h0
        have hAz : 3 * A' = 0 := by omega
        rw [hAz, zero_pow (by omega : n ≠ 0)] at hAB
        have hBn : B ^ n > 0 := Nat.pow_pos hB_pos
        omega
      have hn_split : n = (n - 1) + 1 := by omega
      have hstep1 : 3 ^ (n - 1) * A' ^ n = B ^ n := by
        have hmul3 : 3 * (3 ^ (n - 1) * A' ^ n) = 3 * B ^ n := by
          calc 3 * (3 ^ (n - 1) * A' ^ n) = 3 ^ ((n - 1) + 1) * A' ^ n := by
                rw [pow_succ', mul_assoc]
            _ = (3 * A') ^ n := by rw [← hn_split, ← mul_pow]
            _ = 3 * B ^ n := hAB
        omega
      have hdvdB : 3 ∣ B := by
        have h3_dvd_pow : 3 ∣ 3 ^ (n - 1) := dvd_pow_self 3 (by omega : n - 1 ≠ 0)
        exact Nat.prime_three.dvd_of_dvd_pow (dvd_trans h3_dvd_pow ⟨A' ^ n, hstep1.symm⟩)
      obtain ⟨B', rfl⟩ := hdvdB
      have hstep2 : A' ^ n = 3 * B' ^ n := by
        have hmul_p : 3 ^ (n - 1) * A' ^ n = 3 ^ (n - 1) * (3 * B' ^ n) := by
          calc 3 ^ (n - 1) * A' ^ n = (3 * B') ^ n := hstep1
            _ = 3 ^ n * B' ^ n := mul_pow 3 B' n
            _ = (3 ^ (n - 1) * 3) * B' ^ n := by
                conv_lhs => arg 1; rw [hn_split, pow_succ]
            _ = 3 ^ (n - 1) * (3 * B' ^ n) := by ring
        have hp_pos : 0 < 3 ^ (n - 1) := Nat.pow_pos (by omega)
        exact Nat.eq_of_mul_eq_mul_left hp_pos hmul_p
      have ⟨hA'0, hB'0⟩ := ih A' (by omega) B' hstep2
      subst hB'0
      omega

/-- Irrationality of `±3^(1/n)` (`n ≥ 2`): `u^n ± 3 v^n = 0` over `ℚ` forces `u = v = 0`. -/
theorem rat_pow_pm_three_eq_zero {n : ℕ} (hn : 2 ≤ n) {u v : ℚ}
    (h : u ^ n + 3 * v ^ n = 0 ∨ u ^ n - 3 * v ^ n = 0) : u = 0 ∧ v = 0 := by
  let D : ℕ := u.den * v.den
  have hD_pos : 0 < D := Nat.mul_pos u.den_pos v.den_pos
  have hD_q : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  let A : ℤ := u.num * (v.den : ℤ)
  let B : ℤ := v.num * (u.den : ℤ)
  have huD : u * (D : ℚ) = (A : ℚ) := by
    calc u * (D : ℚ) = (u * u.den) * v.den := by dsimp [D]; push_cast; ring
      _ = (A : ℚ) := by dsimp [A]; rw [Rat.mul_den_eq_num]; push_cast; rfl
  have hvD : v * (D : ℚ) = (B : ℚ) := by
    calc v * (D : ℚ) = (v * v.den) * u.den := by dsimp [D]; push_cast; ring
      _ = (B : ℚ) := by dsimp [B]; rw [Rat.mul_den_eq_num]; push_cast; rfl
  have habs : A.natAbs ^ n = 3 * B.natAbs ^ n := by
    have hZ : |A| ^ n = 3 * |B| ^ n := by
      rcases h with hplus | hminus
      · have hmul := congrArg (fun z : ℚ ↦ z * (D : ℚ) ^ n) hplus
        simp only [zero_mul, add_mul, mul_assoc, ← mul_pow, huD, hvD] at hmul
        have hZ0 : A ^ n + 3 * B ^ n = 0 := by exact_mod_cast hmul
        have h1 : |A ^ n| = |-(3 * B ^ n)| := by congr 1; linarith
        simpa [abs_pow, abs_mul] using h1
      · have hmul := congrArg (fun z : ℚ ↦ z * (D : ℚ) ^ n) hminus
        simp only [zero_mul, sub_mul, mul_assoc, ← mul_pow, huD, hvD] at hmul
        have hZ0 : A ^ n - 3 * B ^ n = 0 := by exact_mod_cast hmul
        have h1 : |A ^ n| = |3 * B ^ n| := by congr 1; linarith
        simpa [abs_pow, abs_mul] using h1
    have hN : ((A.natAbs ^ n : ℕ) : ℤ) = ((3 * B.natAbs ^ n : ℕ) : ℤ) := by
      push_cast
      simpa [Int.natCast_natAbs] using hZ
    exact_mod_cast hN
  obtain ⟨hA0, hB0⟩ := nat_pow_eq_three_mul_pow_zero hn A.natAbs B.natAbs habs
  have hAz : (A : ℚ) = 0 := by
    have : A = 0 := Int.natAbs_eq_zero.mp hA0
    simp [this]
  have hBz : (B : ℚ) = 0 := by
    have : B = 0 := Int.natAbs_eq_zero.mp hB0
    simp [this]
  rw [← huD] at hAz
  rw [← hvD] at hBz
  exact ⟨(mul_eq_zero.mp hAz).resolve_right hD_q, (mul_eq_zero.mp hBz).resolve_right hD_q⟩

/-- For odd `n ≥ 3` and any distinct rational collision `p ≠ q` with
`p.1^n + 3 p.2^n = q.1^n + 3 q.2^n`, all six pairwise subsums of `c = ![1, 3, -1, -3]` and
`x = ![p.1, p.2, q.1, q.2]` are nonzero. -/
theorem fueter_fourTerm_offLines {n : ℕ} (hodd : Odd n) (hn : 3 ≤ n)
    {p q : ℚ × ℚ} (hpq : p ≠ q) (heq : p.1 ^ n + 3 * p.2 ^ n = q.1 ^ n + 3 * q.2 ^ n) :
    ∀ i j : Fin 4, i ≠ j →
      (![(1 : ℚ), 3, -1, -3] i) * (![p.1, p.2, q.1, q.2] i) ^ n +
        (![(1 : ℚ), 3, -1, -3] j) * (![p.1, p.2, q.1, q.2] j) ^ n ≠ 0 := by
  have hpow_inj : Function.Injective (fun t : ℚ ↦ t ^ n) := hodd.strictMono_pow.injective
  have hn2 : 2 ≤ n := by omega
  intro i j hij hsum0
  fin_cases i <;> fin_cases j <;> (try exact hij rfl)
  · dsimp at hsum0
    rw [one_mul] at hsum0
    obtain ⟨hp1, hp2⟩ := rat_pow_pm_three_eq_zero hn2 (Or.inl hsum0)
    have hq0 : q.1 ^ n + 3 * q.2 ^ n = 0 := by linarith
    obtain ⟨hq1, hq2⟩ := rat_pow_pm_three_eq_zero hn2 (Or.inl hq0)
    exact hpq (Prod.ext (hp1.trans hq1.symm) (hp2.trans hq2.symm))
  · dsimp at hsum0
    have h1 : p.1 ^ n = q.1 ^ n := by linarith
    have hp1q1 : p.1 = q.1 := hpow_inj h1
    have h2 : p.2 ^ n = q.2 ^ n := by linarith
    exact hpq (Prod.ext hp1q1 (hpow_inj h2))
  · dsimp at hsum0
    obtain ⟨hp1, hq2⟩ :=
      rat_pow_pm_three_eq_zero hn2 (Or.inr (by linarith : p.1 ^ n - 3 * q.2 ^ n = 0))
    have hrem : q.1 ^ n - 3 * p.2 ^ n = 0 := by
      rw [hp1, hq2, zero_pow (by omega : n ≠ 0)] at heq
      linarith
    obtain ⟨hq1, hp2⟩ := rat_pow_pm_three_eq_zero hn2 (Or.inr hrem)
    exact hpq (Prod.ext (hp1.trans hq1.symm) (hp2.trans hq2.symm))
  · dsimp at hsum0
    obtain ⟨hp1, hp2⟩ :=
      rat_pow_pm_three_eq_zero hn2 (Or.inl (by linarith : p.1 ^ n + 3 * p.2 ^ n = 0))
    obtain ⟨hq1, hq2⟩ :=
      rat_pow_pm_three_eq_zero hn2 (Or.inl (by linarith : q.1 ^ n + 3 * q.2 ^ n = 0))
    exact hpq (Prod.ext (hp1.trans hq1.symm) (hp2.trans hq2.symm))
  · dsimp at hsum0
    obtain ⟨hq1, hp2⟩ :=
      rat_pow_pm_three_eq_zero hn2 (Or.inr (by linarith : q.1 ^ n - 3 * p.2 ^ n = 0))
    have hrem : p.1 ^ n - 3 * q.2 ^ n = 0 := by
      rw [hq1, hp2, zero_pow (by omega : n ≠ 0)] at heq
      linarith
    obtain ⟨hp1, hq2⟩ := rat_pow_pm_three_eq_zero hn2 (Or.inr hrem)
    exact hpq (Prod.ext (hp1.trans hq1.symm) (hp2.trans hq2.symm))
  · dsimp at hsum0
    have h2 : p.2 ^ n = q.2 ^ n := by linarith
    have hp2q2 : p.2 = q.2 := hpow_inj h2
    have h1 : p.1 ^ n = q.1 ^ n := by linarith
    exact hpq (Prod.ext (hpow_inj h1) hp2q2)
  · dsimp at hsum0
    have h1 : p.1 ^ n = q.1 ^ n := by linarith
    have h2 : p.2 ^ n = q.2 ^ n := by linarith
    exact hpq (Prod.ext (hpow_inj h1) (hpow_inj h2))
  · dsimp at hsum0
    obtain ⟨hq1, hp2⟩ :=
      rat_pow_pm_three_eq_zero hn2 (Or.inr (by linarith : q.1 ^ n - 3 * p.2 ^ n = 0))
    have hrem : p.1 ^ n - 3 * q.2 ^ n = 0 := by
      rw [hq1, hp2, zero_pow (by omega : n ≠ 0)] at heq
      linarith
    obtain ⟨hp1, hq2⟩ := rat_pow_pm_three_eq_zero hn2 (Or.inr hrem)
    exact hpq (Prod.ext (hp1.trans hq1.symm) (hp2.trans hq2.symm))
  · dsimp at hsum0
    obtain ⟨hq1, hq2⟩ :=
      rat_pow_pm_three_eq_zero hn2 (Or.inl (by linarith : q.1 ^ n + 3 * q.2 ^ n = 0))
    obtain ⟨hp1, hp2⟩ :=
      rat_pow_pm_three_eq_zero hn2 (Or.inl (by linarith : p.1 ^ n + 3 * p.2 ^ n = 0))
    exact hpq (Prod.ext (hp1.trans hq1.symm) (hp2.trans hq2.symm))
  · dsimp at hsum0
    obtain ⟨hp1, hq2⟩ :=
      rat_pow_pm_three_eq_zero hn2 (Or.inr (by linarith : p.1 ^ n - 3 * q.2 ^ n = 0))
    have hrem : q.1 ^ n - 3 * p.2 ^ n = 0 := by
      rw [hp1, hq2, zero_pow (by omega : n ≠ 0)] at heq
      linarith
    obtain ⟨hq1, hp2⟩ := rat_pow_pm_three_eq_zero hn2 (Or.inr hrem)
    exact hpq (Prod.ext (hp1.trans hq1.symm) (hp2.trans hq2.symm))
  · dsimp at hsum0
    have h2 : p.2 ^ n = q.2 ^ n := by linarith
    have h1 : p.1 ^ n = q.1 ^ n := by linarith
    exact hpq (Prod.ext (hpow_inj h1) (hpow_inj h2))
  · dsimp at hsum0
    obtain ⟨hq1, hq2⟩ :=
      rat_pow_pm_three_eq_zero hn2 (Or.inl (by linarith : q.1 ^ n + 3 * q.2 ^ n = 0))
    obtain ⟨hp1, hp2⟩ :=
      rat_pow_pm_three_eq_zero hn2 (Or.inl (by linarith : p.1 ^ n + 3 * p.2 ^ n = 0))
    exact hpq (Prod.ext (hp1.trans hq1.symm) (hp2.trans hq2.symm))

/-- **Balanced-Ternary Projective Collision Height Lower Bound:** Any distinct collision
`p.1^n + 3 p.2^n = q.1^n + 3 q.2^n` (`p ≠ q`, odd `n`) satisfies
`Real.log 2 ≤ Height.logHeight ![p.1, p.2, q.1, q.2]`. -/
theorem fueter_collision_logHeight_ge_log_two {n : ℕ} (hodd : Odd n)
    {p q : ℚ × ℚ} (hpq : p ≠ q) (heq : p.1 ^ n + 3 * p.2 ^ n = q.1 ^ n + 3 * q.2 ^ n) :
    Real.log 2 ≤ logHeight ![p.1, p.2, q.1, q.2] := by
  let x : Fin 4 → ℚ := ![p.1, p.2, q.1, q.2]
  let D : ℕ := p.1.den * p.2.den * q.1.den * q.2.den
  have hD_pos : 0 < D :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos p.1.den_pos p.2.den_pos) q.1.den_pos) q.2.den_pos
  have hD_q : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  let Z : Fin 4 → ℤ :=
    ![p.1.num * (p.2.den : ℤ) * (q.1.den : ℤ) * (q.2.den : ℤ),
      p.2.num * (p.1.den : ℤ) * (q.1.den : ℤ) * (q.2.den : ℤ),
      q.1.num * (p.1.den : ℤ) * (p.2.den : ℤ) * (q.2.den : ℤ),
      q.2.num * (p.1.den : ℤ) * (p.2.den : ℤ) * (q.1.den : ℤ)]
  have hDx : ∀ i : Fin 4, (D : ℚ) * x i = (Z i : ℚ) := by
    intro i
    fin_cases i
    · dsimp [D, Z, x]; push_cast
      calc ((p.1.den : ℚ) * p.2.den * q.1.den * q.2.den) * p.1
          = (p.1 * p.1.den) * p.2.den * q.1.den * q.2.den := by ring
        _ = p.1.num * p.2.den * q.1.den * q.2.den := by rw [Rat.mul_den_eq_num]
    · dsimp [D, Z, x]; push_cast
      calc ((p.1.den : ℚ) * p.2.den * q.1.den * q.2.den) * p.2
          = (p.2 * p.2.den) * p.1.den * q.1.den * q.2.den := by ring
        _ = p.2.num * p.1.den * q.1.den * q.2.den := by rw [Rat.mul_den_eq_num]
    · dsimp [D, Z, x]; push_cast
      calc ((p.1.den : ℚ) * p.2.den * q.1.den * q.2.den) * q.1
          = (q.1 * q.1.den) * p.1.den * p.2.den * q.2.den := by ring
        _ = q.1.num * p.1.den * p.2.den * q.2.den := by rw [Rat.mul_den_eq_num]
    · dsimp [D, Z, x]; push_cast
      calc ((p.1.den : ℚ) * p.2.den * q.1.den * q.2.den) * q.2
          = (q.2 * q.2.den) * p.1.den * p.2.den * q.1.den := by ring
        _ = q.2.num * p.1.den * p.2.den * q.1.den := by rw [Rat.mul_den_eq_num]
  let g_nat : ℕ := (Finset.univ.gcd Z).natAbs
  have hZ_ne : ∃ i : Fin 4, Z i ≠ 0 := by
    by_contra hall0
    push Not at hall0
    have hx0 : ∀ i : Fin 4, x i = 0 := fun i ↦ by
      have h1 := hDx i
      rw [hall0 i, Int.cast_zero] at h1
      exact (mul_eq_zero.mp h1).resolve_left hD_q
    exact hpq (Prod.ext ((hx0 0).trans (hx0 2).symm) ((hx0 1).trans (hx0 3).symm))
  have hg_pos : 0 < g_nat := by
    obtain ⟨i₀, hi₀⟩ := hZ_ne
    have hdvd0 : Finset.univ.gcd Z ∣ Z i₀ := Finset.gcd_dvd (Finset.mem_univ i₀)
    have hne0 : Finset.univ.gcd Z ≠ 0 := fun hz ↦ hi₀ (zero_dvd_iff.mp (hz ▸ hdvd0))
    exact Int.natAbs_pos.mpr hne0
  have hg_dvd : ∀ i : Fin 4, (g_nat : ℤ) ∣ Z i := fun i ↦
    Int.natAbs_dvd.mpr (Finset.gcd_dvd (Finset.mem_univ i))
  let W : Fin 4 → ℤ := fun i ↦ Z i / (g_nat : ℤ)
  have hZ_eq : ∀ i : Fin 4, Z i = (g_nat : ℤ) * W i := fun i ↦
    (Int.mul_ediv_cancel' (hg_dvd i)).symm
  have hW_gcd : Finset.univ.gcd W = 1 := by
    let dW : ℤ := Finset.univ.gcd W
    have hdvd_g : ((g_nat : ℤ) * dW) ∣ Finset.univ.gcd Z := by
      refine Finset.dvd_gcd fun i _ ↦ ?_
      rw [hZ_eq i]
      exact mul_dvd_mul_left (g_nat : ℤ) (Finset.gcd_dvd (Finset.mem_univ i))
    have hnat_dvd : g_nat * dW.natAbs ∣ g_nat := by
      have := Int.natAbs_dvd_natAbs.mpr hdvd_g
      rwa [Int.natAbs_mul, Int.natAbs_natCast] at this
    have hdW_abs1 : dW.natAbs = 1 := by
      have hle : g_nat * dW.natAbs ≤ g_nat * 1 := by
        simpa using Nat.le_of_dvd hg_pos hnat_dvd
      have hdW_ne0 : dW.natAbs ≠ 0 := by
        intro h0
        obtain ⟨i₀, hi₀⟩ := hZ_ne
        have hd0 : dW = 0 := Int.natAbs_eq_zero.mp h0
        have hw0 : W i₀ = 0 := zero_dvd_iff.mp (hd0 ▸ Finset.gcd_dvd (Finset.mem_univ i₀))
        apply hi₀
        rw [hZ_eq i₀, hw0, mul_zero]
      have hle1 : dW.natAbs ≤ 1 := Nat.le_of_mul_le_mul_left hle hg_pos
      omega
    have hdW_dvd1 : dW ∣ (1 : ℤ) := by
      have habs : |dW| = 1 := by rw [← Int.natCast_natAbs, hdW_abs1]; norm_num
      rcases eq_or_eq_neg_of_abs_eq habs with hd1 | hdm1
      · rw [hd1]
      · rw [hdm1]; exact ⟨-1, by norm_num⟩
    calc Finset.univ.gcd W = normalize dW := (Finset.normalize_gcd).symm
      _ = normalize (1 : ℤ) := normalize_eq_normalize hdW_dvd1 (one_dvd dW)
      _ = 1 := normalize_one
  have hg_q : (g_nat : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
  have hscale : ((D : ℚ) / (g_nat : ℚ)) • x = ((↑) : ℤ → ℚ) ∘ W := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply]
    rw [div_mul_eq_mul_div, hDx i, hZ_eq i]
    push_cast
    exact mul_div_cancel_left₀ _ hg_q
  have hlogH : logHeight x = Real.log ↑(⨆ i : Fin 4, |W i|) := by
    rw [← logHeight_smul_eq_logHeight x (div_ne_zero hD_q hg_q), hscale,
      Rat.logHeight_eq_max_abs_of_gcd_eq_one hW_gcd]
  rw [hlogH]
  have hmax_ge2 : (2 : ℤ) ≤ ⨆ i : Fin 4, |W i| := by
    by_contra hlt2
    push Not at hlt2
    have hall_le1 : ∀ i : Fin 4, |W i| ≤ 1 := fun i ↦ by
      have hle_sup : |W i| ≤ ⨆ j : Fin 4, |W j| :=
        le_ciSup (f := fun j : Fin 4 ↦ |W j|) (Finite.bddAbove_range _) i
      omega
    have hpow_self : ∀ z : ℤ, |z| ≤ 1 → z ^ n = z := by
      intro z hz
      obtain ⟨k, rfl⟩ := hodd
      have hcases : z = -1 ∨ z = 0 ∨ z = 1 := by
        have := abs_le.mp hz; omega
      rcases hcases with rfl | rfl | rfl
      · rw [pow_add, pow_mul]; norm_num
      · exact zero_pow (by omega)
      · exact one_pow _
    have hW_eq_pow : W 0 ^ n + 3 * W 1 ^ n = W 2 ^ n + 3 * W 3 ^ n := by
      have hscale_i : ∀ i : Fin 4, (W i : ℚ) = ((D : ℚ) / (g_nat : ℚ)) * x i :=
        fun i ↦ (congrFun hscale i).symm
      have hQ_pow : (W 0 : ℚ) ^ n + 3 * (W 1 : ℚ) ^ n =
          (W 2 : ℚ) ^ n + 3 * (W 3 : ℚ) ^ n := by
        have hx0 : x 0 = p.1 := rfl
        have hx1 : x 1 = p.2 := rfl
        have hx2 : x 2 = q.1 := rfl
        have hx3 : x 3 = q.2 := rfl
        rw [hscale_i 0, hscale_i 1, hscale_i 2, hscale_i 3, hx0, hx1, hx2, hx3,
          mul_pow, mul_pow, mul_pow, mul_pow]
        linear_combination ((D : ℚ) / (g_nat : ℚ)) ^ n * heq
      exact_mod_cast hQ_pow
    rw [hpow_self _ (hall_le1 0), hpow_self _ (hall_le1 1),
      hpow_self _ (hall_le1 2), hpow_self _ (hall_le1 3)] at hW_eq_pow
    have h0 := abs_le.mp (hall_le1 0)
    have h1 := abs_le.mp (hall_le1 1)
    have h2 := abs_le.mp (hall_le1 2)
    have h3 := abs_le.mp (hall_le1 3)
    have hW02 : W 0 = W 2 := by omega
    have hW13 : W 1 = W 3 := by omega
    have hx_eq : ∀ i j : Fin 4, W i = W j → x i = x j := fun i j hwij ↦ by
      have hi := congrFun hscale i
      have hj := congrFun hscale j
      simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply] at hi hj
      rw [hwij, ← hj] at hi
      exact mul_left_cancel₀ (div_ne_zero hD_q hg_q) hi
    exact hpq (Prod.ext (hx_eq 0 2 hW02) (hx_eq 1 3 hW13))
  exact Real.log_le_log (by norm_num) (by exact_mod_cast hmax_ge2)

lemma primeLogCount_fueter_coeffs_le :
    primeLogCount (fun v : HeightOneSpectrum (𝓞 ℚ) ↦
      ∃ i : Fin 4, v.valuation ℚ (![(1 : ℚ), 3, -1, -3] i) ≠ 1) ≤ Real.log 3 := by
  let P : HeightOneSpectrum (𝓞 ℚ) → Prop := fun v ↦
    ∃ i : Fin 4, v.valuation ℚ (![(1 : ℚ), 3, -1, -3] i) ≠ 1
  have hP_imp_mem3 : ∀ v : HeightOneSpectrum (𝓞 ℚ), P v → (3 : 𝓞 ℚ) ∈ v.asIdeal := by
    rintro v ⟨i, hi⟩
    have h3_map : algebraMap (𝓞 ℚ) ℚ (3 : 𝓞 ℚ) = (3 : ℚ) := map_ofNat _ 3
    fin_cases i
    · simp at hi
    · dsimp at hi
      rw [← h3_map] at hi
      by_contra hnot
      exact hi ((v.valuation_eq_one_iff_notMem).mpr hnot)
    · dsimp at hi
      rw [Valuation.map_neg, map_one] at hi
      exact False.elim (hi rfl)
    · dsimp at hi
      rw [show (-3 : ℚ) = -(3 : ℚ) by norm_num, Valuation.map_neg, ← h3_map] at hi
      by_contra hnot
      exact hi ((v.valuation_eq_one_iff_notMem).mpr hnot)
  have hP_unique : ∀ v₁ v₂ : HeightOneSpectrum (𝓞 ℚ), P v₁ → P v₂ → v₁ = v₂ := by
    intro v₁ v₂ hv₁ hv₂
    have hchar : ∀ (v : HeightOneSpectrum (𝓞 ℚ)), (3 : 𝓞 ℚ) ∈ v.asIdeal →
        ∀ w : 𝓞 ℚ, w ∈ v.asIdeal ↔ (3 : ℤ) ∣ Rat.ringOfIntegersEquiv w := by
      intro v h3v w
      let m : ℤ := Rat.ringOfIntegersEquiv w
      have hw_eq : w = (m : 𝓞 ℚ) := by
        apply Rat.ringOfIntegersEquiv.injective
        simp [m]
      change w ∈ v.asIdeal ↔ (3 : ℤ) ∣ m
      rw [hw_eq]
      constructor
      · intro hmem
        by_contra hnot_dvd
        have hrem_cases : m % 3 = 1 ∨ m % 3 = 2 := by omega
        have hrem_mem : ((m % 3 : ℤ) : 𝓞 ℚ) ∈ v.asIdeal := by
          have : ((m % 3 : ℤ) : 𝓞 ℚ) = (m : 𝓞 ℚ) - ((m / 3 : ℤ) : 𝓞 ℚ) * (3 : 𝓞 ℚ) := by
            exact_mod_cast (show m % 3 = m - (m / 3) * 3 by omega)
          rw [this]
          exact v.asIdeal.sub_mem hmem (v.asIdeal.mul_mem_left _ h3v)
        have hone_mem : (1 : 𝓞 ℚ) ∈ v.asIdeal := by
          rcases hrem_cases with hr1 | hr2
          · simpa [hr1] using hrem_mem
          · rw [hr2] at hrem_mem
            have : (1 : 𝓞 ℚ) = (3 : 𝓞 ℚ) - ((2 : ℤ) : 𝓞 ℚ) := by norm_num
            rw [this]
            exact v.asIdeal.sub_mem h3v hrem_mem
        exact v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hone_mem isUnit_one)
      · rintro ⟨k, hk⟩
        have hm_eq : (m : 𝓞 ℚ) = (3 : 𝓞 ℚ) * (k : 𝓞 ℚ) := by
          rw [hk]; norm_cast
        rw [hm_eq]
        exact v.asIdeal.mul_mem_right _ h3v
    refine HeightOneSpectrum.ext (Ideal.ext fun w ↦ ?_)
    rw [hchar v₁ (hP_imp_mem3 v₁ hv₁) w, hchar v₂ (hP_imp_mem3 v₂ hv₂) w]
  have hnorm_le3 : ∀ v : HeightOneSpectrum (𝓞 ℚ), P v → Ideal.absNorm v.asIdeal ≤ 3 := by
    intro v hv
    have hdvd : (Ideal.absNorm v.asIdeal : ℤ) ∣ Algebra.norm ℤ (3 : 𝓞 ℚ) :=
      Ideal.absNorm_dvd_norm_of_mem (hP_imp_mem3 v hv)
    have hfinrank : Module.finrank ℤ (𝓞 ℚ) = 1 := by
      rw [LinearEquiv.finrank_eq Rat.ringOfIntegersEquiv.toAddEquiv.toIntLinearEquiv,
        Module.finrank_self]
    have hnorm3 : Algebra.norm ℤ (3 : 𝓞 ℚ) = 3 := by
      have hcast : (3 : 𝓞 ℚ) = ((3 : ℕ) : 𝓞 ℚ) := by norm_num
      rw [hcast, Algebra.norm_natCast ℤ, hfinrank, pow_one]
      norm_num
    rw [hnorm3] at hdvd
    have hnat_dvd : Ideal.absNorm v.asIdeal ∣ 3 := by
      simpa using Int.natAbs_dvd_natAbs.mpr hdvd
    exact Nat.le_of_dvd (by omega) hnat_dvd
  unfold primeLogCount
  change (∑ᶠ (v : HeightOneSpectrum (𝓞 ℚ)) (_ : P v), Real.log (Ideal.absNorm v.asIdeal)) ≤
    Real.log 3
  by_cases hex : ∃ v : HeightOneSpectrum (𝓞 ℚ), P v
  · obtain ⟨v₀, hv₀⟩ := hex
    rw [finsum_eq_single _ v₀]
    · have hsingle :
          (∑ᶠ (_ : P v₀), Real.log (Ideal.absNorm v₀.asIdeal)) =
            Real.log (Ideal.absNorm v₀.asIdeal) := by simp [hv₀]
      rw [hsingle]
      have hle3 : (Ideal.absNorm v₀.asIdeal : ℝ) ≤ 3 := by
        exact_mod_cast hnorm_le3 v₀ hv₀
      by_cases hpos : 0 < Ideal.absNorm v₀.asIdeal
      · exact Real.log_le_log (by exact_mod_cast hpos) hle3
      · have hz : Ideal.absNorm v₀.asIdeal = 0 := by omega
        rw [hz, Nat.cast_zero, Real.log_zero]
        exact Real.log_nonneg (by norm_num)
    · intro v hv_ne
      have hnot : ¬ P v := fun hv ↦ hv_ne (hP_unique v v₀ hv hv₀)
      simp [hnot]
  · push Not at hex
    rw [finsum_eq_zero_of_forall_eq_zero fun v ↦ by simp [hex v]]
    exact Real.log_nonneg (by norm_num)

/-- **Four-Term `OffLines` Reduction to `FueterPolyaExplicit.InjectiveFrom`:**
`FourTermEquation.Arithmetic.PlaneOctic.OffLines` unconditionally implies
`FueterPolyaExplicit.Arithmetic.Deduction.RationalValues.InjectiveFrom (ack 13 30)`. -/
theorem offLines_imp_injectiveFrom : OffLines → InjectiveFrom (ack 13 30) := by
  intro hOff n hodd hn_ge p q heq
  by_contra hpq
  have hack_gt30 : 30 < ack 13 30 := lt_ack_right 13 30
  have h2pow_ge : ∀ m : ℕ, 30 ≤ m → 9 * m ≤ (fun k : ℕ ↦ 2 ^ k)^[6] m := by
    intro m hm
    have hstep : ∀ k : ℕ, k ≤ 2 ^ k := fun k ↦ Nat.le_of_lt k.lt_two_pow_self
    have h1 : 9 * m ≤ 2 ^ m := by
      induction m, hm using Nat.le_induction with
      | base => norm_num
      | succ k hk ih =>
        rw [pow_succ]
        omega
    have h5 : 2 ^ m ≤ (fun k : ℕ ↦ 2 ^ k)^[5] (2 ^ m) := by
      calc 2 ^ m ≤ 2 ^ (2 ^ m) := hstep _
        _ ≤ 2 ^ (2 ^ (2 ^ m)) := hstep _
        _ ≤ 2 ^ (2 ^ (2 ^ (2 ^ m))) := hstep _
        _ ≤ 2 ^ (2 ^ (2 ^ (2 ^ (2 ^ m)))) := hstep _
        _ ≤ 2 ^ (2 ^ (2 ^ (2 ^ (2 ^ (2 ^ m))))) := hstep _
    exact le_trans h1 h5
  have hn_ge_9ack : 9 * ack 13 30 ≤ n :=
    le_trans (h2pow_ge (ack 13 30) hack_gt30.le) hn_ge
  have hn7 : 7 ≤ n := by omega
  have hn8 : n ≠ 8 := by
    rintro rfl
    obtain ⟨k, hk⟩ := hodd
    omega
  let c : Fin 4 → ℚ := ![(1 : ℚ), 3, -1, -3]
  let x : Fin 4 → ℚ := ![p.1, p.2, q.1, q.2]
  have hc_ne : ∀ i : Fin 4, c i ≠ 0 := fun i ↦ by fin_cases i <;> norm_num [c]
  have hsum0 : ∑ i : Fin 4, c i * x i ^ n = 0 := by
    rw [Fin.sum_univ_four]
    dsimp [c, x]
    linarith
  have hoff : ∀ i j : Fin 4, i ≠ j → c i * x i ^ n + c j * x j ^ n ≠ 0 :=
    fueter_fourTerm_offLines hodd (by omega) hpq heq
  have hHle : HeightLe 29 n c x := hOff ℚ n hn7 hn8 c x hc_ne hsum0 hoff
  unfold HeightLe at hHle
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have hhalf := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    rw [one_div, Real.log_inv] at hhalf
    linarith
  have hx_ge : (1 / 2 : ℝ) ≤ logHeight x :=
    le_trans hlog2_ge (fueter_collision_logHeight_ge_log_two hodd hpq heq)
  have hlhs_ge : (9 / 2 : ℝ) * (ack 13 30 : ℝ) ≤ (n : ℝ) * logHeight x := by
    have hn_cast : (9 : ℝ) * (ack 13 30 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge_9ack
    calc (9 / 2 : ℝ) * (ack 13 30 : ℝ)
        = ((9 : ℝ) * (ack 13 30 : ℝ)) * (1 / 2 : ℝ) := by ring
      _ ≤ (n : ℝ) * logHeight x :=
          mul_le_mul hn_cast hx_ge (by norm_num) (by positivity)
  have hlog3_le2 : Real.log 3 ≤ 2 := by
    have h3 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
    linarith
  have hcinv_le : logHeight c⁻¹ ≤ Real.log 3 := by
    let w : Fin 4 → ℤ := ![3, 1, -3, -1]
    have hscale_c : (3 : ℚ) • c⁻¹ = ((↑) : ℤ → ℚ) ∘ w := by
      ext i; fin_cases i <;> norm_num [c, w]
    have hw_gcd : Finset.univ.gcd w = 1 := by
      have hdvd1 : Finset.univ.gcd w ∣ (1 : ℤ) :=
        Finset.gcd_dvd (Finset.mem_univ (1 : Fin 4))
      calc Finset.univ.gcd w = normalize (Finset.univ.gcd w) := (Finset.normalize_gcd).symm
        _ = normalize (1 : ℤ) := normalize_eq_normalize hdvd1 (one_dvd _)
        _ = 1 := normalize_one
    rw [← logHeight_smul_eq_logHeight c⁻¹ (by norm_num : (3 : ℚ) ≠ 0), hscale_c,
      Rat.logHeight_eq_max_abs_of_gcd_eq_one hw_gcd]
    have hsup_le : (⨆ i : Fin 4, |w i|) ≤ 3 :=
      ciSup_le fun i ↦ by fin_cases i <;> norm_num [w]
    have hsup_pos : (1 : ℤ) ≤ ⨆ i : Fin 4, |w i| :=
      le_ciSup_of_le (Finite.bddAbove_range _) (1 : Fin 4) (by norm_num [w])
    exact Real.log_le_log (by exact_mod_cast hsup_pos) (by exact_mod_cast hsup_le)
  have hcount_le : primeLogCount (fun v : HeightOneSpectrum (𝓞 ℚ) ↦
      ∃ i, v.valuation ℚ (c i) ≠ 1) ≤ Real.log 3 := primeLogCount_fueter_coeffs_le
  have hfinrank_Q : finrank ℚ ℚ + 29 = 30 := by
    rw [Module.finrank_self]
  have hdiscr_Q : Real.log |(discr ℚ : ℝ)| = 0 := by
    rw [Rat.numberField_discr]
    simp
  have hack_28_le : (ack 13 28 : ℝ) ≤ (ack 13 30 : ℝ) := by
    exact_mod_cast (ack_mono_right 13 (by omega : 28 ≤ 30))
  have hack_ge30 : (30 : ℝ) ≤ (ack 13 30 : ℝ) := by
    exact_mod_cast hack_gt30.le
  rw [hfinrank_Q, hdiscr_Q, add_zero, mul_one] at hHle
  have hcount_mul_le : (ack 13 28 : ℝ) *
      primeLogCount (fun v : HeightOneSpectrum (𝓞 ℚ) ↦ ∃ i, v.valuation ℚ (c i) ≠ 1) ≤
      2 * (ack 13 30 : ℝ) := by
    have h1 : (ack 13 28 : ℝ) *
        primeLogCount (fun v : HeightOneSpectrum (𝓞 ℚ) ↦ ∃ i, v.valuation ℚ (c i) ≠ 1) ≤
        (ack 13 28 : ℝ) * 2 :=
      mul_le_mul_of_nonneg_left (le_trans hcount_le hlog3_le2) (by positivity)
    linarith
  linarith [le_trans hcinv_le hlog3_le2]

/-- Existential threshold corollary for `FueterPolyaExplicit`. -/
theorem offLines_imp_exists_injectiveFrom : OffLines → ∃ z : ℕ, InjectiveFrom z :=
  fun h ↦ ⟨ack 13 30, offLines_imp_injectiveFrom h⟩

/-- Existential `RatInjective` corollary for `FueterPolyaConjecture`. -/
theorem offLines_imp_exists_ratInjective : OffLines → ∃ N₀ : ℕ, RatInjective N₀ := by
  intro h
  refine ⟨(fun x : ℕ ↦ 2 ^ x)^[6] (ack 13 30), fun n hodd hlt ↦ ?_⟩
  exact offLines_imp_injectiveFrom h n hodd hlt.le

end ArithmeticJets.HeightTransfer
