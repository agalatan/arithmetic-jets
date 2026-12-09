module

public import ArithmeticJets.CMConjugation
public import ArithmeticJets.ExplicitBounds
public import ArithmeticJets.SzpiroAndSerreReductions
public import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

@[expose] public section

section VerbatimSpecs
set_option linter.unusedVariables false
set_option linter.dupNamespace false
set_option linter.style.haveILetI false


namespace TorsionConjecture

namespace AbelianSetting

open CategoryTheory AlgebraicGeometry MonObj NumberField IsDedekindDomain IntermediateField Height
    Module Matrix

abbrev Algebraic := AlgebraicClosure ℚ

abbrev Ground := IntermediateField ℚ Algebraic

structure AbelianVariety (K : Type) [Field K] extends Grp (Over (Spec (.of K))) where
  proper : IsProper X.hom
  integral : GeometricallyIntegral X.hom

variable {K : Ground} {R S : Type} [CommRing R] [CommRing S] {g h m n : ℕ}

noncomputable abbrev specMap (i : R →+* S) : Spec (.of S) ⟶ Spec (.of R) := Spec.map
    (CommRingCat.ofHom i)

namespace AbelianVariety

abbrev Point {F : Type} [Field F] (A : AbelianVariety F) (i : F →+* R) : Type := Over.mk (specMap i)
    ⟶ A.X

variable (A : AbelianVariety K)

noncomputable def dimension : ℕ := ((topologicalKrullDim A.X.left).unbotD 0).toNat

end AbelianVariety

end AbelianSetting

noncomputable section

namespace TorsionPoints

open Module Matrix

def bound (g d : ℕ) : ℕ := (ack 6 (g + 9) * d) ^ ack 6 (g + 9)

end TorsionPoints

end

noncomputable section

namespace TorsionPoints

open AbelianSetting CategoryTheory AlgebraicGeometry MonObj NumberField Module

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {K : Ground} (X : ℕ) (A B : AbelianVariety K)

abbrev GeometricPoint : Type := A.Point (algebraMap K Algebraic)

variable {A} in
def arithmeticAction (s : Algebraic ≃ₐ[K] Algebraic) (P : GeometricPoint A) : GeometricPoint A :=
  (Over.homMk (specMap (s : Algebraic →+* Algebraic)) (by
    simp only [Over.mk_hom, specMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) (RingHom.ext s.commutes)) :
    Over.mk (specMap (algebraMap K Algebraic)) ⟶ Over.mk (specMap (algebraMap K Algebraic))) ≫ P

def IsCM (x : Algebraic) : Prop := ∃ y, ∀ e : Algebraic →+* ℂ, e y = starRingEnd ℂ (e x)

def TorsionCM : Prop :=
  {P : GeometricPoint A | IsOfFinOrder P ∧ ∀ s, (∀ x, IsCM x → s x = x) → arithmeticAction s P =
      P}.encard ≤ X ∧
    {P : A.Point (RingHom.id K) | IsOfFinOrder P}.encard ≤ X

def CMFieldProperties : Prop := (∀ ζ, IsOfFinOrder ζ → IsCM ζ) ∧ ∀ (F : Ground) [NumberField F],
  IsTotallyReal F ∨ IsCMField F → ∀ x ∈ F, IsCM x

end TorsionPoints

end

open AbelianSetting Module in
def Torsion : Prop := ∀ g d (K : Ground) [NumberField K] (A : AbelianVariety K), finrank ℚ K ≤ d →
    A.dimension ≤ g →
  TorsionPoints.TorsionCM (TorsionPoints.bound g d) A

def Statement : Prop :=
  Torsion ∧ TorsionPoints.CMFieldProperties


end TorsionConjecture



namespace SzpiroConjecture

namespace AbcStatement

def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

end AbcStatement

namespace Arithmetic.ExplicitConstantsForm

open AbcStatement

def integerConstant (n : ℕ) : ℕ := tower 3 (12 * n + 90)

def sharpConstant (d n : ℕ) : ℕ := tower (100 * (d + 1)) (d + n)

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
  else if ∃ W', IsModelAt v W W' ∧ ¬ DivAt v W'.Δ (minDiscOrd v W + 1) ∧ ¬ DivAt v W'.c₄ 1 then 1
  else 2

noncomputable def logMinDisc (W : WeierstrassCurve F) : ℝ :=
  (∑ᶠ v : HeightOneSpectrum (𝓞 F), (minDiscOrd v W : ℝ) * log (Ideal.absNorm v.asIdeal)) /
    finrank ℚ F

noncomputable def logTameCond (W : WeierstrassCurve F) : ℝ :=
  (∑ᶠ v : HeightOneSpectrum (𝓞 F), (condExp v W : ℝ) * log (Ideal.absNorm v.asIdeal)) /
    finrank ℚ F

end NumberField

section NumberFieldReduction

variable {F : Type} [Field F] [NumberField F]

end NumberFieldReduction

end Corollaries

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module

def szpiroIndex (m : ℕ) : ℕ := 36 * m + 40

def SzpiroFieldSharpWith (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      logMinDisc W ≤
        (6 + 1 / ((m : ℝ) + 1)) * (logTameCond W + log |(discr F : ℝ)| / d) + C d m

def szpiroFieldSharpConst (C : ℕ → ℕ → ℕ) (d m : ℕ) : ℕ := 7 * C d (szpiroIndex m) + 72

end Corollaries

namespace Corollaries.ConductorCount

open WeierstrassCurve

inductive KodairaSymbol where
  | typeI (n : ℕ)
  | typeII
  | typeIII
  | typeIV
  | typeIStar (n : ℕ)
  | typeIVStar
  | typeIIIStar
  | typeIIStar

def KodairaSymbol.componentCount : KodairaSymbol → ℕ
  | typeI n => max n 1
  | typeII => 1
  | typeIII => 2
  | typeIV => 3
  | typeIStar n => n + 5
  | typeIVStar => 7
  | typeIIIStar => 8
  | typeIIStar => 9

variable {p : ℕ} [Fact p.Prime]

def HasCoefficientOrders (W : WeierstrassCurve ℤ_[p]) (i₁ i₂ i₃ i₄ i₆ : ℕ) : Prop :=
  (p : ℤ_[p]) ^ i₁ ∣ W.a₁ ∧ (p : ℤ_[p]) ^ i₂ ∣ W.a₂ ∧ (p : ℤ_[p]) ^ i₃ ∣ W.a₃ ∧
    (p : ℤ_[p]) ^ i₄ ∣ W.a₄ ∧ (p : ℤ_[p]) ^ i₆ ∣ W.a₆

def HasCuspAtOrigin (W : WeierstrassCurve ℤ_[p]) : Prop :=
  (p : ℤ_[p]) ∣ W.a₃ ∧ (p : ℤ_[p]) ∣ W.a₄ ∧ (p : ℤ_[p]) ∣ W.a₆ ∧ (p : ℤ_[p]) ∣ W.b₂

noncomputable def cubicDisc (W : WeierstrassCurve ℤ_[p]) : ℤ_[p] :=
  W.a₂ ^ 2 * W.a₄ ^ 2 - 4 * W.a₄ ^ 3 - 4 * W.a₂ ^ 3 * W.a₆ + 18 * W.a₂ * W.a₄ * W.a₆ -
    27 * W.a₆ ^ 2

def HasStarOrders (W : WeierstrassCurve ℤ_[p]) (n : ℕ) : Prop :=
  HasCoefficientOrders W 1 1 ((n + 4) / 2) ((n + 5) / 2) (n + 3) ∧ ¬ (p : ℤ_[p]) ^ 2 ∣ W.a₂

def SatisfiesStarCondition (W : WeierstrassCurve ℤ_[p]) (n : ℕ) : Prop :=
  if Odd n then ¬ (p : ℤ_[p]) ^ (n + 4) ∣ W.b₆
  else ¬ (p : ℤ_[p]) ^ (n + 5) ∣ W.a₄ ^ 2 - 4 * W.a₂ * W.a₆

def IsTateForm (W : WeierstrassCurve ℤ_[p]) : KodairaSymbol → Prop
  | .typeI n => (p : ℤ_[p]) ^ n ∣ W.Δ ∧ ¬ (p : ℤ_[p]) ^ (n + 1) ∣ W.Δ ∧
      (n = 0 ∨ ¬ (p : ℤ_[p]) ∣ W.c₄)
  | .typeII => HasCuspAtOrigin W ∧ ¬ (p : ℤ_[p]) ^ 2 ∣ W.a₆
  | .typeIII => HasCuspAtOrigin W ∧ (p : ℤ_[p]) ^ 2 ∣ W.a₆ ∧ ¬ (p : ℤ_[p]) ^ 3 ∣ W.b₈
  | .typeIV => HasCuspAtOrigin W ∧ (p : ℤ_[p]) ^ 2 ∣ W.a₆ ∧ (p : ℤ_[p]) ^ 3 ∣ W.b₈ ∧
      ¬ (p : ℤ_[p]) ^ 3 ∣ W.b₆
  | .typeIStar 0 => HasCoefficientOrders W 1 1 2 2 3 ∧ ¬ (p : ℤ_[p]) ^ 7 ∣ cubicDisc W
  | .typeIStar (n + 1) => HasStarOrders W (n + 1) ∧ SatisfiesStarCondition W (n + 1)
  | .typeIVStar => HasCoefficientOrders W 1 2 2 3 4 ∧ ¬ (p : ℤ_[p]) ^ 5 ∣ W.b₆
  | .typeIIIStar => HasCoefficientOrders W 1 2 3 3 5 ∧ ¬ (p : ℤ_[p]) ^ 4 ∣ W.a₄
  | .typeIIStar => HasCoefficientOrders W 1 2 3 4 5 ∧ ¬ (p : ℤ_[p]) ^ 6 ∣ W.a₆

def IsModelOf (W : WeierstrassCurve ℤ_[p]) (E : WeierstrassCurve ℚ_[p]) : Prop :=
  ∃ C : VariableChange ℚ_[p], C • E = W.baseChange ℚ_[p]

def oggValues (E : WeierstrassCurve ℚ_[p]) : Set ℕ :=
  {f | ∃ (W : WeierstrassCurve ℤ_[p]) (κ : KodairaSymbol), IsModelOf W E ∧ IsTateForm W κ ∧
    f + κ.componentCount = W.Δ.valuation + 1}

noncomputable def conductorExponent (E : WeierstrassCurve ℚ_[p]) : ℕ := sInf (oggValues E)

noncomputable def conductor (E : WeierstrassCurve ℚ) : ℕ :=
  ∏ᶠ p : Nat.Primes,
    haveI : Fact (p : ℕ).Prime := ⟨p.2⟩
    (p : ℕ) ^ conductorExponent (E.baseChange ℚ_[p])

end Corollaries.ConductorCount

namespace Corollaries

open AbcStatement Real Module NumberField Height UpperHalfPlane CongruenceSubgroup

open scoped MatrixGroups ModularForm Classical

noncomputable def sizeRoot (ε K : ℝ) (N : ℕ) : ℝ :=
  6 * (K * (36 * (N : ℝ)) ^ (1 + ε)) ^ (1 / (2 * (1 - 5 * ε)))

end Corollaries

def OverField : Prop :=
  Corollaries.SzpiroFieldSharpWith (Corollaries.szpiroFieldSharpConst
      Arithmetic.ExplicitConstantsForm.sharpConstant)

def ConstantComputable : Prop :=
  Computable₂ (Corollaries.szpiroFieldSharpConst Arithmetic.ExplicitConstantsForm.sharpConstant)

open AbcStatement Corollaries Corollaries.ConductorCount Real in
def OverRationals : Prop :=
  ∀ (n : ℕ) (W : WeierstrassCurve ℤ) (_hΔ : W.Δ ≠ 0) (_hW : IsGloballyMinimal W)
    (B : ℝ) (_hB : B = sizeRoot (1 / ((n + 5 : ℕ) + 1))
        (Arithmetic.ExplicitConstantsForm.integerConstant (n + 5))
      (conductor (W.baseChange ℚ))),
    ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) : ℤ) : ℝ) ≤ B ^ 12

def Statement : Prop :=
  OverField ∧
  ConstantComputable ∧
  OverRationals


end SzpiroConjecture

end VerbatimSpecs

/-!
# Unconditional `TorsionConjecture.CMFieldProperties`, `SzpiroConjecture.ConstantComputable`,
# Kodaira–Ogg–Tate Conductor Bounds, and `SzpiroConjectureSharp` Bridges

This section establishes without `sorry` or extra axioms, cross-referencing
`ArithmeticJets.CMConjugation`, `ArithmeticJets.ExplicitBounds`, and
`ArithmeticJets.SzpiroAndSerreReductions`:
1. **Unconditional `TorsionConjecture.TorsionPoints.CMFieldProperties` and Galois Scheme Action
   (`cmFieldProperties_holds`, `torsionConjecture_statement_iff`,
   `arithmeticAction_refl`, `arithmeticAction_trans`, `arithmeticAction_baseChangePoint`):**
   Bridges `TorsionPoints.IsCM` with `ArithmeticJets.CMConjugation.IsCM` to eliminate
   `CMFieldProperties` from `TorsionConjecture.Statement`; proves contravariant Galois action laws
   on `GeometricPoint A` and uniform Galois invariance of `baseChangePoint Q` for every
   `K`-rational point `Q : A.Point (RingHom.id K)`; and proves `TorsionCM.mono`, `bound_mono`
   (including `d₁ = 0`), `primrec₂_bound`, and `computable₂_bound`.
2. **Unconditional `SzpiroConjecture.ConstantComputable` via `ArithmeticJets.ExplicitBounds`
   (`constantComputable_holds`, `szpiroConjecture_statement_iff`):**
   Identifies `AbcStatement.tower`, `sharpConstant`, and `szpiroFieldSharpConst sharpConstant`
   with their `ArithmeticJets.ExplicitBounds` counterparts to discharge `ConstantComputable`
   without duplicating primitive-recursion boilerplate.
3. **Kodaira–Ogg–Tate Local Conductor Bounds & Global Tame Conductor Inequality
   (`KodairaSymbol.one_le_componentCount`, `KodairaSymbol.componentCount_eq_one_iff`,
   `oggValues_le_disc_valuation`, `conductorExponent_le_of_tateForm`,
   `logTameCond_le_two_mul_logMinDisc`):**
   Establishes `1 ≤ κ.componentCount`, classifies single-component Kodaira symbols (`I₀, I₁, II`),
   bounds Ogg conductor exponents via Tate models (`f = 0` for good `I₀` and `f ≤ 1` for
   multiplicative `Iₙ`), and uses `SzpiroConjectureSharp.Corollaries.finite_support_minDiscOrd`
   from `ArithmeticJets.SzpiroAndSerreReductions` to prove `0 ≤ logMinDisc W`,
   `0 ≤ logTameCond W`, and `logTameCond W ≤ 2 * logMinDisc W` whenever `W.Δ ≠ 0`.
4. **Direct `SzpiroConjectureSharp.OverField → SzpiroConjecture.OverField` Bridges
   (`sharpOverFieldConst_le_szpiroConst`, `overField_of_szpiroConjectureSharp`,
   `overField_of_generalisedSzpiroSharp`):**
   Proves `sharpOverFieldConst d m ≤ szpiroFieldSharpConst sharpConstant d m`, i.e.,
   `7 * 2 ^ 2 ^ ((d + 3)! ^ 160 * (36 * m + 42) ^ 2) + 72 ≤ 7 * sharpConstant d (36 * m + 40) + 72`
   for all `d, m : ℕ` and combines it directly with
   `SzpiroConjectureSharp.overField_iff_generalised` from
   `ArithmeticJets.SzpiroAndSerreReductions`.
-/

namespace TorsionConjecture

section CMAndBoundReductions

open AbelianSetting TorsionPoints CategoryTheory AlgebraicGeometry NumberField

lemma isCM_iff_cmConjugation (x : Algebraic) :
    IsCM x ↔ ArithmeticJets.CMConjugation.IsCM x :=
  Iff.rfl

/-- Every finite-order element (root of unity) in `AlgebraicClosure ℚ` satisfies `IsCM`. -/
theorem isCM_of_isOfFinOrder (ζ : Algebraic) (hζ : IsOfFinOrder ζ) : IsCM ζ :=
  ArithmeticJets.CMConjugation.isCM_of_isOfFinOrder hζ

/-- Every element of a totally real or CM subfield `F` of `AlgebraicClosure ℚ` satisfies `IsCM`. -/
theorem isCM_of_mem_totallyReal_or_cmField (F : Ground) [NumberField F]
    (hF : IsTotallyReal F ∨ IsCMField F) (x : Algebraic) (hx : x ∈ F) :
    IsCM x :=
  ArithmeticJets.CMConjugation.isCM_map (algebraMap F Algebraic) hF ⟨x, hx⟩

/-- Unconditional proof of the second top-level conjunct `TorsionPoints.CMFieldProperties` of
`TorsionConjecture.Statement`. -/
theorem cmFieldProperties_holds : CMFieldProperties :=
  ⟨isCM_of_isOfFinOrder, isCM_of_mem_totallyReal_or_cmField⟩

/-- Unconditional elimination of `CMFieldProperties` from `TorsionConjecture.Statement`. -/
theorem torsionConjecture_statement_iff :
    Statement ↔ Torsion :=
  ⟨fun h => h.1, fun h => ⟨h, cmFieldProperties_holds⟩⟩

/-- The identity `K`-algebra automorphism acts trivially on `GeometricPoint A`. -/
theorem TorsionPoints.arithmeticAction_refl {K : Ground} {A : AbelianVariety K}
    (P : GeometricPoint A) :
    arithmeticAction (AlgEquiv.refl : Algebraic ≃ₐ[K] Algebraic) P = P := by
  unfold arithmeticAction
  suffices h : (Over.homMk (specMap ((AlgEquiv.refl : Algebraic ≃ₐ[K] Algebraic) :
      Algebraic →+* Algebraic)) (by
        simp only [Over.mk_hom, specMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
        exact congrArg (fun f => Spec.map (CommRingCat.ofHom f))
          (RingHom.ext AlgEquiv.refl.commutes)) :
      Over.mk (specMap (algebraMap K Algebraic)) ⟶
        Over.mk (specMap (algebraMap K Algebraic))) = 𝟙 _ by
    rw [h, Category.id_comp]
  ext1
  have hid : ((AlgEquiv.refl : Algebraic ≃ₐ[K] Algebraic) : Algebraic →+* Algebraic) =
      RingHom.id Algebraic := rfl
  simp [Over.homMk, specMap, hid]

/-- Contravariant composition law for `TorsionPoints.arithmeticAction` induced by `Spec.map`. -/
theorem TorsionPoints.arithmeticAction_trans {K : Ground} {A : AbelianVariety K}
    (s₁ s₂ : Algebraic ≃ₐ[K] Algebraic) (P : GeometricPoint A) :
    arithmeticAction (s₁.trans s₂) P = arithmeticAction s₂ (arithmeticAction s₁ P) := by
  unfold arithmeticAction
  rw [← Category.assoc]
  refine congrArg (· ≫ P) ?_
  ext1
  have hcomp : ((s₁.trans s₂ : Algebraic ≃ₐ[K] Algebraic) : Algebraic →+* Algebraic) =
      (s₂ : Algebraic →+* Algebraic).comp (s₁ : Algebraic →+* Algebraic) := rfl
  simp [Over.homMk, specMap, hcomp, CommRingCat.ofHom_comp, Spec.map_comp]

/-- Canonical lift of a `K`-rational point `Q : A.Point (RingHom.id K)` to `GeometricPoint A`. -/
noncomputable def TorsionPoints.baseChangePoint {K : Ground} {A : AbelianVariety K}
    (Q : A.Point (RingHom.id K)) : GeometricPoint A :=
  (Over.homMk (specMap (algebraMap K Algebraic)) (by
    simp [Over.mk_hom, specMap]) :
    Over.mk (specMap (algebraMap K Algebraic)) ⟶ Over.mk (specMap (RingHom.id K))) ≫ Q

/-- Every `K`-rational point lifted via `baseChangePoint` is fixed by every
`s : Algebraic ≃ₐ[K] Algebraic` under `arithmeticAction`. -/
theorem TorsionPoints.arithmeticAction_baseChangePoint {K : Ground} {A : AbelianVariety K}
    (s : Algebraic ≃ₐ[K] Algebraic) (Q : A.Point (RingHom.id K)) :
    arithmeticAction s (baseChangePoint Q) = baseChangePoint Q := by
  unfold arithmeticAction baseChangePoint
  rw [← Category.assoc]
  refine congrArg (· ≫ Q) ?_
  ext1
  simp only [Over.comp_left, Over.homMk_left, specMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) (RingHom.ext s.commutes)

theorem TorsionPoints.TorsionCM.mono {K : Ground} {X X' : ℕ} (hX : X ≤ X')
    (A : AbelianVariety K) (h : TorsionCM X A) : TorsionCM X' A :=
  ⟨h.1.trans (Nat.cast_le.mpr hX), h.2.trans (Nat.cast_le.mpr hX)⟩

/-- `TorsionPoints.bound g d` is monotone in both `g` and `d` (including `d = 0`). -/
theorem TorsionPoints.bound_mono {g₁ g₂ d₁ d₂ : ℕ} (hg : g₁ ≤ g₂) (hd : d₁ ≤ d₂) :
    bound g₁ d₁ ≤ bound g₂ d₂ := by
  unfold bound
  rcases Nat.eq_zero_or_pos d₁ with rfl | hd₁
  · have hpos : 0 < ack 6 (g₁ + 9) := ack_pos 6 (g₁ + 9)
    rw [Nat.mul_zero, Nat.zero_pow hpos]
    exact Nat.zero_le _
  · have hack_le : ack 6 (g₁ + 9) ≤ ack 6 (g₂ + 9) :=
      ack_mono_right 6 (Nat.add_le_add_right hg 9)
    have hd₂ : 0 < d₂ := lt_of_lt_of_le hd₁ hd
    have hbase_pos : 1 ≤ ack 6 (g₂ + 9) * d₂ :=
      Nat.mul_pos (ack_pos 6 (g₂ + 9)) hd₂
    calc
      (ack 6 (g₁ + 9) * d₁) ^ ack 6 (g₁ + 9) ≤
          (ack 6 (g₂ + 9) * d₂) ^ ack 6 (g₁ + 9) :=
        Nat.pow_le_pow_left (Nat.mul_le_mul hack_le hd) _
      _ ≤ (ack 6 (g₂ + 9) * d₂) ^ ack 6 (g₂ + 9) :=
        Nat.pow_le_pow_right hbase_pos hack_le

lemma primrec_ack_section : ∀ m : ℕ, Primrec (ack m)
  | 0 => (Primrec.nat_add.comp Primrec.id (Primrec.const 1)).of_eq fun n => (ack_zero n).symm
  | m + 1 => by
    have ih := primrec_ack_section m
    have hrec : Primrec (Nat.rec (motive := fun _ => ℕ) (ack m 1) (fun _ acc => ack m acc)) :=
      Primrec.nat_rec₁ (ack m 1) (ih.comp Primrec.snd)
    refine hrec.of_eq fun n => ?_
    induction n with
    | zero => simp
    | succ n ihn => simp [ihn]

/-- `TorsionPoints.bound` is primitive recursive as a binary function `ℕ → ℕ → ℕ`. -/
theorem primrec₂_bound : Primrec₂ TorsionPoints.bound := by
  have hack : Primrec fun p : ℕ × ℕ => ack 6 (p.1 + 9) :=
    (primrec_ack_section 6).comp (Primrec.nat_add.comp Primrec.fst (Primrec.const 9))
  exact ArithmeticJets.ExplicitBounds.primrec_pow.comp (Primrec.nat_mul.comp hack Primrec.snd) hack

/-- `TorsionPoints.bound` is computable as a binary function `ℕ → ℕ → ℕ`. -/
theorem computable₂_bound : Computable₂ TorsionPoints.bound :=
  primrec₂_bound.to_comp

end CMAndBoundReductions

end TorsionConjecture

namespace SzpiroConjecture

section ComputabilityAndSharpReduction

open AbcStatement Arithmetic.ExplicitConstantsForm Corollaries Corollaries.ConductorCount
open IsDedekindDomain NumberField Module

/-! ### Zero-Duplication Computability Bridges to `ArithmeticJets.ExplicitBounds` -/

lemma tower_eq_explicitBounds :
    tower = ArithmeticJets.ExplicitBounds.tower := by
  funext h x
  induction h with
  | zero => rfl
  | succ h ih => simp [tower, ArithmeticJets.ExplicitBounds.tower, ih]

lemma sharpConstant_eq_explicitBounds :
    sharpConstant = ArithmeticJets.ExplicitBounds.sharpConstant := by
  funext d n
  simp [sharpConstant, ArithmeticJets.ExplicitBounds.sharpConstant, tower_eq_explicitBounds]

lemma szpiroFieldSharpConst_eq_explicitBounds :
    szpiroFieldSharpConst sharpConstant =
      ArithmeticJets.ExplicitBounds.szpiroFieldSharpConst
        ArithmeticJets.ExplicitBounds.sharpConstant := by
  funext d m
  simp [szpiroFieldSharpConst, szpiroIndex, ArithmeticJets.ExplicitBounds.szpiroFieldSharpConst,
    sharpConstant_eq_explicitBounds]

/-- `AbcStatement.tower` is primitive recursive as a binary function `ℕ → ℕ → ℕ`. -/
theorem primrec₂_tower : Primrec₂ tower :=
  tower_eq_explicitBounds ▸ ArithmeticJets.ExplicitBounds.primrec_tower

theorem computable₂_tower : Computable₂ tower :=
  primrec₂_tower.to_comp

theorem primrec_integerConstant : Primrec integerConstant := by
  unfold integerConstant
  exact primrec₂_tower.comp (Primrec.const 3)
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 12) Primrec.id)
      (Primrec.const 90))

theorem computable_integerConstant : Computable integerConstant :=
  primrec_integerConstant.to_comp

theorem primrec₂_sharpConstant : Primrec₂ sharpConstant := by
  have hh : Primrec fun p : ℕ × ℕ => 100 * (p.1 + 1) :=
    Primrec.nat_mul.comp (Primrec.const 100)
      (Primrec.nat_add.comp Primrec.fst (Primrec.const 1))
  have hx : Primrec fun p : ℕ × ℕ => p.1 + p.2 :=
    Primrec.nat_add.comp Primrec.fst Primrec.snd
  exact primrec₂_tower.comp hh hx

theorem computable₂_sharpConstant : Computable₂ sharpConstant :=
  primrec₂_sharpConstant.to_comp

theorem primrec_szpiroIndex : Primrec szpiroIndex := by
  unfold szpiroIndex
  exact Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 36) Primrec.id)
    (Primrec.const 40)

theorem primrec₂_szpiroFieldSharpConst_sharp :
    Primrec₂ (szpiroFieldSharpConst sharpConstant) :=
  szpiroFieldSharpConst_eq_explicitBounds ▸
    ArithmeticJets.ExplicitBounds.primrec_szpiroFieldSharpConst

/-- Unconditional proof of the second top-level conjunct `SzpiroConjecture.ConstantComputable` of
`SzpiroConjecture.Statement`. -/
theorem constantComputable_holds : ConstantComputable :=
  primrec₂_szpiroFieldSharpConst_sharp.to_comp

/-- Unconditional elimination of `ConstantComputable` from `SzpiroConjecture.Statement`. -/
theorem szpiroConjecture_statement_iff :
    Statement ↔ OverField ∧ OverRationals := by
  unfold Statement
  exact ⟨fun ⟨hF, _, hQ⟩ => ⟨hF, hQ⟩,
    fun ⟨hF, hQ⟩ => ⟨hF, constantComputable_holds, hQ⟩⟩

/-! ### Kodaira–Ogg–Tate Local Conductor Bounds & Global Tame Conductor Inequality -/

/-- Every Kodaira fiber symbol has at least one irreducible special-fiber component. -/
theorem ConductorCount.KodairaSymbol.one_le_componentCount (κ : KodairaSymbol) :
    1 ≤ κ.componentCount := by
  cases κ <;> simp [KodairaSymbol.componentCount]

/-- Exact classification of single-component Kodaira symbols (`I₀`, `I₁`, and `II`). -/
theorem ConductorCount.KodairaSymbol.componentCount_eq_one_iff (κ : KodairaSymbol) :
    κ.componentCount = 1 ↔ κ = .typeI 0 ∨ κ = .typeI 1 ∨ κ = .typeII := by
  cases κ with
  | typeI n =>
    simp only [KodairaSymbol.componentCount, KodairaSymbol.typeI.injEq, reduceCtorEq, or_false]
    omega
  | typeII => simp [KodairaSymbol.componentCount]
  | typeIII => simp [KodairaSymbol.componentCount]
  | typeIV => simp [KodairaSymbol.componentCount]
  | typeIStar n =>
    simp only [KodairaSymbol.componentCount, reduceCtorEq, or_self, iff_false]
    omega
  | typeIVStar => simp [KodairaSymbol.componentCount]
  | typeIIIStar => simp [KodairaSymbol.componentCount]
  | typeIIStar => simp [KodairaSymbol.componentCount]

/-- Ogg's relation `f + m = v_p(Δ_W) + 1` implies `f ≤ v_p(Δ_W)` since `m ≥ 1`. -/
theorem ConductorCount.oggValues_le_disc_valuation {p : ℕ} [Fact p.Prime]
    {E : WeierstrassCurve ℚ_[p]} {f : ℕ} (hf : f ∈ oggValues E) :
    ∃ W : WeierstrassCurve ℤ_[p], IsModelOf W E ∧ f ≤ W.Δ.valuation := by
  rcases hf with ⟨W, κ, hMod, _, hOgg⟩
  have hm : 1 ≤ κ.componentCount := KodairaSymbol.one_le_componentCount κ
  exact ⟨W, hMod, by omega⟩

/-- Any Tate-form integral model `W` of `E` bounds `conductorExponent E` via Ogg's formula. -/
theorem ConductorCount.conductorExponent_le_of_tateForm {p : ℕ} [Fact p.Prime]
    {E : WeierstrassCurve ℚ_[p]} {W : WeierstrassCurve ℤ_[p]} {κ : KodairaSymbol}
    (hMod : IsModelOf W E) (hTate : IsTateForm W κ)
    (hOgg : κ.componentCount ≤ W.Δ.valuation + 1) :
    conductorExponent E ≤ W.Δ.valuation + 1 - κ.componentCount := by
  refine Nat.sInf_le ?_
  exact ⟨W, κ, hMod, hTate, Nat.sub_add_cancel hOgg⟩

/-- Good reduction (`KodairaSymbol.typeI 0` with `W.Δ.valuation = 0`) forces
`conductorExponent E = 0`. -/
theorem ConductorCount.conductorExponent_eq_zero_of_good_tateForm {p : ℕ} [Fact p.Prime]
    {E : WeierstrassCurve ℚ_[p]} {W : WeierstrassCurve ℤ_[p]}
    (hMod : IsModelOf W E) (hTate : IsTateForm W (.typeI 0)) (hVal : W.Δ.valuation = 0) :
    conductorExponent E = 0 := by
  have hle := conductorExponent_le_of_tateForm hMod hTate
    (by simp [hVal, KodairaSymbol.componentCount])
  simp [hVal, KodairaSymbol.componentCount] at hle
  exact hle

/-- Multiplicative reduction (`KodairaSymbol.typeI n` with `1 ≤ n` and `W.Δ.valuation = n`)
forces `conductorExponent E ≤ 1`. -/
theorem ConductorCount.conductorExponent_le_one_of_multiplicative_tateForm {p : ℕ} [Fact p.Prime]
    {E : WeierstrassCurve ℚ_[p]} {W : WeierstrassCurve ℤ_[p]} {n : ℕ} (hn : 1 ≤ n)
    (hMod : IsModelOf W E) (hTate : IsTateForm W (.typeI n)) (hVal : W.Δ.valuation = n) :
    conductorExponent E ≤ 1 := by
  have hcomp : (KodairaSymbol.typeI n).componentCount = n := by
    simp [KodairaSymbol.componentCount, Nat.max_eq_left hn]
  have hle := conductorExponent_le_of_tateForm hMod hTate (by omega)
  omega

/-- Local tame conductor exponent `condExp v W` takes values in `{0, 1, 2}`. -/
theorem Corollaries.condExp_le_two {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) :
    condExp v W ≤ 2 := by
  unfold condExp
  split_ifs <;> omega

/-- Local tame conductor exponent vanishes iff minimal discriminant valuation vanishes. -/
theorem Corollaries.condExp_eq_zero_iff {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) :
    condExp v W = 0 ↔ minDiscOrd v W = 0 := by
  unfold condExp
  split_ifs with h0 <;> simp [h0]

/-- Pointwise local inequality `condExp v W ≤ 2 * minDiscOrd v W` at every finite place `v`. -/
theorem Corollaries.condExp_le_two_mul_minDiscOrd {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) :
    condExp v W ≤ 2 * minDiscOrd v W := by
  unfold condExp
  split_ifs with h0 <;> omega

lemma Corollaries.log_absNorm_nonneg {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) :
    0 ≤ Real.log (Ideal.absNorm v.asIdeal) := by
  apply Real.log_nonneg
  exact_mod_cast (HeightOneSpectrum.one_lt_absNorm_nnreal v).le

/-- Nonnegativity of `logMinDisc W` over any number field `F`. -/
theorem Corollaries.logMinDisc_nonneg {F : Type} [Field F] [NumberField F]
    (W : WeierstrassCurve F) :
    0 ≤ logMinDisc W := by
  unfold logMinDisc
  refine div_nonneg (finsum_nonneg fun v => ?_) (Nat.cast_nonneg _)
  exact mul_nonneg (Nat.cast_nonneg _) (log_absNorm_nonneg v)

/-- Nonnegativity of `logTameCond W` over any number field `F`. -/
theorem Corollaries.logTameCond_nonneg {F : Type} [Field F] [NumberField F]
    (W : WeierstrassCurve F) :
    0 ≤ logTameCond W := by
  unfold logTameCond
  refine div_nonneg (finsum_nonneg fun v => ?_) (Nat.cast_nonneg _)
  exact mul_nonneg (Nat.cast_nonneg _) (log_absNorm_nonneg v)

/-- Global tame-conductor vs minimal-discriminant bound `logTameCond W ≤ 2 * logMinDisc W`
for every curve `W` with `W.Δ ≠ 0` over a number field `F`, using finite support from
`ArithmeticJets.SzpiroAndSerreReductions`. -/
theorem Corollaries.logTameCond_le_two_mul_logMinDisc {F : Type} [Field F] [NumberField F]
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) :
    logTameCond W ≤ 2 * logMinDisc W := by
  unfold logTameCond logMinDisc
  have hfin : (Function.support fun v : HeightOneSpectrum (𝓞 F) =>
      (minDiscOrd v W : ℝ) * Real.log (Ideal.absNorm v.asIdeal)).Finite :=
    SzpiroConjectureSharp.Corollaries.finite_support_minDiscOrd hΔ
  let S := hfin.toFinset
  have hsub_disc : (Function.support fun v : HeightOneSpectrum (𝓞 F) =>
      (minDiscOrd v W : ℝ) * Real.log (Ideal.absNorm v.asIdeal)) ⊆ ↑S :=
    fun v hv => hfin.mem_toFinset.mpr hv
  have hsub_cond : (Function.support fun v : HeightOneSpectrum (𝓞 F) =>
      (condExp v W : ℝ) * Real.log (Ideal.absNorm v.asIdeal)) ⊆ ↑S := by
    intro v hv
    apply hfin.mem_toFinset.mpr
    intro hzero
    apply hv
    rcases mul_eq_zero.mp hzero with hmin0 | hlog0
    · have hm0 : minDiscOrd v W = 0 := Nat.cast_eq_zero.mp hmin0
      have hc0 : condExp v W = 0 := (condExp_eq_zero_iff v W).mpr hm0
      simp [hc0]
    · simp [hlog0]
  rw [finsum_eq_sum_of_support_subset _ hsub_cond, finsum_eq_sum_of_support_subset _ hsub_disc]
  have hsum : (∑ v ∈ S, (condExp v W : ℝ) * Real.log (Ideal.absNorm v.asIdeal)) ≤
      2 * ∑ v ∈ S, (minDiscOrd v W : ℝ) * Real.log (Ideal.absNorm v.asIdeal) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    have hloc : (condExp v W : ℝ) ≤ 2 * (minDiscOrd v W : ℝ) := by
      exact_mod_cast condExp_le_two_mul_minDiscOrd v W
    have hlog := log_absNorm_nonneg v
    nlinarith
  have hd : (0 : ℝ) ≤ (finrank ℚ F : ℝ) := Nat.cast_nonneg _
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hsum hd

/-! ### Tower Monotonicity and `SzpiroConjectureSharp` Field Constant Domination -/

lemma self_le_tower : ∀ h x : ℕ, x ≤ tower h x
  | 0, _ => le_rfl
  | h + 1, x => (self_le_tower h x).trans Nat.lt_two_pow_self.le

lemma tower_add : ∀ a b x : ℕ, tower (a + b) x = tower a (tower b x)
  | 0, b, x => by simp [tower]
  | a + 1, b, x => by
    rw [Nat.succ_add, tower, tower_add a b x]
    rfl

lemma tower_mono_right : ∀ (h : ℕ) {x₁ x₂ : ℕ}, x₁ ≤ x₂ → tower h x₁ ≤ tower h x₂
  | 0, _, _, hx => hx
  | h + 1, _, _, hx =>
    Nat.pow_le_pow_right Nat.zero_lt_two (tower_mono_right h hx)

theorem tower_mono {h₁ h₂ x₁ x₂ : ℕ} (hh : h₁ ≤ h₂) (hx : x₁ ≤ x₂) :
    tower h₁ x₁ ≤ tower h₂ x₂ := by
  calc
    tower h₁ x₁ ≤ tower h₁ x₂ := tower_mono_right h₁ hx
    _ ≤ tower (h₂ - h₁) (tower h₁ x₂) := self_le_tower (h₂ - h₁) (tower h₁ x₂)
    _ = tower (h₂ - h₁ + h₁) x₂ := (tower_add (h₂ - h₁) h₁ x₂).symm
    _ = tower h₂ x₂ := by rw [Nat.sub_add_cancel hh]

theorem sharpConstant_mono {d₁ d₂ n₁ n₂ : ℕ} (hd : d₁ ≤ d₂) (hn : n₁ ≤ n₂) :
    sharpConstant d₁ n₁ ≤ sharpConstant d₂ n₂ :=
  tower_mono (by omega) (Nat.add_le_add hd hn)

theorem sharpConstant_le_szpiroFieldSharpConst (d m : ℕ) :
    sharpConstant d m ≤ szpiroFieldSharpConst sharpConstant d m := by
  unfold szpiroFieldSharpConst szpiroIndex
  have h1 : sharpConstant d m ≤ sharpConstant d (36 * m + 40) :=
    sharpConstant_mono le_rfl (by omega)
  omega

theorem SzpiroFieldSharpWith.mono {C₁ C₂ : ℕ → ℕ → ℕ}
    (hC : ∀ d m, C₁ d m ≤ C₂ d m)
    (h : SzpiroFieldSharpWith C₁) : SzpiroFieldSharpWith C₂ := by
  intro d m F _ _ hd W hΔ
  have hle : (C₁ d m : ℝ) ≤ (C₂ d m : ℝ) := by exact_mod_cast hC d m
  linarith [h d m F hd W hΔ]

/-- Explicit two-exponential field constant family from `SzpiroConjectureSharp.OverField`. -/
def sharpOverFieldConst (d m : ℕ) : ℕ :=
  7 * 2 ^ 2 ^ ((d + 3).factorial ^ 160 * (36 * m + 42) ^ 2) + 72

theorem primrec₂_sharpOverFieldConst : Primrec₂ sharpOverFieldConst := by
  have hfac : Primrec fun p : ℕ × ℕ => (p.1 + 3).factorial ^ 160 :=
    ArithmeticJets.ExplicitBounds.primrec_pow.comp
      (ArithmeticJets.ExplicitBounds.primrec_factorial.comp
        (Primrec.nat_add.comp Primrec.fst (Primrec.const 3)))
      (Primrec.const 160)
  have hquad : Primrec fun p : ℕ × ℕ => (36 * p.2 + 42) ^ 2 :=
    ArithmeticJets.ExplicitBounds.primrec_pow.comp
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 36) Primrec.snd)
        (Primrec.const 42))
      (Primrec.const 2)
  have hpow2 : Primrec fun p : ℕ × ℕ =>
      2 ^ 2 ^ ((p.1 + 3).factorial ^ 160 * (36 * p.2 + 42) ^ 2) :=
    ArithmeticJets.ExplicitBounds.primrec_pow.comp (Primrec.const 2)
      (ArithmeticJets.ExplicitBounds.primrec_pow.comp (Primrec.const 2)
        (Primrec.nat_mul.comp hfac hquad))
  exact Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 7) hpow2) (Primrec.const 72)

theorem computable₂_sharpOverFieldConst : Computable₂ sharpOverFieldConst :=
  primrec₂_sharpOverFieldConst.to_comp

lemma factorial_le_self_pow : ∀ k : ℕ, k.factorial ≤ k ^ k
  | 0 => by simp
  | k + 1 => by
    rw [Nat.factorial_succ, Nat.pow_succ']
    refine Nat.mul_le_mul_left (k + 1) ?_
    exact (factorial_le_self_pow k).trans (Nat.pow_le_pow_left (Nat.le_succ k) k)

lemma four_mul_le_two_pow : ∀ x : ℕ, 4 ≤ x → 4 * x ≤ 2 ^ x
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, _ => by norm_num
  | x + 5, _ => by
    have ih := four_mul_le_two_pow (x + 4) (by omega)
    have hpow : 2 ^ (x + 5) = 2 * 2 ^ (x + 4) := by
      rw [show x + 5 = (x + 4) + 1 by omega, Nat.pow_succ']
    have h4 : 4 ≤ 2 ^ (x + 4) := by
      calc
        4 ≤ 4 * (x + 4) := by omega
        _ ≤ 2 ^ (x + 4) := ih
    omega

lemma sharpOverField_inner_le_tower3 (d m : ℕ) :
    (d + 3).factorial ^ 160 * (36 * m + 42) ^ 2 ≤ tower 3 (d + (36 * m + 40)) := by
  set x := d + (36 * m + 40)
  have hx40 : 40 ≤ x := by omega
  have hd3 : d + 3 ≤ x := by omega
  have hfac_x : (d + 3).factorial ≤ 2 ^ (x * x) := by
    calc
      (d + 3).factorial ≤ (d + 3) ^ (d + 3) := factorial_le_self_pow (d + 3)
      _ ≤ x ^ (d + 3) := Nat.pow_le_pow_left hd3 (d + 3)
      _ ≤ x ^ x := Nat.pow_le_pow_right (by omega) hd3
      _ ≤ (2 ^ x) ^ x := Nat.pow_le_pow_left Nat.lt_two_pow_self.le x
      _ = 2 ^ (x * x) := (Nat.pow_mul 2 x x).symm
  have hfac160 : (d + 3).factorial ^ 160 ≤ 2 ^ (x * x * 160) := by
    calc
      (d + 3).factorial ^ 160 ≤ (2 ^ (x * x)) ^ 160 := Nat.pow_le_pow_left hfac_x 160
      _ = 2 ^ (x * x * 160) := (Nat.pow_mul 2 (x * x) 160).symm
  have hquad : (36 * m + 42) ^ 2 ≤ 2 ^ ((x + 2) * 2) := by
    have h1 : 36 * m + 42 ≤ x + 2 := by omega
    calc
      (36 * m + 42) ^ 2 ≤ (x + 2) ^ 2 := Nat.pow_le_pow_left h1 2
      _ ≤ (2 ^ (x + 2)) ^ 2 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2
      _ = 2 ^ ((x + 2) * 2) := (Nat.pow_mul 2 (x + 2) 2).symm
  have hprod : (d + 3).factorial ^ 160 * (36 * m + 42) ^ 2 ≤
      2 ^ (x * x * 160 + (x + 2) * 2) := by
    calc
      (d + 3).factorial ^ 160 * (36 * m + 42) ^ 2 ≤
          2 ^ (x * x * 160) * 2 ^ ((x + 2) * 2) := Nat.mul_le_mul hfac160 hquad
      _ = 2 ^ (x * x * 160 + (x + 2) * 2) := (Nat.pow_add 2 _ _).symm
  have hexp_le : x * x * 160 + (x + 2) * 2 ≤ tower 2 x := by
    have hpoly : x * x * 160 + (x + 2) * 2 ≤ x ^ 4 := by
      have hsq : 1600 ≤ x * x := by nlinarith
      nlinarith
    have hx4 : x ^ 4 ≤ 2 ^ (4 * x) := by
      calc
        x ^ 4 ≤ (2 ^ x) ^ 4 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le 4
        _ = 2 ^ (x * 4) := (Nat.pow_mul 2 x 4).symm
        _ = 2 ^ (4 * x) := by rw [Nat.mul_comm]
    have h4x : 4 * x ≤ 2 ^ x := four_mul_le_two_pow x (by omega)
    exact hpoly.trans (hx4.trans (Nat.pow_le_pow_right Nat.zero_lt_two h4x))
  exact hprod.trans (Nat.pow_le_pow_right Nat.zero_lt_two hexp_le)

/-- Pointwise domination of the two-exponential constant `sharpOverFieldConst d m` from
`SzpiroConjectureSharp.OverField` by the iterated-tower constant
`szpiroFieldSharpConst sharpConstant d m` of `SzpiroConjecture.OverField`. -/
theorem sharpOverFieldConst_le_szpiroConst (d m : ℕ) :
    sharpOverFieldConst d m ≤ szpiroFieldSharpConst sharpConstant d m := by
  unfold sharpOverFieldConst szpiroFieldSharpConst sharpConstant szpiroIndex
  have h1 : 2 ^ 2 ^ ((d + 3).factorial ^ 160 * (36 * m + 42) ^ 2) ≤
      tower (100 * (d + 1)) (d + (36 * m + 40)) := by
    have hinner := sharpOverField_inner_le_tower3 d m
    have h3_le : tower 3 (d + (36 * m + 40)) ≤
        tower (100 * d + 98) (d + (36 * m + 40)) :=
      tower_mono (by omega) le_rfl
    have h2 : tower 2 ((d + 3).factorial ^ 160 * (36 * m + 42) ^ 2) ≤
        tower 2 (tower (100 * d + 98) (d + (36 * m + 40))) :=
      tower_mono_right 2 (hinner.trans h3_le)
    rw [← tower_add 2 (100 * d + 98),
      show 2 + (100 * d + 98) = 100 * (d + 1) by omega] at h2
    exact h2
  omega

/-- Definitional bridge between `SzpiroConjecture.Corollaries.SzpiroFieldSharpWith` and
`SzpiroConjectureSharp.Corollaries.SzpiroFieldSharpWith`. -/
lemma szpiroFieldSharpWith_iff_sharp (C : ℕ → ℕ → ℕ) :
    SzpiroFieldSharpWith C ↔ SzpiroConjectureSharp.Corollaries.SzpiroFieldSharpWith C :=
  Iff.rfl

/-- Cross-archive field-level deduction: `SzpiroFieldSharpWith sharpOverFieldConst` unconditionally
implies `SzpiroConjecture.OverField`. -/
theorem overField_of_sharpFieldConst
    (hSharp : SzpiroFieldSharpWith sharpOverFieldConst) :
    OverField :=
  SzpiroFieldSharpWith.mono sharpOverFieldConst_le_szpiroConst hSharp

/-- Direct bridge from `SzpiroConjectureSharp.OverField` (in
`ArithmeticJets.SzpiroAndSerreReductions`) to `SzpiroConjecture.OverField`. -/
theorem overField_of_szpiroConjectureSharp
    (hSharp : SzpiroConjectureSharp.OverField) :
    OverField :=
  overField_of_sharpFieldConst ((hSharp sharpOverFieldConst rfl).1)

/-- Combined 3-to-1 + tower-domination bridge: the single generalised curve-height clause
`SzpiroConjectureSharp.Corollaries.GeneralisedSzpiroFieldSharpWith sharpOverFieldConst`
unconditionally implies `SzpiroConjecture.OverField`. -/
theorem overField_of_generalisedSzpiroSharp
    (hGen : SzpiroConjectureSharp.Corollaries.GeneralisedSzpiroFieldSharpWith
      sharpOverFieldConst) :
    OverField :=
  overField_of_szpiroConjectureSharp (SzpiroConjectureSharp.overField_iff_generalised.mpr hGen)

end ComputabilityAndSharpReduction

end SzpiroConjecture

end
