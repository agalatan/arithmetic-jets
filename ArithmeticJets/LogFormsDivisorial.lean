module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.FieldTheory.FinTrdeg
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.RingTheory.Kaehler.Polynomial
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Unramified.LocalRing
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Divisoriality of Logarithmic Pluricanonical Forms (`BombieriLangHeights.LogFormsAreDivisorial`)

This module proves unconditionally that logarithmic pluricanonical differential forms are
divisorial (`BombieriLangHeights.LogFormsAreDivisorial`, the second top-level conjunct of
`BombieriLangHeights.WithForms` in `BombieriLangHeights.lean`).

Given any function-field boundary pair `P : BombieriLangHeights.AbcStatement.Pair`, any
`P.IsLogForm m k f`, any divisorial valuation ring `O : ValuationSubring P.K`
(`IsDivisorial ℚ P.n O`), and any projective chart index `b` on which `O` is centered
(`∀ i, P.x i / P.x b ∈ O`):

1. **Transcendence degree pinning & `P.n = 0` vacuity:** Transporting `mvPolynomialBasis` across
   `KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale` and dualizing via
   `KaehlerDifferential.linearMapEquivDerivation` pins `Algebra.trdeg ℚ P.K = P.n`. When `P.n = 0`,
   `P.K / ℚ` is algebraic, forcing every valuation subring `O` of `P.K` to equal `⊤`, contradicting
   `O ≠ ⊤` in `IsDivisorial ℚ 0 O`.
2. **Automatic discrete valuation ring structure (`IsDiscreteValuationRing O`):** For `P.n = d + 1`,
   the residual transcendence witness `z : Fin d → P.K` generates an intermediate field
   `L = ℚ(z) ⊆ O` on whose nonzero elements `O.valuation` is identically `1`. Any nonzero
   `s₀ ∈ maximalIdeal O` is transcendental over `L`, making `P.K` a finite separable extension of
   `E_s = L(s₀) = Frac(L[T])`. Taking the Dedekind integral closure `B = integralClosure L[T] P.K`
   inside `O` and localizing at `maximalIdeal O ∩ B ≠ ⊥` exhibits an isomorphism
   `Localization.AtPrime p_B ≃+* O`, proving `IsDiscreteValuationRing O`.
3. **Unramified Kähler stability of dual derivations:** Choosing an irreducible uniformizer `ϖ : O`
   (`maximalIdeal O = Ideal.span {ϖ}`) and localizing `A₀ = L[T]` at `q₀ = maximalIdeal O ∩ A₀`
   gives `(maximalIdeal R₀).map (algebraMap R₀ O) = maximalIdeal O` with `CharZero` separable
   residue field extension, so `Algebra.FormallyUnramified.of_map_maximalIdeal` yields
   `Algebra.FormallyUnramified R₀ O`. Factoring the dual basis derivations `D_l` of
   `u_on = Fin.cons (ϖ : P.K) z` through `Ω[O⁄ℚ]` shows `∀ l, ∀ a ∈ O, D_l a ∈ O`.
4. **Off-boundary / on-boundary parameter switch:**
   - Off the boundary (`∃ j, O.valuation G_j = 1`), choosing `u_off = Fin.cons (1 + ϖ) z` makes all
     `O.valuation (u_off l) = 1` and `det(D_l u_off / u_off) ∈ Oˣ`, while `UnitOff` forces every
     `w_{a,e,i} ∈ Oˣ`.
   - On the boundary (`¬ ∃ j, O.valuation G_j = 1`), choosing `u_on = Fin.cons ϖ z` and factoring
     `w_{a,e,i} = v_i • ϖ^{k_i}` (`v_i ∈ Oˣ`, `k_i ∈ ℤ`) isolates a single `ϖ⁻¹` pole in column
     `l = 0`, which cancels `det(D_l u_on / u_on) = (ϖ ∏_r z_r)⁻¹`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

@[expose] public section

/-! ## Exact Archived Definitions from `BombieriLangHeights` -/

namespace BombieriLangHeights

namespace Arithmetic.VojtaInequality.SchemeSetting

open MvPolynomial

variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K]

/-- Divisorial valuation subring of transcendence dimension `n` over `k`. -/
def IsDivisorial (n : ℕ) (O : ValuationSubring K) : Prop :=
  (∀ a : k, algebraMap k K a ∈ O) ∧ O ≠ ⊤ ∧ ∃ z : Fin (n - 1) → K, (∀ i, z i ∈ O) ∧
    ∀ P : MvPolynomial (Fin (n - 1)) k, P ≠ 0 → O.valuation (aeval z P) = 1

end Arithmetic.VojtaInequality.SchemeSetting

namespace AbcStatement

open MvPolynomial

/-- Projective function-field and homogeneous boundary divisor datum. -/
structure Pair : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  M : ℕ
  x : Fin (M + 1) → K
  x_zero : x 0 = 1
  x_ne : ∀ b, x b ≠ 0
  adjoin_x : IntermediateField.adjoin ℚ (Set.range x) = ⊤
  n : ℕ
  der : Module.Basis (Fin n) K (Derivation ℚ K K)
  r : ℕ
  g : Fin r → MvPolynomial (Fin (M + 1)) ℤ
  deg : Fin r → ℕ
  homogeneous : ∀ j, (g j).IsHomogeneous (deg j)
  proper : ∃ j, aeval x (g j) ≠ 0

attribute [instance] Pair.field Pair.charZero

namespace Pair

variable (P : Pair)

/-- Affine coordinate ring of the `b`-th projective chart. -/
def chart (b : Fin (P.M + 1)) : Subalgebra ℚ P.K :=
  Algebra.adjoin ℚ (Set.range fun i ↦ P.x i / P.x b)

/-- Local regularity at a prime `q` of `P.chart b`. -/
def RegularAt (b : Fin (P.M + 1)) (q : PrimeSpectrum (P.chart b)) (y : P.K) : Prop :=
  ∃ s : P.chart b, s ∉ q.asIdeal ∧ (s : P.K) * y ∈ P.chart b

/-- Local invertibility away from the homogeneous boundary divisor at `(b, q)`. -/
def UnitOff (b : Fin (P.M + 1)) (q : PrimeSpectrum (P.chart b)) (u : P.K) : Prop :=
  u ≠ 0 ∧ ∀ j, ∃ N : ℕ, P.RegularAt b q (aeval (fun i ↦ P.x i / P.x b) (P.g j) ^ N * u) ∧
    P.RegularAt b q (aeval (fun i ↦ P.x i / P.x b) (P.g j) ^ N * u⁻¹)

/-- Logarithmic Jacobian determinant of an `n`-tuple `u` with respect to `P.der`. -/
noncomputable def logJacobian (u : Fin P.n → P.K) : P.K :=
  (Matrix.of fun i j ↦ P.der j (u i) / u i).det

/-- Locally logarithmic pluricanonical form of weight `m` and twist `k`. -/
def IsLogForm (m k : ℕ) (f : P.K) : Prop :=
  ∀ b q, ∃ (t : ℕ) (c : Fin t → P.K) (u : Fin t → Fin m → Fin P.n → P.K),
    (∀ a, P.RegularAt b q (c a)) ∧ (∀ a e i, P.UnitOff b q (u a e i)) ∧
      f / P.x b ^ k = ∑ a, c a * ∏ e, P.logJacobian (u a e)

end Pair

end AbcStatement

namespace Arithmetic.DivisorialModels

open AbcStatement MvPolynomial Arithmetic.VojtaInequality.SchemeSetting

/-- Valuative divisoriality of a pluricanonical form across all divisorial valuations. -/
def IsDivisorialForm (P : Pair) (m k : ℕ) (f : P.K) : Prop :=
  ∀ (O : ValuationSubring P.K) (b : Fin (P.M + 1)),
    IsDivisorial ℚ P.n O → (∀ i, P.x i / P.x b ∈ O) →
      ∃ u : Fin P.n → P.K, P.logJacobian u ≠ 0 ∧ f / (P.x b ^ k * P.logJacobian u ^ m) ∈ O ∧
        ((∃ j, O.valuation (aeval (fun i ↦ P.x i / P.x b) (P.g j)) = 1) →
          ∀ l, O.valuation (u l) = 1)

end Arithmetic.DivisorialModels

/-- Every logarithmic pluricanonical form on a `Pair` is divisorial. -/
def LogFormsAreDivisorial : Prop :=
  ∀ (P : AbcStatement.Pair) (m k : ℕ) (f : P.K),
    P.IsLogForm m k f → Arithmetic.DivisorialModels.IsDivisorialForm P m k f

end BombieriLangHeights

/-! ## Unconditional Proof of `BombieriLangHeights.LogFormsAreDivisorial` -/

namespace ArithmeticJets.LogFormsDivisorial

open MvPolynomial IsLocalRing
open BombieriLangHeights
open BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting
open BombieriLangHeights.AbcStatement
open BombieriLangHeights.Arithmetic.DivisorialModels

/-! ### Step 1: Centering a Valuation Subring on a Projective Chart -/

/-- When `O` contains `ℚ` and all chart ratios `P.x i / P.x b`, `P.chart b` lies inside `O`. -/
lemma chart_le_valuationSubring (P : Pair) (O : ValuationSubring P.K) (b : Fin (P.M + 1))
    (hQ : ∀ a : ℚ, algebraMap ℚ P.K a ∈ O) (hb : ∀ i, P.x i / P.x b ∈ O) :
    (P.chart b).toSubring ≤ O.toSubring := by
  let O_alg : Subalgebra ℚ P.K :=
    { O.toSubring with algebraMap_mem' := hQ }
  have hle : P.chart b ≤ O_alg := by
    rw [Pair.chart, Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact hb i
  intro y hy
  exact hle hy

/-- Canonical ring homomorphism from `P.chart b` into `O` when `O` is centered on chart `b`. -/
def chartToValuationSubring (P : Pair) (O : ValuationSubring P.K) (b : Fin (P.M + 1))
    (hQ : ∀ a : ℚ, algebraMap ℚ P.K a ∈ O) (hb : ∀ i, P.x i / P.x b ∈ O) :
    P.chart b →+* O :=
  Subring.inclusion (chart_le_valuationSubring P O b hQ hb)

/-- The center prime `q ∈ PrimeSpectrum (P.chart b)` of `O` on chart `b`. -/
def centerPrime (P : Pair) (O : ValuationSubring P.K) (b : Fin (P.M + 1))
    (hQ : ∀ a : ℚ, algebraMap ℚ P.K a ∈ O) (hb : ∀ i, P.x i / P.x b ∈ O) :
    PrimeSpectrum (P.chart b) where
  asIdeal := (maximalIdeal O).comap (chartToValuationSubring P O b hQ hb)
  isPrime := (maximalIdeal.isMaximal O).isPrime.comap _

/-- Elements regular at the center prime of `O` on `P.chart b` belong to `O`. -/
lemma regularAt_mem_of_center (P : Pair) (O : ValuationSubring P.K) (b : Fin (P.M + 1))
    (hQ : ∀ a : ℚ, algebraMap ℚ P.K a ∈ O) (hb : ∀ i, P.x i / P.x b ∈ O) {y : P.K}
    (hy : P.RegularAt b (centerPrime P O b hQ hb) y) : y ∈ O := by
  obtain ⟨s, hs_not_mem, hsy⟩ := hy
  have hs_not_max : chartToValuationSubring P O b hQ hb s ∉ maximalIdeal O := hs_not_mem
  have hs_unit : IsUnit (chartToValuationSubring P O b hQ hb s) :=
    notMem_maximalIdeal.mp hs_not_max
  have hs_val : O.valuation (s : P.K) = 1 :=
    (O.valuation_eq_one_iff (chartToValuationSubring P O b hQ hb s)).mp hs_unit
  have hsy_mem : (s : P.K) * y ∈ O :=
    chart_le_valuationSubring P O b hQ hb hsy
  have hsy_val : O.valuation ((s : P.K) * y) ≤ 1 :=
    (O.valuation_le_one_iff _).mpr hsy_mem
  rw [map_mul, hs_val, one_mul] at hsy_val
  exact (O.valuation_le_one_iff y).mp hsy_val

/-- Off the boundary (`O.valuation G_j = 1`), any `UnitOff` element has `O.valuation u = 1`. -/
lemma unitOff_valuation_eq_one_of_offBoundary (P : Pair) (O : ValuationSubring P.K)
    (b : Fin (P.M + 1)) (hQ : ∀ a : ℚ, algebraMap ℚ P.K a ∈ O) (hb : ∀ i, P.x i / P.x b ∈ O)
    {j : Fin P.r} (hj : O.valuation (aeval (fun i ↦ P.x i / P.x b) (P.g j)) = 1) {u : P.K}
    (hu : P.UnitOff b (centerPrime P O b hQ hb) u) : O.valuation u = 1 := by
  obtain ⟨hu_ne, hu_off⟩ := hu
  obtain ⟨N, hreg1, hreg2⟩ := hu_off j
  have hmem1 : aeval (fun i ↦ P.x i / P.x b) (P.g j) ^ N * u ∈ O :=
    regularAt_mem_of_center P O b hQ hb hreg1
  have hmem2 : aeval (fun i ↦ P.x i / P.x b) (P.g j) ^ N * u⁻¹ ∈ O :=
    regularAt_mem_of_center P O b hQ hb hreg2
  have hv1 : O.valuation (aeval (fun i ↦ P.x i / P.x b) (P.g j) ^ N * u) ≤ 1 :=
    (O.valuation_le_one_iff _).mpr hmem1
  have hv2 : O.valuation (aeval (fun i ↦ P.x i / P.x b) (P.g j) ^ N * u⁻¹) ≤ 1 :=
    (O.valuation_le_one_iff _).mpr hmem2
  rw [map_mul, map_pow, hj, one_pow, one_mul] at hv1 hv2
  rw [map_inv₀] at hv2
  have hu_val_ne : O.valuation u ≠ 0 := (Valuation.ne_zero_iff O.valuation).mpr hu_ne
  have hge1 : 1 ≤ O.valuation u := by
    have hu_nonneg : 0 ≤ O.valuation u := zero_le
    have hmul := mul_le_mul_of_nonneg_left hv2 hu_nonneg
    rwa [mul_inv_cancel₀ hu_val_ne, mul_one] at hmul
  exact le_antisymm hv1 hge1

/-! ### Step 2: Kähler Basis of a Transcendence Basis & `P.n = 0` Vacuity -/

open scoped IntermediateField.algebraAdjoinAdjoin in
/-- Any transcendence basis `s : ι → K` over `ℚ` in characteristic zero induces a `K`-basis
`i ↦ D ℚ K (s i)` of `Ω[K⁄ℚ]`. -/
noncomputable def kaehlerBasisOfTranscendenceBasis {K ι : Type*} [Field K] [CharZero K]
    (s : ι → K) (hs : IsTranscendenceBasis ℚ s) :
    Module.Basis ι K Ω[K⁄ℚ] :=
  let A_s := Algebra.adjoin ℚ (Set.range s)
  let E := IntermediateField.adjoin ℚ (Set.range s)
  let e_PA : MvPolynomial ι ℚ ≃ₐ[ℚ] A_s := hs.1.aevalEquiv
  let algPA : Algebra (MvPolynomial ι ℚ) A_s := e_PA.toAlgHom.toRingHom.toAlgebra
  have _hst_QPA : @IsScalarTower ℚ (MvPolynomial ι ℚ) A_s _ algPA.toSMul _ :=
    letI := algPA
    IsScalarTower.of_algebraMap_eq fun q ↦ (e_PA.commutes q).symm
  letI := algPA
  let e_self : MvPolynomial ι ℚ ≃ₐ[MvPolynomial ι ℚ] A_s :=
    { e_PA.toRingEquiv with commutes' := fun _ ↦ rfl }
  have _het_PA : Algebra.FormallyEtale (MvPolynomial ι ℚ) A_s :=
    Algebra.FormallyEtale.of_equiv e_self
  let B_A : Module.Basis ι A_s Ω[A_s⁄ℚ] :=
    ((KaehlerDifferential.mvPolynomialBasis ℚ ι).baseChange A_s).map
      (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℚ (MvPolynomial ι ℚ) A_s)
  have _het_AE : Algebra.FormallyEtale A_s E :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors A_s)
  have _halg_EK : Algebra.IsAlgebraic E K := hs.isAlgebraic_field
  have _hint_EK : Algebra.IsIntegral E K := inferInstance
  have _hsep_EK : Algebra.IsSeparable E K := Algebra.IsSeparable.of_integral E K
  have _het_EK : Algebra.FormallyEtale E K := Algebra.FormallyEtale.of_isSeparable E K
  have _het_AK : Algebra.FormallyEtale A_s K := Algebra.FormallyEtale.comp A_s E K
  (B_A.baseChange K).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℚ A_s K)

open scoped IntermediateField.algebraAdjoinAdjoin in
/-- Basis vectors of `kaehlerBasisOfTranscendenceBasis` are `KaehlerDifferential.D ℚ K (s i)`. -/
lemma kaehlerBasisOfTranscendenceBasis_apply {K ι : Type*} [Field K] [CharZero K]
    (s : ι → K) (hs : IsTranscendenceBasis ℚ s) (i : ι) :
    kaehlerBasisOfTranscendenceBasis s hs i = KaehlerDifferential.D ℚ K (s i) := by
  have hmv : KaehlerDifferential.mvPolynomialBasis ℚ ι i =
      KaehlerDifferential.D ℚ (MvPolynomial ι ℚ) (MvPolynomial.X i) := by
    have h1 := KaehlerDifferential.mvPolynomialBasis_repr_symm_single ℚ ι i (1 : MvPolynomial ι ℚ)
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

/-- Every finite transcendence basis of `P.K / ℚ` has cardinality `P.n`. -/
lemma card_eq_n_of_isTranscendenceBasis (P : Pair) {ι : Type*} [Fintype ι]
    (s : ι → P.K) (hs : IsTranscendenceBasis ℚ s) : Fintype.card ι = P.n := by
  classical
  let B_Ω : Module.Basis ι P.K Ω[P.K⁄ℚ] := kaehlerBasisOfTranscendenceBasis s hs
  let B_der : Module.Basis ι P.K (Derivation ℚ P.K P.K) :=
    B_Ω.dualBasis.map (KaehlerDifferential.linearMapEquivDerivation ℚ P.K)
  have h1 : Module.finrank P.K (Derivation ℚ P.K P.K) = Fintype.card ι :=
    Module.finrank_eq_card_basis B_der
  have h2 : Module.finrank P.K (Derivation ℚ P.K P.K) = P.n := by
    rw [Module.finrank_eq_card_basis P.der, Fintype.card_fin]
  exact h1.symm.trans h2

/-- `P.K` has finite transcendence degree over `ℚ`, and `Algebra.trdeg ℚ P.K = P.n`. -/
lemma pair_finTrdeg_and_trdeg_eq_n (P : Pair) :
    FinTrdeg ℚ P.K ∧ Algebra.trdeg ℚ P.K = P.n := by
  have hfg : (⊤ : IntermediateField ℚ P.K).FG := by
    rw [← P.adjoin_x]
    exact IntermediateField.fg_adjoin_of_finite (Set.finite_range P.x)
  have hfin : FinTrdeg ℚ P.K := ⟨⟨⊤, hfg, inferInstance⟩⟩
  obtain ⟨s, hs⟩ := exists_finset_isTranscendenceBasis ℚ P.K
  have hcard : Fintype.card s = P.n := card_eq_n_of_isTranscendenceBasis P ((↑) : s → P.K) hs
  have htr : Algebra.trdeg ℚ P.K = P.n := by
    rw [← hs.cardinalMk_eq_trdeg, Cardinal.mk_fintype s, hcard]
  exact ⟨hfin, htr⟩

/-- In an algebraic extension `K / ℚ`, any valuation subring of `K` containing `ℚ` is `⊤`. -/
lemma valuationSubring_eq_top_of_isAlgebraic {K : Type*} [Field K] [CharZero K]
    [Algebra.IsAlgebraic ℚ K] (O : ValuationSubring K)
    (hQ : ∀ q : ℚ, algebraMap ℚ K q ∈ O) : O = ⊤ := by
  ext y
  simp only [ValuationSubring.mem_top, iff_true]
  by_contra hy
  have hy_ne : y ≠ 0 := fun h0 ↦ hy (h0 ▸ O.zero_mem)
  have hy_inv : y⁻¹ ∈ O := (O.mem_or_inv_mem y).resolve_left hy
  obtain ⟨p, hp_monic, hp_eval⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) y).isIntegral
  let d := p.natDegree
  rcases Nat.eq_zero_or_pos d with hd0 | hd_pos
  · rw [Polynomial.eq_C_of_natDegree_eq_zero hd0] at hp_monic hp_eval
    have hc1 : p.coeff 0 = 1 := by
      simpa [Polynomial.Monic] using hp_monic
    rw [hc1] at hp_eval
    simp at hp_eval
  · suffices y ∈ O from hy this
    have hsum : ∑ i ∈ Finset.range (d + 1), algebraMap ℚ K (p.coeff i) * y ^ i = 0 := by
      simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, d] using hp_eval
    rw [Finset.sum_range_succ, show p.coeff d = 1 from hp_monic, map_one, one_mul] at hsum
    have hyd : y ^ d = - ∑ i ∈ Finset.range d, algebraMap ℚ K (p.coeff i) * y ^ i :=
      eq_neg_of_add_eq_zero_right hsum
    have hy_eq : y = (y⁻¹) ^ (d - 1) * y ^ d := by
      have hsplit : y ^ d = y ^ (d - 1) * y := by
        rw [← pow_succ, Nat.sub_add_cancel hd_pos]
      rw [hsplit, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hy_ne, one_pow, one_mul]
    rw [hy_eq, hyd, mul_neg, Finset.mul_sum]
    refine O.toSubring.neg_mem (O.toSubring.sum_mem fun i hi ↦ ?_)
    rw [Finset.mem_range] at hi
    have hterm : (y⁻¹) ^ (d - 1) * (algebraMap ℚ K (p.coeff i) * y ^ i) =
        algebraMap ℚ K (p.coeff i) * (y⁻¹) ^ (d - 1 - i) := by
      have hpow_d : d - 1 = (d - 1 - i) + i := (Nat.sub_add_cancel (by omega)).symm
      conv_lhs => rw [hpow_d, pow_add]
      calc
        ((y⁻¹) ^ (d - 1 - i) * (y⁻¹) ^ i) * (algebraMap ℚ K (p.coeff i) * y ^ i)
          = algebraMap ℚ K (p.coeff i) * (y⁻¹) ^ (d - 1 - i) * ((y⁻¹ * y) ^ i) := by
            rw [mul_pow]; ring
        _ = algebraMap ℚ K (p.coeff i) * (y⁻¹) ^ (d - 1 - i) := by
            rw [inv_mul_cancel₀ hy_ne, one_pow, mul_one]
    rw [hterm]
    exact O.mul_mem _ _ (hQ (p.coeff i)) (O.toSubring.pow_mem hy_inv _)

/-- `IsDivisorial ℚ 0 O` is impossible on a `Pair` with `P.n = 0`. -/
lemma not_isDivisorial_of_n_eq_zero (P : Pair) (h0 : P.n = 0) (O : ValuationSubring P.K) :
    ¬ IsDivisorial ℚ P.n O := by
  intro hO
  have htr : Algebra.trdeg ℚ P.K = 0 := by
    rw [(pair_finTrdeg_and_trdeg_eq_n P).2, h0, Nat.cast_zero]
  have halg : Algebra.IsAlgebraic ℚ P.K := trdeg_eq_zero_iff.mp htr
  exact hO.2.1 (valuationSubring_eq_top_of_isAlgebraic O hO.1)

/-! ### Step 3: Residual Rational Function Field & `IsDiscreteValuationRing O` -/

/-- The intermediate field of fractions of `ℚ[z]` when `∀ P ≠ 0, O.valuation (aeval z P) = 1`. -/
def residualField {K : Type*} [Field K] [CharZero K] {d : ℕ} (O : ValuationSubring K)
    (z : Fin d → K)
    (hz_val : ∀ P : MvPolynomial (Fin d) ℚ, P ≠ 0 → O.valuation (aeval z P) = 1) :
    IntermediateField ℚ K where
  carrier := {y : K | ∃ A B : MvPolynomial (Fin d) ℚ, B ≠ 0 ∧ y = aeval z A / aeval z B}
  add_mem' := by
    rintro _ _ ⟨A₁, B₁, hB₁, rfl⟩ ⟨A₂, B₂, hB₂, rfl⟩
    have hB₁_ne : aeval z B₁ ≠ 0 :=
      (Valuation.ne_zero_iff O.valuation).mp (by rw [hz_val B₁ hB₁]; exact one_ne_zero)
    have hB₂_ne : aeval z B₂ ≠ 0 :=
      (Valuation.ne_zero_iff O.valuation).mp (by rw [hz_val B₂ hB₂]; exact one_ne_zero)
    refine ⟨A₁ * B₂ + A₂ * B₁, B₁ * B₂, mul_ne_zero hB₁ hB₂, ?_⟩
    rw [div_add_div _ _ hB₁_ne hB₂_ne, map_add, map_mul, map_mul, map_mul]
    ring
  zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨A₁, B₁, hB₁, rfl⟩ ⟨A₂, B₂, hB₂, rfl⟩
    exact ⟨A₁ * A₂, B₁ * B₂, mul_ne_zero hB₁ hB₂, by rw [map_mul, map_mul, div_mul_div_comm]⟩
  one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
  inv_mem' := by
    rintro y ⟨A, B, hB, rfl⟩
    by_cases hA : A = 0
    · refine ⟨0, 1, one_ne_zero, ?_⟩
      simp [hA]
    · exact ⟨B, A, hA, inv_div _ _⟩
  algebraMap_mem' q := ⟨MvPolynomial.C q, 1, one_ne_zero, by simp⟩

/-- Every element of `residualField O z hz_val` belongs to `O`, and every nonzero element has
`O.valuation = 1`. -/
lemma residualField_mem_and_valuation {K : Type*} [Field K] [CharZero K] {d : ℕ}
    (O : ValuationSubring K) (z : Fin d → K)
    (hz_val : ∀ P : MvPolynomial (Fin d) ℚ, P ≠ 0 → O.valuation (aeval z P) = 1)
    {y : K} (hy : y ∈ residualField O z hz_val) :
    y ∈ O ∧ (y ≠ 0 → O.valuation y = 1) := by
  obtain ⟨A, B, hB, rfl⟩ := hy
  by_cases hA : A = 0
  · simp [hA, O.zero_mem]
  · have hv : O.valuation (aeval z A / aeval z B) = 1 := by
      rw [map_div₀, hz_val A hA, hz_val B hB, div_one]
    exact ⟨(O.valuation_le_one_iff _).mp hv.le, fun _ ↦ hv⟩

/-- Each coordinate `z r` belongs to `residualField O z hz_val` and has `O.valuation (z r) = 1`. -/
lemma coord_mem_residualField_and_val {K : Type*} [Field K] [CharZero K] {d : ℕ}
    (O : ValuationSubring K) (z : Fin d → K)
    (hz_val : ∀ P : MvPolynomial (Fin d) ℚ, P ≠ 0 → O.valuation (aeval z P) = 1) (r : Fin d) :
    z r ∈ residualField O z hz_val ∧ O.valuation (z r) = 1 := by
  have hmem : z r ∈ residualField O z hz_val :=
    ⟨MvPolynomial.X r, 1, one_ne_zero, by simp⟩
  have hv : O.valuation (z r) = 1 := by
    simpa using hz_val (MvPolynomial.X r) (MvPolynomial.X_ne_zero r)
  exact ⟨hmem, hv⟩

/-- Any nonzero element `s₀ ∈ K` with `O.valuation s₀ < 1` has injective evaluation on
`Polynomial (residualField O z hz_val)`. -/
lemma aeval_residualField_injective {K : Type*} [Field K] [CharZero K] {d : ℕ}
    (O : ValuationSubring K) (z : Fin d → K)
    (hz_val : ∀ P : MvPolynomial (Fin d) ℚ, P ≠ 0 → O.valuation (aeval z P) = 1)
    {s₀ : K} (hs₀_ne : s₀ ≠ 0) (hs₀_lt : O.valuation s₀ < 1) :
    Function.Injective (Polynomial.aeval s₀ : Polynomial (residualField O z hz_val) →ₐ[_] K) := by
  let L := residualField O z hz_val
  rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
  intro p hp
  by_contra hp_ne
  let k := p.natTrailingDegree
  have hck_ne : p.coeff k ≠ 0 := Polynomial.trailingCoeff_ne_zero.mpr hp_ne
  have hck_K_ne : ((p.coeff k : L) : K) ≠ 0 := by exact_mod_cast hck_ne
  have hck_val : O.valuation ((p.coeff k : L) : K) = 1 :=
    (residualField_mem_and_valuation O z hz_val (p.coeff k).2).2 hck_K_ne
  have hk_le : k ≤ p.natDegree := Polynomial.natTrailingDegree_le_natDegree p
  have heval : ∑ i ∈ Finset.range (p.natDegree + 1), ((p.coeff i : L) : K) * s₀ ^ i = 0 := by
    simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range] using hp
  have hsplit := Finset.sum_range_add
    (fun i ↦ ((p.coeff i : L) : K) * s₀ ^ i) k (p.natDegree + 1 - k)
  rw [Nat.add_sub_of_le (by omega)] at hsplit
  have hlow : ∑ i ∈ Finset.range k, ((p.coeff i : L) : K) * s₀ ^ i = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hi]
    simp
  rw [hlow, zero_add] at hsplit
  have hm_pos : 0 < p.natDegree + 1 - k := by omega
  obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
  conv_rhs at hsplit => rw [ht, Finset.sum_range_succ']
  simp only [Nat.add_zero] at hsplit
  have tail_eq : ∑ i ∈ Finset.range t, ((p.coeff (k + (i + 1)) : L) : K) * s₀ ^ (k + (i + 1)) =
      s₀ ^ k * (s₀ * ∑ i ∈ Finset.range t, ((p.coeff (k + (i + 1)) : L) : K) * s₀ ^ i) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pow_add, pow_succ']
    ring
  rw [tail_eq, mul_comm ((p.coeff k : L) : K) (s₀ ^ k), ← mul_add (s₀ ^ k)] at hsplit
  have hzero_prod : s₀ ^ k *
      ((s₀ * ∑ i ∈ Finset.range t, ((p.coeff (k + (i + 1)) : L) : K) * s₀ ^ i) +
        ((p.coeff k : L) : K)) = 0 := hsplit.symm.trans heval
  have hsum_zero := (mul_eq_zero.mp hzero_prod).resolve_left (pow_ne_zero k hs₀_ne)
  have hck_eq : ((p.coeff k : L) : K) =
      - (s₀ * ∑ i ∈ Finset.range t, ((p.coeff (k + (i + 1)) : L) : K) * s₀ ^ i) :=
    eq_neg_of_add_eq_zero_right hsum_zero
  have hs₀_mem : s₀ ∈ O := (O.valuation_le_one_iff s₀).mp hs₀_lt.le
  have hS_mem : (∑ i ∈ Finset.range t, ((p.coeff (k + (i + 1)) : L) : K) * s₀ ^ i) ∈ O :=
    O.toSubring.sum_mem fun i _ ↦
      O.mul_mem _ _ (residualField_mem_and_valuation O z hz_val (p.coeff (k + (i + 1))).2).1
        (O.toSubring.pow_mem hs₀_mem i)
  have hS_val : O.valuation
      (∑ i ∈ Finset.range t, ((p.coeff (k + (i + 1)) : L) : K) * s₀ ^ i) ≤ 1 :=
    (O.valuation_le_one_iff _).mpr hS_mem
  have hlt : O.valuation ((p.coeff k : L) : K) < 1 := by
    rw [hck_eq, Valuation.map_neg, map_mul]
    calc
      O.valuation s₀ *
          O.valuation (∑ i ∈ Finset.range t, ((p.coeff (k + (i + 1)) : L) : K) * s₀ ^ i)
        ≤ O.valuation s₀ * 1 := mul_le_mul_of_nonneg_left hS_val zero_le
      _ = O.valuation s₀ := mul_one _
      _ < 1 := hs₀_lt
  exact hlt.ne hck_val

/-- Adjoining `s₀` (`s₀ ≠ 0`, `O.valuation s₀ < 1`) to `z` yields an algebraically independent
tuple `Fin.cons s₀ z` over `ℚ`. -/
lemma algebraicIndependent_cons_of_val_lt_one {K : Type*} [Field K] [CharZero K] {d : ℕ}
    (O : ValuationSubring K) (z : Fin d → K)
    (hz_val : ∀ P : MvPolynomial (Fin d) ℚ, P ≠ 0 → O.valuation (aeval z P) = 1)
    {s₀ : K} (hs₀_ne : s₀ ≠ 0) (hs₀_lt : O.valuation s₀ < 1) :
    AlgebraicIndependent ℚ (Fin.cons s₀ z) := by
  let L := residualField O z hz_val
  let toL : MvPolynomial (Fin d) ℚ →+* L :=
    { toFun := fun P ↦ ⟨aeval z P, P, 1, one_ne_zero, by simp⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x y ↦ Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun x y ↦ Subtype.ext (by simp) }
  have htoL_inj : Function.Injective toL := by
    intro P₁ P₂ h
    by_contra hne
    have hsub_ne : P₁ - P₂ ≠ 0 := sub_ne_zero.mpr hne
    have heval0 : aeval z (P₁ - P₂) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact congrArg Subtype.val h
    have hv1 := hz_val (P₁ - P₂) hsub_ne
    rw [heval0, map_zero] at hv1
    exact zero_ne_one hv1
  rw [algebraicIndependent_iff]
  intro Q hQ
  let q : Polynomial (MvPolynomial (Fin d) ℚ) := MvPolynomial.finSuccEquiv ℚ d Q
  have hfs_all (R_poly : MvPolynomial (Fin (d + 1)) ℚ) :
      Polynomial.aeval s₀ ((MvPolynomial.finSuccEquiv ℚ d R_poly).map toL) =
        aeval (Fin.cons s₀ z) R_poly := by
    induction R_poly using MvPolynomial.induction_on with
    | C a =>
      rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, Polynomial.algebraMap_apply,
        Polynomial.map_C, Polynomial.aeval_C, AlgHom.commutes]
      change ((toL (MvPolynomial.C a) : L) : K) = algebraMap ℚ K a
      simp [toL]
    | add p₁ p₂ h₁ h₂ =>
      simp only [map_add, Polynomial.map_add, h₁, h₂]
    | mul_X p i hp =>
      simp only [map_mul, Polynomial.map_mul, hp]
      congr 1
      refine Fin.cases ?_ (fun r ↦ ?_) i
      · rw [MvPolynomial.finSuccEquiv_X_zero, Polynomial.map_X, Polynomial.aeval_X,
          MvPolynomial.aeval_X, Fin.cons_zero]
      · rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C, Polynomial.aeval_C,
          MvPolynomial.aeval_X, Fin.cons_succ]
        change (toL (MvPolynomial.X r) : K) = z r
        simp [toL]
  have hq_eval : Polynomial.aeval s₀ (q.map toL) = 0 := (hfs_all Q).trans hQ
  have hq_map_zero : q.map toL = 0 :=
    aeval_residualField_injective O z hz_val hs₀_ne hs₀_lt
      (hq_eval.trans (map_zero (Polynomial.aeval s₀)).symm)
  have hq_zero : q = 0 := Polynomial.map_eq_zero_iff htoL_inj |>.mp hq_map_zero
  exact (MvPolynomial.finSuccEquiv ℚ d).injective (hq_zero.trans (map_zero _).symm)

/-- When `P.n = d + 1` and `s₀ ∈ O \ {0}` satisfies `O.valuation s₀ < 1`, `Fin.cons s₀ z` is a
transcendence basis of `P.K / ℚ`, and `P.K` is finite-dimensional over `L(s₀)`. -/
lemma transcendenceBasis_and_finiteDimensional_over_adjoin (P : Pair) {d : ℕ}
    (hd : P.n = d + 1) (O : ValuationSubring P.K) (z : Fin d → P.K)
    (hz_val : ∀ Q : MvPolynomial (Fin d) ℚ, Q ≠ 0 → O.valuation (aeval z Q) = 1)
    {s₀ : P.K} (hs₀_ne : s₀ ≠ 0) (hs₀_lt : O.valuation s₀ < 1) :
    IsTranscendenceBasis ℚ (Fin.cons s₀ z) ∧
      FiniteDimensional
        (IntermediateField.adjoin (residualField O z hz_val) ({s₀} : Set P.K)) P.K := by
  have hind : AlgebraicIndependent ℚ (Fin.cons s₀ z) :=
    algebraicIndependent_cons_of_val_lt_one O z hz_val hs₀_ne hs₀_lt
  have htr : Algebra.trdeg ℚ P.K ≤ Cardinal.mk (Fin (d + 1)) := by
    rw [(pair_finTrdeg_and_trdeg_eq_n P).2, hd, Cardinal.mk_fin]
  have htb : IsTranscendenceBasis ℚ (Fin.cons s₀ z) :=
    hind.isTranscendenceBasis_of_trdeg_le_of_finite htr
  refine ⟨htb, ?_⟩
  let L := residualField O z hz_val
  let E_L : IntermediateField L P.K := IntermediateField.adjoin L ({s₀} : Set P.K)
  let E_Q : IntermediateField ℚ P.K := IntermediateField.adjoin ℚ (Set.range (Fin.cons s₀ z))
  have hE_le : E_Q ≤ E_L.restrictScalars ℚ := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    refine Fin.cases ?_ (fun r ↦ ?_) i
    · exact IntermediateField.subset_adjoin L ({s₀} : Set P.K) (Set.mem_singleton s₀)
    · change z r ∈ (E_L : Set P.K)
      have hzr : z r ∈ L := (coord_mem_residualField_and_val O z hz_val r).1
      exact E_L.algebraMap_mem ⟨z r, hzr⟩
  have halg_EQ : Algebra.IsAlgebraic E_Q P.K := htb.isAlgebraic_field
  have hint_EL (y : P.K) : IsIntegral E_L y := by
    obtain ⟨p, hp_ne, hp_eval⟩ := Algebra.IsAlgebraic.isAlgebraic (R := E_Q) y
    let ι_EE : E_Q →+* E_L := Subring.inclusion hE_le
    have hp_map_ne : p.map ι_EE ≠ 0 :=
      Polynomial.map_ne_zero_iff (Subring.inclusion_injective hE_le) |>.mpr hp_ne
    have halg_y : IsAlgebraic E_L y := ⟨p.map ι_EE, hp_map_ne, by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      exact hp_eval⟩
    exact halg_y.isIntegral
  have hadj_top : IntermediateField.adjoin E_L (Set.range P.x) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hyQ : y ∈ IntermediateField.adjoin ℚ (Set.range P.x) := by
      rw [P.adjoin_x]; trivial
    have hleQ : IntermediateField.adjoin ℚ (Set.range P.x) ≤
        (IntermediateField.adjoin E_L (Set.range P.x)).restrictScalars ℚ := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      exact IntermediateField.subset_adjoin E_L (Set.range P.x) ⟨i, rfl⟩
    exact hleQ hyQ
  have : Finite (Set.range P.x) := Set.finite_range P.x
  have hfd_sub : FiniteDimensional E_L ↥(IntermediateField.adjoin E_L (Set.range P.x)) :=
    IntermediateField.finiteDimensional_adjoin fun y _ ↦ hint_EL y
  rw [hadj_top] at hfd_sub
  exact LinearEquiv.finiteDimensional
    (IntermediateField.topEquiv (F := E_L) (E := P.K)).toLinearEquiv

/-- Canonical evaluation homomorphism `Polynomial (residualField O z hz_val) →+* O` at any
`s₀ ∈ K` with `O.valuation s₀ < 1`. -/
noncomputable def polyResidualToO {K : Type*} [Field K] [CharZero K] {d : ℕ}
    (O : ValuationSubring K) (z : Fin d → K)
    (hz_val : ∀ P : MvPolynomial (Fin d) ℚ, P ≠ 0 → O.valuation (aeval z P) = 1)
    (s₀ : K) (hs₀_lt : O.valuation s₀ < 1) :
    Polynomial (residualField O z hz_val) →+* O where
  toFun p := ⟨Polynomial.aeval s₀ p, by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
    have hs₀_O : s₀ ∈ O := (O.valuation_le_one_iff s₀).mp hs₀_lt.le
    exact O.toSubring.sum_mem fun i _ ↦
      O.mul_mem _ _ (residualField_mem_and_valuation O z hz_val (p.coeff i).2).1
        (O.toSubring.pow_mem hs₀_O i)⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' x y := Subtype.ext (map_mul _ x y)
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ x y)

/-- Abstract DVR maximality lemma: if `B` is a Dedekind domain with fraction field `K` embedding
into a valuation subring `O` of `K` such that `p_B = (maximalIdeal O).comap ι_BO ≠ ⊥`, then the
canonical localization lift `Localization.AtPrime p_B →+* O` is bijective (hence `O` is a DVR). -/
lemma dvr_bijective_of_dedekind_subring {K B : Type*} [Field K] [CommRing B]
    [IsDedekindDomain B] [Algebra B K] [IsFractionRing B K]
    (O : ValuationSubring K) (ι_BO : B →+* O)
    (hι_coe : ∀ x : B, (ι_BO x : K) = algebraMap B K x)
    (hp_ne_bot : (maximalIdeal O).comap ι_BO ≠ ⊥) :
    let p_B : Ideal B := (maximalIdeal O).comap ι_BO
    have : p_B.IsPrime := (maximalIdeal.isMaximal O).isPrime.comap ι_BO
    Function.Bijective
      (IsLocalization.lift (M := p_B.primeCompl) (S := Localization.AtPrime p_B)
        (g := ι_BO) fun y ↦ notMem_maximalIdeal.mp y.2) := by
  let p_B : Ideal B := (maximalIdeal O).comap ι_BO
  have hp_prime : p_B.IsPrime := (maximalIdeal.isMaximal O).isPrime.comap ι_BO
  let R_loc := Localization.AtPrime p_B
  have hdvr_R : IsDiscreteValuationRing R_loc :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain B hp_ne_bot R_loc
  have hmap_units (y : p_B.primeCompl) : IsUnit (ι_BO y) := notMem_maximalIdeal.mp y.2
  let ψ : R_loc →+* O := IsLocalization.lift (M := p_B.primeCompl) hmap_units
  have hι_inj : Function.Injective ι_BO := fun x₁ x₂ h ↦
    IsFractionRing.injective B K (by rw [← hι_coe x₁, ← hι_coe x₂, h])
  have hψ_inj : Function.Injective ψ := by
    rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
    intro r hr
    obtain ⟨⟨a, s⟩, has⟩ := IsLocalization.surj p_B.primeCompl r
    have hmul : ψ r * ψ (algebraMap B R_loc s) = ψ (algebraMap B R_loc a) := by
      rw [← map_mul, has]
    rw [hr, zero_mul, IsLocalization.lift_eq] at hmul
    have ha0 : a = 0 := hι_inj (hmul.symm.trans (map_zero ι_BO).symm)
    have hrs : r * algebraMap B R_loc s = 0 := by rw [has, ha0, map_zero]
    have hs_unit : IsUnit (algebraMap B R_loc s) := IsLocalization.map_units R_loc s
    exact (mul_eq_zero.mp hrs).resolve_right hs_unit.ne_zero
  refine ⟨hψ_inj, fun y_O ↦ ?_⟩
  by_cases hy0 : y_O = 0
  · exact ⟨0, by rw [hy0, map_zero]⟩
  · have hyK_ne : (y_O : K) ≠ 0 := fun h ↦ hy0 (Subtype.ext h)
    obtain ⟨a, b, hb_mem, hab_div⟩ := IsFractionRing.div_surjective (A := B) (y_O : K)
    have hb_ne : (b : B) ≠ 0 := nonZeroDivisors.ne_zero hb_mem
    have hbK_ne : algebraMap B K b ≠ 0 :=
      fun h ↦ hb_ne (IsFractionRing.injective B K (h.trans (map_zero _).symm))
    have ha_ne : a ≠ 0 := fun h0 ↦ by simp [h0] at hab_div; exact hyK_ne hab_div.symm
    obtain ⟨π_R, hπ_irr⟩ := IsDiscreteValuationRing.exists_irreducible R_loc
    have hB_R_inj : Function.Injective (algebraMap B R_loc) :=
      fun x₁ x₂ hx ↦ hι_inj (by simpa [ψ] using congrArg ψ hx)
    have ha'_ne : algebraMap B R_loc a ≠ 0 :=
      fun h ↦ ha_ne (hB_R_inj (h.trans (map_zero _).symm))
    have hb'_ne : algebraMap B R_loc b ≠ 0 :=
      fun h ↦ hb_ne (hB_R_inj (h.trans (map_zero _).symm))
    obtain ⟨n₁, u₁, hu₁⟩ :=
      IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha'_ne hπ_irr
    obtain ⟨n₂, u₂, hu₂⟩ :=
      IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb'_ne hπ_irr
    by_cases hle : n₂ ≤ n₁
    · let r : R_loc := (u₁ : R_loc) * (↑(u₂⁻¹) : R_loc) * π_R ^ (n₁ - n₂)
      refine ⟨r, Subtype.ext ?_⟩
      have hrb : r * algebraMap B R_loc b = algebraMap B R_loc a := by
        dsimp only [r]
        rw [hu₁, hu₂]
        have hpow : π_R ^ (n₁ - n₂) * π_R ^ n₂ = π_R ^ n₁ := by
          rw [← pow_add, Nat.sub_add_cancel hle]
        have hu_inv : (u₁ : R_loc) * ((↑(u₂⁻¹) : R_loc) * (u₂ : R_loc)) = u₁ := by
          rw [Units.inv_mul, mul_one]
        calc
          (u₁ : R_loc) * (↑(u₂⁻¹) : R_loc) * π_R ^ (n₁ - n₂) * ((u₂ : R_loc) * π_R ^ n₂)
            = ((u₁ : R_loc) * ((↑(u₂⁻¹) : R_loc) * (u₂ : R_loc))) *
                (π_R ^ (n₁ - n₂) * π_R ^ n₂) := by ring
          _ = (u₁ : R_loc) * π_R ^ n₁ := by rw [hu_inv, hpow]
      have hψ_rb : (ψ r : K) * algebraMap B K b = algebraMap B K a := by
        have h1 : ψ (r * algebraMap B R_loc b) = ψ (algebraMap B R_loc a) := congrArg ψ hrb
        rw [map_mul] at h1
        have h2 : (ψ r : K) * (ψ (algebraMap B R_loc b) : K) =
            (ψ (algebraMap B R_loc a) : K) := congrArg Subtype.val h1
        dsimp only [ψ] at h2
        rw [IsLocalization.lift_eq, IsLocalization.lift_eq, hι_coe, hι_coe] at h2
        exact h2
      rw [← hab_div, eq_div_iff hbK_ne]
      exact hψ_rb
    · exfalso
      push Not at hle
      have hπ_max_R : π_R ∈ maximalIdeal R_loc :=
        notMem_maximalIdeal.not.mp (not_not.mpr hπ_irr.not_isUnit)
      have hmax_eq : maximalIdeal R_loc = Ideal.map (algebraMap B R_loc) p_B :=
        Localization.AtPrime.map_eq_maximalIdeal.symm
      rw [hmax_eq] at hπ_max_R
      have hψπ_max : ψ π_R ∈ maximalIdeal O := by
        have hmem_map : ψ π_R ∈ (Ideal.map (algebraMap B R_loc) p_B).map ψ :=
          Ideal.mem_map_of_mem ψ hπ_max_R
        rw [Ideal.map_map] at hmem_map
        have hcomp : ψ.comp (algebraMap B R_loc) = ι_BO := by ext x; simp [ψ]
        rw [hcomp] at hmem_map
        exact Ideal.map_comap_le hmem_map
      have hψπ_lt : O.valuation (ψ π_R : K) < 1 :=
        (O.valuation_lt_one_iff (ψ π_R)).mp hψπ_max
      have hb_eq : algebraMap B R_loc b =
          algebraMap B R_loc a * (((u₂ : R_loc) * (↑(u₁⁻¹) : R_loc)) * π_R ^ (n₂ - n₁)) := by
        rw [hu₁, hu₂]
        have hpow : π_R ^ n₁ * π_R ^ (n₂ - n₁) = π_R ^ n₂ := by
          rw [← pow_add, Nat.add_sub_of_le hle.le]
        have hu_inv : (u₁ : R_loc) * (↑(u₁⁻¹) : R_loc) = 1 := Units.mul_inv u₁
        calc
          (u₂ : R_loc) * π_R ^ n₂
            = (u₂ : R_loc) * ((u₁ : R_loc) * (↑(u₁⁻¹) : R_loc)) *
                (π_R ^ n₁ * π_R ^ (n₂ - n₁)) := by rw [hu_inv, mul_one, hpow]
          _ = (u₁ : R_loc) * π_R ^ n₁ *
                (((u₂ : R_loc) * (↑(u₁⁻¹) : R_loc)) * π_R ^ (n₂ - n₁)) := by ring
      have hbK_eq : algebraMap B K b = algebraMap B K a *
          ((ψ ((u₂ : R_loc) * (↑(u₁⁻¹) : R_loc)) : O) : K) *
          (ψ π_R : K) ^ (n₂ - n₁) := by
        have h1 : ψ (algebraMap B R_loc b) =
            ψ (algebraMap B R_loc a * (((u₂ : R_loc) * (↑(u₁⁻¹) : R_loc)) * π_R ^ (n₂ - n₁))) :=
          congrArg ψ hb_eq
        rw [map_mul, map_mul, map_pow] at h1
        have h2 : (ψ (algebraMap B R_loc b) : K) =
            (ψ (algebraMap B R_loc a) : K) *
              (((ψ ((u₂ : R_loc) * (↑(u₁⁻¹) : R_loc)) : O) : K) * (ψ π_R : K) ^ (n₂ - n₁)) :=
          congrArg Subtype.val h1
        have h2a : (ψ (algebraMap B R_loc a) : K) = algebraMap B K a := by
          dsimp only [ψ]; rw [IsLocalization.lift_eq, hι_coe]
        have h2b : (ψ (algebraMap B R_loc b) : K) = algebraMap B K b := by
          dsimp only [ψ]; rw [IsLocalization.lift_eq, hι_coe]
        rw [h2a, h2b, ← mul_assoc] at h2
        exact h2
      have ha_yb : algebraMap B K a = (y_O : K) * algebraMap B K b :=
        ((eq_div_iff hbK_ne).mp hab_div.symm).symm
      have hone : (1 : K) = (y_O : K) *
          ((ψ ((u₂ : R_loc) * (↑(u₁⁻¹) : R_loc)) : O) : K) *
          (ψ π_R : K) ^ (n₂ - n₁) := by
        apply mul_left_cancel₀ hbK_ne
        rw [mul_one]
        calc
          algebraMap B K b = ((y_O : K) * algebraMap B K b) *
              ((ψ ((u₂ : R_loc) * (↑(u₁⁻¹) : R_loc)) : O) : K) *
              (ψ π_R : K) ^ (n₂ - n₁) := by rw [← ha_yb, ← hbK_eq]
          _ = algebraMap B K b * ((y_O : K) *
              ((ψ ((u₂ : R_loc) * (↑(u₁⁻¹) : R_loc)) : O) : K) *
              (ψ π_R : K) ^ (n₂ - n₁)) := by ring
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_pos_of_lt hle).ne'
      have hv1 := congrArg O.valuation hone
      rw [map_one, map_mul, map_mul, map_pow, hk, pow_succ] at hv1
      have hvy : O.valuation (y_O : K) ≤ 1 := O.valuation_le_one y_O
      have hvu : O.valuation ((ψ ((u₂ : R_loc) * (↑(u₁⁻¹) : R_loc)) : O) : K) ≤ 1 :=
        O.valuation_le_one _
      have hvpow : O.valuation (ψ π_R : K) ^ k ≤ 1 :=
        pow_le_one₀ zero_le hψπ_lt.le
      have hprod_le : O.valuation (y_O : K) *
          O.valuation ((ψ ((u₂ : R_loc) * (↑(u₁⁻¹) : R_loc)) : O) : K) *
          O.valuation (ψ π_R : K) ^ k ≤ 1 := by
        calc
          O.valuation (y_O : K) *
              O.valuation ((ψ ((u₂ : R_loc) * (↑(u₁⁻¹) : R_loc)) : O) : K) *
              O.valuation (ψ π_R : K) ^ k
            ≤ (1 * 1) * 1 :=
              mul_le_mul (mul_le_mul hvy hvu zero_le zero_le_one)
                hvpow zero_le (by norm_num)
          _ = 1 := by norm_num
      have hlt_one : (1 : O.ValueGroup) < 1 := by
        calc
          (1 : O.ValueGroup) = (O.valuation (y_O : K) *
              O.valuation ((ψ ((u₂ : R_loc) * (↑(u₁⁻¹) : R_loc)) : O) : K) *
              O.valuation (ψ π_R : K) ^ k) * O.valuation (ψ π_R : K) := by
            rw [hv1, ← mul_assoc]
          _ ≤ 1 * O.valuation (ψ π_R : K) :=
            mul_le_mul_of_nonneg_right hprod_le zero_le
          _ = O.valuation (ψ π_R : K) := one_mul _
          _ < 1 := hψπ_lt
      exact lt_irrefl 1 hlt_one

/-- Core Dedekind integral-closure localization lemma: for any `s₀ ∈ P.K \ {0}` with
`O.valuation s₀ < 1`, `O` is a discrete valuation ring (`IsDiscreteValuationRing O`), is
essentially of finite type over `Polynomial L` (via `polyResidualToO`), and every element of `O`
is a ratio in `O` of elements integral over `Polynomial L` with denominator outside
`maximalIdeal O`. -/
lemma dvr_and_essFiniteType_of_val_lt_one (P : Pair) {d : ℕ} (hd : P.n = d + 1)
    (O : ValuationSubring P.K) (z : Fin d → P.K)
    (hz_val : ∀ Q : MvPolynomial (Fin d) ℚ, Q ≠ 0 → O.valuation (aeval z Q) = 1)
    {s₀ : P.K} (hs₀_ne : s₀ ≠ 0) (hs₀_lt : O.valuation s₀ < 1) :
    let φ₀ := polyResidualToO O z hz_val s₀ hs₀_lt
    let algAO : Algebra (Polynomial (residualField O z hz_val)) O := φ₀.toAlgebra
    IsDiscreteValuationRing O ∧
      @Algebra.EssFiniteType (Polynomial (residualField O z hz_val)) O _ _ algAO ∧
      ∀ y : O, ∃ b s : O, s ∉ maximalIdeal O ∧ y * s = b ∧
        @IsIntegral (Polynomial (residualField O z hz_val)) O _ _ algAO b ∧
        @IsIntegral (Polynomial (residualField O z hz_val)) O _ _ algAO s := by
  let L := residualField O z hz_val
  let φ₀ := polyResidualToO O z hz_val s₀ hs₀_lt
  let E_L : IntermediateField L P.K := IntermediateField.adjoin L ({s₀} : Set P.K)
  have hfd : FiniteDimensional E_L P.K :=
    (transcendenceBasis_and_finiteDimensional_over_adjoin P hd O z hz_val hs₀_ne hs₀_lt).2
  have hinj_A : Function.Injective (Polynomial.aeval s₀ : Polynomial L →ₐ[L] P.K) :=
    aeval_residualField_injective O z hz_val hs₀_ne hs₀_lt
  let s₀_E : E_L := ⟨s₀, IntermediateField.subset_adjoin L ({s₀} : Set P.K) rfl⟩
  let toE : Polynomial L →ₐ[L] E_L := Polynomial.aeval s₀_E
  have htoe_coe (p : Polynomial L) : (toE p : P.K) = Polynomial.aeval s₀ p := by
    change (IntermediateField.val E_L) (Polynomial.aeval s₀_E p) = Polynomial.aeval s₀ p
    rw [← Polynomial.aeval_algHom_apply]
    rfl
  have hinj_E : Function.Injective toE := fun p₁ p₂ h ↦
    hinj_A (by rw [← htoe_coe p₁, ← htoe_coe p₂, h])
  let algAE : Algebra (Polynomial L) E_L := toE.toRingHom.toAlgebra
  let algAK : Algebra (Polynomial L) P.K :=
    (Polynomial.aeval s₀ : Polynomial L →ₐ[L] P.K).toRingHom.toAlgebra
  have hst_AEK : IsScalarTower (Polynomial L) E_L P.K :=
    IsScalarTower.of_algebraMap_eq fun p ↦ (htoe_coe p).symm
  -- Identify `E_L` as a fraction field of `Polynomial L`
  have hfrac_AE : IsFractionRing (Polynomial L) E_L := by
    let F_A := FractionRing (Polynomial L)
    let i_FA : F_A →ₐ[L] E_L := IsFractionRing.liftAlgHom (K := F_A) hinj_E
    have hsurj_FA : Function.Surjective i_FA := by
      let F_img : IntermediateField L P.K := i_FA.fieldRange.map (IntermediateField.val E_L)
      have hs₀_img : s₀ ∈ F_img := by
        refine ⟨s₀_E, ?_, rfl⟩
        refine ⟨algebraMap (Polynomial L) F_A Polynomial.X, ?_⟩
        change IsFractionRing.lift hinj_E (algebraMap (Polynomial L) F_A Polynomial.X) = s₀_E
        rw [IsFractionRing.lift_algebraMap]
        exact Polynomial.aeval_X s₀_E
      have hle_img : E_L ≤ F_img :=
        IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hs₀_img)
      intro x
      obtain ⟨y, hy_mem, hy_eq⟩ := hle_img x.2
      obtain ⟨z_F, rfl⟩ := hy_mem
      exact ⟨z_F, Subtype.ext hy_eq⟩
    let eqv_FE : F_A ≃ₐ[L] E_L := AlgEquiv.ofBijective i_FA ⟨i_FA.injective, hsurj_FA⟩
    have hcomm (p : Polynomial L) : eqv_FE (algebraMap (Polynomial L) F_A p) = toE p :=
      IsFractionRing.lift_algebraMap hinj_E p
    exact
      { map_units := fun y ↦ by
          change IsUnit (toE y)
          rw [← hcomm y]
          exact eqv_FE.toRingHom.isUnit_map (IsLocalization.map_units F_A y)
        surj := fun x ↦ by
          obtain ⟨⟨a, s⟩, has⟩ := IsLocalization.surj (nonZeroDivisors (Polynomial L))
            (eqv_FE.symm x)
          refine ⟨⟨a, s⟩, ?_⟩
          have h1 := congrArg eqv_FE has
          rw [map_mul, eqv_FE.apply_symm_apply, hcomm, hcomm] at h1
          exact h1
        exists_of_eq := fun h ↦ ⟨1, by simpa using hinj_E h⟩ }
  have hsep_EK : Algebra.IsSeparable E_L P.K := Algebra.IsSeparable.of_integral E_L P.K
  let B := integralClosure (Polynomial L) P.K
  have hdd_B : IsDedekindDomain B :=
    IsIntegralClosure.isDedekindDomain (Polynomial L) E_L P.K B
  have hfrac_BK : IsFractionRing B P.K :=
    IsIntegralClosure.isFractionRing_of_finite_extension (Polynomial L) E_L P.K B
  have hfin_AB : Module.Finite (Polynomial L) B :=
    IsIntegralClosure.finite (Polynomial L) E_L P.K B
  have hft_AB : Algebra.FiniteType (Polynomial L) B := inferInstance
  have hB_le_O : B.toSubring ≤ O.toSubring := by
    intro b hb
    obtain ⟨P_b, hP_monic, hP_eval⟩ := hb
    have hb_int_O : IsIntegral O b := ⟨P_b.map φ₀, hP_monic.map φ₀, by
      rw [Polynomial.eval₂_map]
      exact hP_eval⟩
    obtain ⟨y_O, hy_O⟩ := IsIntegrallyClosed.isIntegral_iff.mp hb_int_O
    rw [← hy_O]
    exact y_O.2
  let ι_BO : B →+* O := Subring.inclusion hB_le_O
  let p_B : Ideal B := (maximalIdeal O).comap ι_BO
  have hp_prime : p_B.IsPrime := (maximalIdeal.isMaximal O).isPrime.comap ι_BO
  have hs₀_in_B : s₀ ∈ B := by
    have hX : algebraMap (Polynomial L) P.K Polynomial.X = s₀ := Polynomial.aeval_X s₀
    rw [← hX]
    exact B.algebraMap_mem Polynomial.X
  have hp_ne_bot : p_B ≠ ⊥ := by
    intro hbot
    have hs₀_p : (⟨s₀, hs₀_in_B⟩ : B) ∈ p_B := by
      change (⟨s₀, hB_le_O hs₀_in_B⟩ : O) ∈ maximalIdeal O
      exact (O.valuation_lt_one_iff _).mpr hs₀_lt
    rw [hbot, Ideal.mem_bot] at hs₀_p
    exact hs₀_ne (congrArg Subtype.val hs₀_p)
  let R_loc := Localization.AtPrime p_B
  have hdvr_R : IsDiscreteValuationRing R_loc :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain B hp_ne_bot R_loc
  have hmap_units (y : p_B.primeCompl) : IsUnit (ι_BO y) := notMem_maximalIdeal.mp y.2
  let ψ : R_loc →+* O := IsLocalization.lift (M := p_B.primeCompl) hmap_units
  have hψ_bij : Function.Bijective ψ :=
    dvr_bijective_of_dedekind_subring O ι_BO (fun _ ↦ rfl) hp_ne_bot
  have hdvr_O : IsDiscreteValuationRing O :=
    IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing
      (RingEquiv.ofBijective ψ hψ_bij)
  let algBO : Algebra B O := ι_BO.toAlgebra
  let algAO : Algebra (Polynomial L) O := φ₀.toAlgebra
  have hst_ABO : IsScalarTower (Polynomial L) B O :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hquot (y : O) : ∃ a : B, ∃ s : p_B.primeCompl, y * ι_BO s = ι_BO a := by
    obtain ⟨r, rfl⟩ := hψ_bij.2 y
    obtain ⟨⟨a, s⟩, has⟩ := IsLocalization.surj p_B.primeCompl r
    refine ⟨a, s, ?_⟩
    have h1 := congrArg ψ has
    rw [map_mul, IsLocalization.lift_eq, IsLocalization.lift_eq] at h1
    exact h1
  have hloc_BO : IsLocalization p_B.primeCompl O :=
    { map_units := hmap_units
      surj := fun y ↦ by
        obtain ⟨a, s, has⟩ := hquot y
        exact ⟨⟨a, s⟩, has⟩
      exists_of_eq := fun h ↦ ⟨1, by simpa using (Subring.inclusion_injective hB_le_O) h⟩ }
  have heft_BO : Algebra.EssFiniteType B O :=
    Algebra.EssFiniteType.of_isLocalization O p_B.primeCompl
  have heft_AO : Algebra.EssFiniteType (Polynomial L) O :=
    Algebra.EssFiniteType.comp (Polynomial L) B O
  have hint_BO (c : B) : IsIntegral (Polynomial L) (ι_BO c) := by
    obtain ⟨P_c, hP_monic, hP_eval⟩ := c.2
    refine ⟨P_c, hP_monic, ?_⟩
    apply Subtype.ext
    rw [Polynomial.eval₂_eq_sum_range] at hP_eval
    rw [Polynomial.eval₂_eq_sum_range]
    change O.toSubring.subtype
        (∑ i ∈ Finset.range (P_c.natDegree + 1),
          (algebraMap (Polynomial L) O) (P_c.coeff i) * ι_BO c ^ i) = 0
    rw [map_sum]
    exact hP_eval
  refine ⟨hdvr_O, heft_AO, fun y ↦ ?_⟩
  obtain ⟨a, s, has⟩ := hquot y
  exact ⟨ι_BO a, ι_BO s, s.2, has, hint_BO a, hint_BO s.1⟩

/-- Every divisorial valuation subring `O` on a `Pair` with `P.n = d + 1` is a discrete valuation
ring (`IsDiscreteValuationRing O`). -/
lemma isDiscreteValuationRing_of_isDivisorial (P : Pair) {d : ℕ} (hd : P.n = d + 1)
    (O : ValuationSubring P.K) (z : Fin d → P.K)
    (hO_ne_top : O ≠ ⊤)
    (hz_val : ∀ Q : MvPolynomial (Fin d) ℚ, Q ≠ 0 → O.valuation (aeval z Q) = 1) :
    IsDiscreteValuationRing O := by
  have hex_not : ∃ t : P.K, t ∉ O := by
    by_contra! hall
    exact hO_ne_top (by ext t; simp [hall t])
  obtain ⟨t, ht_not⟩ := hex_not
  have ht_gt : 1 < O.valuation t := not_le.mp ((O.valuation_le_one_iff t).not.mpr ht_not)
  have ht_ne : t ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero] at ht_gt
    exact not_le_of_gt ht_gt zero_le_one
  let s₀ : P.K := t⁻¹
  have hs₀_ne : s₀ ≠ 0 := inv_ne_zero ht_ne
  have hs₀_lt : O.valuation s₀ < 1 := by
    have hv_pos : 0 < O.valuation s₀ :=
      zero_lt_iff.mpr ((Valuation.ne_zero_iff O.valuation).mpr hs₀_ne)
    have hmul : O.valuation s₀ * O.valuation t = 1 := by
      rw [← map_mul, inv_mul_cancel₀ ht_ne, map_one]
    by_contra! hge
    have : 1 * 1 < O.valuation s₀ * O.valuation t :=
      mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hge ht_gt zero_le_one hv_pos
    rw [hmul, mul_one] at this
    exact lt_irrefl 1 this
  exact (dvr_and_essFiniteType_of_val_lt_one P hd O z hz_val hs₀_ne hs₀_lt).1

/-! ### Step 4: Dual Derivations Preserving `O` via Unramified Local Rings -/

/-- If a `ℚ`-derivation `δ : Derivation ℚ P.K P.K` maps an irreducible uniformizer `ϖ` of `O` and
all residual coordinates `z r` into `O`, then `δ a ∈ O` for every `a ∈ O`. -/
lemma derivation_mem_of_uniformizer_and_residual (P : Pair) {d : ℕ} (hd : P.n = d + 1)
    (O : ValuationSubring P.K) [IsDiscreteValuationRing O] (z : Fin d → P.K)
    (hz_val : ∀ Q : MvPolynomial (Fin d) ℚ, Q ≠ 0 → O.valuation (aeval z Q) = 1)
    (ϖ : O) (hϖ : Irreducible ϖ)
    (δ : Derivation ℚ P.K P.K) (hδ_ϖ : δ (ϖ : P.K) ∈ O) (hδ_z : ∀ r, δ (z r) ∈ O) :
    ∀ a ∈ O, δ a ∈ O := by
  have hϖ_ne : (ϖ : P.K) ≠ 0 := fun h ↦ hϖ.ne_zero (Subtype.ext h)
  have hϖ_max : ϖ ∈ maximalIdeal O :=
    notMem_maximalIdeal.not.mp (not_not.mpr hϖ.not_isUnit)
  have hϖ_lt : O.valuation (ϖ : P.K) < 1 := (O.valuation_lt_one_iff ϖ).mp hϖ_max
  obtain ⟨_, heft_AO, hquot_int⟩ :=
    dvr_and_essFiniteType_of_val_lt_one P hd O z hz_val hϖ_ne hϖ_lt
  let L := residualField O z hz_val
  let φ₀ : Polynomial L →+* O := polyResidualToO O z hz_val (ϖ : P.K) hϖ_lt
  let algAO : Algebra (Polynomial L) O := φ₀.toAlgebra
  -- Localize `Polynomial L` at `q₀ = (maximalIdeal O).comap φ₀` to obtain unramified `R₀ → O`
  let q₀ : Ideal (Polynomial L) := (maximalIdeal O).comap φ₀
  have hq₀_prime : q₀.IsPrime := (maximalIdeal.isMaximal O).isPrime.comap φ₀
  let R₀ := Localization.AtPrime q₀
  have hmap_units_A (y : q₀.primeCompl) : IsUnit (φ₀ y) := notMem_maximalIdeal.mp y.2
  let ψ₀ : R₀ →+* O := IsLocalization.lift (M := q₀.primeCompl) hmap_units_A
  let algR₀O : Algebra R₀ O := ψ₀.toAlgebra
  have hst_AR₀O : IsScalarTower (Polynomial L) R₀ O :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (IsLocalization.lift_eq hmap_units_A x).symm
  have heft_R₀O : Algebra.EssFiniteType R₀ O :=
    Algebra.EssFiniteType.of_comp (Polynomial L) R₀ O
  have hmap_max_le : (maximalIdeal R₀).map (algebraMap R₀ O) ≤ maximalIdeal O := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map,
      ← IsScalarTower.algebraMap_eq (Polynomial L) R₀ O]
    exact Ideal.map_le_iff_le_comap.mpr le_rfl
  have hloc_hom : IsLocalHom (algebraMap R₀ O) :=
    ⟨fun r hr ↦ by
      by_contra hnot_unit
      have hr_max : r ∈ maximalIdeal R₀ := notMem_maximalIdeal.not.mp (not_not.mpr hnot_unit)
      have himg_max : algebraMap R₀ O r ∈ maximalIdeal O :=
        hmap_max_le (Ideal.mem_map_of_mem (algebraMap R₀ O) hr_max)
      exact (notMem_maximalIdeal.mpr hr) himg_max⟩
  have hmap_max_eq : (maximalIdeal R₀).map (algebraMap R₀ O) = maximalIdeal O := by
    refine le_antisymm hmap_max_le ?_
    rw [hϖ.maximalIdeal_eq, Ideal.span_le, Set.singleton_subset_iff]
    have hX_φ : φ₀ Polynomial.X = ϖ := Subtype.ext (Polynomial.aeval_X (ϖ : P.K))
    have hX_q₀ : (Polynomial.X : Polynomial L) ∈ q₀ := by
      change φ₀ Polynomial.X ∈ maximalIdeal O
      rw [hX_φ]
      exact hϖ_max
    have hX_maxR : algebraMap (Polynomial L) R₀ Polynomial.X ∈ maximalIdeal R₀ :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff R₀ q₀ Polynomial.X).mpr hX_q₀
    have hψX : algebraMap R₀ O (algebraMap (Polynomial L) R₀ Polynomial.X) = ϖ := by
      rw [← IsScalarTower.algebraMap_apply (Polynomial L) R₀ O]
      exact hX_φ
    rw [← hψX]
    exact Ideal.mem_map_of_mem (algebraMap R₀ O) hX_maxR
  -- Separability of `ResidueField O / ResidueField R₀` in `CharZero`
  have hchar_res : CharZero (ResidueField R₀) := by
    let qToRes : ℚ →+* ResidueField R₀ :=
      (residue R₀).comp ((algebraMap (Polynomial L) R₀).comp (algebraMap ℚ (Polynomial L)))
    let algQRes : Algebra ℚ (ResidueField R₀) := qToRes.toAlgebra
    exact charZero_of_injective_algebraMap qToRes.injective
  have hint_res : Algebra.IsIntegral (ResidueField R₀) (ResidueField O) := by
    constructor
    intro ξ
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective ξ
    obtain ⟨b, s, hs_not_max, hbs, hb_intA, hs_intA⟩ := hquot_int y
    have hs_res_ne : residue O s ≠ 0 := by
      rw [ne_eq, IsLocalRing.residue_eq_zero_iff]
      exact hs_not_max
    have hy_res : residue O y = residue O b * (residue O s)⁻¹ := by
      apply mul_right_cancel₀ hs_res_ne
      rw [inv_mul_cancel_right₀ hs_res_ne, ← map_mul]
      exact congrArg (residue O) hbs
    have hint_to_res {c : O} (hc : @IsIntegral (Polynomial L) O _ _ algAO c) :
        IsIntegral (ResidueField R₀) (residue O c) := by
      obtain ⟨P_c, hP_monic, hP_eval⟩ := hc
      let aToResR : Polynomial L →+* ResidueField R₀ :=
        (residue R₀).comp (algebraMap (Polynomial L) R₀)
      refine ⟨P_c.map aToResR, hP_monic.map aToResR, ?_⟩
      rw [Polynomial.eval₂_map]
      have hcomp_eq : (algebraMap (ResidueField R₀) (ResidueField O)).comp aToResR =
          (residue O).comp φ₀ :=
        RingHom.ext fun p ↦ by
          change (IsLocalRing.ResidueField.map (algebraMap R₀ O))
              (residue R₀ (algebraMap _ R₀ p)) = residue O (φ₀ p)
          rw [IsLocalRing.ResidueField.map_residue,
            ← IsScalarTower.algebraMap_apply (Polynomial L) R₀ O]
          rfl
      rw [hcomp_eq, ← Polynomial.hom_eval₂]
      change (residue O) (Polynomial.eval₂ (algebraMap (Polynomial L) O) c P_c) = 0
      rw [hP_eval, map_zero]
    let S_gen : Set (ResidueField O) := {residue O b, residue O s}
    have : Finite S_gen := Set.toFinite S_gen
    let K_sub := IntermediateField.adjoin (ResidueField R₀) S_gen
    have hfd_K : FiniteDimensional (ResidueField R₀) K_sub :=
      IntermediateField.finiteDimensional_adjoin fun w hw ↦ by
        rcases hw with rfl | rfl
        · exact hint_to_res hb_intA
        · exact hint_to_res hs_intA
    have hint_K : Algebra.IsIntegral (ResidueField R₀) K_sub :=
      Algebra.IsIntegral.of_finite (ResidueField R₀) K_sub
    have hξ_mem : residue O y ∈ K_sub := by
      rw [hy_res]
      exact K_sub.mul_mem
        (IntermediateField.subset_adjoin _ _ (Or.inl rfl))
        (K_sub.inv_mem (IntermediateField.subset_adjoin _ _ (Or.inr rfl)))
    have hξ_int_sub : IsIntegral (ResidueField R₀) (⟨residue O y, hξ_mem⟩ : K_sub) :=
      Algebra.IsIntegral.isIntegral _
    exact IsIntegral.map (IntermediateField.val K_sub) hξ_int_sub
  have hsep_res : Algebra.IsSeparable (ResidueField R₀) (ResidueField O) :=
    Algebra.IsSeparable.of_integral (ResidueField R₀) (ResidueField O)
  have hunram : Algebra.FormallyUnramified R₀ O :=
    Algebra.FormallyUnramified.of_map_maximalIdeal hmap_max_eq
  -- Use `δ` restricted to `O` and `FormallyUnramified R₀ O` to show `δ a ∈ O` for all `a ∈ O`
  have hδ_polyQ (Q : MvPolynomial (Fin d) ℚ) : δ (aeval z Q) ∈ O := by
    induction Q using MvPolynomial.induction_on with
    | C q =>
      rw [MvPolynomial.aeval_C, Derivation.map_algebraMap]
      exact O.zero_mem
    | add p₁ p₂ h₁ h₂ =>
      rw [map_add, map_add]
      exact O.add_mem _ _ h₁ h₂
    | mul_X p r hp =>
      rw [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      have hp_O : aeval z p ∈ O :=
        (residualField_mem_and_valuation O z hz_val ⟨p, 1, one_ne_zero, by simp⟩).1
      have hzr_O : z r ∈ O :=
        (O.valuation_le_one_iff _).mp (coord_mem_residualField_and_val O z hz_val r).2.le
      exact O.add_mem _ _ (O.mul_mem _ _ hp_O (hδ_z r)) (O.mul_mem _ _ hzr_O hp)
  have hδ_L (c : L) : δ (c : P.K) ∈ O := by
    obtain ⟨P₁, P₂, hP₂, hc_eq⟩ := c.2
    have hP₂_val : O.valuation (aeval z P₂) = 1 := hz_val P₂ hP₂
    have hP₂_ne : aeval z P₂ ≠ 0 :=
      (Valuation.ne_zero_iff O.valuation).mp (by rw [hP₂_val]; exact one_ne_zero)
    have hP₂_inv_O : (aeval z P₂)⁻¹ ∈ O := by
      rw [← O.valuation_le_one_iff, map_inv₀, hP₂_val, inv_one]
    have hmul_eq : aeval z P₂ * (c : P.K) = aeval z P₁ := by
      rw [hc_eq, mul_div_cancel₀ _ hP₂_ne]
    have hleib : δ (aeval z P₁) = aeval z P₂ * δ (c : P.K) + (c : P.K) * δ (aeval z P₂) := by
      rw [← hmul_eq, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have hsolve : δ (c : P.K) =
        (aeval z P₂)⁻¹ * (δ (aeval z P₁) - (c : P.K) * δ (aeval z P₂)) := by
      apply mul_left_cancel₀ hP₂_ne
      rw [← mul_assoc, mul_inv_cancel₀ hP₂_ne, one_mul]
      exact eq_sub_of_add_eq hleib.symm
    rw [hsolve]
    exact O.mul_mem _ _ hP₂_inv_O
      (O.toSubring.sub_mem (hδ_polyQ P₁)
        (O.mul_mem _ _ (residualField_mem_and_valuation O z hz_val c.2).1 (hδ_polyQ P₂)))
  have hδ_A (p : Polynomial L) : δ ((φ₀ p : O) : P.K) ∈ O := by
    change δ (Polynomial.aeval (ϖ : P.K) p) ∈ O
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ =>
      rw [map_add, map_add]
      exact O.add_mem _ _ h₁ h₂
    | monomial n c =>
      have hmon : Polynomial.aeval (ϖ : P.K) (Polynomial.monomial n c) =
          (c : P.K) * (ϖ : P.K) ^ n := by
        simp [Polynomial.aeval_monomial]
      rw [hmon, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      have hpow_δ : ∀ k : ℕ, δ ((ϖ : P.K) ^ k) ∈ O := by
        intro k
        induction k with
        | zero => rw [pow_zero, δ.map_one_eq_zero]; exact O.zero_mem
        | succ k ih =>
          rw [pow_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
          exact O.add_mem _ _
            (O.mul_mem _ _ (O.toSubring.pow_mem ϖ.2 k) hδ_ϖ)
            (O.mul_mem _ _ ϖ.2 ih)
      exact O.add_mem _ _
        (O.mul_mem _ _ (residualField_mem_and_valuation O z hz_val c.2).1 (hpow_δ n))
        (O.mul_mem _ _ (O.toSubring.pow_mem ϖ.2 n) (hδ_L c))
  have hδ_R₀ (r : R₀) : δ ((algebraMap R₀ O r : O) : P.K) ∈ O := by
    obtain ⟨⟨p, s⟩, hps⟩ := IsLocalization.surj q₀.primeCompl r
    have hs_unit : IsUnit (φ₀ s) := hmap_units_A s
    have hs_val : O.valuation ((φ₀ s : O) : P.K) = 1 :=
      (O.valuation_eq_one_iff (φ₀ s)).mp hs_unit
    have hs_ne : ((φ₀ s : O) : P.K) ≠ 0 :=
      (Valuation.ne_zero_iff O.valuation).mp (by rw [hs_val]; exact one_ne_zero)
    have hs_inv_O : ((φ₀ s : O) : P.K)⁻¹ ∈ O := by
      rw [← O.valuation_le_one_iff, map_inv₀, hs_val, inv_one]
    have hmul_O : ((algebraMap R₀ O r : O) : P.K) * ((φ₀ s : O) : P.K) = ((φ₀ p : O) : P.K) := by
      have h1 : algebraMap R₀ O (r * algebraMap (Polynomial L) R₀ s) =
          algebraMap R₀ O (algebraMap (Polynomial L) R₀ p) := congrArg (algebraMap R₀ O) hps
      rw [map_mul, ← IsScalarTower.algebraMap_apply (Polynomial L) R₀ O,
        ← IsScalarTower.algebraMap_apply (Polynomial L) R₀ O] at h1
      exact congrArg Subtype.val h1
    have hleib : δ ((φ₀ p : O) : P.K) =
        ((algebraMap R₀ O r : O) : P.K) * δ ((φ₀ s : O) : P.K) +
          ((φ₀ s : O) : P.K) * δ ((algebraMap R₀ O r : O) : P.K) := by
      rw [← hmul_O, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have hsolve : δ ((algebraMap R₀ O r : O) : P.K) =
        ((φ₀ s : O) : P.K)⁻¹ *
          (δ ((φ₀ p : O) : P.K) - ((algebraMap R₀ O r : O) : P.K) * δ ((φ₀ s : O) : P.K)) := by
      apply mul_left_cancel₀ hs_ne
      rw [← mul_assoc, mul_inv_cancel₀ hs_ne, one_mul]
      exact eq_sub_of_add_eq' hleib.symm
    rw [hsolve]
    exact O.mul_mem _ _ hs_inv_O
      (O.toSubring.sub_mem (hδ_A p) (O.mul_mem _ _ (algebraMap R₀ O r).2 (hδ_A s)))
  -- Restrict `δ` to `Derivation ℚ O P.K` and factor through `Ω[O⁄ℚ]`
  have hQ_mem_O (q : ℚ) : algebraMap ℚ P.K q ∈ O :=
    (residualField_mem_and_valuation O z hz_val (L.algebraMap_mem q)).1
  let qToO : ℚ →+* O :=
    { toFun := fun q ↦ ⟨algebraMap ℚ P.K q, hQ_mem_O q⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun x y ↦ Subtype.ext (map_mul _ x y)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y ↦ Subtype.ext (map_add _ x y) }
  let algQO : Algebra ℚ O := qToO.toAlgebra
  have hst_QR₀O : IsScalarTower ℚ R₀ O :=
    IsScalarTower.of_algebraMap_eq fun q ↦ Subtype.ext (by
      have hQR : algebraMap ℚ R₀ q = algebraMap (Polynomial L) R₀ (algebraMap ℚ (Polynomial L) q) :=
        IsScalarTower.algebraMap_apply ℚ (Polynomial L) R₀ q
      rw [hQR, ← IsScalarTower.algebraMap_apply (Polynomial L) R₀ O]
      change algebraMap ℚ P.K q = Polynomial.aeval (ϖ : P.K) (algebraMap ℚ (Polynomial L) q)
      simp)
  have hst_QOK : IsScalarTower ℚ O P.K :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let δ_O : Derivation ℚ O P.K :=
    { toFun := fun x ↦ δ (x : P.K)
      map_add' := fun x y ↦ δ.map_add (x : P.K) (y : P.K)
      map_smul' := fun q x ↦ by
        change δ (algebraMap ℚ P.K q * (x : P.K)) = q • δ (x : P.K)
        rw [← Algebra.smul_def, δ.map_smul]
      map_one_eq_zero' := δ.map_one_eq_zero
      leibniz' := fun x y ↦ by
        change δ ((x : P.K) * (y : P.K)) = (x : P.K) * δ (y : P.K) + (y : P.K) * δ (x : P.K)
        rw [δ.leibniz, smul_eq_mul, smul_eq_mul] }
  let L_map : Ω[O⁄ℚ] →ₗ[O] P.K := δ_O.liftKaehlerDifferential
  have hτ_in_O (τ : TensorProduct R₀ O Ω[R₀⁄ℚ]) :
      L_map (KaehlerDifferential.mapBaseChange ℚ R₀ O τ) ∈ O := by
    refine TensorProduct.inductionOn τ (fun a η ↦ ?_) (fun x y hx hy ↦ ?_)
    · rw [KaehlerDifferential.mapBaseChange_tmul, map_smul]
      change (a : P.K) * L_map (KaehlerDifferential.map ℚ ℚ R₀ O η) ∈ O
      refine O.mul_mem _ _ a.2 ?_
      have hη_mem : η ∈ Submodule.span R₀ (Set.range (KaehlerDifferential.D ℚ R₀)) := by
        rw [KaehlerDifferential.span_range_derivation]
        trivial
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hη_mem
      · rintro _ ⟨r, rfl⟩
        rw [KaehlerDifferential.map_D, Derivation.liftKaehlerDifferential_comp_D]
        exact hδ_R₀ r
      · rw [map_zero, map_zero]
        exact O.zero_mem
      · intro x y _ _ hx hy
        rw [map_add, map_add]
        exact O.add_mem _ _ hx hy
      · intro r x _ hx
        rw [(KaehlerDifferential.map ℚ ℚ R₀ O).map_smul,
          ← IsScalarTower.algebraMap_smul O r, L_map.map_smul]
        exact O.mul_mem _ _ (algebraMap R₀ O r).2 hx
    · rw [map_add, map_add]
      exact O.add_mem _ _ hx hy
  have hω_in_O (ω : Ω[O⁄ℚ]) : L_map ω ∈ O := by
    have hzero : KaehlerDifferential.map ℚ R₀ O O ω = 0 := Subsingleton.elim _ _
    obtain ⟨τ, rfl⟩ := (KaehlerDifferential.exact_mapBaseChange_map ℚ R₀ O ω).mp hzero
    exact hτ_in_O τ
  intro a ha
  have hD : δ a = L_map (KaehlerDifferential.D ℚ O (⟨a, ha⟩ : O)) := by
    rw [Derivation.liftKaehlerDifferential_comp_D]
    rfl
  rw [hD]
  exact hω_in_O _

/-! ### Step 5: Logarithmic Derivative of `u • ϖ ^ k` & Off/On-Boundary Switch -/

/-- Logarithmic derivative of `a * b ^ k` (`k ∈ ℤ`) for any derivation `δ`. -/
lemma derivation_mul_zpow_div {K : Type*} [Field K] [CharZero K]
    (δ : Derivation ℚ K K) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (k : ℤ) :
    δ (a * b ^ k) / (a * b ^ k) = δ a / a + (k : K) * (δ b / b) := by
  have hnat (n : ℕ) : δ (b ^ n) / b ^ n = (n : K) * (δ b / b) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hbn : b ^ n ≠ 0 := pow_ne_zero n hb
      rw [pow_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      calc
        (b ^ n * δ b + b * δ (b ^ n)) / (b ^ n * b)
          = (b ^ n * δ b) / (b ^ n * b) + (b * δ (b ^ n)) / (b ^ n * b) := add_div _ _ _
        _ = δ b / b + δ (b ^ n) / b ^ n := by
            rw [mul_div_mul_left _ _ hbn, mul_comm (b ^ n) b, mul_div_mul_left _ _ hb]
        _ = δ b / b + (n : K) * (δ b / b) := by rw [ih]
        _ = ((n + 1 : ℕ) : K) * (δ b / b) := by push_cast; ring
  have hzpow : δ (b ^ k) / b ^ k = (k : K) * (δ b / b) := by
    cases k with
    | ofNat n =>
      simpa using hnat n
    | negSucc n =>
      let m := n + 1
      have hbk_ne : b ^ Int.negSucc n ≠ 0 := zpow_ne_zero _ hb
      have hbm_ne : b ^ m ≠ 0 := pow_ne_zero m hb
      have hprod : b ^ Int.negSucc n * b ^ m = 1 := by
        rw [Int.negSucc_eq, show (n + 1 : ℤ) = (m : ℤ) from rfl, ← zpow_natCast b m,
          ← zpow_add₀ hb, neg_add_cancel, zpow_zero]
      have hleib : b ^ Int.negSucc n * δ (b ^ m) + b ^ m * δ (b ^ Int.negSucc n) = 0 := by
        have h1 := congrArg δ hprod
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, δ.map_one_eq_zero] at h1
        exact h1
      have hdiv : δ (b ^ Int.negSucc n) / b ^ Int.negSucc n = - (δ (b ^ m) / b ^ m) := by
        have h2 := congrArg (fun x ↦ x / (b ^ Int.negSucc n * b ^ m)) hleib
        rw [zero_div, add_div, mul_div_mul_left _ _ hbk_ne,
          mul_comm (b ^ Int.negSucc n) (b ^ m), mul_div_mul_left _ _ hbm_ne] at h2
        exact eq_neg_of_add_eq_zero_right h2
      rw [hdiv, hnat m]
      simp [m, Int.negSucc_eq]
      ring
  have hbk_ne : b ^ k ≠ 0 := zpow_ne_zero k hb
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_div,
    mul_div_mul_left _ _ ha, mul_comm a (b ^ k), mul_div_mul_left _ _ hbk_ne, hzpow, add_comm]

/-- Change-of-basis factorization for `P.logJacobian` relative to any basis `D` of
`Derivation ℚ P.K P.K`. -/
lemma logJacobian_eq_det_mul_changeOfBasis (P : Pair)
    (D : Module.Basis (Fin P.n) P.K (Derivation ℚ P.K P.K)) :
    ∃ c_det : P.K, c_det ≠ 0 ∧ ∀ v : Fin P.n → P.K,
      P.logJacobian v = (Matrix.of fun i l ↦ D l (v i) / v i).det * c_det := by
  let C_mat : Matrix (Fin P.n) (Fin P.n) P.K :=
    Matrix.of fun l j ↦ D.repr (P.der j) l
  let C_inv : Matrix (Fin P.n) (Fin P.n) P.K :=
    Matrix.of fun j l ↦ P.der.repr (D l) j
  have hmul_id : C_mat * C_inv = 1 := by
    ext l l'
    simp only [C_mat, C_inv, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    have hrepr : ∑ j : Fin P.n, P.der.repr (D l') j • P.der j = D l' :=
      P.der.sum_repr (D l')
    have happ := congrArg (fun δ ↦ D.repr δ l) hrepr
    rw [map_sum, D.repr_self, Finsupp.single_apply] at happ
    simpa [mul_comm, eq_comm] using happ
  have hdet_ne : C_mat.det ≠ 0 := by
    intro h0
    have h1 : (C_mat * C_inv).det = 1 := by rw [hmul_id, Matrix.det_one]
    rw [Matrix.det_mul, h0, zero_mul] at h1
    exact zero_ne_one h1
  have hsum_der (s : Finset (Fin P.n)) (g : Fin P.n → Derivation ℚ P.K P.K) (y : P.K) :
      (∑ l ∈ s, g l) y = ∑ l ∈ s, g l y := by
    classical
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  refine ⟨C_mat.det, hdet_ne, fun v ↦ ?_⟩
  unfold Pair.logJacobian
  rw [← Matrix.det_mul]
  congr 1
  ext i j
  simp only [C_mat, Matrix.mul_apply, Matrix.of_apply]
  have hder : P.der j = ∑ l : Fin P.n, D.repr (P.der j) l • D l :=
    (D.sum_repr (P.der j)).symm
  have heval : P.der j (v i) = ∑ l : Fin P.n, D.repr (P.der j) l * D l (v i) := by
    conv_lhs => rw [hder]
    rw [hsum_der]
    rfl
  rw [heval, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-- **Main Theorem:** Every logarithmic pluricanonical form on a `Pair` is divisorial
(`BombieriLangHeights.LogFormsAreDivisorial`). -/
theorem logFormsAreDivisorial : BombieriLangHeights.LogFormsAreDivisorial := by
  unfold BombieriLangHeights.LogFormsAreDivisorial IsDivisorialForm
  intro P m k f hf O b hO hb
  rcases Nat.eq_zero_or_pos P.n with hn0 | hn_pos
  · exact (not_isDivisorial_of_n_eq_zero P hn0 O hO).elim
  · obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
    obtain ⟨hQ, hO_ne_top, z0, hz0_mem, hz0_val⟩ := hO
    -- Transport `z0 : Fin (P.n - 1) → P.K` cleanly along `P.n - 1 = d`
    have hpred : P.n - 1 = d := by omega
    let e_fin : Fin d ≃ Fin (P.n - 1) := finCongr hpred.symm
    let z : Fin d → P.K := z0 ∘ e_fin
    have hz_mem (r : Fin d) : z r ∈ O := hz0_mem (e_fin r)
    have hz_val (Q : MvPolynomial (Fin d) ℚ) (hQ_ne : Q ≠ 0) :
        O.valuation (aeval z Q) = 1 := by
      let Q' : MvPolynomial (Fin (P.n - 1)) ℚ := MvPolynomial.rename e_fin Q
      have hQ'_ne : Q' ≠ 0 :=
        (MvPolynomial.renameEquiv ℚ e_fin).injective.ne hQ_ne
      have haeval : aeval z0 Q' = aeval z Q := by
        simpa [Q', z] using MvPolynomial.aeval_rename e_fin z0 Q
      rw [← haeval]
      exact hz0_val Q' hQ'_ne
    -- `O` is automatically a discrete valuation ring
    have hdvr : IsDiscreteValuationRing O :=
      isDiscreteValuationRing_of_isDivisorial P hd O z hO_ne_top hz_val
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
    have hϖ_ne : (ϖ : P.K) ≠ 0 := fun h ↦ hϖ.ne_zero (Subtype.ext h)
    have hϖ_max : ϖ ∈ maximalIdeal O :=
      notMem_maximalIdeal.not.mp (not_not.mpr hϖ.not_isUnit)
    have hϖ_lt : O.valuation (ϖ : P.K) < 1 := (O.valuation_lt_one_iff ϖ).mp hϖ_max
    -- Build the transcendence basis `u_on` (cast along `Fin (d + 1) ≃ Fin P.n`) and its dual `D`
    let e_n : Fin P.n ≃ Fin (d + 1) := finCongr hd
    let u_on_d : Fin (d + 1) → P.K := Fin.cons (ϖ : P.K) z
    let u_on : Fin P.n → P.K := u_on_d ∘ e_n
    have htb_d : IsTranscendenceBasis ℚ u_on_d :=
      (transcendenceBasis_and_finiteDimensional_over_adjoin P hd O z hz_val hϖ_ne hϖ_lt).1
    have htb : IsTranscendenceBasis ℚ u_on := by
      simpa [u_on] using htb_d.comp_equiv e_n
    classical
    let B_Ω : Module.Basis (Fin P.n) P.K Ω[P.K⁄ℚ] :=
      kaehlerBasisOfTranscendenceBasis u_on htb
    let D : Module.Basis (Fin P.n) P.K (Derivation ℚ P.K P.K) :=
      B_Ω.dualBasis.map (KaehlerDifferential.linearMapEquivDerivation ℚ P.K)
    have hD_dual (l i : Fin P.n) : D l (u_on i) = if i = l then 1 else 0 := by
      change (B_Ω.dualBasis l) (KaehlerDifferential.D ℚ P.K (u_on i)) = _
      rw [← kaehlerBasisOfTranscendenceBasis_apply u_on htb i]
      exact B_Ω.dualBasis_apply_self l i
    -- Every `D l` preserves `O`
    have hD_mem (l : Fin P.n) : ∀ a ∈ O, D l a ∈ O := by
      have hD_ϖ : D l (ϖ : P.K) ∈ O := by
        have h0 : (ϖ : P.K) = u_on (e_n.symm 0) := by
          simp [u_on, u_on_d]
        rw [h0, hD_dual]
        split_ifs
        · exact O.one_mem
        · exact O.zero_mem
      have hD_z (r : Fin d) : D l (z r) ∈ O := by
        have hr : z r = u_on (e_n.symm r.succ) := by
          simp [u_on, u_on_d]
        rw [hr, hD_dual]
        split_ifs
        · exact O.one_mem
        · exact O.zero_mem
      exact derivation_mem_of_uniformizer_and_residual P hd O z hz_val ϖ hϖ (D l) hD_ϖ hD_z
    obtain ⟨c_det, hc_det_ne, hlog_eq⟩ := logJacobian_eq_det_mul_changeOfBasis P D
    -- Unpack the local logarithmic expansion of `f` at the center prime of `O` on `P.chart b`
    let q := centerPrime P O b hQ hb
    obtain ⟨t, c, w, hc_reg, hw_off, hf_eq⟩ := hf b q
    have hc_mem (a : Fin t) : c a ∈ O := regularAt_mem_of_center P O b hQ hb (hc_reg a)
    -- Branch on whether `O` is off the boundary or on the boundary in chart `b`
    by_cases hoff : ∃ j, O.valuation (aeval (fun i ↦ P.x i / P.x b) (P.g j)) = 1
    · -- Case A (Off-boundary): `u_off = Fin.cons (1 + ϖ) z ∘ e_n`
      let u_off_d : Fin (d + 1) → P.K := Fin.cons (1 + (ϖ : P.K)) z
      let u_off : Fin P.n → P.K := u_off_d ∘ e_n
      have hv_1add : O.valuation (1 + (ϖ : P.K)) = 1 := by
        have hlt1 : O.valuation (ϖ : P.K) < O.valuation (1 : P.K) := by simpa using hϖ_lt
        rw [O.valuation.map_add_eq_of_lt_left hlt1, map_one]
      have hu_off_val (i : Fin P.n) : O.valuation (u_off i) = 1 := by
        dsimp only [u_off, Function.comp_apply]
        refine Fin.cases hv_1add (fun r ↦ ?_) (e_n i)
        exact (coord_mem_residualField_and_val O z hz_val r).2
      have hu_off_ne (i : Fin P.n) : u_off i ≠ 0 :=
        (Valuation.ne_zero_iff O.valuation).mp (by rw [hu_off_val i]; exact one_ne_zero)
      have hu_off_mem (i : Fin P.n) : u_off i ∈ O :=
        (O.valuation_le_one_iff _).mp (hu_off_val i).le
      have hD_uoff (l i : Fin P.n) : D l (u_off i) = if i = l then 1 else 0 := by
        dsimp only [u_off, Function.comp_apply]
        generalize hk : e_n i = idx
        have hi_eq : i = e_n.symm idx := by rw [← hk, Equiv.symm_apply_apply]
        subst hi_eq
        refine Fin.cases ?_ (fun r ↦ ?_) idx
        · change D l (1 + (ϖ : P.K)) = _
          rw [map_add, (D l).map_one_eq_zero, zero_add]
          have h0 : (ϖ : P.K) = u_on (e_n.symm 0) := by simp [u_on, u_on_d]
          rw [h0, hD_dual]
        · change D l (z r) = _
          have hr : z r = u_on (e_n.symm r.succ) := by simp [u_on, u_on_d]
          rw [hr, hD_dual]
      have hmat_off : (Matrix.of fun i l ↦ D l (u_off i) / u_off i) =
          Matrix.diagonal (fun i ↦ (u_off i)⁻¹) := by
        ext i l
        rw [Matrix.of_apply, hD_uoff, Matrix.diagonal_apply]
        split_ifs <;> simp
      have hdet_off : (Matrix.of fun i l ↦ D l (u_off i) / u_off i).det =
          ∏ i : Fin P.n, (u_off i)⁻¹ := by
        rw [hmat_off, Matrix.det_diagonal]
      have hdet_off_ne : (Matrix.of fun i l ↦ D l (u_off i) / u_off i).det ≠ 0 := by
        rw [hdet_off]
        exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ inv_ne_zero (hu_off_ne i)
      have hlog_off_ne : P.logJacobian u_off ≠ 0 := by
        rw [hlog_eq u_off]
        exact mul_ne_zero hdet_off_ne hc_det_ne
      obtain ⟨j₀, hj₀⟩ := hoff
      have hpinv_off : (∏ i : Fin P.n, (u_off i)⁻¹) = (∏ i : Fin P.n, u_off i)⁻¹ := by simp
      have hratio_off (a : Fin t) (e : Fin m) :
          P.logJacobian (w a e) / P.logJacobian u_off ∈ O := by
        rw [hlog_eq (w a e), hlog_eq u_off, mul_div_mul_right _ _ hc_det_ne, hdet_off,
          hpinv_off, div_inv_eq_mul]
        refine O.mul_mem _ _ ?_ (O.toSubring.prod_mem fun i _ ↦ hu_off_mem i)
        -- Every entry `D l (w a e i) / w a e i` lies in `O`
        have hentry (i l : Fin P.n) : D l (w a e i) / w a e i ∈ O := by
          have hval_w : O.valuation (w a e i) = 1 :=
            unitOff_valuation_eq_one_of_offBoundary P O b hQ hb hj₀ (hw_off a e i)
          have hw_mem : w a e i ∈ O := (O.valuation_le_one_iff _).mp hval_w.le
          have hw_inv_mem : (w a e i)⁻¹ ∈ O := by
            rw [← O.valuation_le_one_iff, map_inv₀, hval_w, inv_one]
          rw [div_eq_mul_inv]
          exact O.mul_mem _ _ (hD_mem l _ hw_mem) hw_inv_mem
        let M_O : Matrix (Fin P.n) (Fin P.n) O :=
          Matrix.of fun i l ↦ ⟨D l (w a e i) / w a e i, hentry i l⟩
        have hmap_MO : (Matrix.of fun i l ↦ D l (w a e i) / w a e i) =
            M_O.map O.toSubring.subtype := by
          ext i l; rfl
        have hdet_coe : (Matrix.of fun i l ↦ D l (w a e i) / w a e i).det = (M_O.det : P.K) := by
          rw [hmap_MO]
          exact (O.toSubring.subtype.map_det M_O).symm
        rw [hdet_coe]
        exact M_O.det.2
      refine ⟨u_off, hlog_off_ne, ?_, fun _ ↦ hu_off_val⟩
      rw [← div_div, hf_eq, div_eq_mul_inv, Finset.sum_mul]
      refine O.toSubring.sum_mem fun a _ ↦ ?_
      have hpow_m : P.logJacobian u_off ^ m = ∏ _e : Fin m, P.logJacobian u_off := by simp
      rw [← div_eq_mul_inv, mul_div_assoc, hpow_m, ← Finset.prod_div_distrib]
      exact O.mul_mem _ _ (hc_mem a) (O.toSubring.prod_mem fun e _ ↦ hratio_off a e)
    · -- Case B (On-boundary): `u_on = Fin.cons ϖ z ∘ e_n`
      have hu_on_ne (i : Fin P.n) : u_on i ≠ 0 := by
        dsimp only [u_on, Function.comp_apply]
        refine Fin.cases hϖ_ne (fun r ↦ ?_) (e_n i)
        simp only [u_on_d, Fin.cons_succ]
        have hv := (coord_mem_residualField_and_val O z hz_val r).2
        exact (Valuation.ne_zero_iff O.valuation).mp (by rw [hv]; exact one_ne_zero)
      have hmat_on : (Matrix.of fun i l ↦ D l (u_on i) / u_on i) =
          Matrix.diagonal (fun i ↦ (u_on i)⁻¹) := by
        ext i l
        rw [Matrix.of_apply, hD_dual, Matrix.diagonal_apply]
        split_ifs <;> simp
      have hdet_on : (Matrix.of fun i l ↦ D l (u_on i) / u_on i).det =
          ∏ i : Fin P.n, (u_on i)⁻¹ := by
        rw [hmat_on, Matrix.det_diagonal]
      have hdet_on_ne : (Matrix.of fun i l ↦ D l (u_on i) / u_on i).det ≠ 0 := by
        rw [hdet_on]
        exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ inv_ne_zero (hu_on_ne i)
      have hlog_on_ne : P.logJacobian u_on ≠ 0 := by
        rw [hlog_eq u_on]
        exact mul_ne_zero hdet_on_ne hc_det_ne
      have hprod_uon : ∏ i : Fin P.n, u_on i = (ϖ : P.K) * ∏ r : Fin d, z r := by
        rw [← Equiv.prod_comp e_n.symm]
        have hcomp : ∀ idx : Fin (d + 1), u_on (e_n.symm idx) = u_on_d idx :=
          fun idx ↦ by simp [u_on]
        simp_rw [hcomp]
        exact Fin.prod_univ_succ u_on_d
      have hpinv_on : (∏ i : Fin P.n, (u_on i)⁻¹) = (∏ i : Fin P.n, u_on i)⁻¹ := by simp
      have hratio_on (a : Fin t) (e : Fin m) :
          P.logJacobian (w a e) / P.logJacobian u_on ∈ O := by
        rw [hlog_eq (w a e), hlog_eq u_on, mul_div_mul_right _ _ hc_det_ne, hdet_on,
          hpinv_on, div_inv_eq_mul, hprod_uon, ← mul_assoc]
        refine O.mul_mem _ _ ?_ (O.toSubring.prod_mem fun r _ ↦ hz_mem r)
        -- Multiply column `e_n.symm 0` by `ϖ` via right multiplication by a diagonal matrix
        let l₀ : Fin P.n := e_n.symm 0
        let diag_ϖ : Fin P.n → P.K := fun l ↦ if l = l₀ then (ϖ : P.K) else 1
        have hprod_diag : ∏ l : Fin P.n, diag_ϖ l = (ϖ : P.K) := by
          rw [Finset.prod_eq_single l₀]
          · simp [diag_ϖ]
          · intro l _ hl; simp [diag_ϖ, hl]
          · intro hmem; exact (hmem (Finset.mem_univ l₀)).elim
        let A_w : Matrix (Fin P.n) (Fin P.n) P.K :=
          Matrix.of fun i l ↦ D l (w a e i) / w a e i
        let M_w : Matrix (Fin P.n) (Fin P.n) P.K := A_w * Matrix.diagonal diag_ϖ
        have hdet_Mw : M_w.det = A_w.det * (ϖ : P.K) := by
          rw [Matrix.det_mul, Matrix.det_diagonal, hprod_diag]
        change A_w.det * (ϖ : P.K) ∈ O
        rw [← hdet_Mw]
        have hentry_Mw (i l : Fin P.n) : M_w i l ∈ O := by
          have hw_ne : w a e i ≠ 0 := (hw_off a e i).1
          obtain ⟨k_i, v_i, hv_eq⟩ :=
            IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hϖ hw_ne
          have hv_K_eq : w a e i = ((v_i : O) : P.K) * (ϖ : P.K) ^ k_i := by
            simpa [Units.smul_def, Algebra.smul_def] using hv_eq
          have hv_val : O.valuation ((v_i : O) : P.K) = 1 :=
            (O.valuation_eq_one_iff (v_i : O)).mp v_i.isUnit
          have hv_ne : ((v_i : O) : P.K) ≠ 0 :=
            (Valuation.ne_zero_iff O.valuation).mp (by rw [hv_val]; exact one_ne_zero)
          have hv_inv_O : ((v_i : O) : P.K)⁻¹ ∈ O := by
            rw [← O.valuation_le_one_iff, map_inv₀, hv_val, inv_one]
          have hM_apply : M_w i l = (D l (w a e i) / w a e i) * diag_ϖ l :=
            Matrix.mul_diagonal diag_ϖ A_w i l
          rw [hM_apply, hv_K_eq, derivation_mul_zpow_div (D l) hv_ne hϖ_ne k_i]
          have hDv_div_O : D l ((v_i : O) : P.K) / ((v_i : O) : P.K) ∈ O := by
            rw [div_eq_mul_inv]
            exact O.mul_mem _ _ (hD_mem l _ (v_i : O).2) hv_inv_O
          have hϖ_uon : (ϖ : P.K) = u_on l₀ := by simp [u_on, u_on_d, l₀]
          by_cases hl0 : l = l₀
          · subst hl0
            have hDl0 : D l₀ (ϖ : P.K) = 1 := by
              rw [hϖ_uon, hD_dual]
              simp only [↓reduceIte]
            have hdiag0 : diag_ϖ l₀ = (ϖ : P.K) := by simp only [diag_ϖ, ↓reduceIte]
            rw [hDl0, hdiag0, add_mul, mul_assoc, div_mul_cancel₀ _ hϖ_ne, mul_one]
            have hk_O : (k_i : P.K) ∈ O := by simp
            exact O.add_mem _ _ (O.mul_mem _ _ hDv_div_O ϖ.2) hk_O
          · have hDln : D l (ϖ : P.K) = 0 := by
              rw [hϖ_uon, hD_dual]
              simp only [Ne.symm hl0, ↓reduceIte]
            have hdiagn : diag_ϖ l = 1 := by simp only [diag_ϖ, hl0, ↓reduceIte]
            rw [hDln, hdiagn, zero_div, mul_zero, add_zero, mul_one]
            exact hDv_div_O
        let M_O : Matrix (Fin P.n) (Fin P.n) O :=
          Matrix.of fun i l ↦ ⟨M_w i l, hentry_Mw i l⟩
        have hmap_MO : M_w = M_O.map O.toSubring.subtype := by
          ext i l; rfl
        have hdet_coe : M_w.det = (M_O.det : P.K) := by
          rw [hmap_MO]
          exact (O.toSubring.subtype.map_det M_O).symm
        rw [hdet_coe]
        exact M_O.det.2
      refine ⟨u_on, hlog_on_ne, ?_, fun h ↦ (hoff h).elim⟩
      rw [← div_div, hf_eq, div_eq_mul_inv, Finset.sum_mul]
      refine O.toSubring.sum_mem fun a _ ↦ ?_
      have hpow_m : P.logJacobian u_on ^ m = ∏ _e : Fin m, P.logJacobian u_on := by simp
      rw [← div_eq_mul_inv, mul_div_assoc, hpow_m, ← Finset.prod_div_distrib]
      exact O.mul_mem _ _ (hc_mem a) (O.toSubring.prod_mem fun e _ ↦ hratio_on a e)

end ArithmeticJets.LogFormsDivisorial
