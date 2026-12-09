/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ArithmeticJets
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Data.Set.Card
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Valuation.Basic

/-!
# Effective Mordell Sharp Specifications and Northcott Qualitative Finiteness Deductions

This module preserves the exact specification definitions of `EffectiveMordellSharp`
(`Smooth`, `SuperellipticCondition`, `HasLargeHeight`, `CurveHeights.Superelliptic`,
`CurveHeights.SmoothPlane`, `IntegralPoints.Type'`, `AllDegrees.Mordell`, `AllDegrees.Siegel`,
`Special`, `AllDegrees`, and `Statement`, leaving the open effective Diophantine height bounds
themselves open) and proves Northcott qualitative finiteness deductions from all four clauses of
`EffectiveMordellSharp.Statement`:

1. **`AllDegrees.Mordell` to Qualitative Faltings Plane-Curve Finiteness
   (`finite_plane_points_of_allDegrees_mordell`):**
   For every number field `K`, algebraic-closure embedding `i : K →+* AlgebraicNumbers`, and plane
   curve `G : MvPolynomial (Fin 2) K` satisfying `HasLargeHeight (MvPolynomial.map i G)`, deduces
   `{P : Fin 2 → K | MvPolynomial.eval P G = 0}.Finite` via
   `NumberField.finite_setOfPred_logHeight₁_le`.
2. **`AllDegrees.Siegel` to Qualitative Siegel `S`-Integral Finiteness
   (`finite_siegel_integral_points_of_allDegrees_siegel`):**
   For every hyperbolic affine plane curve `Type' (MvPolynomial.map i G) g n` with `2 < 2 * g + n`
   and finite set of primes `S`, deduces
   `{P : Fin 2 → K | MvPolynomial.eval P G = 0 ∧ ∀ v ∉ S, ∀ j, v.valuation K (P j) ≤ 1}.Finite`.
3. **`CurveHeights.Superelliptic` to Superelliptic Rational-Point Finiteness
   (`finite_superelliptic_points_of_superelliptic`):**
   For every superelliptic curve `s ^ N = f.eval t` (`SuperellipticCondition N m`, `Squarefree f`,
   `f.natDegree = m`) over a number field `F`, combines Northcott finiteness on `t` with the `≤ N`
   root bound of `X ^ N - Polynomial.C (f.eval t) ≠ 0` (`2 ≤ N`) to deduce
   `{p : F × F | p.1 ^ N = f.eval p.2}.Finite`.
4. **`CurveHeights.SmoothPlane` to Projective Plane-Curve Rational-Point Finiteness
   (`existsUnique_smul_normalizedProjRep`, `finite_smoothPlane_proj_points_of_smoothPlane`,
   `effectiveMordellSharp_imp_qualitative_finiteness`):**
   Establishes a canonical bijection between projective classes `[Q₀ : Q₁ : Q₂] ∈ ℙ²(F)` on a
   homogeneous curve `G = 0` and first-nonzero-coordinate normalized tuples `IsNormalizedProjRep P`
   (`∃ i, P i = 1 ∧ ∀ k < i, P k = 0`), and deduces finiteness of normalized projective `F`-points
   on every smooth homogeneous plane curve of degree `4 ≤ N`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

/-! ## Part 1: Verbatim Specification Definitions from `EffectiveMordellSharp` -/

noncomputable section

namespace EffectiveMordellSharp

namespace AbcStatement

open NumberField Height IsDedekindDomain Real Module

variable {F : Type} [Field F] [NumberField F]

noncomputable def absoluteLogHeight (x : F) : ℝ := logHeight₁ x / finrank ℚ F

end AbcStatement

namespace Arithmetic.D

open NumberField Polynomial

variable {F : Type} [Field F]

def Smooth (N : ℕ) (G : MvPolynomial (Fin 3) F) : Prop :=
  G.IsHomogeneous N ∧ ∀ P : Fin 3 → AlgebraicClosure F, P ≠ 0 →
    ∃ i, MvPolynomial.eval P
      (MvPolynomial.pderiv i (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) G)) ≠ 0

def SuperellipticCondition (N m : ℕ) : Prop :=
  2 ≤ N ∧ ∃ a : ℕ, 3 ≤ a * (N - 1) ∧ (m = a * N ∨ m + 1 = a * N)

end Arithmetic.D

namespace Arithmetic.D

open NumberField Polynomial

variable {F : Type} [Field F] [NumberField F]

def hP {σ : Type} (P : MvPolynomial σ F) : ℝ :=
  ∑ m ∈ P.support, AbcStatement.absoluteLogHeight (P.coeff m)

def hU (f : F[X]) : ℝ :=
  ∑ i ∈ f.support, AbcStatement.absoluteLogHeight (f.coeff i)

end Arithmetic.D

namespace Arithmetic.PlaneModel

open NumberField MvPolynomial IntermediateField Module
open scoped WithZero

abbrev AlgebraicNumbers := AlgebraicClosure ℚ

end Arithmetic.PlaneModel

namespace Arithmetic.PlaneModel

open NumberField MvPolynomial IntermediateField Module
open scoped WithZero

variable (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers Ω]

def Place :=
  {v : Valuation Ω ℤᵐ⁰ // Function.Surjective v ∧
    ∀ a : AlgebraicNumbers, a ≠ 0 → v (algebraMap AlgebraicNumbers Ω a) = 1}

def Genus (g : ℕ) : Prop :=
  ∃ N : ℤ, ∀ D : Place Ω →₀ ℤ, N ≤ D.degree →
    (finrank AlgebraicNumbers
      (Submodule.span AlgebraicNumbers
        {f : Ω | ∀ v, v.1 f ≤ WithZero.exp (D v)}) : ℤ) + g = D.degree + 1

end Arithmetic.PlaneModel

namespace Arithmetic.PlaneModel

open NumberField MvPolynomial IntermediateField Module
open scoped WithZero

def HasLargeHeight (G : MvPolynomial (Fin 2) AlgebraicNumbers) : Prop :=
  Irreducible G ∧
    ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra AlgebraicNumbers Ω) (x y : Ω) (g : ℕ),
      Transcendental AlgebraicNumbers x ∧ AlgebraicNumbers⟮x, y⟯ = ⊤ ∧
        aeval ![x, y] G = 0 ∧ 2 ≤ g ∧ Genus Ω g

end Arithmetic.PlaneModel

namespace Arithmetic.CurveHeights

open NumberField Polynomial D

def Superelliptic : Prop :=
  ∀ N m d : ℕ, SuperellipticCondition N m →
    ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
      ∀ f : F[X], Squarefree f → f.natDegree = m → ∀ s t : F, s ^ N = f.eval t →
        AbcStatement.absoluteLogHeight t ≤
          (15 * (m + 1) * d : ℝ) ^ (2 * 10 ^ 8 * d) *
            (1 + hU f + Real.log |(discr F : ℝ)|) +
          (15 * (m + 1) * d : ℝ) ^ (4 * 10 ^ 15 * d)

def SmoothPlane : Prop :=
  ∀ N d : ℕ, 4 ≤ N →
    ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
      ∀ G : MvPolynomial (Fin 3) F, Smooth N G →
        ∀ P : Fin 3 → F, MvPolynomial.eval P G = 0 → ∀ i j, P i ≠ 0 →
          AbcStatement.absoluteLogHeight (P j / P i) ≤
            (15 * N * d : ℝ) ^ (2 * 10 ^ 8 * d) *
              (1 + hP G + Real.log |(discr F : ℝ)|) +
            (15 * N * d : ℝ) ^ (4 * 10 ^ 15 * d)

end Arithmetic.CurveHeights

namespace Arithmetic.IntegralPoints

open NumberField MvPolynomial IntermediateField Module PlaneModel IsDedekindDomain

def Type' (G : MvPolynomial (Fin 2) AlgebraicNumbers) (g n : ℕ) : Prop :=
  Irreducible G ∧
    ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra AlgebraicNumbers Ω) (x y : Ω),
      Transcendental AlgebraicNumbers x ∧ AlgebraicNumbers⟮x, y⟯ = ⊤ ∧
        aeval ![x, y] G = 0 ∧ Genus Ω g ∧
        {v : Place Ω | 1 < v.1 x ∨ 1 < v.1 y}.encard = n

end Arithmetic.IntegralPoints

namespace Arithmetic.IntegralPoints.AllDegrees

open NumberField MvPolynomial Module PlaneModel IsDedekindDomain

def fieldTerm (K : Type) [Field K] [NumberField K] : ℝ :=
  Real.log |(discr K : ℝ)| / finrank ℚ K + (1 + Real.log (finrank ℚ K)) ^ 2 ^ 55

def Mordell : Prop :=
  ∀ (δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* AlgebraicNumbers)
    (G : MvPolynomial (Fin 2) K) (H : ℝ),
    G.totalDegree ≤ δ → HasLargeHeight (map i G) →
      (∀ m, AbcStatement.absoluteLogHeight (G.coeff m) ≤ H) →
      ∀ P : Fin 2 → K, eval P G = 0 → ∀ j,
        AbcStatement.absoluteLogHeight (P j) ≤ (δ : ℝ) ^ 2 ^ 420 * (H + fieldTerm K)

def Siegel : Prop :=
  ∀ (δ g n : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* AlgebraicNumbers)
    (G : MvPolynomial (Fin 2) K) (H : ℝ) (S : Finset (HeightOneSpectrum (𝓞 K))),
    G.totalDegree ≤ δ → Type' (map i G) g n → 2 < 2 * g + n →
      (∀ m, AbcStatement.absoluteLogHeight (G.coeff m) ≤ H) →
      ∀ P : Fin 2 → K, eval P G = 0 → (∀ v ∉ S, ∀ j, v.valuation K (P j) ≤ 1) → ∀ j,
        AbcStatement.absoluteLogHeight (P j) ≤
          (δ : ℝ) ^ 2 ^ 420 *
            (H + (∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ K + fieldTerm K)

end Arithmetic.IntegralPoints.AllDegrees

def Special : Prop :=
  Arithmetic.CurveHeights.SmoothPlane ∧ Arithmetic.CurveHeights.Superelliptic

def AllDegrees : Prop :=
  Arithmetic.IntegralPoints.AllDegrees.Mordell ∧ Arithmetic.IntegralPoints.AllDegrees.Siegel

def Statement : Prop :=
  Special ∧ AllDegrees

end EffectiveMordellSharp

end

/-! ## Part 2: Northcott Qualitative Finiteness Deductions from `EffectiveMordellSharp` -/

namespace ArithmeticJets.EffectiveMordellSharpDeductions

open NumberField Height Module IsDedekindDomain
open EffectiveMordellSharp
open EffectiveMordellSharp.AbcStatement
open EffectiveMordellSharp.Arithmetic.D
open EffectiveMordellSharp.Arithmetic.PlaneModel
open EffectiveMordellSharp.Arithmetic.CurveHeights
open EffectiveMordellSharp.Arithmetic.IntegralPoints

/-- **Northcott Property for `absoluteLogHeight`:**
On every number field `F`, any sublevel `{x : F | absoluteLogHeight x ≤ B}` is finite. -/
theorem finite_of_absoluteLogHeight_le (F : Type) [Field F] [NumberField F] (B : ℝ) :
    {x : F | absoluteLogHeight x ≤ B}.Finite := by
  have hpos : (0 : ℝ) < (finrank ℚ F : ℝ) := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  refine (NumberField.finite_setOfPred_logHeight₁_le (K := F) (B * (finrank ℚ F : ℝ))).subset ?_
  intro x hx
  show logHeight₁ x ≤ B * (finrank ℚ F : ℝ)
  exact (div_le_iff₀ hpos).mp hx

/-- Every multivariate polynomial `G : MvPolynomial σ K` over a number field admits a uniform real
bound `H` dominating `absoluteLogHeight (G.coeff m)` for all exponent tuples `m`. -/
lemma exists_uniform_coeff_height_bound {σ : Type} {K : Type} [Field K] [NumberField K]
    (G : MvPolynomial σ K) :
    ∃ H : ℝ, ∀ m, absoluteLogHeight (G.coeff m) ≤ H := by
  classical
  let vals : Finset ℝ :=
    insert (absoluteLogHeight (0 : K)) (G.support.image fun m => absoluteLogHeight (G.coeff m))
  refine ⟨vals.max' (Finset.insert_nonempty _ _), fun m => ?_⟩
  by_cases hm : m ∈ G.support
  · exact Finset.le_max' vals _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hm))
  · have hzero : G.coeff m = 0 := MvPolynomial.notMem_support_iff.mp hm
    rw [hzero]
    exact Finset.le_max' vals _ (Finset.mem_insert_self _ _)

/-- **Deduction 1 (`AllDegrees.Mordell` → Qualitative Faltings Finiteness):**
`AllDegrees.Mordell` implies that every plane curve `G : MvPolynomial (Fin 2) K` over a number
field `K` satisfying `HasLargeHeight (MvPolynomial.map i G)` has only finitely many `K`-rational
points. -/
theorem finite_plane_points_of_allDegrees_mordell
    (hMordell : AllDegrees.Mordell) (K : Type) [Field K] [NumberField K]
    (i : K →+* AlgebraicNumbers) (G : MvPolynomial (Fin 2) K)
    (hG : HasLargeHeight (MvPolynomial.map i G)) :
    {P : Fin 2 → K | MvPolynomial.eval P G = 0}.Finite := by
  obtain ⟨H, hH⟩ := exists_uniform_coeff_height_bound G
  let B : ℝ := (G.totalDegree : ℝ) ^ 2 ^ 420 * (H + AllDegrees.fieldTerm K)
  have hBox : (Set.pi Set.univ fun _ : Fin 2 => {x : K | absoluteLogHeight x ≤ B}).Finite :=
    Set.Finite.pi fun _ => finite_of_absoluteLogHeight_le K B
  refine hBox.subset ?_
  intro P hP j _
  exact hMordell G.totalDegree K i G H (le_refl _) hG hH P hP j

/-- **Deduction 2 (`AllDegrees.Siegel` → Qualitative Siegel `S`-Integral Finiteness):**
`AllDegrees.Siegel` implies that every hyperbolic affine plane curve `Type' (map i G) g n`
(`2 < 2 * g + n`) over a number field `K` has only finitely many `S`-integral points for any
finite set of finite places `S`. -/
theorem finite_siegel_integral_points_of_allDegrees_siegel
    (hSiegel : AllDegrees.Siegel) (g n : ℕ) (K : Type) [Field K] [NumberField K]
    (i : K →+* AlgebraicNumbers) (G : MvPolynomial (Fin 2) K)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hType : Type' (MvPolynomial.map i G) g n) (hHyp : 2 < 2 * g + n) :
    {P : Fin 2 → K | MvPolynomial.eval P G = 0 ∧
      ∀ v ∉ S, ∀ j, v.valuation K (P j) ≤ 1}.Finite := by
  obtain ⟨H, hH⟩ := exists_uniform_coeff_height_bound G
  let B : ℝ :=
    (G.totalDegree : ℝ) ^ 2 ^ 420 *
      (H + (∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ K + AllDegrees.fieldTerm K)
  have hBox : (Set.pi Set.univ fun _ : Fin 2 => {x : K | absoluteLogHeight x ≤ B}).Finite :=
    Set.Finite.pi fun _ => finite_of_absoluteLogHeight_le K B
  refine hBox.subset ?_
  rintro P ⟨hPG, hPint⟩ j _
  exact hSiegel G.totalDegree g n K i G H S (le_refl _) hType hHyp hH P hPG hPint j

/-- For `N ≠ 0` and any `c : F` in a field `F`, the polynomial `X ^ N - C c` is nonzero, so the
fiber `{s : F | s ^ N = c}` is finite. -/
lemma finite_nth_roots_fiber {F : Type} [Field F] {N : ℕ} (hN : N ≠ 0) (c : F) :
    {s : F | s ^ N = c}.Finite := by
  classical
  let P : Polynomial F := Polynomial.X ^ N - Polynomial.C c
  have hP_ne : P ≠ 0 := by
    intro h0
    have hcoeff : P.coeff N = 0 := by rw [h0, Polynomial.coeff_zero]
    have hcoeff1 : P.coeff N = 1 := by
      simp [P, Polynomial.coeff_X_pow, Polynomial.coeff_C, hN]
    exact one_ne_zero (hcoeff1.symm.trans hcoeff)
  refine (P.roots.toFinset.finite_toSet).subset ?_
  intro s hs
  have hs_eq : s ^ N = c := hs
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot]
  simp [P, hs_eq]

/-- **Deduction 3 (`CurveHeights.Superelliptic` → Superelliptic Rational-Point Finiteness):**
`CurveHeights.Superelliptic` implies that every superelliptic curve `s ^ N = f.eval t` satisfying
`SuperellipticCondition N m`, `Squarefree f`, and `f.natDegree = m` over a number field `F` has
only finitely many `F`-rational points `(s, t) ∈ F × F`. -/
theorem finite_superelliptic_points_of_superelliptic
    (hSuper : Superelliptic) (N m : ℕ) (hCond : SuperellipticCondition N m)
    (F : Type) [Field F] [NumberField F] (f : Polynomial F)
    (hSq : Squarefree f) (hDeg : f.natDegree = m) :
    {p : F × F | p.1 ^ N = f.eval p.2}.Finite := by
  have hN_ne : N ≠ 0 := by
    have h2 : 2 ≤ N := hCond.1
    omega
  let d : ℕ := finrank ℚ F
  let B : ℝ :=
    (15 * (m + 1) * d : ℝ) ^ (2 * 10 ^ 8 * d) * (1 + hU f + Real.log |(discr F : ℝ)|) +
      (15 * (m + 1) * d : ℝ) ^ (4 * 10 ^ 15 * d)
  let Tset : Set F := {t : F | absoluteLogHeight t ≤ B}
  have hT_fin : Tset.Finite := finite_of_absoluteLogHeight_le F B
  have hCover :
      (⋃ t ∈ Tset, ({s : F | s ^ N = f.eval t} ×ˢ ({t} : Set F))).Finite :=
    hT_fin.biUnion fun t _ht =>
      (finite_nth_roots_fiber hN_ne (f.eval t)).prod (Set.finite_singleton t)
  refine hCover.subset ?_
  rintro ⟨s, t⟩ (hst : s ^ N = f.eval t)
  have htB : t ∈ Tset := hSuper N m d hCond F rfl f hSq hDeg s t hst
  exact Set.mem_biUnion htB ⟨hst, rfl⟩

/-- Canonical projective normalization predicate on `Fin 3 → F`: the first nonzero homogeneous
coordinate equals `1`. Every projective class `[Q₀ : Q₁ : Q₂] ∈ ℙ²(F)` has a unique representative
satisfying `IsNormalizedProjRep`. -/
def IsNormalizedProjRep {F : Type} [Field F] (P : Fin 3 → F) : Prop :=
  ∃ i : Fin 3, P i = 1 ∧ ∀ k < i, P k = 0

/-- Every tuple satisfying `IsNormalizedProjRep` is nonzero. -/
lemma isNormalizedProjRep_ne_zero {F : Type} [Field F] {P : Fin 3 → F}
    (hP : IsNormalizedProjRep P) : P ≠ 0 := by
  obtain ⟨i, hi, _⟩ := hP
  intro h0
  have : P i = 0 := congrFun h0 i
  exact one_ne_zero (hi.symm.trans this)

/-- Every nonzero tuple `Q : Fin 3 → F` admits a unique unit scalar `u : Fˣ` whose rescale
`(u : F) • Q` satisfies `IsNormalizedProjRep`, preserving homogeneous polynomial vanishing
`MvPolynomial.eval ((u : F) • Q) G = 0 ↔ MvPolynomial.eval Q G = 0`. -/
theorem existsUnique_smul_normalizedProjRep {F : Type} [Field F] {N : ℕ}
    {G : MvPolynomial (Fin 3) F} (hHom : G.IsHomogeneous N) {Q : Fin 3 → F} (hQ : Q ≠ 0) :
    ∃! u : Fˣ, IsNormalizedProjRep ((u : F) • Q) ∧
      (MvPolynomial.eval ((u : F) • Q) G = 0 ↔ MvPolynomial.eval Q G = 0) := by
  classical
  have hex : ∃ i : Fin 3, Q i ≠ 0 := by
    by_contra! hall
    exact hQ (funext hall)
  let S : Finset (Fin 3) := Finset.univ.filter fun i => Q i ≠ 0
  have hS_ne : S.Nonempty := by
    obtain ⟨i, hi⟩ := hex
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let i₀ : Fin 3 := S.min' hS_ne
  have hi₀_mem : i₀ ∈ S := Finset.min'_mem S hS_ne
  have hQi₀ : Q i₀ ≠ 0 := (Finset.mem_filter.mp hi₀_mem).2
  have hlt_zero : ∀ k < i₀, Q k = 0 := by
    intro k hk
    by_contra hk_ne
    have hk_mem : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk_ne⟩
    exact not_le_of_gt hk (Finset.min'_le S k hk_mem)
  have heval_iff : ∀ u : Fˣ,
      MvPolynomial.eval ((u : F) • Q) G = 0 ↔ MvPolynomial.eval Q G = 0 := by
    intro u
    rw [hHom.eval_smul, mul_eq_zero]
    have hu_pow : (u : F) ^ N ≠ 0 := pow_ne_zero N u.ne_zero
    exact ⟨fun h => h.resolve_left hu_pow, fun h => Or.inr h⟩
  let u₀ : Fˣ := (Units.mk0 (Q i₀) hQi₀)⁻¹
  refine ⟨u₀, ⟨⟨i₀, ?_, ?_⟩, heval_iff u₀⟩, ?_⟩
  · show (Q i₀)⁻¹ * Q i₀ = 1
    exact inv_mul_cancel₀ hQi₀
  · intro k hk
    show (Q i₀)⁻¹ * Q k = 0
    rw [hlt_zero k hk, mul_zero]
  · rintro u ⟨⟨i, hi1, hlow⟩, _⟩
    have hi_eq : i = i₀ := by
      rcases lt_trichotomy i i₀ with hlt | rfl | hgt
      · have h0 : ((u : F) • Q) i = 0 := by
          show (u : F) * Q i = 0
          rw [hlt_zero i hlt, mul_zero]
        exact (one_ne_zero (hi1.symm.trans h0)).elim
      · rfl
      · have h0 : ((u : F) • Q) i₀ = 0 := hlow i₀ hgt
        have huQ : (u : F) * Q i₀ = 0 := h0
        exact ((mul_ne_zero u.ne_zero hQi₀) huQ).elim
    subst hi_eq
    ext
    have huQ1 : (u : F) * Q i₀ = 1 := hi1
    calc
      (u : F) = ((u : F) * Q i₀) * (Q i₀)⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ hQi₀, mul_one]
      _ = 1 * (Q i₀)⁻¹ := by rw [huQ1]
      _ = (u₀ : F) := by simp [u₀]

/-- **Deduction 4 (`CurveHeights.SmoothPlane` → Projective Plane-Curve Rational-Point Finiteness):**
`CurveHeights.SmoothPlane` implies that every smooth homogeneous plane curve
`G : MvPolynomial (Fin 3) F` of degree `4 ≤ N` over a number field `F` has only finitely many
normalized projective `F`-rational points `[P₀ : P₁ : P₂] ∈ ℙ²(F)`. -/
theorem finite_smoothPlane_proj_points_of_smoothPlane
    (hSmooth : SmoothPlane) (N : ℕ) (hN : 4 ≤ N) (F : Type) [Field F] [NumberField F]
    (G : MvPolynomial (Fin 3) F) (hG : Smooth N G) :
    {P : Fin 3 → F | MvPolynomial.eval P G = 0 ∧ IsNormalizedProjRep P}.Finite := by
  let d : ℕ := finrank ℚ F
  let B : ℝ :=
    (15 * N * d : ℝ) ^ (2 * 10 ^ 8 * d) * (1 + hP G + Real.log |(discr F : ℝ)|) +
      (15 * N * d : ℝ) ^ (4 * 10 ^ 15 * d)
  have hBox : (Set.pi Set.univ fun _ : Fin 3 => {x : F | absoluteLogHeight x ≤ B}).Finite :=
    Set.Finite.pi fun _ => finite_of_absoluteLogHeight_le F B
  refine hBox.subset ?_
  rintro P ⟨hPG, ⟨i, hPi1, _hlow⟩⟩ j _
  have hPi_ne : P i ≠ 0 := by
    rw [hPi1]
    exact one_ne_zero
  have hquot := hSmooth N d hN F rfl G hG P hPG i j hPi_ne
  rwa [hPi1, div_one] at hquot

/-- **Combined Top-Level Qualitative Finiteness Deduction from `EffectiveMordellSharp.Statement`:**
Unpacks `EffectiveMordellSharp.Statement` into all four qualitative Northcott finiteness theorems
(smooth projective plane curves of degree `N ≥ 4`, superelliptic curves, general-degree plane
curves of genus `g ≥ 2`, and Siegel `S`-integral points on hyperbolic affine plane curves). -/
theorem effectiveMordellSharp_imp_qualitative_finiteness
    (hStmt : EffectiveMordellSharp.Statement) :
    (∀ (N : ℕ), 4 ≤ N → ∀ (F : Type) [Field F] [NumberField F] (G : MvPolynomial (Fin 3) F),
      Smooth N G → {P : Fin 3 → F | MvPolynomial.eval P G = 0 ∧ IsNormalizedProjRep P}.Finite) ∧
    (∀ (N m : ℕ), SuperellipticCondition N m → ∀ (F : Type) [Field F] [NumberField F]
      (f : Polynomial F), Squarefree f → f.natDegree = m →
      {p : F × F | p.1 ^ N = f.eval p.2}.Finite) ∧
    (∀ (K : Type) [Field K] [NumberField K] (i : K →+* AlgebraicNumbers)
      (G : MvPolynomial (Fin 2) K), HasLargeHeight (MvPolynomial.map i G) →
      {P : Fin 2 → K | MvPolynomial.eval P G = 0}.Finite) ∧
    (∀ (g n : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* AlgebraicNumbers)
      (G : MvPolynomial (Fin 2) K) (S : Finset (HeightOneSpectrum (𝓞 K))),
      Type' (MvPolynomial.map i G) g n → 2 < 2 * g + n →
      {P : Fin 2 → K | MvPolynomial.eval P G = 0 ∧
        ∀ v ∉ S, ∀ j, v.valuation K (P j) ≤ 1}.Finite) := by
  rcases hStmt with ⟨⟨hSmooth, hSuper⟩, ⟨hMordell, hSiegel⟩⟩
  exact ⟨fun N hN F _ _ G hG => finite_smoothPlane_proj_points_of_smoothPlane hSmooth N hN F G hG,
    fun N m hCond F _ _ f hSq hDeg =>
      finite_superelliptic_points_of_superelliptic hSuper N m hCond F f hSq hDeg,
    fun K _ _ i G hG => finite_plane_points_of_allDegrees_mordell hMordell K i G hG,
    fun g n K _ _ i G S hType hHyp =>
      finite_siegel_integral_points_of_allDegrees_siegel hSiegel g n K i G S hType hHyp⟩

end ArithmeticJets.EffectiveMordellSharpDeductions
