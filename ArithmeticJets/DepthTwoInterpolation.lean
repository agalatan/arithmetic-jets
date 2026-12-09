/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ArithmeticJets
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Coeff
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Fintype.Pi
public import Mathlib.RingTheory.Depth.Basic
public import Mathlib.RingTheory.Filtration
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

/-!
# Three-Site `Ext¹` Jet Obstructions, Sub-Quadratic Local Domains, and `depth R ≥ 2` Interpolation

This module formalizes Section 3 ("When pairwise congruences force interpolation") of
`Jet-extensions` (Propositions 3.1–3.2, Theorem 3.3 across all finite arities, and Corollary 3.4),
complementing the root `ArithmeticJets` Wronskian divisibility calculus and the `ℤ` vs `ℤ[X]`
degree-4 witness in `Achievements.AttackerDepthOneVsDepthTwo`:

1. **Three-Site Fractional-Colon / `Hom` / `Ext¹` Obstruction Module (Proposition 3.1)**:
   - Over any integral domain `R` with `a ≠ 0`, `b ≠ 0`, `a + b ≠ 0`, constructs the compatible
     triple submodule `CompatTriple a b ≤ R × R`, the polynomial interpolant submodule
     `PolyTriple a b ≤ CompatTriple a b`, and the fractional ideal colon submodule
     `ColonSubmodule a b ≤ FractionRing R` containing `R`.
   - Constructs the explicit `R`-linear isomorphism
     `compatQuotEquivColonQuot : (CompatTriple a b ⧸ PolyTriple a b) ≃ₗ[R]
       (ColonSubmodule a b ⧸ PrincipalColonSubmodule a b)`
     induced by `(u, v) ↦ ((a + b) * u - a * v) / (a * b * (a + b))`.
   - Constructs `homPairEquivColon : (Ideal.span {a, b} →ₗ[R] R) ≃ₗ[R] ColonSubmodule a b`
     (`h ↦ h a / a`, via `a * h x = x * h a`), identifies the restriction image of `R →ₗ[R] R`
     with `PrincipalColonSubmodule a b`, deduces the canonical `Ext¹` cokernel equivalence
     `compatQuotEquivExtOneCokernel`, and proves vanishing iff multiplication by `a` is injective
     on `R ⧸ Ideal.span {b}`.

2. **Sub-Quadratic Noetherian Local Domain Counterexample `R = (ℚ + (X, Y)²)_(X, Y)²`
   (Proposition 3.2)**:
   - Formalizes `SubQuadSubalgebra ≤ MvPolynomial (Fin 2) ℚ` (vanishing degree-1 linear terms),
     proves finite generation over `ℚ` by the seven monomials of degrees `2` and `3` (hence
     `IsNoetherianRing`), and localizes its ring wrapper `SubQuadBase` at the origin maximal ideal
     `subQuadOriginIdeal` to build the positive-dimensional Noetherian local domain
     `SubQuadLocalRing`.
   - Embeds `SubQuadLocalRing ↪+* FractionRing (MvPolynomial (Fin 2) ℚ)`, proves `X ∉ R` while
     `X • m ⊆ R`, proves `a = X²`, `b = Y²`, `c = X² + Y²` are pairwise `IsRelPrime` in `R`,
     constructs the piecewise `IsJet id` map `subQuadJet(t) = X t²` (`t ∈ m`), `0` (`t ∉ m`), and
     proves `¬ (a * b * c ∣ wronskian subQuadJet a c)`.

3. **Noetherian Local Domain `depth R ≥ 2` Multivariate Interpolation Equivalence & Exceptional
   Prime Removal (Theorem 3.3 & Corollary 3.4)**:
   - For any positive-dimensional Noetherian local domain `(R, m)` (`m ≠ ⊥`), proves equivalence of
     `HasDepthAtLeastTwo R`, `HasRegularSequenceTwo R`, existence of a length-2 Mathlib
     `RingTheory.Sequence.IsRegular R [x, y]` in `m`, and `(2 : ℕ∞) ≤ IsLocalRing.depth ↧R`.
   - Proves all mixed divided differences of congruence-preserving maps `R^r → R` on rectangular
     grids lie in `R` via associated-prime avoidance, eventual power non-collision, modulo-`x`
     regularity, modulo-`m^ℓ` congruence, and Krull Intersection (`⨅ ℓ, m^ℓ • ⊤ = ⊥`).
   - Deduces Tensor Newton `MvPolynomial (Fin r) R` interpolation on every finite subset in all
     arities `r : ℕ`, completes the full 3-way equivalence `(1) ↔ (2) ↔ (3)` of Theorem 3.3, and
     proves Corollary 3.4 (removing any finite union of nonmaximal prime ideals from coordinate
     difference tests without continuity assumptions).
-/

@[expose] public section

namespace ArithmeticJets.DepthTwoInterpolation

open scoped Classical Pointwise Polynomial

/-! ## Section 1: Proposition 3.1 — Three-Site Fractional-Colon / `Hom` / `Ext¹` Obstruction -/

section ThreeSiteObstructionModule

section CommRingSubmodules

variable {R : Type*} [CommRing R]

/-- The `R`-submodule of compatible value pairs `(u, v)` at `(a, a + b)` (normalized by `0 ↦ 0`),
defined by the pairwise congruences `a ∣ u`, `(a + b) ∣ v`, and `b ∣ (v - u)`. -/
def CompatTriple (a b : R) : Submodule R (R × R) where
  carrier := {p : R × R | Compatible a b p.1 p.2}
  zero_mem' := ⟨dvd_zero a, dvd_zero (a + b), by simp⟩
  add_mem' {p q} hp hq := by
    refine ⟨dvd_add hp.1 hq.1, dvd_add hp.2.1 hq.2.1, ?_⟩
    have hsub : (p.2 + q.2) - (p.1 + q.1) = (p.2 - p.1) + (q.2 - q.1) := by ring
    change b ∣ (p.2 + q.2) - (p.1 + q.1)
    rw [hsub]
    exact dvd_add hp.2.2 hq.2.2
  smul_mem' r {p} hp := by
    refine ⟨dvd_mul_of_dvd_right hp.1 r, dvd_mul_of_dvd_right hp.2.1 r, ?_⟩
    change b ∣ r * p.2 - r * p.1
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right hp.2.2 r

@[simp]
lemma mem_compatTriple_iff {a b : R} {p : R × R} :
    p ∈ CompatTriple a b ↔ Compatible a b p.1 p.2 :=
  Iff.rfl

lemma compatTriple_fst_dvd {a b : R} (p : CompatTriple a b) : a ∣ p.1.1 :=
  p.2.1

lemma compatTriple_snd_dvd {a b : R} (p : CompatTriple a b) : a + b ∣ p.1.2 :=
  p.2.2.1

lemma compatTriple_sub_dvd {a b : R} (p : CompatTriple a b) : b ∣ p.1.2 - p.1.1 :=
  p.2.2.2

/-- Every unary congruence-preserving jet `D` with `D 0 = 0` (`IsJet id D`) restricts on
`(a, a + b)` to an element `(D a, D (a + b))` of `CompatTriple a b`. -/
lemma compatTriple_of_isJet {D : R → R} (hD : IsJet id D) (a b : R) :
    (D a, D (a + b)) ∈ CompatTriple a b := by
  refine ⟨hD.dvd_apply a, hD.dvd_apply (a + b), ?_⟩
  have hdiff : (a + b) - a = b := by ring
  simpa [id, hdiff] using hD.2 (a + b) a

/-- Every quadratic Newton pair `(a * s, (a + b) * s + (a + b) * b * w)` satisfies three-site
compatibility. -/
lemma polyTriple_compatible (a b s w : R) :
    Compatible a b (a * s) ((a + b) * s + (a + b) * b * w) :=
  ⟨⟨s, rfl⟩, ⟨s + b * w, by ring⟩, ⟨s + (a + b) * w, by ring⟩⟩

/-- The `R`-submodule of `CompatTriple a b` spanned by quadratic Newton polynomial evaluations
`(a * s, (a + b) * s + (a + b) * b * w)` vanishing at `0`. -/
def PolyTriple (a b : R) : Submodule R (CompatTriple a b) where
  carrier := {x : CompatTriple a b |
    ∃ s w : R, x.1.1 = a * s ∧ x.1.2 = (a + b) * s + (a + b) * b * w}
  zero_mem' := ⟨0, 0, by simp, by simp⟩
  add_mem' {x y} hx hy := by
    rcases hx with ⟨s₁, w₁, hx₁, hx₂⟩
    rcases hy with ⟨s₂, w₂, hy₁, hy₂⟩
    refine ⟨s₁ + s₂, w₁ + w₂, ?_, ?_⟩
    · change x.1.1 + y.1.1 = a * (s₁ + s₂)
      rw [hx₁, hy₁]; ring
    · change x.1.2 + y.1.2 = (a + b) * (s₁ + s₂) + (a + b) * b * (w₁ + w₂)
      rw [hx₂, hy₂]; ring
  smul_mem' r {x} hx := by
    rcases hx with ⟨s, w, hx₁, hx₂⟩
    refine ⟨r * s, r * w, ?_, ?_⟩
    · change r * x.1.1 = a * (r * s)
      rw [hx₁]; ring
    · change r * x.1.2 = (a + b) * (r * s) + (a + b) * b * (r * w)
      rw [hx₂]; ring

@[simp]
lemma mem_polyTriple_iff {a b : R} {x : CompatTriple a b} :
    x ∈ PolyTriple a b ↔
      ∃ s w : R, x.1.1 = a * s ∧ x.1.2 = (a + b) * s + (a + b) * b * w :=
  Iff.rfl

/-- The two-generator ideal `(a, b) = Ideal.span {a, b}`. -/
def pairIdeal (a b : R) : Ideal R :=
  Ideal.span ({a, b} : Set R)

lemma fst_mem_pairIdeal (a b : R) : a ∈ pairIdeal a b :=
  Ideal.subset_span (by simp)

lemma snd_mem_pairIdeal (a b : R) : b ∈ pairIdeal a b :=
  Ideal.subset_span (by simp)

/-- The fractional ideal colon `R`-submodule `(R : (a, b)) ⊆ FractionRing R` consisting of all
`ξ ∈ FractionRing R` multiplying both `a` and `b` into `R`. -/
def ColonSubmodule (a b : R) : Submodule R (FractionRing R) where
  carrier := {ξ : FractionRing R |
    ∃ x y : R,
      algebraMap R (FractionRing R) a * ξ = algebraMap R (FractionRing R) x ∧
      algebraMap R (FractionRing R) b * ξ = algebraMap R (FractionRing R) y}
  zero_mem' := ⟨0, 0, by simp, by simp⟩
  add_mem' {ξ₁ ξ₂} h₁ h₂ := by
    rcases h₁ with ⟨x₁, y₁, hx₁, hy₁⟩
    rcases h₂ with ⟨x₂, y₂, hx₂, hy₂⟩
    refine ⟨x₁ + x₂, y₁ + y₂, ?_, ?_⟩
    · rw [mul_add, hx₁, hx₂, map_add]
    · rw [mul_add, hy₁, hy₂, map_add]
  smul_mem' r {ξ} h := by
    rcases h with ⟨x, y, hx, hy⟩
    refine ⟨r * x, r * y, ?_, ?_⟩
    · rw [Algebra.smul_def, ← mul_assoc, mul_comm (algebraMap R _ a), mul_assoc, hx, map_mul]
    · rw [Algebra.smul_def, ← mul_assoc, mul_comm (algebraMap R _ b), mul_assoc, hy, map_mul]

@[simp]
lemma mem_colonSubmodule_iff {a b : R} {ξ : FractionRing R} :
    ξ ∈ ColonSubmodule a b ↔
      ∃ x y : R,
        algebraMap R (FractionRing R) a * ξ = algebraMap R (FractionRing R) x ∧
        algebraMap R (FractionRing R) b * ξ = algebraMap R (FractionRing R) y :=
  Iff.rfl

/-- `ColonSubmodule a b` coincides with `{ξ ∈ Frac R | ξ • (a, b) ⊆ R}`. -/
theorem mem_colonSubmodule_iff_pairIdeal {a b : R} {ξ : FractionRing R} :
    ξ ∈ ColonSubmodule a b ↔
      ∀ z ∈ pairIdeal a b, ∃ w : R,
        algebraMap R (FractionRing R) z * ξ = algebraMap R (FractionRing R) w := by
  constructor
  · rintro ⟨x, y, hx, hy⟩ z hz
    rw [pairIdeal, Ideal.mem_span_pair] at hz
    rcases hz with ⟨r, s, rfl⟩
    refine ⟨r * x + s * y, ?_⟩
    simp only [map_add, map_mul]
    calc
      (algebraMap R (FractionRing R) r * algebraMap R (FractionRing R) a +
          algebraMap R (FractionRing R) s * algebraMap R (FractionRing R) b) * ξ
        = algebraMap R (FractionRing R) r * (algebraMap R (FractionRing R) a * ξ) +
            algebraMap R (FractionRing R) s * (algebraMap R (FractionRing R) b * ξ) := by ring
      _ = algebraMap R (FractionRing R) r * algebraMap R (FractionRing R) x +
            algebraMap R (FractionRing R) s * algebraMap R (FractionRing R) y := by rw [hx, hy]
  · intro h
    rcases h a (fst_mem_pairIdeal a b) with ⟨x, hx⟩
    rcases h b (snd_mem_pairIdeal a b) with ⟨y, hy⟩
    exact ⟨x, y, hx, hy⟩

lemma algebraMap_mem_colonSubmodule (a b r : R) :
    algebraMap R (FractionRing R) r ∈ ColonSubmodule a b :=
  ⟨a * r, b * r, by rw [map_mul], by rw [map_mul]⟩

lemma range_linearMap_le_colonSubmodule (a b : R) :
    LinearMap.range (Algebra.linearMap R (FractionRing R)) ≤ ColonSubmodule a b := by
  rintro _ ⟨r, rfl⟩
  exact algebraMap_mem_colonSubmodule a b r

/-- The scalar submodule `R ≤ ColonSubmodule a b` (pullback of `range (Algebra.linearMap R _)`). -/
def PrincipalColonSubmodule (a b : R) : Submodule R (ColonSubmodule a b) :=
  (LinearMap.range (Algebra.linearMap R (FractionRing R))).comap (ColonSubmodule a b).subtype

@[simp]
lemma mem_principalColonSubmodule_iff {a b : R} {ξ : ColonSubmodule a b} :
    ξ ∈ PrincipalColonSubmodule a b ↔ ∃ r : R, algebraMap R (FractionRing R) r = ξ.1 :=
  Iff.rfl

/-- Canonical `R`-linear inclusion `R →ₗ[R] ColonSubmodule a b`. -/
def scalarToColon (a b : R) : R →ₗ[R] ColonSubmodule a b where
  toFun r := ⟨algebraMap R (FractionRing R) r, algebraMap_mem_colonSubmodule a b r⟩
  map_add' r s := Subtype.ext (map_add _ r s)
  map_smul' r s := Subtype.ext (by simp [Algebra.smul_def])

lemma principalColonSubmodule_eq_range (a b : R) :
    PrincipalColonSubmodule a b = LinearMap.range (scalarToColon a b) := by
  ext ξ
  rw [mem_principalColonSubmodule_iff, LinearMap.mem_range]
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨r, Subtype.ext hr⟩
  · rintro ⟨r, rfl⟩
    exact ⟨r, rfl⟩

lemma map_subtype_principalColonSubmodule (a b : R) :
    (PrincipalColonSubmodule a b).map (ColonSubmodule a b).subtype =
      LinearMap.range (Algebra.linearMap R (FractionRing R)) := by
  apply Submodule.map_comap_eq_self
  rw [Submodule.range_subtype]
  exact range_linearMap_le_colonSubmodule a b

/-- Every `R`-linear homomorphism `h : (a, b) →ₗ[R] R` satisfies `a * h(x) = x * h(a)`. -/
lemma pairIdeal_hom_cross_mul {a b : R} (h : pairIdeal a b →ₗ[R] R) (x : pairIdeal a b) :
    a * h x = x.1 * h ⟨a, fst_mem_pairIdeal a b⟩ := by
  have heq : (a • x : pairIdeal a b) = x.1 • (⟨a, fst_mem_pairIdeal a b⟩ : pairIdeal a b) :=
    Subtype.ext (mul_comm a x.1)
  have h1 := h.map_smul a x
  have h2 := h.map_smul x.1 (⟨a, fst_mem_pairIdeal a b⟩ : pairIdeal a b)
  rw [heq] at h1
  simpa [smul_eq_mul] using h1.symm.trans h2

/-- Restriction of `R`-endomorphisms `R →ₗ[R] R` to `(a, b) = Ideal.span {a, b}`, whose cokernel
computes `Ext¹_R(R ⧸ (a, b), R)` in the short exact sequence `0 → (a, b) → R → R ⧸ (a, b) → 0`. -/
def restrictToPairIdeal (a b : R) : (R →ₗ[R] R) →ₗ[R] (pairIdeal a b →ₗ[R] R) where
  toFun f := f.comp (pairIdeal a b).subtype
  map_add' _ _ := by ext x; rfl
  map_smul' _ _ := by ext x; rfl

/-- Multiplication by `a` as an `R`-linear endomorphism of `R ⧸ Ideal.span {b}`. -/
def mulLeftModIdeal (a b : R) :
    (R ⧸ Ideal.span ({b} : Set R)) →ₗ[R] (R ⧸ Ideal.span ({b} : Set R)) :=
  Submodule.mapQ (Ideal.span ({b} : Set R)) (Ideal.span ({b} : Set R)) (LinearMap.mulLeft R a)
    (by
      intro x hx
      rw [Submodule.mem_comap]
      simp only [LinearMap.mulLeft_apply, Ideal.mem_span_singleton] at hx ⊢
      exact dvd_mul_of_dvd_right hx a)

/-- Multiplication by `a` on `R ⧸ bR` is injective iff `∀ z : R, b ∣ a * z → b ∣ z`. -/
theorem mulLeftModIdeal_injective_iff (a b : R) :
    Function.Injective (mulLeftModIdeal a b) ↔ (∀ z : R, b ∣ a * z → b ∣ z) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  constructor
  · intro h z hz
    have h0 : mulLeftModIdeal a b (Ideal.Quotient.mk (Ideal.span ({b} : Set R)) z) = 0 := by
      change Ideal.Quotient.mk (Ideal.span ({b} : Set R)) (a * z) = 0
      rwa [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    have hz0 := h _ h0
    rwa [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hz0
  · intro h q hq
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [LinearMap.mem_ker] at hq
    change Ideal.Quotient.mk (Ideal.span ({b} : Set R)) (a * z) = 0 at hq
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hq
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact h z hq

end CommRingSubmodules

section DomainEquivalences

variable {R : Type*} [CommRing R] [IsDomain R]

/-- A compatible pair belongs to `PolyTriple a b` iff its three-site Wronskian is divisible by
`a * b * (a + b)`. -/
theorem mem_polyTriple_iff_wronskian_dvd {a b : R} (ha : a ≠ 0) (hc : a + b ≠ 0)
    (x : CompatTriple a b) :
    x ∈ PolyTriple a b ↔ a * b * (a + b) ∣ (a + b) * x.1.1 - a * x.1.2 :=
  (interpolate_iff ha hc x.2).symm

/-- A compatible pair belongs to `PolyTriple a b` iff it is interpolated on `{0, a, a + b}` by a
polynomial in `R[X]`. -/
theorem mem_polyTriple_iff_exists_poly {a b : R} (ha : a ≠ 0) (hc : a + b ≠ 0)
    (x : CompatTriple a b) :
    x ∈ PolyTriple a b ↔
      ∃ P : R[X], P.eval 0 = 0 ∧ P.eval a = x.1.1 ∧ P.eval (a + b) = x.1.2 :=
  (mem_polyTriple_iff_wronskian_dvd ha hc x).trans (three_site_poly_interp_iff ha hc x.2)

/-- Normalized three-site Wronskian determinant `((a + b) * u - a * v) / (a * b * (a + b))` in
`FractionRing R`. -/
noncomputable def normalizedDetVal (a b u v : R) : FractionRing R :=
  algebraMap R (FractionRing R) ((a + b) * u - a * v) /
    algebraMap R (FractionRing R) (a * b * (a + b))

omit [IsDomain R] in
lemma algebraMap_ne_zero_of_ne_zero [NoZeroDivisors R] {x : R} (hx : x ≠ 0) :
    algebraMap R (FractionRing R) x ≠ 0 := by
  intro h
  exact hx (IsFractionRing.injective R (FractionRing R) (h.trans (map_zero _).symm))

lemma normalizedDetVal_eq_div_b {a b s t : R} (ha : a ≠ 0) (hb : b ≠ 0) (hc : a + b ≠ 0) :
    normalizedDetVal a b (a * s) ((a + b) * t) =
      algebraMap R (FractionRing R) (s - t) / algebraMap R (FractionRing R) b := by
  have hac' := algebraMap_ne_zero_of_ne_zero (mul_ne_zero ha hc)
  have _ := hb
  unfold normalizedDetVal
  have hnum : (a + b) * (a * s) - a * ((a + b) * t) = (a * (a + b)) * (s - t) := by ring
  have hden : a * b * (a + b) = (a * (a + b)) * b := by ring
  rw [hnum, hden, map_mul (algebraMap R (FractionRing R)) (a * (a + b)) (s - t),
    map_mul (algebraMap R (FractionRing R)) (a * (a + b)) b]
  exact mul_div_mul_left _ _ hac'

lemma normalizedDetVal_mem_colonSubmodule {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) (hc : a + b ≠ 0)
    {p : R × R} (hp : p ∈ CompatTriple a b) :
    normalizedDetVal a b p.1 p.2 ∈ ColonSubmodule a b := by
  rcases hp with ⟨⟨s, hs⟩, ⟨t, ht⟩, ⟨k, hk⟩⟩
  rw [hs, ht, normalizedDetVal_eq_div_b ha hb hc]
  have hb' := algebraMap_ne_zero_of_ne_zero hb
  have hrel : a * (s - t) = b * (t - k) := by
    have hk' : (a + b) * t - a * s = b * k := by rw [← hs, ← ht, hk]
    calc
      a * (s - t) = b * t - ((a + b) * t - a * s) := by ring
      _ = b * t - b * k := by rw [hk']
      _ = b * (t - k) := by ring
  refine ⟨t - k, s - t, ?_, ?_⟩
  · rw [← mul_div_assoc, ← map_mul, hrel, map_mul, mul_div_cancel_left₀ _ hb']
  · exact mul_div_cancel₀ _ hb'

/-- `R`-linear normalized determinant map `CompatTriple a b →ₗ[R] ColonSubmodule a b`. -/
noncomputable def compatToColon {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) (hc : a + b ≠ 0) :
    CompatTriple a b →ₗ[R] ColonSubmodule a b where
  toFun p := ⟨normalizedDetVal a b p.1.1 p.1.2,
    normalizedDetVal_mem_colonSubmodule ha hb hc p.2⟩
  map_add' p q := by
    apply Subtype.ext
    change normalizedDetVal a b (p.1.1 + q.1.1) (p.1.2 + q.1.2) =
      normalizedDetVal a b p.1.1 p.1.2 + normalizedDetVal a b q.1.1 q.1.2
    unfold normalizedDetVal
    have hnum : (a + b) * (p.1.1 + q.1.1) - a * (p.1.2 + q.1.2) =
        ((a + b) * p.1.1 - a * p.1.2) + ((a + b) * q.1.1 - a * q.1.2) := by ring
    rw [hnum, map_add, add_div]
  map_smul' r p := by
    apply Subtype.ext
    simp only [RingHom.id_apply, SetLike.val_smul, Algebra.smul_def]
    change normalizedDetVal a b (r * p.1.1) (r * p.1.2) =
      algebraMap R (FractionRing R) r * normalizedDetVal a b p.1.1 p.1.2
    unfold normalizedDetVal
    have hnum : (a + b) * (r * p.1.1) - a * (r * p.1.2) =
        r * ((a + b) * p.1.1 - a * p.1.2) := by ring
    rw [hnum, map_mul, mul_div_assoc]

@[simp]
lemma compatToColon_apply {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) (hc : a + b ≠ 0)
    (p : CompatTriple a b) :
    (compatToColon ha hb hc p).1 = normalizedDetVal a b p.1.1 p.1.2 :=
  rfl

/-- `compatToColon` is surjective onto `ColonSubmodule a b` (via `ξ ↦ (a * (b * ξ), 0)`). -/
theorem compatToColon_surjective {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) (hc : a + b ≠ 0) :
    Function.Surjective (compatToColon ha hb hc) := by
  intro ξ
  rcases ξ.2 with ⟨x, y, hx, hy⟩
  have hay : a * y = b * x := by
    apply IsFractionRing.injective R (FractionRing R)
    calc
      algebraMap R (FractionRing R) (a * y)
        = algebraMap R (FractionRing R) a * (algebraMap R (FractionRing R) b * ξ.1) := by
            rw [map_mul, ← hy]
      _ = algebraMap R (FractionRing R) b * (algebraMap R (FractionRing R) a * ξ.1) := by ring
      _ = algebraMap R (FractionRing R) (b * x) := by rw [hx, map_mul]
  have hcompat : (a * y, (0 : R)) ∈ CompatTriple a b := by
    refine ⟨⟨y, rfl⟩, dvd_zero (a + b), ?_⟩
    refine ⟨-x, ?_⟩
    change 0 - a * y = b * (-x)
    rw [hay]; ring
  refine ⟨⟨(a * y, 0), hcompat⟩, ?_⟩
  apply Subtype.ext
  change normalizedDetVal a b (a * y) 0 = ξ.1
  have hzero : (0 : R) = (a + b) * 0 := by ring
  rw [hzero, normalizedDetVal_eq_div_b ha hb hc, sub_zero, ← hy,
    mul_div_cancel_left₀ _ (algebraMap_ne_zero_of_ne_zero hb)]

/-- The preimage of the scalar submodule `R ≤ ColonSubmodule a b` under `compatToColon` is
precisely `PolyTriple a b`. -/
theorem comap_principal_compatToColon {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) (hc : a + b ≠ 0) :
    (PrincipalColonSubmodule a b).comap (compatToColon ha hb hc) = PolyTriple a b := by
  ext p
  rw [Submodule.mem_comap, mem_principalColonSubmodule_iff, compatToColon_apply,
    mem_polyTriple_iff_wronskian_dvd ha hc]
  have habc' : algebraMap R (FractionRing R) (a * b * (a + b)) ≠ 0 :=
    algebraMap_ne_zero_of_ne_zero (mul_ne_zero (mul_ne_zero ha hb) hc)
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r, ?_⟩
    apply IsFractionRing.injective R (FractionRing R)
    rw [map_mul]
    unfold normalizedDetVal at hr
    exact ((eq_div_iff habc').mp hr).symm.trans (mul_comm _ _)
  · rintro ⟨r, hr⟩
    refine ⟨r, ?_⟩
    unfold normalizedDetVal
    rw [hr, map_mul, mul_div_cancel_left₀ _ habc']

/-- **Proposition 3.1 (First Canonical Isomorphism)**: `(CompatTriple a b ⧸ PolyTriple a b)` is
canonically `R`-linearly isomorphic to `(ColonSubmodule a b ⧸ PrincipalColonSubmodule a b)` via
`(u, v) ↦ ((a + b) * u - a * v) / (a * b * (a + b)) mod R`. -/
noncomputable def compatQuotEquivColonQuot {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) (hc : a + b ≠ 0) :
    (CompatTriple a b ⧸ PolyTriple a b) ≃ₗ[R]
      (ColonSubmodule a b ⧸ PrincipalColonSubmodule a b) :=
  let φ : CompatTriple a b →ₗ[R] (ColonSubmodule a b ⧸ PrincipalColonSubmodule a b) :=
    (PrincipalColonSubmodule a b).mkQ.comp (compatToColon ha hb hc)
  have hker : LinearMap.ker φ = PolyTriple a b := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ, comap_principal_compatToColon ha hb hc]
  have hsurj : Function.Surjective φ :=
    (Submodule.mkQ_surjective _).comp (compatToColon_surjective ha hb hc)
  (Submodule.quotEquivOfEq (PolyTriple a b) (LinearMap.ker φ) hker.symm).trans
    (φ.quotKerEquivOfSurjective hsurj)

@[simp]
lemma compatQuotEquivColonQuot_mk {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) (hc : a + b ≠ 0)
    (p : CompatTriple a b) :
    compatQuotEquivColonQuot ha hb hc (Submodule.Quotient.mk p) =
      Submodule.Quotient.mk (compatToColon ha hb hc p) :=
  rfl

/-- Forward `R`-linear map `(Ideal.span {a, b} →ₗ[R] R) →ₗ[R] ColonSubmodule a b` sending
`h ↦ h(a) / a`. -/
noncomputable def homPairToColon {a b : R} (ha : a ≠ 0) :
    (pairIdeal a b →ₗ[R] R) →ₗ[R] ColonSubmodule a b where
  toFun h :=
    ⟨algebraMap R (FractionRing R) (h ⟨a, fst_mem_pairIdeal a b⟩) /
        algebraMap R (FractionRing R) a, by
      have ha' := algebraMap_ne_zero_of_ne_zero ha
      refine ⟨h ⟨a, fst_mem_pairIdeal a b⟩, h ⟨b, snd_mem_pairIdeal a b⟩,
        mul_div_cancel₀ _ ha', ?_⟩
      have hcross := pairIdeal_hom_cross_mul h ⟨b, snd_mem_pairIdeal a b⟩
      rw [← mul_div_assoc, ← map_mul, ← hcross, map_mul, mul_div_cancel_left₀ _ ha']⟩
  map_add' _ _ := Subtype.ext (by simp [add_div])
  map_smul' _ _ := Subtype.ext (by simp [Algebra.smul_def, mul_div_assoc])

/-- Inverse `R`-linear map `ColonSubmodule a b →ₗ[R] (Ideal.span {a, b} →ₗ[R] R)` acting by
fractional multiplication `z ↦ ξ * z`. -/
noncomputable def colonToHomPair (a b : R) :
    ColonSubmodule a b →ₗ[R] (pairIdeal a b →ₗ[R] R) where
  toFun ξ :=
    { toFun := fun z => (mem_colonSubmodule_iff_pairIdeal.mp ξ.2 z.1 z.2).choose
      map_add' := fun z₁ z₂ => by
        apply IsFractionRing.injective R (FractionRing R)
        have hz₁ := (mem_colonSubmodule_iff_pairIdeal.mp ξ.2 z₁.1 z₁.2).choose_spec
        have hz₂ := (mem_colonSubmodule_iff_pairIdeal.mp ξ.2 z₂.1 z₂.2).choose_spec
        have hz₁₂ := (mem_colonSubmodule_iff_pairIdeal.mp ξ.2 (z₁ + z₂).1 (z₁ + z₂).2).choose_spec
        rw [map_add, ← hz₁₂, ← hz₁, ← hz₂]
        change algebraMap R (FractionRing R) (z₁.1 + z₂.1) * ξ.1 = _
        rw [map_add, add_mul]
      map_smul' := fun r z => by
        apply IsFractionRing.injective R (FractionRing R)
        have hz := (mem_colonSubmodule_iff_pairIdeal.mp ξ.2 z.1 z.2).choose_spec
        have hrz := (mem_colonSubmodule_iff_pairIdeal.mp ξ.2 (r • z).1 (r • z).2).choose_spec
        simp only [RingHom.id_apply, smul_eq_mul, map_mul]
        rw [← hrz, ← hz]
        change algebraMap R (FractionRing R) (r * z.1) * ξ.1 = _
        rw [map_mul, mul_assoc] }
  map_add' ξ₁ ξ₂ := by
    ext z
    apply IsFractionRing.injective R (FractionRing R)
    have h₁ := (mem_colonSubmodule_iff_pairIdeal.mp ξ₁.2 z.1 z.2).choose_spec
    have h₂ := (mem_colonSubmodule_iff_pairIdeal.mp ξ₂.2 z.1 z.2).choose_spec
    have h₁₂ := (mem_colonSubmodule_iff_pairIdeal.mp (ξ₁ + ξ₂).2 z.1 z.2).choose_spec
    simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, map_add]
    rw [← h₁₂, ← h₁, ← h₂]
    change algebraMap R (FractionRing R) z.1 * (ξ₁.1 + ξ₂.1) = _
    rw [mul_add]
  map_smul' r ξ := by
    ext z
    apply IsFractionRing.injective R (FractionRing R)
    have h := (mem_colonSubmodule_iff_pairIdeal.mp ξ.2 z.1 z.2).choose_spec
    have hr := (mem_colonSubmodule_iff_pairIdeal.mp (r • ξ).2 z.1 z.2).choose_spec
    simp only [RingHom.id_apply, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk,
      smul_eq_mul, map_mul]
    rw [← hr, ← h]
    have hr_val : ((r • ξ : ColonSubmodule a b) : FractionRing R) =
        algebraMap R (FractionRing R) r * ξ.1 := by
      simp [Algebra.smul_def]
    rw [hr_val]
    ring

omit [IsDomain R] in
lemma colonToHomPair_spec {a b : R} (ξ : ColonSubmodule a b) (z : pairIdeal a b) :
    algebraMap R (FractionRing R) (colonToHomPair a b ξ z) =
      algebraMap R (FractionRing R) z.1 * ξ.1 :=
  ((mem_colonSubmodule_iff_pairIdeal.mp ξ.2 z.1 z.2).choose_spec).symm

/-- **Proposition 3.1 (`Hom`–Colon Isomorphism)**: `Hom_R(Ideal.span {a, b}, R)` is canonically
`R`-linearly isomorphic to `ColonSubmodule a b = (R : (a, b))` via `h ↦ h(a) / a`. -/
noncomputable def homPairEquivColon {a b : R} (ha : a ≠ 0) :
    (pairIdeal a b →ₗ[R] R) ≃ₗ[R] ColonSubmodule a b where
  __ := homPairToColon ha
  invFun := colonToHomPair a b
  left_inv h := by
    ext z
    apply IsFractionRing.injective R (FractionRing R)
    rw [colonToHomPair_spec]
    change algebraMap R (FractionRing R) z.1 *
        (algebraMap R (FractionRing R) (h ⟨a, fst_mem_pairIdeal a b⟩) /
          algebraMap R (FractionRing R) a) =
        algebraMap R (FractionRing R) (h z)
    have hcross := pairIdeal_hom_cross_mul h z
    rw [← mul_div_assoc, ← map_mul, ← hcross, map_mul,
      mul_div_cancel_left₀ _ (algebraMap_ne_zero_of_ne_zero ha)]
  right_inv ξ := by
    apply Subtype.ext
    change algebraMap R (FractionRing R)
        (colonToHomPair a b ξ ⟨a, fst_mem_pairIdeal a b⟩) /
        algebraMap R (FractionRing R) a = ξ.1
    rw [colonToHomPair_spec, mul_div_cancel_left₀ _ (algebraMap_ne_zero_of_ne_zero ha)]

/-- Under `homPairEquivColon`, the restriction image of `Hom_R(R, R)` corresponds identically to
the scalar submodule `PrincipalColonSubmodule a b ≃ R`. -/
theorem map_homPairEquivColon_range_restrict {a b : R} (ha : a ≠ 0) :
    (LinearMap.range (restrictToPairIdeal a b)).map (homPairEquivColon ha).toLinearMap =
      PrincipalColonSubmodule a b := by
  ext ξ
  rw [Submodule.mem_map, mem_principalColonSubmodule_iff]
  constructor
  · rintro ⟨_, ⟨f, rfl⟩, rfl⟩
    refine ⟨f 1, ?_⟩
    change algebraMap R (FractionRing R) (f 1) =
      algebraMap R (FractionRing R) (f a) / algebraMap R (FractionRing R) a
    have hfa : f a = a * f 1 := by
      simpa [smul_eq_mul] using f.map_smul a (1 : R)
    rw [hfa, map_mul, mul_div_cancel_left₀ _ (algebraMap_ne_zero_of_ne_zero ha)]
  · rintro ⟨r, hr⟩
    refine ⟨restrictToPairIdeal a b (LinearMap.mulRight R r), ⟨LinearMap.mulRight R r, rfl⟩, ?_⟩
    apply Subtype.ext
    change algebraMap R (FractionRing R) (a * r) / algebraMap R (FractionRing R) a = ξ.1
    rw [map_mul, mul_div_cancel_left₀ _ (algebraMap_ne_zero_of_ne_zero ha), hr]

/-- **Proposition 3.1 (`Ext¹` Cokernel – Colon Quotient Isomorphism)**: The `Ext¹_R(R ⧸ (a, b), R)`
connecting-map cokernel `(Hom_R((a, b), R) ⧸ range restrict)` is canonically `R`-linearly
isomorphic to `(R : (a, b)) ⧸ R`. -/
noncomputable def extOneCokernelEquivColonQuot {a b : R} (ha : a ≠ 0) :
    ((pairIdeal a b →ₗ[R] R) ⧸ LinearMap.range (restrictToPairIdeal a b)) ≃ₗ[R]
      (ColonSubmodule a b ⧸ PrincipalColonSubmodule a b) :=
  Submodule.Quotient.equiv
    (LinearMap.range (restrictToPairIdeal a b))
    (PrincipalColonSubmodule a b)
    (homPairEquivColon ha)
    (map_homPairEquivColon_range_restrict ha)

/-- **Proposition 3.1 (Full Three-Site `Ext¹` Identification)**: The three-site interpolation
obstruction module `CompatTriple a b ⧸ PolyTriple a b` is canonically `R`-linearly isomorphic to
the `Ext¹` cokernel `(Hom_R((a, b), R) ⧸ range restrict)`. -/
noncomputable def compatQuotEquivExtOneCokernel {a b : R} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : a + b ≠ 0) :
    (CompatTriple a b ⧸ PolyTriple a b) ≃ₗ[R]
      ((pairIdeal a b →ₗ[R] R) ⧸ LinearMap.range (restrictToPairIdeal a b)) :=
  (compatQuotEquivColonQuot ha hb hc).trans (extOneCokernelEquivColonQuot ha).symm

/-- **Proposition 3.1 (Vanishing Criterion for Three-Site Obstruction)**:
`CompatTriple a b ⧸ PolyTriple a b` vanishes (`Subsingleton`) iff multiplication by `a` on `R ⧸ bR`
has trivial kernel. -/
theorem subsingleton_compatQuot_iff {a b : R} (ha : a ≠ 0) (hc : a + b ≠ 0) :
    Subsingleton (CompatTriple a b ⧸ PolyTriple a b) ↔ (∀ z : R, b ∣ a * z → b ∣ z) := by
  rw [Submodule.Quotient.subsingleton_iff, Submodule.eq_top_iff']
  have hiff : (∀ x : CompatTriple a b, x ∈ PolyTriple a b) ↔
      (∀ u v : R, Compatible a b u v → a * b * (a + b) ∣ (a + b) * u - a * v) := by
    constructor
    · intro h u v huv
      exact (mem_polyTriple_iff_wronskian_dvd ha hc ⟨(u, v), huv⟩).mp (h ⟨(u, v), huv⟩)
    · intro h x
      exact (mem_polyTriple_iff_wronskian_dvd ha hc x).mpr (h x.1.1 x.1.2 x.2)
  exact hiff.trans (defect_iff ha hc)

/-- Fractional-colon quotient `(R : (a, b)) ⧸ R` vanishes iff `∀ z : R, b ∣ a * z → b ∣ z`. -/
theorem subsingleton_colonQuot_iff {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) (hc : a + b ≠ 0) :
    Subsingleton (ColonSubmodule a b ⧸ PrincipalColonSubmodule a b) ↔
      (∀ z : R, b ∣ a * z → b ∣ z) :=
  (compatQuotEquivColonQuot ha hb hc).toEquiv.subsingleton_congr.symm.trans
    (subsingleton_compatQuot_iff ha hc)

/-- `Ext¹` cokernel `(Hom_R((a, b), R) ⧸ range restrict)` vanishes iff multiplication by `a` is
injective on `R ⧸ bR`. -/
theorem subsingleton_extOneCokernel_iff {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) (hc : a + b ≠ 0) :
    Subsingleton ((pairIdeal a b →ₗ[R] R) ⧸ LinearMap.range (restrictToPairIdeal a b)) ↔
      Function.Injective (mulLeftModIdeal a b) :=
  (compatQuotEquivExtOneCokernel ha hb hc).toEquiv.subsingleton_congr.symm.trans
    ((subsingleton_compatQuot_iff ha hc).trans (mulLeftModIdeal_injective_iff a b).symm)

end DomainEquivalences

end ThreeSiteObstructionModule

/-! ## Section 2: Proposition 3.2 — The Sub-Quadratic Local Domain `R = (ℚ + (X, Y)²)_(X, Y)²` -/

noncomputable section SubQuadraticCounterexample

/-- Two-variable polynomial ring `ℚ[X, Y]`. -/
abbrev MvQ2 : Type := MvPolynomial (Fin 2) ℚ

/-- Multi-index `(1, 0)` of `X`. -/
def e₀ : Fin 2 →₀ ℕ := Finsupp.single 0 1

/-- Multi-index `(0, 1)` of `Y`. -/
def e₁ : Fin 2 →₀ ℕ := Finsupp.single 1 1

/-- First coordinate variable `X ∈ ℚ[X, Y]`. -/
def varX : MvQ2 := MvPolynomial.X 0

/-- Second coordinate variable `Y ∈ ℚ[X, Y]`. -/
def varY : MvQ2 := MvPolynomial.X 1

lemma e₀_ne_zero : e₀ ≠ 0 := by
  intro h
  have h0 : e₀ 0 = 0 := by rw [h]; rfl
  simp [e₀] at h0

lemma e₁_ne_zero : e₁ ≠ 0 := by
  intro h
  have h1 : e₁ 1 = 0 := by rw [h]; rfl
  simp [e₁] at h1

lemma single_zero_eq_smul (i : ℕ) : Finsupp.single (0 : Fin 2) i = i • e₀ := by
  ext k; fin_cases k <;> simp [e₀]

lemma single_one_eq_smul (j : ℕ) : Finsupp.single (1 : Fin 2) j = j • e₁ := by
  ext k; fin_cases k <;> simp [e₁]

lemma fin2_finsupp_decomp (m : Fin 2 →₀ ℕ) : m = m 0 • e₀ + m 1 • e₁ := by
  ext i
  fin_cases i <;> simp [e₀, e₁]

lemma fin2_finsupp_eq_zero_of_sum_eq_zero {m : Fin 2 →₀ ℕ} (h : m 0 + m 1 = 0) : m = 0 := by
  have hm0 : m 0 = 0 := by omega
  have hm1 : m 1 = 0 := by omega
  rw [fin2_finsupp_decomp m, hm0, hm1, zero_smul, zero_smul, add_zero]

lemma fin2_finsupp_eq_of_sum_eq_one {m : Fin 2 →₀ ℕ} (h : m 0 + m 1 = 1) :
    m = e₀ ∨ m = e₁ := by
  by_cases hm0 : m 0 = 1
  · have hm1 : m 1 = 0 := by omega
    left
    rw [fin2_finsupp_decomp m, hm0, hm1, one_smul, zero_smul, add_zero]
  · have hm0' : m 0 = 0 := by omega
    have hm1 : m 1 = 1 := by omega
    right
    rw [fin2_finsupp_decomp m, hm0', hm1, zero_smul, one_smul, zero_add]

/-- The sub-quadratic `ℚ`-subalgebra `ℚ + (X, Y)² ⊆ ℚ[X, Y]` of polynomials with vanishing linear
terms `[X]p = 0` and `[Y]p = 0`. -/
def SubQuadSubalgebra : Subalgebra ℚ MvQ2 where
  carrier := {p : MvQ2 | p.coeff e₀ = 0 ∧ p.coeff e₁ = 0}
  mul_mem' {p q} hp hq := by
    refine ⟨?_, ?_⟩
    · rw [MvPolynomial.coeff_mul]
      apply Finset.sum_eq_zero
      rintro ⟨u, v⟩ huv
      rw [Finset.mem_antidiagonal] at huv
      have hu0 : u 0 + v 0 = 1 := by
        have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) huv
        simpa [e₀] using this
      have hu1 : u 1 + v 1 = 0 := by
        have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) huv
        simpa [e₀] using this
      by_cases h1 : u 0 = 1
      · have hu_eq : u = e₀ := by
          have : u 1 = 0 := by omega
          rw [fin2_finsupp_decomp u, h1, this, one_smul, zero_smul, add_zero]
        rw [hu_eq, hp.1, zero_mul]
      · have hv_eq : v = e₀ := by
          have hv0 : v 0 = 1 := by omega
          have hv1 : v 1 = 0 := by omega
          rw [fin2_finsupp_decomp v, hv0, hv1, one_smul, zero_smul, add_zero]
        rw [hv_eq, hq.1, mul_zero]
    · rw [MvPolynomial.coeff_mul]
      apply Finset.sum_eq_zero
      rintro ⟨u, v⟩ huv
      rw [Finset.mem_antidiagonal] at huv
      have hu0 : u 0 + v 0 = 0 := by
        have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) huv
        simpa [e₁] using this
      have hu1 : u 1 + v 1 = 1 := by
        have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) huv
        simpa [e₁] using this
      by_cases h1 : u 1 = 1
      · have hu_eq : u = e₁ := by
          have : u 0 = 0 := by omega
          rw [fin2_finsupp_decomp u, this, h1, zero_smul, one_smul, zero_add]
        rw [hu_eq, hp.2, zero_mul]
      · have hv_eq : v = e₁ := by
          have hv0 : v 0 = 0 := by omega
          have hv1 : v 1 = 1 := by omega
          rw [fin2_finsupp_decomp v, hv0, hv1, zero_smul, one_smul, zero_add]
        rw [hv_eq, hq.2, mul_zero]
  one_mem' := by
    change (1 : MvQ2).coeff e₀ = 0 ∧ (1 : MvQ2).coeff e₁ = 0
    rw [MvPolynomial.coeff_one, MvPolynomial.coeff_one]
    refine ⟨?_, ?_⟩
    · split_ifs with h
      · exact False.elim (e₀_ne_zero h.symm)
      · rfl
    · split_ifs with h
      · exact False.elim (e₁_ne_zero h.symm)
      · rfl
  add_mem' {p q} hp hq := ⟨by simp [hp.1, hq.1], by simp [hp.2, hq.2]⟩
  zero_mem' := ⟨by simp, by simp⟩
  algebraMap_mem' r := by
    change (MvPolynomial.C r : MvQ2).coeff e₀ = 0 ∧ (MvPolynomial.C r : MvQ2).coeff e₁ = 0
    rw [MvPolynomial.coeff_C, MvPolynomial.coeff_C]
    refine ⟨?_, ?_⟩
    · split_ifs with h
      · exact False.elim (e₀_ne_zero h.symm)
      · rfl
    · split_ifs with h
      · exact False.elim (e₁_ne_zero h.symm)
      · rfl

/-- Underlying subring of `SubQuadSubalgebra`. -/
abbrev SubQuadSubring : Subring MvQ2 := SubQuadSubalgebra.toSubring

@[simp]
lemma mem_subQuadSubalgebra_iff {p : MvQ2} :
    p ∈ SubQuadSubalgebra ↔ p.coeff e₀ = 0 ∧ p.coeff e₁ = 0 :=
  Iff.rfl

/-- The seven degree-2 and degree-3 monomial generators of `ℚ + (X, Y)²`. -/
def subQuadGenFinset : Finset MvQ2 :=
  {varX ^ 2, varX * varY, varY ^ 2, varX ^ 3, varX ^ 2 * varY, varX * varY ^ 2, varY ^ 3}

lemma coeff_varX_pow_mul_varY_pow (i j : ℕ) (m : Fin 2 →₀ ℕ) :
    (varX ^ i * varY ^ j).coeff m =
      if i • e₀ + j • e₁ = m then 1 else 0 := by
  have hx : varX ^ i = MvPolynomial.monomial (i • e₀) (1 : ℚ) := by
    rw [varX, MvPolynomial.X_pow_eq_monomial, single_zero_eq_smul]
  have hy : varY ^ j = MvPolynomial.monomial (j • e₁) (1 : ℚ) := by
    rw [varY, MvPolynomial.X_pow_eq_monomial, single_one_eq_smul]
  rw [hx, hy, MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial]

lemma subQuadGenFinset_subset : (subQuadGenFinset : Set MvQ2) ⊆ SubQuadSubalgebra := by
  intro p hp
  have hcheck : ∀ i j : ℕ, 2 ≤ i + j → varX ^ i * varY ^ j ∈ SubQuadSubalgebra := by
    intro i j hij
    rw [mem_subQuadSubalgebra_iff, coeff_varX_pow_mul_varY_pow, coeff_varX_pow_mul_varY_pow]
    refine ⟨?_, ?_⟩
    · split_ifs with h
      · exfalso
        have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
        have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h
        simp [e₀, e₁] at h0 h1
        omega
      · rfl
    · split_ifs with h
      · exfalso
        have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
        have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h
        simp [e₀, e₁] at h0 h1
        omega
      · rfl
  simp only [subQuadGenFinset, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa using hcheck 2 0 (by omega)
  · simpa using hcheck 1 1 (by omega)
  · simpa using hcheck 0 2 (by omega)
  · simpa using hcheck 3 0 (by omega)
  · simpa using hcheck 2 1 (by omega)
  · simpa using hcheck 1 2 (by omega)
  · simpa using hcheck 0 3 (by omega)

lemma varX_pow_mul_varY_pow_mem_adjoin :
    ∀ n i j : ℕ, i + j = n → 2 ≤ n →
      varX ^ i * varY ^ j ∈ Algebra.adjoin ℚ (subQuadGenFinset : Set MvQ2) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro i j hsum h2
    have hmem : ∀ g ∈ subQuadGenFinset, g ∈ Algebra.adjoin ℚ (subQuadGenFinset : Set MvQ2) :=
      fun g hg => Algebra.subset_adjoin hg
    by_cases hn3 : n ≤ 3
    · have hi_le : i ≤ n := by omega
      interval_cases n
      · interval_cases i
        · have hj : j = 2 := by omega
          subst hj; simpa using hmem (varY ^ 2) (by simp [subQuadGenFinset])
        · have hj : j = 1 := by omega
          subst hj; simpa using hmem (varX * varY) (by simp [subQuadGenFinset])
        · have hj : j = 0 := by omega
          subst hj; simpa using hmem (varX ^ 2) (by simp [subQuadGenFinset])
      · interval_cases i
        · have hj : j = 3 := by omega
          subst hj; simpa using hmem (varY ^ 3) (by simp [subQuadGenFinset])
        · have hj : j = 2 := by omega
          subst hj; simpa using hmem (varX * varY ^ 2) (by simp [subQuadGenFinset])
        · have hj : j = 1 := by omega
          subst hj; simpa using hmem (varX ^ 2 * varY) (by simp [subQuadGenFinset])
        · have hj : j = 0 := by omega
          subst hj; simpa using hmem (varX ^ 3) (by simp [subQuadGenFinset])
    · by_cases hi2 : 2 ≤ i
      · have hsplit : varX ^ i * varY ^ j = (varX ^ 2) * (varX ^ (i - 2) * varY ^ j) := by
          have hexp : 2 + (i - 2) = i := by omega
          rw [← mul_assoc, ← pow_add, hexp]
        rw [hsplit]
        exact Subalgebra.mul_mem _
          (hmem (varX ^ 2) (by simp [subQuadGenFinset]))
          (ih (n - 2) (by omega) (i - 2) j (by omega) (by omega))
      · have hj2 : 2 ≤ j := by omega
        have hsplit : varX ^ i * varY ^ j = (varX ^ i * varY ^ (j - 2)) * (varY ^ 2) := by
          have hexp : (j - 2) + 2 = j := by omega
          rw [mul_assoc, ← pow_add, hexp]
        rw [hsplit]
        exact Subalgebra.mul_mem _
          (ih (n - 2) (by omega) i (j - 2) (by omega) (by omega))
          (hmem (varY ^ 2) (by simp [subQuadGenFinset]))

/-- `SubQuadSubalgebra` is generated as a `ℚ`-algebra by the 7 monomials of degrees `2` and `3`. -/
theorem subQuadSubalgebra_eq_adjoin :
    Algebra.adjoin ℚ (subQuadGenFinset : Set MvQ2) = SubQuadSubalgebra := by
  apply le_antisymm (Algebra.adjoin_le subQuadGenFinset_subset)
  intro p hp
  rw [MvPolynomial.as_sum p]
  apply Subalgebra.sum_mem
  intro m _
  by_cases h0 : m 0 + m 1 = 0
  · rw [fin2_finsupp_eq_zero_of_sum_eq_zero h0]
    simpa [MvPolynomial.monomial_zero'] using
      (Algebra.adjoin ℚ (subQuadGenFinset : Set MvQ2)).algebraMap_mem (p.coeff 0)
  · by_cases h1 : m 0 + m 1 = 1
    · rcases fin2_finsupp_eq_of_sum_eq_one h1 with rfl | rfl
      · rw [hp.1, MvPolynomial.monomial_zero]
        exact (Algebra.adjoin ℚ (subQuadGenFinset : Set MvQ2)).zero_mem
      · rw [hp.2, MvPolynomial.monomial_zero]
        exact (Algebra.adjoin ℚ (subQuadGenFinset : Set MvQ2)).zero_mem
    · have h2 : 2 ≤ m 0 + m 1 := by omega
      have hmon : MvPolynomial.monomial m (p.coeff m) =
          MvPolynomial.C (p.coeff m) * (varX ^ (m 0) * varY ^ (m 1)) := by
        have hx : varX ^ (m 0) = MvPolynomial.monomial (m 0 • e₀) (1 : ℚ) := by
          rw [varX, MvPolynomial.X_pow_eq_monomial, single_zero_eq_smul]
        have hy : varY ^ (m 1) = MvPolynomial.monomial (m 1 • e₁) (1 : ℚ) := by
          rw [varY, MvPolynomial.X_pow_eq_monomial, single_one_eq_smul]
        rw [hx, hy, MvPolynomial.monomial_mul_monomial, one_mul, ← fin2_finsupp_decomp m,
          MvPolynomial.C_mul_monomial, mul_one]
      rw [hmon]
      exact Subalgebra.mul_mem _
        ((Algebra.adjoin ℚ (subQuadGenFinset : Set MvQ2)).algebraMap_mem _)
        (varX_pow_mul_varY_pow_mem_adjoin (m 0 + m 1) (m 0) (m 1) rfl h2)

instance instFiniteTypeSubQuadSubalgebra : Algebra.FiniteType ℚ SubQuadSubalgebra :=
  Algebra.FiniteType.mk ((Subalgebra.fg_top SubQuadSubalgebra).mpr
    (Subalgebra.fg_def.mpr ⟨(subQuadGenFinset : Set MvQ2), subQuadGenFinset.finite_toSet,
      subQuadSubalgebra_eq_adjoin⟩))

/-- `SubQuadSubalgebra` is a Noetherian domain by Hilbert's Basis Theorem. -/
instance instIsNoetherianRingSubQuadSubalgebra : IsNoetherianRing SubQuadSubalgebra :=
  Algebra.FiniteType.isNoetherianRing ℚ SubQuadSubalgebra

/-- Clean ring wrapper around `SubQuadSubalgebra` preventing `OreLocalization` /
`AddMonoidAlgebra` ring-instance diamonds when localizing and applying `ModuleCat` `Ext` depth. -/
@[ext]
structure SubQuadBase where
  elem : SubQuadSubalgebra

namespace SubQuadBase

instance : Zero SubQuadBase := ⟨⟨0⟩⟩
instance : One SubQuadBase := ⟨⟨1⟩⟩
instance : Add SubQuadBase := ⟨fun a b => ⟨a.1 + b.1⟩⟩
instance : Neg SubQuadBase := ⟨fun a => ⟨-a.1⟩⟩
instance : Sub SubQuadBase := ⟨fun a b => ⟨a.1 - b.1⟩⟩
instance : Mul SubQuadBase := ⟨fun a b => ⟨a.1 * b.1⟩⟩
instance : NatCast SubQuadBase := ⟨fun n => ⟨n⟩⟩
instance : IntCast SubQuadBase := ⟨fun n => ⟨n⟩⟩
instance : Pow SubQuadBase ℕ := ⟨fun a n => ⟨a.1 ^ n⟩⟩
instance : SMul ℕ SubQuadBase := ⟨fun n a => ⟨n • a.1⟩⟩
instance : SMul ℤ SubQuadBase := ⟨fun n a => ⟨n • a.1⟩⟩

lemma elem_injective : Function.Injective SubQuadBase.elem :=
  fun _ _ => SubQuadBase.ext

instance instCommRing : CommRing SubQuadBase :=
  elem_injective.commRing _ rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ => rfl) (fun _ => rfl)

/-- Canonical ring isomorphism `SubQuadBase ≃+* SubQuadSubalgebra`. -/
def equivAlg : SubQuadBase ≃+* SubQuadSubalgebra where
  toFun := SubQuadBase.elem
  invFun x := ⟨x⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- Underlying polynomial in `ℚ[X, Y]` of an element of `SubQuadBase`. -/
def toMv (x : SubQuadBase) : MvQ2 := x.elem.1

/-- Ring embedding `SubQuadBase ↪+* ℚ[X, Y]`. -/
def toMvHom : SubQuadBase →+* MvQ2 :=
  SubQuadSubalgebra.val.toRingHom.comp equivAlg.toRingHom

lemma toMvHom_injective : Function.Injective toMvHom :=
  Subtype.val_injective.comp elem_injective

instance instIsDomain : IsDomain SubQuadBase :=
  Function.Injective.isDomain toMvHom toMvHom_injective

instance instIsNoetherianRing : IsNoetherianRing SubQuadBase :=
  isNoetherianRing_of_ringEquiv SubQuadSubalgebra equivAlg.symm

end SubQuadBase

/-- Constant-term evaluation homomorphism `SubQuadBase →+* ℚ`. -/
def subQuadConstHom : SubQuadBase →+* ℚ :=
  (MvPolynomial.constantCoeff : MvQ2 →+* ℚ).comp SubQuadBase.toMvHom

lemma subQuadConstHom_surjective : Function.Surjective subQuadConstHom := by
  intro q
  refine ⟨⟨⟨MvPolynomial.C q, SubQuadSubalgebra.algebraMap_mem q⟩⟩, ?_⟩
  simp [subQuadConstHom, SubQuadBase.toMvHom, SubQuadBase.equivAlg]

/-- The origin maximal ideal `m₀ = {p ∈ ℚ + (X, Y)² | p(0, 0) = 0}` in `SubQuadBase`. -/
def subQuadOriginIdeal : Ideal SubQuadBase :=
  RingHom.ker subQuadConstHom

@[simp]
lemma mem_subQuadOriginIdeal_iff {p : SubQuadBase} :
    p ∈ subQuadOriginIdeal ↔ MvPolynomial.constantCoeff p.toMv = 0 :=
  Iff.rfl

theorem subQuadOriginIdeal_isMaximal : subQuadOriginIdeal.IsMaximal :=
  RingHom.ker_isMaximal_of_surjective subQuadConstHom subQuadConstHom_surjective

instance instIsPrimeSubQuadOriginIdeal : subQuadOriginIdeal.IsPrime :=
  subQuadOriginIdeal_isMaximal.isPrime

/-- The localized sub-quadratic local ring `R = (ℚ + (X, Y)²)_(X, Y)²`. -/
abbrev SubQuadLocalRing : Type :=
  Localization.AtPrime subQuadOriginIdeal

lemma subQuadPrimeCompl_le_nonZeroDivisors :
    subQuadOriginIdeal.primeCompl ≤ nonZeroDivisors SubQuadBase := by
  intro q hq
  rw [mem_nonZeroDivisors_iff_ne_zero]
  intro h0
  apply hq
  change MvPolynomial.constantCoeff q.toMv = 0
  rw [h0]
  exact map_zero subQuadConstHom

instance instIsDomainSubQuadLocalRing : IsDomain SubQuadLocalRing :=
  IsLocalization.isDomain_of_le_nonZeroDivisors SubQuadLocalRing
    subQuadPrimeCompl_le_nonZeroDivisors

instance instIsNoetherianRingSubQuadLocalRing : IsNoetherianRing SubQuadLocalRing :=
  IsLocalization.isNoetherianRing subQuadOriginIdeal.primeCompl SubQuadLocalRing inferInstance

/-- Base embedding `SubQuadBase →+* FractionRing (MvPolynomial (Fin 2) ℚ)`. -/
def subQuadBaseToFrac : SubQuadBase →+* FractionRing MvQ2 :=
  (algebraMap MvQ2 (FractionRing MvQ2)).comp SubQuadBase.toMvHom

lemma isUnit_subQuadBaseToFrac_of_primeCompl (q : subQuadOriginIdeal.primeCompl) :
    IsUnit (subQuadBaseToFrac q.1) := by
  apply IsUnit.mk0
  intro h0
  have hq0 : q.1.toMv = 0 :=
    IsFractionRing.injective MvQ2 (FractionRing MvQ2) (h0.trans (map_zero _).symm)
  apply q.2
  change MvPolynomial.constantCoeff q.1.toMv = 0
  rw [hq0, map_zero]

/-- Canonical ring embedding `SubQuadLocalRing ↪+* FractionRing (MvPolynomial (Fin 2) ℚ)`. -/
def subQuadToFrac : SubQuadLocalRing →+* FractionRing MvQ2 :=
  IsLocalization.lift isUnit_subQuadBaseToFrac_of_primeCompl

lemma subQuadToFrac_algebraMap (p : SubQuadBase) :
    subQuadToFrac (algebraMap SubQuadBase SubQuadLocalRing p) =
      algebraMap MvQ2 (FractionRing MvQ2) p.toMv :=
  IsLocalization.lift_eq isUnit_subQuadBaseToFrac_of_primeCompl p

lemma subQuadToFrac_mk' (p : SubQuadBase) (q : subQuadOriginIdeal.primeCompl) :
    subQuadToFrac (IsLocalization.mk' SubQuadLocalRing p q) =
      algebraMap MvQ2 (FractionRing MvQ2) p.toMv /
        algebraMap MvQ2 (FractionRing MvQ2) q.1.toMv := by
  unfold subQuadToFrac
  rw [IsLocalization.lift_mk'_spec]
  have hq : algebraMap MvQ2 (FractionRing MvQ2) q.1.toMv ≠ 0 :=
    (isUnit_subQuadBaseToFrac_of_primeCompl q).ne_zero
  change algebraMap MvQ2 (FractionRing MvQ2) p.toMv =
    algebraMap MvQ2 (FractionRing MvQ2) q.1.toMv *
      (algebraMap MvQ2 (FractionRing MvQ2) p.toMv /
        algebraMap MvQ2 (FractionRing MvQ2) q.1.toMv)
  exact (mul_div_cancel₀ _ hq).symm

theorem subQuadToFrac_injective : Function.Injective subQuadToFrac := by
  rw [RingHom.injective_iff_ker_eq_bot, Submodule.eq_bot_iff]
  intro r hr
  obtain ⟨⟨p, q⟩, rfl⟩ := IsLocalization.mk'_surjective subQuadOriginIdeal.primeCompl r
  rw [RingHom.mem_ker, subQuadToFrac_mk'] at hr
  have hq : algebraMap MvQ2 (FractionRing MvQ2) q.1.toMv ≠ 0 :=
    (isUnit_subQuadBaseToFrac_of_primeCompl q).ne_zero
  have hp_frac : algebraMap MvQ2 (FractionRing MvQ2) p.toMv = 0 :=
    (div_eq_zero_iff.mp hr).resolve_right hq
  have hp_mv : p.toMv = 0 :=
    IsFractionRing.injective MvQ2 (FractionRing MvQ2) (hp_frac.trans (map_zero _).symm)
  have hp0 : p = 0 := SubQuadBase.toMvHom_injective (hp_mv.trans (map_zero _).symm)
  change IsLocalization.mk' SubQuadLocalRing p q = 0
  rw [hp0, IsLocalization.mk'_zero]

lemma coeff_e₀_varX_mul (q : MvQ2) :
    (varX * q).coeff e₀ = MvPolynomial.constantCoeff q := by
  change (MvPolynomial.X (0 : Fin 2) * q).coeff e₀ = MvPolynomial.constantCoeff q
  rw [MvPolynomial.coeff_X_mul']
  have hmem : (0 : Fin 2) ∈ e₀.support := by simp [e₀]
  have hsub : e₀ - Finsupp.single (0 : Fin 2) 1 = 0 := tsub_self e₀
  split_ifs
  rw [hsub]
  rfl

lemma coeff_e₁_varX_mul (q : MvQ2) :
    (varX * q).coeff e₁ = 0 := by
  change (MvPolynomial.X (0 : Fin 2) * q).coeff e₁ = 0
  rw [MvPolynomial.coeff_X_mul']
  have hnot : (0 : Fin 2) ∉ e₁.support := by simp [e₁]
  simp [hnot]

/-- **Proposition 3.2 (`X ∉ R`)**: The linear coordinate `X` does not belong to `SubQuadLocalRing`
inside `FractionRing (ℚ[X, Y])`. -/
theorem varX_notMem_range_subQuadToFrac :
    algebraMap MvQ2 (FractionRing MvQ2) varX ∉ Set.range subQuadToFrac := by
  rintro ⟨r, hr⟩
  obtain ⟨⟨p, q⟩, rfl⟩ := IsLocalization.mk'_surjective subQuadOriginIdeal.primeCompl r
  rw [subQuadToFrac_mk'] at hr
  have hq : algebraMap MvQ2 (FractionRing MvQ2) q.1.toMv ≠ 0 :=
    (isUnit_subQuadBaseToFrac_of_primeCompl q).ne_zero
  have hmul : algebraMap MvQ2 (FractionRing MvQ2) p.toMv =
      algebraMap MvQ2 (FractionRing MvQ2) (varX * q.1.toMv) := by
    rw [map_mul]
    exact (div_eq_iff hq).mp hr
  have hpq : p.toMv = varX * q.1.toMv :=
    IsFractionRing.injective MvQ2 (FractionRing MvQ2) hmul
  have hc0 : p.toMv.coeff e₀ = MvPolynomial.constantCoeff q.1.toMv := by
    rw [hpq, coeff_e₀_varX_mul]
  have hp0 : p.toMv.coeff e₀ = 0 := p.elem.2.1
  rw [hp0] at hc0
  apply q.2
  change MvPolynomial.constantCoeff q.1.toMv = 0
  exact hc0.symm

lemma varX_mul_mem_subQuadOriginIdeal {p : SubQuadBase} (hp : p ∈ subQuadOriginIdeal) :
    varX * p.toMv ∈ SubQuadSubalgebra ∧
      MvPolynomial.constantCoeff (varX * p.toMv) = 0 := by
  rw [mem_subQuadOriginIdeal_iff] at hp
  refine ⟨⟨?_, coeff_e₁_varX_mul p.toMv⟩, ?_⟩
  · rw [coeff_e₀_varX_mul, hp]
  · rw [map_mul, hp, mul_zero]

/-- **Proposition 3.2 (`X • m ⊆ R`)**: Multiplying any element of the maximal ideal of
`SubQuadLocalRing` by `X` lands back inside `SubQuadLocalRing`. -/
theorem exists_subQuadLocal_eq_varX_mul (t : SubQuadLocalRing)
    (ht : t ∈ IsLocalRing.maximalIdeal SubQuadLocalRing) :
    ∃ w : SubQuadLocalRing,
      subQuadToFrac w = algebraMap MvQ2 (FractionRing MvQ2) varX * subQuadToFrac t := by
  obtain ⟨⟨p, q⟩, rfl⟩ := IsLocalization.mk'_surjective subQuadOriginIdeal.primeCompl t
  rw [IsLocalization.AtPrime.mk'_mem_maximal_iff SubQuadLocalRing subQuadOriginIdeal] at ht
  have hxp := varX_mul_mem_subQuadOriginIdeal ht
  let xp : SubQuadBase := ⟨⟨varX * p.toMv, hxp.1⟩⟩
  refine ⟨IsLocalization.mk' SubQuadLocalRing xp q, ?_⟩
  rw [subQuadToFrac_mk', subQuadToFrac_mk']
  change algebraMap MvQ2 (FractionRing MvQ2) (varX * p.toMv) /
      algebraMap MvQ2 (FractionRing MvQ2) q.1.toMv = _
  rw [map_mul, mul_div_assoc]

/-- Generator `a = X²` in `SubQuadLocalRing`. -/
def subQuadA : SubQuadLocalRing :=
  algebraMap SubQuadBase SubQuadLocalRing
    ⟨⟨varX ^ 2, subQuadGenFinset_subset (by simp [subQuadGenFinset])⟩⟩

/-- Generator `b = Y²` in `SubQuadLocalRing`. -/
def subQuadB : SubQuadLocalRing :=
  algebraMap SubQuadBase SubQuadLocalRing
    ⟨⟨varY ^ 2, subQuadGenFinset_subset (by simp [subQuadGenFinset])⟩⟩

/-- Sum `c = X² + Y²` in `SubQuadLocalRing`. -/
def subQuadC : SubQuadLocalRing :=
  subQuadA + subQuadB

lemma subQuadA_add_subQuadB : subQuadA + subQuadB = subQuadC :=
  rfl

lemma constantCoeff_varX : MvPolynomial.constantCoeff varX = 0 := by
  simp [varX]

lemma constantCoeff_varY : MvPolynomial.constantCoeff varY = 0 := by
  simp [varY]

lemma subQuadA_mem_maximalIdeal :
    subQuadA ∈ IsLocalRing.maximalIdeal SubQuadLocalRing := by
  rw [subQuadA, IsLocalization.AtPrime.to_map_mem_maximal_iff SubQuadLocalRing subQuadOriginIdeal,
    mem_subQuadOriginIdeal_iff]
  change MvPolynomial.constantCoeff (varX ^ 2) = 0
  simp [constantCoeff_varX]

lemma subQuadB_mem_maximalIdeal :
    subQuadB ∈ IsLocalRing.maximalIdeal SubQuadLocalRing := by
  rw [subQuadB, IsLocalization.AtPrime.to_map_mem_maximal_iff SubQuadLocalRing subQuadOriginIdeal,
    mem_subQuadOriginIdeal_iff]
  change MvPolynomial.constantCoeff (varY ^ 2) = 0
  simp [constantCoeff_varY]

lemma subQuadC_mem_maximalIdeal :
    subQuadC ∈ IsLocalRing.maximalIdeal SubQuadLocalRing :=
  (IsLocalRing.maximalIdeal SubQuadLocalRing).add_mem
    subQuadA_mem_maximalIdeal subQuadB_mem_maximalIdeal

lemma varX_sq_ne_zero : (varX ^ 2 : MvQ2) ≠ 0 := by
  intro h
  have hc : (varX ^ 2 : MvQ2).coeff (2 • e₀) = 0 := by rw [h]; simp
  have hc1 := coeff_varX_pow_mul_varY_pow 2 0 (2 • e₀)
  simp only [pow_zero, mul_one, zero_smul, add_zero, ↓reduceIte] at hc1
  exact one_ne_zero (hc1.symm.trans hc)

lemma varY_sq_ne_zero : (varY ^ 2 : MvQ2) ≠ 0 := by
  intro h
  have hc : (varY ^ 2 : MvQ2).coeff (2 • e₁) = 0 := by rw [h]; simp
  have hc1 := coeff_varX_pow_mul_varY_pow 0 2 (2 • e₁)
  simp only [pow_zero, one_mul, zero_smul, zero_add, ↓reduceIte] at hc1
  exact one_ne_zero (hc1.symm.trans hc)

lemma varX_sq_add_varY_sq_ne_zero : (varX ^ 2 + varY ^ 2 : MvQ2) ≠ 0 := by
  intro h
  have hc : (varX ^ 2 + varY ^ 2 : MvQ2).coeff (2 • e₀) = 0 := by rw [h]; simp
  have hx := coeff_varX_pow_mul_varY_pow 2 0 (2 • e₀)
  simp only [pow_zero, mul_one, zero_smul, add_zero, ↓reduceIte] at hx
  have hy := coeff_varX_pow_mul_varY_pow 0 2 (2 • e₀)
  have hne : (0 : ℕ) • e₀ + 2 • e₁ ≠ 2 • e₀ := by
    intro heq
    have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
    simp [e₀, e₁] at h0
  simp only [pow_zero, one_mul] at hy
  split_ifs at hy with hcond
  · exact False.elim (hne hcond)
  · have hadd : (varX ^ 2 + varY ^ 2 : MvQ2).coeff (2 • e₀) =
        (varX ^ 2 : MvQ2).coeff (2 • e₀) + (varY ^ 2 : MvQ2).coeff (2 • e₀) := by simp
    rw [hadd, hx, hy, add_zero] at hc
    exact one_ne_zero hc

lemma subQuadA_ne_zero : subQuadA ≠ 0 := by
  intro h
  have hf := congrArg subQuadToFrac h
  rw [map_zero, subQuadA, subQuadToFrac_algebraMap] at hf
  exact varX_sq_ne_zero
    (IsFractionRing.injective MvQ2 (FractionRing MvQ2) (hf.trans (map_zero _).symm))

lemma subQuadB_ne_zero : subQuadB ≠ 0 := by
  intro h
  have hf := congrArg subQuadToFrac h
  rw [map_zero, subQuadB, subQuadToFrac_algebraMap] at hf
  exact varY_sq_ne_zero
    (IsFractionRing.injective MvQ2 (FractionRing MvQ2) (hf.trans (map_zero _).symm))

lemma subQuadC_ne_zero : subQuadC ≠ 0 := by
  intro h
  have hf := congrArg subQuadToFrac h
  rw [map_zero, subQuadC, map_add, subQuadA, subQuadB, subQuadToFrac_algebraMap,
    subQuadToFrac_algebraMap] at hf
  change algebraMap MvQ2 (FractionRing MvQ2) (varX ^ 2) +
      algebraMap MvQ2 (FractionRing MvQ2) (varY ^ 2) = 0 at hf
  rw [← map_add] at hf
  exact varX_sq_add_varY_sq_ne_zero
    (IsFractionRing.injective MvQ2 (FractionRing MvQ2) (hf.trans (map_zero _).symm))

/-- `SubQuadLocalRing` is positive-dimensional (`maximalIdeal ≠ ⊥`). -/
theorem subQuadMaximalIdeal_ne_bot :
    IsLocalRing.maximalIdeal SubQuadLocalRing ≠ ⊥ := by
  rw [Submodule.ne_bot_iff]
  exact ⟨subQuadA, subQuadA_mem_maximalIdeal, subQuadA_ne_zero⟩

/-- Every nonzero `p ∈ ℚ[X, Y]` vanishing at `(0, 0)` admits a prime factor in `ℚ[X, Y]` vanishing
at `(0, 0)`. -/
lemma exists_prime_factor_constantCoeff_zero {p : MvQ2} (hp0 : p ≠ 0)
    (hc0 : MvPolynomial.constantCoeff p = 0) :
    ∃ π : MvQ2, Prime π ∧ π ∣ p ∧ MvPolynomial.constantCoeff π = 0 := by
  rcases UniqueFactorizationMonoid.factors_prod hp0 with ⟨u, hu⟩
  have hprod : MvPolynomial.constantCoeff (UniqueFactorizationMonoid.factors p).prod *
      MvPolynomial.constantCoeff (u : MvQ2) = 0 := by
    rw [← map_mul, hu, hc0]
  have hu_ne : MvPolynomial.constantCoeff (u : MvQ2) ≠ 0 :=
    (u.map (MvPolynomial.constantCoeff : MvQ2 →+* ℚ).toMonoidHom).isUnit.ne_zero
  have hmap_prod :
      ((UniqueFactorizationMonoid.factors p).map
        (MvPolynomial.constantCoeff : MvQ2 →+* ℚ)).prod = 0 := by
    rw [← map_multiset_prod]
    exact (mul_eq_zero.mp hprod).resolve_right hu_ne
  rw [Multiset.prod_eq_zero_iff, Multiset.mem_map] at hmap_prod
  rcases hmap_prod with ⟨π, hπ_mem, hπ_zero⟩
  have hπ_irr : Irreducible π := UniqueFactorizationMonoid.irreducible_of_factor π hπ_mem
  refine ⟨π, UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ_irr, ?_, hπ_zero⟩
  exact dvd_trans (Multiset.dvd_prod hπ_mem) ⟨u, hu.symm⟩

/-- No element of `ℚ[X, Y]` vanishing at `(0, 0)` divides both `X` and `Y`. -/
lemma not_common_divisor_varX_varY_of_constantCoeff_zero {π : MvQ2}
    (hc0 : MvPolynomial.constantCoeff π = 0) (hx : π ∣ varX) (hy : π ∣ varY) : False := by
  rcases hx with ⟨f, hf⟩
  rcases hy with ⟨g, hg⟩
  let φX : MvQ2 →+* ℚ[X] := MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 0]
  let φY : MvQ2 →+* ℚ[X] := MvPolynomial.eval₂Hom Polynomial.C ![0, Polynomial.X]
  have hconst_eq_X : ∀ q : MvQ2, (φX q).eval 0 = MvPolynomial.constantCoeff q := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a => simp [φX]
    | add q₁ q₂ h₁ h₂ => simp [map_add, h₁, h₂]
    | mul_X q' i ih =>
      fin_cases i <;> simp [φX, map_mul]
  have hconst_eq_Y : ∀ q : MvQ2, (φY q).eval 0 = MvPolynomial.constantCoeff q := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a => simp [φY]
    | add q₁ q₂ h₁ h₂ => simp [map_add, h₁, h₂]
    | mul_X q' i ih =>
      fin_cases i <;> simp [φY, map_mul]
  have hT : (Polynomial.X : ℚ[X]) = φX π * φX f := by
    simpa [φX, varX, map_mul] using congrArg φX hf
  have hπ0 : φX π ≠ 0 := left_ne_zero_of_mul (hT ▸ Polynomial.X_ne_zero)
  have hf0 : φX f ≠ 0 := right_ne_zero_of_mul (hT ▸ Polynomial.X_ne_zero)
  have hdeg_sum : (φX π).natDegree + (φX f).natDegree = 1 := by
    have hd := congrArg Polynomial.natDegree hT
    rw [Polynomial.natDegree_X, Polynomial.natDegree_mul hπ0 hf0] at hd
    exact hd.symm
  have hdeg_π : (φX π).natDegree ≠ 0 := by
    intro hd0
    have hC := Polynomial.eq_C_of_natDegree_eq_zero hd0
    have hev : (φX π).eval 0 = 0 := (hconst_eq_X π).trans hc0
    rw [hC, Polynomial.eval_C] at hev
    rw [hev, map_zero] at hC
    exact hπ0 hC
  have hdeg_f : (φX f).natDegree = 0 := by omega
  have hf_const_ne : MvPolynomial.constantCoeff f ≠ 0 := by
    rw [← hconst_eq_X f]
    have hC := Polynomial.eq_C_of_natDegree_eq_zero hdeg_f
    rw [hC, Polynomial.eval_C]
    intro hc
    rw [hc, map_zero] at hC
    exact hf0 hC
  have hcross : varY * f = varX * g := by
    calc
      varY * f = (π * g) * f := by rw [hg]
      _ = (π * f) * g := by ring
      _ = varX * g := by rw [← hf]
  have hYcross := congrArg φY hcross
  simp only [map_mul, φY, varX, varY, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero,
    Matrix.cons_val_one, zero_mul] at hYcross
  have hφYf_zero : φY f = 0 :=
    (mul_eq_zero.mp hYcross).resolve_left Polynomial.X_ne_zero
  have hf_const_zero : MvPolynomial.constantCoeff f = 0 := by
    rw [← hconst_eq_Y f, hφYf_zero, Polynomial.eval_zero]
  exact hf_const_ne hf_const_zero

/-- **Proposition 3.2 (Pairwise Relative Primality)**: In `SubQuadLocalRing`, `a = X²`, `b = Y²`,
and `c = X² + Y²` share no common nonunit divisors in pairs (`IsRelPrime`). -/
theorem subQuad_pairwise_isRelPrime :
    IsRelPrime subQuadA subQuadB ∧
      IsRelPrime subQuadA subQuadC ∧
      IsRelPrime subQuadB subQuadC := by
  have hab : IsRelPrime subQuadA subQuadB := by
    intro d hda hdb
    by_contra hd_not_unit
    have hd_mem : d ∈ IsLocalRing.maximalIdeal SubQuadLocalRing := by
      by_contra hnot
      exact hd_not_unit (IsLocalRing.notMem_maximalIdeal.mp hnot)
    obtain ⟨⟨p₁, q₁⟩, rfl⟩ := IsLocalization.mk'_surjective subQuadOriginIdeal.primeCompl d
    rw [IsLocalization.AtPrime.mk'_mem_maximal_iff SubQuadLocalRing subQuadOriginIdeal,
      mem_subQuadOriginIdeal_iff] at hd_mem
    rcases hda with ⟨u₁, hu₁⟩
    rcases hdb with ⟨u₂, hu₂⟩
    obtain ⟨⟨p₂, q₂⟩, rfl⟩ := IsLocalization.mk'_surjective subQuadOriginIdeal.primeCompl u₁
    obtain ⟨⟨p₃, q₃⟩, rfl⟩ := IsLocalization.mk'_surjective subQuadOriginIdeal.primeCompl u₂
    have hfrac₁ := congrArg subQuadToFrac hu₁
    have hfrac₂ := congrArg subQuadToFrac hu₂
    rw [subQuadA, subQuadToFrac_algebraMap, map_mul, subQuadToFrac_mk', subQuadToFrac_mk',
      div_mul_div_comm] at hfrac₁
    rw [subQuadB, subQuadToFrac_algebraMap, map_mul, subQuadToFrac_mk', subQuadToFrac_mk',
      div_mul_div_comm] at hfrac₂
    have hq₁ : algebraMap MvQ2 (FractionRing MvQ2) q₁.1.toMv ≠ 0 :=
      (isUnit_subQuadBaseToFrac_of_primeCompl q₁).ne_zero
    have hq₂ : algebraMap MvQ2 (FractionRing MvQ2) q₂.1.toMv ≠ 0 :=
      (isUnit_subQuadBaseToFrac_of_primeCompl q₂).ne_zero
    have hq₃ : algebraMap MvQ2 (FractionRing MvQ2) q₃.1.toMv ≠ 0 :=
      (isUnit_subQuadBaseToFrac_of_primeCompl q₃).ne_zero
    have heq₁ : varX ^ 2 * (q₁.1.toMv * q₂.1.toMv) = p₁.toMv * p₂.toMv := by
      apply IsFractionRing.injective MvQ2 (FractionRing MvQ2)
      simp only [map_mul]
      exact (eq_div_iff (mul_ne_zero hq₁ hq₂)).mp hfrac₁
    have heq₂ : varY ^ 2 * (q₁.1.toMv * q₃.1.toMv) = p₁.toMv * p₃.toMv := by
      apply IsFractionRing.injective MvQ2 (FractionRing MvQ2)
      simp only [map_mul]
      exact (eq_div_iff (mul_ne_zero hq₁ hq₃)).mp hfrac₂
    have hp₁_ne : p₁.toMv ≠ 0 := by
      intro hp0
      rw [hp0, zero_mul] at heq₁
      have hq10 : q₁.1.toMv ≠ 0 := fun h => q₁.2 (by
        change MvPolynomial.constantCoeff q₁.1.toMv = 0; rw [h, map_zero])
      have hq20 : q₂.1.toMv ≠ 0 := fun h => q₂.2 (by
        change MvPolynomial.constantCoeff q₂.1.toMv = 0; rw [h, map_zero])
      exact mul_ne_zero varX_sq_ne_zero (mul_ne_zero hq10 hq20) heq₁
    rcases exists_prime_factor_constantCoeff_zero hp₁_ne hd_mem with ⟨π, hπ_prime, hπ_dvd, hπ_c0⟩
    have hnot_dvd_compl : ∀ q : subQuadOriginIdeal.primeCompl, ¬ (π ∣ q.1.toMv) := by
      rintro q ⟨k, hk⟩
      apply q.2
      change MvPolynomial.constantCoeff q.1.toMv = 0
      rw [hk, map_mul, hπ_c0, zero_mul]
    have hπ_dvd_X : π ∣ varX := by
      have hdvd₁ : π ∣ varX ^ 2 * (q₁.1.toMv * q₂.1.toMv) :=
        dvd_trans hπ_dvd ⟨p₂.toMv, heq₁⟩
      rcases hπ_prime.dvd_or_dvd hdvd₁ with hX2 | hqq
      · exact hπ_prime.dvd_of_dvd_pow hX2
      · rcases hπ_prime.dvd_or_dvd hqq with h1 | h2
        · exact False.elim (hnot_dvd_compl q₁ h1)
        · exact False.elim (hnot_dvd_compl q₂ h2)
    have hπ_dvd_Y : π ∣ varY := by
      have hdvd₂ : π ∣ varY ^ 2 * (q₁.1.toMv * q₃.1.toMv) :=
        dvd_trans hπ_dvd ⟨p₃.toMv, heq₂⟩
      rcases hπ_prime.dvd_or_dvd hdvd₂ with hY2 | hqq
      · exact hπ_prime.dvd_of_dvd_pow hY2
      · rcases hπ_prime.dvd_or_dvd hqq with h1 | h3
        · exact False.elim (hnot_dvd_compl q₁ h1)
        · exact False.elim (hnot_dvd_compl q₃ h3)
    exact not_common_divisor_varX_varY_of_constantCoeff_zero hπ_c0 hπ_dvd_X hπ_dvd_Y
  refine ⟨hab, ?_, ?_⟩
  · intro d hda hdc
    have hdb : d ∣ subQuadB := by
      have hsub : subQuadC - subQuadA = subQuadB := add_sub_cancel_left subQuadA subQuadB
      rw [← hsub]
      exact dvd_sub hdc hda
    exact hab hda hdb
  · intro d hdb hdc
    have hda : d ∣ subQuadA := by
      have hsub : subQuadC - subQuadB = subQuadA := add_sub_cancel_right subQuadA subQuadB
      rw [← hsub]
      exact dvd_sub hdc hdb
    exact hab hda hdb

/-- Piecewise non-interpolable jet `D(t) = X t²` (`t ∈ m`), `0` (`t ∉ m`) on `SubQuadLocalRing`. -/
def subQuadJet (t : SubQuadLocalRing) : SubQuadLocalRing :=
  if ht : t ∈ IsLocalRing.maximalIdeal SubQuadLocalRing then
    (exists_subQuadLocal_eq_varX_mul t ht).choose * t
  else 0

lemma subQuadToFrac_subQuadJet_of_mem {t : SubQuadLocalRing}
    (ht : t ∈ IsLocalRing.maximalIdeal SubQuadLocalRing) :
    subQuadToFrac (subQuadJet t) =
      algebraMap MvQ2 (FractionRing MvQ2) varX * (subQuadToFrac t) ^ 2 := by
  unfold subQuadJet
  split_ifs with h
  · rw [map_mul, (exists_subQuadLocal_eq_varX_mul t h).choose_spec]
    ring
  · exact False.elim (h ht)

lemma subQuadJet_of_notMem {t : SubQuadLocalRing}
    (ht : t ∉ IsLocalRing.maximalIdeal SubQuadLocalRing) :
    subQuadJet t = 0 := by
  simp [subQuadJet, ht]

/-- **Proposition 3.2 (`IsJet id`)**: `subQuadJet` is a global congruence-preserving `1`-jet on
`SubQuadLocalRing`. -/
theorem subQuadJet_isJet : IsJet id subQuadJet := by
  refine ⟨?_, ?_⟩
  · unfold subQuadJet
    split_ifs
    · simp
    · rfl
  · intro t s
    change (t - s) ∣ (subQuadJet t - subQuadJet s)
    by_cases ht : t ∈ IsLocalRing.maximalIdeal SubQuadLocalRing
    · by_cases hs : s ∈ IsLocalRing.maximalIdeal SubQuadLocalRing
      · have hts : t + s ∈ IsLocalRing.maximalIdeal SubQuadLocalRing :=
          (IsLocalRing.maximalIdeal SubQuadLocalRing).add_mem ht hs
        rcases exists_subQuadLocal_eq_varX_mul (t + s) hts with ⟨w, hw⟩
        refine ⟨w, ?_⟩
        apply subQuadToFrac_injective
        rw [map_sub, map_mul, subQuadToFrac_subQuadJet_of_mem ht,
          subQuadToFrac_subQuadJet_of_mem hs, hw, map_sub, map_add]
        ring
      · have hnot : t - s ∉ IsLocalRing.maximalIdeal SubQuadLocalRing := by
          intro hmem
          apply hs
          have hseq : s = t - (t - s) := by ring
          rw [hseq]
          exact (IsLocalRing.maximalIdeal SubQuadLocalRing).sub_mem ht hmem
        exact (IsLocalRing.notMem_maximalIdeal.mp hnot).dvd
    · by_cases hs : s ∈ IsLocalRing.maximalIdeal SubQuadLocalRing
      · have hnot : t - s ∉ IsLocalRing.maximalIdeal SubQuadLocalRing := by
          intro hmem
          apply ht
          have hteq : t = (t - s) + s := by ring
          rw [hteq]
          exact (IsLocalRing.maximalIdeal SubQuadLocalRing).add_mem hmem hs
        exact (IsLocalRing.notMem_maximalIdeal.mp hnot).dvd
      · rw [subQuadJet_of_notMem ht, subQuadJet_of_notMem hs, sub_self]
        exact dvd_zero _

/-- Exact Wronskian formula `W(D; a, c) = - a b c X` in `FractionRing (ℚ[X, Y])`. -/
theorem subQuad_wronskian_eq_neg_abc_mul_X :
    subQuadToFrac (wronskian subQuadJet subQuadA subQuadC) =
      -(subQuadToFrac (subQuadA * subQuadB * subQuadC) *
        algebraMap MvQ2 (FractionRing MvQ2) varX) := by
  unfold wronskian
  rw [map_sub, map_mul, map_mul,
    subQuadToFrac_subQuadJet_of_mem subQuadA_mem_maximalIdeal,
    subQuadToFrac_subQuadJet_of_mem subQuadC_mem_maximalIdeal]
  simp only [subQuadC, map_mul, map_add]
  ring

/-- **Proposition 3.2 (Failure of Product Wronskian Divisibility)**: Although `a, b, c` share no
common nonunit divisors in pairs and `subQuadJet` satisfies `IsJet id`, the product `a * b * c`
does not divide `wronskian subQuadJet a c` in `SubQuadLocalRing`. -/
theorem subQuad_not_abc_dvd_wronskian :
    ¬ (subQuadA * subQuadB * subQuadC ∣ wronskian subQuadJet subQuadA subQuadC) := by
  rintro ⟨r, hr⟩
  have hfrac := congrArg subQuadToFrac hr
  rw [subQuad_wronskian_eq_neg_abc_mul_X,
    map_mul subQuadToFrac (subQuadA * subQuadB * subQuadC) r] at hfrac
  have habc_ne : subQuadToFrac (subQuadA * subQuadB * subQuadC) ≠ 0 := by
    intro h0
    exact mul_ne_zero (mul_ne_zero subQuadA_ne_zero subQuadB_ne_zero) subQuadC_ne_zero
      (subQuadToFrac_injective (h0.trans (map_zero _).symm))
  have hrX : subQuadToFrac (-r) = algebraMap MvQ2 (FractionRing MvQ2) varX := by
    rw [map_neg]
    apply mul_left_cancel₀ habc_ne
    calc
      subQuadToFrac (subQuadA * subQuadB * subQuadC) * (-subQuadToFrac r)
        = -(subQuadToFrac (subQuadA * subQuadB * subQuadC) * subQuadToFrac r) := by ring
      _ = - -(subQuadToFrac (subQuadA * subQuadB * subQuadC) *
            algebraMap MvQ2 (FractionRing MvQ2) varX) := by rw [← hfrac]
      _ = subQuadToFrac (subQuadA * subQuadB * subQuadC) *
            algebraMap MvQ2 (FractionRing MvQ2) varX := by ring
  exact varX_notMem_range_subQuadToFrac ⟨-r, hrX⟩

/-- `subQuadJet` admits no polynomial interpolant over `SubQuadLocalRing` on `{0, a, c}`. -/
theorem subQuad_not_poly_interpolable :
    ¬ ∃ P : SubQuadLocalRing[X],
      P.eval 0 = 0 ∧ P.eval subQuadA = subQuadJet subQuadA ∧
        P.eval subQuadC = subQuadJet subQuadC := by
  intro hpoly
  have hcompat : Compatible subQuadA subQuadB (subQuadJet subQuadA) (subQuadJet subQuadC) :=
    compatTriple_of_isJet subQuadJet_isJet subQuadA subQuadB
  have hdvd := (three_site_poly_interp_iff subQuadA_ne_zero subQuadC_ne_zero hcompat).mpr hpoly
  exact subQuad_not_abc_dvd_wronskian hdvd

end SubQuadraticCounterexample

/-! ## Section 3: Depth-`≥ 2` Characterizations on Positive-Dimensional Noetherian Local Domains -/

section NoetherianDepthTwoCharacterizations

universe u

/-- Elementary colon characterization of `depth R ≥ 2` on a local domain `(R, m)`: for every
nonzero `x ∈ m`, the quotient `R ⧸ xR` has no nonzero element annihilated by `m`. -/
def HasDepthAtLeastTwo (R : Type u) [CommRing R] [IsLocalRing R] : Prop :=
  ∀ x ∈ IsLocalRing.maximalIdeal R, x ≠ 0 →
    ∀ u : R, (∀ z ∈ IsLocalRing.maximalIdeal R, x ∣ u * z) → x ∣ u

/-- Length-2 regular-sequence characterization of `depth R ≥ 2` on `(R, m)`. -/
def HasRegularSequenceTwo (R : Type u) [CommRing R] [IsLocalRing R] : Prop :=
  ∃ x ∈ IsLocalRing.maximalIdeal R, ∃ y ∈ IsLocalRing.maximalIdeal R,
    x ≠ 0 ∧ ∀ z : R, x ∣ y * z → x ∣ z

section GeneralLocalDomain

variable {R : Type u} [CommRing R] [IsDomain R] [IsLocalRing R]

/-- **4-Line Domain Cancellation**: In any local integral domain, the existence of *one* length-2
regular sequence `(x, y)` in `m` forces `R ⧸ x' R` to have positive depth for *every* nonzero
`x' ∈ m`. -/
theorem hasRegularSequenceTwo_imp_hasDepthAtLeastTwo (h : HasRegularSequenceTwo R) :
    HasDepthAtLeastTwo R := by
  rcases h with ⟨x, hx_mem, y, hy_mem, hx0, hreg⟩
  intro x' _ hx'0 u hu
  rcases hu x hx_mem with ⟨a, ha⟩
  rcases hu y hy_mem with ⟨b, hb⟩
  have hcross : x' * (y * a - x * b) = 0 := by
    calc
      x' * (y * a - x * b) = y * (x' * a) - x * (x' * b) := by ring
      _ = y * (u * x) - x * (u * y) := by rw [← ha, ← hb]
      _ = 0 := by ring
  have hyaxb : y * a = x * b := sub_eq_zero.mp ((mul_eq_zero.mp hcross).resolve_left hx'0)
  rcases hreg a ⟨b, hyaxb⟩ with ⟨q, rfl⟩
  have hux : u * x = (x' * q) * x := by
    rw [ha]; ring
  exact ⟨q, mul_right_cancel₀ hx0 hux⟩

/-- `SubQuadLocalRing` fails `HasDepthAtLeastTwo` (witnessed by `x = X²` and `u = X³`). -/
theorem not_hasDepthAtLeastTwo_subQuadLocalRing :
    ¬ HasDepthAtLeastTwo SubQuadLocalRing := by
  intro hdepth
  let u : SubQuadLocalRing :=
    algebraMap SubQuadBase SubQuadLocalRing
      ⟨⟨varX ^ 3, subQuadGenFinset_subset (by simp [subQuadGenFinset])⟩⟩
  have hann : ∀ z ∈ IsLocalRing.maximalIdeal SubQuadLocalRing, subQuadA ∣ u * z := by
    intro z hz
    rcases exists_subQuadLocal_eq_varX_mul z hz with ⟨w, hw⟩
    refine ⟨w, ?_⟩
    apply subQuadToFrac_injective
    rw [map_mul, map_mul, hw, subQuadA, subQuadToFrac_algebraMap, subQuadToFrac_algebraMap]
    change algebraMap MvQ2 (FractionRing MvQ2) (varX ^ 3) * subQuadToFrac z =
      algebraMap MvQ2 (FractionRing MvQ2) (varX ^ 2) *
        (algebraMap MvQ2 (FractionRing MvQ2) varX * subQuadToFrac z)
    simp only [map_pow]
    ring
  rcases hdepth subQuadA subQuadA_mem_maximalIdeal subQuadA_ne_zero u hann with ⟨r, hr⟩
  have hfrac := congrArg subQuadToFrac hr
  rw [map_mul, subQuadA, subQuadToFrac_algebraMap, subQuadToFrac_algebraMap] at hfrac
  have ha_ne : algebraMap MvQ2 (FractionRing MvQ2) (varX ^ 2) ≠ 0 := by
    intro h0
    exact varX_sq_ne_zero
      (IsFractionRing.injective MvQ2 (FractionRing MvQ2) (h0.trans (map_zero _).symm))
  have hrX : subQuadToFrac r = algebraMap MvQ2 (FractionRing MvQ2) varX := by
    apply mul_left_cancel₀ ha_ne
    calc
      algebraMap MvQ2 (FractionRing MvQ2) (varX ^ 2) * subQuadToFrac r
        = algebraMap MvQ2 (FractionRing MvQ2) (varX ^ 3) := hfrac.symm
      _ = algebraMap MvQ2 (FractionRing MvQ2) (varX ^ 2) *
            algebraMap MvQ2 (FractionRing MvQ2) varX := by
            simp only [map_pow]; ring
  exact varX_notMem_range_subQuadToFrac ⟨r, hrX⟩

end GeneralLocalDomain

section NoetherianLocalDomain

variable {R : Type u} [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R]

omit [IsDomain R] in
/-- Under `HasDepthAtLeastTwo R`, the maximal ideal is never an associated prime of `R ⧸ xR` for
any nonzero `x ∈ m`. -/
lemma notMem_associatedPrimes_quotient_of_hasDepthAtLeastTwo (hdepth : HasDepthAtLeastTwo R)
    {x : R} (hx_mem : x ∈ IsLocalRing.maximalIdeal R) (hx0 : x ≠ 0) :
    IsLocalRing.maximalIdeal R ∉ associatedPrimes R (R ⧸ Ideal.span ({x} : Set R)) := by
  intro hm_ass
  rw [AssociatedPrimes.mem_iff, isAssociatedPrime_iff] at hm_ass
  rcases hm_ass with ⟨hm_prime, q, hcolon⟩
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective q
  have hann : ∀ z ∈ IsLocalRing.maximalIdeal R, x ∣ u * z := by
    intro z hz
    rw [hcolon, Submodule.mem_colon_singleton, Submodule.mem_bot] at hz
    have hz' : Ideal.Quotient.mk (Ideal.span ({x} : Set R)) (z * u) = 0 := by
      simpa [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul] using hz
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, mul_comm] at hz'
    exact hz'
  have hdvd : x ∣ u := hdepth x hx_mem hx0 u hann
  have hq0 : Ideal.Quotient.mk (Ideal.span ({x} : Set R)) u = 0 := by
    rwa [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  rw [hq0] at hcolon
  have htop : IsLocalRing.maximalIdeal R = ⊤ := by
    rw [hcolon, eq_top_iff]
    intro r _
    simp [Submodule.mem_colon_singleton]
  exact hm_prime.ne_top htop

omit [IsNoetherianRing R] in
/-- **Prime Avoidance Outside Nonmaximal Primes**: In any positive-dimensional local domain
`(R, m)` (`m ≠ ⊥`), given any finite family `Pset` of nonmaximal prime ideals, there exists a
*nonzero* `t ∈ m` avoiding every `P ∈ Pset`. -/
lemma exists_avoiding_prime_and_ne_zero (hm : IsLocalRing.maximalIdeal R ≠ ⊥)
    {Pset : Set (Ideal R)} (hfin : Pset.Finite)
    (hprime : ∀ P ∈ Pset, P.IsPrime ∧ P ≠ IsLocalRing.maximalIdeal R) :
    ∃ t ∈ IsLocalRing.maximalIdeal R, t ≠ 0 ∧ ∀ P ∈ Pset, t ∉ P := by
  let Pset' : Set (Ideal R) := insert (⊥ : Ideal R) Pset
  have hfin' : Pset'.Finite := hfin.insert (⊥ : Ideal R)
  have hbot_prime : (⊥ : Ideal R).IsPrime :=
    ⟨bot_ne_top, fun {a b} hab => by
      simp only [Ideal.mem_bot] at hab ⊢
      exact mul_eq_zero.mp hab⟩
  have hnot_sub : ¬ ((IsLocalRing.maximalIdeal R : Set R) ⊆ ⋃ P ∈ Pset', (P : Set R)) := by
    intro hsub
    have hex :=
      (Ideal.subset_union_prime_finite hfin' (f := id) (0 : Ideal R) (0 : Ideal R)
        (fun P hP _ _ => by
          rcases Set.mem_insert_iff.mp hP with rfl | hP'
          · exact hbot_prime
          · exact (hprime P hP').1)).mp hsub
    rcases hex with ⟨P, hP_mem, hm_le⟩
    rcases Set.mem_insert_iff.mp hP_mem with rfl | hP'
    · exact hm (le_bot_iff.mp hm_le)
    · have hle_m : P ≤ IsLocalRing.maximalIdeal R :=
        IsLocalRing.le_maximalIdeal (hprime P hP').1.ne_top
      exact (hprime P hP').2 (le_antisymm hle_m hm_le)
  rcases Set.not_subset.mp hnot_sub with ⟨t, ht_mem, ht_not_union⟩
  rw [Set.mem_iUnion₂] at ht_not_union
  push Not at ht_not_union
  refine ⟨t, ht_mem, ?_, ?_⟩
  · intro ht0
    have hbot : t ∈ (⊥ : Ideal R) := by simp [ht0]
    exact ht_not_union ⊥ (Set.mem_insert _ _) hbot
  · intro P hP
    exact ht_not_union P (Set.mem_insert_of_mem _ hP)

/-- On a positive-dimensional Noetherian local domain, `HasDepthAtLeastTwo R` produces an explicit
length-2 regular sequence `(x, y)` in `m`. -/
theorem hasDepthAtLeastTwo_imp_hasRegularSequenceTwo (hm : IsLocalRing.maximalIdeal R ≠ ⊥)
    (hdepth : HasDepthAtLeastTwo R) :
    HasRegularSequenceTwo R := by
  rcases (Submodule.ne_bot_iff (IsLocalRing.maximalIdeal R)).mp hm with ⟨x, hx_mem, hx0⟩
  let M := R ⧸ Ideal.span ({x} : Set R)
  have hfin : (associatedPrimes R M).Finite := associatedPrimes.finite R M
  have hm_not : IsLocalRing.maximalIdeal R ∉ associatedPrimes R M :=
    notMem_associatedPrimes_quotient_of_hasDepthAtLeastTwo hdepth hx_mem hx0
  have hprime : ∀ P ∈ associatedPrimes R M, P.IsPrime ∧ P ≠ IsLocalRing.maximalIdeal R := by
    intro P hP
    exact ⟨hP.isPrime, fun heq => hm_not (heq ▸ hP)⟩
  rcases exists_avoiding_prime_and_ne_zero hm hfin hprime with ⟨y, hy_mem, _, hy_avoid⟩
  refine ⟨x, hx_mem, y, hy_mem, hx0, ?_⟩
  intro z hyz
  by_contra hnot_dvd
  have hq_ne : Ideal.Quotient.mk (Ideal.span ({x} : Set R)) z ≠ 0 := by
    intro h0
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h0
    exact hnot_dvd h0
  have hann : y • (Ideal.Quotient.mk (Ideal.span ({x} : Set R)) z) = 0 := by
    change Ideal.Quotient.mk (Ideal.span ({x} : Set R)) (y * z) = 0
    rwa [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  have hy_zd : y ∈ ⋃ P ∈ associatedPrimes R M, (P : Set R) := by
    rw [biUnion_associatedPrimes_eq_zero_divisors R M]
    exact ⟨Ideal.Quotient.mk (Ideal.span ({x} : Set R)) z, hq_ne, hann⟩
  rw [Set.mem_iUnion₂] at hy_zd
  rcases hy_zd with ⟨P, hP, hyP⟩
  exact hy_avoid P hP hyP

/-- Exact equivalence of `HasDepthAtLeastTwo R` and `HasRegularSequenceTwo R` on any
positive-dimensional Noetherian local domain. -/
theorem hasDepthAtLeastTwo_iff_hasRegularSequenceTwo (hm : IsLocalRing.maximalIdeal R ≠ ⊥) :
    HasDepthAtLeastTwo R ↔ HasRegularSequenceTwo R :=
  ⟨hasDepthAtLeastTwo_imp_hasRegularSequenceTwo hm, hasRegularSequenceTwo_imp_hasDepthAtLeastTwo⟩

omit [IsNoetherianRing R] in
/-- For `x, y ∈ m` in a local domain `R`, `[x, y]` is a Mathlib `RingTheory.Sequence.IsRegular`
sequence on `R` iff `x ≠ 0` and `y` is regular modulo `x`. -/
theorem isRegular_pair_iff_regular_mod {x y : R} (hx_mem : x ∈ IsLocalRing.maximalIdeal R)
    (hy_mem : y ∈ IsLocalRing.maximalIdeal R) :
    RingTheory.Sequence.IsRegular R [x, y] ↔ (x ≠ 0 ∧ ∀ z : R, x ∣ y * z → x ∣ z) := by
  rw [RingTheory.Sequence.isRegular_iff, RingTheory.Sequence.isWeaklyRegular_cons_iff,
    RingTheory.Sequence.isWeaklyRegular_cons_iff]
  simp only [RingTheory.Sequence.IsWeaklyRegular.nil, and_true]
  have hx_reg : IsSMulRegular R x ↔ x ≠ 0 := by
    constructor
    · intro h hx0
      have h10 : (1 : R) = 0 := h (by simp [hx0])
      exact one_ne_zero h10
    · intro hx0 a b hab
      exact mul_left_cancel₀ hx0 hab
  have hspan : (x • ⊤ : Submodule R R) = Ideal.span ({x} : Set R) := by
    rw [← Submodule.ideal_span_singleton_smul]
    ext z
    simp [Ideal.mem_span_singleton]
  have hy_reg : IsSMulRegular (QuotSMulTop x R) y ↔ (∀ z : R, x ∣ y * z → x ∣ z) := by
    constructor
    · intro h z hyz
      have h0 : y • (Submodule.Quotient.mk (p := (x • ⊤ : Submodule R R)) z) =
          y • (Submodule.Quotient.mk (p := (x • ⊤ : Submodule R R)) 0) := by
        rw [Submodule.Quotient.mk_zero, smul_zero, ← Submodule.Quotient.mk_smul,
          Submodule.Quotient.mk_eq_zero, hspan, Ideal.mem_span_singleton]
        exact hyz
      have hz0 := h h0
      rw [Submodule.Quotient.eq, sub_zero, hspan, Ideal.mem_span_singleton] at hz0
      exact hz0
    · intro h q₁ q₂ hq
      obtain ⟨z₁, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
      obtain ⟨z₂, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
      change y • Submodule.Quotient.mk z₁ = y • Submodule.Quotient.mk z₂ at hq
      rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq,
        hspan, Ideal.mem_span_singleton] at hq
      have hdiff : y * z₁ - y * z₂ = y * (z₁ - z₂) := by ring
      rw [smul_eq_mul, smul_eq_mul, hdiff] at hq
      have hd := h (z₁ - z₂) hq
      rwa [Submodule.Quotient.eq, hspan, Ideal.mem_span_singleton]
  have htop_ne : (⊤ : Submodule R R) ≠ Ideal.ofList [x, y] • ⊤ := by
    intro heq
    have hle_id : Ideal.ofList [x, y] ≤ IsLocalRing.maximalIdeal R := by
      simp only [Ideal.ofList_cons, Ideal.ofList_nil, sup_bot_eq, sup_le_iff,
        Ideal.span_singleton_le_iff_mem]
      exact ⟨hx_mem, hy_mem⟩
    have hle : (Ideal.ofList [x, y] • ⊤ : Submodule R R) ≤ IsLocalRing.maximalIdeal R := by
      rw [Submodule.smul_le]
      intro r hr t _
      exact (IsLocalRing.maximalIdeal R).mul_mem_right t (hle_id hr)
    rw [← heq, top_le_iff] at hle
    exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top hle
  exact ⟨fun h => ⟨hx_reg.mp h.1.1, hy_reg.mp h.1.2⟩,
    fun h => ⟨⟨hx_reg.mpr h.1, hy_reg.mpr h.2⟩, htop_ne⟩⟩

omit [IsNoetherianRing R] in
/-- `HasRegularSequenceTwo R` coincides with existence of a length-2 Mathlib `IsRegular` sequence
in the maximal ideal. -/
theorem hasRegularSequenceTwo_iff_exists_isRegular_pair :
    HasRegularSequenceTwo R ↔
      ∃ x ∈ IsLocalRing.maximalIdeal R, ∃ y ∈ IsLocalRing.maximalIdeal R,
        RingTheory.Sequence.IsRegular R [x, y] := by
  constructor
  · rintro ⟨x, hx, y, hy, hx0, hreg⟩
    exact ⟨x, hx, y, hy, (isRegular_pair_iff_regular_mod hx hy).mpr ⟨hx0, hreg⟩⟩
  · rintro ⟨x, hx, y, hy, hreg⟩
    rcases (isRegular_pair_iff_regular_mod hx hy).mp hreg with ⟨hx0, hmod⟩
    exact ⟨x, hx, y, hy, hx0, hmod⟩

/-- **Bridge to Mathlib `IsLocalRing.depth` (`Ext` Depth)**: On a positive-dimensional Noetherian
local domain, `HasDepthAtLeastTwo R` is equivalent to `(2 : ℕ∞) ≤ IsLocalRing.depth ↧R`. -/
theorem two_le_localRingDepth_iff_hasDepthAtLeastTwo (hm : IsLocalRing.maximalIdeal R ≠ ⊥) :
    (2 : ℕ∞) ≤ IsLocalRing.depth (ModuleCat.of R R) ↔ HasDepthAtLeastTwo R := by
  rw [hasDepthAtLeastTwo_iff_hasRegularSequenceTwo hm,
    hasRegularSequenceTwo_iff_exists_isRegular_pair,
    IsLocalRing.depth_eq_sSup_length_isRegular (ModuleCat.of R R)]
  constructor
  · intro hle
    have hlt : (1 : ℕ∞) < sSup {x : ℕ∞ | ∃ rs : List R,
        ∃ (_ : RingTheory.Sequence.IsRegular (ModuleCat.of R R) rs)
          (_ : ∀ r ∈ rs, r ∈ IsLocalRing.maximalIdeal R), (rs.length : ℕ∞) = x} :=
      lt_of_lt_of_le (by norm_num) hle
    rw [lt_sSup_iff] at hlt
    rcases hlt with ⟨_, ⟨rs, hreg, hmem, rfl⟩, hlen⟩
    have hlen2 : 2 ≤ rs.length := by
      have h1 : 1 < rs.length := by exact_mod_cast hlen
      omega
    rcases rs with _ | ⟨x, _ | ⟨y, rest⟩⟩
    · simp at hlen2
    · simp at hlen2
    · have hx : x ∈ IsLocalRing.maximalIdeal R := hmem x (by simp)
      have hy : y ∈ IsLocalRing.maximalIdeal R := hmem y (by simp)
      have hweak_all : RingTheory.Sequence.IsWeaklyRegular R ([x, y] ++ rest) :=
        hreg.toIsWeaklyRegular
      have hweak_xy : RingTheory.Sequence.IsWeaklyRegular R [x, y] :=
        ((RingTheory.Sequence.isWeaklyRegular_append_iff R [x, y] rest).mp hweak_all).1
      have htop_ne : (⊤ : Submodule R R) ≠ Ideal.ofList [x, y] • ⊤ := by
        intro heq
        have hle_id : Ideal.ofList [x, y] ≤ IsLocalRing.maximalIdeal R := by
          simp only [Ideal.ofList_cons, Ideal.ofList_nil, sup_bot_eq, sup_le_iff,
            Ideal.span_singleton_le_iff_mem]
          exact ⟨hx, hy⟩
        have hle' : (Ideal.ofList [x, y] • ⊤ : Submodule R R) ≤ IsLocalRing.maximalIdeal R := by
          rw [Submodule.smul_le]
          intro r hr t _
          exact (IsLocalRing.maximalIdeal R).mul_mem_right t (hle_id hr)
        rw [← heq, top_le_iff] at hle'
        exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top hle'
      exact ⟨x, hx, y, hy, ⟨hweak_xy, htop_ne⟩⟩
  · rintro ⟨x, hx, y, hy, hreg⟩
    apply le_sSup
    refine ⟨[x, y], hreg, ?_, rfl⟩
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact hx
    · exact hy

/-- `SubQuadLocalRing` has Mathlib `Ext` depth strictly below `2`. -/
theorem localRingDepth_subQuadLocalRing_lt_two :
    IsLocalRing.depth (ModuleCat.of SubQuadLocalRing SubQuadLocalRing) < (2 : ℕ∞) := by
  rw [← not_le]
  intro hle
  exact not_hasDepthAtLeastTwo_subQuadLocalRing
    ((two_le_localRingDepth_iff_hasDepthAtLeastTwo subQuadMaximalIdeal_ne_bot).mp hle)

end NoetherianLocalDomain

end NoetherianDepthTwoCharacterizations

/-! ## Section 4: Multivariate Congruence Preservation & Grid Divided-Difference Integrality -/

section MultivariateCongruenceAndDividedDifferences

section DefinitionsAndEquivalences

variable {R : Type*} [CommRing R]

/-- Multivariate congruence preservation: `D(x) - D(y) ∈ (x₁ - y₁, …, x_r - y_r)` for all
`x, y ∈ R^r`. -/
def IsMultivariateCongruencePreserving {r : ℕ} (D : (Fin r → R) → R) : Prop :=
  ∀ x y : Fin r → R, D x - D y ∈ Ideal.span (Set.range fun i : Fin r => x i - y i)

/-- Coordinate-wise congruence preservation: `(u - v) ∣ D(update x i u) - D(update x i v)` in each
variable separately. -/
def IsCoordCongruencePreserving {r : ℕ} (D : (Fin r → R) → R) : Prop :=
  ∀ (x : Fin r → R) (i : Fin r) (u v : R),
    (u - v) ∣ (D (Function.update x i u) - D (Function.update x i v))

/-- Ideal-wise congruence preservation: `x ≡ y (mod I)` implies `D(x) ≡ D(y) (mod I)` for every
ideal `I` of `R`. -/
def PreservesIdealCongruences {r : ℕ} (D : (Fin r → R) → R) : Prop :=
  ∀ (I : Ideal R) (x y : Fin r → R), (∀ i : Fin r, x i - y i ∈ I) → D x - D y ∈ I

/-- Local polynomiality (finite interpolation property): on every finite subset `F ⊆ R^r`, `D`
coincides with a multivariate polynomial `P ∈ R[X₁, …, X_r]`. -/
def IsLocallyMvPolynomial {r : ℕ} (D : (Fin r → R) → R) : Prop :=
  ∀ F : Finset (Fin r → R), ∃ P : MvPolynomial (Fin r) R,
    ∀ x ∈ F, MvPolynomial.eval x P = D x

/-- Equivalence of multivariate difference-ideal membership and universal ideal congruence
preservation. -/
theorem isMultivariateCongruencePreserving_iff_preservesIdealCongruences {r : ℕ}
    (D : (Fin r → R) → R) :
    IsMultivariateCongruencePreserving D ↔ PreservesIdealCongruences D := by
  constructor
  · intro h I x y hxy
    refine Ideal.span_le.mpr ?_ (h x y)
    rintro _ ⟨i, rfl⟩
    exact hxy i
  · intro h x y
    exact h (Ideal.span (Set.range fun i : Fin r => x i - y i)) x y
      (fun i => Ideal.subset_span ⟨i, rfl⟩)

/-- Equivalence of full multivariate congruence preservation and separate-coordinate
divisibility. -/
theorem isMultivariateCongruencePreserving_iff_isCoordCongruencePreserving {r : ℕ}
    (D : (Fin r → R) → R) :
    IsMultivariateCongruencePreserving D ↔ IsCoordCongruencePreserving D := by
  constructor
  · intro h x i u v
    have hmem := h (Function.update x i u) (Function.update x i v)
    have hle : Ideal.span (Set.range fun j : Fin r =>
        Function.update x i u j - Function.update x i v j) ≤
          Ideal.span ({u - v} : Set R) := by
      rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      by_cases hij : j = i
      · subst hij
        simp
      · simp [Function.update_of_ne hij]
    exact Ideal.mem_span_singleton.mp (hle hmem)
  · intro h x y
    let z : ℕ → (Fin r → R) := fun k j => if j.1 < k then x j else y j
    have hz0 : z 0 = y := by ext j; simp [z]
    have hzr : z r = x := by ext j; simp [z, j.2]
    have hstep : ∀ k : ℕ, k ≤ r →
        D (z k) - D y ∈ Ideal.span (Set.range fun i : Fin r => x i - y i) := by
      intro k
      induction k with
      | zero =>
        intro _
        rw [hz0, sub_self]
        exact Ideal.zero_mem _
      | succ k ih =>
        intro hk
        have hlt : k < r := Nat.lt_of_succ_le hk
        let idx : Fin r := ⟨k, hlt⟩
        have hzk1 : z (k + 1) = Function.update (z k) idx (x idx) := by
          ext j
          by_cases hj : j = idx
          · subst hj; simp [z, idx]
          · have hjv : j.1 ≠ k := fun hval => hj (Fin.ext hval)
            rw [Function.update_of_ne hj]
            simp only [z]
            split_ifs with h1 h2
            · rfl
            · exfalso; omega
            · exfalso; omega
            · rfl
        have hzk0 : z k = Function.update (z k) idx (y idx) := by
          ext j
          by_cases hj : j = idx
          · subst hj; simp [z, idx]
          · rw [Function.update_of_ne hj]
        have hdvd : (x idx - y idx) ∣ (D (z (k + 1)) - D (z k)) := by
          have heq_step : D (z (k + 1)) - D (z k) =
              D (Function.update (z k) idx (x idx)) -
                D (Function.update (z k) idx (y idx)) := by
            rw [← hzk1, ← hzk0]
          rw [heq_step]
          exact h (z k) idx (x idx) (y idx)
        have hstep_mem : D (z (k + 1)) - D (z k) ∈
            Ideal.span (Set.range fun i : Fin r => x i - y i) := by
          rcases hdvd with ⟨q, hq⟩
          rw [hq]
          exact Ideal.mul_mem_right q _ (Ideal.subset_span ⟨idx, rfl⟩)
        have htel : D (z (k + 1)) - D y = (D (z (k + 1)) - D (z k)) + (D (z k) - D y) := by ring
        rw [htel]
        exact Ideal.add_mem _ hstep_mem (ih (Nat.le_of_succ_le hk))
    have hgoal_eq : D x - D y = D (z r) - D y := by rw [hzr]
    rw [hgoal_eq]
    exact hstep r le_rfl

/-- Every polynomial `P ∈ R[X₁, …, X_r]` induces a congruence-preserving evaluation map. -/
theorem mvPolynomial_eval_isMultivariateCongruencePreserving {r : ℕ}
    (P : MvPolynomial (Fin r) R) :
    IsMultivariateCongruencePreserving (fun x => MvPolynomial.eval x P) := by
  rw [isMultivariateCongruencePreserving_iff_preservesIdealCongruences]
  intro I x y hxy
  rw [← Ideal.Quotient.eq]
  have hqx : (Ideal.Quotient.mk I).comp (MvPolynomial.eval x) =
      MvPolynomial.eval₂Hom (Ideal.Quotient.mk I) (fun i => Ideal.Quotient.mk I (x i)) := by
    ext a
    · simp
    · simp
  have hqy : (Ideal.Quotient.mk I).comp (MvPolynomial.eval y) =
      MvPolynomial.eval₂Hom (Ideal.Quotient.mk I) (fun i => Ideal.Quotient.mk I (y i)) := by
    ext a
    · simp
    · simp
  have hcoord : (fun i => Ideal.Quotient.mk I (x i)) = (fun i => Ideal.Quotient.mk I (y i)) := by
    ext i
    exact Ideal.Quotient.eq.mpr (hxy i)
  calc
    Ideal.Quotient.mk I (MvPolynomial.eval x P)
      = ((Ideal.Quotient.mk I).comp (MvPolynomial.eval x)) P := rfl
    _ = MvPolynomial.eval₂Hom (Ideal.Quotient.mk I) (fun i => Ideal.Quotient.mk I (x i)) P := by
        rw [hqx]
    _ = MvPolynomial.eval₂Hom (Ideal.Quotient.mk I) (fun i => Ideal.Quotient.mk I (y i)) P := by
        rw [hcoord]
    _ = ((Ideal.Quotient.mk I).comp (MvPolynomial.eval y)) P := by rw [hqy]
    _ = Ideal.Quotient.mk I (MvPolynomial.eval y P) := rfl

/-- Every locally polynomial map `R^r → R` is congruence preserving. -/
theorem isLocallyMvPolynomial_imp_congruencePreserving {r : ℕ} {D : (Fin r → R) → R}
    (hloc : IsLocallyMvPolynomial D) :
    IsMultivariateCongruencePreserving D := by
  intro x y
  rcases hloc ({x, y} : Finset (Fin r → R)) with ⟨P, hP⟩
  have hx := hP x (by simp)
  have hy := hP y (by simp)
  rw [← hx, ← hy]
  exact mvPolynomial_eval_isMultivariateCongruencePreserving P x y

lemma isMultivariateCongruencePreserving_sub {r : ℕ} {D₁ D₂ : (Fin r → R) → R}
    (h₁ : IsMultivariateCongruencePreserving D₁) (h₂ : IsMultivariateCongruencePreserving D₂) :
    IsMultivariateCongruencePreserving (fun x => D₁ x - D₂ x) := by
  intro x y
  have hrew : (D₁ x - D₂ x) - (D₁ y - D₂ y) = (D₁ x - D₁ y) - (D₂ x - D₂ y) := by ring
  rw [hrew]
  exact Ideal.sub_mem _ (h₁ x y) (h₂ x y)

/-- Unary `IsJet id` maps coincide with `0`-vanishing arity-`1` congruence-preserving maps. -/
theorem isJet_id_iff_unary_congruencePreserving (d : R → R) :
    IsJet id d ↔ d 0 = 0 ∧ IsCoordCongruencePreserving (fun x : Fin 1 → R => d (x 0)) := by
  constructor
  · rintro ⟨hd0, hd⟩
    refine ⟨hd0, fun x i u v => ?_⟩
    fin_cases i
    simpa [id] using hd u v
  · rintro ⟨hd0, hd⟩
    refine ⟨hd0, fun u v => ?_⟩
    simpa [id] using hd (fun _ => 0) 0 u v

end DefinitionsAndEquivalences

/-! ### Rectangular Grid Divided-Difference Calculus -/

noncomputable section GridDividedDifferences

section PureCombinatorialGrid

variable {α : Type*}

/-- Order `∑_{i=0}^{r-1} (|S_i| - 1)` of a rectangular node grid `S : Fin r → Finset α`. -/
def gridOrder {r : ℕ} (S : Fin r → Finset α) : ℕ :=
  ∑ i : Fin r, ((S i).card - 1)

lemma gridOrder_update_erase {r : ℕ} (S : Fin r → Finset α) (i₀ : Fin r) {u : α}
    (hu : u ∈ S i₀) (hcard : 2 ≤ (S i₀).card) :
    gridOrder (Function.update S i₀ ((S i₀).erase u)) = gridOrder S - 1 := by
  unfold gridOrder
  have h1 : ∑ i : Fin r, ((Function.update S i₀ ((S i₀).erase u) i).card - 1) =
      (((S i₀).erase u).card - 1) + ∑ i ∈ Finset.univ.erase i₀, ((S i).card - 1) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  have h2 : ∑ i : Fin r, ((S i).card - 1) =
      ((S i₀).card - 1) + ∑ i ∈ Finset.univ.erase i₀, ((S i).card - 1) :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ i₀)).symm
  rw [h1, h2, Finset.card_erase_of_mem hu]
  omega

/-- Combinatorial choice of two differences `(x, y)` in a grid of order `≥ 2` where one endpoint of
`y` can move freely without altering `x`: either one coordinate has `≥ 3` nodes, or two distinct
coordinates each have `≥ 2` nodes. -/
lemma exists_disjoint_pairs_of_two_le_gridOrder {r : ℕ} {S : Fin r → Finset α}
    (hord : 2 ≤ gridOrder S) :
    (∃ (i₀ : Fin r) (a₁ b₁ u₀ : α),
      a₁ ∈ S i₀ ∧ b₁ ∈ S i₀ ∧ u₀ ∈ S i₀ ∧ a₁ ≠ b₁ ∧ u₀ ≠ a₁ ∧ u₀ ≠ b₁) ∨
    (∃ (i₁ i₂ : Fin r) (a₁ b₁ u₀ v₀ : α),
      i₁ ≠ i₂ ∧ a₁ ∈ S i₁ ∧ b₁ ∈ S i₁ ∧ a₁ ≠ b₁ ∧ u₀ ∈ S i₂ ∧ v₀ ∈ S i₂ ∧ u₀ ≠ v₀) := by
  by_cases h3 : ∃ i₀ : Fin r, 3 ≤ (S i₀).card
  · left
    rcases h3 with ⟨i₀, hi₀⟩
    have hgt1 : 1 < (S i₀).card := by omega
    rcases Finset.one_lt_card.mp hgt1 with ⟨a₁, ha₁, b₁, hb₁, hab₁⟩
    have hcard_er : 1 ≤ (((S i₀).erase a₁).erase b₁).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab₁.symm, hb₁⟩),
        Finset.card_erase_of_mem ha₁]
      omega
    rcases Finset.card_pos.mp hcard_er with ⟨u₀, hu₀⟩
    rw [Finset.mem_erase, Finset.mem_erase] at hu₀
    exact ⟨i₀, a₁, b₁, u₀, ha₁, hb₁, hu₀.2.2, hab₁, hu₀.2.1, hu₀.1⟩
  · right
    push Not at h3
    have hex1 : ∃ i₁ : Fin r, 2 ≤ (S i₁).card := by
      by_contra! hall1
      have h0 : gridOrder S = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        have := hall1 i
        omega
      omega
    rcases hex1 with ⟨i₁, hi₁⟩
    have hex2 : ∃ i₂ ∈ Finset.univ.erase i₁, 2 ≤ (S i₂).card := by
      by_contra! hall2
      have hsum : gridOrder S = ((S i₁).card - 1) +
          ∑ i ∈ Finset.univ.erase i₁, ((S i).card - 1) :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ i₁)).symm
      have hrest : ∑ i ∈ Finset.univ.erase i₁, ((S i).card - 1) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        have := hall2 i hi
        omega
      have hi₁_le : (S i₁).card < 3 := h3 i₁
      omega
    rcases hex2 with ⟨i₂, hi₂_mem, hi₂⟩
    have hi₁₂ : i₁ ≠ i₂ := (Finset.mem_erase.mp hi₂_mem).1.symm
    rcases Finset.one_lt_card.mp (by omega : 1 < (S i₁).card) with ⟨a₁, ha₁, b₁, hb₁, hab₁⟩
    rcases Finset.one_lt_card.mp (by omega : 1 < (S i₂).card) with ⟨u₀, hu₀, v₀, hv₀, huv₀⟩
    exact ⟨i₁, i₂, a₁, b₁, u₀, v₀, hi₁₂, ha₁, hb₁, hab₁, hu₀, hv₀, huv₀⟩

end PureCombinatorialGrid

section CommRingGridDefs

variable {R : Type*} [CommRing R]

/-- Single-coordinate Lagrange denominator `∏_{z ∈ A \ {u}} (u - z)`. -/
def coordDenom (A : Finset R) (u : R) : R :=
  ∏ z ∈ A.erase u, (u - z)

/-- Product Lagrange denominator `∏_{i=0}^{r-1} ∏_{z ∈ S_i \ {x_i}} (x_i - z)` at grid node `x`. -/
def pointDenom {r : ℕ} (S : Fin r → Finset R) (x : Fin r → R) : R :=
  ∏ i : Fin r, coordDenom (S i) (x i)

/-- Total common denominator `∏_{x ∈ ∏ S_i} pointDenom S x` across the rectangular grid. -/
def totalDenom {r : ℕ} (S : Fin r → Finset R) : R :=
  ∏ x ∈ Fintype.piFinset S, pointDenom S x

/-- Cofactor `(totalDenom S) / (pointDenom S x)` at grid node `x`. -/
def pointCofactor {r : ℕ} (S : Fin r → Finset R) (x : Fin r → R) : R :=
  ∏ y ∈ (Fintype.piFinset S).erase x, pointDenom S y

/-- Common-denominator numerator `∑_{x ∈ ∏ S_i} D(x) * pointCofactor S x` in `R`. -/
def totalNumer {r : ℕ} (D : (Fin r → R) → R) (S : Fin r → Finset R) : R :=
  ∑ x ∈ Fintype.piFinset S, D x * pointCofactor S x

lemma pointDenom_mul_pointCofactor {r : ℕ} (S : Fin r → Finset R) {x : Fin r → R}
    (hx : x ∈ Fintype.piFinset S) :
    pointDenom S x * pointCofactor S x = totalDenom S :=
  Finset.mul_prod_erase (Fintype.piFinset S) (pointDenom S) hx

/-- Single-node perturbation congruence: replacing one node `u ∈ S i₀` by `u' ∉ (S i₀).erase u`
with `u' - u ∈ I` preserves both `totalNumer D S` and `totalDenom S` modulo `I` whenever `D`
preserves ideal congruences. -/
lemma totalNumer_and_totalDenom_congr_of_perturb {r : ℕ} {D : (Fin r → R) → R}
    (hD : PreservesIdealCongruences D) (I : Ideal R)
    (S : Fin r → Finset R) (i₀ : Fin r) {u u' : R}
    (hu : u ∈ S i₀) (hu'_not : u' ∉ (S i₀).erase u) (hdiff : u' - u ∈ I) :
    let S' := Function.update S i₀ (insert u' ((S i₀).erase u))
    totalNumer D S' - totalNumer D S ∈ I ∧ totalDenom S' - totalDenom S ∈ I := by
  intro S'
  let π := Ideal.Quotient.mk I
  have hπ_uu' : π u' = π u := Ideal.Quotient.eq.mpr hdiff
  let φ : R → R := fun w => if w = u then u' else w
  have hφ_inj : Set.InjOn φ (S i₀ : Set R) := by
    intro w₁ hw₁ w₂ hw₂ heq
    dsimp [φ] at heq
    split_ifs at heq with h1 h2
    · rw [h1, h2]
    · exfalso; apply hu'_not; rw [heq]; exact Finset.mem_erase.mpr ⟨h2, hw₂⟩
    · exfalso; apply hu'_not; rw [← heq]; exact Finset.mem_erase.mpr ⟨h1, hw₁⟩
    · exact heq
  have hφ_image : (S i₀).image φ = insert u' ((S i₀).erase u) := by
    ext z
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_erase, φ]
    constructor
    · rintro ⟨w, hw, rfl⟩
      split_ifs with hwu
      · left; rfl
      · right; exact ⟨hwu, hw⟩
    · rintro (rfl | ⟨hzu, hz⟩)
      · exact ⟨u, hu, by simp⟩
      · exact ⟨z, hz, by split_ifs with h; exact False.elim (hzu h); rfl⟩
  have hφ_erase : ∀ w ∈ S i₀,
      ((S i₀).erase w).image φ = (insert u' ((S i₀).erase u)).erase (φ w) := by
    intro w hw
    rw [← hφ_image]
    ext z
    simp only [Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro ⟨a, ⟨haw, ha⟩, rfl⟩
      refine ⟨fun h => haw (hφ_inj ha hw h), a, ha, rfl⟩
    · rintro ⟨hz, a, ha, rfl⟩
      exact ⟨a, ⟨fun h => hz (congrArg φ h), ha⟩, rfl⟩
  have hπ_φ : ∀ w : R, π (φ w) = π w := by
    intro w
    dsimp [φ]
    split_ifs with hwu
    · rw [hwu, hπ_uu']
    · rfl
  let Φ : (Fin r → R) → (Fin r → R) := fun x i => if i = i₀ then φ (x i) else x i
  have hΦ_inj : Set.InjOn Φ (Fintype.piFinset S : Set (Fin r → R)) := by
    intro x₁ hx₁ x₂ hx₂ heq
    ext i
    have hi := congrFun heq i
    by_cases hii₀ : i = i₀
    · subst hii₀
      simp only [Φ, ↓reduceIte] at hi
      have h1 : x₁ i ∈ S i := (Fintype.mem_piFinset.mp hx₁) i
      have h2 : x₂ i ∈ S i := (Fintype.mem_piFinset.mp hx₂) i
      exact hφ_inj h1 h2 hi
    · simpa [Φ, hii₀] using hi
  have hΦ_image : (Fintype.piFinset S).image Φ = Fintype.piFinset S' := by
    ext y
    simp only [Finset.mem_image, Fintype.mem_piFinset]
    constructor
    · rintro ⟨x, hx, rfl⟩ i
      by_cases hi : i = i₀
      · subst hi
        simp only [Φ, ↓reduceIte, S', Function.update_self, ← hφ_image]
        exact Finset.mem_image_of_mem φ (hx i)
      · simp [Φ, hi, S', hx i]
    · intro hy
      have hyi₀ : y i₀ ∈ (S i₀).image φ := by
        have h := hy i₀
        simpa [S', hφ_image] using h
      rcases Finset.mem_image.mp hyi₀ with ⟨w₀, hw₀, hφw₀⟩
      refine ⟨Function.update y i₀ w₀, ?_, ?_⟩
      · intro i
        by_cases hi : i = i₀
        · subst hi; simpa using hw₀
        · have h := hy i
          simpa [Function.update_of_ne hi, S'] using h
      · ext i
        by_cases hi : i = i₀
        · subst hi; simpa [Φ] using hφw₀
        · simp [Φ, hi]
  have hπ_pointDenom : ∀ x ∈ Fintype.piFinset S, π (pointDenom S' (Φ x)) = π (pointDenom S x) := by
    intro x hx
    unfold pointDenom
    rw [map_prod, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i = i₀
    · subst hi
      simp only [S', Function.update_self, Φ, ↓reduceIte]
      unfold coordDenom
      have hxi : x i ∈ S i := (Fintype.mem_piFinset.mp hx) i
      rw [← hφ_erase (x i) hxi, Finset.prod_image (fun a ha b hb =>
        hφ_inj (Finset.mem_of_mem_erase ha) (Finset.mem_of_mem_erase hb)), map_prod, map_prod]
      refine Finset.prod_congr rfl fun z _ => ?_
      rw [map_sub, map_sub, hπ_φ, hπ_φ]
    · simp [S', Φ, hi]
  have hπ_totalDenom : π (totalDenom S') = π (totalDenom S) := by
    unfold totalDenom
    rw [← hΦ_image, Finset.prod_image hΦ_inj, map_prod, map_prod]
    exact Finset.prod_congr rfl hπ_pointDenom
  have hπ_pointCofactor : ∀ x ∈ Fintype.piFinset S,
      π (pointCofactor S' (Φ x)) = π (pointCofactor S x) := by
    intro x hx
    unfold pointCofactor
    have her : (Fintype.piFinset S').erase (Φ x) = ((Fintype.piFinset S).erase x).image Φ := by
      rw [← hΦ_image]
      ext y
      simp only [Finset.mem_erase, Finset.mem_image]
      constructor
      · rintro ⟨hy, a, ha, rfl⟩
        exact ⟨a, ⟨fun h => hy (congrArg Φ h), ha⟩, rfl⟩
      · rintro ⟨a, ⟨hax, ha⟩, rfl⟩
        exact ⟨fun h => hax (hΦ_inj ha hx h), a, ha, rfl⟩
    rw [her, Finset.prod_image (fun a ha b hb =>
      hΦ_inj (Finset.mem_of_mem_erase ha) (Finset.mem_of_mem_erase hb)), map_prod, map_prod]
    refine Finset.prod_congr rfl fun y hy => hπ_pointDenom y (Finset.mem_of_mem_erase hy)
  have hπ_D : ∀ x ∈ Fintype.piFinset S, π (D (Φ x)) = π (D x) := by
    intro x _
    rw [Ideal.Quotient.eq]
    apply hD I (Φ x) x
    intro i
    by_cases hi : i = i₀
    · subst hi
      simp only [Φ, ↓reduceIte]
      exact Ideal.Quotient.eq.mp (hπ_φ (x i))
    · simp [Φ, hi]
  have hπ_totalNumer : π (totalNumer D S') = π (totalNumer D S) := by
    unfold totalNumer
    rw [← hΦ_image, Finset.sum_image hΦ_inj, map_sum, map_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [map_mul, map_mul, hπ_D x hx, hπ_pointCofactor x hx]
  exact ⟨Ideal.Quotient.eq.mp hπ_totalNumer, Ideal.Quotient.eq.mp hπ_totalDenom⟩

end CommRingGridDefs

section DomainGridIdentities

variable {R : Type*} [CommRing R] [IsDomain R]

/-- Mixed divided difference `Δ(D, S) ∈ FractionRing R` on the rectangular grid
`∏_{i=0}^{r-1} S_i`. -/
def mixedDivDiff {r : ℕ} (D : (Fin r → R) → R) (S : Fin r → Finset R) :
    FractionRing R :=
  ∑ x ∈ Fintype.piFinset S,
    algebraMap R (FractionRing R) (D x) / algebraMap R (FractionRing R) (pointDenom S x)

lemma mixedDivDiff_sub {r : ℕ} (D₁ D₂ : (Fin r → R) → R) (S : Fin r → Finset R) :
    mixedDivDiff (fun x => D₁ x - D₂ x) S = mixedDivDiff D₁ S - mixedDivDiff D₂ S := by
  unfold mixedDivDiff
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_sub, sub_div]

/-- Base case `gridOrder S = 0`: every `S_i` is a singleton `{x_i}` and `Δ(D, S) = D(x) ∈ R`. -/
lemma mixedDivDiff_mem_range_of_gridOrder_zero {r : ℕ} (D : (Fin r → R) → R)
    {S : Fin r → Finset R} (hnonempty : ∀ i : Fin r, (S i).Nonempty)
    (hord : gridOrder S = 0) :
    mixedDivDiff D S ∈ Set.range (algebraMap R (FractionRing R)) := by
  have hcard1 : ∀ i : Fin r, (S i).card = 1 := by
    intro i
    have hge : 1 ≤ (S i).card := (hnonempty i).card_pos
    have h0 : (S i).card - 1 = 0 :=
      (Finset.sum_eq_zero_iff.mp hord) i (Finset.mem_univ i)
    omega
  choose pt hpt using fun i => Finset.card_eq_one.mp (hcard1 i)
  have hpi : Fintype.piFinset S = {pt} := by
    ext x
    rw [Fintype.mem_piFinset, Finset.mem_singleton]
    constructor
    · intro hx
      ext i
      have hxi := hx i
      rw [hpt i, Finset.mem_singleton] at hxi
      exact hxi
    · rintro rfl i
      rw [hpt i, Finset.mem_singleton]
  have hden : pointDenom S pt = 1 := by
    unfold pointDenom coordDenom
    apply Finset.prod_eq_one
    intro i _
    rw [hpt i, Finset.erase_singleton]
    simp
  refine ⟨D pt, ?_⟩
  unfold mixedDivDiff
  rw [hpi, Finset.sum_singleton, hden, map_one, div_one]

lemma coordDenom_ne_zero (A : Finset R) (u : R) : coordDenom A u ≠ 0 := by
  unfold coordDenom
  rw [Finset.prod_ne_zero_iff]
  intro z hz
  exact sub_ne_zero.mpr (Finset.ne_of_mem_erase hz).symm

lemma pointDenom_ne_zero {r : ℕ} (S : Fin r → Finset R) (x : Fin r → R) :
    pointDenom S x ≠ 0 := by
  unfold pointDenom
  rw [Finset.prod_ne_zero_iff]
  intro i _
  exact coordDenom_ne_zero (S i) (x i)

lemma totalDenom_ne_zero {r : ℕ} (S : Fin r → Finset R) : totalDenom S ≠ 0 := by
  unfold totalDenom
  rw [Finset.prod_ne_zero_iff]
  intro x _
  exact pointDenom_ne_zero S x

lemma pointCofactor_ne_zero {r : ℕ} (S : Fin r → Finset R) (x : Fin r → R) :
    pointCofactor S x ≠ 0 := by
  unfold pointCofactor
  rw [Finset.prod_ne_zero_iff]
  intro y _
  exact pointDenom_ne_zero S y

/-- Common-denominator representation `Δ(D, S) = totalNumer D S / totalDenom S` in
`FractionRing R`. -/
theorem mixedDivDiff_eq_numer_div_denom {r : ℕ} (D : (Fin r → R) → R) (S : Fin r → Finset R) :
    mixedDivDiff D S =
      algebraMap R (FractionRing R) (totalNumer D S) /
        algebraMap R (FractionRing R) (totalDenom S) := by
  unfold mixedDivDiff totalNumer
  rw [map_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hcof : algebraMap R (FractionRing R) (pointCofactor S x) ≠ 0 :=
    algebraMap_ne_zero_of_ne_zero (pointCofactor_ne_zero S x)
  rw [← pointDenom_mul_pointCofactor S hx, map_mul, map_mul,
    mul_comm (algebraMap R _ (pointDenom S x)) (algebraMap R _ (pointCofactor S x)),
    mul_comm (algebraMap R _ (D x)) (algebraMap R _ (pointCofactor S x)),
    mul_div_mul_left _ _ hcof]

/-- Base case `gridOrder S = 1`: one coordinate has two distinct nodes `{u, v}` and all others are
singletons, so `Δ(D, S) = (D(x_u) - D(x_v)) / (u - v) ∈ R` by coordinate congruence preservation. -/
lemma mixedDivDiff_mem_range_of_gridOrder_one {r : ℕ} {D : (Fin r → R) → R}
    (hD : IsCoordCongruencePreserving D) {S : Fin r → Finset R}
    (hnonempty : ∀ i : Fin r, (S i).Nonempty) (hord : gridOrder S = 1) :
    mixedDivDiff D S ∈ Set.range (algebraMap R (FractionRing R)) := by
  have hex : ∃ i₀ : Fin r, (S i₀).card - 1 ≠ 0 := by
    by_contra! hall
    have h0 : gridOrder S = 0 := Finset.sum_eq_zero (fun i _ => hall i)
    omega
  rcases hex with ⟨i₀, hi₀_ne⟩
  have hi₀_le : (S i₀).card - 1 ≤ gridOrder S :=
    Finset.single_le_sum (f := fun i : Fin r => (S i).card - 1)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₀)
  have hi₀_eq1 : (S i₀).card - 1 = 1 := by omega
  have hi₀_card : (S i₀).card = 2 := by
    have hge : 1 ≤ (S i₀).card := (hnonempty i₀).card_pos
    omega
  have hother_zero : ∀ i : Fin r, i ≠ i₀ → (S i).card = 1 := by
    intro i hi
    have hge : 1 ≤ (S i).card := (hnonempty i).card_pos
    have hsum_erase : ((S i₀).card - 1) + ∑ j ∈ Finset.univ.erase i₀, ((S j).card - 1) = 1 := by
      rw [Finset.add_sum_erase Finset.univ (fun j : Fin r => (S j).card - 1)
        (Finset.mem_univ i₀)]
      exact hord
    have hrest : ∑ j ∈ Finset.univ.erase i₀, ((S j).card - 1) = 0 := by omega
    have hj0 : (S i).card - 1 = 0 :=
      (Finset.sum_eq_zero_iff.mp hrest) i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
    omega
  rcases Finset.card_eq_two.mp hi₀_card with ⟨u, v, huv, hSi₀⟩
  let base : Fin r → R := fun i => (hnonempty i).choose
  have hbase_mem : ∀ i : Fin r, i ≠ i₀ → S i = {base i} := by
    intro i hi
    rcases Finset.card_eq_one.mp (hother_zero i hi) with ⟨c, hc⟩
    have hb : base i ∈ S i := (hnonempty i).choose_spec
    rw [hc, Finset.mem_singleton] at hb
    rw [hc, hb]
  let xu : Fin r → R := Function.update base i₀ u
  let xv : Fin r → R := Function.update base i₀ v
  have hxu_ne_xv : xu ≠ xv := by
    intro heq
    have := congrFun heq i₀
    simp [xu, xv] at this
    exact huv this
  have hpi : Fintype.piFinset S = {xu, xv} := by
    ext x
    rw [Fintype.mem_piFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hx
      have hxi₀ := hx i₀
      rw [hSi₀, Finset.mem_insert, Finset.mem_singleton] at hxi₀
      rcases hxi₀ with hx_u | hx_v
      · left
        ext i
        by_cases hi : i = i₀
        · subst hi; simp [xu, hx_u]
        · have hxi := hx i
          rw [hbase_mem i hi, Finset.mem_singleton] at hxi
          simp [xu, Function.update_of_ne hi, hxi]
      · right
        ext i
        by_cases hi : i = i₀
        · subst hi; simp [xv, hx_v]
        · have hxi := hx i
          rw [hbase_mem i hi, Finset.mem_singleton] at hxi
          simp [xv, Function.update_of_ne hi, hxi]
    · rintro (rfl | rfl) i
      · by_cases hi : i = i₀
        · subst hi; simp [xu, hSi₀]
        · rw [hbase_mem i hi]; simp [xu, Function.update_of_ne hi]
      · by_cases hi : i = i₀
        · subst hi; simp [xv, hSi₀]
        · rw [hbase_mem i hi]; simp [xv, Function.update_of_ne hi]
  have hden_u : pointDenom S xu = u - v := by
    unfold pointDenom
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
    have h1 : coordDenom (S i₀) (xu i₀) = u - v := by
      simp [xu, hSi₀, coordDenom, Finset.erase_insert_eq_erase, huv]
    have h2 : ∏ i ∈ Finset.univ.erase i₀, coordDenom (S i) (xu i) = 1 := by
      apply Finset.prod_eq_one
      intro i hi
      have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
      simp [hbase_mem i hne, xu, Function.update_of_ne hne, coordDenom]
    rw [h1, h2, mul_one]
  have hden_v : pointDenom S xv = v - u := by
    unfold pointDenom
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
    have h1 : coordDenom (S i₀) (xv i₀) = v - u := by
      have her : ({u, v} : Finset R).erase v = {u} := by
        ext z
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hne, rfl | rfl⟩
          · rfl
          · exact False.elim (hne rfl)
        · rintro rfl
          exact ⟨huv, Or.inl rfl⟩
      simp [xv, hSi₀, coordDenom, her]
    have h2 : ∏ i ∈ Finset.univ.erase i₀, coordDenom (S i) (xv i) = 1 := by
      apply Finset.prod_eq_one
      intro i hi
      have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
      simp [hbase_mem i hne, xv, Function.update_of_ne hne, coordDenom]
    rw [h1, h2, mul_one]
  rcases hD base i₀ u v with ⟨q, hq⟩
  refine ⟨q, ?_⟩
  unfold mixedDivDiff
  rw [hpi, Finset.sum_pair hxu_ne_xv, hden_u, hden_v]
  have huv_ne : algebraMap R (FractionRing R) (u - v) ≠ 0 :=
    algebraMap_ne_zero_of_ne_zero (sub_ne_zero.mpr huv)
  have hvu_eq : algebraMap R (FractionRing R) (v - u) =
      -algebraMap R (FractionRing R) (u - v) := by
    rw [← map_neg]; congr 1; ring
  rw [hvu_eq, div_neg, ← sub_eq_add_neg, ← sub_div, ← map_sub, hq, map_mul,
    mul_div_cancel_left₀ _ huv_ne]

/-- **Divided-Difference Recursion Identity**: For any coordinate `i₀` and distinct nodes
`u, v ∈ S i₀`, `(u - v) * Δ(D, S) = Δ(D, S[i₀ ↦ S i₀ \ {v}]) - Δ(D, S[i₀ ↦ S i₀ \ {u}])`. -/
theorem mixedDivDiff_mul_sub_eq_sub_erase {r : ℕ} (D : (Fin r → R) → R)
    (S : Fin r → Finset R) (i₀ : Fin r) {u v : R}
    (hu : u ∈ S i₀) (hv : v ∈ S i₀) (huv : u ≠ v) :
    algebraMap R (FractionRing R) (u - v) * mixedDivDiff D S =
      mixedDivDiff D (Function.update S i₀ ((S i₀).erase v)) -
        mixedDivDiff D (Function.update S i₀ ((S i₀).erase u)) := by
  let Su := Function.update S i₀ ((S i₀).erase v)
  let Sv := Function.update S i₀ ((S i₀).erase u)
  have hsub_u : Fintype.piFinset Su ⊆ Fintype.piFinset S := by
    intro x hx
    rw [Fintype.mem_piFinset] at hx ⊢
    intro i
    by_cases hi : i = i₀
    · subst hi
      have hxi := hx i
      simp only [Su, Function.update_self] at hxi
      exact Finset.mem_of_mem_erase hxi
    · simpa [Su, Function.update_of_ne hi] using hx i
  have hsub_v : Fintype.piFinset Sv ⊆ Fintype.piFinset S := by
    intro x hx
    rw [Fintype.mem_piFinset] at hx ⊢
    intro i
    by_cases hi : i = i₀
    · subst hi
      have hxi := hx i
      simp only [Sv, Function.update_self] at hxi
      exact Finset.mem_of_mem_erase hxi
    · simpa [Sv, Function.update_of_ne hi] using hx i
  unfold mixedDivDiff
  rw [Finset.mul_sum]
  have hsum_u : ∑ x ∈ Fintype.piFinset Su,
      algebraMap R (FractionRing R) (D x) / algebraMap R (FractionRing R) (pointDenom Su x) =
    ∑ x ∈ Fintype.piFinset S,
      if x i₀ ≠ v then
        algebraMap R (FractionRing R) (D x) / algebraMap R (FractionRing R) (pointDenom Su x)
      else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext x
    simp only [Finset.mem_filter, Fintype.mem_piFinset]
    constructor
    · intro hx
      refine ⟨fun i => (Fintype.mem_piFinset.mp (hsub_u (Fintype.mem_piFinset.mpr hx))) i, ?_⟩
      have hxi₀ := hx i₀
      simp only [Su, Function.update_self, Finset.mem_erase] at hxi₀
      exact hxi₀.1
    · rintro ⟨hx, hnev⟩ i
      by_cases hi : i = i₀
      · subst hi; simp [Su, Finset.mem_erase, hnev, hx i]
      · simp [Su, Function.update_of_ne hi, hx i]
  have hsum_v : ∑ x ∈ Fintype.piFinset Sv,
      algebraMap R (FractionRing R) (D x) / algebraMap R (FractionRing R) (pointDenom Sv x) =
    ∑ x ∈ Fintype.piFinset S,
      if x i₀ ≠ u then
        algebraMap R (FractionRing R) (D x) / algebraMap R (FractionRing R) (pointDenom Sv x)
      else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext x
    simp only [Finset.mem_filter, Fintype.mem_piFinset]
    constructor
    · intro hx
      refine ⟨fun i => (Fintype.mem_piFinset.mp (hsub_v (Fintype.mem_piFinset.mpr hx))) i, ?_⟩
      have hxi₀ := hx i₀
      simp only [Sv, Function.update_self, Finset.mem_erase] at hxi₀
      exact hxi₀.1
    · rintro ⟨hx, hneu⟩ i
      by_cases hi : i = i₀
      · subst hi; simp [Sv, Finset.mem_erase, hneu, hx i]
      · simp [Sv, Function.update_of_ne hi, hx i]
  rw [hsum_u, hsum_v, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hrest_eq : ∀ T : Fin r → Finset R, (∀ i ≠ i₀, T i = S i) →
      pointDenom T x = coordDenom (T i₀) (x i₀) *
        ∏ i ∈ Finset.univ.erase i₀, coordDenom (S i) (x i) := by
    intro T hT
    unfold pointDenom
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [hT i (Finset.mem_erase.mp hi).1]
  have hPS : pointDenom S x = coordDenom (S i₀) (x i₀) *
      ∏ i ∈ Finset.univ.erase i₀, coordDenom (S i) (x i) :=
    hrest_eq S (fun _ _ => rfl)
  have hPSu : pointDenom Su x = coordDenom ((S i₀).erase v) (x i₀) *
      ∏ i ∈ Finset.univ.erase i₀, coordDenom (S i) (x i) := by
    simpa [Su] using hrest_eq Su (fun i hi => by simp [Su, Function.update_of_ne hi])
  have hPSv : pointDenom Sv x = coordDenom ((S i₀).erase u) (x i₀) *
      ∏ i ∈ Finset.univ.erase i₀, coordDenom (S i) (x i) := by
    simpa [Sv] using hrest_eq Sv (fun i hi => by simp [Sv, Function.update_of_ne hi])
  let Q : R := ∏ i ∈ Finset.univ.erase i₀, coordDenom (S i) (x i)
  have hQ_ne : algebraMap R (FractionRing R) Q ≠ 0 := by
    apply algebraMap_ne_zero_of_ne_zero
    rw [Finset.prod_ne_zero_iff]
    intro i _
    exact coordDenom_ne_zero (S i) (x i)
  have huv_ne : algebraMap R (FractionRing R) (u - v) ≠ 0 :=
    algebraMap_ne_zero_of_ne_zero (sub_ne_zero.mpr huv)
  by_cases hxu : x i₀ = u
  · simp only [hxu, huv, ne_eq, not_false_eq_true, not_true_eq_false, ↓reduceIte, sub_zero]
    have hcd : coordDenom (S i₀) u = (u - v) * coordDenom ((S i₀).erase v) u := by
      unfold coordDenom
      have hmem_v : v ∈ (S i₀).erase u := Finset.mem_erase.mpr ⟨huv.symm, hv⟩
      rw [← Finset.mul_prod_erase _ _ hmem_v, Finset.erase_right_comm]
    change algebraMap R (FractionRing R) (u - v) *
        (algebraMap R (FractionRing R) (D x) /
          algebraMap R (FractionRing R) (pointDenom S x)) =
      algebraMap R (FractionRing R) (D x) /
        algebraMap R (FractionRing R) (pointDenom Su x)
    rw [hPS, hPSu, hxu, hcd]
    change algebraMap R (FractionRing R) (u - v) *
        (algebraMap R (FractionRing R) (D x) /
          algebraMap R (FractionRing R) ((u - v) * coordDenom ((S i₀).erase v) u * Q)) =
      algebraMap R (FractionRing R) (D x) /
        algebraMap R (FractionRing R) (coordDenom ((S i₀).erase v) u * Q)
    rw [mul_assoc (u - v), map_mul (algebraMap R (FractionRing R)) (u - v), mul_div_assoc',
      mul_div_mul_left _ _ huv_ne]
  · by_cases hxv : x i₀ = v
    · simp only [hxv, huv.symm, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte, zero_sub]
      have hcd : coordDenom (S i₀) v = -(u - v) * coordDenom ((S i₀).erase u) v := by
        unfold coordDenom
        have hmem_u : u ∈ (S i₀).erase v := Finset.mem_erase.mpr ⟨huv, hu⟩
        rw [← Finset.mul_prod_erase _ _ hmem_u, Finset.erase_right_comm]
        ring
      change algebraMap R (FractionRing R) (u - v) *
          (algebraMap R (FractionRing R) (D x) /
            algebraMap R (FractionRing R) (pointDenom S x)) =
        -(algebraMap R (FractionRing R) (D x) /
          algebraMap R (FractionRing R) (pointDenom Sv x))
      rw [hPS, hPSv, hxv, hcd]
      have hrew : -(u - v) * coordDenom ((S i₀).erase u) v * Q =
          (u - v) * (-(coordDenom ((S i₀).erase u) v * Q)) := by ring
      change algebraMap R (FractionRing R) (u - v) *
          (algebraMap R (FractionRing R) (D x) /
            algebraMap R (FractionRing R) (-(u - v) * coordDenom ((S i₀).erase u) v * Q)) =
        -(algebraMap R (FractionRing R) (D x) /
          algebraMap R (FractionRing R) (coordDenom ((S i₀).erase u) v * Q))
      rw [hrew, map_mul (algebraMap R (FractionRing R)) (u - v), map_neg, mul_div_assoc',
        mul_div_mul_left _ _ huv_ne, div_neg]
    · simp only [ne_eq, hxv, hxu, not_false_eq_true, ↓reduceIte]
      let w := x i₀
      let P_w : R := ∏ z ∈ (((S i₀).erase u).erase v).erase w, (w - z)
      have hcd_S : coordDenom (S i₀) w = (w - u) * (w - v) * P_w := by
        unfold coordDenom
        have hu_mem : u ∈ (S i₀).erase w := Finset.mem_erase.mpr ⟨Ne.symm hxu, hu⟩
        rw [← Finset.mul_prod_erase _ _ hu_mem, Finset.erase_right_comm]
        have hv_mem : v ∈ ((S i₀).erase u).erase w :=
          Finset.mem_erase.mpr ⟨Ne.symm hxv, Finset.mem_erase.mpr ⟨huv.symm, hv⟩⟩
        rw [← Finset.mul_prod_erase _ _ hv_mem,
          Finset.erase_right_comm (s := (S i₀).erase u) (a := w) (b := v), ← mul_assoc]
      have hcd_Su : coordDenom ((S i₀).erase v) w = (w - u) * P_w := by
        unfold coordDenom
        have hu_mem : u ∈ ((S i₀).erase v).erase w :=
          Finset.mem_erase.mpr ⟨Ne.symm hxu, Finset.mem_erase.mpr ⟨huv, hu⟩⟩
        rw [← Finset.mul_prod_erase _ _ hu_mem,
          Finset.erase_right_comm (s := (S i₀).erase v) (a := w) (b := u),
          Finset.erase_right_comm (s := S i₀) (a := v) (b := u)]
      have hcd_Sv : coordDenom ((S i₀).erase u) w = (w - v) * P_w := by
        unfold coordDenom
        have hv_mem : v ∈ ((S i₀).erase u).erase w :=
          Finset.mem_erase.mpr ⟨Ne.symm hxv, Finset.mem_erase.mpr ⟨huv.symm, hv⟩⟩
        rw [← Finset.mul_prod_erase _ _ hv_mem,
          Finset.erase_right_comm (s := (S i₀).erase u) (a := w) (b := v)]
      rw [hPS, hPSu, hPSv]
      change algebraMap R (FractionRing R) (u - v) *
          (algebraMap R (FractionRing R) (D x) /
            algebraMap R (FractionRing R) (coordDenom (S i₀) w * Q)) =
        algebraMap R (FractionRing R) (D x) /
            algebraMap R (FractionRing R) (coordDenom ((S i₀).erase v) w * Q) -
          algebraMap R (FractionRing R) (D x) /
            algebraMap R (FractionRing R) (coordDenom ((S i₀).erase u) w * Q)
      rw [hcd_S, hcd_Su, hcd_Sv]
      let du : FractionRing R := algebraMap R (FractionRing R) (w - u)
      let dv : FractionRing R := algebraMap R (FractionRing R) (w - v)
      let dp : FractionRing R :=
        algebraMap R (FractionRing R) P_w * algebraMap R (FractionRing R) Q
      have hdu : du ≠ 0 := algebraMap_ne_zero_of_ne_zero (sub_ne_zero.mpr hxu)
      have hdv : dv ≠ 0 := algebraMap_ne_zero_of_ne_zero (sub_ne_zero.mpr hxv)
      have hPw_ne : algebraMap R (FractionRing R) P_w ≠ 0 := by
        apply algebraMap_ne_zero_of_ne_zero
        rw [Finset.prod_ne_zero_iff]
        intro z hz
        exact sub_ne_zero.mpr (Finset.ne_of_mem_erase hz).symm
      have hdp : dp ≠ 0 := mul_ne_zero hPw_ne hQ_ne
      have hmul1 : (w - u) * (w - v) * P_w * Q = ((w - u) * (w - v)) * (P_w * Q) := by ring
      have hmul2 : (w - u) * P_w * Q = (w - u) * (P_w * Q) := by ring
      have hmul3 : (w - v) * P_w * Q = (w - v) * (P_w * Q) := by ring
      rw [hmul1, hmul2, hmul3]
      simp only [map_mul]
      change algebraMap R (FractionRing R) (u - v) *
          (algebraMap R (FractionRing R) (D x) / ((du * dv) * dp)) =
        algebraMap R (FractionRing R) (D x) / (du * dp) -
          algebraMap R (FractionRing R) (D x) / (dv * dp)
      apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hdu hdv) hdp)
      have hlhs : algebraMap R (FractionRing R) (u - v) *
            (algebraMap R (FractionRing R) (D x) / ((du * dv) * dp)) * ((du * dv) * dp) =
          algebraMap R (FractionRing R) (u - v) * algebraMap R (FractionRing R) (D x) := by
        rw [mul_assoc, div_mul_cancel₀ _ (mul_ne_zero (mul_ne_zero hdu hdv) hdp)]
      have hrhs1 : (algebraMap R (FractionRing R) (D x) / (du * dp)) * ((du * dv) * dp) =
          algebraMap R (FractionRing R) (D x) * dv := by
        have h1 : (du * dv) * dp = (du * dp) * dv := by ring
        rw [h1, ← mul_assoc, div_mul_cancel₀ _ (mul_ne_zero hdu hdp)]
      have hrhs2 : (algebraMap R (FractionRing R) (D x) / (dv * dp)) * ((du * dv) * dp) =
          algebraMap R (FractionRing R) (D x) * du := by
        have h2 : (du * dv) * dp = (dv * dp) * du := by ring
        rw [h2, ← mul_assoc, div_mul_cancel₀ _ (mul_ne_zero hdv hdp)]
      rw [hlhs, sub_mul, hrhs1, hrhs2]
      dsimp [du, dv]
      simp only [map_sub]
      ring

end DomainGridIdentities

end GridDividedDifferences

/-! ### Krull Intersection & Eventual Prime-Avoiding Perturbations in Noetherian Local Domains -/

section NoetherianLocalDividedDifferences

universe u

variable {R : Type u} [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R]

omit [IsDomain R] [IsLocalRing R] [IsNoetherianRing R] in
lemma notMem_pow_of_isPrime {P : Ideal R} (hP : P.IsPrime) {t : R} (ht : t ∉ P) :
    ∀ ℓ : ℕ, t ^ ℓ ∉ P
  | 0 => fun h1 => hP.ne_top ((Ideal.eq_top_iff_one P).mpr (by simpa using h1))
  | ℓ + 1 => fun hpow => by
    rw [pow_succ] at hpow
    rcases hP.mem_or_mem hpow with h1 | h2
    · exact notMem_pow_of_isPrime hP ht ℓ h1
    · exact ht h2

omit [IsDomain R] in
/-- **Krull Intersection Divisibility Criterion**: If `A ∈ V • R + m^ℓ` for all `ℓ ≥ ℓ₀`, then
`V ∣ A` in `R` (so `A / V ∈ R` inside `FractionRing R`). -/
lemma dvd_of_eventually_mod_maximalIdeal_pow {A V : R} {ℓ₀ : ℕ}
    (hmod : ∀ ℓ : ℕ, ℓ₀ ≤ ℓ → ∃ q : R, A - q * V ∈ (IsLocalRing.maximalIdeal R) ^ ℓ) :
    V ∣ A := by
  let Q := R ⧸ Ideal.span ({V} : Set R)
  let ā : Q := Ideal.Quotient.mk (Ideal.span ({V} : Set R)) A
  have hmem_pow : ∀ ℓ : ℕ, ā ∈ ((IsLocalRing.maximalIdeal R) ^ ℓ • (⊤ : Submodule R Q)) := by
    intro ℓ
    rcases hmod (max ℓ ℓ₀) (le_max_right ℓ ℓ₀) with ⟨q, hq⟩
    have hle : (IsLocalRing.maximalIdeal R) ^ (max ℓ ℓ₀) ≤ (IsLocalRing.maximalIdeal R) ^ ℓ :=
      Ideal.pow_le_pow_right (le_max_left ℓ ℓ₀)
    have hq' : A - q * V ∈ (IsLocalRing.maximalIdeal R) ^ ℓ := hle hq
    have hqv0 : Ideal.Quotient.mk (Ideal.span ({V} : Set R)) (q * V) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact ⟨q, mul_comm q V⟩
    have hmk : ā = Ideal.Quotient.mk (Ideal.span ({V} : Set R)) (A - q * V) := by
      dsimp [ā]
      rw [map_sub, hqv0, sub_zero]
    have heq : Ideal.Quotient.mk (Ideal.span ({V} : Set R)) (A - q * V) =
        (A - q * V) • (1 : Q) := by
      rw [Algebra.smul_def, mul_one]
      rfl
    rw [hmk, heq]
    exact Submodule.smul_mem_smul hq' Submodule.mem_top
  have hiInf : ā ∈ (⨅ ℓ : ℕ, (IsLocalRing.maximalIdeal R) ^ ℓ • (⊤ : Submodule R Q)) :=
    (Submodule.mem_iInf _).mpr hmem_pow
  rw [Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (IsLocalRing.maximalIdeal R)
    (IsLocalRing.maximalIdeal.isMaximal R).ne_top, Submodule.mem_bot] at hiInf
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hiInf)

omit [IsNoetherianRing R] in
/-- Distinct powers of a nonzero nonunit `t ∈ m` modulo any proper prime ideal `P` not containing
`t`: at most one exponent `ℓ : ℕ` can satisfy `y + t^ℓ ∈ P`, and at most one `ℓ : ℕ` can satisfy
`u₀ + t^ℓ = z` for any fixed `z : R`. -/
lemma eventually_perturb_avoids_collisions_and_primes {t : R}
    (ht_mem : t ∈ IsLocalRing.maximalIdeal R) (ht0 : t ≠ 0)
    (A : Finset R) (u₀ y : R)
    {Pset : Set (Ideal R)} (hfin : Pset.Finite)
    (hprime : ∀ P ∈ Pset, P.IsPrime)
    (ht_avoid : ∀ P ∈ Pset, t ∉ P) :
    ∃ ℓ₀ : ℕ, 1 ≤ ℓ₀ ∧ ∀ ℓ : ℕ, ℓ₀ ≤ ℓ →
      u₀ + t ^ ℓ ∉ A ∧ (∀ P ∈ Pset, y + t ^ ℓ ∉ P) := by
  have hcol_lt : ∀ {z : R} {ℓ₁ ℓ₂ : ℕ}, ℓ₁ < ℓ₂ → u₀ + t ^ ℓ₁ = z → u₀ + t ^ ℓ₂ = z → False := by
    intro z ℓ₁ ℓ₂ hlt h₁ h₂
    have heq : t ^ ℓ₁ * 1 = t ^ ℓ₁ * t ^ (ℓ₂ - ℓ₁) := by
      rw [mul_one, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
      have hz : (u₀ + t ^ ℓ₁) - u₀ = (u₀ + t ^ ℓ₂) - u₀ := by rw [h₁, h₂]
      simpa using hz
    have h1 : (1 : R) = t ^ (ℓ₂ - ℓ₁) := mul_left_cancel₀ (pow_ne_zero ℓ₁ ht0) heq
    have hpos : 1 ≤ ℓ₂ - ℓ₁ := by omega
    have hmem : (1 : R) ∈ IsLocalRing.maximalIdeal R := by
      rw [h1]
      exact Ideal.pow_mem_of_mem (IsLocalRing.maximalIdeal R) ht_mem (ℓ₂ - ℓ₁) hpos
    exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top
      ((Ideal.eq_top_iff_one _).mpr hmem)
  have hsub_col : ∀ z : R, ({ℓ : ℕ | u₀ + t ^ ℓ = z} : Set ℕ).Subsingleton := by
    intro z ℓ₁ h₁ ℓ₂ h₂
    rcases lt_trichotomy ℓ₁ ℓ₂ with hlt | rfl | hgt
    · exact False.elim (hcol_lt hlt h₁ h₂)
    · rfl
    · exact False.elim (hcol_lt hgt h₂ h₁)
  have hprime_lt : ∀ {P : Ideal R}, P ∈ Pset → ∀ {ℓ₁ ℓ₂ : ℕ}, ℓ₁ < ℓ₂ →
      y + t ^ ℓ₁ ∈ P → y + t ^ ℓ₂ ∈ P → False := by
    intro P hP ℓ₁ ℓ₂ hlt h₁ h₂
    have hdiff : t ^ ℓ₁ * (1 - t ^ (ℓ₂ - ℓ₁)) ∈ P := by
      have hsub : (y + t ^ ℓ₁) - (y + t ^ ℓ₂) ∈ P := P.sub_mem h₁ h₂
      have hrew : (y + t ^ ℓ₁) - (y + t ^ ℓ₂) = t ^ ℓ₁ * (1 - t ^ (ℓ₂ - ℓ₁)) := by
        rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
        ring
      rwa [← hrew]
    have hP_prime : P.IsPrime := hprime P hP
    have htpow_not : t ^ ℓ₁ ∉ P := notMem_pow_of_isPrime hP_prime (ht_avoid P hP) ℓ₁
    have h1_sub : 1 - t ^ (ℓ₂ - ℓ₁) ∈ P :=
      (hP_prime.mem_or_mem hdiff).resolve_left htpow_not
    have hle_m : P ≤ IsLocalRing.maximalIdeal R :=
      IsLocalRing.le_maximalIdeal hP_prime.ne_top
    have hpos : 1 ≤ ℓ₂ - ℓ₁ := by omega
    have ht_m : t ^ (ℓ₂ - ℓ₁) ∈ IsLocalRing.maximalIdeal R :=
      Ideal.pow_mem_of_mem (IsLocalRing.maximalIdeal R) ht_mem (ℓ₂ - ℓ₁) hpos
    have h1_m : (1 : R) ∈ IsLocalRing.maximalIdeal R := by
      have hsum : (1 : R) = (1 - t ^ (ℓ₂ - ℓ₁)) + t ^ (ℓ₂ - ℓ₁) := by ring
      rw [hsum]
      exact (IsLocalRing.maximalIdeal R).add_mem (hle_m h1_sub) ht_m
    exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top
      ((Ideal.eq_top_iff_one _).mpr h1_m)
  have hsub_prime : ∀ P ∈ Pset, ({ℓ : ℕ | y + t ^ ℓ ∈ P} : Set ℕ).Subsingleton := by
    intro P hP ℓ₁ h₁ ℓ₂ h₂
    rcases lt_trichotomy ℓ₁ ℓ₂ with hlt | rfl | hgt
    · exact False.elim (hprime_lt hP hlt h₁ h₂)
    · rfl
    · exact False.elim (hprime_lt hP hgt h₂ h₁)
  let Bad₁ : Set ℕ := ⋃ z ∈ (A : Set R), {ℓ : ℕ | u₀ + t ^ ℓ = z}
  let Bad₂ : Set ℕ := ⋃ P ∈ Pset, {ℓ : ℕ | y + t ^ ℓ ∈ P}
  have hBad₁_fin : Bad₁.Finite :=
    A.finite_toSet.biUnion (fun z _ => (hsub_col z).finite)
  have hBad₂_fin : Bad₂.Finite :=
    hfin.biUnion (fun P hP => (hsub_prime P hP).finite)
  have hBad_fin : (Bad₁ ∪ Bad₂).Finite := hBad₁_fin.union hBad₂_fin
  refine ⟨hBad_fin.toFinset.sup id + 1, by omega, ?_⟩
  intro ℓ hℓ
  have hnot_bad : ℓ ∉ Bad₁ ∪ Bad₂ := by
    intro hmem
    have hle : ℓ ≤ hBad_fin.toFinset.sup id :=
      Finset.le_sup (f := id) (hBad_fin.mem_toFinset.mpr hmem)
    omega
  refine ⟨?_, ?_⟩
  · intro hA
    apply hnot_bad
    left
    exact Set.mem_iUnion₂.mpr ⟨u₀ + t ^ ℓ, hA, rfl⟩
  · intro P hP hyP
    apply hnot_bad
    right
    exact Set.mem_iUnion₂.mpr ⟨P, hP, hyP⟩

/-- **Main Divided-Difference Integrality Theorem (`Jet-extensions` Theorem 3.3 Core)**:
Over any positive-dimensional Noetherian local domain `(R, m)` of `depth R ≥ 2`, every mixed
divided difference `Δ(D, S)` of a congruence-preserving map `D : R^r → R` on any nonempty
rectangular grid `S` lies in `R` (`Set.range (algebraMap R (FractionRing R))`). -/
theorem mixedDivDiff_mem_range_of_hasDepthAtLeastTwo (hm : IsLocalRing.maximalIdeal R ≠ ⊥)
    (hdepth : HasDepthAtLeastTwo R) {r : ℕ} {D : (Fin r → R) → R}
    (hD : IsMultivariateCongruencePreserving D) :
    ∀ n : ℕ, ∀ S : Fin r → Finset R, (∀ i : Fin r, (S i).Nonempty) → gridOrder S = n →
      mixedDivDiff D S ∈ Set.range (algebraMap R (FractionRing R)) := by
  have hD_coord : IsCoordCongruencePreserving D :=
    (isMultivariateCongruencePreserving_iff_isCoordCongruencePreserving D).mp hD
  have hD_ideal : PreservesIdealCongruences D :=
    (isMultivariateCongruencePreserving_iff_preservesIdealCongruences D).mp hD
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hnonempty hord
    by_cases hn0 : n = 0
    · exact mixedDivDiff_mem_range_of_gridOrder_zero D hnonempty (hord.trans hn0)
    · by_cases hn1 : n = 1
      · exact mixedDivDiff_mem_range_of_gridOrder_one hD_coord hnonempty (hord.trans hn1)
      · have hn2 : 2 ≤ gridOrder S := by omega
        have hrec_pair : ∀ (T : Fin r → Finset R), (∀ i, (T i).Nonempty) → gridOrder T = n →
            ∀ (j : Fin r) (a b : R), a ∈ T j → b ∈ T j → a ≠ b →
              algebraMap R (FractionRing R) (a - b) * mixedDivDiff D T ∈
                Set.range (algebraMap R (FractionRing R)) := by
          intro T hT_ne hT_ord j a b ha hb hab
          have hcard2 : 2 ≤ (T j).card := Finset.one_lt_card.mpr ⟨a, ha, b, hb, hab⟩
          have hne_b : ∀ i, (Function.update T j ((T j).erase b) i).Nonempty := by
            intro i
            by_cases hi : i = j
            · subst hi; simp; exact ⟨a, Finset.mem_erase.mpr ⟨hab, ha⟩⟩
            · simpa [Function.update_of_ne hi] using hT_ne i
          have hne_a : ∀ i, (Function.update T j ((T j).erase a) i).Nonempty := by
            intro i
            by_cases hi : i = j
            · subst hi; simp; exact ⟨b, Finset.mem_erase.mpr ⟨hab.symm, hb⟩⟩
            · simpa [Function.update_of_ne hi] using hT_ne i
          have hord_b : gridOrder (Function.update T j ((T j).erase b)) = n - 1 := by
            rw [gridOrder_update_erase T j hb hcard2, hT_ord]
          have hord_a : gridOrder (Function.update T j ((T j).erase a)) = n - 1 := by
            rw [gridOrder_update_erase T j ha hcard2, hT_ord]
          rcases ih (n - 1) (by omega) _ hne_b hord_b with ⟨c₁, hc₁⟩
          rcases ih (n - 1) (by omega) _ hne_a hord_a with ⟨c₂, hc₂⟩
          refine ⟨c₁ - c₂, ?_⟩
          rw [mixedDivDiff_mul_sub_eq_sub_erase D T j ha hb hab, ← hc₁, ← hc₂, map_sub]
        have hperturb_step : ∀ (i₁ i₂ : Fin r) (a₁ b₁ u₀ v₀ : R),
            a₁ ∈ S i₁ → b₁ ∈ S i₁ → a₁ ≠ b₁ →
            u₀ ∈ S i₂ → v₀ ∈ S i₂ → u₀ ≠ v₀ →
            (∀ w : R, w ∉ (S i₂).erase u₀ →
              let T := Function.update S i₂ (insert w ((S i₂).erase u₀))
              a₁ ∈ T i₁ ∧ b₁ ∈ T i₁ ∧ v₀ ∈ T i₂) →
            mixedDivDiff D S ∈ Set.range (algebraMap R (FractionRing R)) := by
          intro i₁ i₂ a₁ b₁ u₀ v₀ ha₁ hb₁ hab₁ hu₀ hv₀ huv₀ hpres
          let x : R := a₁ - b₁
          have hx0 : x ≠ 0 := sub_ne_zero.mpr hab₁
          by_cases hx_unit : IsUnit x
          · rcases hx_unit with ⟨ux, hux⟩
            rcases hrec_pair S hnonempty hord i₁ a₁ b₁ ha₁ hb₁ hab₁ with ⟨z, hz⟩
            refine ⟨↑ux⁻¹ * z, ?_⟩
            have hux' : algebraMap R (FractionRing R) x ≠ 0 :=
              algebraMap_ne_zero_of_ne_zero hx0
            apply mul_left_cancel₀ hux'
            rw [← hz, map_mul, ← mul_assoc, ← map_mul, ← hux, Units.mul_inv, map_one, one_mul]
          · have hx_mem : x ∈ IsLocalRing.maximalIdeal R := by
              by_contra hnot
              exact hx_unit (IsLocalRing.notMem_maximalIdeal.mp hnot)
            let M := R ⧸ Ideal.span ({x} : Set R)
            have hfin : (associatedPrimes R M).Finite := associatedPrimes.finite R M
            have hm_not : IsLocalRing.maximalIdeal R ∉ associatedPrimes R M :=
              notMem_associatedPrimes_quotient_of_hasDepthAtLeastTwo hdepth hx_mem hx0
            have hprime : ∀ P ∈ associatedPrimes R M,
                P.IsPrime ∧ P ≠ IsLocalRing.maximalIdeal R :=
              fun P hP => ⟨hP.isPrime, fun heq => hm_not (heq ▸ hP)⟩
            rcases exists_avoiding_prime_and_ne_zero hm hfin hprime with
              ⟨t, ht_mem, ht0, ht_avoid⟩
            rcases eventually_perturb_avoids_collisions_and_primes ht_mem ht0
              ((S i₂).erase u₀) u₀ (u₀ - v₀) hfin (fun P hP => (hprime P hP).1) ht_avoid with
              ⟨ℓ₀, _, hℓ_good⟩
            have hdvd : totalDenom S ∣ totalNumer D S := by
              apply dvd_of_eventually_mod_maximalIdeal_pow (ℓ₀ := ℓ₀)
              intro ℓ hℓ
              rcases hℓ_good ℓ hℓ with ⟨huℓ_not, hyℓ_avoid⟩
              let uℓ : R := u₀ + t ^ ℓ
              let Sℓ : Fin r → Finset R := Function.update S i₂ (insert uℓ ((S i₂).erase u₀))
              have hSℓ_ne : ∀ i : Fin r, (Sℓ i).Nonempty := by
                intro i
                by_cases hi : i = i₂
                · subst hi; simp [Sℓ]
                · simpa [Sℓ, Function.update_of_ne hi] using hnonempty i
              have hSℓ_ord : gridOrder Sℓ = n := by
                have hcard_eq : (insert uℓ ((S i₂).erase u₀)).card = (S i₂).card := by
                  rw [Finset.card_insert_of_notMem huℓ_not, Finset.card_erase_of_mem hu₀]
                  have hge : 1 ≤ (S i₂).card := (hnonempty i₂).card_pos
                  omega
                unfold gridOrder at hord ⊢
                rw [← hord]
                refine Finset.sum_congr rfl fun i _ => ?_
                by_cases hi : i = i₂
                · subst hi; simp [Sℓ, hcard_eq]
                · simp [Sℓ, Function.update_of_ne hi]
              rcases hpres uℓ huℓ_not with ⟨ha₁_ℓ, hb₁_ℓ, hv₀_ℓ⟩
              have huℓ_mem : uℓ ∈ Sℓ i₂ := by simp [Sℓ]
              have huℓ_ne_v₀ : uℓ ≠ v₀ := by
                intro heq
                apply huℓ_not
                dsimp [uℓ] at heq
                rw [heq]
                exact Finset.mem_erase.mpr ⟨huv₀.symm, hv₀⟩
              rcases hrec_pair Sℓ hSℓ_ne hSℓ_ord i₁ a₁ b₁ ha₁_ℓ hb₁_ℓ hab₁ with ⟨c_x, hc_x⟩
              rcases hrec_pair Sℓ hSℓ_ne hSℓ_ord i₂ uℓ v₀ huℓ_mem hv₀_ℓ huℓ_ne_v₀ with ⟨c_y, hc_y⟩
              let yℓ : R := uℓ - v₀
              have hyℓ_eq : yℓ = (u₀ - v₀) + t ^ ℓ := by dsimp [yℓ, uℓ]; ring
              have hcross : yℓ * c_x = x * c_y := by
                apply IsFractionRing.injective R (FractionRing R)
                rw [map_mul, map_mul, hc_x, hc_y]
                dsimp [x, yℓ]
                ring
              have hx_dvd_cx : x ∣ c_x := by
                by_contra hnot_dvd
                have hq_ne : Ideal.Quotient.mk (Ideal.span ({x} : Set R)) c_x ≠ 0 := by
                  intro h0
                  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h0
                  exact hnot_dvd h0
                have hann : yℓ • (Ideal.Quotient.mk (Ideal.span ({x} : Set R)) c_x) = 0 := by
                  change Ideal.Quotient.mk (Ideal.span ({x} : Set R)) (yℓ * c_x) = 0
                  rw [hcross, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
                  exact dvd_mul_right x c_y
                have hy_zd : yℓ ∈ ⋃ P ∈ associatedPrimes R M, (P : Set R) := by
                  rw [biUnion_associatedPrimes_eq_zero_divisors R M]
                  exact ⟨Ideal.Quotient.mk (Ideal.span ({x} : Set R)) c_x, hq_ne, hann⟩
                rw [Set.mem_iUnion₂] at hy_zd
                rcases hy_zd with ⟨P, hP, hyP⟩
                rw [hyℓ_eq] at hyP
                exact hyℓ_avoid P hP hyP
              rcases hx_dvd_cx with ⟨qℓ, hqℓ⟩
              have hΔ_eq : mixedDivDiff D Sℓ = algebraMap R (FractionRing R) qℓ := by
                apply mul_left_cancel₀ (algebraMap_ne_zero_of_ne_zero hx0)
                rw [← hc_x, hqℓ, map_mul]
              rw [mixedDivDiff_eq_numer_div_denom] at hΔ_eq
              have hnum_eq : totalNumer D Sℓ = qℓ * totalDenom Sℓ := by
                apply IsFractionRing.injective R (FractionRing R)
                rw [map_mul]
                exact (div_eq_iff (algebraMap_ne_zero_of_ne_zero (totalDenom_ne_zero Sℓ))).mp hΔ_eq
              have ht_pow_mem : uℓ - u₀ ∈ (IsLocalRing.maximalIdeal R) ^ ℓ := by
                have hsub : uℓ - u₀ = t ^ ℓ := by dsimp [uℓ]; ring
                rw [hsub]
                exact Ideal.pow_mem_pow ht_mem ℓ
              rcases totalNumer_and_totalDenom_congr_of_perturb hD_ideal
                ((IsLocalRing.maximalIdeal R) ^ ℓ) S i₂ hu₀ huℓ_not ht_pow_mem with
                ⟨hnum_congr, hden_congr⟩
              refine ⟨qℓ, ?_⟩
              have hsplit : totalNumer D S - qℓ * totalDenom S =
                  qℓ * (totalDenom Sℓ - totalDenom S) - (totalNumer D Sℓ - totalNumer D S) := by
                rw [hnum_eq]; ring
              rw [hsplit]
              exact Ideal.sub_mem _ (Ideal.mul_mem_left _ qℓ hden_congr) hnum_congr
            rcases hdvd with ⟨q, hq⟩
            refine ⟨q, ?_⟩
            rw [mixedDivDiff_eq_numer_div_denom, hq, map_mul,
              mul_div_cancel_left₀ _ (algebraMap_ne_zero_of_ne_zero (totalDenom_ne_zero S))]
        rcases exists_disjoint_pairs_of_two_le_gridOrder hn2 with
          ⟨i₀, a₁, b₁, u₀, ha₁, hb₁, hu₀, hab₁, hua₁, hub₁⟩ |
          ⟨i₁, i₂, a₁, b₁, u₀, v₀, hi₁₂, ha₁, hb₁, hab₁, hu₀, hv₀, huv₀⟩
        · refine hperturb_step i₀ i₀ a₁ b₁ u₀ a₁ ha₁ hb₁ hab₁ hu₀ ha₁ hua₁ ?_
          intro w _
          simp only [Function.update_self, Finset.mem_insert, Finset.mem_erase]
          exact ⟨Or.inr ⟨hua₁.symm, ha₁⟩, Or.inr ⟨hub₁.symm, hb₁⟩, Or.inr ⟨hua₁.symm, ha₁⟩⟩
        · refine hperturb_step i₁ i₂ a₁ b₁ u₀ v₀ ha₁ hb₁ hab₁ hu₀ hv₀ huv₀ ?_
          intro w _
          simp only [Function.update_of_ne hi₁₂, Function.update_self,
            Finset.mem_insert, Finset.mem_erase]
          exact ⟨ha₁, hb₁, Or.inr ⟨huv₀.symm, hv₀⟩⟩

end NoetherianLocalDividedDifferences

end MultivariateCongruenceAndDividedDifferences

/-! ## Section 5: Theorem 3.3 & Corollary 3.4 — Full `depth R ≥ 2` Multivariate Interpolation -/

section Theorem33AndCorollary34

universe u

variable {R : Type u} [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R]

omit [IsLocalRing R] [IsNoetherianRing R] in
/-- **Inductive Tensor Newton Grid Interpolation**: Given divided-difference integrality on all
subgrids of a rectangular grid `S`, every map `F : R^r → R` with integral subgrid divided
differences agrees on `∏_i S_i` with an explicit `MvPolynomial (Fin r) R`. -/
lemma exists_mvPolynomial_on_grid_of_subgrid_integral {r : ℕ} :
    ∀ n : ℕ, ∀ (S : Fin r → Finset R), (∀ i : Fin r, (S i).Nonempty) → gridOrder S ≤ n →
      ∀ (F : (Fin r → R) → R),
        (∀ T : Fin r → Finset R, (∀ i, (T i).Nonempty) → (∀ i, T i ⊆ S i) →
          mixedDivDiff F T ∈ Set.range (algebraMap R (FractionRing R))) →
        (∀ P : MvPolynomial (Fin r) R, ∀ T : Fin r → Finset R, (∀ i, (T i).Nonempty) →
          mixedDivDiff (fun x => MvPolynomial.eval x P) T ∈
            Set.range (algebraMap R (FractionRing R))) →
        ∃ P : MvPolynomial (Fin r) R, ∀ x ∈ Fintype.piFinset S, MvPolynomial.eval x P = F x := by
  intro n
  induction n with
  | zero =>
    intro S hnonempty hord F _ _
    have hord0 : gridOrder S = 0 := Nat.eq_zero_of_le_zero hord
    have hcard1 : ∀ i : Fin r, (S i).card = 1 := by
      intro i
      have hge : 1 ≤ (S i).card := (hnonempty i).card_pos
      have h0 : (S i).card - 1 = 0 := (Finset.sum_eq_zero_iff.mp hord0) i (Finset.mem_univ i)
      omega
    choose pt hpt using fun i => Finset.card_eq_one.mp (hcard1 i)
    refine ⟨MvPolynomial.C (F pt), ?_⟩
    intro x hx
    have hxeq : x = pt := by
      ext i
      have hxi := (Fintype.mem_piFinset.mp hx) i
      rw [hpt i, Finset.mem_singleton] at hxi
      exact hxi
    rw [hxeq, MvPolynomial.eval_C]
  | succ n ih =>
    intro S hnonempty hord F hF hpoly_int
    by_cases hord0 : gridOrder S = 0
    · exact ih S hnonempty (by omega) F hF hpoly_int
    · have hex : ∃ i₀ : Fin r, 2 ≤ (S i₀).card := by
        by_contra! hall
        apply hord0
        apply Finset.sum_eq_zero
        intro i _
        have := hall i
        omega
      rcases hex with ⟨i₀, hi₀_card⟩
      rcases hnonempty i₀ with ⟨u₀, hu₀⟩
      let S₀ : Fin r → Finset R := Function.update S i₀ ((S i₀).erase u₀)
      have hS₀_ne : ∀ i : Fin r, (S₀ i).Nonempty := by
        intro i
        by_cases hi : i = i₀
        · subst hi
          simp only [S₀, Function.update_self]
          exact Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hu₀]; omega)
        · simpa [S₀, Function.update_of_ne hi] using hnonempty i
      have hS₀_ord : gridOrder S₀ ≤ n := by
        rw [gridOrder_update_erase S i₀ hu₀ hi₀_card]
        omega
      have hS₀_sub : ∀ i : Fin r, S₀ i ⊆ S i := by
        intro i
        by_cases hi : i = i₀
        · subst hi; simp [S₀, Finset.erase_subset]
        · simp [S₀, Function.update_of_ne hi]
      rcases ih S₀ hS₀_ne hS₀_ord F
        (fun T hT_ne hT_sub => hF T hT_ne (fun i => (hT_sub i).trans (hS₀_sub i)))
        hpoly_int with ⟨P₀, hP₀⟩
      let E : (Fin r → R) → R := fun x => F x - MvPolynomial.eval x P₀
      have hE_zero : ∀ x ∈ Fintype.piFinset S, x i₀ ≠ u₀ → E x = 0 := by
        intro x hx hne
        have hx₀ : x ∈ Fintype.piFinset S₀ := by
          rw [Fintype.mem_piFinset] at hx ⊢
          intro i
          by_cases hi : i = i₀
          · subst hi; simp [S₀, Finset.mem_erase, hne, hx i]
          · simp [S₀, Function.update_of_ne hi, hx i]
        dsimp [E]
        rw [hP₀ x hx₀, sub_self]
      have hE_int : ∀ T : Fin r → Finset R, (∀ i, (T i).Nonempty) → (∀ i, T i ⊆ S i) →
          mixedDivDiff E T ∈ Set.range (algebraMap R (FractionRing R)) := by
        intro T hT_ne hT_sub
        rcases hF T hT_ne hT_sub with ⟨c₁, hc₁⟩
        rcases hpoly_int P₀ T hT_ne with ⟨c₂, hc₂⟩
        refine ⟨c₁ - c₂, ?_⟩
        rw [mixedDivDiff_sub, ← hc₁, ← hc₂, map_sub]
      let w₀ : R := coordDenom (S i₀) u₀
      have hw₀_ne : w₀ ≠ 0 := coordDenom_ne_zero (S i₀) u₀
      let S_slice : Fin r → Finset R := Function.update S i₀ {u₀}
      have hslice_ne : ∀ i : Fin r, (S_slice i).Nonempty := by
        intro i
        by_cases hi : i = i₀
        · subst hi; simp [S_slice]
        · simpa [S_slice, Function.update_of_ne hi] using hnonempty i
      have hslice_ord : gridOrder S_slice ≤ n := by
        have h1 : gridOrder S_slice + ((S i₀).card - 1) = gridOrder S := by
          unfold gridOrder
          have ha := (Finset.add_sum_erase Finset.univ
            (fun i => (S_slice i).card - 1) (Finset.mem_univ i₀)).symm
          have hb := (Finset.add_sum_erase Finset.univ
            (fun i => (S i).card - 1) (Finset.mem_univ i₀)).symm
          have hrest : ∑ i ∈ Finset.univ.erase i₀, ((S_slice i).card - 1) =
              ∑ i ∈ Finset.univ.erase i₀, ((S i).card - 1) := by
            refine Finset.sum_congr rfl fun i hi => ?_
            simp [S_slice, Function.update_of_ne (Finset.mem_erase.mp hi).1]
          have hhead : (S_slice i₀).card - 1 = 0 := by simp [S_slice]
          rw [ha, hb, hhead, hrest]
          omega
        omega
      have hw₀_dvd_slice : ∀ x ∈ Fintype.piFinset S_slice, w₀ ∣ E x := by
        intro x hx
        let T : Fin r → Finset R := fun i => if i = i₀ then S i₀ else {x i}
        have hT_ne : ∀ i, (T i).Nonempty := by
          intro i; by_cases hi : i = i₀ <;> simp [T, hi, hnonempty]
        have hT_sub : ∀ i, T i ⊆ S i := by
          intro i
          by_cases hi : i = i₀
          · subst hi; simp [T]
          · have hxi : x i ∈ S i := by
              have h := (Fintype.mem_piFinset.mp hx) i
              simpa [S_slice, Function.update_of_ne hi] using h
            simpa [T, hi] using Finset.singleton_subset_iff.mpr hxi
        rcases hE_int T hT_ne hT_sub with ⟨c, hc⟩
        have hxi₀ : x i₀ = u₀ := by
          have h := (Fintype.mem_piFinset.mp hx) i₀
          simpa [S_slice] using h
        have hxT : x ∈ Fintype.piFinset T := by
          rw [Fintype.mem_piFinset]
          intro i
          by_cases hi : i = i₀
          · subst hi; simpa [T, hxi₀] using hu₀
          · simp [T, hi]
        have hsum_single : mixedDivDiff E T =
            algebraMap R (FractionRing R) (E x) / algebraMap R (FractionRing R) w₀ := by
          unfold mixedDivDiff
          rw [← Finset.add_sum_erase _ _ hxT]
          have hrest0 : ∑ y ∈ (Fintype.piFinset T).erase x,
              algebraMap R (FractionRing R) (E y) /
                algebraMap R (FractionRing R) (pointDenom T y) = 0 := by
            apply Finset.sum_eq_zero
            intro y hy
            rcases Finset.mem_erase.mp hy with ⟨hyx, hyT⟩
            have hyS : y ∈ Fintype.piFinset S :=
              Fintype.mem_piFinset.mpr fun i => hT_sub i ((Fintype.mem_piFinset.mp hyT) i)
            have hyi₀_ne : y i₀ ≠ u₀ := by
              intro hyu
              apply hyx
              ext i
              by_cases hi : i = i₀
              · subst hi; rw [hyu, hxi₀]
              · have h := (Fintype.mem_piFinset.mp hyT) i
                simpa [T, hi] using h
            rw [hE_zero y hyS hyi₀_ne, map_zero, zero_div]
          have hden_x : pointDenom T x = w₀ := by
            unfold pointDenom
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
            have h1 : coordDenom (T i₀) (x i₀) = w₀ := by simp [T, hxi₀, w₀]
            have h2 : ∏ i ∈ Finset.univ.erase i₀, coordDenom (T i) (x i) = 1 := by
              apply Finset.prod_eq_one
              intro i hi
              simp [T, (Finset.mem_erase.mp hi).1, coordDenom]
            rw [h1, h2, mul_one]
          rw [hrest0, add_zero, hden_x]
        rw [hsum_single] at hc
        refine ⟨c, ?_⟩
        apply IsFractionRing.injective R (FractionRing R)
        rw [map_mul, mul_comm]
        exact ((eq_div_iff (algebraMap_ne_zero_of_ne_zero hw₀_ne)).mp hc).symm
      let G : (Fin r → R) → R := fun x =>
        if hx : x ∈ Fintype.piFinset S_slice then (hw₀_dvd_slice x hx).choose else 0
      have hG_spec : ∀ x ∈ Fintype.piFinset S_slice, w₀ * G x = E x := by
        intro x hx
        dsimp [G]
        split_ifs
        exact (hw₀_dvd_slice x hx).choose_spec.symm
      have hG_int : ∀ T : Fin r → Finset R, (∀ i, (T i).Nonempty) → (∀ i, T i ⊆ S_slice i) →
          mixedDivDiff G T ∈ Set.range (algebraMap R (FractionRing R)) := by
        intro T hT_ne hT_sub
        have hTi₀ : T i₀ = {u₀} := by
          have hsub : T i₀ ⊆ {u₀} := by simpa [S_slice] using hT_sub i₀
          rcases hT_ne i₀ with ⟨z, hz⟩
          have hzu : z = u₀ := Finset.mem_singleton.mp (hsub hz)
          subst hzu
          exact Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hz)
        let T_ext : Fin r → Finset R := Function.update T i₀ (S i₀)
        have hText_ne : ∀ i, (T_ext i).Nonempty := by
          intro i
          by_cases hi : i = i₀
          · subst hi; simpa [T_ext] using hnonempty i
          · simpa [T_ext, Function.update_of_ne hi] using hT_ne i
        have hText_sub : ∀ i, T_ext i ⊆ S i := by
          intro i
          by_cases hi : i = i₀
          · subst hi; simp [T_ext]
          · simpa [T_ext, Function.update_of_ne hi, S_slice] using hT_sub i
        have hΔ_eq : mixedDivDiff G T = mixedDivDiff E T_ext := by
          unfold mixedDivDiff
          have hsub_pi : Fintype.piFinset T ⊆ Fintype.piFinset T_ext := by
            intro x hx
            rw [Fintype.mem_piFinset] at hx ⊢
            intro i
            by_cases hi : i = i₀
            · subst hi
              have hxi := hx i
              rw [hTi₀, Finset.mem_singleton] at hxi
              simpa [T_ext, hxi] using hu₀
            · simpa [T_ext, Function.update_of_ne hi] using hx i
          symm
          rw [← Finset.sum_subset hsub_pi]
          · refine Finset.sum_congr rfl fun x hx => ?_
            have hx_slice : x ∈ Fintype.piFinset S_slice :=
              Fintype.mem_piFinset.mpr fun i => hT_sub i ((Fintype.mem_piFinset.mp hx) i)
            have hxi₀ : x i₀ = u₀ := by
              have h := (Fintype.mem_piFinset.mp hx) i₀
              rwa [hTi₀, Finset.mem_singleton] at h
            have hden_T : pointDenom T x =
                ∏ i ∈ Finset.univ.erase i₀, coordDenom (T i) (x i) := by
              unfold pointDenom
              rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
              have h1 : coordDenom (T i₀) (x i₀) = 1 := by
                simp [hTi₀, hxi₀, coordDenom]
              rw [h1, one_mul]
            have hden_ext : pointDenom T_ext x = w₀ * pointDenom T x := by
              rw [pointDenom, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀), hden_T]
              congr 1
              · simp [T_ext, hxi₀, w₀]
              · refine Finset.prod_congr rfl fun i hi => ?_
                simp [T_ext, Function.update_of_ne (Finset.mem_erase.mp hi).1]
            rw [← hG_spec x hx_slice, hden_ext, map_mul, map_mul,
              mul_div_mul_left _ _ (algebraMap_ne_zero_of_ne_zero hw₀_ne)]
          · intro y hy_ext hy_not
            have hyS : y ∈ Fintype.piFinset S :=
              Fintype.mem_piFinset.mpr fun i => hText_sub i ((Fintype.mem_piFinset.mp hy_ext) i)
            have hyi₀_ne : y i₀ ≠ u₀ := by
              intro hyu
              apply hy_not
              rw [Fintype.mem_piFinset]
              intro i
              by_cases hi : i = i₀
              · subst hi; simp [hTi₀, hyu]
              · have h := (Fintype.mem_piFinset.mp hy_ext) i
                simpa [T_ext, Function.update_of_ne hi] using h
            rw [hE_zero y hyS hyi₀_ne, map_zero, zero_div]
        rw [hΔ_eq]
        exact hE_int T_ext hText_ne hText_sub
      rcases ih S_slice hslice_ne hslice_ord G hG_int hpoly_int with ⟨Q, hQ⟩
      let Wpoly : MvPolynomial (Fin r) R :=
        ∏ z ∈ (S i₀).erase u₀, (MvPolynomial.X i₀ - MvPolynomial.C z)
      refine ⟨P₀ + Q * Wpoly, ?_⟩
      intro x hx
      rw [map_add, map_mul]
      by_cases hxu : x i₀ = u₀
      · have hx_slice : x ∈ Fintype.piFinset S_slice := by
          rw [Fintype.mem_piFinset] at hx ⊢
          intro i
          by_cases hi : i = i₀
          · subst hi; simp [S_slice, hxu]
          · simp [S_slice, Function.update_of_ne hi, hx i]
        have hW : MvPolynomial.eval x Wpoly = w₀ := by
          unfold Wpoly w₀ coordDenom
          rw [map_prod]
          refine Finset.prod_congr rfl fun z _ => ?_
          simp [hxu]
        rw [hW, hQ x hx_slice, mul_comm (G x) w₀, hG_spec x hx_slice]
        dsimp [E]
        ring
      · have hW0 : MvPolynomial.eval x Wpoly = 0 := by
          unfold Wpoly
          rw [map_prod]
          exact Finset.prod_eq_zero
            (Finset.mem_erase.mpr ⟨hxu, (Fintype.mem_piFinset.mp hx) i₀⟩) (by simp)
        have hx₀ : x ∈ Fintype.piFinset S₀ := by
          rw [Fintype.mem_piFinset] at hx ⊢
          intro i
          by_cases hi : i = i₀
          · subst hi; simp [S₀, Finset.mem_erase, hxu, hx i]
          · simp [S₀, Function.update_of_ne hi, hx i]
        rw [hW0, mul_zero, add_zero, hP₀ x hx₀]

/-- **Theorem 3.3 (`(1) → (2)` — Multivariate Interpolation in All Finite Arities)**:
If `(R, m)` is a positive-dimensional Noetherian local domain with `depth R ≥ 2`, then in every
finite arity `r : ℕ`, every congruence-preserving map `D : R^r → R` is locally polynomial. -/
theorem hasDepthAtLeastTwo_imp_locallyMvPolynomial (hm : IsLocalRing.maximalIdeal R ≠ ⊥)
    (hdepth : HasDepthAtLeastTwo R) {r : ℕ} {D : (Fin r → R) → R}
    (hD : IsMultivariateCongruencePreserving D) :
    IsLocallyMvPolynomial D := by
  intro Fset
  by_cases hF_empty : Fset = ∅
  · subst hF_empty
    exact ⟨0, fun _ hx => False.elim (Finset.notMem_empty _ hx)⟩
  · have hF_ne : Fset.Nonempty := Finset.nonempty_iff_ne_empty.mpr hF_empty
    let S : Fin r → Finset R := fun i => Fset.image (fun x => x i)
    have hS_ne : ∀ i : Fin r, (S i).Nonempty := fun i => hF_ne.image _
    have hpoly_int : ∀ P : MvPolynomial (Fin r) R, ∀ T : Fin r → Finset R,
        (∀ i, (T i).Nonempty) →
        mixedDivDiff (fun x => MvPolynomial.eval x P) T ∈
          Set.range (algebraMap R (FractionRing R)) :=
      fun P T hT_ne =>
        mixedDivDiff_mem_range_of_hasDepthAtLeastTwo hm hdepth
          (mvPolynomial_eval_isMultivariateCongruencePreserving P) (gridOrder T) T hT_ne rfl
    rcases exists_mvPolynomial_on_grid_of_subgrid_integral (gridOrder S) S hS_ne le_rfl D
      (fun T hT_ne _ =>
        mixedDivDiff_mem_range_of_hasDepthAtLeastTwo hm hdepth hD (gridOrder T) T hT_ne rfl)
      hpoly_int with ⟨P, hP⟩
    refine ⟨P, fun x hx => hP x ?_⟩
    rw [Fintype.mem_piFinset]
    intro i
    exact Finset.mem_image_of_mem (fun y => y i) hx

/-- Condition `(3)` of Theorem 3.3: every unary congruence-preserving map `D : R → R` with
`D 0 = 0` (`IsJet id D`) satisfies full three-site product Wronskian divisibility. -/
def UnaryThreeSiteWronskianLaw (R : Type u) [CommRing R] : Prop :=
  ∀ (D : R → R), IsJet id D → ∀ a b : R, a ≠ 0 → b ≠ 0 → a + b ≠ 0 →
    a * b * (a + b) ∣ wronskian D a (a + b)

omit [IsDomain R] [IsLocalRing R] [IsNoetherianRing R] in
/-- **Theorem 3.3 (`(2) → (3)`)**: Finite-arity local polynomiality (even at `r = 1`) implies the
universal unary three-site Wronskian divisibility law. -/
theorem locallyMvPolynomial_imp_unaryThreeSiteWronskianLaw
    (hloc : ∀ (r : ℕ) (D : (Fin r → R) → R),
      IsMultivariateCongruencePreserving D → IsLocallyMvPolynomial D) :
    UnaryThreeSiteWronskianLaw R := by
  intro d hd a b _ _ _
  let D₁ : (Fin 1 → R) → R := fun x => d (x 0)
  have hD₁ : IsMultivariateCongruencePreserving D₁ :=
    (isMultivariateCongruencePreserving_iff_isCoordCongruencePreserving D₁).mpr
      ((isJet_id_iff_unary_congruencePreserving d).mp hd).2
  let pt0 : Fin 1 → R := fun _ => 0
  let pta : Fin 1 → R := fun _ => a
  let ptc : Fin 1 → R := fun _ => a + b
  rcases hloc 1 D₁ hD₁ ({pt0, pta, ptc} : Finset (Fin 1 → R)) with ⟨P, hP⟩
  have heval_eq : ∀ (Q : MvPolynomial (Fin 1) R) (z : R),
      (MvPolynomial.eval₂ Polynomial.C (fun _ : Fin 1 => Polynomial.X) Q).eval z =
        MvPolynomial.eval (fun _ : Fin 1 => z) Q := by
    intro Q z
    induction Q using MvPolynomial.induction_on with
    | C c => simp
    | add Q₁ Q₂ h₁ h₂ => simp [MvPolynomial.eval₂_add, h₁, h₂]
    | mul_X Q' i ih => fin_cases i; simp [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, ih]
  let p : R[X] := MvPolynomial.eval₂ Polynomial.C (fun _ : Fin 1 => Polynomial.X) P
  have hp0 : p.eval 0 = 0 := (heval_eq P 0).trans ((hP pt0 (by simp)).trans hd.1)
  have hpa : p.eval a = d a := (heval_eq P a).trans (hP pta (by simp))
  have hpc : p.eval (a + b) = d (a + b) := (heval_eq P (a + b)).trans (hP ptc (by simp))
  unfold wronskian
  rw [← hpa, ← hpc]
  exact poly_wronskian_dvd rfl p hp0

omit [IsNoetherianRing R] in
/-- **Theorem 3.3 (`(3) → (1)`)**: The unary three-site Wronskian divisibility law forces
`HasDepthAtLeastTwo R` (via `D(t) = (u * t / a) * t` on `m` and `0` on `R \ m`, evaluated at
`(a, a², a + a²)`). -/
theorem unaryThreeSiteWronskianLaw_imp_hasDepthAtLeastTwo
    (hwron : UnaryThreeSiteWronskianLaw R) :
    HasDepthAtLeastTwo R := by
  intro a ha_mem ha0 u hu
  let d : R → R := fun t =>
    if ht : t ∈ IsLocalRing.maximalIdeal R then (hu t ht).choose * t else 0
  have hd_spec : ∀ t ∈ IsLocalRing.maximalIdeal R, a * d t = u * t ^ 2 := by
    intro t ht
    dsimp [d]
    split_ifs
    calc
      a * ((hu t ht).choose * t) = (a * (hu t ht).choose) * t := by ring
      _ = (u * t) * t := by rw [← (hu t ht).choose_spec]
      _ = u * t ^ 2 := by ring
  have hd_jet : IsJet id d := by
    refine ⟨?_, ?_⟩
    · dsimp [d]
      split_ifs
      · simp
      · rfl
    · intro t s
      change (t - s) ∣ (d t - d s)
      by_cases ht : t ∈ IsLocalRing.maximalIdeal R
      · by_cases hs : s ∈ IsLocalRing.maximalIdeal R
        · have hts : t + s ∈ IsLocalRing.maximalIdeal R :=
            (IsLocalRing.maximalIdeal R).add_mem ht hs
          let w : R := (hu (t + s) hts).choose
          have hw : u * (t + s) = a * w := (hu (t + s) hts).choose_spec
          refine ⟨w, ?_⟩
          apply mul_left_cancel₀ ha0
          rw [mul_sub, hd_spec t ht, hd_spec s hs]
          calc
            u * t ^ 2 - u * s ^ 2 = (t - s) * (u * (t + s)) := by ring
            _ = (t - s) * (a * w) := by rw [hw]
            _ = a * ((t - s) * w) := by ring
        · have hnot : t - s ∉ IsLocalRing.maximalIdeal R := by
            intro hmem
            apply hs
            have hseq : s = t - (t - s) := by ring
            rw [hseq]
            exact (IsLocalRing.maximalIdeal R).sub_mem ht hmem
          exact (IsLocalRing.notMem_maximalIdeal.mp hnot).dvd
      · by_cases hs : s ∈ IsLocalRing.maximalIdeal R
        · have hnot : t - s ∉ IsLocalRing.maximalIdeal R := by
            intro hmem
            apply ht
            have hteq : t = (t - s) + s := by ring
            rw [hteq]
            exact (IsLocalRing.maximalIdeal R).add_mem hmem hs
          exact (IsLocalRing.notMem_maximalIdeal.mp hnot).dvd
        · have hdt : d t = 0 := by
            dsimp [d]
            split_ifs
            rfl
          have hds : d s = 0 := by
            dsimp [d]
            split_ifs
            rfl
          rw [hdt, hds, sub_self]
          exact dvd_zero _
  have hb0 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha0
  have h1a_unit : IsUnit (1 + a) := by
    apply IsLocalRing.notMem_maximalIdeal.mp
    intro hmem
    have h1 : (1 : R) ∈ IsLocalRing.maximalIdeal R := by
      have heq : (1 : R) = (1 + a) - a := by ring
      rw [heq]
      exact (IsLocalRing.maximalIdeal R).sub_mem hmem ha_mem
    exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  have hc0 : a + a ^ 2 ≠ 0 := by
    have hfac : a + a ^ 2 = a * (1 + a) := by ring
    rw [hfac]
    exact mul_ne_zero ha0 h1a_unit.ne_zero
  have hc_mem : a + a ^ 2 ∈ IsLocalRing.maximalIdeal R :=
    (IsLocalRing.maximalIdeal R).add_mem ha_mem
      (Ideal.pow_mem_of_mem (IsLocalRing.maximalIdeal R) ha_mem 2 (by omega))
  rcases hwron d hd_jet a (a ^ 2) ha0 hb0 hc0 with ⟨k, hk⟩
  have hmul : (a ^ 3 * (a + a ^ 2)) * u = (a ^ 3 * (a + a ^ 2)) * (a * (-k)) := by
    have hlhs : a * wronskian d a (a + a ^ 2) = -(a ^ 3 * (a + a ^ 2) * u) := by
      unfold wronskian
      calc
        a * ((a + a ^ 2) * d a - a * d (a + a ^ 2))
          = (a + a ^ 2) * (a * d a) - a * (a * d (a + a ^ 2)) := by ring
        _ = (a + a ^ 2) * (u * a ^ 2) - a * (u * (a + a ^ 2) ^ 2) := by
            rw [hd_spec a ha_mem, hd_spec (a + a ^ 2) hc_mem]
        _ = -(a ^ 3 * (a + a ^ 2) * u) := by ring
    have hrhs : a * wronskian d a (a + a ^ 2) = a * (a * a ^ 2 * (a + a ^ 2) * k) :=
      congrArg (a * ·) hk
    have hneg := hlhs.symm.trans hrhs
    calc
      (a ^ 3 * (a + a ^ 2)) * u = - -(a ^ 3 * (a + a ^ 2) * u) := by ring
      _ = -(a * (a * a ^ 2 * (a + a ^ 2) * k)) := by rw [hneg]
      _ = (a ^ 3 * (a + a ^ 2)) * (a * (-k)) := by ring
  exact ⟨-k, mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 3 ha0) hc0) hmul⟩

/-- **Theorem 3.3 (Full Noetherian Local Domain `depth R ≥ 2` Interpolation Equivalence)**:
For any positive-dimensional Noetherian local domain `(R, m)` (`m ≠ ⊥`), the following are
equivalent:
1. `(2 : ℕ∞) ≤ IsLocalRing.depth ↧R` (equivalently `HasDepthAtLeastTwo R`),
2. In every finite arity `r : ℕ`, every congruence-preserving map `R^r → R` is locally polynomial,
3. Every unary congruence-preserving `D : R → R` with `D 0 = 0` satisfies
   `a * b * (a + b) ∣ ((a + b) * D a - a * D (a + b))` for nonzero `a, b, a + b`. -/
theorem depth_two_interpolation_equivalences (hm : IsLocalRing.maximalIdeal R ≠ ⊥) :
    ((2 : ℕ∞) ≤ IsLocalRing.depth (ModuleCat.of R R) ↔ HasDepthAtLeastTwo R) ∧
    (HasDepthAtLeastTwo R ↔
      (∀ (r : ℕ) (D : (Fin r → R) → R),
        IsMultivariateCongruencePreserving D → IsLocallyMvPolynomial D)) ∧
    ((∀ (r : ℕ) (D : (Fin r → R) → R),
        IsMultivariateCongruencePreserving D → IsLocallyMvPolynomial D) ↔
      UnaryThreeSiteWronskianLaw R) := by
  have h12 : HasDepthAtLeastTwo R →
      ∀ (r : ℕ) (D : (Fin r → R) → R),
        IsMultivariateCongruencePreserving D → IsLocallyMvPolynomial D :=
    fun hdepth _ _ hD => hasDepthAtLeastTwo_imp_locallyMvPolynomial hm hdepth hD
  have h23 := @locallyMvPolynomial_imp_unaryThreeSiteWronskianLaw R _
  have h31 := @unaryThreeSiteWronskianLaw_imp_hasDepthAtLeastTwo R _ _ _
  exact ⟨two_le_localRingDepth_iff_hasDepthAtLeastTwo hm,
    ⟨h12, fun h2 => h31 (h23 h2)⟩,
    ⟨h23, fun h3 => h12 (h31 h3)⟩⟩

/-! ### Corollary 3.4: Removing Exceptional Nonmaximal Prime-Ideal Directions -/

/-- Separate-coordinate difference divisibility tested only for coordinate differences outside a
prescribed family `Pset` of ideals. -/
def IsCoordCongruenceAwayFromPrimes {r : ℕ} (Pset : Set (Ideal R)) (D : (Fin r → R) → R) : Prop :=
  ∀ (x : Fin r → R) (i : Fin r) (u v : R),
    (∀ P ∈ Pset, u - v ∉ P) →
      (u - v) ∣ (D (Function.update x i u) - D (Function.update x i v))

/-- **Corollary 3.4 (Removing Exceptional Directions — No Continuity Assumption)**:
In any positive-dimensional Noetherian local domain `(R, m)` (`m ≠ ⊥`), excluding any finite union
of nonmaximal prime ideals from the allowed coordinate differences yields the exact same class of
coordinate congruence-preserving maps. -/
theorem isCoordCongruencePreserving_of_away_from_primes (hm : IsLocalRing.maximalIdeal R ≠ ⊥)
    {Pset : Set (Ideal R)} (hfin : Pset.Finite)
    (hprime : ∀ P ∈ Pset, P.IsPrime ∧ P ≠ IsLocalRing.maximalIdeal R)
    {r : ℕ} {D : (Fin r → R) → R} (haway : IsCoordCongruenceAwayFromPrimes Pset D) :
    IsCoordCongruencePreserving D := by
  intro x i u v
  let g : R → R := fun w => D (Function.update x i w)
  change (u - v) ∣ (g u - g v)
  by_cases huv : u = v
  · subst huv; simp
  · rcases exists_avoiding_prime_and_ne_zero hm hfin hprime with ⟨t, ht_mem, ht0, ht_avoid⟩
    rcases eventually_perturb_avoids_collisions_and_primes ht_mem ht0 ∅ v (v - u) hfin
      (fun P hP => (hprime P hP).1) ht_avoid with ⟨ℓ₀, _, hℓ_good⟩
    apply dvd_of_eventually_mod_maximalIdeal_pow (ℓ₀ := ℓ₀)
    intro ℓ hℓ
    have h_wu_avoid : ∀ P ∈ Pset, (v + t ^ ℓ) - u ∉ P := by
      intro P hP
      have hrew : (v + t ^ ℓ) - u = (v - u) + t ^ ℓ := by ring
      rw [hrew]
      exact (hℓ_good ℓ hℓ).2 P hP
    have h_wv_avoid : ∀ P ∈ Pset, (v + t ^ ℓ) - v ∉ P := by
      intro P hP
      have hrew : (v + t ^ ℓ) - v = t ^ ℓ := by ring
      rw [hrew]
      exact notMem_pow_of_isPrime (hprime P hP).1 (ht_avoid P hP) ℓ
    rcases haway x i (v + t ^ ℓ) u h_wu_avoid with ⟨q_u, hqu⟩
    rcases haway x i (v + t ^ ℓ) v h_wv_avoid with ⟨q_v, hqv⟩
    change g (v + t ^ ℓ) - g u = ((v + t ^ ℓ) - u) * q_u at hqu
    change g (v + t ^ ℓ) - g v = ((v + t ^ ℓ) - v) * q_v at hqv
    refine ⟨q_u, ?_⟩
    have hrew : (g u - g v) - q_u * (u - v) = t ^ ℓ * (q_v - q_u) := by
      calc
        (g u - g v) - q_u * (u - v)
          = (g (v + t ^ ℓ) - g v) - (g (v + t ^ ℓ) - g u) - q_u * (u - v) := by ring
        _ = ((v + t ^ ℓ) - v) * q_v - ((v + t ^ ℓ) - u) * q_u - q_u * (u - v) := by
            rw [hqv, hqu]
        _ = t ^ ℓ * (q_v - q_u) := by ring
    rw [hrew]
    exact Ideal.mul_mem_right (q_v - q_u) _ (Ideal.pow_mem_pow ht_mem ℓ)

/-- Multivariate congruence preservation from separate-coordinate tests outside a finite union of
nonmaximal prime ideals (Corollary 3.4). -/
theorem isMultivariateCongruencePreserving_of_away_from_primes
    (hm : IsLocalRing.maximalIdeal R ≠ ⊥) {Pset : Set (Ideal R)} (hfin : Pset.Finite)
    (hprime : ∀ P ∈ Pset, P.IsPrime ∧ P ≠ IsLocalRing.maximalIdeal R)
    {r : ℕ} {D : (Fin r → R) → R} (haway : IsCoordCongruenceAwayFromPrimes Pset D) :
    IsMultivariateCongruencePreserving D :=
  (isMultivariateCongruencePreserving_iff_isCoordCongruencePreserving D).mpr
    (isCoordCongruencePreserving_of_away_from_primes hm hfin hprime haway)

/-- Combining Theorem 3.3 and Corollary 3.4: when `depth R ≥ 2`, separate-coordinate congruence
tests outside any finite union of nonmaximal prime ideals force `D : R^r → R` to be locally
polynomial. -/
theorem isLocallyMvPolynomial_of_away_from_primes_and_depth_two
    (hm : IsLocalRing.maximalIdeal R ≠ ⊥) (hdepth : HasDepthAtLeastTwo R)
    {Pset : Set (Ideal R)} (hfin : Pset.Finite)
    (hprime : ∀ P ∈ Pset, P.IsPrime ∧ P ≠ IsLocalRing.maximalIdeal R)
    {r : ℕ} {D : (Fin r → R) → R} (haway : IsCoordCongruenceAwayFromPrimes Pset D) :
    IsLocallyMvPolynomial D :=
  hasDepthAtLeastTwo_imp_locallyMvPolynomial hm hdepth
    (isMultivariateCongruencePreserving_of_away_from_primes hm hfin hprime haway)

end Theorem33AndCorollary34

end ArithmeticJets.DepthTwoInterpolation
