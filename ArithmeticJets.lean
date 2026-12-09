/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Polynomial.Radical
public import Mathlib.RingTheory.Polynomial.Wronskian
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Arithmetic Jet Theory: Wronskians, Rigidity Kernels, Flow Legs, and Localized Certificates

This module develops and machine-verifies a unified algebraic theory of arithmetic jets (`IsJet`),
integrating abstract Wronskians, three-site interpolation obstructions and depth-1 counterexamples,
Buium `p`-derivations, Mason–Stothers and Polynomial Fermat's Last Theorem, non-collapsing
mixed-characteristic flow legs and their free basis quotients and pairwise intersections, exact
two-prime localized de Weger minimax witnesses and lower bounds, characteristic-`p` recurrence
spectral collapse, and the supermodular rearrangement inequality underlying flag-truncated
Cartan–Wronskian bounds:

1. **Universal Non-Additive Wronskians & Three-Site Obstruction (`wronskian_dvd_branches`,
   `wronskian_dvd_of_isJet`, `wronskian_dvd_of_isCoprime`, `defect_iff`, `interpolate_iff`,
   `three_site_poly_interp_iff`)**: Both valid product laws (`DecompositionMonoid` relative
   primality and Bézout coprimality) and the exact equivalence between product divisibility
   `a * b * c ∣ (c * u - a * v)` and three-site polynomial interpolation over `R[X]`.
2. **Depth-1 Counterexample (`CuspRing`, `cusp_pairwise_isRelPrime`,
   `cusp_compatible_not_interpolable`)**: In the cusp subring `ℚ[X^2, X^3] ⊂ ℚ[X]`, the triple
   `(X^2, X^3, X^2 + X^3)` is pairwise `IsRelPrime` and `(u, v) = (X^6, 0)` satisfies all three
   compatible congruences, yet product divisibility and polynomial interpolation over `R` fail.
3. **Buium `p`-Derivations & Sharp Three-Site Minimax (`buiumDeriv_jet_self`, `buiumDeriv_jet_ne`,
   `buiumDeriv_isJet`, `integer_wronskian`, `integer_triple_attainment`, `affine_minimax`,
   `de_weger_jet_cert`)**: Global `divRadical` `1`-jet structure of `δ_p(x) = (x - x^p)/p` on `ℤ`
   and sharp three-node affine minimax attainment `|c * u - a * v| / (2 * c)`.
4. **Function-Field Diophantine Theorems (`derivative_isJet`, `mason_stothers`,
   `polynomial_flt`)**: Full Mason–Stothers `abc` deduced from `wronskian_dvd_of_isJet` and
   Polynomial Fermat's Last Theorem (`n ≥ 3`) deduced directly from `mason_stothers`.
5. **Non-Collapsing Mixed-Characteristic Flow Legs (`frobenius_bijective_mod_p`,
   `legIdeal_pow_ne_succ`, `mem_legIdeal_iff_modLeg_eq_zero`, `legIdeal_quotient_torsionFree`,
   `two_leg_scalar_intersection_iff`)**: Perfection of `(ZMod p)[Q^{ℚ≥0}]`, non-collapse
   `I_p^m ≠ I_p^(m+1)`, exact free `ℤ`-basis projection `modLeg`, `ℤ`-torsion-freeness of the
   quotient, and exact two-translate scalar intersection `(Q^(v•q₀) - p, Q^(u•q₀) - p) ∩ ℤ =
   (p * (p^(u - v) - 1))`.
6. **Global All-`ℤ` Localized de Weger Certificates & Optimality (`deWegerLocJet`,
   `deWeger_cap10_5_minimax_lower`, `deWegerTwoPrimeJet`, `deWeger_two_prime_chord_lower`)**:
   Exact all-`ℤ` cap-`(10, 5)` witness attaining `11 * 3^9 / 23` together with Lemma 6.1's
   slope-period lower bound proving `11 * 3^9 / 23` is globally optimal, plus the infinite-cap
   `{3, 23}` witness attaining `334748833 / 138` and its matching three-site chord lower bound.
7. **Characteristic-`p` Spectral Recurrence Collapse (`X_pow_char_pow_sub_one`,
   `isUnit_of_dvd_X_pow_char_pow_sub_one`, `dvd_X_sub_one_pow_of_dvd_mul_and_period`,
   `int_poly_natDegree_eq_zero_of_mod_p_period`)**: `(X^(p^k) - 1 : (ZMod p)[X]) = (X - 1)^(p^k)`,
   forcing any divisor `B` with `B(1) ≠ 0` to be a constant unit.
8. **Flag-Truncated Supermodular Rearrangement (`min_supermodular`,
   `flag_truncated_rearrangement_le`, `flag_truncated_le_cartan_untruncated`)**: Complete
   `n`-dimensional Leibniz permutation bound `∑ min(k_i, e_i) ≤ ∑ min(n - i, e_i)`.
9. **Dedekind/Chebyshev LCM Identities & Three-Sample Divided-Slope Decoder (`power_weighted_sum`,
   `square_weighted_sum`, `weighted_log_lcm`, `lcm_rh_base_cases`, `weighted_log_lcm_seven`,
   `squareJump_ramp`, `squareJump_affine`, `squareJump_l1_norm`, `three_error`,
   `three_layer_stable_recovery`)**: Generalized summation-by-parts for weighted ideal-LCM profiles,
   finite base-case verification (`1 ≤ t ≤ 4`) for the all-`t ≥ 1` degree-3 RH LCM criterion, exact
   `t = 7` oscillation evaluation, and the three-sample square-grid divided-slope decoder with exact
   affine-drift annihilation and `8q / (4q^2 - 1)` `ℓ¹` noise norm.
-/

@[expose] public section

namespace ArithmeticJets

open scoped Polynomial

/-! ## Section 1: Abstract Arithmetic Jets, Product Laws, and Three-Site Interpolation -/

section AbstractJet

variable {R : Type*} [CommRing R]

/-- An arithmetic jet with respect to a ramification-core operator `core : R → R` is any map
`D : R → R` sending `0 ↦ 0` whose difference `D x - D y` is divisible by `core (x - y)`.
Crucially, `D` need not be additive or satisfy a Leibniz rule. -/
def IsJet (core : R → R) (D : R → R) : Prop :=
  D 0 = 0 ∧ ∀ x y : R, core (x - y) ∣ (D x - D y)

/-- The two-point arithmetic Wronskian of `D` at `(a, c)`. -/
def wronskian (D : R → R) (a c : R) : R :=
  c * D a - a * D c

lemma IsJet.dvd_apply {core D : R → R} (hD : IsJet core D) (x : R) :
    core x ∣ D x := by
  have h := hD.2 x 0
  simpa [hD.1] using h

/-- Universal three-branch Wronskian divisibility: for *any* `a + b = c`, if `core x ∣ x` on
`{a, b, c}`, then `core a`, `core b`, and `core c` each divide `wronskian D a c` without any
additivity assumption on `D`. -/
theorem wronskian_dvd_branches {core D : R → R} (hD : IsJet core D)
    {a b c : R} (habc : a + b = c)
    (ha : core a ∣ a) (hb : core b ∣ b) (hc : core c ∣ c) :
    core a ∣ wronskian D a c ∧ core b ∣ wronskian D a c ∧ core c ∣ wronskian D a c := by
  refine ⟨?_, ?_, ?_⟩
  · exact dvd_sub (dvd_mul_of_dvd_right (hD.dvd_apply a) c) (dvd_mul_of_dvd_left ha (D c))
  · have hrewrite : wronskian D a c = b * D a - a * (D c - D a) := by
      rw [wronskian, ← habc]
      ring
    rw [hrewrite]
    have hcb : c - a = b := by rw [← habc]; ring
    have hdiff : core b ∣ (D c - D a) := by rw [← hcb]; exact hD.2 c a
    exact dvd_sub (dvd_mul_of_dvd_left hb (D a)) (dvd_mul_of_dvd_right hdiff a)
  · exact dvd_sub (dvd_mul_of_dvd_left hc (D a)) (dvd_mul_of_dvd_right (hD.dvd_apply c) a)

/-- In a decomposition monoid, if the cores of `a`, `b`, `c` are pairwise relatively prime, their
full product `core a * core b * core c` divides `wronskian D a c`. -/
theorem wronskian_dvd_of_isJet [DecompositionMonoid R] {core D : R → R} (hD : IsJet core D)
    {a b c : R} (habc : a + b = c)
    (ha : core a ∣ a) (hb : core b ∣ b) (hc : core c ∣ c)
    (hab : IsRelPrime (core a) (core b))
    (hac : IsRelPrime (core a) (core c))
    (hbc : IsRelPrime (core b) (core c)) :
    core a * core b * core c ∣ wronskian D a c := by
  obtain ⟨hda, hdb, hdc⟩ := wronskian_dvd_branches hD habc ha hb hc
  have hab_dvd : core a * core b ∣ wronskian D a c := hab.mul_dvd hda hdb
  exact (hac.mul_left hbc).mul_dvd hab_dvd hdc

/-- Over *any* commutative ring, pairwise Bézout coprimality suffices for product divisibility. -/
theorem wronskian_dvd_of_isCoprime {core D : R → R} (hD : IsJet core D)
    {a b c : R} (habc : a + b = c)
    (ha : core a ∣ a) (hb : core b ∣ b) (hc : core c ∣ c)
    (hab : IsCoprime (core a) (core b))
    (hac : IsCoprime (core a) (core c))
    (hbc : IsCoprime (core b) (core c)) :
    core a * core b * core c ∣ wronskian D a c := by
  obtain ⟨hda, hdb, hdc⟩ := wronskian_dvd_branches hD habc ha hb hc
  exact (hac.mul_left hbc).mul_dvd (hab.mul_dvd hda hdb) hdc

/-- Compatibility of prescribed values `(0, u, v)` at `(0, a, a + b)` with order-0 congruences. -/
def Compatible (a b u v : R) : Prop :=
  a ∣ u ∧ a + b ∣ v ∧ b ∣ (v - u)

/-- Any polynomial `P : R[X]` with `P.eval 0 = 0` automatically satisfies full product divisibility
`a * b * c ∣ (c * P.eval a - a * P.eval c)` over *any* commutative ring whenever `a + b = c`. -/
theorem poly_wronskian_dvd {a b c : R} (habc : a + b = c) (P : R[X]) (h0 : P.eval 0 = 0) :
    a * b * c ∣ (c * P.eval a - a * P.eval c) := by
  have hP : P.coeff 0 = 0 := (Polynomial.coeff_zero_eq_eval_zero P).trans h0
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro n _
  cases n with
  | zero =>
    simp [hP]
  | succ m =>
    cases m with
    | zero =>
      have hz : c * (P.coeff 1 * a ^ 1) - a * (P.coeff 1 * c ^ 1) = 0 := by ring
      rw [hz]
      exact dvd_zero _
    | succ k =>
      have hrew : c * (P.coeff (k + 2) * a ^ (k + 2)) - a * (P.coeff (k + 2) * c ^ (k + 2)) =
          P.coeff (k + 2) * (a * c * (a ^ (k + 1) - c ^ (k + 1))) := by ring
      rw [hrew]
      have hpow : (a - c) ∣ (a ^ (k + 1) - c ^ (k + 1)) := sub_dvd_pow_sub_pow a c (k + 1)
      have hnegb : a - c = -b := by rw [← habc]; ring
      rw [hnegb, neg_dvd] at hpow
      rcases hpow with ⟨q, hq⟩
      refine ⟨P.coeff (k + 2) * q, ?_⟩
      rw [hq]
      ring

/-- Over an integral domain, three-site compatible data always satisfy product divisibility if and
only if multiplication by `a` on `R / bR` is injective (Proposition 3.1). -/
theorem defect_iff [IsDomain R] {a b : R} (ha : a ≠ 0) (hc : a + b ≠ 0) :
    (∀ u v : R, Compatible a b u v →
        a * b * (a + b) ∣ (a + b) * u - a * v) ↔
      (∀ z : R, b ∣ a * z → b ∣ z) := by
  constructor
  · intro h z hz
    have hcpt : Compatible a b (a * z) 0 :=
      ⟨dvd_mul_right a z, dvd_zero _, by simpa using dvd_neg.mpr hz⟩
    obtain ⟨w, hw⟩ := h _ _ hcpt
    refine ⟨w, mul_left_cancel₀ (mul_ne_zero ha hc) ?_⟩
    calc a * (a + b) * z = (a + b) * (a * z) - a * 0 := by ring
      _ = a * b * (a + b) * w := hw
      _ = a * (a + b) * (b * w) := by ring
  · rintro h u v ⟨⟨s, rfl⟩, ⟨t, rfl⟩, hdiv⟩
    have hh : b ∣ a * (s - t) := by
      rw [show a * (s - t) = b * t - ((a + b) * t - a * s) by ring]
      exact dvd_sub (dvd_mul_right b t) hdiv
    obtain ⟨w, hw⟩ := h _ hh
    refine ⟨w, ?_⟩
    calc (a + b) * (a * s) - a * ((a + b) * t) = a * (a + b) * (s - t) := by ring
      _ = a * b * (a + b) * w := by rw [hw]; ring

/-- Exact interpolation by a quadratic Newton form at `0`, `a`, and `a + b` (Proposition 3.1). -/
theorem interpolate_iff [IsDomain R] {a b u v : R} (ha : a ≠ 0) (hc : a + b ≠ 0)
    (h : Compatible a b u v) :
    (a * b * (a + b) ∣ (a + b) * u - a * v) ↔
      ∃ s w : R, u = a * s ∧ v = (a + b) * s + (a + b) * b * w := by
  constructor
  · obtain ⟨⟨s, hs⟩, ⟨t, ht⟩, _⟩ := h
    rintro ⟨z, hz⟩
    have hz' : s - t = b * z := by
      apply mul_left_cancel₀ (mul_ne_zero ha hc)
      calc a * (a + b) * (s - t) = (a + b) * u - a * v := by rw [hs, ht]; ring
        _ = a * b * (a + b) * z := hz
        _ = a * (a + b) * (b * z) := by ring
    refine ⟨s, -z, hs, ?_⟩
    rw [ht, show t = s - b * z by rw [← hz']; ring]
    ring
  · rintro ⟨s, w, hu, hv⟩
    refine ⟨-w, ?_⟩
    rw [hu, hv]
    ring

/-- Three-site compatible data `(0, u, v)` at `(0, a, a + b)` over an integral domain `R` have a
polynomial interpolant `P ∈ R[X]` if and only if `a * b * (a + b) ∣ ((a + b) * u - a * v)`. -/
theorem three_site_poly_interp_iff [IsDomain R] {a b u v : R} (ha : a ≠ 0) (hc : a + b ≠ 0)
    (h : Compatible a b u v) :
    (a * b * (a + b) ∣ (a + b) * u - a * v) ↔
      ∃ P : R[X], P.eval 0 = 0 ∧ P.eval a = u ∧ P.eval (a + b) = v := by
  constructor
  · rw [interpolate_iff ha hc h]
    rintro ⟨s, w, hu, hv⟩
    refine ⟨Polynomial.C s * Polynomial.X +
      Polynomial.C w * Polynomial.X * (Polynomial.X - Polynomial.C a), ?_, ?_, ?_⟩
    · simp
    · simp [hu]; ring
    · simp [hv]; ring
  · rintro ⟨P, h0, hPa, hPc⟩
    rw [← hPa, ← hPc]
    exact poly_wronskian_dvd rfl P h0

end AbstractJet

/-! ## Section 2: Machine-Verified Depth-1 Counterexample (`ℚ[X^2, X^3]`) -/

section DepthOneCounterexample

open Polynomial

/-- The 1-dimensional non-integrally-closed cusp subring `ℚ[X^2, X^3] = {f ∈ ℚ[X] | f'(0) = 0}`. -/
def CuspRing : Subring ℚ[X] where
  carrier := {f : ℚ[X] | f.coeff 1 = 0}
  mul_mem' {f g} hf hg := by
    have hf' : f.coeff 1 = 0 := hf
    have hg' : g.coeff 1 = 0 := hg
    change (f * g).coeff 1 = 0
    have hant : Finset.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} := rfl
    rw [Polynomial.coeff_mul, hant]
    simp [hf', hg']
  one_mem' := by
    change (1 : ℚ[X]).coeff 1 = 0
    rw [Polynomial.coeff_one]
    simp
  add_mem' {f g} hf hg := by
    have hf' : f.coeff 1 = 0 := hf
    have hg' : g.coeff 1 = 0 := hg
    change (f + g).coeff 1 = 0
    rw [Polynomial.coeff_add, hf', hg', add_zero]
  zero_mem' := by change (0 : ℚ[X]).coeff 1 = 0; simp
  neg_mem' {f} hf := by
    have hf' : f.coeff 1 = 0 := hf
    change (-f).coeff 1 = 0
    rw [Polynomial.coeff_neg, hf', neg_zero]

lemma CuspRing.natDegree_ne_one (f : CuspRing) : f.1.natDegree ≠ 1 := by
  intro hdeg
  have hf0 : f.1 ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hdeg
    exact zero_ne_one hdeg
  have hlc : f.1.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf0
  rw [Polynomial.leadingCoeff, hdeg] at hlc
  have hf1 : f.1.coeff 1 = 0 := f.2
  exact hlc hf1

lemma CuspRing.isUnit_of_natDegree_eq_zero {f : CuspRing} (hf0 : f.1 ≠ 0)
    (hdeg : f.1.natDegree = 0) : IsUnit f := by
  let c₀ : ℚ := f.1.coeff 0
  have heq : f.1 = C c₀ := Polynomial.eq_C_of_natDegree_eq_zero hdeg
  have hc0 : c₀ ≠ 0 := by
    intro h0
    apply hf0
    rw [heq, h0, map_zero]
  let inv : CuspRing := ⟨C c₀⁻¹, show (C c₀⁻¹ : ℚ[X]).coeff 1 = 0 by simp⟩
  refine isUnit_iff_exists_inv.mpr ⟨inv, ?_⟩
  apply Subtype.ext
  change f.1 * C c₀⁻¹ = 1
  rw [heq, ← C_mul, mul_inv_cancel₀ hc0, C_1]

/-- Generator `a = X^2` in `CuspRing`. -/
noncomputable def cuspA : CuspRing :=
  ⟨X ^ 2, show (X ^ 2 : ℚ[X]).coeff 1 = 0 by simp [coeff_X_pow]⟩

/-- Generator `b = X^3` in `CuspRing`. -/
noncomputable def cuspB : CuspRing :=
  ⟨X ^ 3, show (X ^ 3 : ℚ[X]).coeff 1 = 0 by simp [coeff_X_pow]⟩

/-- Sum `c = X^2 + X^3` in `CuspRing`. -/
noncomputable def cuspC : CuspRing := cuspA + cuspB

/-- Witness value `u = X^6 = a * X^4 = b * X^3` in `CuspRing`. -/
noncomputable def cuspU : CuspRing :=
  ⟨X ^ 6, show (X ^ 6 : ℚ[X]).coeff 1 = 0 by simp [coeff_X_pow]⟩

/-- In `CuspRing = ℚ[X^2, X^3]`, `a = X^2`, `b = X^3`, and `c = X^2 + X^3` are pairwise
`IsRelPrime` (they share no common non-unit divisors in `CuspRing`). -/
theorem cusp_pairwise_isRelPrime :
    IsRelPrime cuspA cuspB ∧ IsRelPrime cuspA cuspC ∧ IsRelPrime cuspB cuspC := by
  have hab : IsRelPrime cuspA cuspB := by
    rintro d ⟨q, hq⟩ ⟨r, hr⟩
    have hq' : d.1 * q.1 = X ^ 2 := (congrArg Subtype.val hq).symm
    have hr' : d.1 * r.1 = X ^ 3 := (congrArg Subtype.val hr).symm
    have hx2 : (X ^ 2 : ℚ[X]) ≠ 0 := pow_ne_zero 2 X_ne_zero
    have hx3 : (X ^ 3 : ℚ[X]) ≠ 0 := pow_ne_zero 3 X_ne_zero
    have hd0 : d.1 ≠ 0 := left_ne_zero_of_mul (hq' ▸ hx2)
    have hq0 : q.1 ≠ 0 := right_ne_zero_of_mul (hq' ▸ hx2)
    have hr0 : r.1 ≠ 0 := right_ne_zero_of_mul (hr' ▸ hx3)
    have hdeg2 : d.1.natDegree + q.1.natDegree = 2 := by
      have := congrArg Polynomial.natDegree hq'
      rw [Polynomial.natDegree_mul hd0 hq0, Polynomial.natDegree_X_pow] at this
      exact this
    have hdeg3 : d.1.natDegree + r.1.natDegree = 3 := by
      have := congrArg Polynomial.natDegree hr'
      rw [Polynomial.natDegree_mul hd0 hr0, Polynomial.natDegree_X_pow] at this
      exact this
    have hd1 := CuspRing.natDegree_ne_one d
    have hq1 := CuspRing.natDegree_ne_one q
    have hr1 := CuspRing.natDegree_ne_one r
    have hd_zero : d.1.natDegree = 0 := by omega
    exact CuspRing.isUnit_of_natDegree_eq_zero hd0 hd_zero
  refine ⟨hab, ?_, ?_⟩
  · intro d hda hdc
    have hdb : d ∣ cuspB := by
      have hsub : cuspC - cuspA = cuspB := add_sub_cancel_left cuspA cuspB
      rw [← hsub]
      exact dvd_sub hdc hda
    exact hab hda hdb
  · intro d hdb hdc
    have hda : d ∣ cuspA := by
      have hsub : cuspC - cuspB = cuspA := add_sub_cancel_right cuspA cuspB
      rw [← hsub]
      exact dvd_sub hdc hdb
    exact hab hda hdb

/-- Failure of `DecompositionMonoid` product divisibility in `CuspRing`: `a = X^2` and `b = X^3`
are `IsRelPrime` and each divide `u = X^6`, yet `a * b = X^5` does **not** divide `X^6` in
`CuspRing` (since `X ∉ CuspRing`). -/
theorem cusp_relPrime_not_mul_dvd :
    IsRelPrime cuspA cuspB ∧ cuspA ∣ cuspU ∧ cuspB ∣ cuspU ∧ ¬ (cuspA * cuspB ∣ cuspU) := by
  refine ⟨cusp_pairwise_isRelPrime.1, ?_, ?_, ?_⟩
  · refine ⟨⟨X ^ 4, show (X ^ 4 : ℚ[X]).coeff 1 = 0 by simp [coeff_X_pow]⟩, ?_⟩
    apply Subtype.ext
    change (X ^ 6 : ℚ[X]) = X ^ 2 * X ^ 4
    ring
  · refine ⟨⟨X ^ 3, show (X ^ 3 : ℚ[X]).coeff 1 = 0 by simp [coeff_X_pow]⟩, ?_⟩
    apply Subtype.ext
    change (X ^ 6 : ℚ[X]) = X ^ 3 * X ^ 3
    ring
  · rintro ⟨q, hq⟩
    have hq' : (X ^ 5 : ℚ[X]) * X = (X ^ 5 : ℚ[X]) * q.1 := by
      calc (X ^ 5 : ℚ[X]) * X = X ^ 6 := by ring
        _ = (cuspA * cuspB * q).1 := congrArg Subtype.val hq
        _ = (X ^ 5 : ℚ[X]) * q.1 := by
          change (X ^ 2 * X ^ 3) * q.1 = X ^ 5 * q.1
          ring
    have hqx : (X : ℚ[X]) = q.1 := mul_left_cancel₀ (pow_ne_zero 5 X_ne_zero) hq'
    have h1 : (X : ℚ[X]).coeff 1 = 0 := hqx ▸ q.2
    simp at h1

/-- Concrete machine-verified witness for Proposition 3.2 / Theorem 3.3: on `CuspRing`, `(a, b, c)`
are pairwise `IsRelPrime` and `(u, v) = (X^6, 0)` is three-site compatible, yet product Wronskian
divisibility fails and no polynomial in `CuspRing[T]` interpolates `(0, 0), (a, u), (c, 0)`. -/
theorem cusp_compatible_not_interpolable :
    Compatible cuspA cuspB cuspU 0 ∧
      ¬ (cuspA * cuspB * cuspC ∣ (cuspC * cuspU - cuspA * 0)) ∧
      ¬ ∃ P : CuspRing[X], P.eval 0 = 0 ∧ P.eval cuspA = cuspU ∧ P.eval cuspC = 0 := by
  have hcpt : Compatible cuspA cuspB cuspU 0 := by
    refine ⟨cusp_relPrime_not_mul_dvd.2.1, dvd_zero _, ?_⟩
    rw [zero_sub, dvd_neg]
    exact cusp_relPrime_not_mul_dvd.2.2.1
  have ha_ne : cuspA ≠ 0 := by
    intro h0
    exact pow_ne_zero 2 (X_ne_zero (R := ℚ)) (congrArg Subtype.val h0)
  have hc_ne : cuspC ≠ 0 := by
    intro h0
    have hval : (X ^ 2 + X ^ 3 : ℚ[X]) = 0 := congrArg Subtype.val h0
    have hcoeff : (X ^ 2 + X ^ 3 : ℚ[X]).coeff 2 = 0 := by rw [hval]; simp
    simp [coeff_X_pow] at hcoeff
  have hnot_dvd : ¬ (cuspA * cuspB * cuspC ∣ (cuspC * cuspU - cuspA * 0)) := by
    intro hdvd
    rw [mul_zero, sub_zero] at hdvd
    rcases hdvd with ⟨q, hq⟩
    apply cusp_relPrime_not_mul_dvd.2.2.2
    refine ⟨q, mul_left_cancel₀ hc_ne ?_⟩
    calc cuspC * cuspU = cuspA * cuspB * cuspC * q := hq
      _ = cuspC * (cuspA * cuspB * q) := by ring
  refine ⟨hcpt, hnot_dvd, ?_⟩
  intro hpoly
  exact hnot_dvd ((three_site_poly_interp_iff ha_ne hc_ne hcpt).mpr hpoly)

end DepthOneCounterexample

/-! ## Section 3: Buium `p`-Derivations and Sharp Three-Site Bézout–Minimax Attainment on `ℤ` -/

section BuiumJet

/-- Buium's `p`-derivation `δ_p(x) = (x - x^p) / p` on `ℤ`. -/
def buiumDeriv (p : ℕ) (x : ℤ) : ℤ :=
  (x - x ^ p) / (p : ℤ)

/-- Fermat's Little Theorem ensures `(p : ℤ) ∣ (x - x ^ p)` for every prime `p` and `x : ℤ`. -/
lemma prime_dvd_sub_pow (p : ℕ) [Fact p.Prime] (x : ℤ) : (p : ℤ) ∣ (x - x ^ p) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.pow_card, sub_self]

lemma mul_buiumDeriv (p : ℕ) [Fact p.Prime] (x : ℤ) :
    (p : ℤ) * buiumDeriv p x = x - x ^ p :=
  Int.mul_ediv_cancel' (prime_dvd_sub_pow p x)

/-- At every prime `q ≠ p`, `buiumDeriv p` preserves *full* `q`-adic valuation `q^e ∣ (x - y)`. -/
theorem buiumDeriv_jet_ne {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] (hne : p ≠ q)
    (e : ℕ) {x y : ℤ} (hxy : (q : ℤ) ^ e ∣ (x - y)) :
    (q : ℤ) ^ e ∣ (buiumDeriv p x - buiumDeriv p y) := by
  have hmul : (q : ℤ) ^ e ∣ (p : ℤ) * (buiumDeriv p x - buiumDeriv p y) := by
    rw [mul_sub, mul_buiumDeriv, mul_buiumDeriv]
    have hpow : (x - y) ∣ (x ^ p - y ^ p) := sub_dvd_pow_sub_pow x y p
    have hrewrite : (x - x ^ p) - (y - y ^ p) = (x - y) - (x ^ p - y ^ p) := by ring
    rw [hrewrite]
    exact dvd_sub hxy (dvd_trans hxy hpow)
  have hcop : IsCoprime ((q : ℤ) ^ e) (p : ℤ) := by
    apply IsCoprime.pow_left
    exact (Nat.coprime_primes hq.out hp.out).mpr hne.symm |>.isCoprime
  exact hcop.dvd_of_dvd_mul_left hmul

/-- Teichmüller lift congruence: if `p^e ∣ (x - y)` with `e ≥ 1`, then `p^(e + 1) ∣ (x^p - y^p)`. -/
lemma pow_succ_dvd_pow_sub_pow (p : ℕ) [Fact p.Prime] {e : ℕ} (he : 1 ≤ e)
    {x y : ℤ} (hxy : (p : ℤ) ^ e ∣ (x - y)) :
    (p : ℤ) ^ (e + 1) ∣ (x ^ p - y ^ p) := by
  rcases hxy with ⟨k, hk⟩
  have hx : x = y + (p : ℤ) ^ e * k := by linarith
  rw [hx, add_pow, Finset.sum_range_succ]
  simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, add_sub_cancel_right]
  apply Finset.dvd_sum
  intro i hi
  have hi_lt : i < p := Finset.mem_range.mp hi
  by_cases hi1 : p - i = 1
  · have hi_eq : i = p - 1 := by omega
    subst hi_eq
    rw [hi1, pow_one, ← Nat.choose_symm (Nat.sub_le p 1), hi1, Nat.choose_one_right]
    have hrew : y ^ (p - 1) * ((p : ℤ) ^ e * k) * (p : ℤ) =
        (p : ℤ) ^ (e + 1) * (y ^ (p - 1) * k) := by
      rw [pow_succ]
      ring
    rw [hrew]
    exact dvd_mul_right _ _
  · have hge : 2 ≤ p - i := by omega
    have hexp : e + 1 ≤ e * (p - i) := by nlinarith
    have hdvd_pow : (p : ℤ) ^ (e + 1) ∣ ((p : ℤ) ^ e * k) ^ (p - i) := by
      rw [mul_pow, ← pow_mul]
      exact dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) hexp) _
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdvd_pow _) _

/-- At the prime `p` itself, `buiumDeriv p` drops `p`-adic valuation by at most `1`:
`p^e ∣ (x - y) ⟹ p^(e - 1) ∣ (buiumDeriv p x - buiumDeriv p y)` for all `e ≥ 1`. -/
theorem buiumDeriv_jet_self (p : ℕ) [hp : Fact p.Prime] {e : ℕ} (he : 1 ≤ e)
    {x y : ℤ} (hxy : (p : ℤ) ^ e ∣ (x - y)) :
    (p : ℤ) ^ (e - 1) ∣ (buiumDeriv p x - buiumDeriv p y) := by
  have hp_ne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hmul : (p : ℤ) ^ e ∣ (p : ℤ) * (buiumDeriv p x - buiumDeriv p y) := by
    rw [mul_sub, mul_buiumDeriv, mul_buiumDeriv]
    have hrew : (x - x ^ p) - (y - y ^ p) = (x - y) - (x ^ p - y ^ p) := by ring
    rw [hrew]
    exact dvd_sub hxy (dvd_trans hxy (sub_dvd_pow_sub_pow x y p))
  have heq : (p : ℤ) ^ e = (p : ℤ) * (p : ℤ) ^ (e - 1) := by
    cases e with
    | zero => omega
    | succ m => simp [pow_succ']
  rw [heq] at hmul
  exact (mul_dvd_mul_iff_left hp_ne).mp hmul

end BuiumJet

section BezoutMinimax

open EuclideanDomain UniqueFactorizationMonoid

/-- Buium's map is globally an arithmetic `1`-jet on `ℤ` for the signed core `n / rad(n)`. -/
theorem buiumDeriv_isJet (p : ℕ) [hp : Fact p.Prime] :
    IsJet (divRadical : ℤ → ℤ) (buiumDeriv p) := by
  refine ⟨by simp [buiumDeriv, zero_pow hp.out.ne_zero], fun x y ↦ ?_⟩
  by_cases he : x - y = 0
  · rw [sub_eq_zero.mp he, sub_self, sub_self]
    exact dvd_zero _
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  have h : x - y ∣ (p : ℤ) * (buiumDeriv p x - buiumDeriv p y) := by
    rw [mul_sub, mul_buiumDeriv, mul_buiumDeriv,
      show (x - x ^ p) - (y - y ^ p) = (x - y) - (x ^ p - y ^ p) by ring]
    exact dvd_sub dvd_rfl (sub_dvd_pow_sub_pow x y p)
  by_cases hd : (p : ℤ) ∣ x - y
  · have hs : (p : ℤ) ∣ radical (x - y) :=
      (dvd_radical_iff_of_irreducible hp'.irreducible he).mpr hd
    apply (mul_dvd_mul_iff_left hp'.ne_zero).mp
    apply dvd_trans _ h
    simpa only [radical_mul_divRadical] using mul_dvd_mul hs (dvd_refl (divRadical (x - y)))
  · exact (divRadical_dvd_self _).trans
      ((hp'.coprime_iff_not_dvd.mpr hd).symm.dvd_of_dvd_mul_left h)

/-- Global integer `abc` Wronskian divisibility `abc / rad(abc) ∣ (c * D a - a * D c)` for any
`D : ℤ → ℤ` satisfying `IsJet divRadical D` on a primitive triple `a + b = c`. -/
theorem integer_wronskian {D : ℤ → ℤ} (hD : IsJet divRadical D)
    {a b c : ℤ} (hs : a + b = c) (hab : IsCoprime a b) :
    divRadical (a * b * c) ∣ wronskian D a c := by
  have hac : IsCoprime a c := by
    rw [← hs, add_comm]
    simpa using hab.add_mul_left_right 1
  have hbc : IsCoprime b c := by
    rw [← hs]
    simpa using hab.symm.add_mul_left_right 1
  rw [divRadical_mul (hac.mul_left hbc), divRadical_mul hab]
  exact wronskian_dvd_of_isJet hD hs (divRadical_dvd_self a) (divRadical_dvd_self b)
    (divRadical_dvd_self c) hab.divRadical.isRelPrime hac.divRadical.isRelPrime
    hbc.divRadical.isRelPrime

/-- Bézout attainment of all three `1`-jet congruences and exact Wronskian `a₁ * b₁ * c₁`. -/
theorem exists_optimal_jet_on_triple
    {a c a₁ b₁ c₁ ra rc : ℤ}
    (ha : a = a₁ * ra) (hc : c = c₁ * rc)
    (hcop_ac : IsCoprime ra rc) :
    ∃ u v : ℤ, a₁ ∣ u ∧ c₁ ∣ v ∧ b₁ ∣ (v - u) ∧ c * u - a * v = a₁ * b₁ * c₁ := by
  obtain ⟨x, y, hxy⟩ := hcop_ac
  refine ⟨a₁ * (y * b₁), c₁ * (-x * b₁), dvd_mul_right _ _, dvd_mul_right _ _, ?_, ?_⟩
  · exact dvd_sub (dvd_mul_of_dvd_right (dvd_mul_left _ _) _)
      (dvd_mul_of_dvd_right (dvd_mul_left _ _) _)
  · rw [ha, hc]
    calc _ = a₁ * b₁ * c₁ * (x * ra + y * rc) := by ring
      _ = _ := by rw [hxy, mul_one]

/-- Exact three-site `divRadical` Wronskian attainment on every primitive integer triple. -/
theorem integer_triple_attainment {a b c : ℤ} (hs : a + b = c) (hab : IsCoprime a b) :
    ∃ u v : ℤ, divRadical a ∣ u ∧ divRadical c ∣ v ∧ divRadical b ∣ (v - u) ∧
      c * u - a * v = divRadical (a * b * c) := by
  have hac : IsCoprime a c := by
    rw [← hs, add_comm]
    simpa using hab.add_mul_left_right 1
  have hbc : IsCoprime b c := by
    rw [← hs]
    simpa using hab.symm.add_mul_left_right 1
  have hr : IsCoprime (radical a) (radical c) := by
    have h : IsCoprime (divRadical a * radical a) (divRadical c * radical c) := by
      simpa only [divRadical_mul_radical] using hac
    exact h.of_mul_left_right.of_mul_right_right
  rw [divRadical_mul (hac.mul_left hbc), divRadical_mul hab]
  exact exists_optimal_jet_on_triple divRadical_mul_radical.symm divRadical_mul_radical.symm hr

/-- On three points `{0, a, c}` (`0 ≤ a ≤ c`, `0 < c`), the sharp real affine minimax error is
`|c * u - a * v| / (2 * c)`, with both universal lower optimality and equioscillating attainment. -/
theorem affine_minimax {a c u v : ℝ} (ha : 0 ≤ a) (hac : a ≤ c) (hc : 0 < c) :
    let E := |c * u - a * v| / (2 * c)
    (∀ α β R : ℝ, |β| ≤ R → |u - (α * a + β)| ≤ R → |v - (α * c + β)| ≤ R → E ≤ R) ∧
      ∃ α β : ℝ, |β| = E ∧ |u - (α * a + β)| = E ∧ |v - (α * c + β)| = E := by
  dsimp only
  constructor
  · intro α β R h0 h1 h2
    rw [div_le_iff₀ (by positivity : 0 < 2 * c), abs_le]
    rcases abs_le.mp h0 with ⟨h0l, h0u⟩
    rcases abs_le.mp h1 with ⟨h1l, h1u⟩
    rcases abs_le.mp h2 with ⟨h2l, h2u⟩
    constructor
    · linarith only [mul_le_mul_of_nonneg_left h1l hc.le,
        mul_le_mul_of_nonneg_left h2u ha, mul_le_mul_of_nonneg_left h0l (sub_nonneg.mpr hac)]
    · linarith only [mul_le_mul_of_nonneg_left h1u hc.le,
        mul_le_mul_of_nonneg_left h2l ha, mul_le_mul_of_nonneg_left h0u (sub_nonneg.mpr hac)]
  · let β := (c * u - a * v) / (2 * c)
    have hβ : |β| = |c * u - a * v| / (2 * c) :=
      (abs_div _ _).trans (by rw [abs_of_pos (by positivity : 0 < 2 * c)])
    refine ⟨v / c, β, hβ, ?_, ?_⟩
    · have he : u - (v / c * a + β) = β := by unfold β; field_simp; ring
      rw [he, hβ]
    · have he : v - (v / c * c + β) = -β := by rw [div_mul_cancel₀ _ hc.ne']; ring
      rw [he, abs_neg, hβ]

/-- Three-node minimax certificate on the de Weger triple `2 + 3^10 * 109 = 23^5` (`3^9 / 46`). -/
theorem de_weger_jet_cert :
    let a : ℤ := 2
    let b : ℤ := 3 ^ 10 * 109
    let c : ℤ := 23 ^ 5
    let u : ℤ := 855
    let v : ℤ := -2518569
    let slope : ℚ := -9 / 23
    let shift : ℚ := 3 ^ 9 / 46
    a + b = c ∧
      (23 : ℤ) ^ 4 ∣ v ∧
      (3 : ℤ) ^ 9 ∣ (v - u) ∧
      c * u - a * v = 3 ^ 9 * 23 ^ 4 ∧
      |(0 : ℚ) - (slope * 0 + shift)| = 3 ^ 9 / 46 ∧
      |(u : ℚ) - (slope * a + shift)| = 3 ^ 9 / 46 ∧
      |(v : ℚ) - (slope * c + shift)| = 3 ^ 9 / 46 := by
  refine ⟨by norm_num, ?_, ?_, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨-9, by norm_num⟩
  · exact ⟨-128, by norm_num⟩

end BezoutMinimax

/-! ## Section 4: Function-Field Instantiation — Mason–Stothers `abc` and Polynomial FLT -/

section FunctionFieldAbc

open Polynomial UniqueFactorizationMonoid EuclideanDomain

variable {K : Type*} [Field K] [DecidableEq K]

/-- On `K[X]`, `Polynomial.derivative` is an arithmetic `1`-jet for `divRadical f = f / rad(f)`. -/
theorem derivative_isJet :
    IsJet (divRadical : K[X] → K[X]) Polynomial.derivative := by
  refine ⟨derivative_zero, fun x y ↦ ?_⟩
  rw [← derivative_sub]
  exact divRadical_dvd_derivative _

/-- **Mason–Stothers `abc` Theorem** deduced directly from `wronskian_dvd_of_isJet` applied to
`derivative_isJet`. -/
theorem mason_stothers [CharZero K] {a b c : K[X]}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (habc : a + b = c) (hab : IsCoprime a b)
    (hnc : 0 < a.natDegree ∨ 0 < b.natDegree ∨ 0 < c.natDegree) :
    max a.natDegree (max b.natDegree c.natDegree) + 1 ≤
      (radical (a * b * c)).natDegree := by
  have hac : IsCoprime a c := by
    rw [← habc, add_comm]
    simpa using hab.add_mul_left_right 1
  have hbc : IsCoprime b c := by
    rw [← habc]
    simpa using hab.symm.add_mul_left_right 1
  let w := ArithmeticJets.wronskian Polynomial.derivative a c
  have hdvd : divRadical (a * b * c) ∣ w := by
    rw [divRadical_mul (hac.mul_left hbc), divRadical_mul hab]
    exact wronskian_dvd_of_isJet derivative_isJet habc (divRadical_dvd_self a)
      (divRadical_dvd_self b) (divRadical_dvd_self c) hab.divRadical.isRelPrime
      hac.divRadical.isRelPrime hbc.divRadical.isRelPrime
  have hca : w = Polynomial.wronskian c a := by
    dsimp [w, ArithmeticJets.wronskian, Polynomial.wronskian]; ring
  have hba : w = Polynomial.wronskian b a := by
    dsimp [w, ArithmeticJets.wronskian, Polynomial.wronskian]
    rw [← habc, derivative_add]; ring
  have hbcw : w = Polynomial.wronskian b c := by
    rw [hba, ← habc, wronskian_add_right, wronskian_self_eq_zero, add_zero]
  have hw : w ≠ 0 := by
    intro he
    obtain ⟨hb0, ha0⟩ := hab.symm.wronskian_eq_zero_iff.mp (hba.symm.trans he)
    have hc0 : c.derivative = 0 := by rw [← habc, derivative_add, ha0, hb0, zero_add]
    simp only [derivative_eq_zero] at ha0 hb0 hc0
    omega
  have hbound {x y : K[X]} (h : w = Polynomial.wronskian x y) :
      w.natDegree < x.natDegree + y.natDegree := by
    rw [h] at hw ⊢
    exact natDegree_wronskian_lt_add hw
  have h1 := hbound hca
  have h2 := hbound hba
  have h3 := hbound hbcw
  have hd := Polynomial.natDegree_le_of_dvd hdvd hw
  have hdeg : (divRadical (a * b * c)).natDegree + (radical (a * b * c)).natDegree =
      a.natDegree + b.natDegree + c.natDegree := by
    rw [← Polynomial.natDegree_mul (divRadical_ne_zero (mul_ne_zero (mul_ne_zero ha hb) hc))
      radical_ne_zero, divRadical_mul_radical,
      Polynomial.natDegree_mul (mul_ne_zero ha hb) hc, Polynomial.natDegree_mul ha hb]
  omega

omit [DecidableEq K] in
/-- **Polynomial Fermat's Last Theorem** (`n ≥ 3`), deduced directly from our jet-theoretic
`mason_stothers` theorem rather than delegating to an external library theorem. -/
theorem polynomial_flt [CharZero K] {n : ℕ} (hn : 3 ≤ n) {x y z : K[X]}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hcop : IsCoprime x y) (heq : x ^ n + y ^ n = z ^ n) :
    x.natDegree = 0 ∧ y.natDegree = 0 ∧ z.natDegree = 0 := by
  classical
  by_contra hnot
  have hdeg_pos : 0 < x.natDegree ∨ 0 < y.natDegree ∨ 0 < z.natDegree := by omega
  have hpos : 0 < (x ^ n).natDegree ∨ 0 < (y ^ n).natDegree ∨ 0 < (z ^ n).natDegree := by
    simp only [Polynomial.natDegree_pow]
    rcases hdeg_pos with h | h | h
    · exact Or.inl (Nat.mul_pos (by omega) h)
    · exact Or.inr (Or.inl (Nat.mul_pos (by omega) h))
    · exact Or.inr (Or.inr (Nat.mul_pos (by omega) h))
  have hms := mason_stothers (pow_ne_zero n hx) (pow_ne_zero n hy) (pow_ne_zero n hz)
    heq (hcop.pow (m := n) (n := n)) hpos
  have hprod_ne : x * y * z ≠ 0 := mul_ne_zero (mul_ne_zero hx hy) hz
  have hrad_eq : radical (x ^ n * y ^ n * z ^ n) = radical (x * y * z) := by
    rw [← mul_pow, ← mul_pow, radical_pow _ (by omega)]
  have hrad_le : (radical (x * y * z)).natDegree ≤ x.natDegree + y.natDegree + z.natDegree := by
    have hdvd := Polynomial.natDegree_le_of_dvd (radical_dvd_self (a := x * y * z)) hprod_ne
    rwa [Polynomial.natDegree_mul (mul_ne_zero hx hy) hz, Polynomial.natDegree_mul hx hy] at hdvd
  rw [hrad_eq] at hms
  simp only [Polynomial.natDegree_pow] at hms
  nlinarith [le_max_left (n * x.natDegree) (max (n * y.natDegree) (n * z.natDegree)),
    le_max_right (n * x.natDegree) (max (n * y.natDegree) (n * z.natDegree)),
    le_max_left (n * y.natDegree) (n * z.natDegree),
    le_max_right (n * y.natDegree) (n * z.natDegree)]

end FunctionFieldAbc

/-! ## Section 5: Non-Collapsing Mixed-Characteristic Flow Legs, Free Quotient, & Intersections -/

section MixedCharNonCollapse

/-- The rational-exponent flow algebra `R[Q^{ℚ≥0}]`. -/
abbrev FlowAlg (R : Type*) [CommSemiring R] := AddMonoidAlgebra R ℚ≥0

/-- The formal monomial `Q^q` in `R[Q^{ℚ≥0}]`. -/
noncomputable def Qpow (R : Type*) [CommSemiring R] (q : ℚ≥0) : FlowAlg R :=
  AddMonoidAlgebra.single q 1

local instance flowChar (p : ℕ) [h : Fact p.Prime] : CharP (FlowAlg (ZMod p)) p :=
  CharP.of_ringHom_of_ne_zero (algebraMap (ZMod p) (FlowAlg (ZMod p))) p h.out.ne_zero

/-- **Perfection mod `p`:** Frobenius `f ↦ f ^ p` is surjective on `(ZMod p)[Q^{ℚ≥0}]`. -/
theorem frobenius_surjective_mod_p (p : ℕ) [hp : Fact p.Prime] :
    Function.Surjective (fun f : FlowAlg (ZMod p) ↦ f ^ p) := by
  intro f
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, zero_pow hp.out.ne_zero⟩
  | add g h hg hh =>
    obtain ⟨u, rfl⟩ := hg
    obtain ⟨v, rfl⟩ := hh
    exact ⟨u + v, add_pow_char u v p⟩
  | single q c =>
    refine ⟨AddMonoidAlgebra.single (q / p) c, ?_⟩
    dsimp only
    rw [AddMonoidAlgebra.single_pow, ZMod.pow_card, nsmul_eq_mul,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)]

/-- Frobenius `f ↦ f ^ p` is bijective on `(ZMod p)[Q^{ℚ≥0}]`. -/
theorem frobenius_bijective_mod_p (p : ℕ) [Fact p.Prime] :
    Function.Bijective (fun f : FlowAlg (ZMod p) ↦ f ^ p) :=
  ⟨frobenius_inj _ p, frobenius_surjective_mod_p p⟩

/-- The mixed-characteristic leg element `ξ_p = Q^1 - p` in `ℤ[Q^{ℚ≥0}]`. -/
noncomputable def legElem (p : ℕ) : FlowAlg ℤ :=
  AddMonoidAlgebra.single 1 1 - AddMonoidAlgebra.single 0 (p : ℤ)

/-- General real/rational power leg element `f_a = Q^a - p` in `ℤ[Q^{ℚ≥0}]`. -/
noncomputable def legElemAt (p : ℕ) (a : ℚ≥0) : FlowAlg ℤ :=
  AddMonoidAlgebra.single a 1 - AddMonoidAlgebra.single 0 (p : ℤ)

/-- The leg ideal `I_p = (Q^1 - p)` in `ℤ[Q^{ℚ≥0}]`. -/
noncomputable def legIdeal (p : ℕ) : Ideal (FlowAlg ℤ) :=
  Ideal.span {legElem p}

/-- Integer part `⌊q⌋ : ℕ` of `q : ℚ≥0`. -/
def floorNNRat (q : ℚ≥0) : ℕ :=
  ⌊(q : ℚ)⌋.toNat

lemma natCast_floorNNRat_le (q : ℚ≥0) : (floorNNRat q : ℚ≥0) ≤ q := by
  rw [← NNRat.coe_le_coe]
  have hnn : 0 ≤ ⌊(q : ℚ)⌋ := Int.floor_nonneg.mpr q.coe_nonneg
  have hcast : (((floorNNRat q : ℚ≥0) : ℚ)) = (⌊(q : ℚ)⌋ : ℚ) := by
    dsimp [floorNNRat]
    norm_cast
    exact Int.toNat_of_nonneg hnn
  rw [hcast]
  exact Int.floor_le (q : ℚ)

/-- Fractional part `q - ⌊q⌋ ∈ [0, 1)` in `ℚ≥0`, indexing the free `ℤ`-basis of `FlowAlg ℤ / I_p`
(Proposition 9.1). -/
def fracNNRat (q : ℚ≥0) : ℚ≥0 :=
  q - (floorNNRat q : ℚ≥0)

lemma floorNNRat_add_fracNNRat (q : ℚ≥0) : (floorNNRat q : ℚ≥0) + fracNNRat q = q :=
  add_tsub_cancel_of_le (natCast_floorNNRat_le q)

lemma floorNNRat_add_one (q : ℚ≥0) : floorNNRat (q + 1) = floorNNRat q + 1 := by
  dsimp [floorNNRat]
  have hnn : 0 ≤ ⌊(q : ℚ)⌋ := Int.floor_nonneg.mpr q.coe_nonneg
  rw [Int.floor_add_one]
  omega

lemma fracNNRat_add_one (q : ℚ≥0) : fracNNRat (q + 1) = fracNNRat q := by
  dsimp [fracNNRat]
  rw [floorNNRat_add_one, Nat.cast_add, Nat.cast_one]
  exact add_tsub_add_eq_tsub_right q 1 (floorNNRat q : ℚ≥0)

/-- Additive projection `FlowAlg ℤ →+ (ℚ≥0 →₀ ℤ)` extracting the coefficient map `.coeff`. -/
def coeffAddHom : FlowAlg ℤ →+ (ℚ≥0 →₀ ℤ) where
  toFun := AddMonoidAlgebra.coeff
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp]
lemma coeffAddHom_apply (f : FlowAlg ℤ) : coeffAddHom f = f.coeff := rfl

/-- Canonical free-basis reduction `FlowAlg ℤ →+ (ℚ≥0 →₀ ℤ)` sending `Q^{n + y} ↦ p^n Q^y`
(`n = ⌊q⌋`, `y = q - ⌊q⌋ ∈ [0, 1)`), realizing Proposition 9.1's `ℤ`-free quotient basis. -/
noncomputable def modLeg (p : ℕ) : FlowAlg ℤ →+ (ℚ≥0 →₀ ℤ) :=
  (Finsupp.liftAddHom fun q : ℚ≥0 ↦
    (Finsupp.singleAddHom (fracNNRat q)).comp
      (AddMonoidHom.mulRight ((p : ℤ) ^ floorNNRat q))).comp coeffAddHom

/-- Canonical section `(ℚ≥0 →₀ ℤ) →+ FlowAlg ℤ` lifting free basis coordinates to `FlowAlg ℤ`. -/
noncomputable def liftModLeg : (ℚ≥0 →₀ ℤ) →+ FlowAlg ℤ :=
  Finsupp.liftAddHom fun y : ℚ≥0 ↦ AddMonoidAlgebra.singleAddHom y

lemma modLeg_single (p : ℕ) (q : ℚ≥0) (c : ℤ) :
    modLeg p (AddMonoidAlgebra.single q c) =
      Finsupp.single (fracNNRat q) (c * (p : ℤ) ^ floorNNRat q) := by
  unfold modLeg
  rw [AddMonoidHom.comp_apply, coeffAddHom_apply, AddMonoidAlgebra.coeff_single,
    Finsupp.liftAddHom_apply_single]
  rfl

lemma modLeg_legElem_mul (p : ℕ) (h : FlowAlg ℤ) :
    modLeg p (legElem p * h) = 0 := by
  induction h using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add h₁ h₂ ih₁ ih₂ => rw [mul_add, map_add, ih₁, ih₂, add_zero]
  | single q c =>
    rw [legElem, sub_mul, AddMonoidAlgebra.single_mul_single,
      AddMonoidAlgebra.single_mul_single, map_sub, modLeg_single, modLeg_single]
    rw [add_comm (1 : ℚ≥0) q, zero_add, one_mul, fracNNRat_add_one, floorNNRat_add_one, pow_succ]
    have hmul : c * ((p : ℤ) ^ floorNNRat q * (p : ℤ)) =
        (p : ℤ) * c * (p : ℤ) ^ floorNNRat q := by ring
    rw [hmul, sub_self]

lemma single_add_nat_sub_pow_mem_legIdeal (p : ℕ) :
    ∀ (n : ℕ) (y : ℚ≥0) (c : ℤ),
      AddMonoidAlgebra.single ((n : ℚ≥0) + y) c -
        AddMonoidAlgebra.single y (c * (p : ℤ) ^ n) ∈ legIdeal p
  | 0, y, c => by
    simp [ sub_self]
  | n + 1, y, c => by
    have h1 : legElem p * AddMonoidAlgebra.single ((n : ℚ≥0) + y) c ∈ legIdeal p :=
      Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
    have h2 := single_add_nat_sub_pow_mem_legIdeal p n y (c * (p : ℤ))
    have hsum := Ideal.add_mem (legIdeal p) h1 h2
    have heq : legElem p * AddMonoidAlgebra.single ((n : ℚ≥0) + y) c +
        (AddMonoidAlgebra.single ((n : ℚ≥0) + y) (c * (p : ℤ)) -
          AddMonoidAlgebra.single y (c * (p : ℤ) * (p : ℤ) ^ n)) =
        AddMonoidAlgebra.single (((n + 1 : ℕ) : ℚ≥0) + y) c -
          AddMonoidAlgebra.single y (c * (p : ℤ) ^ (n + 1)) := by
      rw [legElem, sub_mul, AddMonoidAlgebra.single_mul_single,
        AddMonoidAlgebra.single_mul_single, zero_add, one_mul, Nat.cast_add, Nat.cast_one,
        pow_succ]
      have hexp : (1 : ℚ≥0) + ((n : ℚ≥0) + y) = (n : ℚ≥0) + 1 + y := by ring
      have hmul1 : AddMonoidAlgebra.single ((n : ℚ≥0) + y) ((p : ℤ) * c) =
          AddMonoidAlgebra.single ((n : ℚ≥0) + y) (c * (p : ℤ)) := by
        rw [mul_comm]
      have hmul2 : c * (p : ℤ) * (p : ℤ) ^ n = c * ((p : ℤ) ^ n * (p : ℤ)) := by ring
      rw [hexp, hmul1, hmul2]
      abel
    rwa [heq] at hsum

lemma sub_liftModLeg_mem_legIdeal (p : ℕ) (f : FlowAlg ℤ) :
    f - liftModLeg (modLeg p f) ∈ legIdeal p := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f₁ f₂ ih₁ ih₂ =>
    have h := Ideal.add_mem (legIdeal p) ih₁ ih₂
    have heq : (f₁ - liftModLeg (modLeg p f₁)) + (f₂ - liftModLeg (modLeg p f₂)) =
        (f₁ + f₂) - liftModLeg (modLeg p (f₁ + f₂)) := by
      rw [map_add, map_add]
      abel
    rwa [heq] at h
  | single q c =>
    rw [modLeg_single]
    have hlift : liftModLeg (Finsupp.single (fracNNRat q) (c * (p : ℤ) ^ floorNNRat q)) =
        AddMonoidAlgebra.single (fracNNRat q) (c * (p : ℤ) ^ floorNNRat q) := by
      simp [liftModLeg]
    rw [hlift]
    have hq_eq : AddMonoidAlgebra.single q c =
        AddMonoidAlgebra.single ((floorNNRat q : ℚ≥0) + fracNNRat q) c := by
      rw [floorNNRat_add_fracNNRat]
    rw [hq_eq]
    exact single_add_nat_sub_pow_mem_legIdeal p (floorNNRat q) (fracNNRat q) c

/-- **Exact Free-Basis Quotient Theorem (Proposition 9.1):** An element `f ∈ ℤ[Q^{ℚ≥0}]` belongs to
the mixed-characteristic leg ideal `(Q^1 - p)` if and only if its free `ℤ`-basis projection
`modLeg p f` vanishes identically. -/
theorem mem_legIdeal_iff_modLeg_eq_zero (p : ℕ) (f : FlowAlg ℤ) :
    f ∈ legIdeal p ↔ modLeg p f = 0 := by
  constructor
  · intro hf
    rw [legIdeal, Ideal.mem_span_singleton] at hf
    rcases hf with ⟨h, rfl⟩
    exact modLeg_legElem_mul p h
  · intro h0
    have hmem := sub_liftModLeg_mem_legIdeal p f
    rw [h0, map_zero, sub_zero] at hmem
    exact hmem

/-- **Torsion-Freeness of `ℤ[Q^{ℚ≥0}] / (Q^1 - p)` over `ℤ`:** Multiplication by any non-zero
integer `k ≠ 0` has trivial kernel modulo `legIdeal p` (in particular `legIdeal p ∩ ℤ = (0)`). -/
theorem legIdeal_quotient_torsionFree (p : ℕ) {k : ℤ} (hk : k ≠ 0) (f : FlowAlg ℤ) :
    (k : FlowAlg ℤ) * f ∈ legIdeal p ↔ f ∈ legIdeal p := by
  rw [mem_legIdeal_iff_modLeg_eq_zero, mem_legIdeal_iff_modLeg_eq_zero]
  have hsmul : modLeg p ((k : FlowAlg ℤ) * f) = k • modLeg p f := by
    rw [← zsmul_eq_mul, map_zsmul]
  rw [hsmul]
  constructor
  · intro h0
    ext y
    have hy : (k • modLeg p f) y = 0 := by rw [h0]; rfl
    change k * (modLeg p f y) = 0 at hy
    exact (mul_eq_zero.mp hy).resolve_left hk
  · intro h0
    rw [h0, smul_zero]

lemma legElem_ne_zero (p : ℕ) : legElem p ≠ 0 := by
  intro h
  have := congrArg (fun f : FlowAlg ℤ ↦ f.coeff 1) h
  simp [legElem] at this

/-- **Free Graded Pieces `(I_p)^m / (I_p)^(m + 1) ≃ FlowAlg ℤ / I_p`:** For every `m ≥ 0`,
`(Q^1 - p)^m * f ∈ (Q^1 - p)^(m + 1)` if and only if `modLeg p f = 0`. -/
theorem legElem_pow_mul_mem_pow_succ_iff (p : ℕ) (m : ℕ) (f : FlowAlg ℤ) :
    legElem p ^ m * f ∈ legIdeal p ^ (m + 1) ↔ modLeg p f = 0 := by
  rw [← mem_legIdeal_iff_modLeg_eq_zero, legIdeal, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨h, hh⟩
    refine ⟨h, mul_left_cancel₀ (pow_ne_zero m (legElem_ne_zero p)) ?_⟩
    calc legElem p ^ m * f = legElem p ^ (m + 1) * h := hh
      _ = legElem p ^ m * (legElem p * h) := by rw [pow_succ]; ring
  · rintro ⟨h, rfl⟩
    exact ⟨h, by rw [pow_succ]; ring⟩

/-- **Refutation of Infinitesimal Collapse:** For every `p > 0` and every `m ≥ 0`,
`legIdeal p ^ m ≠ legIdeal p ^ (m + 1)` (proved with zero analytic/real imports via `modLeg`). -/
theorem legIdeal_pow_ne_succ (p : ℕ) (_hp : 0 < p) (m : ℕ) :
    legIdeal p ^ m ≠ legIdeal p ^ (m + 1) := by
  intro heq
  have hmem : legElem p ^ m * 1 ∈ legIdeal p ^ (m + 1) := by
    rw [mul_one, ← heq]
    exact Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_singleton _)) m
  rw [legElem_pow_mul_mem_pow_succ_iff] at hmem
  have hone : (modLeg p 1) 0 = 1 := by
    change (modLeg p (AddMonoidAlgebra.single 0 1)) 0 = 1
    rw [modLeg_single]
    have hf0 : fracNNRat 0 = 0 := by simp [fracNNRat, floorNNRat]
    have hn0 : floorNNRat 0 = 0 := by simp [floorNNRat]
    rw [hf0, hn0, pow_zero, mul_one, Finsupp.single_eq_same]
  rw [hmem] at hone
  exact one_ne_zero hone.symm

/-- Even though `(ZMod p)[Q^{ℚ≥0}]` is perfect, `legIdeal p ≠ legIdeal p ^ 2`. -/
theorem legIdeal_ne_sq (p : ℕ) (hp : 0 < p) :
    legIdeal p ≠ legIdeal p ^ 2 := by
  simpa only [pow_one] using legIdeal_pow_ne_succ p hp 1

/-- On the integral-exponent polynomial subring `ℤ[X]`, `(X - p)` is a prime ideal. -/
theorem polyLegIdeal_isPrime (p : ℕ) :
    (Ideal.span ({Polynomial.X - Polynomial.C (p : ℤ)} : Set ℤ[X])).IsPrime := by
  have hker : RingHom.ker (Polynomial.evalRingHom (p : ℤ)) =
      Ideal.span ({Polynomial.X - Polynomial.C (p : ℤ)} : Set ℤ[X]) := by
    ext f
    rw [RingHom.mem_ker, Polynomial.coe_evalRingHom, Ideal.mem_span_singleton,
      Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
  rw [← hker]
  exact RingHom.ker_isPrime _

lemma pow_eq_and_pow_eq_imp_mul_pow_sub_one_eq_zero {S : Type*} [CommRing S]
    {x p : S} {u v : ℕ} (hvu : v ≤ u) (hxv : x ^ v = p) (hxu : x ^ u = p) :
    p * (p ^ (u - v) - 1) = 0 := by
  have hstep : p * x ^ (u - v) = p := by
    calc p * x ^ (u - v) = x ^ v * x ^ (u - v) := by rw [hxv]
      _ = x ^ u := by rw [← pow_add, Nat.add_sub_cancel' hvu]
      _ = p := hxu
  have hk : ∀ k : ℕ, p * x ^ (k * (u - v)) = p := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      calc p * x ^ ((m + 1) * (u - v))
          = (p * x ^ (m * (u - v))) * x ^ (u - v) := by rw [add_mul, one_mul, pow_add, mul_assoc]
        _ = p * x ^ (u - v) := by rw [ih]
        _ = p := hstep
  have hpow : p * p ^ (u - v) = p := by
    have hp_sub : p ^ (u - v) = (x ^ v) ^ (u - v) :=
      congrArg (fun z : S ↦ z ^ (u - v)) hxv.symm
    calc p * p ^ (u - v) = p * (x ^ v) ^ (u - v) := congrArg (p * ·) hp_sub
      _ = p * x ^ (v * (u - v)) := by rw [← pow_mul]
      _ = p := hk v
  rw [mul_sub, mul_one, hpow, sub_self]

lemma dvd_coeff_zero_mul_legElemAt (p : ℕ) {a : ℚ≥0} (ha : 0 < a) (g : FlowAlg ℤ) :
    (p : ℤ) ∣ (g * legElemAt p a).coeff 0 := by
  induction g using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add g₁ g₂ ih₁ ih₂ =>
    rw [add_mul]
    change (p : ℤ) ∣ (g₁ * legElemAt p a).coeff 0 + (g₂ * legElemAt p a).coeff 0
    exact dvd_add ih₁ ih₂
  | single q c =>
    rw [legElemAt, mul_sub, AddMonoidAlgebra.single_mul_single,
      AddMonoidAlgebra.single_mul_single, mul_one, add_zero]
    have hqa_ne : q + a ≠ 0 := ne_of_gt (add_pos_of_nonneg_of_pos (zero_le : 0 ≤ q) ha)
    change (p : ℤ) ∣ (AddMonoidAlgebra.single (q + a) c).coeff 0 -
      (AddMonoidAlgebra.single q (c * (p : ℤ))).coeff 0
    have h1 : (AddMonoidAlgebra.single (q + a) c).coeff 0 = 0 := by
      simp [hqa_ne]
    rw [h1, zero_sub, dvd_neg]
    by_cases hq0 : q = 0
    · subst hq0
      simp [dvd_mul_left]
    · simp [hq0]

/-- **Exact Two-Translate Scalar Intersection Theorem (`Jet-rigidity.tex` Section 9):**
For coprime exponents `1 ≤ v < u`, positive step `q₀ > 0` in `ℚ≥0`, and integer `p ≥ 2`,
`(Q^(v • q₀) - p, Q^(u • q₀) - p) ∩ ℤ = (p * (p^(u - v) - 1))` in `FlowAlg ℤ`. -/
theorem two_leg_scalar_intersection_iff {p u v : ℕ} (hp : 2 ≤ p) (hv : 1 ≤ v) (hvu : v < u)
    (hcop : Nat.Coprime u v) {q₀ : ℚ≥0} (hq₀ : 0 < q₀) (n : ℤ) :
    AddMonoidAlgebra.single 0 n ∈
        Ideal.span ({legElemAt p (v • q₀), legElemAt p (u • q₀)} : Set (FlowAlg ℤ)) ↔
      ((p : ℤ) * ((p : ℤ) ^ (u - v) - 1)) ∣ n := by
  classical
  let I : Ideal (FlowAlg ℤ) :=
    Ideal.span ({legElemAt p (v • q₀), legElemAt p (u • q₀)} : Set (FlowAlg ℤ))
  change AddMonoidAlgebra.single 0 n ∈ I ↔ _
  constructor
  · intro hmem
    rw [Ideal.mem_span_pair] at hmem
    rcases hmem with ⟨g, h, hgh⟩
    -- 1. Divisibility by `p` via constant-term evaluation at `Q = 0`:
    have hp_dvd : (p : ℤ) ∣ n := by
      have ha_pos : 0 < v • q₀ := nsmul_pos hq₀ (by omega)
      have hb_pos : 0 < u • q₀ := nsmul_pos hq₀ (by omega)
      have hc := congrArg (fun f : FlowAlg ℤ ↦ f.coeff 0) hgh
      change (g * legElemAt p (v • q₀)).coeff 0 + (h * legElemAt p (u • q₀)).coeff 0 =
        (AddMonoidAlgebra.single 0 n).coeff 0 at hc
      simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at hc
      rw [← hc]
      exact dvd_add (dvd_coeff_zero_mul_legElemAt p ha_pos g)
        (dvd_coeff_zero_mul_legElemAt p hb_pos h)
    -- 2. Divisibility by `p^(u - v) - 1` via character evaluation on `ℕ • q₀` into `ZMod M`:
    have hd_pos : 1 ≤ u - v := by omega
    have hpow_ge : 2 ≤ p ^ (u - v) :=
      le_trans hp (Nat.le_self_pow (by omega : u - v ≠ 0) p)
    let M : ℕ := p ^ (u - v) - 1
    have hM_cast : (M : ℤ) = (p : ℤ) ^ (u - v) - 1 := by
      dsimp [M]
      rw [Nat.cast_sub (by omega : 1 ≤ p ^ (u - v)), Nat.cast_pow, Nat.cast_one]
    have hM_dvd : ((p : ℤ) ^ (u - v) - 1) ∣ n := by
      rw [← hM_cast, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hpM : (p : ZMod M) ^ (u - v) = 1 := by
        have hzero : ((M : ℤ) : ZMod M) = 0 := by simp
        rw [hM_cast] at hzero
        push_cast at hzero
        exact sub_eq_zero.mp hzero
      let pu : (ZMod M)ˣ :=
        { val := (p : ZMod M)
          inv := (p : ZMod M) ^ (u - v - 1)
          val_inv := by rw [← pow_succ', Nat.sub_add_cancel hd_pos, hpM]
          inv_val := by rw [← pow_succ, Nat.sub_add_cancel hd_pos, hpM] }
      have hpu_pow : pu ^ ((u : ℤ) - (v : ℤ)) = 1 := by
        have hsub : (u : ℤ) - (v : ℤ) = ((u - v : ℕ) : ℤ) := by omega
        rw [hsub, zpow_natCast]
        ext
        exact hpM
      rcases hcop.isCoprime with ⟨x, y, hxy⟩
      let αu : (ZMod M)ˣ := pu ^ (x + y)
      let α : ZMod M := αu.val
      have hαv : α ^ v = (p : ZMod M) := by
        have hu_eq : αu ^ v = pu := by
          rw [← zpow_natCast, ← zpow_mul]
          have hexp : (x + y) * (v : ℤ) = 1 + ((u : ℤ) - (v : ℤ)) * (-x) := by
            linear_combination hxy
          rw [hexp, zpow_add, zpow_one, zpow_mul, hpu_pow, one_zpow, mul_one]
        exact congrArg Units.val hu_eq
      have hαu : α ^ u = (p : ZMod M) := by
        have hu_eq : αu ^ u = pu := by
          rw [← zpow_natCast, ← zpow_mul]
          have hexp : (x + y) * (u : ℤ) = 1 + ((u : ℤ) - (v : ℤ)) * y := by
            linear_combination hxy
          rw [hexp, zpow_add, zpow_one, zpow_mul, hpu_pow, one_zpow, mul_one]
        exact congrArg Units.val hu_eq
      let termVal : ℚ≥0 → ℤ →+ ZMod M := fun q ↦
        if hk : ∃ k : ℕ, q = k • q₀ then
          (AddMonoidHom.mulRight (α ^ Classical.choose hk)).comp (Int.castAddHom (ZMod M))
        else 0
      let Φ : FlowAlg ℤ →+ ZMod M := (Finsupp.liftAddHom termVal).comp coeffAddHom
      have hnsmul_inj : ∀ {a b : ℕ}, a • q₀ = b • q₀ → a = b := by
        intro a b hab
        rw [nsmul_eq_mul, nsmul_eq_mul] at hab
        have hcast := mul_right_cancel₀ hq₀.ne' hab
        exact Nat.cast_injective hcast
      have hΦ_single_mul : ∀ (k : ℕ) (c : ℤ),
          Φ (AddMonoidAlgebra.single (k • q₀) c) = (c : ZMod M) * α ^ k := by
        intro k c
        have hex : ∃ m : ℕ, k • q₀ = m • q₀ := ⟨k, rfl⟩
        have hch : Classical.choose hex = k := (hnsmul_inj (Classical.choose_spec hex)).symm
        change Finsupp.liftAddHom termVal (coeffAddHom (AddMonoidAlgebra.single (k • q₀) c)) = _
        rw [coeffAddHom_apply, AddMonoidAlgebra.coeff_single, Finsupp.liftAddHom_apply_single]
        dsimp only [termVal]
        simp only [hex, ↓reduceDIte, hch]
        rfl
      have hΦ_single_non : ∀ (q : ℚ≥0) (c : ℤ), (¬ ∃ k : ℕ, q = k • q₀) →
          Φ (AddMonoidAlgebra.single q c) = 0 := by
        intro q c hnot
        change Finsupp.liftAddHom termVal (coeffAddHom (AddMonoidAlgebra.single q c)) = 0
        rw [coeffAddHom_apply, AddMonoidAlgebra.coeff_single, Finsupp.liftAddHom_apply_single]
        dsimp only [termVal]
        simp only [hnot, ↓reduceDIte]
        rfl
      have hΦ_kill : ∀ (m : ℕ), α ^ m = (p : ZMod M) → ∀ (f : FlowAlg ℤ),
          Φ (f * legElemAt p (m • q₀)) = 0 := by
        intro m hαm f
        induction f using AddMonoidAlgebra.induction_linear with
        | zero => simp
        | add f₁ f₂ ih₁ ih₂ => rw [add_mul, map_add, ih₁, ih₂, add_zero]
        | single q c =>
          rw [legElemAt, mul_sub, AddMonoidAlgebra.single_mul_single,
            AddMonoidAlgebra.single_mul_single, mul_one, add_zero, map_sub]
          by_cases hk : ∃ k : ℕ, q = k • q₀
          · rcases hk with ⟨k, rfl⟩
            have hadd : k • q₀ + m • q₀ = (k + m) • q₀ := (add_nsmul q₀ k m).symm
            rw [hadd, hΦ_single_mul, hΦ_single_mul]
            push_cast
            rw [pow_add, hαm]
            ring
          · have hnot2 : ¬ ∃ K : ℕ, q + m • q₀ = K • q₀ := by
              rintro ⟨K, hK⟩
              by_cases hKm : m ≤ K
              · apply hk
                refine ⟨K - m, ?_⟩
                have hsplit : K • q₀ = (K - m) • q₀ + m • q₀ := by
                  rw [← add_nsmul, Nat.sub_add_cancel hKm]
                rw [hsplit] at hK
                exact add_right_cancel hK
              · have hlt : K • q₀ < m • q₀ := by
                  rw [nsmul_eq_mul, nsmul_eq_mul]
                  exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (by omega)) hq₀
                have hle : m • q₀ ≤ q + m • q₀ := le_add_of_nonneg_left (zero_le : 0 ≤ q)
                exact not_lt_of_ge hle (hK ▸ hlt)
            rw [hΦ_single_non _ _ hnot2, hΦ_single_non _ _ hk, sub_self]
      have hΦ_eq := congrArg Φ hgh
      rw [map_add, hΦ_kill v hαv g, hΦ_kill u hαu h, zero_add] at hΦ_eq
      have h0 : (0 : ℚ≥0) = (0 : ℕ) • q₀ := (zero_nsmul q₀).symm
      rw [h0, hΦ_single_mul 0 n, pow_zero, mul_one] at hΦ_eq
      exact hΦ_eq.symm
    have hcop_pM : IsCoprime (p : ℤ) ((p : ℤ) ^ (u - v) - 1) := by
      refine ⟨(p : ℤ) ^ (u - v - 1), -1, ?_⟩
      have hp_pow : (p : ℤ) ^ (u - v - 1) * (p : ℤ) = (p : ℤ) ^ (u - v) := by
        rw [← pow_succ, Nat.sub_add_cancel hd_pos]
      linear_combination hp_pow
    exact hcop_pM.mul_dvd hp_dvd hM_dvd
  · rintro ⟨k, rfl⟩
    let π : FlowAlg ℤ →+* (FlowAlg ℤ ⧸ I) := Ideal.Quotient.mk I
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have hcast : ∀ m : ℤ, AddMonoidAlgebra.single (0 : ℚ≥0) m = (m : FlowAlg ℤ) := by
      intro m
      exact (map_intCast (AddMonoidAlgebra.singleZeroRingHom : ℤ →+* FlowAlg ℤ) m).symm
    let xQ : FlowAlg ℤ ⧸ I := π (AddMonoidAlgebra.single q₀ 1)
    have hxv : xQ ^ v = (p : FlowAlg ℤ ⧸ I) := by
      have hmem_v : legElemAt p (v • q₀) ∈ I :=
        Ideal.subset_span (by simp)
      have h0 : π (legElemAt p (v • q₀)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem_v
      have hpow : (AddMonoidAlgebra.single q₀ (1 : ℤ)) ^ v =
          AddMonoidAlgebra.single (v • q₀) 1 := by
        rw [AddMonoidAlgebra.single_pow, one_pow]
      dsimp [legElemAt, xQ] at h0 ⊢
      rw [← map_pow, hpow]
      rw [map_sub, hcast (p : ℤ), map_intCast] at h0
      exact sub_eq_zero.mp h0
    have hxu : xQ ^ u = (p : FlowAlg ℤ ⧸ I) := by
      have hmem_u : legElemAt p (u • q₀) ∈ I :=
        Ideal.subset_span (by simp)
      have h0 : π (legElemAt p (u • q₀)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem_u
      have hpow : (AddMonoidAlgebra.single q₀ (1 : ℤ)) ^ u =
          AddMonoidAlgebra.single (u • q₀) 1 := by
        rw [AddMonoidAlgebra.single_pow, one_pow]
      dsimp [legElemAt, xQ] at h0 ⊢
      rw [← map_pow, hpow]
      rw [map_sub, hcast (p : ℤ), map_intCast] at h0
      exact sub_eq_zero.mp h0
    have hkill := pow_eq_and_pow_eq_imp_mul_pow_sub_one_eq_zero hvu.le hxv hxu
    change π (AddMonoidAlgebra.single 0 (((p : ℤ) * ((p : ℤ) ^ (u - v) - 1)) * k)) = 0
    rw [hcast, map_intCast]
    push_cast
    rw [hkill, zero_mul]

end MixedCharNonCollapse

/-! ## Section 6: Global All-`ℤ` Localized de Weger Certificates and Exact Optimality -/

section LocalizedMinimax

/-! ### Part 6A: Cap-`(10, 5)` All-`ℤ` Witness and Exact Optimality (`11 * 3^9 / 23`) -/

/-- Least nonnegative residue `(12 * x) % 23` driving the cap-`(10, 5)` localized de Weger jet. -/
def deWegerRes (x : ℤ) : ℤ :=
  (12 * x) % 23

lemma deWegerRes_bounds (x : ℤ) : 0 ≤ deWegerRes x ∧ deWegerRes x ≤ 22 := by
  dsimp [deWegerRes]
  have h1 : 0 ≤ (12 * x) % 23 := Int.emod_nonneg (12 * x) (by norm_num)
  have h2 : (12 * x) % 23 < 23 := Int.emod_lt_of_pos (12 * x) (by norm_num)
  omega

lemma twentyThree_dvd_deWegerNum (x : ℤ) :
    (23 : ℤ) ∣ (-9 * x + 3 ^ 9 * deWegerRes x) := by
  refine ⟨855 * deWegerRes x + 9 * x - 18 * ((12 * x) / 23), ?_⟩
  have hr : deWegerRes x = 12 * x - 23 * ((12 * x) / 23) := by
    dsimp [deWegerRes]
    have := Int.mul_ediv_add_emod (12 * x) 23
    omega
  rw [hr]
  ring

/-- Global cap-`(10, 5)` localized de Weger jet `D₁(x) = (-9 * x + 3^9 * ((12 * x) % 23)) / 23`. -/
def deWegerLocJet (x : ℤ) : ℤ :=
  (-9 * x + 3 ^ 9 * deWegerRes x) / 23

lemma mul_deWegerLocJet (x : ℤ) :
    23 * deWegerLocJet x = -9 * x + 3 ^ 9 * deWegerRes x :=
  Int.mul_ediv_cancel' (twentyThree_dvd_deWegerNum x)

theorem deWegerLocJet_zero : deWegerLocJet 0 = 0 := by
  norm_num [deWegerLocJet, deWegerRes]

/-- `deWegerLocJet` satisfies the exact cap-`10` jet congruence at `p = 3` across
**all `x, y : ℤ`**. -/
theorem deWegerLocJet_jet_three {k : ℕ} (hk1 : 1 ≤ k) (hk10 : k ≤ 10)
    (x y : ℤ) (hxy : (3 : ℤ) ^ k ∣ (x - y)) :
    (3 : ℤ) ^ (k - 1) ∣ (deWegerLocJet x - deWegerLocJet y) := by
  have hcop : IsCoprime ((3 : ℤ) ^ (k - 1)) (23 : ℤ) :=
    IsCoprime.pow_left ⟨8, -1, by norm_num⟩
  apply hcop.dvd_of_dvd_mul_left
  have hmul : 23 * (deWegerLocJet x - deWegerLocJet y) =
      -9 * (x - y) + 3 ^ 9 * (deWegerRes x - deWegerRes y) := by
    linarith [mul_deWegerLocJet x, mul_deWegerLocJet y]
  rw [hmul]
  have hd1 : (3 : ℤ) ^ (k - 1) ∣ -9 * (x - y) :=
    dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow (3 : ℤ) (by omega)) hxy) (-9)
  have hd2 : (3 : ℤ) ^ (k - 1) ∣ (3 : ℤ) ^ 9 * (deWegerRes x - deWegerRes y) :=
    dvd_mul_of_dvd_left (pow_dvd_pow (3 : ℤ) (by omega)) _
  exact dvd_add hd1 hd2

/-- `deWegerLocJet` satisfies the infinite-cap (hence cap-`5`) jet congruence at `p = 23` across
**all `x, y : ℤ`**. -/
theorem deWegerLocJet_jet_twentyThree {k : ℕ} (hk1 : 1 ≤ k)
    (x y : ℤ) (hxy : (23 : ℤ) ^ k ∣ (x - y)) :
    (23 : ℤ) ^ (k - 1) ∣ (deWegerLocJet x - deWegerLocJet y) := by
  have h23 : (23 : ℤ) ∣ (x - y) := by
    simpa only [pow_one] using dvd_trans (pow_dvd_pow (23 : ℤ) hk1) hxy
  rcases h23 with ⟨m, hm⟩
  have hres : deWegerRes x = deWegerRes y := by
    dsimp [deWegerRes]
    have hx : 12 * x = 12 * y + 12 * m * 23 := by linarith
    rw [hx, Int.add_mul_emod_self_right]
  have hmul : 23 * (deWegerLocJet x - deWegerLocJet y) = -9 * (x - y) := by
    linarith [mul_deWegerLocJet x, mul_deWegerLocJet y, hres]
  have hdvd : (23 : ℤ) ^ k ∣ 23 * (deWegerLocJet x - deWegerLocJet y) := by
    rw [hmul]
    exact dvd_mul_of_dvd_right hxy (-9)
  have hpow : (23 : ℤ) ^ k = 23 * (23 : ℤ) ^ (k - 1) := by
    cases k with
    | zero => omega
    | succ r => simp [pow_succ']
  rw [hpow] at hdvd
  exact (mul_dvd_mul_iff_left (by norm_num : (23 : ℤ) ≠ 0)).mp hdvd

/-- `deWegerLocJet` achieves exact Wronskian `3^9 * 23^4` on `2 + 3^10 * 109 = 23^5`. -/
theorem deWegerLocJet_wronskian :
    wronskian deWegerLocJet 2 (23 ^ 5) = 3 ^ 9 * 23 ^ 4 := by
  norm_num [wronskian, deWegerLocJet, deWegerRes]

/-- Global uniform affine error bound `|(D₁ x : F) - (-9/23 * x + 11 * 3^9 / 23)| ≤ 11 * 3^9 / 23`
valid across **all `x : ℤ`** and over any linearly ordered field `F` (including `ℚ` and `ℝ`). -/
theorem deWegerLocJet_affine_error {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (x : ℤ) :
    |(deWegerLocJet x : F) - ((-9 / 23 : F) * (x : F) + (11 * 3 ^ 9 / 23 : F))| ≤
      (11 * 3 ^ 9 / 23 : F) := by
  have hmul : (23 : F) * (deWegerLocJet x : F) = -9 * (x : F) + 3 ^ 9 * (deWegerRes x : F) := by
    exact_mod_cast mul_deWegerLocJet x
  obtain ⟨hl, hu⟩ := deWegerRes_bounds x
  have hl' : (0 : F) ≤ (deWegerRes x : F) := by exact_mod_cast hl
  have hu' : (deWegerRes x : F) ≤ 22 := by exact_mod_cast hu
  have hdiff : (deWegerLocJet x : F) - ((-9 / 23 : F) * (x : F) + (11 * 3 ^ 9 / 23 : F)) =
      (3 ^ 9 / 23 : F) * ((deWegerRes x : F) - 11) := by
    apply mul_left_cancel₀ (by norm_num : (23 : F) ≠ 0)
    calc (23 : F) * ((deWegerLocJet x : F) - ((-9 / 23 : F) * (x : F) + (11 * 3 ^ 9 / 23 : F)))
        = (23 : F) * (deWegerLocJet x : F) + 9 * (x : F) - 11 * 3 ^ 9 := by ring
      _ = 3 ^ 9 * ((deWegerRes x : F) - 11) := by rw [hmul]; ring
      _ = (23 : F) * ((3 ^ 9 / 23 : F) * ((deWegerRes x : F) - 11)) := by ring
  rw [hdiff, abs_le]
  constructor <;> linarith

/-- **Lemma 6.1 (`slope_forces_period` from `Jet-rigidity.tex`):** Whenever the affine error `E`
satisfies `2 * E / A + |p * n * s - K| < 1` with `IsCoprime L (n * p * A)` and
`n * p * A + L ≤ c`, the tilted integer sequence `T(x) = p * n * D(x) - K * x` is constant
modulo `L'` across the entire interval `[0, c]`. -/
theorem slope_forces_period {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {D : ℤ → ℤ} {c p A n L L' K : ℤ} {s t E : F}
    (hA : 0 < A) (hL : 0 ≤ L) (hh_pos : 1 ≤ n * (p * A))
    (hfit_int : n * (p * A) + L ≤ c)
    (hcop : IsCoprime L (n * (p * A)))
    (hL_dvd : L' ∣ L)
    (hstep_p : ∀ x : ℤ, 0 ≤ x → x + n * (p * A) ≤ c → A ∣ (D (x + n * (p * A)) - D x))
    (hstep_r : ∀ x : ℤ, 0 ≤ x → x + L ≤ c → L' ∣ (D (x + L) - D x))
    (herr : ∀ x : ℤ, 0 ≤ x → x ≤ c → |(D x : F) - (s * (x : F) + t)| ≤ E)
    (hsmall : (2 * E) / (A : F) + |(p : F) * (n : F) * s - (K : F)| < 1) :
    ∀ x : ℤ, 0 ≤ x → x ≤ c → L' ∣ ((p * n * D x - K * x) - p * n * D 0) := by
  let h : ℤ := n * (p * A)
  let T : ℤ → ℤ := fun x ↦ p * n * D x - K * x
  -- 1. Exact periodicity `T (x + h) = T x` on `[0, c]`:
  have hper1 : ∀ x : ℤ, 0 ≤ x → x + h ≤ c → T (x + h) = T x := by
    intro x hx0 hxc
    rcases hstep_p x hx0 hxc with ⟨m, hm⟩
    have hx_le : x ≤ c := by dsimp [h] at hh_pos hxc; omega
    have hxh0 : 0 ≤ x + h := by dsimp [h] at hh_pos ⊢; omega
    have he1 := herr x hx0 hx_le
    have he2 := herr (x + h) hxh0 hxc
    have hA_pos : (0 : F) < (A : F) := by exact_mod_cast hA
    have hm_cast : ((D (x + h) : F) - (D x : F)) = (A : F) * (m : F) := by exact_mod_cast hm
    have hident : (A : F) * ((m : F) - (K : F)) =
        ((D (x + h) : F) - (s * ((x + h : ℤ) : F) + t)) -
          ((D x : F) - (s * (x : F) + t)) +
          (A : F) * ((p : F) * (n : F) * s - (K : F)) := by
      dsimp [h] at hm_cast ⊢
      push_cast
      linarith
    rcases abs_le.mp he1 with ⟨he1l, he1u⟩
    rcases abs_le.mp he2 with ⟨he2l, he2u⟩
    have hlt_small : 2 * E + (A : F) * |(p : F) * (n : F) * s - (K : F)| < (A : F) := by
      have := (mul_lt_mul_iff_right₀ hA_pos).mpr hsmall
      rw [mul_add, mul_div_cancel₀ _ hA_pos.ne', mul_one] at this
      exact this
    have habs_pns := le_abs_self ((p : F) * (n : F) * s - (K : F))
    have habs_pns_neg := neg_le_abs ((p : F) * (n : F) * s - (K : F))
    have hup : (A : F) * ((m : F) - (K : F)) < (A : F) * 1 := by
      nlinarith [mul_le_mul_of_nonneg_left habs_pns hA_pos.le]
    have hlo : (A : F) * (-1 : F) < (A : F) * ((m : F) - (K : F)) := by
      nlinarith [mul_le_mul_of_nonneg_left habs_pns_neg hA_pos.le]
    have hlt1 : (m : F) - (K : F) < 1 := (mul_lt_mul_iff_right₀ hA_pos).mp hup
    have hgt1 : (-1 : F) < (m : F) - (K : F) := (mul_lt_mul_iff_right₀ hA_pos).mp hlo
    have hlt_z : m - K < 1 := by exact_mod_cast hlt1
    have hgt_z : (-1 : ℤ) < m - K := by exact_mod_cast hgt1
    have hmK : m = K := by omega
    subst hmK
    dsimp [T, h] at hm ⊢
    linear_combination p * n * hm
  -- 2. Iterate periodicity to reduce every `x ∈ [0, c]` to `x % h`:
  have hper_nat : ∀ (k : ℕ) (y : ℤ), 0 ≤ y → y + (k : ℤ) * h ≤ c → T (y + (k : ℤ) * h) = T y := by
    intro k
    induction k with
    | zero => intro y _ _; simp
    | succ m ih =>
      intro y hy0 hyc
      have hstep1 : y + ((m + 1 : ℕ) : ℤ) * h = (y + (m : ℤ) * h) + h := by push_cast; ring
      rw [hstep1]
      have hym0 : 0 ≤ y + (m : ℤ) * h := by
        have hm_nn : (0 : ℤ) ≤ (m : ℤ) * h := mul_nonneg (Nat.cast_nonneg m) (by dsimp [h]; omega)
        omega
      rw [hper1 (y + (m : ℤ) * h) hym0 (hstep1 ▸ hyc)]
      have hh_ge1 : 1 ≤ h := hh_pos
      exact ih y hy0 (by linarith)
  have hh0 : 0 < h := by dsimp [h]; omega
  have hmod : ∀ x : ℤ, 0 ≤ x → x ≤ c → T x = T (x % h) := by
    intro x hx0 hxc
    have hq_nn : 0 ≤ x / h := Int.ediv_nonneg hx0 hh0.le
    let k : ℕ := (x / h).toNat
    have hk_eq : (k : ℤ) = x / h := Int.toNat_of_nonneg hq_nn
    have hx_decomp : (x % h) + (k : ℤ) * h = x := by
      rw [hk_eq, mul_comm, add_comm]
      exact Int.mul_ediv_add_emod x h
    have hr0 : 0 ≤ x % h := Int.emod_nonneg x hh0.ne'
    have := hper_nat k (x % h) hr0 (hx_decomp.symm ▸ hxc)
    rwa [hx_decomp] at this
  -- 3. Step by `L` modulo `h` preserves residue modulo `L'`:
  have hstep_mod : ∀ r : ℤ, 0 ≤ r → r < h → L' ∣ (T ((r + L) % h) - T r) := by
    intro r hr0 hrh
    have hrL_nn : 0 ≤ r + L := by omega
    have hrL_le : r + L ≤ c := by dsimp [h] at hrh; omega
    rw [← hmod (r + L) hrL_nn hrL_le]
    have hTdiff : T (r + L) - T r = p * n * (D (r + L) - D r) - K * L := by
      dsimp [T]; ring
    rw [hTdiff]
    exact dvd_sub (dvd_mul_of_dvd_right (hstep_r r hr0 hrL_le) (p * n))
      (dvd_mul_of_dvd_right hL_dvd K)
  -- 4. Every multiple `(m * L) % h` (`m : ℕ`) agrees with `T 0` modulo `L'`:
  have hiter_L : ∀ m : ℕ, L' ∣ (T (((m : ℤ) * L) % h) - T 0) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      let r : ℤ := ((k : ℤ) * L) % h
      have hr0 : 0 ≤ r := Int.emod_nonneg _ hh0.ne'
      have hrh : r < h := Int.emod_lt_of_pos _ hh0
      have hmod_step : (((k + 1 : ℕ) : ℤ) * L) % h = (r + L) % h := by
        have h1 : (((k + 1 : ℕ) : ℤ) * L) = (k : ℤ) * L + L := by push_cast; ring
        rw [h1, Int.add_emod ((k : ℤ) * L) L h, Int.add_emod r L h]
        have hr_mod : r % h = r := Int.emod_emod ((k : ℤ) * L) h
        rw [hr_mod]
      rw [hmod_step]
      have hsplit : T ((r + L) % h) - T 0 = (T ((r + L) % h) - T r) + (T r - T 0) := by ring
      rw [hsplit]
      exact dvd_add (hstep_mod r hr0 hrh) ih
  -- 5. Since `IsCoprime L h`, every `x % h` is `((m * L) % h)` for some `m : ℕ`:
  rcases hcop with ⟨u, v, huv⟩
  intro x hx0 hxc
  have hT0 : T 0 = p * n * D 0 := by dsimp [T]; ring
  change L' ∣ (T x - p * n * D 0)
  rw [← hT0, hmod x hx0 hxc]
  have hmu_nn : 0 ≤ (x * u) % h := Int.emod_nonneg _ hh0.ne'
  let m : ℕ := ((x * u) % h).toNat
  have hm_eq : (m : ℤ) = (x * u) % h := Int.toNat_of_nonneg hmu_nn
  have hmL : ((m : ℤ) * L) % h = x % h := by
    have hdiv : h * ((x * u) / h) + (m : ℤ) = x * u := by
      rw [hm_eq]
      exact Int.mul_ediv_add_emod (x * u) h
    have hcong : (m : ℤ) * L = x + (-(((x * u) / h) * L + x * v)) * h := by
      calc (m : ℤ) * L = (x * u - h * ((x * u) / h)) * L := by
            have h1 : (m : ℤ) = x * u - h * ((x * u) / h) := by linarith
            rw [h1]
        _ = x * (u * L + v * h) + (-(((x * u) / h) * L + x * v)) * h := by ring
        _ = x + (-(((x * u) / h) * L + x * v)) * h := by dsimp [h]; rw [huv, mul_one]
    rw [hcong, Int.add_mul_emod_self_right]
  rw [← hmL]
  exact hiter_L m

/-- Dirichlet circle pigeonhole at denominator `23`: for any `α` in a linearly ordered field with
floor, some integer multiple `1 ≤ n ≤ 22` lies within `1 / 23` of an integer `K`. -/
lemma exists_small_circle_multiple {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [FloorRing F] (α : F) :
    ∃ n : ℤ, 1 ≤ n ∧ n ≤ 22 ∧ ∃ K : ℤ, |(n : F) * α - (K : F)| ≤ 1 / 23 := by
  let pt : Fin 22 → F := fun i ↦ ((i.1 + 1 : ℕ) : F) * α
  by_cases hlow : ∃ i : Fin 22, Int.fract (pt i) < 1 / 23
  · rcases hlow with ⟨i, hi⟩
    let n : ℤ := (i.1 + 1 : ℕ)
    refine ⟨n, by omega, by omega, ⌊pt i⌋, ?_⟩
    have hn_pt : (n : F) * α = pt i := by dsimp [n, pt]; norm_cast
    rw [hn_pt, show pt i - (⌊pt i⌋ : F) = Int.fract (pt i) from rfl, abs_le]
    have h0 : 0 ≤ Int.fract (pt i) := Int.fract_nonneg (pt i)
    constructor <;> linarith
  · by_cases hhigh : ∃ i : Fin 22, (22 : F) / 23 ≤ Int.fract (pt i)
    · rcases hhigh with ⟨i, hi⟩
      let n : ℤ := (i.1 + 1 : ℕ)
      refine ⟨n, by omega, by omega, ⌊pt i⌋ + 1, ?_⟩
      have hn_pt : (n : F) * α = pt i := by dsimp [n, pt]; norm_cast
      have hdiff : (n : F) * α - ((⌊pt i⌋ + 1 : ℤ) : F) = Int.fract (pt i) - 1 := by
        rw [hn_pt, Int.cast_add, Int.cast_one]
        change pt i - ((⌊pt i⌋ : F) + 1) = (pt i - (⌊pt i⌋ : F)) - 1
        ring
      rw [hdiff, abs_le]
      have h1 : Int.fract (pt i) < 1 := Int.fract_lt_one (pt i)
      constructor <;> linarith
    · push Not at hlow hhigh
      let bucket : Fin 22 → Fin 21 := fun i ↦
        let b : ℤ := ⌊(23 : F) * Int.fract (pt i)⌋
        ⟨(b - 1).toNat, by
          have hlo : (1 : F) ≤ (23 : F) * Int.fract (pt i) := by linarith [hlow i]
          have hhi : (23 : F) * Int.fract (pt i) < 22 := by linarith [hhigh i]
          have hb1 : (1 : ℤ) ≤ b := Int.le_floor.mpr (by exact_mod_cast hlo)
          have hb2 : b < 22 := Int.floor_lt.mpr (by exact_mod_cast hhi)
          omega⟩
      have hcard : Fintype.card (Fin 21) < Fintype.card (Fin 22) := by simp
      obtain ⟨i, j, hij, hbeq⟩ := Fintype.exists_ne_map_eq_of_card_lt bucket hcard
      have hval_eq : (bucket i).1 = (bucket j).1 := congrArg Fin.val hbeq
      have hpair : ∀ a b : Fin 22, a.1 < b.1 → (bucket a).1 = (bucket b).1 →
          ∃ n : ℤ, 1 ≤ n ∧ n ≤ 22 ∧ ∃ K : ℤ, |(n : F) * α - (K : F)| ≤ 1 / 23 := by
        intro a b hab hbuk
        let ba : ℤ := ⌊(23 : F) * Int.fract (pt a)⌋
        let bb : ℤ := ⌊(23 : F) * Int.fract (pt b)⌋
        have hlo_a : (1 : F) ≤ (23 : F) * Int.fract (pt a) := by linarith [hlow a]
        have hlo_b : (1 : F) ≤ (23 : F) * Int.fract (pt b) := by linarith [hlow b]
        have hba1 : 1 ≤ ba := Int.le_floor.mpr (by exact_mod_cast hlo_a)
        have hbb1 : 1 ≤ bb := Int.le_floor.mpr (by exact_mod_cast hlo_b)
        have hbab : ba = bb := by
          have hto : ((ba - 1).toNat : ℤ) = ((bb - 1).toNat : ℤ) :=
            congrArg Nat.cast hbuk
          rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)] at hto
          omega
        have hfa_lo : (ba : F) ≤ (23 : F) * Int.fract (pt a) := Int.floor_le _
        have hfa_hi : (23 : F) * Int.fract (pt a) < (ba : F) + 1 := Int.lt_floor_add_one _
        have hfb_lo : (ba : F) ≤ (23 : F) * Int.fract (pt b) := hbab ▸ Int.floor_le _
        have hfb_hi : (23 : F) * Int.fract (pt b) < (ba : F) + 1 := hbab ▸ Int.lt_floor_add_one _
        let n : ℤ := (b.1 + 1 : ℕ) - (a.1 + 1 : ℕ)
        refine ⟨n, by omega, by omega, ⌊pt b⌋ - ⌊pt a⌋, ?_⟩
        have hn_pt : (n : F) * α = pt b - pt a := by
          dsimp [n, pt]
          push_cast
          ring
        have hdiff : (n : F) * α - ((⌊pt b⌋ - ⌊pt a⌋ : ℤ) : F) =
            Int.fract (pt b) - Int.fract (pt a) := by
          rw [hn_pt, Int.cast_sub]
          change (pt b - pt a) - ((⌊pt b⌋ : F) - (⌊pt a⌋ : F)) =
            (pt b - (⌊pt b⌋ : F)) - (pt a - (⌊pt a⌋ : F))
          ring
        rw [hdiff, abs_le]
        constructor <;> linarith
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · exact hpair i j hlt hval_eq
      · exact hpair j i hgt hval_eq.symm

/-- **Exact Cap-`(10, 5)` Optimality Lower Bound (`Jet-rigidity.tex` Theorem 6.1):**
For *any* map `D : ℤ → ℤ` satisfying `D 0 = 0`, cap-`10` at `3` and cap-`5` at `23` on `[0, 23^5]`,
and `wronskian D 2 (23^5) = 3^9 * 23^4`, *every* affine approximation `s * x + t` on `[0, 23^5]`
has uniform error at least `11 * 3^9 / 23`. Combined with `deWegerLocJet_affine_error`, the exact
localized minimax error is `11 * 3^9 / 23`. -/
theorem deWeger_cap10_5_minimax_lower {F : Type*} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] [FloorRing F]
    {D : ℤ → ℤ} (hD0 : D 0 = 0)
    (hjet3 : ∀ x y : ℤ, 0 ≤ x → x ≤ 23 ^ 5 → 0 ≤ y → y ≤ 23 ^ 5 →
      (3 : ℤ) ^ 10 ∣ (x - y) → (3 : ℤ) ^ 9 ∣ (D x - D y))
    (hjet23_5 : (23 : ℤ) ^ 4 ∣ (D (23 ^ 5) - D 0))
    (hjet23_4 : ∀ x : ℤ, 0 ≤ x → x + 23 ^ 4 ≤ 23 ^ 5 → (23 : ℤ) ^ 3 ∣ (D (x + 23 ^ 4) - D x))
    (hW : wronskian D 2 (23 ^ 5) = 3 ^ 9 * 23 ^ 4)
    {s t E : F}
    (herr : ∀ x : ℤ, 0 ≤ x → x ≤ 23 ^ 5 → |(D x : F) - (s * (x : F) + t)| ≤ E) :
    (11 * 3 ^ 9 / 23 : F) ≤ E := by
  by_contra hlt
  push Not at hlt
  have hDc_dvd : (23 : ℤ) ^ 4 ∣ D (23 ^ 5) := by simpa [hD0] using hjet23_5
  rcases hDc_dvd with ⟨v, hv⟩
  have hD2_eq : 23 * D 2 - 2 * v = 3 ^ 9 := by
    unfold wronskian at hW
    rw [hv] at hW
    omega
  -- Endpoint bound `|23 * s - v| ≤ 2 * E / 23^4`:
  have he0 := herr 0 (by norm_num) (by norm_num)
  have hec := herr (23 ^ 5) (by norm_num) (le_refl _)
  rw [hD0] at he0
  rw [hv] at hec
  rcases abs_le.mp he0 with ⟨he0l, he0u⟩
  rcases abs_le.mp hec with ⟨hecl, hecu⟩
  have hE_nn : (0 : F) ≤ E := by linarith
  have hsv_abs : |(23 : F) * s - (v : F)| ≤ (2 * E) / (23 ^ 4 : F) := by
    rw [abs_le]
    push_cast at he0l he0u hecl hecu
    constructor <;> linarith
  -- Choose `1 ≤ n ≤ 22` and `K : ℤ` with `|3 * n * s - K| ≤ 1 / 23`:
  obtain ⟨n, hn1, hn22, K, hK⟩ := exists_small_circle_multiple ((3 : F) * s)
  have hK' : |(3 : F) * (n : F) * s - (K : F)| ≤ 1 / 23 := by
    have heq : (3 : F) * (n : F) * s = (n : F) * ((3 : F) * s) := by ring
    rwa [heq]
  have hsmall : (2 * E) / ((3 ^ 9 : ℤ) : F) + |((3 : ℤ) : F) * (n : F) * s - (K : F)| < 1 := by
    push_cast
    linarith
  -- Coprimality `IsCoprime (23^4) (n * (3 * 3^9))`:
  have hp23 : Prime (23 : ℤ) := Nat.prime_iff_prime_int.mp (by norm_num)
  have hcop_n : IsCoprime (23 : ℤ) n :=
    hp23.coprime_iff_not_dvd.mpr (by rintro ⟨q, hq⟩; omega)
  have hcop_23_3 : IsCoprime (23 : ℤ) (3 : ℤ) := ⟨-1, 8, by norm_num⟩
  have hcop_3 : IsCoprime (23 : ℤ) (3 * 3 ^ 9 : ℤ) :=
    hcop_23_3.mul_right hcop_23_3.pow_right
  have hcop_all : IsCoprime ((23 : ℤ) ^ 4) (n * (3 * 3 ^ 9)) :=
    (hcop_n.mul_right hcop_3).pow_left
  have hper := slope_forces_period
    (p := 3) (A := 3 ^ 9) (n := n) (L := 23 ^ 4) (L' := 23 ^ 3) (K := K) (c := 23 ^ 5)
    (by norm_num) (by norm_num) (by omega) (by omega) hcop_all ⟨23, by norm_num⟩
    (fun x hx0 hxc ↦ hjet3 (x + n * (3 * 3 ^ 9)) x (by omega) hxc hx0 (by omega)
      ⟨n, by ring⟩)
    hjet23_4 herr hsmall
  have h2_cong := hper 2 (by norm_num) (by norm_num)
  rw [hD0, mul_zero, sub_zero] at h2_cong
  rcases h2_cong with ⟨j, hj⟩
  -- Multiply `3 * n * D 2 - 2 * K = 23^3 * j` by `23` and eliminate `23 * D 2 = 3^9 + 2 * v`:
  let J : ℤ := 23 * K - 3 * n * v
  have hj_eq : n * 59049 - 2 * J = 279841 * j := by
    dsimp [J]
    have hD2_num : 23 * D 2 - 2 * v = 19683 := by simpa using hD2_eq
    have hj_num : 3 * n * D 2 - K * 2 = 12167 * j := by simpa using hj
    linear_combination 23 * hj_num - 3 * n * hD2_num
  -- Bound `|J| < 6` (`-5 ≤ J ≤ 5`):
  have hJ_cast : (J : F) = 23 * ((K : F) - (3 : F) * (n : F) * s) +
      3 * (n : F) * ((23 : F) * s - (v : F)) := by
    dsimp [J]
    push_cast
    ring
  rcases abs_le.mp hK' with ⟨hKl, hKu⟩
  rcases abs_le.mp hsv_abs with ⟨hsvl, hsvu⟩
  have hn_nn : (0 : F) ≤ (n : F) := by exact_mod_cast (by omega : (0 : ℤ) ≤ n)
  have hn_up : (n : F) ≤ 22 := by exact_mod_cast hn22
  have hterm2_abs : |3 * (n : F) * ((23 : F) * s - (v : F))| < 5 := by
    rw [abs_lt]
    have hmul_u : 3 * (n : F) * ((23 : F) * s - (v : F)) ≤
        3 * (n : F) * ((2 * E) / (23 ^ 4 : F)) :=
      mul_le_mul_of_nonneg_left hsvu (by linarith)
    have hmul_l : -(3 * (n : F) * ((2 * E) / (23 ^ 4 : F))) ≤
        3 * (n : F) * ((23 : F) * s - (v : F)) := by
      have := mul_le_mul_of_nonneg_left hsvl (by linarith : (0 : F) ≤ 3 * (n : F))
      linarith
    have hbound : 3 * (n : F) * ((2 * E) / (23 ^ 4 : F)) ≤
        3 * 22 * ((2 * E) / (23 ^ 4 : F)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    constructor <;> linarith
  rcases abs_le.mp hterm2_abs.le with ⟨ht2l, ht2u⟩
  have hJ_up : (J : F) < 6 := by
    have : (J : F) ≤ 1 + 3 * (n : F) * ((23 : F) * s - (v : F)) := by linarith
    have hstrict : 3 * (n : F) * ((23 : F) * s - (v : F)) < 5 := (abs_lt.mp hterm2_abs).2
    linarith
  have hJ_lo : (-6 : F) < (J : F) := by
    have : -1 + 3 * (n : F) * ((23 : F) * s - (v : F)) ≤ (J : F) := by linarith
    have hstrict : (-5 : F) < 3 * (n : F) * ((23 : F) * s - (v : F)) := (abs_lt.mp hterm2_abs).1
    linarith
  have hJ_up_z : J < 6 := by exact_mod_cast hJ_up
  have hJ_lo_z : (-6 : ℤ) < J := by exact_mod_cast hJ_lo
  omega

/-! ### Part 6B: Infinite-Cap `{3, 23}` Witness and 3-Point Chord Optimality (`334748833 / 138`) -/

/-- Periodic mod-`3` numerator term `ρ(x) = -13 * (x % 3)` from `Jet-extensions.tex` Section 5.3. -/
def deWegerRho (x : ℤ) : ℤ :=
  -13 * (x % 3)

/-- Periodic mod-`23` numerator term `σ(x)` (`(6 * x) % 23`, with `12` lifted to `35`). -/
def deWegerSigma (x : ℤ) : ℤ :=
  if (6 * x) % 23 = 12 then 35 else (6 * x) % 23

lemma deWegerRho_bounds (x : ℤ) : -26 ≤ deWegerRho x ∧ deWegerRho x ≤ 0 := by
  dsimp [deWegerRho]
  have h1 : 0 ≤ x % 3 := Int.emod_nonneg x (by norm_num)
  have h2 : x % 3 < 3 := Int.emod_lt_of_pos x (by norm_num)
  omega

lemma deWegerSigma_bounds (x : ℤ) : 0 ≤ deWegerSigma x ∧ deWegerSigma x ≤ 35 := by
  dsimp [deWegerSigma]
  split_ifs
  · omega
  · have h1 : 0 ≤ (6 * x) % 23 := Int.emod_nonneg (6 * x) (by norm_num)
    have h2 : (6 * x) % 23 < 23 := Int.emod_lt_of_pos (6 * x) (by norm_num)
    omega

lemma three_dvd_deWegerFirst (x : ℤ) : (3 : ℤ) ∣ (13 * x + deWegerRho x) := by
  refine ⟨13 * (x / 3), ?_⟩
  dsimp [deWegerRho]
  have := Int.mul_ediv_add_emod x 3
  omega

lemma twentyThree_dvd_deWegerSecond (x : ℤ) : (23 : ℤ) ∣ (-6 * x + deWegerSigma x) := by
  dsimp [deWegerSigma]
  have hdiv := Int.mul_ediv_add_emod (6 * x) 23
  split_ifs with h12
  · refine ⟨1 - (6 * x) / 23, ?_⟩
    omega
  · refine ⟨-((6 * x) / 23), ?_⟩
    omega

/-- Global two-prime `{3, 23}` witness `D₂(x) = 23^4 * (13*x + ρ(x))/3 + 3^13 * (-6*x + σ(x))/23`
satisfying all active `{3, 23}` levels on `[0, 23^5]` (caps `14` and `5` on all `x, y : ℤ`). -/
def deWegerTwoPrimeJet (x : ℤ) : ℤ :=
  23 ^ 4 * ((13 * x + deWegerRho x) / 3) + 3 ^ 13 * ((-6 * x + deWegerSigma x) / 23)

theorem deWegerTwoPrimeJet_zero : deWegerTwoPrimeJet 0 = 0 := by
  norm_num [deWegerTwoPrimeJet, deWegerRho, deWegerSigma]

/-- `deWegerTwoPrimeJet` achieves exact Wronskian `3^9 * 23^4` on `2 + 3^10 * 109 = 23^5`. -/
theorem deWegerTwoPrimeJet_wronskian :
    wronskian deWegerTwoPrimeJet 2 (23 ^ 5) = 3 ^ 9 * 23 ^ 4 := by
  norm_num [wronskian, deWegerTwoPrimeJet, deWegerRho, deWegerSigma]

/-- `deWegerTwoPrimeJet` satisfies cap-`14` congruences at `p = 3` across **all `x, y : ℤ`**
(covering *every* power of `3` up to `23^5`, since `3^14 < 23^5 < 3^15`). -/
theorem deWegerTwoPrimeJet_jet_three {k : ℕ} (hk1 : 1 ≤ k) (hk14 : k ≤ 14)
    (x y : ℤ) (hxy : (3 : ℤ) ^ k ∣ (x - y)) :
    (3 : ℤ) ^ (k - 1) ∣ (deWegerTwoPrimeJet x - deWegerTwoPrimeJet y) := by
  unfold deWegerTwoPrimeJet
  have hrew : 23 ^ 4 * ((13 * x + deWegerRho x) / 3) + 3 ^ 13 * ((-6 * x + deWegerSigma x) / 23) -
      (23 ^ 4 * ((13 * y + deWegerRho y) / 3) + 3 ^ 13 * ((-6 * y + deWegerSigma y) / 23)) =
      23 ^ 4 * (((13 * x + deWegerRho x) / 3) - ((13 * y + deWegerRho y) / 3)) +
        3 ^ 13 * (((-6 * x + deWegerSigma x) / 23) - ((-6 * y + deWegerSigma y) / 23)) := by
    ring
  rw [hrew]
  have hd1 : (3 : ℤ) ^ (k - 1) ∣ ((13 * x + deWegerRho x) / 3) - ((13 * y + deWegerRho y) / 3) := by
    have h3 : (3 : ℤ) ∣ (x - y) := by
      simpa only [pow_one] using dvd_trans (pow_dvd_pow (3 : ℤ) hk1) hxy
    rcases h3 with ⟨m, hm⟩
    have hrho : deWegerRho x = deWegerRho y := by
      dsimp [deWegerRho]
      have hx : x = y + m * 3 := by linarith
      rw [hx, Int.add_mul_emod_self_right]
    have hmul : 3 * (((13 * x + deWegerRho x) / 3) - ((13 * y + deWegerRho y) / 3)) =
        13 * (x - y) := by
      have hx3 := Int.mul_ediv_cancel' (three_dvd_deWegerFirst x)
      have hy3 := Int.mul_ediv_cancel' (three_dvd_deWegerFirst y)
      linarith
    have hdvd : (3 : ℤ) ^ k ∣
        3 * (((13 * x + deWegerRho x) / 3) - ((13 * y + deWegerRho y) / 3)) := by
      rw [hmul]
      exact dvd_mul_of_dvd_right hxy 13
    have hpow : (3 : ℤ) ^ k = 3 * (3 : ℤ) ^ (k - 1) := by
      cases k with
      | zero => omega
      | succ r => simp [pow_succ']
    rw [hpow] at hdvd
    exact (mul_dvd_mul_iff_left (by norm_num : (3 : ℤ) ≠ 0)).mp hdvd
  have hd2 : (3 : ℤ) ^ (k - 1) ∣ (3 : ℤ) ^ 13 := pow_dvd_pow (3 : ℤ) (by omega)
  exact dvd_add (dvd_mul_of_dvd_right hd1 _) (dvd_mul_of_dvd_left hd2 _)

/-- `deWegerTwoPrimeJet` satisfies cap-`5` congruences at `p = 23` across **all `x, y : ℤ`**
(covering *every* power of `23` up to `23^5`). -/
theorem deWegerTwoPrimeJet_jet_twentyThree {k : ℕ} (hk1 : 1 ≤ k) (hk5 : k ≤ 5)
    (x y : ℤ) (hxy : (23 : ℤ) ^ k ∣ (x - y)) :
    (23 : ℤ) ^ (k - 1) ∣ (deWegerTwoPrimeJet x - deWegerTwoPrimeJet y) := by
  unfold deWegerTwoPrimeJet
  have hrew : 23 ^ 4 * ((13 * x + deWegerRho x) / 3) + 3 ^ 13 * ((-6 * x + deWegerSigma x) / 23) -
      (23 ^ 4 * ((13 * y + deWegerRho y) / 3) + 3 ^ 13 * ((-6 * y + deWegerSigma y) / 23)) =
      23 ^ 4 * (((13 * x + deWegerRho x) / 3) - ((13 * y + deWegerRho y) / 3)) +
        3 ^ 13 * (((-6 * x + deWegerSigma x) / 23) - ((-6 * y + deWegerSigma y) / 23)) := by
    ring
  rw [hrew]
  have hd1 : (23 : ℤ) ^ (k - 1) ∣ (23 : ℤ) ^ 4 := pow_dvd_pow (23 : ℤ) (by omega)
  have hd2 : (23 : ℤ) ^ (k - 1) ∣
      ((-6 * x + deWegerSigma x) / 23) - ((-6 * y + deWegerSigma y) / 23) := by
    have h23 : (23 : ℤ) ∣ (x - y) := by
      simpa only [pow_one] using dvd_trans (pow_dvd_pow (23 : ℤ) hk1) hxy
    rcases h23 with ⟨m, hm⟩
    have hsig : deWegerSigma x = deWegerSigma y := by
      dsimp [deWegerSigma]
      have hx : 6 * x = 6 * y + 6 * m * 23 := by linarith
      rw [hx, Int.add_mul_emod_self_right]
    have hmul : 23 * (((-6 * x + deWegerSigma x) / 23) - ((-6 * y + deWegerSigma y) / 23)) =
        -6 * (x - y) := by
      have hx23 := Int.mul_ediv_cancel' (twentyThree_dvd_deWegerSecond x)
      have hy23 := Int.mul_ediv_cancel' (twentyThree_dvd_deWegerSecond y)
      linarith
    have hdvd : (23 : ℤ) ^ k ∣
        23 * (((-6 * x + deWegerSigma x) / 23) - ((-6 * y + deWegerSigma y) / 23)) := by
      rw [hmul]
      exact dvd_mul_of_dvd_right hxy (-6)
    have hpow : (23 : ℤ) ^ k = 23 * (23 : ℤ) ^ (k - 1) := by
      cases k with
      | zero => omega
      | succ r => simp [pow_succ']
    rw [hpow] at hdvd
    exact (mul_dvd_mul_iff_left (by norm_num : (23 : ℤ) ≠ 0)).mp hdvd
  exact dvd_add (dvd_mul_of_dvd_left hd1 _) (dvd_mul_of_dvd_right hd2 _)

/-- Global uniform affine error bound `≤ 334748833 / 138` (`= 2425716.181159...`) for
`deWegerTwoPrimeJet` across **all `x : ℤ`** (`Jet-extensions.tex` Theorem 5.1(2)). -/
theorem deWegerTwoPrimeJet_affine_error
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] (x : ℤ) :
    let slope : F := (54974645 : F) / 69
    let shift : F := (58997 : F) / 138
    |(deWegerTwoPrimeJet x : F) - (slope * (x : F) + shift)| ≤ (334748833 : F) / 138 := by
  dsimp only
  have h1 : (3 : F) * (((13 * x + deWegerRho x) / 3 : ℤ) : F) =
      13 * (x : F) + (deWegerRho x : F) := by
    exact_mod_cast Int.mul_ediv_cancel' (three_dvd_deWegerFirst x)
  have h2 : (23 : F) * (((-6 * x + deWegerSigma x) / 23 : ℤ) : F) =
      -6 * (x : F) + (deWegerSigma x : F) := by
    exact_mod_cast Int.mul_ediv_cancel' (twentyThree_dvd_deWegerSecond x)
  obtain ⟨hrl, hru⟩ := deWegerRho_bounds x
  obtain ⟨hsl, hsu⟩ := deWegerSigma_bounds x
  have hrl' : (-26 : F) ≤ (deWegerRho x : F) := by exact_mod_cast hrl
  have hru' : (deWegerRho x : F) ≤ 0 := by exact_mod_cast hru
  have hsl' : (0 : F) ≤ (deWegerSigma x : F) := by exact_mod_cast hsl
  have hsu' : (deWegerSigma x : F) ≤ 35 := by exact_mod_cast hsu
  have hident : (69 : F) * ((deWegerTwoPrimeJet x : F) -
      ((54974645 : F) / 69 * (x : F) + (58997 : F) / 138)) =
      23 * (23 ^ 4 : F) * (deWegerRho x : F) +
        3 * (3 ^ 13 : F) * (deWegerSigma x : F) - (58997 : F) / 2 := by
    dsimp [deWegerTwoPrimeJet]
    push_cast
    linarith
  rw [abs_le]
  constructor <;> linarith

/-- **Three-Site Chord Lower-Bound Certificate (`Jet-extensions.tex` Section 5.3):**
The three interior sites `(x₁, x₂, x₃) = (505197, 2965574, 3975966) ∈ [0, 23^5]` satisfy
`(x % 3^8, x % 23^2) = (0, 2), (2, 0), (0, 2)`, and for *every* integer pair `(u', v)` solving the
determinant equation `109 * u' + 81 * v = 1` and *every* separated map `D : ℤ → F` matching
`μ * x + V₂` at `x₁, x₃` and `μ * x + U₂` at `x₂` (`U₂ = (23^4 / 3) * u'`, `V₂ = (3^13 / 23) * v`),
*every* affine fit `s * x + t` incurs error `E ≥ 334748833 / 138` on `{x₁, x₂, x₃}`. -/
theorem deWeger_two_prime_chord_lower
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {u' v : ℤ} (hdet : 109 * u' + 81 * v = 1)
    {D : ℤ → F} {μ s t E : F}
    (hx1 : D 505197 = μ * (505197 : F) + ((23 ^ 4 : F) * 0 + (3 ^ 13 / 23 : F) * (v : F)))
    (hx2 : D 2965574 = μ * (2965574 : F) + ((23 ^ 4 / 3 : F) * (u' : F) + (3 ^ 13 : F) * 0))
    (hx3 : D 3975966 = μ * (3975966 : F) + ((23 ^ 4 : F) * 0 + (3 ^ 13 / 23 : F) * (v : F)))
    (he1 : |D 505197 - (s * (505197 : F) + t)| ≤ E)
    (he2 : |D 2965574 - (s * (2965574 : F) + t)| ≤ E)
    (he3 : |D 3975966 - (s * (3975966 : F) + t)| ≤ E) :
    (505197 : ℤ) % (3 ^ 8) = 0 ∧ (505197 : ℤ) % (23 ^ 2) = 2 ∧
      (2965574 : ℤ) % (3 ^ 8) = 2 ∧ (2965574 : ℤ) % (23 ^ 2) = 0 ∧
      (3975966 : ℤ) % (3 ^ 8) = 0 ∧ (3975966 : ℤ) % (23 ^ 2) = 2 ∧
      (3975966 : ℤ) ≤ 23 ^ 5 ∧
      (334748833 : F) / 138 ≤ E := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, ?_⟩
  have huv_cases : (u' ≤ -26 ∧ 35 ≤ v) ∨ (55 ≤ u' ∧ v ≤ -74) := by omega
  rcases abs_le.mp he1 with ⟨he1l, he1u⟩
  rcases abs_le.mp he2 with ⟨he2l, he2u⟩
  rcases abs_le.mp he3 with ⟨he3l, he3u⟩
  -- Chord combination weights `λ = (3975966 - 2965574) / (3975966 - 505197) = 1010392 / 3470769`
  -- and `1 - λ = 2460377 / 3470769` eliminate BOTH `μ` and `(s, t)` identically:
  have hchord : ((23 ^ 4 / 3 : F) * (u' : F) - (3 ^ 13 / 23 : F) * (v : F)) =
      (D 2965574 - (s * (2965574 : F) + t)) -
        ((1010392 : F) / 3470769 * (D 505197 - (s * (505197 : F) + t)) +
          (2460377 : F) / 3470769 * (D 3975966 - (s * (3975966 : F) + t))) := by
    rw [hx1, hx2, hx3]
    ring
  rcases huv_cases with ⟨hu', hv'⟩ | ⟨hu', hv'⟩
  · have hu_f : (u' : F) ≤ -26 := by exact_mod_cast hu'
    have hv_f : (35 : F) ≤ (v : F) := by exact_mod_cast hv'
    linarith
  · have hu_f : (55 : F) ≤ (u' : F) := by exact_mod_cast hu'
    have hv_f : (v : F) ≤ -74 := by exact_mod_cast hv'
    linarith

end LocalizedMinimax

/-! ## Section 7: Characteristic-`p` Spectral Recurrence Collapse (Hankel Rank Kernel) -/

section CharacteristicPRecurrenceCollapse

open Polynomial

/-- **Frobenius Binomial Collapse in `(ZMod p)[X]`:** `(X^(p^k) - 1) = (X - 1)^(p^k)` for every
prime `p` and every `k ≥ 0` (including `p = 2`). -/
theorem X_pow_char_pow_sub_one (p : ℕ) [Fact p.Prime] (k : ℕ) :
    (X ^ (p ^ k) - 1 : (ZMod p)[X]) = (X - 1) ^ (p ^ k) := by
  have hadd : ∀ m : ℕ, ((X - 1 : (ZMod p)[X]) ^ (p ^ m) + 1) = X ^ (p ^ m) := by
    intro m
    induction m with
    | zero => simp
    | succ r ih =>
      have hpow := congrArg (fun f : (ZMod p)[X] ↦ f ^ p) ih
      rw [add_pow_char, one_pow, ← pow_mul, ← pow_mul, ← pow_succ] at hpow
      exact hpow
  have := hadd k
  linear_combination -this

/-- Any `B ∈ (ZMod p)[X]` with `B(1) ≠ 0` is Bézout-coprime to `X^(p^k) - 1`. -/
theorem isCoprime_X_pow_char_pow_sub_one_of_eval_one_ne_zero
    {p : ℕ} [Fact p.Prime] (k : ℕ) {B : (ZMod p)[X]} (hB : B.eval 1 ≠ 0) :
    IsCoprime B (X ^ (p ^ k) - 1) := by
  rw [X_pow_char_pow_sub_one]
  apply IsCoprime.pow_right
  let c : ZMod p := B.eval 1
  have hdvd : (X - C (1 : ZMod p)) ∣ (B - C c) := X_sub_C_dvd_sub_C_eval
  rcases hdvd with ⟨Q, hQ⟩
  refine ⟨C c⁻¹, -C c⁻¹ * Q, ?_⟩
  have hB_eq : B = C c + (X - 1) * Q := by
    simp only [map_one] at hQ
    linear_combination hQ
  have hunit : C c⁻¹ * C c = (1 : (ZMod p)[X]) := by
    rw [← C_mul, inv_mul_cancel₀ hB, C_1]
  calc C c⁻¹ * B + (-C c⁻¹ * Q) * (X - 1)
      = C c⁻¹ * (C c + (X - 1) * Q) - C c⁻¹ * Q * (X - 1) := by
        rw [hB_eq]; ring
    _ = C c⁻¹ * C c := by ring
    _ = 1 := hunit

/-- **Characteristic-`p` Spectral Collapse (`Jet-rigidity.tex` Lemma 1.2 & Section 3.2):**
Any polynomial `B ∈ (ZMod p)[X]` dividing `X^(p^k) - 1` with `B(1) ≠ 0` is a constant unit
(`IsUnit B` and `B.natDegree = 0`), forcing `1` to be the unique surviving eigenvalue. -/
theorem isUnit_of_dvd_X_pow_char_pow_sub_one
    {p : ℕ} [Fact p.Prime] {k : ℕ} {B : (ZMod p)[X]}
    (hdvd : B ∣ (X ^ (p ^ k) - 1)) (hB : B.eval 1 ≠ 0) :
    IsUnit B ∧ B.natDegree = 0 := by
  have hcop := isCoprime_X_pow_char_pow_sub_one_of_eval_one_ne_zero k hB
  rcases hcop with ⟨u, v, huv⟩
  rcases hdvd with ⟨R, hR⟩
  have hu : IsUnit B := isUnit_iff_exists_inv.mpr ⟨u + v * R, by
    calc B * (u + v * R) = u * B + v * (B * R) := by ring
      _ = u * B + v * (X ^ (p ^ k) - 1) := by rw [← hR]
      _ = 1 := huv⟩
  exact ⟨hu, Polynomial.natDegree_eq_zero_of_isUnit hu⟩

/-- **Mod-`p` Hankel Annihilator Collapse (`Jet-rigidity.tex` Section 3.2, Criterion 4):**
If `Q = (X - 1)^m * B` in `(ZMod p)[X]` with `B(1) ≠ 0`, then any common divisor `D` of `Q` and
the period polynomial `X^(p^k) - 1` divides `(X - 1)^m`. -/
theorem dvd_X_sub_one_pow_of_dvd_mul_and_period
    {p : ℕ} [Fact p.Prime] {k m : ℕ} {B D : (ZMod p)[X]}
    (hB : B.eval 1 ≠ 0) (hQ : D ∣ (X - 1) ^ m * B) (hper : D ∣ (X ^ (p ^ k) - 1)) :
    D ∣ (X - 1) ^ m := by
  have hcop_B : IsCoprime B (X ^ (p ^ k) - 1) :=
    isCoprime_X_pow_char_pow_sub_one_of_eval_one_ne_zero k hB
  rcases hcop_B with ⟨u, v, huv⟩
  rcases hper with ⟨R, hR⟩
  have hcop_DB : IsCoprime D B := ⟨v * R, u, by
    calc v * R * D + u * B = u * B + v * (D * R) := by ring
      _ = u * B + v * (X ^ (p ^ k) - 1) := by rw [← hR]
      _ = 1 := huv⟩
  rw [mul_comm] at hQ
  exact hcop_DB.dvd_of_dvd_mul_left hQ

/-- **Global `ℤ[X]` Recurrence Denominator Collapse (`Jet-rigidity.tex` Lemma 1.2):**
If `B ∈ ℤ[X]` has at least one prime `p` dividing neither `B.leadingCoeff` nor `B(1)` at which
`(B mod p) ∣ (X^(p^k) - 1)` in `(ZMod p)[X]`, then `B` is constant (`B.natDegree = 0`). -/
theorem int_poly_natDegree_eq_zero_of_mod_p_period
    {B : ℤ[X]} (p k : ℕ) [Fact p.Prime]
    (hlc : ¬ (p : ℤ) ∣ B.leadingCoeff)
    (hev : ¬ (p : ℤ) ∣ B.eval 1)
    (hdvd : B.map (Int.castRingHom (ZMod p)) ∣ (X ^ (p ^ k) - 1)) :
    B.natDegree = 0 := by
  have hlc_ne : (Int.castRingHom (ZMod p)) B.leadingCoeff ≠ 0 := by
    change (B.leadingCoeff : ZMod p) ≠ 0
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hev_ne : Polynomial.eval (1 : ZMod p) (B.map (Int.castRingHom (ZMod p))) ≠ 0 := by
    let ev1 : ℤ := Polynomial.eval (1 : ℤ) B
    have heq : ∀ P : ℤ[X],
        Polynomial.eval (1 : ZMod p) (P.map (Int.castRingHom (ZMod p))) =
          Int.castRingHom (ZMod p) (Polynomial.eval (1 : ℤ) P) := by
      intro P
      induction P using Polynomial.induction_on' with
      | add P₁ P₂ h₁ h₂ => simp [h₁, h₂]
      | monomial m a => simp
    rw [heq B]
    change (ev1 : ZMod p) ≠ 0
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hdeg_map : (B.map (Int.castRingHom (ZMod p))).natDegree = B.natDegree :=
    Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ hlc_ne
  rw [← hdeg_map]
  exact (isUnit_of_dvd_X_pow_char_pow_sub_one hdvd hev_ne).2

end CharacteristicPRecurrenceCollapse

/-! ## Section 8: Flag-Truncated Cartan–Wronskian Supermodular Rearrangement Inequality -/

section FlagTruncatedSupermodularity

/-- Supermodularity of `min` on `ℕ`: for `c ≤ a` and `d ≤ b`,
`min a d + min c b ≤ min a b + min c d`. -/
theorem min_supermodular {a b c d : ℕ} (hca : c ≤ a) (hdb : d ≤ b) :
    min a d + min c b ≤ min a b + min c d := by
  omega

/-- **`n`-Dimensional Flag-Truncated Wronskian Rearrangement Inequality:**
For any antitone vanishing-order tuple `e₀ ≥ e₁ ≥ ⋯ ≥ e_{r-1}` (`Antitone e`) and any injective
assignment `k : Fin r → ℕ` of distinct derivative orders `k_i ≤ n` from a Leibniz determinant
expansion, `∑_{i=0}^{r-1} min(k_i, e_i) ≤ ∑_{i=0}^{r-1} min(n - i, e_i)`. -/
theorem flag_truncated_rearrangement_le :
    ∀ (r n : ℕ) (e : Fin r → ℕ), Antitone e →
      ∀ (k : Fin r → ℕ), Function.Injective k → (∀ i : Fin r, k i ≤ n) →
        (∑ i : Fin r, min (k i) (e i)) ≤ ∑ i : Fin r, min (n - (i : ℕ)) (e i)
  | 0, _, _, _, _, _, _ => by simp
  | r + 1, n, e, he, k, hk_inj, hk_le => by
    classical
    obtain ⟨m, _, hm_max⟩ :=
      Finset.exists_max_image (Finset.univ : Finset (Fin (r + 1))) k Finset.univ_nonempty
    let k' : Fin (r + 1) → ℕ := fun i ↦ k (Equiv.swap 0 m i)
    -- 1. Swapping the maximum derivative order `k m` to index `0` cannot decrease the sum:
    have hswap : (∑ i : Fin (r + 1), min (k i) (e i)) ≤
        ∑ i : Fin (r + 1), min (k' i) (e i) := by
      by_cases hm0 : m = 0
      · subst hm0
        simp [k']
      · let S : Finset (Fin (r + 1)) := {0, m}
        rw [← Finset.sum_add_sum_compl S, ← Finset.sum_add_sum_compl S (fun i ↦ min (k' i) (e i))]
        have hcompl : (∑ i ∈ Sᶜ, min (k i) (e i)) = ∑ i ∈ Sᶜ, min (k' i) (e i) := by
          apply Finset.sum_congr rfl
          intro i hi
          have hi0 : i ≠ 0 := by simp [S] at hi; exact hi.1
          have him : i ≠ m := by simp [S] at hi; exact hi.2
          dsimp [k']
          rw [Equiv.swap_apply_of_ne_of_ne hi0 him]
        rw [hcompl]
        apply Nat.add_le_add_right
        have h0m : (0 : Fin (r + 1)) ≠ m := Ne.symm hm0
        rw [Finset.sum_pair h0m, Finset.sum_pair h0m]
        dsimp [k']
        rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
        have he_ord : e m ≤ e 0 := he (Fin.zero_le m)
        have hk_ord : k 0 ≤ k m := hm_max 0 (Finset.mem_univ 0)
        have hsup := min_supermodular hk_ord he_ord
        omega
    -- 2. Split index `0` and apply induction to the remaining `r` columns with cap `n - 1`:
    refine le_trans hswap ?_
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    have hhead : min (k' 0) (e 0) ≤ min (n - (0 : ℕ)) (e 0) := by
      dsimp [k']
      rw [Equiv.swap_apply_left]
      have := hk_le m
      omega
    have htail : (∑ j : Fin r, min (k' j.succ) (e j.succ)) ≤
        ∑ j : Fin r, min (n - (j.succ : ℕ)) (e j.succ) := by
      cases r with
      | zero => simp
      | succ r' =>
        have hk'_inj : Function.Injective k' := hk_inj.comp (Equiv.injective _)
        have hk'_bound : ∀ j : Fin (r' + 1), k' j.succ ≤ n - 1 := by
          intro j
          have hne_idx : j.succ ≠ 0 := Fin.succ_ne_zero j
          have hne_val : k' j.succ ≠ k' 0 := fun h ↦ hne_idx (hk'_inj h)
          have hle_max : k' j.succ ≤ k' 0 := by
            dsimp [k']
            rw [Equiv.swap_apply_left]
            exact hm_max _ (Finset.mem_univ _)
          have h0_le_n : k' 0 ≤ n := by
            dsimp [k']
            rw [Equiv.swap_apply_left]
            exact hk_le m
          omega
        have he' : Antitone (fun j : Fin (r' + 1) ↦ e j.succ) :=
          fun _ _ hij ↦ he (Fin.succ_le_succ_iff.mpr hij)
        have hk''_inj : Function.Injective (fun j : Fin (r' + 1) ↦ k' j.succ) :=
          hk'_inj.comp (Fin.succ_injective _)
        have hih := flag_truncated_rearrangement_le (r' + 1) (n - 1)
          (fun j ↦ e j.succ) he' (fun j ↦ k' j.succ) hk''_inj hk'_bound
        refine le_trans hih (le_of_eq (Finset.sum_congr rfl fun j _ ↦ ?_))
        have hsub : (n - 1) - (j : ℕ) = n - (j.succ : ℕ) := by
          simp only [Fin.val_succ]
          omega
        rw [hsub]
    exact Nat.add_le_add hhead htail

/-- The flag-truncated drop `∑_{i=0}^{r-1} min(n - i, e_i)` is bounded above by the untruncated
Cartan column bound `∑_{i=0}^{r-1} (n - i) = n * r - r * (r - 1) / 2`. -/
theorem flag_truncated_le_cartan_untruncated (r n : ℕ) (e : Fin r → ℕ) :
    (∑ i : Fin r, min (n - (i : ℕ)) (e i)) ≤ ∑ i : Fin r, (n - (i : ℕ)) :=
  Finset.sum_le_sum fun _ _ ↦ Nat.min_le_left _ _

end FlagTruncatedSupermodularity

/-! ## Section 9: Dedekind/Chebyshev LCM Identities and Three-Sample Divided-Slope Decoder -/

section DedekindLcmAndSlopeRecovery

/-! ### Part 9A: Generalized Power-Weighted Summation by Parts and All-`t ≥ 1` LCM Base Cases -/

/-- All-degree power-weighted summation by parts: valid for *any* arithmetic weight `w : ℕ → ℝ`
(simultaneously covering `w = Λ` on `ℚ` and prime-power norm weights `w_K` on any number field). -/
theorem power_weighted_sum (d : ℕ) (w : ℕ → ℝ) (t : ℕ) :
    ∑ j ∈ Finset.range t,
        (((j + 1 : ℕ) : ℝ) ^ d - (j : ℝ) ^ d) * (∑ u ∈ Finset.range (j + 1), w u) =
      ∑ u ∈ Finset.range t, ((t : ℝ) ^ d - (u : ℝ) ^ d) * w u := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ w, mul_add, Finset.mul_sum,
      ← add_assoc, ← Finset.sum_add_distrib,
      Finset.sum_range_succ (n := t) (f := fun u ↦ (((t + 1 : ℕ) : ℝ) ^ d - (u : ℝ) ^ d) * w u)]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring

/-- Quadratic summation by parts (`d = 2`), relating `(2j + 1)`-weighted cumulative profiles to the
order-2 Riesz-smoothed sum `∑_{u < t} (t^2 - u^2) w(u)`. -/
theorem square_weighted_sum (w : ℕ → ℝ) (t : ℕ) :
    ∑ j ∈ Finset.range t, (2 * (j : ℝ) + 1) * (∑ u ∈ Finset.range (j + 1), w u) =
      ∑ u ∈ Finset.range t, ((t : ℝ) ^ 2 - (u : ℝ) ^ 2) * w u := by
  rw [← power_weighted_sum 2 w t]
  apply Finset.sum_congr rfl
  intro j _
  push_cast
  ring

/-- **Exact Chebyshev–LCM Identity (`Jet-spectra.tex` Section 4.3):** The `(2j + 1)`-weighted sum of
`log lcm(1, ..., j)` equals the order-2 quadratic Riesz mean of the von Mangoldt function `Λ`. -/
theorem weighted_log_lcm (t : ℕ) :
    ∑ j ∈ Finset.range t, (2 * (j : ℝ) + 1) * Real.log (Nat.lcmUpto j) =
      ∑ u ∈ Finset.range t,
        ((t : ℝ) ^ 2 - (u : ℝ) ^ 2) * ArithmeticFunction.vonMangoldt u := by
  rw [← square_weighted_sum (fun n ↦ ArithmeticFunction.vonMangoldt n) t]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Chebyshev.psi_eq_log_lcmUpto, Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
  have h : Finset.Icc 0 j = Finset.range (j + 1) := by
    ext x
    simp
  rw [h]

lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h1 : (-1 / 2 : ℝ) + 1 < Real.exp (-1 / 2) :=
    Real.add_one_lt_exp (by norm_num)
  have h2 : Real.exp (1 / 2) * Real.exp (-1 / 2) = 1 := by
    rw [← Real.exp_add]
    norm_num
  have hexp_pos : 0 < Real.exp (1 / 2) := Real.exp_pos _
  nlinarith

/-- **Finite Base-Case Certificate (`1 ≤ t ≤ 4`) for the All-`t ≥ 1` Degree-3 RH LCM Criterion:**
Verifies `∑_{j=0}^{t-1} (2j + 1) log lcm(1, ..., j) > 2/3 * t^3 - t^(5/2)` for `t ∈ {1, 2, 3, 4}`,
eliminating the `a ≥ 16` exponent restriction of `Jet-spectra.tex` Corollary 4.5 down to `a = 1`. -/
theorem lcm_rh_base_cases {t : ℕ} (ht1 : 1 ≤ t) (ht4 : t ≤ 4) :
    (2 / 3 : ℝ) * (t : ℝ) ^ 3 - (t : ℝ) ^ 2 * Real.sqrt t <
      ∑ j ∈ Finset.range t, (2 * (j : ℝ) + 1) * Real.log (Nat.lcmUpto j) := by
  rw [weighted_log_lcm]
  have h0 : ArithmeticFunction.vonMangoldt 0 = 0 := ArithmeticFunction.map_zero
  have h1 : ArithmeticFunction.vonMangoldt 1 = 0 := ArithmeticFunction.vonMangoldt_apply_one
  have h2 : ArithmeticFunction.vonMangoldt 2 = Real.log 2 := by
    simpa using ArithmeticFunction.vonMangoldt_apply_prime (by norm_num : Nat.Prime 2)
  have h3 : ArithmeticFunction.vonMangoldt 3 = Real.log 3 := by
    simpa using ArithmeticFunction.vonMangoldt_apply_prime (by norm_num : Nat.Prime 3)
  have hlog2 := half_lt_log_two
  have ht_cases : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega
  rcases ht_cases with rfl | rfl | rfl | rfl
  · simp [h0]
    norm_num
  · simp [Finset.sum_range_succ, h0, h1]
    have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hpos : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    nlinarith
  · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, h0, h1, h2]
    push_cast
    have hsq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hpos : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    have hrad : (2 / 3 : ℝ) * 3 ^ 3 - 3 ^ 2 * Real.sqrt 3 < 5 / 2 := by nlinarith
    linarith
  · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      h0, h1, h2, h3]
    push_cast
    have hpow : ((2 : ℝ) ^ 11) < (3 : ℝ) ^ 7 := by norm_num
    have hlog32 : 11 * Real.log 2 < 7 * Real.log 3 := by
      have hlt := Real.log_lt_log (by positivity) hpow
      rw [Real.log_pow, Real.log_pow] at hlt
      push_cast at hlt
      linarith
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt4]
    linarith

/-- Exact closed-form evaluation at `t = 7` (`78 log 2 + 40 log 3 + 24 log 5`), certifying the
elementary positive-oscillation witness `W(2 log 7) > +0.042385` at `t = 7`. -/
theorem weighted_log_lcm_seven :
    ∑ j ∈ Finset.range 7, (2 * (j : ℝ) + 1) * Real.log (Nat.lcmUpto j) =
      78 * Real.log 2 + 40 * Real.log 3 + 24 * Real.log 5 := by
  rw [weighted_log_lcm]
  have h0 : ArithmeticFunction.vonMangoldt 0 = 0 := ArithmeticFunction.map_zero
  have h1 : ArithmeticFunction.vonMangoldt 1 = 0 := ArithmeticFunction.vonMangoldt_apply_one
  have h2 : ArithmeticFunction.vonMangoldt 2 = Real.log 2 := by
    simpa using ArithmeticFunction.vonMangoldt_apply_prime (by norm_num : Nat.Prime 2)
  have h3 : ArithmeticFunction.vonMangoldt 3 = Real.log 3 := by
    simpa using ArithmeticFunction.vonMangoldt_apply_prime (by norm_num : Nat.Prime 3)
  have h4 : ArithmeticFunction.vonMangoldt 4 = Real.log 2 := by
    rw [show (4 : ℕ) = 2 ^ 2 from rfl, ArithmeticFunction.vonMangoldt_apply_pow (by norm_num), h2]
  have h5 : ArithmeticFunction.vonMangoldt 5 = Real.log 5 := by
    simpa using ArithmeticFunction.vonMangoldt_apply_prime (by norm_num : Nat.Prime 5)
  have h6 : ArithmeticFunction.vonMangoldt 6 = 0 := by
    rw [ArithmeticFunction.vonMangoldt_apply]
    have hnp : ¬ IsPrimePow 6 := by
      rw [isPrimePow_nat_iff]
      rintro ⟨p, k, hp, hk, hpk⟩
      have hp2 : 2 ≤ p := hp.two_le
      by_cases hk2 : 2 ≤ k
      · by_cases hp3 : 3 ≤ p
        · have : 3 ^ 2 ≤ p ^ k :=
            (Nat.pow_le_pow_left hp3 2).trans (Nat.pow_le_pow_right (by omega) hk2)
          omega
        · have hp_eq : p = 2 := by omega
          subst hp_eq
          by_cases hk3 : 3 ≤ k
          · have : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk3
            omega
          · have hk_eq : k = 2 := by omega
            subst hk_eq
            omega
      · have hk_eq : k = 1 := by omega
        subst hk_eq
        rw [pow_one] at hpk
        subst hpk
        exact (by norm_num : ¬ Nat.Prime 6) hp
    simp [hnp]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    h0, h1, h2, h3, h4, h5, h6]
  push_cast
  ring

/-! ### Part 9B: Three-Sample Divided-Slope Decoder on the Square Grid (`Jet-spectra.tex` §1.2) -/

/-- Discrete positive-part ramp `(x - y)_+` on `ℕ`, cast to `ℝ`. -/
def ramp (y x : ℕ) : ℝ :=
  ((x - y : ℕ) : ℝ)

/-- Secant slope of `F` across `[q^2, (q + 1)^2]`, where `F` is indexed by the square root `t`. -/
noncomputable def squareSlope (F : ℕ → ℝ) (q : ℕ) : ℝ :=
  (F (q + 1) - F q) / (2 * (q : ℝ) + 1)

/-- Three-sample divided-slope operator `(F(q+1) - F(q))/(2q + 1) - (F(q) - F(q-1))/(2q - 1)`. -/
noncomputable def squareJump (F : ℕ → ℝ) (q : ℕ) : ℝ :=
  (F (q + 1) - F q) / (2 * (q : ℝ) + 1) - (F q - F (q - 1)) / (2 * (q : ℝ) - 1)

lemma squareJump_eq {q : ℕ} (hq : 0 < q) (F : ℕ → ℝ) :
    squareJump F q = squareSlope F q - squareSlope F (q - 1) := by
  unfold squareJump squareSlope
  rw [Nat.sub_add_cancel hq, Nat.cast_sub hq, Nat.cast_one,
    show 2 * ((q : ℝ) - 1) + 1 = 2 * (q : ℝ) - 1 by ring]

/-- On the square grid `t ↦ (t^2 - y^2)_+`, the secant slope is the exact indicator `y ≤ q`. -/
theorem squareSlope_ramp (q y : ℕ) :
    squareSlope (fun t ↦ ramp (y ^ 2) (t ^ 2)) q = if y ≤ q then 1 else 0 := by
  unfold squareSlope ramp
  by_cases h : y ≤ q
  · have hl := Nat.pow_le_pow_left h 2
    have hr := Nat.pow_le_pow_left (h.trans (Nat.le_succ q)) 2
    simp only [h, ↓reduceIte, Nat.cast_sub hl, Nat.cast_sub hr]
    push_cast
    rw [div_eq_iff (by positivity : 2 * (q : ℝ) + 1 ≠ 0)]
    ring
  · have hr := Nat.pow_le_pow_left (by omega : q + 1 ≤ y) 2
    have hl := Nat.pow_le_pow_left (by omega : q ≤ y) 2
    simp [h, Nat.sub_eq_zero_of_le hl, Nat.sub_eq_zero_of_le hr]

/-- **Exact Delta Isolation:** `squareJump` on `t ↦ (t^2 - y^2)_+` equals `1` if `y = q` and `0`
for every `y ≠ q` (`q > 0`). -/
theorem squareJump_ramp {q : ℕ} (hq : 0 < q) (y : ℕ) :
    squareJump (fun t ↦ ramp (y ^ 2) (t ^ 2)) q = if y = q then 1 else 0 := by
  rw [squareJump_eq hq, squareSlope_ramp, squareSlope_ramp]
  split_ifs <;> first | omega | norm_num

/-- **Exact Affine-Drift Annihilation:** Any affine function `A * t^2 + B` of the square-grid
coordinate (such as unknown archimedean volume drift) is completely invisible to `squareJump`. -/
theorem squareJump_affine {q : ℕ} (hq : 0 < q) (F : ℕ → ℝ) (A B : ℝ) :
    squareJump (fun t ↦ F t + A * (t : ℝ) ^ 2 + B) q = squareJump F q := by
  have hs (t : ℕ) :
      squareSlope (fun u ↦ F u + A * (u : ℝ) ^ 2 + B) t = squareSlope F t + A := by
    unfold squareSlope
    push_cast
    have hp : 2 * (t : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  rw [squareJump_eq hq, squareJump_eq hq, hs, hs]
  ring

/-- **Exact `ℓ¹` Noise-Amplification Norm (`8q / (4q^2 - 1)`):** The sum of the absolute weights of
`squareJump` at `(q - 1, q, q + 1)` equals `8q / (4q^2 - 1)`, which decays as `O(1 / q)`. -/
theorem squareJump_l1_norm {q : ℕ} (hq : 1 < q) :
    |(1 : ℝ) / (2 * (q : ℝ) + 1)| +
        |-(1 : ℝ) / (2 * (q : ℝ) + 1) - (1 : ℝ) / (2 * (q : ℝ) - 1)| +
        |(1 : ℝ) / (2 * (q : ℝ) - 1)| =
      8 * (q : ℝ) / (4 * (q : ℝ) ^ 2 - 1) := by
  have hq_real : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hp : 0 < 2 * (q : ℝ) + 1 := by linarith
  have hm : 0 < 2 * (q : ℝ) - 1 := by linarith
  have hd : 0 < 4 * (q : ℝ) ^ 2 - 1 := by nlinarith
  have h1 : 0 < (1 : ℝ) / (2 * (q : ℝ) + 1) := div_pos zero_lt_one hp
  have h3 : 0 < (1 : ℝ) / (2 * (q : ℝ) - 1) := div_pos zero_lt_one hm
  have h2_eq : -(1 : ℝ) / (2 * (q : ℝ) + 1) - (1 : ℝ) / (2 * (q : ℝ) - 1) =
      -((1 : ℝ) / (2 * (q : ℝ) + 1) + (1 : ℝ) / (2 * (q : ℝ) - 1)) := by ring
  rw [h2_eq, abs_neg, abs_of_pos h1, abs_of_pos (add_pos h1 h3), abs_of_pos h3]
  apply mul_left_cancel₀ hd.ne'
  have hprod : 4 * (q : ℝ) ^ 2 - 1 = (2 * (q : ℝ) + 1) * (2 * (q : ℝ) - 1) := by ring
  calc (4 * (q : ℝ) ^ 2 - 1) *
        (1 / (2 * (q : ℝ) + 1) + (1 / (2 * (q : ℝ) + 1) + 1 / (2 * (q : ℝ) - 1)) +
          1 / (2 * (q : ℝ) - 1))
      = 2 * ((2 * (q : ℝ) + 1) * (1 / (2 * (q : ℝ) + 1))) * (2 * (q : ℝ) - 1) +
        2 * (2 * (q : ℝ) + 1) * ((2 * (q : ℝ) - 1) * (1 / (2 * (q : ℝ) - 1))) := by
        rw [hprod]; ring
    _ = 2 * 1 * (2 * (q : ℝ) - 1) + 2 * (2 * (q : ℝ) + 1) * 1 := by
        rw [mul_one_div_cancel hp.ne', mul_one_div_cancel hm.ne']
    _ = 8 * (q : ℝ) := by ring
    _ = (4 * (q : ℝ) ^ 2 - 1) * (8 * (q : ℝ) / (4 * (q : ℝ) ^ 2 - 1)) := by
        rw [mul_div_cancel₀ _ hd.ne']

/-- Open per-sample noise radius `(4q^2 - 1) log q / (16 q)` guaranteeing `< (log q) / 2` output
perturbation across the three square-grid readings. -/
noncomputable def threeRadius (q : ℕ) : ℝ :=
  (4 * (q : ℝ) ^ 2 - 1) * Real.log q / (16 * (q : ℝ))

lemma threeRadius_eq {q : ℕ} (hq : 1 < q) :
    2 * threeRadius q / (2 * (q : ℝ) + 1) +
      2 * threeRadius q / (2 * (q : ℝ) - 1) = Real.log q / 2 := by
  have hx : (1 : ℝ) < q := by exact_mod_cast hq
  have hp : 0 < 2 * (q : ℝ) - 1 := by linarith
  have hn : (0 : ℝ) < q := by linarith
  unfold threeRadius
  field_simp
  ring

/-- Three-sample perturbation bound: controlling `|F t - G t| < threeRadius q` strictly at the
three queried sites `{q - 1, q, q + 1}` keeps `|squareJump F q - squareJump G q| < (log q) / 2`. -/
theorem three_error {q : ℕ} (hq : 1 < q) {F G : ℕ → ℝ}
    (h : ∀ t ∈ ({q - 1, q, q + 1} : Finset ℕ), |F t - G t| < threeRadius q) :
    |squareJump F q - squareJump G q| < Real.log q / 2 := by
  have hx : (1 : ℝ) < q := by exact_mod_cast hq
  have hm : 0 < 2 * (q : ℝ) - 1 := by linarith
  have hp : 0 < 2 * (q : ℝ) + 1 := by linarith
  have hl := abs_lt.mp (h (q - 1) (by simp))
  have hc := abs_lt.mp (h q (by simp))
  have hr := abs_lt.mp (h (q + 1) (by simp))
  have hu : |(F (q + 1) - F q) / (2 * (q : ℝ) + 1) -
      (G (q + 1) - G q) / (2 * (q : ℝ) + 1)| < 2 * threeRadius q / (2 * (q : ℝ) + 1) := by
    rw [← sub_div, abs_div, abs_of_pos hp, div_lt_div_iff_of_pos_right hp, abs_lt]
    constructor <;> linarith
  have hv : |(F q - F (q - 1)) / (2 * (q : ℝ) - 1) -
      (G q - G (q - 1)) / (2 * (q : ℝ) - 1)| < 2 * threeRadius q / (2 * (q : ℝ) - 1) := by
    rw [← sub_div, abs_div, abs_of_pos hm, div_lt_div_iff_of_pos_right hm, abs_lt]
    constructor <;> linarith
  have hu' := abs_lt.mp hu
  have hv' := abs_lt.mp hv
  unfold squareJump
  rw [← threeRadius_eq hq, abs_lt]
  constructor <;> linarith only [hu', hv']

/-- Nearest-integer rounding `⌊y / w + 1/2⌋` recovers `n` whenever `|y - n * w| < w / 2`. -/
theorem recover_integer {w y : ℝ} {n : ℕ} (hw : 0 < w)
    (h : |y - (n : ℝ) * w| < w / 2) :
    ⌊y / w + 1 / 2⌋ = (n : ℤ) := by
  rw [Int.floor_eq_iff]
  push_cast
  have hr := abs_lt.mp h
  constructor
  · rw [← sub_le_iff_le_add, le_div_iff₀ hw]
    linarith
  · rw [← lt_sub_iff_add_lt, div_lt_iff₀ hw]
    linarith

/-- Weighted square-ramp layer `∑_{i ∈ S} (x - N(i)^2)_+ log N(i)` for any finite norm family. -/
noncomputable def normLayer {ι : Type*} (S : Finset ι) (N : ι → ℕ) (x : ℕ) : ℝ :=
  ∑ i ∈ S, ramp (N i ^ 2) x * Real.log (N i)

/-- Multiplicity `# {i ∈ S : N(i) = q}` of norm `q` in `S`. -/
def normMultiplicity {ι : Type*} (S : Finset ι) (N : ι → ℕ) (q : ℕ) : ℕ :=
  (S.filter fun i ↦ N i = q).card

/-- Exact extraction of `(normMultiplicity S N q) * log q` by `squareJump` on `normLayer`. -/
theorem squareJump_normLayer {ι : Type*} (S : Finset ι) (N : ι → ℕ) {q : ℕ} (hq : 0 < q) :
    squareJump (fun t ↦ normLayer S N (t ^ 2)) q =
      (normMultiplicity S N q : ℝ) * Real.log q := by
  unfold squareJump normLayer
  simp only [div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_sub_distrib]
  calc _ = ∑ i ∈ S, if N i = q then Real.log q else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have h := squareJump_ramp hq (N i)
        unfold squareJump at h
        rw [show (if N i = q then Real.log q else 0) =
            (if N i = q then (1 : ℝ) else 0) * Real.log (N i) by split <;> simp_all, ← h]
        ring
    _ = _ := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rfl

/-- **Stable Three-Sample Recovery with Unknown Affine Drift (`Jet-spectra.tex` Theorem 1.1):**
For any finite prime-ideal norm family `(S, N)`, unknown background `A * t^2 + B`, and three
perturbed measurements at `{q - 1, q, q + 1}` within `threeRadius q`, nearest-integer rounding
recovers the exact norm multiplicity `# {i ∈ S : N(i) = q}`. -/
theorem three_layer_stable_recovery {ι : Type*} (S : Finset ι) (N : ι → ℕ)
    {q : ℕ} (hq : 1 < q) (F : ℕ → ℝ) (A B : ℝ)
    (h : ∀ t ∈ ({q - 1, q, q + 1} : Finset ℕ),
      |F t - (normLayer S N (t ^ 2) + A * (t : ℝ) ^ 2 + B)| < threeRadius q) :
    ⌊squareJump F q / Real.log q + 1 / 2⌋ = (normMultiplicity S N q : ℤ) := by
  have hq' : 0 < q := by omega
  apply recover_integer (Real.log_pos (show (1 : ℝ) < q by exact_mod_cast hq))
  have he := three_error hq (F := F)
    (G := fun t ↦ normLayer S N (t ^ 2) + A * (t : ℝ) ^ 2 + B) h
  rw [squareJump_affine hq', squareJump_normLayer S N hq'] at he
  exact he

end DedekindLcmAndSlopeRecovery

end ArithmeticJets
