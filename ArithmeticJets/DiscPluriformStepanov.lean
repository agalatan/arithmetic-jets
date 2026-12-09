/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ArithmeticJets.CarlsonGriffiths.Submean
public import ArithmeticJets.HeightTransfer
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Adelic Disc-to-Pluriform Duality, Universal `1/8` Univalence, and Padé–Stepanov Site Jets

This module formalizes the three unifying mechanisms of Idea A connecting the curve disc/pluriform
hierarchy of `SharpMordellConjecture.lean`, the univalent conformal radius machinery of
`IntegralConformalRadius.lean`, and the function-field `HeightTransfer.Site` derivation architecture
of `BombieriLangHeights.lean`:

1. **Non-Archimedean Gauss Logarithmic-Derivative Contraction & Disc-to-Pluriform Pairing:**
   For every non-archimedean absolute value `v` on a field `E` and every polynomial `P : E[X]`,
   we define the Gauss supremum norm `polyGauss v P` and prove:
   - `v (n : E) ≤ 1` for every `n : ℕ` (`nonarchimedean_natCast_le_one`),
   - derivative contraction `polyGauss v P.derivative ≤ polyGauss v P`
     (`polyGauss_derivative_le`),
   - exact Gauss multiplicativity `polyGauss v (P * Q) = polyGauss v P * polyGauss v Q` via the
     least-attaining-index ultrametric argument (`polyGauss_mul`), and
   - rational logarithmic-derivative contraction on `P / Q`, yielding the local disc-to-pluriform
     valuation bound `v θ₀ ≤ (v ν)⁻¹ ^ m` (`nonarchimedean_disc_pluriform_eval_le`).

2. **Universal Genus-Independent `r = 1/8` Noshiro–Warschawski Disc Univalence & `+ 4s` Bridge:**
   For any two monic pole expansions `f_{2g}(T) = T^{-2g}(1 + A(T))` and
   `f_{2g+1}(T) = T^{-(2g+1)}(1 + B(T))` with coefficient moduli `≤ 1` (`IsDisc`), their ratio
   `u(T) = T(1 + A(T))/(1 + B(T))` satisfies `‖u'(T) - 1‖ ≤ 19 / 21 < 1` on the closed disc
   `‖T‖ ≤ 1 / 8`—with **zero dependence on the genus `g`**—forcing `2 / 21 ≤ (u'(T)).re` and global
   injectivity on `closedBall 0 (1 / 8)` (`discUniformizer_injOn_eighth`), while `L^{2/m}` submean
   averaging (`disc_submean_area_eval_le`) proves `(8 / √π) < exp 4` and the exact `+ 4 * s`
   archimedean degree budget (`archimedean_disc_pluriform_four_s_bound`).

3. **Padé–Stepanov Multiplicity-`(2m+1)` Site Jets, Hypergeometric Euler Wronskian, & Prime
   Cancellation:**
   For `B_{m,ν}(X) = ∑_{k=0}^m (-1)^k binom(m - ν, k) binom(2m - k, m) X^k` and
   `A_{m,ν}(X) = B_{m,-ν}(X)`, we prove:
   - the exact Gauss hypergeometric ODE `padeHypergeomOp m ν (padePoly m ν) = 0` via a 2-term
     adjacent-coefficient cancellation (`padePoly_hypergeom_ode`),
   - the logarithmic Site-Wronskian Euler equation `X · D_m'(X) = 2m · D_m(X)` where
     `D_m = (1 - X)(A_m' B_m - A_m B_m') + ν A_m B_m`, forcing `D_m(X) = d_m X^{2m}` to be a pure
     degree-`2m` monomial (`padeSiteWronskian_eq_monomial`),
   - the 3-term contiguous recurrence
     `m(m+1) B_{m+1} = m(2m+1)(2 - X) B_m - (m^2 - ν^2) X^2 B_{m-1}`
     (`padePoly_contiguous_recurrence`) and pure-monomial determinant
     `A_{m+1} B_m - A_m B_{m+1} = c_m X^{2m+1}` (`padeContiguousWronskian_eq_monomial`), and
   - complete cancellation of all primes `p ∤ r` (`prime_pow_factorial_dvd_falling_arith_prog`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ArithmeticJets.DiscPluriformStepanov

open Filter Metric Polynomial Real
open scoped BigOperators Polynomial

/-! ## Part I: Non-Archimedean Gauss Norm Multiplicativity & Logarithmic-Derivative Contraction -/

section NonArchimedeanGauss

variable {E : Type*} [Field E]

/-- Every natural-number cast has norm at most `1` under a non-archimedean absolute value. -/
theorem nonarchimedean_natCast_le_one {v : AbsoluteValue E ℝ} (hv : IsNonarchimedean v) (n : ℕ) :
    v (n : E) ≤ 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    push_cast
    exact (hv (k : E) 1).trans (max_le ih (by simp))

/-- Every integer cast has norm at most `1` under a non-archimedean absolute value. -/
theorem nonarchimedean_intCast_le_one {v : AbsoluteValue E ℝ} (hv : IsNonarchimedean v) (z : ℤ) :
    v (z : E) ≤ 1 := by
  rcases Int.eq_nat_or_neg z with ⟨n, rfl | rfl⟩
  · simpa using nonarchimedean_natCast_le_one hv n
  · simp [nonarchimedean_natCast_le_one hv n]

/-- Total-support Gauss supremum norm `max_i v(P.coeff i)` (`0` when `P = 0`) of `P : E[X]`. -/
noncomputable def polyGauss (v : AbsoluteValue E ℝ) (P : E[X]) : ℝ :=
  P.support.fold max 0 (fun i ↦ v (P.coeff i))

@[simp]
theorem polyGauss_zero (v : AbsoluteValue E ℝ) : polyGauss v 0 = 0 := by
  simp [polyGauss]

theorem polyGauss_nonneg (v : AbsoluteValue E ℝ) (P : E[X]) : 0 ≤ polyGauss v P := by
  unfold polyGauss
  induction P.support using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.fold_insert ha]
    exact le_max_of_le_right ih

theorem coeff_le_polyGauss (v : AbsoluteValue E ℝ) (P : E[X]) (n : ℕ) :
    v (P.coeff n) ≤ polyGauss v P := by
  by_cases hn : n ∈ P.support
  · unfold polyGauss
    have hfold : ∀ (s : Finset ℕ), n ∈ s →
        v (P.coeff n) ≤ s.fold max 0 (fun i ↦ v (P.coeff i)) := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp at hs
      | @insert a s' ha ih =>
        rw [Finset.fold_insert ha]
        rcases Finset.mem_insert.mp hs with rfl | hmem
        · exact le_max_left _ _
        · exact (ih hmem).trans (le_max_right _ _)
    exact hfold P.support hn
  · rw [Polynomial.notMem_support_iff.mp hn, map_zero]
    exact polyGauss_nonneg v P

theorem polyGauss_le_iff (v : AbsoluteValue E ℝ) (P : E[X]) {B : ℝ} (hB : 0 ≤ B) :
    polyGauss v P ≤ B ↔ ∀ n : ℕ, v (P.coeff n) ≤ B := by
  constructor
  · intro h n
    exact (coeff_le_polyGauss v P n).trans h
  · intro h
    unfold polyGauss
    have hfold : ∀ s : Finset ℕ, s.fold max 0 (fun i ↦ v (P.coeff i)) ≤ B := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa
      | @insert a s' ha ih =>
        rw [Finset.fold_insert ha]
        exact max_le (h a) ih
    exact hfold P.support

theorem polyGauss_pos_of_ne_zero (v : AbsoluteValue E ℝ) {P : E[X]} (hP : P ≠ 0) :
    0 < polyGauss v P := by
  have hlc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
  exact (v.pos hlc).trans_le (coeff_le_polyGauss v P P.natDegree)

theorem exists_least_max_coeff (v : AbsoluteValue E ℝ) {P : E[X]} (hP : P ≠ 0) :
    ∃ i₀ : ℕ, v (P.coeff i₀) = polyGauss v P ∧
      ∀ i < i₀, v (P.coeff i) < polyGauss v P := by
  have hsup : ∃ i : ℕ, v (P.coeff i) = polyGauss v P := by
    have hne : P.support.Nonempty := Polynomial.support_nonempty.mpr hP
    unfold polyGauss
    have hfold : ∀ (s : Finset ℕ), s.Nonempty →
        ∃ i ∈ s, v (P.coeff i) = s.fold max 0 (fun j ↦ v (P.coeff j)) := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => exact absurd hs Finset.not_nonempty_empty
      | @insert a s' ha ih =>
        rw [Finset.fold_insert ha]
        rcases s'.eq_empty_or_nonempty with rfl | hs'
        · refine ⟨a, Finset.mem_insert_self a ∅, ?_⟩
          rw [Finset.fold_empty]
          exact (max_eq_left (v.nonneg _)).symm
        · obtain ⟨b, hb, hbeq⟩ := ih hs'
          by_cases hle : s'.fold max 0 (fun j ↦ v (P.coeff j)) ≤ v (P.coeff a)
          · exact ⟨a, Finset.mem_insert_self a s', (max_eq_left hle).symm⟩
          · push Not at hle
            exact ⟨b, Finset.mem_insert_of_mem hb, hbeq.trans (max_eq_right hle.le).symm⟩
    obtain ⟨i, _, hi⟩ := hfold P.support hne
    exact ⟨i, hi⟩
  classical
  refine ⟨Nat.find hsup, Nat.find_spec hsup, fun i hi ↦ ?_⟩
  exact lt_of_le_of_ne (coeff_le_polyGauss v P i) (Nat.find_min hsup hi)

/-- Ultrametric sum bound on finite sets for a non-archimedean absolute value. -/
theorem nonarchimedean_sum_le {ι : Type*} {v : AbsoluteValue E ℝ} (hv : IsNonarchimedean v)
    (s : Finset ι) (f : ι → E) {B : ℝ} (hB : 0 ≤ B) (hf : ∀ i ∈ s, v (f i) ≤ B) :
    v (∑ i ∈ s, f i) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa
  | @insert a s' ha ih =>
    rw [Finset.sum_insert ha]
    refine (hv (f a) (∑ i ∈ s', f i)).trans (max_le (hf a (Finset.mem_insert_self a s')) ?_)
    exact ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Strict ultrametric triangle equality: if `v y < v x`, then `v (x + y) = v x`. -/
theorem nonarchimedean_add_eq_left_of_lt {v : AbsoluteValue E ℝ} (hv : IsNonarchimedean v)
    {x y : E} (hlt : v y < v x) : v (x + y) = v x := by
  apply le_antisymm
  · exact (hv x y).trans (max_le le_rfl hlt.le)
  · have hsub : x = (x + y) + (-y) := by ring
    have hle : v x ≤ max (v (x + y)) (v y) := by
      conv_lhs => rw [hsub]
      simpa using hv (x + y) (-y)
    rcases max_cases (v (x + y)) (v y) with ⟨hmax, _⟩ | ⟨hmax, _⟩
    · rwa [hmax] at hle
    · rw [hmax] at hle
      linarith

/-- **Gauss's Lemma for Non-Archimedean Polynomials:**
`polyGauss v (P * Q) = polyGauss v P * polyGauss v Q`. -/
theorem polyGauss_mul {v : AbsoluteValue E ℝ} (hv : IsNonarchimedean v) (P Q : E[X]) :
    polyGauss v (P * Q) = polyGauss v P * polyGauss v Q := by
  by_cases hP : P = 0
  · simp [hP]
  by_cases hQ : Q = 0
  · simp [hQ]
  apply le_antisymm
  · rw [polyGauss_le_iff v (P * Q) (mul_nonneg (polyGauss_nonneg v P) (polyGauss_nonneg v Q))]
    intro n
    rw [Polynomial.coeff_mul]
    refine nonarchimedean_sum_le hv _ _
      (mul_nonneg (polyGauss_nonneg v P) (polyGauss_nonneg v Q)) ?_
    rintro ⟨i, j⟩ _
    rw [map_mul]
    exact mul_le_mul (coeff_le_polyGauss v P i) (coeff_le_polyGauss v Q j)
      (v.nonneg _) (polyGauss_nonneg v P)
  · obtain ⟨i₀, hi₀_eq, hi₀_lt⟩ := exists_least_max_coeff v hP
    obtain ⟨j₀, hj₀_eq, hj₀_lt⟩ := exists_least_max_coeff v hQ
    have hP_pos := polyGauss_pos_of_ne_zero v hP
    have hQ_pos := polyGauss_pos_of_ne_zero v hQ
    have hmem : (i₀, j₀) ∈ Finset.antidiagonal (i₀ + j₀) := Finset.mem_antidiagonal.mpr rfl
    have hcoeff := coeff_le_polyGauss v (P * Q) (i₀ + j₀)
    rw [Polynomial.coeff_mul, ← Finset.insert_erase hmem,
      Finset.sum_insert (Finset.notMem_erase _ _)] at hcoeff
    have hrest_lt :
        v (∑ ij ∈ (Finset.antidiagonal (i₀ + j₀)).erase (i₀, j₀),
            P.coeff ij.1 * Q.coeff ij.2) <
          v (P.coeff i₀ * Q.coeff j₀) := by
      rw [map_mul, hi₀_eq, hj₀_eq]
      set s := (Finset.antidiagonal (i₀ + j₀)).erase (i₀, j₀)
      rcases s.eq_empty_or_nonempty with hempty | hne
      · rw [hempty, Finset.sum_empty, map_zero]
        exact mul_pos hP_pos hQ_pos
      · have hterm_lt : ∀ ij ∈ s,
            v (P.coeff ij.1 * Q.coeff ij.2) < polyGauss v P * polyGauss v Q := by
          intro ij hij
          have hne_pair : ij ≠ (i₀, j₀) := (Finset.mem_erase.mp hij).1
          have hsum : ij.1 + ij.2 = i₀ + j₀ :=
            Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hij).2
          have hlt_or : ij.1 < i₀ ∨ ij.2 < j₀ := by
            by_contra hnot
            push Not at hnot
            have heq1 : ij.1 = i₀ := by omega
            have heq2 : ij.2 = j₀ := by omega
            exact hne_pair (Prod.ext heq1 heq2)
          rw [map_mul]
          rcases hlt_or with h1 | h2
          · exact lt_of_le_of_lt
              (mul_le_mul_of_nonneg_left (coeff_le_polyGauss v Q ij.2) (v.nonneg _))
              (mul_lt_mul_of_pos_right (hi₀_lt ij.1 h1) hQ_pos)
          · exact lt_of_le_of_lt
              (mul_le_mul_of_nonneg_right (coeff_le_polyGauss v P ij.1) (v.nonneg _))
              (mul_lt_mul_of_pos_left (hj₀_lt ij.2 h2) hP_pos)
        obtain ⟨B, hB_lt, hB_ub⟩ :
            ∃ B : ℝ, B < polyGauss v P * polyGauss v Q ∧
              ∀ ij ∈ s, v (P.coeff ij.1 * Q.coeff ij.2) ≤ B := by
          refine ⟨s.sup' hne (fun ij ↦ v (P.coeff ij.1 * Q.coeff ij.2)), ?_, ?_⟩
          · exact (Finset.sup'_lt_iff hne).mpr hterm_lt
          · exact fun ij hij ↦ Finset.le_sup' (fun p ↦ v (P.coeff p.1 * Q.coeff p.2)) hij
        obtain ⟨ij₁, hij₁⟩ := hne
        have hB_nn : 0 ≤ B := (v.nonneg _).trans (hB_ub ij₁ hij₁)
        exact (nonarchimedean_sum_le hv s _ hB_nn hB_ub).trans_lt hB_lt
    rw [nonarchimedean_add_eq_left_of_lt hv hrest_lt, map_mul, hi₀_eq, hj₀_eq] at hcoeff
    exact hcoeff

/-- **Non-Archimedean Derivative Contraction:** `polyGauss v P.derivative ≤ polyGauss v P`. -/
theorem polyGauss_derivative_le {v : AbsoluteValue E ℝ} (hv : IsNonarchimedean v) (P : E[X]) :
    polyGauss v P.derivative ≤ polyGauss v P := by
  rw [polyGauss_le_iff v P.derivative (polyGauss_nonneg v P)]
  intro n
  have hcast : ((n : E) + 1) = ((n + 1 : ℕ) : E) := by
    push_cast
    rfl
  rw [Polynomial.coeff_derivative, map_mul, hcast]
  calc v (P.coeff (n + 1)) * v ((n + 1 : ℕ) : E)
      ≤ v (P.coeff (n + 1)) * 1 :=
        mul_le_mul_of_nonneg_left (nonarchimedean_natCast_le_one hv (n + 1)) (v.nonneg _)
    _ = v (P.coeff (n + 1)) := mul_one _
    _ ≤ polyGauss v P := coeff_le_polyGauss v P (n + 1)

/-- **Rational Logarithmic-Derivative Gauss Contraction:** For any polynomials `P, Q : E[X]`,
the numerator `P' Q - P Q'` of `d/dT (P/Q) / (P/Q)` has Gauss norm at most `polyGauss v (P * Q)`. -/
theorem polyGauss_logDeriv_num_le {v : AbsoluteValue E ℝ} (hv : IsNonarchimedean v)
    (P Q : E[X]) :
    polyGauss v (P.derivative * Q - P * Q.derivative) ≤ polyGauss v (P * Q) := by
  rw [polyGauss_le_iff v _ (polyGauss_nonneg v (P * Q))]
  intro n
  rw [Polynomial.coeff_sub]
  have h1 : v ((P.derivative * Q).coeff n) ≤ polyGauss v P * polyGauss v Q := by
    calc v ((P.derivative * Q).coeff n)
        ≤ polyGauss v (P.derivative * Q) := coeff_le_polyGauss v _ n
      _ = polyGauss v P.derivative * polyGauss v Q := polyGauss_mul hv P.derivative Q
      _ ≤ polyGauss v P * polyGauss v Q :=
          mul_le_mul_of_nonneg_right (polyGauss_derivative_le hv P) (polyGauss_nonneg v Q)
  have h2 : v ((P * Q.derivative).coeff n) ≤ polyGauss v P * polyGauss v Q := by
    calc v ((P * Q.derivative).coeff n)
        ≤ polyGauss v (P * Q.derivative) := coeff_le_polyGauss v _ n
      _ = polyGauss v P * polyGauss v Q.derivative := polyGauss_mul hv P Q.derivative
      _ ≤ polyGauss v P * polyGauss v Q :=
          mul_le_mul_of_nonneg_left (polyGauss_derivative_le hv Q) (polyGauss_nonneg v P)
  rw [polyGauss_mul hv P Q]
  calc v ((P.derivative * Q).coeff n - (P * Q.derivative).coeff n)
      ≤ max (v ((P.derivative * Q).coeff n)) (v (-(P * Q.derivative).coeff n)) := by
        simpa [sub_eq_add_neg] using
          hv ((P.derivative * Q).coeff n) (-(P * Q.derivative).coeff n)
    _ = max (v ((P.derivative * Q).coeff n)) (v ((P * Q.derivative).coeff n)) := by
        rw [v.map_neg]
    _ ≤ polyGauss v P * polyGauss v Q := max_le h1 h2

/-- **Non-Archimedean Disc-to-Pluriform Evaluation Duality (`IsDisc` + `IsIntegralForm`):**
If a weight-`m` pluriform `θ_T : E[X]` on a `ν`-scaled formal disc (`θ_T(0) = ν^m * θ₀`) satisfies
the Gauss logarithmic-form integrality bound `(P * Q)^m * θ_T` bounded in Gauss norm by
`(P' Q - P Q')^m` for non-zero `P, Q : E[X]`, then `v θ₀ ≤ (v ν)⁻¹ ^ m`. -/
theorem nonarchimedean_disc_pluriform_eval_le {v : AbsoluteValue E ℝ} (hv : IsNonarchimedean v)
    {m : ℕ} {ν θ₀ : E} (hν : ν ≠ 0) {θ_T P Q : E[X]} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (h0 : θ_T.coeff 0 = ν ^ m * θ₀)
    (hint : polyGauss v ((P * Q) ^ m * θ_T) ≤
      polyGauss v ((P.derivative * Q - P * Q.derivative) ^ m)) :
    v θ₀ ≤ (v ν)⁻¹ ^ m := by
  have hpow_mul : ∀ (R : E[X]) (k : ℕ), polyGauss v (R ^ k) = (polyGauss v R) ^ k := by
    intro R k
    induction k with
    | zero =>
      rw [pow_zero, pow_zero]
      apply le_antisymm
      · rw [polyGauss_le_iff v 1 zero_le_one]
        intro n
        rw [Polynomial.coeff_one]
        split_ifs <;> simp
      · simpa using coeff_le_polyGauss v 1 0
    | succ k' ih =>
      rw [pow_succ, polyGauss_mul hv, ih, pow_succ]
  have hPQ_ne : P * Q ≠ 0 := mul_ne_zero hP hQ
  have hPQ_pos : 0 < (polyGauss v (P * Q)) ^ m :=
    pow_pos (polyGauss_pos_of_ne_zero v hPQ_ne) m
  have hlhs : (polyGauss v (P * Q)) ^ m * polyGauss v θ_T = polyGauss v ((P * Q) ^ m * θ_T) := by
    rw [polyGauss_mul hv ((P * Q) ^ m) θ_T, hpow_mul (P * Q) m]
  have hrhs : polyGauss v ((P.derivative * Q - P * Q.derivative) ^ m) ≤
      (polyGauss v (P * Q)) ^ m := by
    rw [hpow_mul]
    exact pow_le_pow_left₀ (polyGauss_nonneg v _) (polyGauss_logDeriv_num_le hv P Q) m
  have hθT_le : polyGauss v θ_T ≤ 1 := by
    have hmul_le : (polyGauss v (P * Q)) ^ m * polyGauss v θ_T ≤ (polyGauss v (P * Q)) ^ m * 1 := by
      rw [mul_one, hlhs]
      exact hint.trans hrhs
    exact le_of_mul_le_mul_left hmul_le hPQ_pos
  have hc0 : v (ν ^ m * θ₀) ≤ 1 := by
    rw [← h0]
    exact (coeff_le_polyGauss v θ_T 0).trans hθT_le
  rw [map_mul, map_pow] at hc0
  have hν_pos : 0 < (v ν) ^ m := pow_pos (v.pos hν) m
  rw [inv_pow, inv_eq_one_div]
  exact (le_div_iff₀' hν_pos).mpr hc0

end NonArchimedeanGauss

/-! ## Part II: Universal Genus-Independent `r = 1/8` Disc Univalence & the `+ 4s` Bridge -/

section ArchimedeanDiscUnivalence

/-- Power-series tail `A(T) = ∑_{j=1}^N a_j T^j` of a monic pole `T^k f_k(T) = 1 + A(T)`. -/
def discTail (N : ℕ) (a : ℕ → ℂ) (T : ℂ) : ℂ :=
  ∑ j ∈ Finset.Icc 1 N, a j * T ^ j

/-- Formal complex derivative `A'(T) = ∑_{j=1}^N j a_j T^{j-1}` of `discTail N a`. -/
def discTailDeriv (N : ℕ) (a : ℕ → ℂ) (T : ℂ) : ℂ :=
  ∑ j ∈ Finset.Icc 1 N, (j : ℂ) * a j * T ^ (j - 1)

/-- The genus-independent local uniformizer `u(T) = f_{2g}(T)/f_{2g+1}(T) = T(1 + A(T))/(1 + B(T))`
constructed from two adjacent monic `IsDisc` pole representatives of orders `2g` and `2g + 1`. -/
noncomputable def discUniformizer (N : ℕ) (a b : ℕ → ℂ) (T : ℂ) : ℂ :=
  T * (1 + discTail N a T) / (1 + discTail N b T)

/-- Explicit derivative `u'(T)` of `discUniformizer N a b`. -/
noncomputable def discUniformizerDeriv (N : ℕ) (a b : ℕ → ℂ) (T : ℂ) : ℂ :=
  1 + (discTail N a T - discTail N b T) / (1 + discTail N b T) +
    T * ((discTailDeriv N a T - discTailDeriv N b T) * (1 + discTail N b T) -
      (discTail N a T - discTail N b T) * discTailDeriv N b T) / (1 + discTail N b T) ^ 2

theorem hasDerivAt_discTail (N : ℕ) (a : ℕ → ℂ) (T : ℂ) :
    HasDerivAt (discTail N a) (discTailDeriv N a T) T := by
  unfold discTail discTailDeriv
  have hterm : ∀ j ∈ Finset.Icc 1 N,
      HasDerivAt (fun z : ℂ ↦ a j * z ^ j) ((j : ℂ) * a j * T ^ (j - 1)) T := by
    intro j _
    simpa [mul_comm, mul_left_comm, mul_assoc] using (hasDerivAt_pow j T).const_mul (a j)
  exact HasDerivAt.fun_sum hterm

/-- Geometric-series bound `∑_{j=1}^N r^j ≤ r / (1 - r)` for `0 ≤ r < 1`. -/
theorem sum_Icc_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ j ∈ Finset.Icc 1 N, r ^ j ≤ r / (1 - r) := by
  have hsub : 0 < 1 - r := sub_pos.mpr hr1
  rw [le_div_iff₀ hsub]
  have htele : ∀ M : ℕ, (∑ j ∈ Finset.Icc 1 M, r ^ j) * (1 - r) = r - r ^ (M + 1) := by
    intro M
    induction M with
    | zero =>
      have hempty : Finset.Icc 1 0 = ∅ := by simp
      rw [hempty, Finset.sum_empty]
      ring
    | succ m ihm =>
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), add_mul, ihm, pow_succ r (m + 1)]
      ring
  rw [htele N]
  have hpow_nn : 0 ≤ r ^ (N + 1) := pow_nonneg hr0 (N + 1)
  linarith

/-- Derivative geometric-series bound `∑_{j=1}^N j r^{j-1} ≤ 1 / (1 - r)^2` for `0 ≤ r < 1`. -/
theorem sum_Icc_mul_pow_pred_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ j ∈ Finset.Icc 1 N, (j : ℝ) * r ^ (j - 1) ≤ 1 / (1 - r) ^ 2 := by
  have hsub : 0 < 1 - r := sub_pos.mpr hr1
  rw [le_div_iff₀ (sq_pos_of_pos hsub)]
  have htele : ∀ M : ℕ,
      (∑ j ∈ Finset.Icc 1 M, (j : ℝ) * r ^ (j - 1)) * (1 - r) ^ 2 =
        1 - ((M : ℝ) + 1) * r ^ M + (M : ℝ) * r ^ (M + 1) := by
    intro M
    induction M with
    | zero =>
      have hempty : Finset.Icc 1 0 = ∅ := by simp
      rw [hempty, Finset.sum_empty]
      simp
    | succ m ihm =>
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), add_mul, ihm]
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      rw [pow_succ r m, pow_succ r (m + 1)]
      ring
  rw [htele N]
  have hdrop : 0 ≤ ((N : ℝ) + 1 - (N : ℝ) * r) * r ^ N := by
    have h1 : (N : ℝ) * r ≤ (N : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left hr1.le (Nat.cast_nonneg N)
    exact mul_nonneg (by linarith) (pow_nonneg hr0 N)
  have hexp : ((N : ℝ) + 1 - (N : ℝ) * r) * r ^ N =
      ((N : ℝ) + 1) * r ^ N - (N : ℝ) * r ^ (N + 1) := by
    rw [pow_succ r N]
    ring
  linarith

theorem norm_discTail_le_seventh {N : ℕ} {a : ℕ → ℂ} (ha : ∀ j ∈ Finset.Icc 1 N, ‖a j‖ ≤ 1)
    {T : ℂ} (hT : ‖T‖ ≤ 1 / 8) :
    ‖discTail N a T‖ ≤ 1 / 7 := by
  unfold discTail
  calc ‖∑ j ∈ Finset.Icc 1 N, a j * T ^ j‖
      ≤ ∑ j ∈ Finset.Icc 1 N, ‖a j * T ^ j‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.Icc 1 N, (1 / 8 : ℝ) ^ j := by
        apply Finset.sum_le_sum
        intro j hj
        rw [norm_mul, norm_pow]
        calc ‖a j‖ * ‖T‖ ^ j
            ≤ 1 * (1 / 8 : ℝ) ^ j :=
              mul_le_mul (ha j hj) (pow_le_pow_left₀ (norm_nonneg T) hT j)
                (pow_nonneg (norm_nonneg T) j) zero_le_one
          _ = (1 / 8 : ℝ) ^ j := one_mul _
    _ ≤ (1 / 8 : ℝ) / (1 - 1 / 8) := sum_Icc_pow_le (by norm_num) (by norm_num) N
    _ = 1 / 7 := by norm_num

theorem norm_discTailDeriv_le {N : ℕ} {a : ℕ → ℂ} (ha : ∀ j ∈ Finset.Icc 1 N, ‖a j‖ ≤ 1)
    {T : ℂ} (hT : ‖T‖ ≤ 1 / 8) :
    ‖discTailDeriv N a T‖ ≤ 64 / 49 := by
  unfold discTailDeriv
  calc ‖∑ j ∈ Finset.Icc 1 N, (j : ℂ) * a j * T ^ (j - 1)‖
      ≤ ∑ j ∈ Finset.Icc 1 N, ‖(j : ℂ) * a j * T ^ (j - 1)‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.Icc 1 N, (j : ℝ) * (1 / 8 : ℝ) ^ (j - 1) := by
        apply Finset.sum_le_sum
        intro j hj
        rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg j)
        calc ‖a j‖ * ‖T‖ ^ (j - 1)
            ≤ 1 * (1 / 8 : ℝ) ^ (j - 1) :=
              mul_le_mul (ha j hj) (pow_le_pow_left₀ (norm_nonneg T) hT (j - 1))
                (pow_nonneg (norm_nonneg T) (j - 1)) zero_le_one
          _ = (1 / 8 : ℝ) ^ (j - 1) := one_mul _
    _ ≤ 1 / (1 - (1 / 8 : ℝ)) ^ 2 := sum_Icc_mul_pow_pred_le (by norm_num) (by norm_num) N
    _ = 64 / 49 := by norm_num

theorem norm_one_add_discTail_ge {N : ℕ} {b : ℕ → ℂ} (hb : ∀ j ∈ Finset.Icc 1 N, ‖b j‖ ≤ 1)
    {T : ℂ} (hT : ‖T‖ ≤ 1 / 8) :
    (6 / 7 : ℝ) ≤ ‖1 + discTail N b T‖ ∧ 1 + discTail N b T ≠ 0 := by
  have hle := norm_discTail_le_seventh hb hT
  have htri : ‖(1 : ℂ)‖ - ‖discTail N b T‖ ≤ ‖1 + discTail N b T‖ := by
    simpa using norm_sub_norm_le (1 : ℂ) (-discTail N b T)
  rw [norm_one] at htri
  have hge : (6 / 7 : ℝ) ≤ ‖1 + discTail N b T‖ := by linarith
  refine ⟨hge, ?_⟩
  intro h0
  rw [h0, norm_zero] at hge
  norm_num at hge

theorem hasDerivAt_discUniformizer {N : ℕ} {a b : ℕ → ℂ}
    (hb : ∀ j ∈ Finset.Icc 1 N, ‖b j‖ ≤ 1) {T : ℂ} (hT : ‖T‖ ≤ 1 / 8) :
    HasDerivAt (discUniformizer N a b) (discUniformizerDeriv N a b T) T := by
  have hne : 1 + discTail N b T ≠ 0 := (norm_one_add_discTail_ge hb hT).2
  have hA : HasDerivAt (fun z : ℂ ↦ 1 + discTail N a z) (discTailDeriv N a T) T := by
    simpa using (hasDerivAt_const T (1 : ℂ)).fun_add (hasDerivAt_discTail N a T)
  have hB : HasDerivAt (fun z : ℂ ↦ 1 + discTail N b z) (discTailDeriv N b T) T := by
    simpa using (hasDerivAt_const T (1 : ℂ)).fun_add (hasDerivAt_discTail N b T)
  have hnum : HasDerivAt (fun z : ℂ ↦ z * (1 + discTail N a z))
      (1 * (1 + discTail N a T) + T * discTailDeriv N a T) T :=
    (hasDerivAt_id T).fun_mul hA
  have hquot : HasDerivAt (discUniformizer N a b)
      (((1 * (1 + discTail N a T) + T * discTailDeriv N a T) * (1 + discTail N b T) -
        (T * (1 + discTail N a T)) * discTailDeriv N b T) / (1 + discTail N b T) ^ 2) T :=
    hnum.fun_div hB hne
  refine hquot.congr_deriv ?_
  unfold discUniformizerDeriv
  field_simp [hne]
  ring

/-- **Genus-Independent Noshiro–Warschawski Derivative Estimate on `‖T‖ ≤ 1 / 8`:**
For *any* `N : ℕ` and any unit-bounded coefficient sequences `a, b`, `‖u'(T) - 1‖ ≤ 19 / 21 < 1`
(hence `2 / 21 ≤ (u'(T)).re`) across `‖T‖ ≤ 1 / 8`. -/
theorem norm_discUniformizerDeriv_sub_one_le {N : ℕ} {a b : ℕ → ℂ}
    (ha : ∀ j ∈ Finset.Icc 1 N, ‖a j‖ ≤ 1) (hb : ∀ j ∈ Finset.Icc 1 N, ‖b j‖ ≤ 1)
    {T : ℂ} (hT : ‖T‖ ≤ 1 / 8) :
    ‖discUniformizerDeriv N a b T - 1‖ ≤ 19 / 21 ∧
      (2 / 21 : ℝ) ≤ (discUniformizerDeriv N a b T).re := by
  have hA := norm_discTail_le_seventh ha hT
  have hB := norm_discTail_le_seventh hb hT
  have hAp := norm_discTailDeriv_le ha hT
  have hBp := norm_discTailDeriv_le hb hT
  have hden := (norm_one_add_discTail_ge hb hT).1
  have hden_pos : (0 : ℝ) < ‖1 + discTail N b T‖ := lt_of_lt_of_le (by norm_num) hden
  have h1pB : ‖1 + discTail N b T‖ ≤ 8 / 7 := by
    calc ‖1 + discTail N b T‖ ≤ ‖(1 : ℂ)‖ + ‖discTail N b T‖ := norm_add_le _ _
      _ = 1 + ‖discTail N b T‖ := by rw [norm_one]
      _ ≤ 1 + 1 / 7 := by linarith
      _ = 8 / 7 := by norm_num
  have hdiffAB : ‖discTail N a T - discTail N b T‖ ≤ 2 / 7 := by
    calc ‖discTail N a T - discTail N b T‖
        ≤ ‖discTail N a T‖ + ‖discTail N b T‖ := norm_sub_le _ _
      _ ≤ 1 / 7 + 1 / 7 := add_le_add hA hB
      _ = 2 / 7 := by norm_num
  have hdiffABp : ‖discTailDeriv N a T - discTailDeriv N b T‖ ≤ 128 / 49 := by
    calc ‖discTailDeriv N a T - discTailDeriv N b T‖
        ≤ ‖discTailDeriv N a T‖ + ‖discTailDeriv N b T‖ := norm_sub_le _ _
      _ ≤ 64 / 49 + 64 / 49 := add_le_add hAp hBp
      _ = 128 / 49 := by norm_num
  have hrew : discUniformizerDeriv N a b T - 1 =
      (discTail N a T - discTail N b T) / (1 + discTail N b T) +
      T * ((discTailDeriv N a T - discTailDeriv N b T) * (1 + discTail N b T) -
        (discTail N a T - discTail N b T) * discTailDeriv N b T) /
        (1 + discTail N b T) ^ 2 := by
    unfold discUniformizerDeriv
    ring
  have hterm1 : ‖(discTail N a T - discTail N b T) / (1 + discTail N b T)‖ ≤ 1 / 3 := by
    rw [norm_div, div_le_iff₀ hden_pos]
    linarith
  have hnum2 :
      ‖(discTailDeriv N a T - discTailDeriv N b T) * (1 + discTail N b T) -
        (discTail N a T - discTail N b T) * discTailDeriv N b T‖ ≤ 1152 / 343 := by
    calc ‖(discTailDeriv N a T - discTailDeriv N b T) * (1 + discTail N b T) -
          (discTail N a T - discTail N b T) * discTailDeriv N b T‖
        ≤ ‖(discTailDeriv N a T - discTailDeriv N b T) * (1 + discTail N b T)‖ +
            ‖(discTail N a T - discTail N b T) * discTailDeriv N b T‖ := norm_sub_le _ _
      _ = ‖discTailDeriv N a T - discTailDeriv N b T‖ * ‖1 + discTail N b T‖ +
            ‖discTail N a T - discTail N b T‖ * ‖discTailDeriv N b T‖ := by
          rw [norm_mul, norm_mul]
      _ ≤ (128 / 49) * (8 / 7) + (2 / 7) * (64 / 49) :=
          add_le_add (mul_le_mul hdiffABp h1pB (norm_nonneg _) (by norm_num))
            (mul_le_mul hdiffAB hBp (norm_nonneg _) (by norm_num))
      _ = 1152 / 343 := by norm_num
  have hden2 : (36 / 49 : ℝ) ≤ ‖(1 + discTail N b T) ^ 2‖ := by
    rw [norm_pow]
    nlinarith
  have hterm2 :
      ‖T * ((discTailDeriv N a T - discTailDeriv N b T) * (1 + discTail N b T) -
        (discTail N a T - discTail N b T) * discTailDeriv N b T) /
        (1 + discTail N b T) ^ 2‖ ≤ 4 / 7 := by
    rw [norm_div, norm_mul]
    have hden2_pos : (0 : ℝ) < ‖(1 + discTail N b T) ^ 2‖ := lt_of_lt_of_le (by norm_num) hden2
    rw [div_le_iff₀ hden2_pos]
    have hprod : ‖T‖ *
        ‖(discTailDeriv N a T - discTailDeriv N b T) * (1 + discTail N b T) -
          (discTail N a T - discTail N b T) * discTailDeriv N b T‖ ≤ (1 / 8) * (1152 / 343) :=
      mul_le_mul hT hnum2 (norm_nonneg _) (by norm_num)
    linarith
  have hmain : ‖discUniformizerDeriv N a b T - 1‖ ≤ 19 / 21 := by
    rw [hrew]
    calc ‖(discTail N a T - discTail N b T) / (1 + discTail N b T) +
          T * ((discTailDeriv N a T - discTailDeriv N b T) * (1 + discTail N b T) -
            (discTail N a T - discTail N b T) * discTailDeriv N b T) /
            (1 + discTail N b T) ^ 2‖
        ≤ 1 / 3 + 4 / 7 := (norm_add_le _ _).trans (add_le_add hterm1 hterm2)
      _ = 19 / 21 := by norm_num
  refine ⟨hmain, ?_⟩
  have hre : |(discUniformizerDeriv N a b T - 1).re| ≤ 19 / 21 :=
    (Complex.abs_re_le_norm _).trans hmain
  rw [Complex.sub_re, Complex.one_re] at hre
  linarith [(abs_le.mp hre).1]

/-- **Universal `r = 1 / 8` Univalence Theorem:**
`discUniformizer N a b` is globally injective on `closedBall (0 : ℂ) (1 / 8)` for every `N : ℕ` and
every pair of unit-bounded pole tails `a, b`—independently of the genus `g`. -/
theorem discUniformizer_injOn_eighth {N : ℕ} {a b : ℕ → ℂ}
    (ha : ∀ j ∈ Finset.Icc 1 N, ‖a j‖ ≤ 1) (hb : ∀ j ∈ Finset.Icc 1 N, ‖b j‖ ≤ 1) :
    Set.InjOn (discUniformizer N a b) (closedBall (0 : ℂ) (1 / 8)) := by
  intro z₁ hz₁ z₂ hz₂ heq
  rw [mem_closedBall_zero_iff] at hz₁ hz₂
  let γ : ℝ → ℂ := fun t ↦ (1 - t : ℝ) • z₁ + (t : ℝ) • z₂
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖γ t‖ ≤ 1 / 8 := by
    rintro t ⟨ht0, ht1⟩
    dsimp [γ]
    calc ‖(1 - t : ℝ) • z₁ + (t : ℝ) • z₂‖
        ≤ ‖(1 - t : ℝ) • z₁‖ + ‖(t : ℝ) • z₂‖ := norm_add_le _ _
      _ = |1 - t| * ‖z₁‖ + |t| * ‖z₂‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ = (1 - t) * ‖z₁‖ + t * ‖z₂‖ := by
          rw [abs_of_nonneg (by linarith), abs_of_nonneg ht0]
      _ ≤ (1 - t) * (1 / 8) + t * (1 / 8) :=
          add_le_add (mul_le_mul_of_nonneg_left hz₁ (by linarith))
            (mul_le_mul_of_nonneg_left hz₂ ht0)
      _ = 1 / 8 := by ring
  let φ : ℝ → ℝ := fun t ↦ ((discUniformizer N a b (γ t) - discUniformizer N a b z₁) *
      starRingEnd ℂ (z₂ - z₁)).re
  have hφ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt φ ((discUniformizerDeriv N a b (γ t)).re * ‖z₂ - z₁‖ ^ 2) t := by
    intro t ht
    have hγ_d : HasDerivAt γ (z₂ - z₁) t := by
      have hsub_d : HasDerivAt (fun s : ℝ ↦ (1 : ℝ) - s) (0 - 1) t :=
        HasDerivAt.fun_sub (hasDerivAt_const t (1 : ℝ)) (hasDerivAt_id t)
      have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s : ℝ) • z₁) ((-1 : ℝ) • z₁) t := by
        simpa using hsub_d.smul_const z₁
      have h2 : HasDerivAt (fun s : ℝ ↦ (s : ℝ) • z₂) ((1 : ℝ) • z₂) t :=
        (hasDerivAt_id t).smul_const z₂
      refine (h1.add h2).congr_deriv ?_
      simp [sub_eq_add_neg, add_comm]
    have hu_d := hasDerivAt_discUniformizer (a := a) hb (hγ_mem t ht)
    have hcomp : HasDerivAt (fun s : ℝ ↦ discUniformizer N a b (γ s) - discUniformizer N a b z₁)
        (discUniformizerDeriv N a b (γ t) * (z₂ - z₁)) t := by
      simpa [mul_comm] using (hu_d.comp t hγ_d).sub_const (discUniformizer N a b z₁)
    have hmul : HasDerivAt (fun s : ℝ ↦ (discUniformizer N a b (γ s) - discUniformizer N a b z₁) *
        starRingEnd ℂ (z₂ - z₁))
        (discUniformizerDeriv N a b (γ t) * (z₂ - z₁) * starRingEnd ℂ (z₂ - z₁)) t := by
      simpa using hcomp.mul_const (starRingEnd ℂ (z₂ - z₁))
    have hre : HasDerivAt φ
        ((discUniformizerDeriv N a b (γ t) * (z₂ - z₁) * starRingEnd ℂ (z₂ - z₁)).re) t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hmul
    refine hre.congr_deriv ?_
    have hnorm : (z₂ - z₁) * starRingEnd ℂ (z₂ - z₁) = ((‖z₂ - z₁‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [mul_assoc, hnorm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hφ0 : φ 0 = 0 := by simp [φ, γ]
  have hφ1 : φ 1 = 0 := by simp [φ, γ, heq]
  have hcont : ContinuousOn φ (Set.Icc 0 1) :=
    fun t ht ↦ (hφ_deriv t ht).continuousAt.continuousWithinAt
  have hdiff : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt φ ((discUniformizerDeriv N a b (γ t)).re * ‖z₂ - z₁‖ ^ 2) t :=
    fun t ht ↦ hφ_deriv t ⟨ht.1.le, ht.2.le⟩
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope φ _ zero_lt_one hcont hdiff
  rw [hφ1, hφ0, sub_zero, sub_zero, zero_div] at hc_eq
  have hre_pos : (2 / 21 : ℝ) ≤ (discUniformizerDeriv N a b (γ c)).re :=
    (norm_discUniformizerDeriv_sub_one_le ha hb (hγ_mem c ⟨hc_mem.1.le, hc_mem.2.le⟩)).2
  have hsq_zero : ‖z₂ - z₁‖ ^ 2 = 0 := by nlinarith
  have hnorm_zero : ‖z₂ - z₁‖ = 0 := sq_eq_zero_iff.mp hsq_zero
  exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero)).symm

/-- **Polar Submean Area Evaluation on `closedBall 0 (1 / 8)`:**
Integrating `ArithmeticJets.CG.norm_rpow_le_circleAverage` against `2π r dr` over `r ∈ [0, 1 / 8]`
bounds `(π / 64) · ‖g 0‖^(2 / m)` by `∫ r in (0 : ℝ)..(1 / 8), 2 * π * r * circleAverage ...`,
giving the `8 / √π` per-weight factor when the polar integral is at most `1`. -/
theorem disc_submean_area_eval_le {g : ℂ → ℂ} {m : ℕ} (hm : 0 < m)
    (hg : AnalyticOnNhd ℂ g (closedBall (0 : ℂ) (1 / 8))) :
    (Real.pi / 64) * ‖g 0‖ ^ ((2 : ℝ) / (m : ℝ)) ≤
      ∫ r in (0 : ℝ)..(1 / 8),
        (2 * Real.pi * r) * circleAverage (fun z ↦ ‖g z‖ ^ ((2 : ℝ) / (m : ℝ))) 0 r := by
  set p : ℝ := (2 : ℝ) / (m : ℝ)
  have hp : 0 < p := div_pos two_pos (Nat.cast_pos.mpr hm)
  have hpoint : ∀ r ∈ Set.Icc (0 : ℝ) (1 / 8),
      (2 * Real.pi * r) * ‖g 0‖ ^ p ≤
        (2 * Real.pi * r) * circleAverage (fun z ↦ ‖g z‖ ^ p) 0 r := by
    rintro r ⟨hr0, hr1⟩
    have hsub : closedBall (0 : ℂ) |r| ⊆ closedBall (0 : ℂ) (1 / 8) := by
      rw [abs_of_nonneg hr0]
      exact closedBall_subset_closedBall hr1
    have hca := ArithmeticJets.CG.norm_rpow_le_circleAverage (hg.mono hsub) hp
    have h2pir : 0 ≤ 2 * Real.pi * r :=
      mul_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) hr0
    exact mul_le_mul_of_nonneg_left hca h2pir
  have hu : ContinuousOn (fun z : ℂ ↦ ‖g z‖ ^ p) (closedBall (0 : ℂ) (1 / 8)) :=
    hg.continuousOn.norm.rpow_const (fun _ _ ↦ Or.inr hp.le)
  have hca_cont : ContinuousOn
      (fun r : ℝ ↦ circleAverage (fun z ↦ ‖g z‖ ^ p) 0 r) (Set.Icc (0 : ℝ) (1 / 8)) := by
    have hu_sub : ContinuousOn (fun z : ℂ ↦ ‖g z‖ ^ p)
        {z : ℂ | ‖z - 0‖ ∈ Set.Icc (0 : ℝ) (1 / 8)} := by
      refine hu.mono ?_
      intro z hz
      change ‖z - 0‖ ∈ Set.Icc (0 : ℝ) (1 / 8) at hz
      rw [sub_zero] at hz
      rw [mem_closedBall_zero_iff]
      exact hz.2
    exact ContinuousOn.circleAverage hu_sub (fun _ hr ↦ hr.1)
  have hint_lhs : IntervalIntegrable
      (fun r : ℝ ↦ (2 * Real.pi * r) * ‖g 0‖ ^ p) MeasureTheory.volume 0 (1 / 8) :=
    (((continuous_const.mul continuous_id).mul continuous_const)).intervalIntegrable 0 (1 / 8)
  have hint_rhs : IntervalIntegrable
      (fun r : ℝ ↦ (2 * Real.pi * r) * circleAverage (fun z ↦ ‖g z‖ ^ p) 0 r)
      MeasureTheory.volume 0 (1 / 8) := by
    have hcont_on : ContinuousOn
        (fun r : ℝ ↦ (2 * Real.pi * r) * circleAverage (fun z ↦ ‖g z‖ ^ p) 0 r)
        (Set.uIcc (0 : ℝ) (1 / 8)) := by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 8)]
      exact ((continuous_const.mul continuous_id).continuousOn).mul hca_cont
    exact hcont_on.intervalIntegrable
  have hle_int := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1 / 8)
    hint_lhs hint_rhs hpoint
  have hlhs_val : (∫ r in (0 : ℝ)..(1 / 8), (2 * Real.pi * r) * ‖g 0‖ ^ p) =
      (Real.pi / 64) * ‖g 0‖ ^ p := by
    have hrew : (fun r : ℝ ↦ (2 * Real.pi * r) * ‖g 0‖ ^ p) =
        (fun r : ℝ ↦ (2 * Real.pi * ‖g 0‖ ^ p) * r) := by
      ext r
      ring
    rw [hrew, intervalIntegral.integral_const_mul, integral_id]
    ring
  rwa [hlhs_val] at hle_int

/-- Numerical enclosure `(8 / √π) < exp 4` justifying the universal `+ 4` per-degree constant
in `SharpMordellConjecture.lean` from `r = 1 / 8` disc area `π / 64`. -/
theorem eight_div_sqrt_pi_lt_exp_four :
    8 / Real.sqrt Real.pi < Real.exp 4 := by
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hsqrt_gt : (1 : ℝ) < Real.sqrt Real.pi := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
  have hexp1 : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hexp2 : (4 : ℝ) < (Real.exp 1) ^ 2 := by nlinarith
  have hexp4 : (16 : ℝ) < Real.exp 4 := by
    have h4 : Real.exp 4 = ((Real.exp 1) ^ 2) ^ 2 := by
      rw [← pow_mul, ← Real.exp_nat_mul]
      norm_num
    rw [h4]
    nlinarith
  calc 8 / Real.sqrt Real.pi < 8 / 1 :=
        div_lt_div_of_pos_left (by norm_num) zero_lt_one hsqrt_gt
    _ = 8 := by norm_num
    _ < Real.exp 4 := by linarith

/-- **The Exact `+ 4 * s` Archimedean Disc-to-Pluriform Bridge (`SharpMordellConjecture.lean`):**
Given local disc-to-pluriform bounds `log |η_v(0)|_v ≤ -m log |μ_v|_v + m log(8 / √π)` at infinite
places (of total multiplicity `∑_v mult_v = [E : F] * [F : ℚ]` with `[F : ℚ] ≤ s`) and
`log |θ_w(0)|_w ≤ -m log |ν_w|_w` at finite places, together with the `HeightLe` disc inequality
`-(∑_v mult_v log |μ_v| + ∑_w log |ν_w|) ≤ [E : F] * B_disc`, the global `FormsLe` evaluation sum
is bounded by `m * [E : F] * (B_disc + 4 * s)`. -/
theorem archimedean_disc_pluriform_four_s_bound {ι_inf ι_fin : Type*}
    (s_inf : Finset ι_inf) (s_fin : Finset ι_fin)
    (mult : ι_inf → ℕ) (d_FE d_FQ s m : ℕ)
    (log_η log_μ : ι_inf → ℝ) (log_θ log_ν : ι_fin → ℝ) (B_disc : ℝ)
    (hmult : ∑ v ∈ s_inf, mult v = d_FE * d_FQ)
    (hdFQ : d_FQ ≤ s)
    (hinf : ∀ v ∈ s_inf,
      log_η v ≤ -(m : ℝ) * log_μ v + (m : ℝ) * Real.log (8 / Real.sqrt Real.pi))
    (hfin : ∀ w ∈ s_fin, log_θ w ≤ -(m : ℝ) * log_ν w)
    (hdisc : -(∑ v ∈ s_inf, (mult v : ℝ) * log_μ v + ∑ w ∈ s_fin, log_ν w) ≤
      (d_FE : ℝ) * B_disc) :
    ∑ v ∈ s_inf, (mult v : ℝ) * log_η v + ∑ w ∈ s_fin, log_θ w ≤
      (m : ℝ) * (d_FE : ℝ) * (B_disc + 4 * (s : ℝ)) := by
  have hlog_lt : Real.log (8 / Real.sqrt Real.pi) ≤ 4 := by
    rw [← Real.log_exp 4]
    exact Real.log_le_log (div_pos (by norm_num) (Real.sqrt_pos.mpr Real.pi_pos))
      eight_div_sqrt_pi_lt_exp_four.le
  have hsum_inf : ∑ v ∈ s_inf, (mult v : ℝ) * log_η v ≤
      -(m : ℝ) * ∑ v ∈ s_inf, (mult v : ℝ) * log_μ v +
        (m : ℝ) * (4 * ∑ v ∈ s_inf, (mult v : ℝ)) := by
    have hsplit : ∑ v ∈ s_inf, (mult v : ℝ) * (-(m : ℝ) * log_μ v + (m : ℝ) * 4) =
        -(m : ℝ) * ∑ v ∈ s_inf, (mult v : ℝ) * log_μ v +
          (m : ℝ) * (4 * ∑ v ∈ s_inf, (mult v : ℝ)) := by
      have hterm : ∀ v : ι_inf,
          (mult v : ℝ) * (-(m : ℝ) * log_μ v + (m : ℝ) * 4) =
            -(m : ℝ) * ((mult v : ℝ) * log_μ v) + ((m : ℝ) * 4) * (mult v : ℝ) := by
        intro v; ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, mul_assoc]
    calc ∑ v ∈ s_inf, (mult v : ℝ) * log_η v
        ≤ ∑ v ∈ s_inf, (mult v : ℝ) *
            (-(m : ℝ) * log_μ v + (m : ℝ) * Real.log (8 / Real.sqrt Real.pi)) := by
          apply Finset.sum_le_sum
          intro v hv
          exact mul_le_mul_of_nonneg_left (hinf v hv) (Nat.cast_nonneg _)
      _ ≤ ∑ v ∈ s_inf, (mult v : ℝ) * (-(m : ℝ) * log_μ v + (m : ℝ) * 4) := by
          apply Finset.sum_le_sum
          intro v _
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hlog_lt (Nat.cast_nonneg m))
      _ = -(m : ℝ) * ∑ v ∈ s_inf, (mult v : ℝ) * log_μ v +
            (m : ℝ) * (4 * ∑ v ∈ s_inf, (mult v : ℝ)) := hsplit
  have hsum_fin : ∑ w ∈ s_fin, log_θ w ≤ -(m : ℝ) * ∑ w ∈ s_fin, log_ν w := by
    calc ∑ w ∈ s_fin, log_θ w ≤ ∑ w ∈ s_fin, -(m : ℝ) * log_ν w := Finset.sum_le_sum hfin
      _ = -(m : ℝ) * ∑ w ∈ s_fin, log_ν w := by rw [← Finset.mul_sum]
  have hmult_r : ∑ v ∈ s_inf, (mult v : ℝ) = (d_FE : ℝ) * (d_FQ : ℝ) := by
    exact_mod_cast hmult
  have hdFQ_r : (d_FQ : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr hdFQ
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hdFE_nn : (0 : ℝ) ≤ (d_FE : ℝ) := Nat.cast_nonneg d_FE
  calc ∑ v ∈ s_inf, (mult v : ℝ) * log_η v + ∑ w ∈ s_fin, log_θ w
      ≤ (m : ℝ) * (-(∑ v ∈ s_inf, (mult v : ℝ) * log_μ v + ∑ w ∈ s_fin, log_ν w)) +
          (m : ℝ) * (4 * ((d_FE : ℝ) * (d_FQ : ℝ))) := by
        rw [← hmult_r]
        linarith
    _ ≤ (m : ℝ) * ((d_FE : ℝ) * B_disc) + (m : ℝ) * (4 * ((d_FE : ℝ) * (s : ℝ))) := by
        refine add_le_add (mul_le_mul_of_nonneg_left hdisc hm_nn) ?_
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdFQ_r hdFE_nn) (by norm_num))
          hm_nn
    _ = (m : ℝ) * (d_FE : ℝ) * (B_disc + 4 * (s : ℝ)) := by ring

end ArchimedeanDiscUnivalence

/-! ## Part III: Padé–Stepanov Multiplicity-`(2m+1)` Site Jets & Prime Cancellation -/

section PadeStepanovJets

variable {K : Type*} [Field K] [CharZero K]

/-- Falling factorial `∏_{j=0}^{k-1} (α - j)` in any characteristic-zero field `K`. -/
def fallingProd (α : K) : ℕ → K
  | 0 => 1
  | k + 1 => fallingProd α k * (α - (k : K))

theorem fallingProd_shift (α : K) (k : ℕ) :
    fallingProd α (k + 1) = α * fallingProd (α - 1) k := by
  induction k with
  | zero => simp [fallingProd]
  | succ r ih =>
    calc fallingProd α (r + 2)
        = fallingProd α (r + 1) * (α - ((r + 1 : ℕ) : K)) := rfl
      _ = (α * fallingProd (α - 1) r) * ((α - 1) - (r : K)) := by
          rw [ih]
          push_cast
          ring
      _ = α * fallingProd (α - 1) (r + 1) := by
          simp only [fallingProd]
          ring

/-- Generalized binomial coefficient `binom(α, k) = fallingProd α k / k!`. -/
noncomputable def genBinom (α : K) (k : ℕ) : K :=
  fallingProd α k / (Nat.factorial k : K)

/-- The `k`-th coefficient `(-1)^k binom(m - ν, k) binom(2m - k, m)` of the degree-`m`
Padé–Stepanov denominator polynomial `B_{m, ν}(X)`. -/
noncomputable def padeCoeff (m : ℕ) (ν : K) (k : ℕ) : K :=
  if k ≤ m then
    (-1 : K) ^ k * genBinom ((m : K) - ν) k * (Nat.choose (2 * m - k) m : K)
  else
    0

/-- The degree-`m` Padé–Stepanov polynomial `B_{m, ν}(X) = ∑_{k=0}^m padeCoeff m ν k · X^k`
(with companion numerator `A_{m, ν}(X) = B_{m, -ν}(X)`). -/
noncomputable def padePoly (m : ℕ) (ν : K) : K[X] :=
  ∑ k ∈ Finset.range (m + 1), Polynomial.monomial k (padeCoeff m ν k)

@[simp]
theorem coeff_padePoly (m : ℕ) (ν : K) (k : ℕ) :
    (padePoly m ν).coeff k = padeCoeff m ν k := by
  have _ : CharZero K := inferInstance
  unfold padePoly
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply]
  by_cases hk : k < m + 1
  · rw [Finset.sum_eq_single k]
    · simp [Polynomial.coeff_monomial]
    · intro b _ hbk
      rw [Polynomial.coeff_monomial]
      simp [hbk]
    · intro hnot
      exact absurd (Finset.mem_range.mpr hk) hnot
  · rw [Finset.sum_eq_zero]
    · unfold padeCoeff
      have hnot : ¬ k ≤ m := by omega
      simp [hnot]
    · intro b hb
      have hbk : b ≠ k := by
        have := Finset.mem_range.mp hb
        omega
      rw [Polynomial.coeff_monomial]
      simp [hbk]

/-- Gauss hypergeometric differential operator
`L_{m, ν}(P) = X(1 - X) P'' + (-2m - (1 + ν - 2m) X) P' + m(ν - m) P`
annihilating `_2F_1(-m, ν - m; -2m; X)`. -/
noncomputable def padeHypergeomOp (m : ℕ) (ν : K) (P : K[X]) : K[X] :=
  (Polynomial.X * ((1 : K[X]) - Polynomial.X)) * P.derivative.derivative +
    (Polynomial.C (-2 * (m : K)) - Polynomial.C (1 + ν - 2 * (m : K)) * Polynomial.X) *
      P.derivative +
    Polynomial.C ((m : K) * (ν - (m : K))) * P

/-- Binomial identity `(N + 1) * choose N m = (N - m + 1) * choose (N + 1) m` for `m ≤ N`. -/
theorem choose_succ_left_mul {N m : ℕ} (hmN : m ≤ N) :
    (N + 1) * Nat.choose N m = (N - m + 1) * Nat.choose (N + 1) m := by
  have hmN1 : m ≤ N + 1 := Nat.le_succ_of_le hmN
  have hdiff : N + 1 - m = (N - m) + 1 := by omega
  apply Nat.eq_of_mul_eq_mul_right
    (Nat.mul_pos (Nat.factorial_pos m) (Nat.factorial_pos (N - m)))
  have h1 := Nat.choose_mul_factorial_mul_factorial hmN
  have h2 := Nat.choose_mul_factorial_mul_factorial hmN1
  rw [hdiff, Nat.factorial_succ (N - m)] at h2
  calc (N + 1) * Nat.choose N m * (m.factorial * (N - m).factorial)
      = (N + 1) * (Nat.choose N m * m.factorial * (N - m).factorial) := by ring
    _ = (N + 1) * N.factorial := by rw [h1]
    _ = (N + 1).factorial := (Nat.factorial_succ N).symm
    _ = Nat.choose (N + 1) m * m.factorial * ((N - m + 1) * (N - m).factorial) := h2.symm
    _ = (N - m + 1) * Nat.choose (N + 1) m * (m.factorial * (N - m).factorial) := by ring

/-- Binomial identity `(N - m + 1) * choose N (m - 1) = m * choose N m` for `1 ≤ m ≤ N`. -/
theorem choose_pred_right_mul {N m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    (N - m + 1) * Nat.choose N (m - 1) = m * Nat.choose N m := by
  have hm1N : m - 1 ≤ N := by omega
  have hdiff : N - (m - 1) = (N - m) + 1 := by omega
  have hm_eq : (m - 1) + 1 = m := by omega
  apply Nat.eq_of_mul_eq_mul_right
    (Nat.mul_pos (Nat.factorial_pos (m - 1)) (Nat.factorial_pos (N - m)))
  have h1 := Nat.choose_mul_factorial_mul_factorial hm1N
  have h2 := Nat.choose_mul_factorial_mul_factorial hmN
  rw [hdiff, Nat.factorial_succ (N - m)] at h1
  have hfact_m : m.factorial = m * (m - 1).factorial := by
    conv_lhs => rw [← hm_eq]
    rw [Nat.factorial_succ (m - 1), hm_eq]
  rw [hfact_m] at h2
  calc (N - m + 1) * Nat.choose N (m - 1) * ((m - 1).factorial * (N - m).factorial)
      = Nat.choose N (m - 1) * (m - 1).factorial * ((N - m + 1) * (N - m).factorial) := by ring
    _ = N.factorial := h1
    _ = Nat.choose N m * (m * (m - 1).factorial) * (N - m).factorial := h2.symm
    _ = m * Nat.choose N m * ((m - 1).factorial * (N - m).factorial) := by ring

/-- Two-term adjacent-coefficient recurrence `(k + 1)(k - 2m) c_{k+1} = (m - k)(m - k - ν) c_k`
for `padeCoeff m ν`. -/
theorem padeCoeff_step (m : ℕ) (ν : K) (k : ℕ) :
    ((k : K) + 1) * ((k : K) - 2 * (m : K)) * padeCoeff m ν (k + 1) =
      ((m : K) - (k : K)) * ((m : K) - (k : K) - ν) * padeCoeff m ν k := by
  by_cases hk : k < m
  · have hk1 : k + 1 ≤ m := by omega
    have hkm : k ≤ m := by omega
    unfold padeCoeff genBinom
    simp only [hk1, hkm, ↓reduceIte]
    have hfact : (Nat.factorial (k + 1) : K) = ((k : K) + 1) * (Nat.factorial k : K) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hfk_ne : (Nat.factorial k : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hk1_ne : (k : K) + 1 ≠ 0 := by
      exact_mod_cast Nat.succ_ne_zero k
    set N := 2 * m - (k + 1)
    have hN : 2 * m - k = N + 1 := by omega
    have hmN : m ≤ N := by omega
    have hmk : m - k = N - m + 1 := by omega
    have hchoose_nat : (2 * m - k) * Nat.choose (2 * m - (k + 1)) m =
        (m - k) * Nat.choose (2 * m - k) m := by
      rw [hN, hmk]
      exact choose_succ_left_mul hmN
    have hchoose : ((2 * (m : K) - (k : K)) * (Nat.choose (2 * m - (k + 1)) m : K)) =
        ((m : K) - (k : K)) * (Nat.choose (2 * m - k) m : K) := by
      have hcast : ((2 * m - k : ℕ) : K) = 2 * (m : K) - (k : K) := by
        rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
      have hcast2 : ((m - k : ℕ) : K) = (m : K) - (k : K) := Nat.cast_sub hkm
      rw [← hcast, ← hcast2]
      exact_mod_cast hchoose_nat
    have hpow : (-1 : K) ^ (k + 1) = -((-1 : K) ^ k) := by
      rw [pow_succ]
      ring
    rw [fallingProd, hfact, hpow]
    apply mul_right_cancel₀ (mul_ne_zero hk1_ne hfk_ne)
    calc ((k : K) + 1) * ((k : K) - 2 * (m : K)) *
            (-(-1 : K) ^ k *
              (fallingProd ((m : K) - ν) k * ((m : K) - ν - (k : K)) /
                (((k : K) + 1) * (Nat.factorial k : K))) *
              (Nat.choose N m : K)) *
            (((k : K) + 1) * (Nat.factorial k : K))
        = (-1 : K) ^ k * fallingProd ((m : K) - ν) k * ((m : K) - ν - (k : K)) *
            ((2 * (m : K) - (k : K)) * (Nat.choose N m : K)) * ((k : K) + 1) := by
          field_simp [hfk_ne, hk1_ne]
          ring
      _ = (-1 : K) ^ k * fallingProd ((m : K) - ν) k * ((m : K) - ν - (k : K)) *
            (((m : K) - (k : K)) * (Nat.choose (2 * m - k) m : K)) * ((k : K) + 1) := by
          rw [hchoose]
      _ = ((m : K) - (k : K)) * ((m : K) - (k : K) - ν) *
            ((-1 : K) ^ k * (fallingProd ((m : K) - ν) k / (Nat.factorial k : K)) *
              (Nat.choose (2 * m - k) m : K)) *
            (((k : K) + 1) * (Nat.factorial k : K)) := by
          field_simp [hfk_ne]
          ring
  · by_cases heq : k = m
    · rw [heq]
      unfold padeCoeff
      have hnot : ¬ m + 1 ≤ m := by omega
      simp [hnot]
    · unfold padeCoeff
      have hnot1 : ¬ k + 1 ≤ m := by omega
      have hnot2 : ¬ k ≤ m := by omega
      simp [hnot1, hnot2]

/-- **Exact Gauss Hypergeometric Differential Equation:** `padePoly m ν` is annihilated identically
by `padeHypergeomOp m ν`. -/
theorem padePoly_hypergeom_ode (m : ℕ) (ν : K) :
    padeHypergeomOp m ν (padePoly m ν) = 0 := by
  ext k
  rw [Polynomial.coeff_zero]
  unfold padeHypergeomOp
  have h1 : Polynomial.X * ((1 : K[X]) - Polynomial.X) =
      Polynomial.X - Polynomial.X ^ 2 := by ring
  have h2 : (Polynomial.C (-2 * (m : K)) - Polynomial.C (1 + ν - 2 * (m : K)) * Polynomial.X) *
      (padePoly m ν).derivative =
      Polynomial.C (-2 * (m : K)) * (padePoly m ν).derivative -
        Polynomial.X * (Polynomial.C (1 + ν - 2 * (m : K)) * (padePoly m ν).derivative) := by
    ring
  rw [h1, sub_mul, h2]
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
  have hX : ∀ Q : K[X], (Polynomial.X * Q).coeff k = if k = 0 then 0 else Q.coeff (k - 1) := by
    intro Q
    rcases k with _ | r
    · simp
    · simp [Polynomial.coeff_X_mul]
  have hX2 : ∀ Q : K[X], (Polynomial.X ^ 2 * Q).coeff k =
      if k ≤ 1 then 0 else Q.coeff (k - 2) := by
    intro Q
    rcases k with _ | _ | r
    · simp
    · rw [sq, mul_assoc, Polynomial.coeff_X_mul, Polynomial.coeff_X_mul_zero]
      simp
    · simp [sq, mul_assoc, Polynomial.coeff_X_mul]
  rw [hX, hX2, hX]
  rcases k with _ | _ | r
  · have hle01 : 0 ≤ 1 := by omega
    simp only [hle01, ↓reduceIte, Polynomial.coeff_derivative, zero_add, Nat.cast_zero,
      coeff_padePoly]
    have hstep := padeCoeff_step m ν 0
    simp only [Nat.cast_zero, zero_add, zero_sub, one_mul, sub_zero] at hstep
    linear_combination hstep
  · simp only [one_ne_zero, ↓reduceIte, le_refl, zero_add,
      Polynomial.coeff_derivative, Polynomial.coeff_C_mul, Nat.cast_one, coeff_padePoly]
    have hstep := padeCoeff_step m ν 1
    push_cast at hstep ⊢
    linear_combination hstep
  · have hnot0 : ¬ r + 2 = 0 := by omega
    have hnot1 : ¬ r + 2 ≤ 1 := by omega
    simp only [hnot0, hnot1, ↓reduceIte, Nat.add_sub_cancel, Polynomial.coeff_derivative,
      Polynomial.coeff_C_mul, coeff_padePoly]
    have hstep := padeCoeff_step m ν (r + 2)
    push_cast at hstep ⊢
    linear_combination hstep

/-- The logarithmic Site-Wronskian polynomial
`D_m(X) = (1 - X)(A_m'(X) B_m(X) - A_m(X) B_m'(X)) + ν A_m(X) B_m(X)`
measuring the jet contact order of `A_{m, ν}(X) / B_{m, ν}(X)` with `(1 - X)^ν`. -/
noncomputable def padeSiteWronskian (m : ℕ) (ν : K) : K[X] :=
  ((1 : K[X]) - Polynomial.X) *
      ((padePoly m (-ν)).derivative * padePoly m ν -
        padePoly m (-ν) * (padePoly m ν).derivative) +
    Polynomial.C ν * (padePoly m (-ν) * padePoly m ν)

/-- **One-Line Algebraic Euler Identity:**
`X · D_m'(X) - 2m · D_m(X) = B_m · L_{m,-ν}(A_m) - A_m · L_{m,ν}(B_m) = 0`. -/
theorem padeSiteWronskian_euler (m : ℕ) (ν : K) :
    Polynomial.X * (padeSiteWronskian m ν).derivative =
      Polynomial.C (2 * (m : K)) * padeSiteWronskian m ν := by
  have hA := padePoly_hypergeom_ode m (-ν)
  have hB := padePoly_hypergeom_ode m ν
  have hkey :
      Polynomial.X * (padeSiteWronskian m ν).derivative -
        Polynomial.C (2 * (m : K)) * padeSiteWronskian m ν =
      padePoly m ν * padeHypergeomOp m (-ν) (padePoly m (-ν)) -
        padePoly m (-ν) * padeHypergeomOp m ν (padePoly m ν) := by
    unfold padeSiteWronskian padeHypergeomOp
    simp only [derivative_mul, derivative_one, derivative_X, derivative_C,
      zero_sub, zero_mul, map_add, map_sub, map_mul, map_neg, map_one, map_ofNat]
    ring
  rw [hA, hB, mul_zero, mul_zero, sub_zero] at hkey
  exact sub_eq_zero.mp hkey

/-- **Pure-Monomial Multiplicity-`2m` Site-Wronskian Theorem:**
`padeSiteWronskian m ν` is a pure degree-`2m` monomial `d_m · X^{2m}`, where
`d_m = (-1)^m binom(m + ν, m) binom(m - ν, m) * ν` (non-zero whenever `ν ∉ {-m, ..., m}`). -/
theorem padeSiteWronskian_eq_monomial (m : ℕ) (ν : K) :
    padeSiteWronskian m ν =
      Polynomial.monomial (2 * m) ((padeSiteWronskian m ν).coeff (2 * m)) ∧
    (padeSiteWronskian m ν).coeff (2 * m) =
      ν * padeCoeff m (-ν) m * padeCoeff m ν m := by
  constructor
  · ext k
    rw [Polynomial.coeff_monomial]
    by_cases hk : 2 * m = k
    · simp [hk]
    · simp only [Finsupp.single_eq_of_ne (Ne.symm hk)]
      have heuler := congrArg (fun P : K[X] ↦ P.coeff k) (padeSiteWronskian_euler m ν)
      have hX_deriv : (Polynomial.X * (padeSiteWronskian m ν).derivative).coeff k =
          (k : K) * (padeSiteWronskian m ν).coeff k := by
        rcases k with _ | r
        · simp
        · rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
          push_cast
          ring
      rw [hX_deriv, Polynomial.coeff_C_mul] at heuler
      have hdiff : ((k : K) - 2 * (m : K)) * (padeSiteWronskian m ν).coeff k = 0 := by
        linear_combination heuler
      have hne : (k : K) - 2 * (m : K) ≠ 0 := by
        intro h0
        have heq : (k : K) = ((2 * m : ℕ) : K) := by
          rw [Nat.cast_mul, Nat.cast_ofNat]
          exact sub_eq_zero.mp h0
        exact hk (Nat.cast_injective heq).symm
      exact (mul_eq_zero.mp hdiff).resolve_left hne
  · have hdeg_le : ∀ (ν' : K) (j : ℕ), m < j → (padePoly m ν').coeff j = 0 := by
      intro ν' j hj
      rw [coeff_padePoly]
      unfold padeCoeff
      have hnot : ¬ j ≤ m := by omega
      simp [hnot]
    have hprod_top : ∀ P Q : K[X],
        (∀ j, m < j → P.coeff j = 0) → (∀ j, m < j → Q.coeff j = 0) →
        (P * Q).coeff (2 * m) = P.coeff m * Q.coeff m := by
      intro P Q hP hQ
      rw [Polynomial.coeff_mul]
      refine Finset.sum_eq_single (m, m) ?_ ?_
      · rintro ⟨i, j⟩ hij hne
        have hsum : i + j = 2 * m := Finset.mem_antidiagonal.mp hij
        by_cases hi : m < i
        · rw [hP i hi, zero_mul]
        · have hj : m < j := by
            by_contra hnot
            apply hne
            exact Prod.ext (by omega) (by omega)
          rw [hQ j hj, mul_zero]
      · intro hnot
        exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hnot
    have hW_top :
        ((padePoly m (-ν)).derivative * padePoly m ν -
          padePoly m (-ν) * (padePoly m ν).derivative).coeff (2 * m) = 0 := by
      rw [Polynomial.coeff_sub]
      have hd1 : ∀ (ν' : K) (j : ℕ), m < j → (padePoly m ν').derivative.coeff j = 0 := by
        intro ν' j hj
        rw [Polynomial.coeff_derivative, hdeg_le ν' (j + 1) (by omega), zero_mul]
      rw [hprod_top _ _ (hd1 (-ν)) (hdeg_le ν), hprod_top _ _ (hdeg_le (-ν)) (hd1 ν)]
      simp only [Polynomial.coeff_derivative, hdeg_le (-ν) (m + 1) (by omega),
        hdeg_le ν (m + 1) (by omega), zero_mul, mul_zero, sub_self]
    have hW_sub :
        (Polynomial.X * ((padePoly m (-ν)).derivative * padePoly m ν -
          padePoly m (-ν) * (padePoly m ν).derivative)).coeff (2 * m) = 0 := by
      rcases m with _ | m'
      · simp
      · have hpos : 2 * (m' + 1) = (2 * m' + 1) + 1 := by omega
        rw [hpos, Polynomial.coeff_X_mul, Polynomial.coeff_sub]
        have h1 : ((padePoly (m' + 1) (-ν)).derivative * padePoly (m' + 1) ν).coeff
            (2 * m' + 1) =
            ((m' + 1 : ℕ) : K) * (padePoly (m' + 1) (-ν)).coeff (m' + 1) *
              (padePoly (m' + 1) ν).coeff (m' + 1) := by
          rw [Polynomial.coeff_mul]
          have hsum_eq : ∑ x ∈ Finset.antidiagonal (2 * m' + 1),
              (padePoly (m' + 1) (-ν)).derivative.coeff x.1 *
                (padePoly (m' + 1) ν).coeff x.2 =
              (padePoly (m' + 1) (-ν)).derivative.coeff m' *
                (padePoly (m' + 1) ν).coeff (m' + 1) := by
            refine Finset.sum_eq_single (m', m' + 1) ?_ ?_
            · rintro ⟨i, j⟩ hij hne
              have hsum : i + j = 2 * m' + 1 := Finset.mem_antidiagonal.mp hij
              by_cases hi : m' < i
              · rw [Polynomial.coeff_derivative, hdeg_le (-ν) (i + 1) (by omega),
                  zero_mul, zero_mul]
              · have hj : m' + 1 < j := by
                  by_contra hnot
                  apply hne
                  exact Prod.ext (by omega) (by omega)
                rw [hdeg_le ν j hj, mul_zero]
            · intro hnot
              exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hnot
          rw [hsum_eq, Polynomial.coeff_derivative]
          push_cast
          ring
        have h2 : (padePoly (m' + 1) (-ν) * (padePoly (m' + 1) ν).derivative).coeff
            (2 * m' + 1) =
            (padePoly (m' + 1) (-ν)).coeff (m' + 1) *
              (((m' + 1 : ℕ) : K) * (padePoly (m' + 1) ν).coeff (m' + 1)) := by
          rw [Polynomial.coeff_mul]
          have hsum_eq : ∑ x ∈ Finset.antidiagonal (2 * m' + 1),
              (padePoly (m' + 1) (-ν)).coeff x.1 *
                (padePoly (m' + 1) ν).derivative.coeff x.2 =
              (padePoly (m' + 1) (-ν)).coeff (m' + 1) *
                (padePoly (m' + 1) ν).derivative.coeff m' := by
            refine Finset.sum_eq_single (m' + 1, m') ?_ ?_
            · rintro ⟨i, j⟩ hij hne
              have hsum : i + j = 2 * m' + 1 := Finset.mem_antidiagonal.mp hij
              by_cases hj : m' < j
              · rw [Polynomial.coeff_derivative, hdeg_le ν (j + 1) (by omega),
                  zero_mul, mul_zero]
              · have hi : m' + 1 < i := by
                  by_contra hnot
                  apply hne
                  exact Prod.ext (by omega) (by omega)
                rw [hdeg_le (-ν) i hi, zero_mul]
            · intro hnot
              exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hnot
          rw [hsum_eq, Polynomial.coeff_derivative]
          push_cast
          ring
        rw [h1, h2]
        ring
    unfold padeSiteWronskian
    rw [sub_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_sub, hW_top, hW_sub, sub_zero,
      zero_add, Polynomial.coeff_C_mul, hprod_top _ _ (hdeg_le (-ν)) (hdeg_le ν),
      coeff_padePoly, coeff_padePoly]
    ring

/-- **3-Term Contiguous Hypergeometric Recurrence:**
For every `m ≥ 1`,
`m(m + 1) B_{m+1, ν}(X) = m(2m + 1)(2 - X) B_{m, ν}(X) - (m^2 - ν^2) X^2 B_{m-1, ν}(X)`. -/
theorem padePoly_contiguous_recurrence {m : ℕ} (hm : 1 ≤ m) (ν : K) :
    Polynomial.C ((m : K) * ((m : K) + 1)) * padePoly (m + 1) ν =
      Polynomial.C ((m : K) * (2 * (m : K) + 1)) *
        (Polynomial.C (2 : K) - Polynomial.X) * padePoly m ν -
      Polynomial.C ((m : K) ^ 2 - ν ^ 2) * Polynomial.X ^ 2 * padePoly (m - 1) ν := by
  ext k
  have hrew1 : Polynomial.C ((m : K) * (2 * (m : K) + 1)) *
      (Polynomial.C (2 : K) - Polynomial.X) * padePoly m ν =
      Polynomial.C (2 * ((m : K) * (2 * (m : K) + 1))) * padePoly m ν -
        Polynomial.X * (Polynomial.C ((m : K) * (2 * (m : K) + 1)) * padePoly m ν) := by
    have hc2 : Polynomial.C (2 * ((m : K) * (2 * (m : K) + 1))) =
        Polynomial.C ((m : K) * (2 * (m : K) + 1)) * Polynomial.C (2 : K) := by
      rw [← map_mul]
      congr 1
      ring
    rw [hc2]
    ring
  have hrew2 : Polynomial.C ((m : K) ^ 2 - ν ^ 2) * Polynomial.X ^ 2 * padePoly (m - 1) ν =
      Polynomial.X ^ 2 * (Polynomial.C ((m : K) ^ 2 - ν ^ 2) * padePoly (m - 1) ν) := by ring
  rw [hrew1, hrew2]
  simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
  rcases k with _ | _ | r
  · -- Case `k = 0`:
    simp only [sq, mul_assoc, Polynomial.coeff_X_mul_zero, sub_zero, coeff_padePoly]
    unfold padeCoeff genBinom fallingProd
    simp only [Nat.zero_le, ↓reduceIte, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      one_mul, Nat.sub_zero]
    have hc1 : (m + 1) * Nat.choose (2 * (m + 1)) (m + 1) =
        2 * (2 * m + 1) * Nat.choose (2 * m) m := by
      have hstep1 := choose_succ_left_mul (N := 2 * m + 1) (m := m + 1) (by omega)
      have hstep2 := choose_pred_right_mul (N := 2 * m + 1) (m := m + 1) (by omega) (by omega)
      have hstep3 := choose_succ_left_mul (N := 2 * m) (m := m) (by omega)
      have hsub1 : 2 * m + 1 - (m + 1) + 1 = m + 1 := by omega
      have hsub2 : 2 * m - m + 1 = m + 1 := by omega
      have h2m2 : 2 * (m + 1) = 2 * m + 2 := by omega
      rw [hsub1, Nat.add_sub_cancel] at hstep2
      rw [hsub1] at hstep1
      rw [hsub2] at hstep3
      rw [h2m2]
      apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos m)
      calc (m + 1) * ((m + 1) * Nat.choose (2 * m + 2) (m + 1))
          = (m + 1) * ((2 * m + 2) * Nat.choose (2 * m + 1) (m + 1)) := by rw [← hstep1]
        _ = (2 * m + 2) * ((m + 1) * Nat.choose (2 * m + 1) (m + 1)) := by ring
        _ = (2 * m + 2) * ((m + 1) * Nat.choose (2 * m + 1) m) := by rw [← hstep2]
        _ = 2 * (m + 1) * ((2 * m + 1) * Nat.choose (2 * m) m) := by rw [← hstep3]; ring
        _ = (m + 1) * (2 * (2 * m + 1) * Nat.choose (2 * m) m) := by ring
    have hc1_K : ((m : K) + 1) * (Nat.choose (2 * (m + 1)) (m + 1) : K) =
        2 * (2 * (m : K) + 1) * (Nat.choose (2 * m) m : K) := by
      exact_mod_cast hc1
    linear_combination (m : K) * hc1_K
  · -- Case `k = 1`:
    have hX2_one : (Polynomial.X ^ 2 *
        (Polynomial.C ((m : K) ^ 2 - ν ^ 2) * padePoly (m - 1) ν)).coeff 1 = 0 := by
      rw [sq, mul_assoc, Polynomial.coeff_X_mul, Polynomial.coeff_X_mul_zero]
    rw [hX2_one, sub_zero, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
    simp only [coeff_padePoly]
    have hpc0 : ∀ (n : ℕ), padeCoeff n ν 0 = (Nat.choose (2 * n) n : K) := by
      intro n
      unfold padeCoeff genBinom fallingProd
      simp
    have hpc1 : ∀ {n : ℕ}, 1 ≤ n →
        padeCoeff n ν 1 = -(((n : K) - ν) * (Nat.choose (2 * n - 1) n : K)) := by
      intro n hn
      unfold padeCoeff genBinom
      have hf1_val : fallingProd ((n : K) - ν) 1 = (n : K) - ν := by
        simp [fallingProd]
      rw [hf1_val]
      simp only [hn, ↓reduceIte, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
      ring
    rw [hpc1 (by omega : 1 ≤ m + 1), hpc1 hm, hpc0 m]
    have hc_a : (m + 1) * Nat.choose (2 * (m + 1) - 1) (m + 1) =
        (2 * m + 1) * Nat.choose (2 * m) m := by
      have hsub : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      rw [hsub]
      have h1 := choose_pred_right_mul (N := 2 * m + 1) (m := m + 1) (by omega) (by omega)
      have h2 := choose_succ_left_mul (N := 2 * m) (m := m) (by omega)
      have hs1 : 2 * m + 1 - (m + 1) + 1 = m + 1 := by omega
      have hs2 : 2 * m - m + 1 = m + 1 := by omega
      rw [hs1] at h1
      rw [hs2] at h2
      simpa using h1.symm.trans h2.symm
    have hc_half : 2 * Nat.choose (2 * m - 1) m = Nat.choose (2 * m) m := by
      have h2 := choose_succ_left_mul (N := 2 * m - 1) (m := m) (by omega)
      have hs1 : 2 * m - 1 + 1 = 2 * m := by omega
      have hs2 : 2 * m - 1 - m + 1 = m := by omega
      rw [hs1, hs2] at h2
      apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (by omega : m ≠ 0))
      calc m * (2 * Nat.choose (2 * m - 1) m)
          = (2 * m) * Nat.choose (2 * m - 1) m := by ring
        _ = m * Nat.choose (2 * m) m := h2
    have hc_a_K : ((m : K) + 1) * (Nat.choose (2 * (m + 1) - 1) (m + 1) : K) =
        (2 * (m : K) + 1) * (Nat.choose (2 * m) m : K) := by
      exact_mod_cast hc_a
    have hc_half_K : 2 * (Nat.choose (2 * m - 1) m : K) = (Nat.choose (2 * m) m : K) := by
      exact_mod_cast hc_half
    have hm1_cast : ((m + 1 : ℕ) : K) = (m : K) + 1 := by push_cast; rfl
    rw [hm1_cast]
    linear_combination
      -(m : K) * ((m : K) + 1 - ν) * hc_a_K +
        (m : K) * (2 * (m : K) + 1) * ((m : K) - ν) * hc_half_K
  · -- Case `k = r + 2`:
    have hX2_r : (Polynomial.X ^ 2 *
        (Polynomial.C ((m : K) ^ 2 - ν ^ 2) * padePoly (m - 1) ν)).coeff (r + 2) =
        ((m : K) ^ 2 - ν ^ 2) * padeCoeff (m - 1) ν r := by
      rw [sq, mul_assoc, Polynomial.coeff_X_mul, Polynomial.coeff_X_mul,
        Polynomial.coeff_C_mul, coeff_padePoly]
    have hX1_r : (Polynomial.X *
        (Polynomial.C ((m : K) * (2 * (m : K) + 1)) * padePoly m ν)).coeff (r + 2) =
        (m : K) * (2 * (m : K) + 1) * padeCoeff m ν (r + 1) := by
      rw [Polynomial.coeff_X_mul, Polynomial.coeff_C_mul, coeff_padePoly]
    rw [hX1_r, hX2_r, coeff_padePoly, coeff_padePoly]
    by_cases hr_gt : m < r + 1
    · -- `r + 2 > m + 1`, so all four `padeCoeff` vanish!
      unfold padeCoeff
      have hnot1 : ¬ r + 2 ≤ m + 1 := by omega
      have hnot2 : ¬ r + 2 ≤ m := by omega
      have hnot3 : ¬ r + 1 ≤ m := by omega
      have hnot4 : ¬ r ≤ m - 1 := by omega
      simp [hnot1, hnot2, hnot3, hnot4]
    · by_cases hr_eq : r + 1 = m
      · -- Boundary case `k = r + 2 = m + 1`: `padeCoeff m ν (m + 1) = 0`, while the other three
        -- all have `choose (m + 1) (m + 1) = choose m m = choose (m - 1) (m - 1) = 1`!
        have hm_eq : m = r + 1 := hr_eq.symm
        unfold padeCoeff genBinom
        have hle1 : r + 2 ≤ m + 1 := by omega
        have hnot2 : ¬ r + 2 ≤ m := by omega
        have hle3 : r + 1 ≤ m := by omega
        have hle4 : r ≤ m - 1 := by omega
        simp only [hle1, hnot2, hle3, hle4, ↓reduceIte, mul_zero, zero_sub]
        have hch1 : 2 * (m + 1) - (r + 2) = m + 1 := by omega
        have hch3 : 2 * m - (r + 1) = m := by omega
        have hch4 : 2 * (m - 1) - r = m - 1 := by omega
        rw [hch1, hch3, hch4, Nat.choose_self, Nat.choose_self, Nat.choose_self]
        simp only [Nat.cast_one, mul_one]
        have hf1 : fallingProd (((m + 1 : ℕ) : K) - ν) (r + 2) =
            ((m : K) + 1 - ν) * ((m : K) - ν) * fallingProd (((m - 1 : ℕ) : K) - ν) r := by
          have hs1 : ((m + 1 : ℕ) : K) - ν - 1 = (m : K) - ν := by push_cast; ring
          have hs2 : (m : K) - ν - 1 = ((m - 1 : ℕ) : K) - ν := by
            rw [Nat.cast_sub hm]; push_cast; ring
          rw [fallingProd_shift, hs1, fallingProd_shift, hs2, ← mul_assoc]
          push_cast
          ring
        have hf3 : fallingProd ((m : K) - ν) (r + 1) =
            ((m : K) - ν) * fallingProd (((m - 1 : ℕ) : K) - ν) r := by
          have hs2 : (m : K) - ν - 1 = ((m - 1 : ℕ) : K) - ν := by
            rw [Nat.cast_sub hm]; push_cast; ring
          rw [fallingProd_shift, hs2]
        have hfact2 : (Nat.factorial (r + 2) : K) =
            ((r : K) + 2) * ((r : K) + 1) * (Nat.factorial r : K) := by
          rw [Nat.factorial_succ, Nat.factorial_succ]
          push_cast
          ring
        have hfact1 : (Nat.factorial (r + 1) : K) = ((r : K) + 1) * (Nat.factorial r : K) := by
          rw [Nat.factorial_succ]
          push_cast
          ring
        have hfr_ne : (Nat.factorial r : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
        have hr1_ne : (r : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
        have hr2_ne : (r : K) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (r + 1)
        have hpow2 : (-1 : K) ^ (r + 2) = (-1 : K) ^ r := by rw [pow_succ, pow_succ]; ring
        have hpow1 : (-1 : K) ^ (r + 1) = -((-1 : K) ^ r) := by rw [pow_succ]; ring
        have hm_K : (m : K) = (r : K) + 1 := by exact_mod_cast hm_eq
        rw [hf1, hf3, hfact2, hfact1, hpow2, hpow1]
        field_simp [hfr_ne, hr1_ne, hr2_ne]
        rw [hm_K]
        ring
      · -- Generic interior case `k = r + 2 ≤ m`:
        have hkm : r + 2 ≤ m := by omega
        have hle1 : r + 2 ≤ m + 1 := by omega
        have hle3 : r + 1 ≤ m := by omega
        have hle4 : r ≤ m - 1 := by omega
        unfold padeCoeff genBinom
        simp only [hle1, hkm, hle3, hle4, ↓reduceIte]
        set N := 2 * m - (r + 2)
        have hmN : m ≤ N := by omega
        have hN_sub : N - m + 1 = m - (r + 1) := by omega
        have hN_pos : (N : K) - (m : K) + 1 ≠ 0 := by
          have : 0 < N - m + 1 := by omega
          have hcast : ((N - m + 1 : ℕ) : K) = (N : K) - (m : K) + 1 := by
            rw [Nat.cast_add, Nat.cast_sub hmN, Nat.cast_one]
          rw [← hcast]
          exact Nat.cast_ne_zero.mpr (by omega)
        -- All three binomial coefficients expressed in terms of `choose N m`:
        have hb1_nat : (m + 1) * (N - m + 1) * Nat.choose (2 * (m + 1) - (r + 2)) (m + 1) =
            (N + 2) * (N + 1) * Nat.choose N m := by
          have hs : 2 * (m + 1) - (r + 2) = N + 2 := by omega
          rw [hs]
          have hstepA := choose_succ_left_mul (N := N + 1) (m := m + 1) (by omega)
          have hsA : N + 1 - (m + 1) + 1 = N - m + 1 := by omega
          rw [hsA] at hstepA
          have hstepB := choose_pred_right_mul (N := N + 1) (m := m + 1) (by omega) (by omega)
          rw [hsA, Nat.add_sub_cancel] at hstepB
          have hstepC := choose_succ_left_mul (N := N) (m := m) hmN
          apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < N - m + 1)
          calc (N - m + 1) * ((m + 1) * (N - m + 1) * Nat.choose (N + 2) (m + 1))
              = (N - m + 1) * (m + 1) * ((N - m + 1) * Nat.choose (N + 2) (m + 1)) := by ring
            _ = (N - m + 1) * (m + 1) * ((N + 2) * Nat.choose (N + 1) (m + 1)) := by rw [← hstepA]
            _ = (N + 2) * (N - m + 1) * ((m + 1) * Nat.choose (N + 1) (m + 1)) := by ring
            _ = (N + 2) * (N - m + 1) * ((N - m + 1) * Nat.choose (N + 1) m) := by rw [← hstepB]
            _ = (N + 2) * (N - m + 1) * ((N + 1) * Nat.choose N m) := by rw [← hstepC]
            _ = (N - m + 1) * ((N + 2) * (N + 1) * Nat.choose N m) := by ring
        have hb3_nat : (N - m + 1) * Nat.choose (2 * m - (r + 1)) m =
            (N + 1) * Nat.choose N m := by
          have hs : 2 * m - (r + 1) = N + 1 := by omega
          rw [hs]
          exact (choose_succ_left_mul hmN).symm
        have hb4_nat : (N - m + 1) * Nat.choose (2 * (m - 1) - r) (m - 1) =
            m * Nat.choose N m := by
          have hs : 2 * (m - 1) - r = N := by omega
          rw [hs]
          exact choose_pred_right_mul hm hmN
        have hNm1_cast : ((N - m + 1 : ℕ) : K) = (N : K) - (m : K) + 1 := by
          rw [Nat.cast_add, Nat.cast_sub hmN, Nat.cast_one]
        have hb1 : ((m : K) + 1) * ((N : K) - (m : K) + 1) *
            (Nat.choose (2 * (m + 1) - (r + 2)) (m + 1) : K) =
            ((N : K) + 2) * ((N : K) + 1) * (Nat.choose N m : K) := by
          rw [← hNm1_cast]
          exact_mod_cast hb1_nat
        have hb3 : ((N : K) - (m : K) + 1) * (Nat.choose (2 * m - (r + 1)) m : K) =
            ((N : K) + 1) * (Nat.choose N m : K) := by
          rw [← hNm1_cast]
          exact_mod_cast hb3_nat
        have hb4 : ((N : K) - (m : K) + 1) * (Nat.choose (2 * (m - 1) - r) (m - 1) : K) =
            (m : K) * (Nat.choose N m : K) := by
          rw [← hNm1_cast]
          exact_mod_cast hb4_nat
        have hf1 : fallingProd (((m + 1 : ℕ) : K) - ν) (r + 2) =
            ((m : K) + 1 - ν) * ((m : K) - ν) * fallingProd (((m - 1 : ℕ) : K) - ν) r := by
          have hs1 : ((m + 1 : ℕ) : K) - ν - 1 = (m : K) - ν := by push_cast; ring
          have hs2 : (m : K) - ν - 1 = ((m - 1 : ℕ) : K) - ν := by
            rw [Nat.cast_sub hm]; push_cast; ring
          rw [fallingProd_shift, hs1, fallingProd_shift, hs2, ← mul_assoc]
          push_cast
          ring
        have hf2 : fallingProd ((m : K) - ν) (r + 2) =
            ((m : K) - ν) * ((m : K) - 1 - ν - (r : K)) *
              fallingProd (((m - 1 : ℕ) : K) - ν) r := by
          have hs2 : (m : K) - ν - 1 = ((m - 1 : ℕ) : K) - ν := by
            rw [Nat.cast_sub hm]; push_cast; ring
          rw [fallingProd_shift, hs2, fallingProd]
          rw [Nat.cast_sub hm]
          push_cast
          ring
        have hf3 : fallingProd ((m : K) - ν) (r + 1) =
            ((m : K) - ν) * fallingProd (((m - 1 : ℕ) : K) - ν) r := by
          have hs2 : (m : K) - ν - 1 = ((m - 1 : ℕ) : K) - ν := by
            rw [Nat.cast_sub hm]; push_cast; ring
          rw [fallingProd_shift, hs2]
        have hfact2 : (Nat.factorial (r + 2) : K) =
            ((r : K) + 2) * ((r : K) + 1) * (Nat.factorial r : K) := by
          rw [Nat.factorial_succ, Nat.factorial_succ]
          push_cast
          ring
        have hfact1 : (Nat.factorial (r + 1) : K) = ((r : K) + 1) * (Nat.factorial r : K) := by
          rw [Nat.factorial_succ]
          push_cast
          ring
        have hfr_ne : (Nat.factorial r : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
        have hr1_ne : (r : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
        have hr2_ne : (r : K) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (r + 1)
        have hpow2 : (-1 : K) ^ (r + 2) = (-1 : K) ^ r := by rw [pow_succ, pow_succ]; ring
        have hpow1 : (-1 : K) ^ (r + 1) = -((-1 : K) ^ r) := by rw [pow_succ]; ring
        have hN_K : (N : K) = 2 * (m : K) - ((r : K) + 2) := by
          have : N = 2 * m - (r + 2) := rfl
          rw [this, Nat.cast_sub (by omega)]
          push_cast
          ring
        have h2m_r2 : (Nat.choose (2 * m - (r + 2)) m : K) = (Nat.choose N m : K) := rfl
        set F := fallingProd (((m - 1 : ℕ) : K) - ν) r
        have hsub_id :
            (-1 : K) ^ r * F * (m : K) * ((m : K) + 1 - ν) * ((m : K) - ν) *
                (((N : K) + 2) * ((N : K) + 1) * (Nat.choose N m : K)) =
            2 * (m : K) * (2 * (m : K) + 1) * ((N : K) - (m : K) + 1) *
                (-1 : K) ^ r * F * ((m : K) - ν) * ((m : K) - 1 - ν - (r : K)) *
                  (Nat.choose N m : K) +
              (-1 : K) ^ r * F * (m : K) * (2 * (m : K) + 1) * ((m : K) - ν) * ((r : K) + 2) *
                (((N : K) + 1) * (Nat.choose N m : K)) -
              (-1 : K) ^ r * F * ((m : K) ^ 2 - ν ^ 2) * ((r : K) + 2) * ((r : K) + 1) *
                ((m : K) * (Nat.choose N m : K)) := by
          rw [hN_K]
          ring
        have hcomb :
            ((N : K) - (m : K) + 1) *
              ((m : K) * ((m : K) + 1) *
                ((-1 : K) ^ r * (((m : K) + 1 - ν) * ((m : K) - ν) * F) *
                  (Nat.choose (2 * (m + 1) - (r + 2)) (m + 1) : K))) =
            ((N : K) - (m : K) + 1) *
              (2 * ((m : K) * (2 * (m : K) + 1)) *
                ((-1 : K) ^ r * (((m : K) - ν) * ((m : K) - 1 - ν - (r : K)) * F) *
                  (Nat.choose N m : K)) +
              (m : K) * (2 * (m : K) + 1) *
                ((-1 : K) ^ r * (((m : K) - ν) * F) * (Nat.choose (2 * m - (r + 1)) m : K)) *
                ((r : K) + 2) -
              ((m : K) ^ 2 - ν ^ 2) *
                ((-1 : K) ^ r * F * (Nat.choose (2 * (m - 1) - r) (m - 1) : K)) *
                (((r : K) + 2) * ((r : K) + 1))) := by
          linear_combination
            hsub_id +
              (-1 : K) ^ r * F * (m : K) * ((m : K) + 1 - ν) * ((m : K) - ν) * hb1 -
              (-1 : K) ^ r * F * (m : K) * (2 * (m : K) + 1) * ((m : K) - ν) *
                ((r : K) + 2) * hb3 +
              (-1 : K) ^ r * F * ((m : K) ^ 2 - ν ^ 2) * ((r : K) + 2) * ((r : K) + 1) * hb4
        have hcomb' := mul_left_cancel₀ hN_pos hcomb
        rw [hf1, hf2, hf3, hfact2, hfact1, hpow2, hpow1, h2m_r2]
        have hdenom_ne : (((r : K) + 2) * ((r : K) + 1) * (Nat.factorial r : K)) ≠ 0 :=
          mul_ne_zero (mul_ne_zero hr2_ne hr1_ne) hfr_ne
        apply mul_right_cancel₀ hdenom_ne
        calc (m : K) * ((m : K) + 1) *
              ((-1 : K) ^ r *
                (((m : K) + 1 - ν) * ((m : K) - ν) * F /
                  (((r : K) + 2) * ((r : K) + 1) * (Nat.factorial r : K))) *
                (Nat.choose (2 * (m + 1) - (r + 2)) (m + 1) : K)) *
              (((r : K) + 2) * ((r : K) + 1) * (Nat.factorial r : K))
            = (m : K) * ((m : K) + 1) *
                ((-1 : K) ^ r * (((m : K) + 1 - ν) * ((m : K) - ν) * F) *
                  (Nat.choose (2 * (m + 1) - (r + 2)) (m + 1) : K)) := by
              field_simp [hfr_ne, hr1_ne, hr2_ne]
          _ = 2 * ((m : K) * (2 * (m : K) + 1)) *
                ((-1 : K) ^ r * (((m : K) - ν) * ((m : K) - 1 - ν - (r : K)) * F) *
                  (Nat.choose N m : K)) +
              (m : K) * (2 * (m : K) + 1) *
                ((-1 : K) ^ r * (((m : K) - ν) * F) * (Nat.choose (2 * m - (r + 1)) m : K)) *
                ((r : K) + 2) -
              ((m : K) ^ 2 - ν ^ 2) *
                ((-1 : K) ^ r * F * (Nat.choose (2 * (m - 1) - r) (m - 1) : K)) *
                (((r : K) + 2) * ((r : K) + 1)) := hcomb'
          _ = (2 * ((m : K) * (2 * (m : K) + 1)) *
                ((-1 : K) ^ r *
                  (((m : K) - ν) * ((m : K) - 1 - ν - (r : K)) * F /
                    (((r : K) + 2) * ((r : K) + 1) * (Nat.factorial r : K))) *
                  (Nat.choose N m : K)) -
              (m : K) * (2 * (m : K) + 1) *
                (-(-1 : K) ^ r * (((m : K) - ν) * F / (((r : K) + 1) * (Nat.factorial r : K))) *
                  (Nat.choose (2 * m - (r + 1)) m : K)) -
              ((m : K) ^ 2 - ν ^ 2) *
                ((-1 : K) ^ r * (F / (Nat.factorial r : K)) *
                  (Nat.choose (2 * (m - 1) - r) (m - 1) : K))) *
              (((r : K) + 2) * ((r : K) + 1) * (Nat.factorial r : K)) := by
              field_simp [hfr_ne, hr1_ne, hr2_ne]
              ring

/-- Contiguous Wronskian polynomial `W_m(X) = A_{m+1, ν}(X) B_{m, ν}(X) - A_{m, ν}(X) B_{m+1, ν}(X)`
between consecutive Padé–Stepanov approximants. -/
noncomputable def padeContiguousWronskian (m : ℕ) (ν : K) : K[X] :=
  padePoly (m + 1) (-ν) * padePoly m ν - padePoly m (-ν) * padePoly (m + 1) ν

/-- Step identity `m(m + 1) W_m(X) = (m^2 - ν^2) X^2 W_{m-1}(X)` for `m ≥ 1`. -/
theorem padeContiguousWronskian_step {m : ℕ} (hm : 1 ≤ m) (ν : K) :
    Polynomial.C ((m : K) * ((m : K) + 1)) * padeContiguousWronskian m ν =
      Polynomial.C ((m : K) ^ 2 - ν ^ 2) * Polynomial.X ^ 2 *
        padeContiguousWronskian (m - 1) ν := by
  have hA := padePoly_contiguous_recurrence hm (-ν)
  have hB := padePoly_contiguous_recurrence hm ν
  have hsq : (-ν) ^ 2 = ν ^ 2 := neg_sq ν
  rw [hsq] at hA
  have hm_sub : (m - 1) + 1 = m := by omega
  have hW_prev : padeContiguousWronskian (m - 1) ν =
      padePoly m (-ν) * padePoly (m - 1) ν - padePoly (m - 1) (-ν) * padePoly m ν := by
    unfold padeContiguousWronskian
    rw [hm_sub]
  have h1 : Polynomial.C ((m : K) * ((m : K) + 1)) * padeContiguousWronskian m ν =
      (Polynomial.C ((m : K) * ((m : K) + 1)) * padePoly (m + 1) (-ν)) * padePoly m ν -
        padePoly m (-ν) * (Polynomial.C ((m : K) * ((m : K) + 1)) * padePoly (m + 1) ν) := by
    unfold padeContiguousWronskian
    ring
  rw [h1, hA, hB, hW_prev]
  ring

/-- **Pure-Monomial Multiplicity-`(2m+1)` Contiguous Wronskian Theorem:**
For every `m : ℕ`, `A_{m+1, ν}(X) B_{m, ν}(X) - A_{m, ν}(X) B_{m+1, ν}(X)` is a pure degree-`(2m+1)`
monomial `c_m · X^{2m+1}`, with `W_0(X) = -2ν X` and
`m(m + 1) c_m = (m^2 - ν^2) c_{m-1}` for `m ≥ 1`. -/
theorem padeContiguousWronskian_eq_monomial (m : ℕ) (ν : K) :
    padeContiguousWronskian m ν =
      Polynomial.monomial (2 * m + 1) ((padeContiguousWronskian m ν).coeff (2 * m + 1)) ∧
    padeContiguousWronskian 0 ν = Polynomial.monomial 1 (-2 * ν) := by
  have hbase : padeContiguousWronskian 0 ν = Polynomial.monomial 1 (-2 * ν) := by
    have hp0 : ∀ μ : K, padePoly 0 μ = 1 := by
      intro μ
      unfold padePoly padeCoeff genBinom fallingProd
      rw [Finset.sum_range_one]
      simp [Polynomial.monomial_zero_left]
    have hp1 : ∀ μ : K, padePoly 1 μ = Polynomial.C (2 : K) + Polynomial.monomial 1 (μ - 1) := by
      intro μ
      unfold padePoly
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      have hc0 : padeCoeff 1 μ 0 = 2 := by
        unfold padeCoeff genBinom fallingProd
        norm_num
      have hc1 : padeCoeff 1 μ 1 = μ - 1 := by
        unfold padeCoeff genBinom
        have hf : fallingProd ((1 : K) - μ) 1 = 1 - μ := by
          simp [fallingProd]
        simp only [le_refl, ↓reduceIte, pow_one, Nat.cast_one, hf, Nat.factorial_one, div_one,
          Nat.choose_self, mul_one]
        ring
      rw [hc0, hc1, Polynomial.monomial_zero_left]
    unfold padeContiguousWronskian
    rw [hp0 (-ν), hp0 ν, hp1 (-ν), hp1 ν]
    ext k
    rcases k with _ | _ | r
    · simp [Polynomial.coeff_monomial]
    · simp [Polynomial.coeff_monomial]
      ring
    · simp [Polynomial.coeff_monomial]
  refine ⟨?_, hbase⟩
  induction m with
  | zero =>
    rw [hbase]
    simp [Polynomial.coeff_monomial]
  | succ m' ih =>
    have hstep := padeContiguousWronskian_step (m := m' + 1) (by omega) ν
    simp only [Nat.add_sub_cancel] at hstep
    have hm_ne : ((m' + 1 : ℕ) : K) * (((m' + 1 : ℕ) : K) + 1) ≠ 0 := by
      have h1 : ((m' + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m')
      have h2 : ((m' + 1 : ℕ) : K) + 1 ≠ 0 := by
        exact_mod_cast Nat.succ_ne_zero (m' + 1)
      exact mul_ne_zero h1 h2
    ext k
    rw [Polynomial.coeff_monomial]
    by_cases hk : 2 * (m' + 1) + 1 = k
    · simp [hk]
    · simp only [Finsupp.single_eq_of_ne (Ne.symm hk)]
      have hc := congrArg (fun P : K[X] ↦ P.coeff k) hstep
      rw [Polynomial.coeff_C_mul] at hc
      have hrhs_zero :
          (Polynomial.C (((m' + 1 : ℕ) : K) ^ 2 - ν ^ 2) * Polynomial.X ^ 2 *
            padeContiguousWronskian m' ν).coeff k = 0 := by
        rw [ih]
        have hmon : Polynomial.X ^ 2 *
            Polynomial.monomial (2 * m' + 1) ((padeContiguousWronskian m' ν).coeff (2 * m' + 1)) =
            Polynomial.monomial (2 * (m' + 1) + 1)
              ((padeContiguousWronskian m' ν).coeff (2 * m' + 1)) := by
          ext j
          rcases j with _ | _ | s
          · simp [sq, mul_assoc, Polynomial.coeff_monomial]
          · simp [sq, mul_assoc, Polynomial.coeff_monomial]
          · rw [sq, mul_assoc, Polynomial.coeff_X_mul, Polynomial.coeff_X_mul,
              Polynomial.coeff_monomial, Polynomial.coeff_monomial]
            by_cases hs : 2 * m' + 1 = s
            · have hs2 : 2 * (m' + 1) + 1 = s + 2 := by omega
              rw [hs, hs2, Finsupp.single_eq_same, Finsupp.single_eq_same]
            · have hs2 : 2 * (m' + 1) + 1 ≠ s + 2 := by omega
              rw [Finsupp.single_eq_of_ne (Ne.symm hs), Finsupp.single_eq_of_ne (Ne.symm hs2)]
        rw [mul_assoc, hmon, Polynomial.coeff_C_mul, Polynomial.coeff_monomial,
          Finsupp.single_eq_of_ne (Ne.symm hk), mul_zero]
      rw [hrhs_zero] at hc
      exact (mul_eq_zero.mp hc).resolve_left hm_ne

/-- **Coprime Block Divisibility Lemma:**
For every `q > 0` coprime to `r` and every `a, s : ℤ`, among any `q` consecutive values
`r * (a + j) + s` (`0 ≤ j < q`), at least one is divisible by `q`. -/
theorem exists_dvd_in_coprime_block {q r : ℕ} (hq : 0 < q) (hcop : Nat.Coprime q r)
    (a s : ℤ) :
    ∃ j ∈ Finset.range q, (q : ℤ) ∣ ((r : ℤ) * (a + (j : ℤ)) + s) := by
  have hbez : IsCoprime (q : ℤ) (r : ℤ) := hcop.isCoprime
  rcases hbez with ⟨u, v, huv⟩
  let target : ℤ := (-v * ((r : ℤ) * a + s)) % (q : ℤ)
  have hq_z : (0 : ℤ) < (q : ℤ) := Nat.cast_pos.mpr hq
  have ht0 : 0 ≤ target := Int.emod_nonneg _ hq_z.ne'
  have htq : target < (q : ℤ) := Int.emod_lt_of_pos _ hq_z
  let j : ℕ := target.toNat
  have hj_eq : (j : ℤ) = target := Int.toNat_of_nonneg ht0
  have hj_lt : j < q := by
    have : (j : ℤ) < (q : ℤ) := hj_eq ▸ htq
    exact Nat.cast_lt.mp this
  refine ⟨j, Finset.mem_range.mpr hj_lt, ?_⟩
  have hmod : (q : ℤ) ∣ (target - (-v * ((r : ℤ) * a + s))) := by
    dsimp [target]
    refine ⟨-((-v * ((r : ℤ) * a + s)) / (q : ℤ)), ?_⟩
    have hdiv := Int.mul_ediv_add_emod (-v * ((r : ℤ) * a + s)) (q : ℤ)
    linarith
  rcases hmod with ⟨w, hw⟩
  refine ⟨(r : ℤ) * w + u * ((r : ℤ) * a + s), ?_⟩
  calc (r : ℤ) * (a + (j : ℤ)) + s
      = (r : ℤ) * target + ((r : ℤ) * a + s) := by rw [hj_eq]; ring
    _ = (r : ℤ) * ((q : ℤ) * w + (-v * ((r : ℤ) * a + s))) +
          (u * (q : ℤ) + v * (r : ℤ)) * ((r : ℤ) * a + s) := by
        rw [show target = (q : ℤ) * w + (-v * ((r : ℤ) * a + s)) by linarith, huv]
        ring
    _ = (q : ℤ) * ((r : ℤ) * w + u * ((r : ℤ) * a + s)) := by ring

/-- Block divisibility corollary: for any `q > 0` coprime to `r` and `m` consecutive blocks
(`k ≥ m * q`), `q^m` divides `∏_{j=0}^{k-1} (r * (a + j) + s)`. -/
theorem pow_dvd_falling_arith_prog_blocks {q r : ℕ} (hq : 0 < q) (hcop : Nat.Coprime q r)
    (a s : ℤ) {m k : ℕ} (hmk : m * q ≤ k) :
    (q : ℤ) ^ m ∣ ∏ j ∈ Finset.range k, ((r : ℤ) * (a + (j : ℤ)) + s) := by
  induction m generalizing k with
  | zero => simp
  | succ m' ih =>
    have hsplit1 : m' * q + q ≤ k := by
      have : (m' + 1) * q = m' * q + q := Nat.succ_mul m' q
      omega
    rw [← Nat.add_sub_of_le hsplit1, Finset.prod_range_add]
    refine dvd_mul_of_dvd_left ?_ _
    rw [Finset.prod_range_add, pow_succ]
    refine mul_dvd_mul (ih (le_refl (m' * q))) ?_
    obtain ⟨j₀, hj₀, hdvd⟩ := exists_dvd_in_coprime_block hq hcop (a + ((m' * q : ℕ) : ℤ)) s
    have hrew : (r : ℤ) * (a + ((m' * q : ℕ) : ℤ) + (j₀ : ℤ)) + s =
        (r : ℤ) * (a + ((m' * q + j₀ : ℕ) : ℤ)) + s := by
      push_cast
      ring
    rw [hrew] at hdvd
    exact dvd_trans hdvd (Finset.dvd_prod_of_mem _ hj₀)

/-- **Legendre `p`-adic Cancellation Law for Padé–Stepanov Binomial Numerators:**
For every prime `p` with `Nat.Coprime p r` and every arithmetic-progression product
`P = ∏_{j=0}^{k-1} (r * (a + j) + s)` (`s, a : ℤ`), `p ^ (multiplicity p k!)` divides `P`
(so every prime `p ∤ r` cancels *completely* from the denominator `r^k k!` of `binom(m ± s/r, k)`).
-/
theorem prime_pow_factorial_dvd_falling_arith_prog {p r : ℕ} [hp : Fact p.Prime]
    (hcop : Nat.Coprime p r) (a s : ℤ) (k : ℕ) :
    (p : ℤ) ^ multiplicity p k.factorial ∣
      ∏ j ∈ Finset.range k, ((r : ℤ) * (a + (j : ℤ)) + s) := by
  set P := ∏ j ∈ Finset.range k, ((r : ℤ) * (a + (j : ℤ)) + s)
  by_cases hP : P = 0
  · rw [hP]
    exact dvd_zero _
  · rw [multiplicity_factorial (Nat.lt_succ_self (Nat.log p k))]
    have hP_abs_ne : P.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hP
    suffices hval :
        (∑ i ∈ Finset.Ico 1 (Nat.log p k + 1), k / p ^ i) ≤ multiplicity p P.natAbs by
      have hdvd_nat : p ^ (∑ i ∈ Finset.Ico 1 (Nat.log p k + 1), k / p ^ i) ∣ P.natAbs :=
        dvd_trans (pow_dvd_pow p hval) (pow_multiplicity_dvd p P.natAbs)
      exact Int.natCast_dvd.mpr hdvd_nat
    have habs_prod : ∀ n : ℕ,
        (∏ j ∈ Finset.range n, ((r : ℤ) * (a + (j : ℤ)) + s)).natAbs =
          ∏ j ∈ Finset.range n, ((r : ℤ) * (a + (j : ℤ)) + s).natAbs := by
      intro n
      induction n with
      | zero => simp
      | succ k' ih =>
        rw [Finset.prod_range_succ, Finset.prod_range_succ, Int.natAbs_mul, ih]
    have hprod_abs : P.natAbs = ∏ j ∈ Finset.range k, ((r : ℤ) * (a + (j : ℤ)) + s).natAbs :=
      habs_prod k
    let f : ℕ → ℕ := fun j ↦ ((r : ℤ) * (a + (j : ℤ)) + s).natAbs
    have hterm_ne : ∀ j ∈ Finset.range k, f j ≠ 0 := by
      intro j hj h0
      apply hP_abs_ne
      rw [hprod_abs]
      exact Finset.prod_eq_zero hj h0
    have hmult_prod : ∀ m : ℕ,
        (∀ j ∈ Finset.range m, f j ≠ 0) →
        multiplicity p (∏ j ∈ Finset.range m, f j) =
          ∑ j ∈ Finset.range m, multiplicity p (f j) := by
      intro m hne
      induction m with
      | zero => simp [multiplicity_eq_zero_of_not_dvd hp.out.not_dvd_one]
      | succ m' ih =>
        have hne_prev : ∀ j ∈ Finset.range m', f j ≠ 0 :=
          fun j hj ↦ hne j (Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp hj)
            (Nat.lt_succ_self m')))
        have hprod_ne : (∏ j ∈ Finset.range m', f j) ≠ 0 := by
          rw [Finset.prod_ne_zero_iff]
          exact hne_prev
        have hlast_ne : f m' ≠ 0 :=
          hne m' (Finset.mem_range.mpr (Nat.lt_succ_self m'))
        rw [Finset.prod_range_succ, Nat.multiplicity_mul hprod_ne hlast_ne,
          ih hne_prev, Finset.sum_range_succ]
    change (∑ i ∈ Finset.Ico 1 (Nat.log p k + 1), k / p ^ i) ≤ multiplicity p P.natAbs
    rw [show P.natAbs = ∏ j ∈ Finset.range k, f j from hprod_abs, hmult_prod k hterm_ne]
    set L := Nat.log p k
    have hlayer : ∀ x : ℕ, x ≠ 0 →
        (∑ i ∈ Finset.Ico 1 (L + 1), if p ^ i ∣ x then 1 else 0) ≤ multiplicity p x := by
      intro x hx
      rw [Finset.sum_boole]
      have hsub : (Finset.Ico 1 (L + 1)).filter (fun i ↦ p ^ i ∣ x) ⊆
          Finset.Icc 1 (multiplicity p x) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc] at hi ⊢
        exact ⟨hi.1.1, (multiplicity_dvd_iff_le hx).mp hi.2⟩
      calc ((Finset.Ico 1 (L + 1)).filter (fun i ↦ p ^ i ∣ x)).card
          ≤ (Finset.Icc 1 (multiplicity p x)).card := Finset.card_le_card hsub
        _ = multiplicity p x := by simp
    calc ∑ i ∈ Finset.Ico 1 (L + 1), k / p ^ i
        ≤ ∑ i ∈ Finset.Ico 1 (L + 1),
            ∑ j ∈ Finset.range k, if p ^ i ∣ f j then 1 else 0 := by
          apply Finset.sum_le_sum
          intro i _
          rw [Finset.sum_boole]
          set q := p ^ i
          have hq_pos : 0 < q := pow_pos hp.out.pos i
          have hcop_q : Nat.Coprime q r := hcop.pow_left i
          have hblocks : ∀ m ≤ k / q,
              m ≤ ((Finset.range (m * q)).filter (fun j : ℕ ↦ q ∣ f j)).card := by
            intro m hm
            induction m with
            | zero => simp
            | succ m' ihm =>
              have hm' : m' ≤ k / q := Nat.le_of_succ_le hm
              obtain ⟨j₀, hj₀, hdvd⟩ :=
                exists_dvd_in_coprime_block hq_pos hcop_q (a + ((m' * q : ℕ) : ℤ)) s
              let idx : ℕ := m' * q + j₀
              have hj₀_lt : j₀ < q := Finset.mem_range.mp hj₀
              have hidx_in : idx ∈ (Finset.range ((m' + 1) * q)).filter
                  (fun j : ℕ ↦ q ∣ f j) := by
                simp only [Finset.mem_filter, Finset.mem_range]
                refine ⟨by rw [Nat.succ_mul]; omega, ?_⟩
                dsimp [f, idx]
                rw [← Int.natCast_dvd]
                convert hdvd using 1
                push_cast
                ring
              have hidx_not : idx ∉ (Finset.range (m' * q)).filter
                  (fun j : ℕ ↦ q ∣ f j) := by
                simp only [Finset.mem_filter, Finset.mem_range, not_and]
                intro hlt
                dsimp [idx] at hlt
                omega
              have hsub_ins : insert idx ((Finset.range (m' * q)).filter
                  (fun j : ℕ ↦ q ∣ f j)) ⊆
                  (Finset.range ((m' + 1) * q)).filter (fun j : ℕ ↦ q ∣ f j) := by
                intro x hx
                rcases Finset.mem_insert.mp hx with rfl | hx'
                · exact hidx_in
                · simp only [Finset.mem_filter, Finset.mem_range] at hx' ⊢
                  exact ⟨lt_of_lt_of_le hx'.1 (Nat.mul_le_mul_right q (Nat.le_succ m')), hx'.2⟩
              calc m' + 1
                  ≤ ((Finset.range (m' * q)).filter (fun j : ℕ ↦ q ∣ f j)).card + 1 :=
                    Nat.add_le_add_right (ihm hm') 1
                _ = (insert idx ((Finset.range (m' * q)).filter
                      (fun j : ℕ ↦ q ∣ f j))).card :=
                    (Finset.card_insert_of_notMem hidx_not).symm
                _ ≤ ((Finset.range ((m' + 1) * q)).filter (fun j : ℕ ↦ q ∣ f j)).card :=
                    Finset.card_le_card hsub_ins
          refine (hblocks (k / q) le_rfl).trans (Finset.card_le_card ?_)
          exact Finset.filter_subset_filter _ (Finset.range_mono (Nat.div_mul_le_self k q))
      _ = ∑ j ∈ Finset.range k,
            ∑ i ∈ Finset.Ico 1 (L + 1), if p ^ i ∣ f j then 1 else 0 :=
          Finset.sum_comm
      _ ≤ ∑ j ∈ Finset.range k, multiplicity p (f j) :=
          Finset.sum_le_sum (fun j hj ↦ hlayer _ (hterm_ne j hj))

end PadeStepanovJets

end ArithmeticJets.DiscPluriformStepanov
