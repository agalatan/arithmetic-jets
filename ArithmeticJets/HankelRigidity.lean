/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ArithmeticJets
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Hankel Rank Bootstrap, Mod-`p` Period Collapse, & `2×2` Matrix Recurrence Certificate

This module formalizes Theory Roadmap Pillar #1 (`README.md`, `ArithmeticJetTheory.tex` §4):

1. **Finite-Interval Polynomiality (`finite_poly_iff`)**: Iterated forward differences
   `fwdDiff^[r] f` vanish on `{x : x + r ≤ N}` if and only if `f` agrees on `{0, ..., N}` with its
   degree-`< r` Newton polynomial `∑ j ∈ range r, fwdDiff^[j] f 0 * binom(x, j)`.
2. **Mod-`p` Annihilator Splitting & Period Collapse (`period_collapse`,
   `period_collapse_full_window`, `hankel_minor_dvd`)**:
   Whenever `(X - 1)^r * B` annihilates `f` and `f(y + p^k) ≡ f(y) (mod p)` on `{0, ..., N}` with
   `¬ (p : ℤ) ∣ B.eval 1`, monic-reduced Bézout lifting in `(ZMod p)[X]` proves
   `(p : ℤ) ∣ fwdDiff^[r] f x` under the sufficient overlap condition
   `x + r + B.natDegree + p^k ≤ N + 1` (and by periodic extension modulo `p` across the entire
   available grid `x + r ≤ N` whenever `r + B.natDegree + p^k ≤ N + 1`), and `(p : ℤ)` divides
   every contiguous `(r+1)×(r+1)` Hankel minor supported there.
3. **CRT + Archimedean Rigidity Bootstrap (`crt_rigidity`)**: Combining distinct primes `p ∈ S`
   with `|fwdDiff^[r] f x| < ∏ p ∈ S, p` forces `fwdDiff^[r] f = 0`, vanishing of all contiguous
   `(r+1)×(r+1)` Hankel minors, and exact agreement with the degree-`< r` Newton polynomial on
   `{0, ..., N'}`.
4. **Certified `2×2` Split-Block Matrix Recurrence Threshold (`lambda_mat_two_gt`)**: Rational
   enclosure at `s₀ = 1056 / 1369` (`1 - s₀ / 2 = (29 / 37)^2`) certifying
   `matRecurrenceObj s₀ > 483213 / 1000000 > √2 / 3`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ArithmeticJets.HankelRigidity

open Finset Polynomial

/-! ## Section 1: Iterated Forward Differences & Exact Finite-Interval Newton Equivalence -/

/-- Forward difference operator `(Δ f)(x) = f(x + 1) - f(x)`. -/
def fwdDiff {R : Type*} [AddCommGroup R] (f : ℕ → R) : ℕ → R :=
  fun x ↦ f (x + 1) - f x

lemma fwdDiff_apply {R : Type*} [AddCommGroup R] (f : ℕ → R) (x : ℕ) :
    fwdDiff f x = f (x + 1) - f x := rfl

/-- Degree-`< r` Newton interpolation polynomial `∑_{j=0}^{r-1} (Δ^j f)(0) * binom(x, j)`. -/
def newtonPoly (f : ℕ → ℤ) (r : ℕ) (x : ℕ) : ℤ :=
  ∑ j ∈ range r, (fwdDiff^[j] f 0) * (x.choose j : ℤ)

lemma fwdDiff_iterate_add {R : Type*} [AddCommGroup R] (r : ℕ) (f g : ℕ → R) :
    fwdDiff^[r] (fun x ↦ f x + g x) = fun x ↦ fwdDiff^[r] f x + fwdDiff^[r] g x := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih]
    funext x
    simp only [fwdDiff_apply]
    abel

lemma fwdDiff_iterate_const_mul {R : Type*} [CommRing R] (r : ℕ) (c : R) (f : ℕ → R) :
    fwdDiff^[r] (fun x ↦ c * f x) = fun x ↦ c * fwdDiff^[r] f x := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    funext x
    simp only [fwdDiff_apply]
    ring

lemma fwdDiff_iterate_sum {R ι : Type*} [AddCommGroup R] (s : Finset ι) (r : ℕ)
    (F : ι → ℕ → R) :
    fwdDiff^[r] (fun x ↦ ∑ i ∈ s, F i x) = fun x ↦ ∑ i ∈ s, fwdDiff^[r] (F i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [Function.iterate_succ_apply', ih]
      funext x
      simp [fwdDiff]
  | @insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, F i x) =
        fun x ↦ F a x + ∑ i ∈ s, F i x := by
      funext x
      exact sum_insert ha
    rw [hfun, fwdDiff_iterate_add (R := R), ih]
    funext x
    exact (sum_insert (f := fun i ↦ fwdDiff^[r] (F i) x) ha).symm

lemma fwdDiff_choose_succ (m : ℕ) :
    fwdDiff (fun x ↦ (x.choose (m + 1) : ℤ)) = fun x ↦ (x.choose m : ℤ) := by
  funext x
  rw [fwdDiff_apply, Nat.choose_succ_succ x m]
  push_cast
  ring

lemma fwdDiff_iterate_choose_of_lt :
    ∀ {r j : ℕ}, j < r → fwdDiff^[r] (fun x ↦ (x.choose j : ℤ)) = fun _ ↦ 0
  | 0, _, hj => by omega
  | r + 1, 0, _ => by
    rw [Function.iterate_succ_apply]
    have h0 : fwdDiff (fun x : ℕ ↦ (x.choose 0 : ℤ)) = fun _ ↦ 0 := by
      funext x
      simp [fwdDiff]
    rw [h0]
    clear * -
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [Function.iterate_succ_apply', ih]
      funext x
      simp [fwdDiff]
  | r + 1, m + 1, hj => by
    rw [Function.iterate_succ_apply, fwdDiff_choose_succ]
    exact fwdDiff_iterate_choose_of_lt (by omega)

/-- Discrete Newton-Gregory forward-difference expansion on `ℕ`. -/
theorem newton_forward_expansion :
    ∀ (x : ℕ) (f : ℕ → ℤ),
      f x = ∑ j ∈ range (x + 1), (fwdDiff^[j] f 0) * (x.choose j : ℤ)
  | 0, f => by simp
  | x + 1, f => by
    have hx : f (x + 1) = f x + fwdDiff f x := by
      rw [fwdDiff_apply]
      ring
    rw [hx, newton_forward_expansion x f, newton_forward_expansion x (fwdDiff f)]
    have hL :
        (∑ j ∈ range (x + 1), fwdDiff^[j] f 0 * (x.choose j : ℤ)) +
          ∑ j ∈ range (x + 1), fwdDiff^[j] (fwdDiff f) 0 * (x.choose j : ℤ) =
        f 0 + (∑ k ∈ range x, fwdDiff^[k + 1] f 0 * ((x + 1).choose (k + 1) : ℤ)) +
          fwdDiff^[x + 1] f 0 := by
      rw [sum_range_succ' (fun j ↦ fwdDiff^[j] f 0 * (x.choose j : ℤ)) x]
      rw [sum_range_succ (fun j ↦ fwdDiff^[j] (fwdDiff f) 0 * (x.choose j : ℤ)) x]
      simp only [Function.iterate_zero, id_eq, Nat.choose_zero_right, Nat.cast_one, mul_one,
        Nat.choose_self, ← Function.iterate_succ_apply]
      have hcomb :
          (∑ k ∈ range x, fwdDiff^[k + 1] f 0 * (x.choose (k + 1) : ℤ)) +
            ∑ k ∈ range x, fwdDiff^[k + 1] f 0 * (x.choose k : ℤ) =
          ∑ k ∈ range x, fwdDiff^[k + 1] f 0 * ((x + 1).choose (k + 1) : ℤ) := by
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro k _
        rw [Nat.choose_succ_succ x k]
        push_cast
        ring
      linarith [hcomb]
    have hR :
        ∑ j ∈ range (x + 1 + 1), fwdDiff^[j] f 0 * ((x + 1).choose j : ℤ) =
          f 0 + (∑ k ∈ range x, fwdDiff^[k + 1] f 0 * ((x + 1).choose (k + 1) : ℤ)) +
            fwdDiff^[x + 1] f 0 := by
      rw [sum_range_succ' (fun j ↦ fwdDiff^[j] f 0 * ((x + 1).choose j : ℤ)) (x + 1)]
      rw [sum_range_succ (fun k ↦ fwdDiff^[k + 1] f 0 * ((x + 1).choose (k + 1) : ℤ)) x]
      simp only [Function.iterate_zero, id_eq, Nat.choose_zero_right, Nat.cast_one, mul_one,
        Nat.choose_self]
      ring
    linarith [hL, hR]

lemma fwdDiff_iterate_congr {R : Type*} [AddCommGroup R] {f g : ℕ → R} :
    ∀ (r x : ℕ), (∀ y, x ≤ y → y ≤ x + r → f y = g y) → fwdDiff^[r] f x = fwdDiff^[r] g x
  | 0, x, h => h x (le_refl x) (by omega)
  | r + 1, x, h => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', fwdDiff_apply, fwdDiff_apply]
    have h1 := fwdDiff_iterate_congr r (x + 1) (fun y hy1 hy2 ↦ h y (by omega) (by omega))
    have h0 := fwdDiff_iterate_congr r x (fun y hy1 hy2 ↦ h y hy1 (by omega))
    rw [h1, h0]

lemma fwdDiff_iterate_eq_zero_of_window {R : Type*} [AddCommGroup R] (g : ℕ → R) {M : ℕ}
    (hg : ∀ x ≤ M, g x = 0) :
    ∀ (m x : ℕ), x + m ≤ M → fwdDiff^[m] g x = 0
  | 0, x, hx => hg x (by omega)
  | m + 1, x, hx => by
    rw [Function.iterate_succ_apply', fwdDiff_apply,
      fwdDiff_iterate_eq_zero_of_window g hg m (x + 1) (by omega),
      fwdDiff_iterate_eq_zero_of_window g hg m x (by omega), sub_self]

/-- **Exact Finite-Interval Polynomiality Equivalence (Roadmap #1, Prop. 1.1):**
`Δ^r f` vanishes on `{x : x + r ≤ N}` if and only if `f` agrees on `{0, ..., N}` with its
degree-`< r` Newton interpolation polynomial `newtonPoly f r`. -/
theorem finite_poly_iff (f : ℕ → ℤ) (r N : ℕ) :
    (∀ x, x + r ≤ N → fwdDiff^[r] f x = 0) ↔ (∀ x ≤ N, f x = newtonPoly f r x) := by
  constructor
  · intro hzero x hx
    rw [newton_forward_expansion x f]
    unfold newtonPoly
    by_cases hxr : x < r
    · have hsub : range (x + 1) ⊆ range r := range_mono (by omega)
      apply sum_subset hsub
      intro j _ hj_not
      have hxlt : x < j := by simp at hj_not; omega
      simp [Nat.choose_eq_zero_of_lt hxlt]
    · have hrx : r ≤ x := by omega
      have hsub : range r ⊆ range (x + 1) := range_mono (by omega)
      symm
      apply sum_subset hsub
      intro j hj_in hj_not
      have hrj : r ≤ j := by simp at hj_not; exact hj_not
      have hjx : j ≤ x := by simp at hj_in; omega
      have hdecomp : j = (j - r) + r := by omega
      rw [hdecomp, Function.iterate_add_apply]
      have hwin : ∀ y ≤ N - r, fwdDiff^[r] f y = 0 := fun y hy ↦ hzero y (by omega)
      rw [fwdDiff_iterate_eq_zero_of_window (fwdDiff^[r] f) hwin (j - r) 0 (by omega), zero_mul]
  · intro hpoly x hxr
    have hcong : fwdDiff^[r] f x = fwdDiff^[r] (newtonPoly f r) x :=
      fwdDiff_iterate_congr r x (fun y _ hy2 ↦ hpoly y (by omega))
    rw [hcong]
    unfold newtonPoly
    have hrw := congrFun (fwdDiff_iterate_sum (R := ℤ) (range r) r
      (fun j y ↦ (fwdDiff^[j] f 0) * (y.choose j : ℤ))) x
    rw [hrw]
    apply sum_eq_zero
    intro j hj
    have hjr : j < r := mem_range.mp hj
    have hcm := congrFun (fwdDiff_iterate_const_mul r (fwdDiff^[j] f 0)
      (fun y ↦ (y.choose j : ℤ))) x
    rw [hcm, fwdDiff_iterate_choose_of_lt hjr, mul_zero]

/-! ## Section 2: Polynomial Shift Action & Mod-`p` Period Collapse -/

/-- Action of a polynomial `P(E) ∈ R[E]` on a sequence `f : ℕ → R` via forward shifts
`(P(E) f)(x) = ∑_{i ∈ P.support} P_i f(x + i)`. -/
def shiftEval {R : Type*} [CommRing R] (P : R[X]) (f : ℕ → R) (x : ℕ) : R :=
  P.sum fun i c ↦ c * f (x + i)

lemma shiftEval_add {R : Type*} [CommRing R] (P Q : R[X]) (f : ℕ → R) :
    shiftEval (P + Q) f = fun x ↦ shiftEval P f x + shiftEval Q f x := by
  funext x
  unfold shiftEval
  exact Polynomial.sum_add_index P Q _ (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)

lemma shiftEval_monomial {R : Type*} [CommRing R] (m : ℕ) (a : R) (f : ℕ → R) (x : ℕ) :
    shiftEval (Polynomial.monomial m a) f x = a * f (x + m) := by
  simp [shiftEval, Polynomial.sum_monomial_index]

lemma shiftEval_one {R : Type*} [CommRing R] (f : ℕ → R) :
    shiftEval (1 : R[X]) f = f := by
  funext x
  have h1 : (1 : R[X]) = Polynomial.monomial 0 (1 : R) := rfl
  rw [h1, shiftEval_monomial, one_mul, add_zero]

lemma shiftEval_X {R : Type*} [CommRing R] (f : ℕ → R) :
    shiftEval (X : R[X]) f = fun x ↦ f (x + 1) := by
  funext x
  rw [← Polynomial.monomial_one_one_eq_X, shiftEval_monomial, one_mul]

lemma shiftEval_neg {R : Type*} [CommRing R] (P : R[X]) (f : ℕ → R) :
    shiftEval (-P) f = fun x ↦ -shiftEval P f x := by
  funext x
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ ih₁ ih₂ =>
    rw [neg_add, congrFun (shiftEval_add (-P₁) (-P₂) f) x,
      congrFun (shiftEval_add P₁ P₂ f) x, ih₁, ih₂, neg_add]
  | monomial m a =>
    rw [← Polynomial.monomial_neg, shiftEval_monomial, shiftEval_monomial, neg_mul]

lemma shiftEval_sub {R : Type*} [CommRing R] (P Q : R[X]) (f : ℕ → R) :
    shiftEval (P - Q) f = fun x ↦ shiftEval P f x - shiftEval Q f x := by
  funext x
  rw [sub_eq_add_neg, congrFun (shiftEval_add P (-Q) f) x, congrFun (shiftEval_neg Q f) x]
  ring

lemma shiftEval_mul {R : Type*} [CommRing R] (P Q : R[X]) (f : ℕ → R) :
    shiftEval (P * Q) f = shiftEval P (shiftEval Q f) := by
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ ih₁ ih₂ =>
    rw [add_mul, shiftEval_add, shiftEval_add, ih₁, ih₂]
  | monomial m a =>
    funext x
    rw [shiftEval_monomial]
    induction Q using Polynomial.induction_on' generalizing x with
    | add Q₁ Q₂ jh₁ jh₂ =>
      rw [mul_add,
        congrFun (shiftEval_add (Polynomial.monomial m a * Q₁)
          (Polynomial.monomial m a * Q₂) f) x,
        congrFun (shiftEval_add Q₁ Q₂ f) (x + m),
        jh₁ x, jh₂ x, mul_add]
    | monomial n b =>
      rw [Polynomial.monomial_mul_monomial, shiftEval_monomial, shiftEval_monomial,
        mul_assoc, add_assoc]

lemma shiftEval_X_sub_one_pow {R : Type*} [CommRing R] (r : ℕ) (f : ℕ → R) :
    shiftEval ((X - 1 : R[X]) ^ r) f = fwdDiff^[r] f := by
  induction r with
  | zero => simp [shiftEval_one]
  | succ r ih =>
    rw [pow_succ', shiftEval_mul, ih, Function.iterate_succ_apply', shiftEval_sub,
      shiftEval_X, shiftEval_one]
    rfl

lemma shiftEval_X_pow_sub_one {R : Type*} [CommRing R] (m : ℕ) (f : ℕ → R) (x : ℕ) :
    shiftEval (X ^ m - 1 : R[X]) f x = f (x + m) - f x := by
  have hXm : (X ^ m : R[X]) = Polynomial.monomial m (1 : R) := Polynomial.X_pow_eq_monomial m
  rw [congrFun (shiftEval_sub (X ^ m : R[X]) 1 f) x]
  change shiftEval (X ^ m : R[X]) f x - shiftEval (1 : R[X]) f x = f (x + m) - f x
  rw [hXm, shiftEval_monomial, congrFun (shiftEval_one f) x, one_mul]

lemma map_shiftEval {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (P : R[X]) (f : ℕ → R) (x : ℕ) :
    φ (shiftEval P f x) = shiftEval (P.map φ) (fun y ↦ φ (f y)) x := by
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ ih₁ ih₂ =>
    rw [Polynomial.map_add, congrFun (shiftEval_add P₁ P₂ f) x,
      congrFun (shiftEval_add (P₁.map φ) (P₂.map φ) (fun y ↦ φ (f y))) x,
      map_add, ih₁, ih₂]
  | monomial m a =>
    rw [Polynomial.map_monomial, shiftEval_monomial, shiftEval_monomial, map_mul]

lemma shiftEval_eq_zero_of_support {R : Type*} [CommRing R] (P : R[X]) (g : ℕ → R) (x : ℕ)
    (hg : ∀ i ∈ P.support, g (x + i) = 0) :
    shiftEval P g x = 0 := by
  unfold shiftEval Polynomial.sum
  apply Finset.sum_eq_zero
  intro i hi
  dsimp only
  rw [hg i hi, mul_zero]

/-- **Mod-`p` Annihilator Splitting & Period Collapse (Roadmap #1, Prop. 1.2a):**
If `(X - 1)^r * B` annihilates `f` and `f(y + p^k) ≡ f(y) (mod p)` on `{0, ..., N}` with
`¬ (p : ℤ) ∣ B.eval 1`, then `(p : ℤ) ∣ fwdDiff^[r] f x` whenever the sufficient overlap bound
`x + r + B.natDegree + p^k ≤ N + 1` holds. -/
theorem period_collapse {f : ℕ → ℤ} {B : ℤ[X]} {r p k N : ℕ} [Fact p.Prime]
    (hrec : ∀ y, y + r + B.natDegree ≤ N → shiftEval ((X - 1 : ℤ[X]) ^ r * B) f y = 0)
    (hper : ∀ y, y + p ^ k ≤ N → (p : ℤ) ∣ (f (y + p ^ k) - f y))
    (hB1 : ¬ (p : ℤ) ∣ B.eval 1) :
    ∀ x, x + r + B.natDegree + p ^ k ≤ N + 1 → (p : ℤ) ∣ fwdDiff^[r] f x := by
  let φ : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  let fp : ℕ → ZMod p := fun y ↦ φ (f y)
  let Bp : (ZMod p)[X] := B.map φ
  let Pper : (ZMod p)[X] := X ^ (p ^ k) - 1
  let gp : ℕ → ZMod p := shiftEval ((X - 1 : (ZMod p)[X]) ^ r) fp
  have hBp1 : Bp.eval 1 ≠ 0 := by
    have heq : ∀ P : ℤ[X],
        Polynomial.eval (1 : ZMod p) (P.map φ) = φ (Polynomial.eval (1 : ℤ) P) := by
      intro P
      induction P using Polynomial.induction_on' with
      | add P₁ P₂ h₁ h₂ => simp [h₁, h₂]
      | monomial m a => simp
    let ev1 : ℤ := Polynomial.eval (1 : ℤ) B
    dsimp [Bp]
    rw [heq B]
    change (ev1 : ZMod p) ≠ 0
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hp_pos : 0 < p ^ k := pow_pos (Fact.out : p.Prime).pos k
  have hmonic : Pper.Monic := by
    show (X ^ (p ^ k) - C (1 : ZMod p)).Monic
    exact Polynomial.monic_X_pow_sub_C (1 : ZMod p) hp_pos.ne'
  have hdeg_per : Pper.natDegree = p ^ k := by
    show (X ^ (p ^ k) - C (1 : ZMod p)).natDegree = p ^ k
    exact Polynomial.natDegree_X_pow_sub_C (R := ZMod p) (n := p ^ k) (a := (1 : ZMod p))
  obtain ⟨U₀, V₀, hbez₀⟩ :=
    ArithmeticJets.isCoprime_X_pow_char_pow_sub_one_of_eval_one_ne_zero k hBp1
  let U : (ZMod p)[X] := U₀ %ₘ Pper
  let Q₀ : (ZMod p)[X] := U₀ /ₘ Pper
  let V : (ZMod p)[X] := V₀ + Bp * Q₀
  have hU_div : U + Pper * Q₀ = U₀ := Polynomial.modByMonic_add_div U₀ Pper
  have hbez : U * Bp + V * Pper = 1 := by
    calc U * Bp + (V₀ + Bp * Q₀) * Pper
        = (U + Pper * Q₀) * Bp + V₀ * Pper := by ring
      _ = U₀ * Bp + V₀ * Pper := by rw [hU_div]
      _ = 1 := hbez₀
  have hU_lt : U.natDegree < p ^ k := by
    rw [← hdeg_per]
    exact Polynomial.natDegree_modByMonic_lt U₀ hmonic (by
      intro h1
      have hd := congrArg Polynomial.natDegree h1
      rw [hdeg_per, Polynomial.natDegree_one] at hd
      omega)
  have hV_supp : ∀ j ∈ V.support, j + 1 ≤ B.natDegree := by
    intro j hj
    have hV_ne : V ≠ 0 := by
      intro h0
      rw [h0] at hj
      exact Finset.notMem_empty j hj
    have hj_le : j ≤ V.natDegree := Polynomial.le_natDegree_of_mem_supp j hj
    have hVP_eq : V * Pper = 1 - U * Bp := by linear_combination hbez
    have hVP_deg : (V * Pper).natDegree = V.natDegree + p ^ k := by
      rw [Polynomial.natDegree_mul hV_ne hmonic.ne_zero, hdeg_per]
    by_cases hUB_zero : U * Bp = 0
    · rw [hUB_zero, sub_zero] at hVP_eq
      rw [hVP_eq, Polynomial.natDegree_one] at hVP_deg
      omega
    · have hU_ne : U ≠ 0 := left_ne_zero_of_mul hUB_zero
      have hBp_ne : Bp ≠ 0 := right_ne_zero_of_mul hUB_zero
      have h1_le : (1 - U * Bp).natDegree ≤ U.natDegree + Bp.natDegree := by
        calc (1 - U * Bp).natDegree
            ≤ max (1 : (ZMod p)[X]).natDegree (U * Bp).natDegree :=
              Polynomial.natDegree_sub_le _ _
          _ = (U * Bp).natDegree := by simp
          _ = U.natDegree + Bp.natDegree := Polynomial.natDegree_mul hU_ne hBp_ne
      have hBp_le : Bp.natDegree ≤ B.natDegree := Polynomial.natDegree_map_le
      rw [← hVP_eq, hVP_deg] at h1_le
      omega
  have hB_kill : ∀ z, z + r + B.natDegree ≤ N → shiftEval Bp gp z = 0 := by
    intro z hz
    have hmul : shiftEval Bp gp z = shiftEval (((X - 1 : ℤ[X]) ^ r * B).map φ) fp z := by
      dsimp [gp, Bp]
      rw [← congrFun (shiftEval_mul (B.map φ) ((X - 1 : (ZMod p)[X]) ^ r) fp) z,
        mul_comm (B.map φ)]
      simp [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub]
    rw [hmul, ← map_shiftEval φ ((X - 1 : ℤ[X]) ^ r * B) f z, hrec z hz, map_zero]
  have hP_kill : ∀ z, z + r + p ^ k ≤ N → shiftEval Pper gp z = 0 := by
    intro z hz
    have hcomm : shiftEval Pper gp z =
        shiftEval ((X - 1 : (ZMod p)[X]) ^ r) (shiftEval Pper fp) z := by
      dsimp [gp]
      rw [← congrFun (shiftEval_mul Pper ((X - 1 : (ZMod p)[X]) ^ r) fp) z,
        mul_comm Pper, congrFun (shiftEval_mul ((X - 1 : (ZMod p)[X]) ^ r) Pper fp) z]
    rw [hcomm]
    apply shiftEval_eq_zero_of_support
    intro i hi
    have hi_le : i ≤ r :=
      (Polynomial.le_natDegree_of_mem_supp i hi).trans (Polynomial.natDegree_pow_le.trans (by
        have hd1 : (X - 1 : (ZMod p)[X]).natDegree ≤ 1 := by
          calc (X - 1 : (ZMod p)[X]).natDegree
              ≤ max (X : (ZMod p)[X]).natDegree (1 : (ZMod p)[X]).natDegree :=
                Polynomial.natDegree_sub_le _ _
            _ = 1 := by simp
        nlinarith))
    rw [shiftEval_X_pow_sub_one]
    have hdvd := hper (z + i) (by omega)
    have hcast : (↑(f (z + i + p ^ k) - f (z + i)) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
    simpa [fp, φ, Int.cast_sub] using hcast
  intro x hx
  have hgp_zero : gp x = 0 := by
    have h1 := congrFun (shiftEval_one gp) x
    rw [← h1, ← hbez, congrFun (shiftEval_add (U * Bp) (V * Pper) gp) x]
    change shiftEval (U * Bp) gp x + shiftEval (V * Pper) gp x = 0
    rw [congrFun (shiftEval_mul U Bp gp) x, congrFun (shiftEval_mul V Pper gp) x]
    have hU0 : shiftEval U (shiftEval Bp gp) x = 0 := by
      apply shiftEval_eq_zero_of_support
      intro i hi
      have hi_lt : i < p ^ k := (Polynomial.le_natDegree_of_mem_supp i hi).trans_lt hU_lt
      exact hB_kill (x + i) (by omega)
    have hV0 : shiftEval V (shiftEval Pper gp) x = 0 := by
      apply shiftEval_eq_zero_of_support
      intro j hj
      have hj_le : j + 1 ≤ B.natDegree := hV_supp j hj
      exact hP_kill (x + j) (by omega)
    rw [hU0, hV0, add_zero]
  have hmap_r : φ (fwdDiff^[r] f x) = gp x := by
    rw [← congrFun (shiftEval_X_sub_one_pow r f) x, map_shiftEval]
    simp [gp, fp, Polynomial.map_pow, Polynomial.map_sub]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact hmap_r.trans hgp_zero

/-- **Full-Grid Periodic Propagation Modulo `p`:**
Once the window length satisfies `r + B.natDegree + p^k ≤ N + 1`, extending the first `p^k`
residues periodically modulo `p` propagates `(p : ℤ) ∣ fwdDiff^[r] f x` across the entire grid
`x + r ≤ N`. -/
theorem period_collapse_full_window {f : ℕ → ℤ} {B : ℤ[X]} {r p k N : ℕ} [Fact p.Prime]
    (hrec : ∀ y, y + r + B.natDegree ≤ N → shiftEval ((X - 1 : ℤ[X]) ^ r * B) f y = 0)
    (hper : ∀ y, y + p ^ k ≤ N → (p : ℤ) ∣ (f (y + p ^ k) - f y))
    (hB1 : ¬ (p : ℤ) ∣ B.eval 1)
    (hlen : r + B.natDegree + p ^ k ≤ N + 1) :
    ∀ x, x + r ≤ N → (p : ℤ) ∣ fwdDiff^[r] f x := by
  let q : ℕ := p ^ k
  have hq_pos : 0 < q := pow_pos (Fact.out : p.Prime).pos k
  let fext : ℕ → ℤ := fun y ↦ f (y % q)
  have hext_mod : ∀ y ≤ N, (p : ℤ) ∣ (f y - fext y) := by
    intro y
    induction y using Nat.strong_induction_on with
    | ind y ih =>
      intro hy
      by_cases hyq : y < q
      · dsimp [fext]
        rw [Nat.mod_eq_of_lt hyq, sub_self]
        exact dvd_zero _
      · have hqy : q ≤ y := by omega
        have hstep : (p : ℤ) ∣ (f ((y - q) + q) - f (y - q)) := hper (y - q) (by omega)
        rw [Nat.sub_add_cancel hqy] at hstep
        have hprev : (p : ℤ) ∣ (f (y - q) - fext (y - q)) := ih (y - q) (by omega) (by omega)
        have hmod_eq : fext y = fext (y - q) := by
          dsimp [fext]
          have h1 : y = (y - q) + q := by omega
          conv_lhs => rw [h1, Nat.add_mod_right]
        rw [hmod_eq]
        have hsum := dvd_add hstep hprev
        have hsub : f y - f (y - q) + (f (y - q) - fext (y - q)) = f y - fext (y - q) := by ring
        rwa [hsub] at hsum
  let φ : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  have hext_cast : ∀ y ≤ N, φ (f y) = φ (fext y) := by
    intro y hy
    have h0 : φ (f y - fext y) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (hext_mod y hy)
    rw [map_sub, sub_eq_zero] at h0
    exact h0
  have hper_diff : ∀ (m z : ℕ), fwdDiff^[m] (fun y ↦ φ (fext y)) (z + q) =
      fwdDiff^[m] (fun y ↦ φ (fext y)) z := by
    intro m
    induction m with
    | zero =>
      intro z
      simp [fext, Nat.add_mod_right]
    | succ m ih =>
      intro z
      rw [Function.iterate_succ_apply', fwdDiff_apply, fwdDiff_apply]
      have hpos : z + q + 1 = (z + 1) + q := by omega
      rw [hpos, ih (z + 1), ih z]
  let fp_ext : ℕ → ZMod p := fun y ↦ φ (fext y)
  let Bp : (ZMod p)[X] := B.map φ
  let Pper : (ZMod p)[X] := X ^ q - 1
  let gp_ext : ℕ → ZMod p := shiftEval ((X - 1 : (ZMod p)[X]) ^ r) fp_ext
  have hBp1 : Bp.eval 1 ≠ 0 := by
    have heq : ∀ P : ℤ[X],
        Polynomial.eval (1 : ZMod p) (P.map φ) = φ (Polynomial.eval (1 : ℤ) P) := by
      intro P
      induction P using Polynomial.induction_on' with
      | add P₁ P₂ h₁ h₂ => simp [h₁, h₂]
      | monomial m a => simp
    let ev1 : ℤ := Polynomial.eval (1 : ℤ) B
    dsimp [Bp]
    rw [heq B]
    change (ev1 : ZMod p) ≠ 0
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  obtain ⟨U, V, hbez⟩ :=
    ArithmeticJets.isCoprime_X_pow_char_pow_sub_one_of_eval_one_ne_zero k hBp1
  have hB_ext_zero : ∀ z : ℕ, shiftEval Bp gp_ext z = 0 := by
    intro z
    have hq_per : shiftEval Bp gp_ext z = shiftEval Bp gp_ext (z % q) := by
      have hmul1 : shiftEval Bp gp_ext z =
          shiftEval (((X - 1 : ℤ[X]) ^ r * B).map φ) fp_ext z := by
        dsimp [gp_ext, Bp]
        rw [← congrFun (shiftEval_mul (B.map φ) ((X - 1 : (ZMod p)[X]) ^ r) fp_ext) z,
          mul_comm (B.map φ)]
        simp [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub]
      have hmul2 : shiftEval Bp gp_ext (z % q) =
          shiftEval (((X - 1 : ℤ[X]) ^ r * B).map φ) fp_ext (z % q) := by
        dsimp [gp_ext, Bp]
        rw [← congrFun (shiftEval_mul (B.map φ) ((X - 1 : (ZMod p)[X]) ^ r) fp_ext) (z % q),
          mul_comm (B.map φ)]
        simp [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub]
      rw [hmul1, hmul2]
      unfold shiftEval Polynomial.sum
      apply sum_congr rfl
      intro i _
      dsimp [fp_ext, fext]
      rw [Nat.mod_add_mod z q i]
    rw [hq_per]
    have hzq_lt : z % q < q := Nat.mod_lt z hq_pos
    have hmul : shiftEval Bp gp_ext (z % q) =
        shiftEval (((X - 1 : ℤ[X]) ^ r * B).map φ) (fun y ↦ φ (f y)) (z % q) := by
      have h1 : shiftEval Bp gp_ext (z % q) =
          shiftEval (((X - 1 : ℤ[X]) ^ r * B).map φ) fp_ext (z % q) := by
        dsimp [gp_ext, Bp]
        rw [← congrFun (shiftEval_mul (B.map φ) ((X - 1 : (ZMod p)[X]) ^ r) fp_ext) (z % q),
          mul_comm (B.map φ)]
        simp [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub]
      rw [h1]
      unfold shiftEval Polynomial.sum
      apply sum_congr rfl
      intro i hi
      have hi_le : i ≤ r + B.natDegree := by
        refine (Polynomial.le_natDegree_of_mem_supp i hi).trans ?_
        refine Polynomial.natDegree_map_le.trans ?_
        refine (Polynomial.natDegree_mul_le).trans ?_
        have hd1 : ((X - 1 : ℤ[X]) ^ r).natDegree ≤ r :=
          Polynomial.natDegree_pow_le.trans (by
            have hsub : (X - 1 : ℤ[X]).natDegree ≤ 1 :=
              (Polynomial.natDegree_sub_le _ _).trans (by simp)
            nlinarith)
        omega
      dsimp [fp_ext]
      rw [hext_cast (z % q + i) (by omega)]
    rw [hmul, ← map_shiftEval φ ((X - 1 : ℤ[X]) ^ r * B) f (z % q),
      hrec (z % q) (by omega), map_zero]
  have hP_ext_zero : ∀ z : ℕ, shiftEval Pper gp_ext z = 0 := by
    intro z
    rw [shiftEval_X_pow_sub_one]
    dsimp [gp_ext]
    rw [congrFun (shiftEval_X_sub_one_pow r fp_ext) (z + q),
      congrFun (shiftEval_X_sub_one_pow r fp_ext) z]
    exact sub_eq_zero.mpr (hper_diff r z)
  intro x hx
  have hgp0 : gp_ext x = 0 := by
    have h1 := congrFun (shiftEval_one gp_ext) x
    rw [← h1, ← show U * Bp + V * Pper = 1 from hbez,
      congrFun (shiftEval_add (U * Bp) (V * Pper) gp_ext) x]
    change shiftEval (U * Bp) gp_ext x + shiftEval (V * Pper) gp_ext x = 0
    rw [congrFun (shiftEval_mul U Bp gp_ext) x, congrFun (shiftEval_mul V Pper gp_ext) x,
      shiftEval_eq_zero_of_support U _ x (fun i _ ↦ hB_ext_zero (x + i)),
      shiftEval_eq_zero_of_support V _ x (fun j _ ↦ hP_ext_zero (x + j)), add_zero]
  have hcong : fwdDiff^[r] (fun y ↦ φ (f y)) x = gp_ext x := by
    dsimp [gp_ext]
    rw [congrFun (shiftEval_X_sub_one_pow r fp_ext) x]
    exact fwdDiff_iterate_congr r x (fun y _ hy2 ↦ hext_cast y (by omega))
  have hmap : φ (fwdDiff^[r] f x) = fwdDiff^[r] (fun y ↦ φ (f y)) x := by
    rw [← congrFun (shiftEval_X_sub_one_pow r f) x,
      ← congrFun (shiftEval_X_sub_one_pow r (fun y ↦ φ (f y))) x, map_shiftEval]
    simp [Polynomial.map_pow, Polynomial.map_sub]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact hmap.trans (hcong.trans hgp0)

/-! ## Section 3: `(r + 1) × (r + 1)` Hankel Minor Divisibility & CRT + Archimedean Rigidity -/

/-- `m × m` Hankel matrix `(f(x₀ + i + j))_{0 ≤ i, j < m}` rooted at `x₀`. -/
def hankelMatrix {R : Type*} (f : ℕ → R) (x₀ m : ℕ) : Matrix (Fin m) (Fin m) R :=
  fun i j ↦ f (x₀ + (i : ℕ) + (j : ℕ))

lemma fwdDiff_iterate_eq_signed_sum {R : Type*} [CommRing R] (f : ℕ → R) :
    ∀ (m y : ℕ),
      fwdDiff^[m] f y =
        ∑ k ∈ range (m + 1), (-1 : R) ^ (m - k) * (m.choose k : R) * f (y + k)
  | 0, y => by simp
  | m + 1, y => by
    rw [Function.iterate_succ_apply', fwdDiff_apply,
      fwdDiff_iterate_eq_signed_sum f m (y + 1), fwdDiff_iterate_eq_signed_sum f m y]
    rw [sum_range_succ (fun k ↦ (-1 : R) ^ (m - k) * (m.choose k : R) * f (y + 1 + k)) m]
    rw [sum_range_succ' (fun k ↦ (-1 : R) ^ (m - k) * (m.choose k : R) * f (y + k)) m]
    rw [sum_range_succ'
      (fun k ↦ (-1 : R) ^ (m + 1 - k) * ((m + 1).choose k : R) * f (y + k)) (m + 1)]
    rw [sum_range_succ
      (fun k ↦ (-1 : R) ^ (m + 1 - (k + 1)) * ((m + 1).choose (k + 1) : R) * f (y + (k + 1))) m]
    simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_zero,
      Nat.choose_zero_right, add_zero]
    have hmid :
        (∑ k ∈ range m, (-1 : R) ^ (m - k) * (m.choose k : R) * f (y + 1 + k)) -
          ∑ k ∈ range m, (-1 : R) ^ (m - (k + 1)) * (m.choose (k + 1) : R) * f (y + (k + 1)) =
        ∑ k ∈ range m,
          (-1 : R) ^ (m + 1 - (k + 1)) * ((m + 1).choose (k + 1) : R) * f (y + (k + 1)) := by
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro k hk
      have hkm : k < m := mem_range.mp hk
      have hexp : m - k = (m - (k + 1)) + 1 := by omega
      have hexp2 : m + 1 - (k + 1) = m - k := by omega
      rw [hexp2, hexp, pow_succ, Nat.choose_succ_succ m k]
      have hpos : y + 1 + k = y + (k + 1) := by omega
      rw [hpos]
      push_cast
      ring
    have hpow_succ : (-1 : R) ^ (m + 1) = -((-1 : R) ^ m) := by
      rw [pow_succ]
      ring
    have hy1 : y + 1 + m = y + (m + 1) := by omega
    rw [hy1, hpow_succ]
    linear_combination hmid

/-- Unitriangular signed binomial row-reduction matrix transforming `hankelMatrix f x₀ (r + 1)`
into forward-difference rows `(Δ^i f)(x₀ + j)`. -/
def binomDiffMatrix (R : Type*) [CommRing R] (r : ℕ) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) R :=
  fun i k ↦
    if (k : ℕ) ≤ (i : ℕ) then
      (-1 : R) ^ ((i : ℕ) - (k : ℕ)) * ((i : ℕ).choose (k : ℕ) : R)
    else 0

lemma binomDiffMatrix_det (R : Type*) [CommRing R] (r : ℕ) :
    (binomDiffMatrix R r).det = 1 := by
  have htri : (binomDiffMatrix R r).IsLowerTriangular := by
    intro i j hij
    have hlt : (i : ℕ) < (j : ℕ) := hij
    unfold binomDiffMatrix
    split_ifs with h
    · omega
    · rfl
  rw [Matrix.det_of_isLowerTriangular (binomDiffMatrix R r) htri]
  apply Finset.prod_eq_one
  intro i _
  unfold binomDiffMatrix
  simp

lemma binomDiffMatrix_mul_hankel_last {R : Type*} [CommRing R] (f : ℕ → R) (x₀ r : ℕ)
    (j : Fin (r + 1)) :
    (binomDiffMatrix R r * hankelMatrix f x₀ (r + 1)) (Fin.last r) j =
      fwdDiff^[r] f (x₀ + (j : ℕ)) := by
  rw [Matrix.mul_apply, fwdDiff_iterate_eq_signed_sum f r (x₀ + (j : ℕ))]
  have hsum :
      (∑ k : Fin (r + 1),
        binomDiffMatrix R r (Fin.last r) k * hankelMatrix f x₀ (r + 1) k j) =
      ∑ k : Fin (r + 1),
        (if (k : ℕ) ≤ r then (-1 : R) ^ (r - (k : ℕ)) * (r.choose (k : ℕ) : R) else 0) *
          f (x₀ + (k : ℕ) + (j : ℕ)) := by
    apply sum_congr rfl
    intro k _
    unfold binomDiffMatrix hankelMatrix
    simp only [Fin.val_last]
  rw [hsum, Fin.sum_univ_eq_sum_range
    (fun k ↦ (if k ≤ r then (-1 : R) ^ (r - k) * (r.choose k : R) else 0) *
      f (x₀ + k + (j : ℕ))) (r + 1)]
  apply sum_congr rfl
  intro k hk
  have hkr : k ≤ r := by simp at hk; omega
  simp only [hkr, ↓reduceIte]
  have hpos : x₀ + k + (j : ℕ) = x₀ + (j : ℕ) + k := by omega
  rw [hpos]

lemma hankel_det_eq_zero_of_fwdDiff_zero {R : Type*} [CommRing R] (f : ℕ → R) (x₀ r : ℕ)
    (h : ∀ j ≤ r, fwdDiff^[r] f (x₀ + j) = 0) :
    (hankelMatrix f x₀ (r + 1)).det = 0 := by
  have hprod : (binomDiffMatrix R r * hankelMatrix f x₀ (r + 1)).det = 0 := by
    apply Matrix.det_eq_zero_of_row_eq_zero (Fin.last r)
    intro j
    rw [binomDiffMatrix_mul_hankel_last]
    exact h (j : ℕ) (Fin.is_le j)
  rw [Matrix.det_mul, binomDiffMatrix_det, one_mul] at hprod
  exact hprod

/-- **Mod-`p` Hankel Minor Divisibility (Roadmap #1, Prop. 1.2b):**
Under the hypotheses of `period_collapse`, `(p : ℤ)` divides every contiguous `(r + 1) × (r + 1)`
Hankel minor `(hankelMatrix f x₀ (r + 1)).det` supported in the overlap window
`x₀ + 2 * r + B.natDegree + p^k ≤ N + 1`. -/
theorem hankel_minor_dvd {f : ℕ → ℤ} {B : ℤ[X]} {r p k N x₀ : ℕ} [Fact p.Prime]
    (hrec : ∀ y, y + r + B.natDegree ≤ N → shiftEval ((X - 1 : ℤ[X]) ^ r * B) f y = 0)
    (hper : ∀ y, y + p ^ k ≤ N → (p : ℤ) ∣ (f (y + p ^ k) - f y))
    (hB1 : ¬ (p : ℤ) ∣ B.eval 1)
    (hx₀ : x₀ + 2 * r + B.natDegree + p ^ k ≤ N + 1) :
    (p : ℤ) ∣ (hankelMatrix f x₀ (r + 1)).det := by
  have hcol := period_collapse hrec hper hB1
  let φ : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  let fp : ℕ → ZMod p := fun y ↦ φ (f y)
  have hmat : φ.mapMatrix (hankelMatrix f x₀ (r + 1)) = hankelMatrix fp x₀ (r + 1) := rfl
  have hdet0 : (hankelMatrix fp x₀ (r + 1)).det = 0 := by
    apply hankel_det_eq_zero_of_fwdDiff_zero
    intro j hj
    have hdvd : (p : ℤ) ∣ fwdDiff^[r] f (x₀ + j) := hcol (x₀ + j) (by omega)
    have hmap : φ (fwdDiff^[r] f (x₀ + j)) = fwdDiff^[r] fp (x₀ + j) := by
      rw [← congrFun (shiftEval_X_sub_one_pow r f) (x₀ + j),
        ← congrFun (shiftEval_X_sub_one_pow r fp) (x₀ + j), map_shiftEval]
      simp [fp, Polynomial.map_pow, Polynomial.map_sub]
    rw [← hmap]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  change φ (hankelMatrix f x₀ (r + 1)).det = 0
  rw [RingHom.map_det, hmat, hdet0]

lemma prod_primes_dvd_of_forall_dvd (S : Finset ℕ) (hprime : ∀ p ∈ S, p.Prime)
    {z : ℤ} (hdvd : ∀ p ∈ S, (p : ℤ) ∣ z) :
    (∏ p ∈ S, (p : ℤ)) ∣ z := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p s hp_not ih =>
    rw [prod_insert hp_not]
    have hp : p.Prime := hprime p (mem_insert_self p s)
    have hs_prime : ∀ q ∈ s, q.Prime := fun q hq ↦ hprime q (mem_insert_of_mem hq)
    have hs_dvd : (∏ q ∈ s, (q : ℤ)) ∣ z :=
      ih hs_prime (fun q hq ↦ hdvd q (mem_insert_of_mem hq))
    have hp_dvd : (p : ℤ) ∣ z := hdvd p (mem_insert_self p s)
    have hcop_nat : Nat.Coprime p (∏ q ∈ s, q) := by
      apply Nat.Coprime.prod_right
      intro q hq
      have hq_prime : q.Prime := hs_prime q hq
      have hne : p ≠ q := fun heq ↦ hp_not (heq ▸ hq)
      exact (hp.coprime_iff_not_dvd).mpr fun hdiv ↦
        hne ((Nat.dvd_prime hq_prime).mp hdiv |>.resolve_left hp.ne_one)
    have hcop_int : IsCoprime (p : ℤ) (∏ q ∈ s, (q : ℤ)) := by
      rw [← Nat.cast_prod]
      exact Nat.Coprime.isCoprime hcop_nat
    exact hcop_int.mul_dvd hp_dvd hs_dvd

/-- **CRT + Archimedean Finite Polynomial Rigidity Bootstrap (Roadmap #1, Cor. 1.3):**
Given a finite set `S` of primes `p ∤ B(1)` at which `f` has mod-`p` period `p^(k p)` on
`{0, ..., N}` and `(X - 1)^r * B` annihilates `f`, if `|fwdDiff^[r] f x| < ∏ p ∈ S, p` on a
subwindow `{0, ..., N'}` satisfying `N' + B.natDegree + p^(k p) ≤ N + 1` for all `p ∈ S`, then
`fwdDiff^[r] f = 0`, every `(r + 1) × (r + 1)` Hankel minor on `{0, ..., N'}` vanishes, and `f`
equals its degree-`< r` Newton polynomial on `{0, ..., N'}`. -/
theorem crt_rigidity {f : ℕ → ℤ} {B : ℤ[X]} {r N N' : ℕ} (S : Finset ℕ) (k : ℕ → ℕ)
    (hrec : ∀ y, y + r + B.natDegree ≤ N → shiftEval ((X - 1 : ℤ[X]) ^ r * B) f y = 0)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ (p : ℤ) ∣ B.eval 1)
    (hper : ∀ p ∈ S, ∀ y, y + p ^ (k p) ≤ N → (p : ℤ) ∣ (f (y + p ^ (k p)) - f y))
    (hwin : ∀ p ∈ S, N' + B.natDegree + p ^ (k p) ≤ N + 1)
    (harch : ∀ x, x + r ≤ N' → |fwdDiff^[r] f x| < ∏ p ∈ S, (p : ℤ)) :
    (∀ x, x + r ≤ N' → fwdDiff^[r] f x = 0) ∧
      (∀ x₀, x₀ + 2 * r ≤ N' → (hankelMatrix f x₀ (r + 1)).det = 0) ∧
      (∀ x ≤ N', f x = newtonPoly f r x) := by
  have hzero : ∀ x, x + r ≤ N' → fwdDiff^[r] f x = 0 := by
    intro x hx
    have hdvd_all : ∀ p ∈ S, (p : ℤ) ∣ fwdDiff^[r] f x := by
      intro p hpS
      have : Fact p.Prime := ⟨(hS p hpS).1⟩
      have hw := hwin p hpS
      exact period_collapse hrec (hper p hpS) (hS p hpS).2 x (by omega)
    have hprod_dvd : (∏ p ∈ S, (p : ℤ)) ∣ fwdDiff^[r] f x :=
      prod_primes_dvd_of_forall_dvd S (fun p hp ↦ (hS p hp).1) hdvd_all
    exact Int.eq_zero_of_abs_lt_dvd hprod_dvd (harch x hx)
  refine ⟨hzero, ?_, (finite_poly_iff f r N').mp hzero⟩
  intro x₀ hx₀
  exact hankel_det_eq_zero_of_fwdDiff_zero f x₀ r (fun j hj ↦ hzero (x₀ + j) (by omega))

/-! ## Section 4: Rational Lower-Bound Certificate for `λ_mat(2) > 0.483213 > √2 / 3` -/

/-- `2 × 2` split-block matrix recurrence volume numerator
`V₂(s) = (2 / (3 s)) * (1 + 1 / √2 - 2 * (1 - s / 2)^(3 / 2))`. -/
noncomputable def matVolume2 (s : ℝ) : ℝ :=
  (2 / (3 * s)) * (1 + 1 / Real.sqrt 2 - 2 * (1 - s / 2) ^ ((3 : ℝ) / 2))

/-- `2 × 2` split-block matrix recurrence rigidity objective `Φ_mat(s) = V₂(s) / √(1 + s)`. -/
noncomputable def matRecurrenceObj (s : ℝ) : ℝ :=
  matVolume2 s / Real.sqrt (1 + s)

/-- **Certified `2 × 2` Split-Block Matrix Recurrence Threshold (Roadmap #1, Prop. 1.4):**
At the rational parameter `s₀ = 1056 / 1369 ∈ (2 / 3, 1)` (where `1 - s₀ / 2 = (29 / 37)^2`),
`matRecurrenceObj s₀ > 483213 / 1000000 > √2 / 3`. -/
theorem lambda_mat_two_gt :
    ∃ s₀ : ℝ, 2 / 3 < s₀ ∧ s₀ < 1 ∧
      (483213 : ℝ) / 1000000 < matRecurrenceObj s₀ ∧
      Real.sqrt 2 / 3 < (483213 : ℝ) / 1000000 := by
  refine ⟨(1056 : ℝ) / 1369, by norm_num, by norm_num, ?_, ?_⟩
  · unfold matRecurrenceObj matVolume2
    have h1ms : (1 : ℝ) - (1056 : ℝ) / 1369 / 2 = ((29 : ℝ) / 37) ^ 2 := by norm_num
    have hrpow : (((29 : ℝ) / 37) ^ 2) ^ ((3 : ℝ) / 2) = ((29 : ℝ) / 37) ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast ((29 : ℝ) / 37) 2,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 29 / 37)]
      norm_num
    rw [h1ms, hrpow]
    have hsqrt2_gt : (14142135 : ℝ) / 10000000 < Real.sqrt 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 14142135 / 10000000)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hinv_sqrt2 : (1 : ℝ) / Real.sqrt 2 = Real.sqrt 2 / 2 := by
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp
      linarith
    rw [hinv_sqrt2]
    have h1ps : (1 : ℝ) + (1056 : ℝ) / 1369 = (2425 : ℝ) / (37 ^ 2) := by norm_num
    have hsqrt1ps : Real.sqrt ((1 : ℝ) + (1056 : ℝ) / 1369) <
        (492442891 : ℝ) / 370000000 := by
      rw [h1ps, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 492442891 / 370000000)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hsqrt1ps_pos : 0 < Real.sqrt ((1 : ℝ) + (1056 : ℝ) / 1369) :=
      Real.sqrt_pos.mpr (by norm_num)
    have hnum_gt :
        (2 : ℝ) / (3 * ((1056 : ℝ) / 1369)) *
          (1 + (14142135 : ℝ) / 10000000 / 2 - 2 * ((29 : ℝ) / 37) ^ (3 : ℕ)) <
        (2 : ℝ) / (3 * ((1056 : ℝ) / 1369)) *
          (1 + Real.sqrt 2 / 2 - 2 * ((29 : ℝ) / 37) ^ (3 : ℕ)) := by
      nlinarith
    have hrat :
        (483213 : ℝ) / 1000000 * ((492442891 : ℝ) / 370000000) <
        (2 : ℝ) / (3 * ((1056 : ℝ) / 1369)) *
          (1 + (14142135 : ℝ) / 10000000 / 2 - 2 * ((29 : ℝ) / 37) ^ (3 : ℕ)) := by
      norm_num
    rw [lt_div_iff₀ hsqrt1ps_pos]
    nlinarith [hsqrt1ps, hsqrt1ps_pos, hnum_gt, hrat]
  · have hsqrt2_lt : Real.sqrt 2 < (1414214 : ℝ) / 1000000 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1414214 / 1000000)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith

end ArithmeticJets.HankelRigidity
