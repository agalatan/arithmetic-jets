/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.Ideal.Operations

/-!
# Continuous-Frobenius No-Go Theorems & Perfect Monoid-Algebra Infinitesimal Collapse

Formalizes both obstructions from `Frobenius-legs` §2 without unproved hypotheses:

1. **Prime-Power Root No-Go, Polynomial Composition No-Go, & Uniformizer Leading-Order No-Go:**
   - `pow_eq_prime_iff` and `not_exists_pow_eq_prime_of_two_le`: `a ^ m = p ↔ a = p ∧ m = 1`
     for every prime `p`.
   - `polyCompIter_natDegree_eq_pow` and `not_exists_polyCompIter_eq_X_pow_prime`: no polynomial
     `f ∈ (ZMod p)[X]` (or over any integral domain) satisfies `f^[n] = X ^ p` for `n ≥ 2`.
   - `UniformizerLead`, `HasUniformizerLead.comp`, `HasUniformizerLead.iter`, and
     `not_exists_hasUniformizerLead_iter_eq_X_pow_prime`: origin-fixing formal uniformizer maps
     multiply leading orders under composition, ruling out `n`-th roots of order `p` for `n ≥ 2`.

2. **Smooth Rational-Orbit Theorem (`Frobenius-legs` §2 Theorem 2.1):**
   - `PointedCurveEndoModel`, `RootFrobeniusWitness`, `orbit_minimal_period_eq`,
     `orbit_fin_injective`, `orbit_image_card_eq`, `root_degree_le_card`, and
     `not_exists_rootFrobeniusWitness_of_card_lt`: any `n`-th root `ψ` of `frob` with
     multiplicative fixed-point uniformizer order forces minimal orbit period `n` at `P`, hence
     `n ≤ Fintype.card S` on any finite locus `S`.

3. **`p`-Divisible Monoid-Algebra Perfection & Infinitesimal Neighborhood Collapse:**
   - `addMonoidAlgebra_frobenius_surjective` and `addMonoidAlgebra_frobenius_bijective`,
     instantiated for `NNReal` (`ℝ≥0`) and `NNRat` (`ℚ≥0`).
   - `radical_ideal_sq_eq_self`, `radical_ideal_pow_eq_self`, `radical_ideal_iInf_pow_eq_self`,
     and `nnreal_monoidAlgebra_radical_ideal_pow_eq_self`: every radical ideal in a perfect
     characteristic-`p` ring satisfies `I ^ k = I` for all `k ≥ 1`, collapsing ordinary algebraic
     infinitesimal neighborhoods, contrasted with `polynomial_span_X_isRadical_and_sq_ne` on
     `(ZMod p)[X]`.
-/

@[expose] public section

namespace ArithmeticJets.ContinuousFrobeniusNoGo

open scoped Classical

/-! ## Section 1: Prime-Power Root No-Go & Polynomial Composition No-Go -/

/-- A natural power `a ^ m` equals a prime `p` iff `a = p` and `m = 1`. -/
theorem pow_eq_prime_iff {p a m : ℕ} (hp : p.Prime) :
    a ^ m = p ↔ a = p ∧ m = 1 := by
  constructor
  · intro h
    have hm_ne0 : m ≠ 0 := by
      intro hm0
      subst hm0
      rw [pow_zero] at h
      exact hp.ne_one h.symm
    have ha_dvd : a ∣ p := by
      rcases Nat.exists_eq_succ_of_ne_zero hm_ne0 with ⟨k, rfl⟩
      exact ⟨a ^ k, by rw [← h, pow_succ']⟩
    rcases (Nat.dvd_prime hp).mp ha_dvd with ha1 | hap
    · rw [ha1, one_pow] at h
      exact absurd h.symm hp.ne_one
    · refine ⟨hap, ?_⟩
      rw [hap] at h
      by_contra hm1
      have hm2 : 2 ≤ m := by omega
      have hlt : p ^ 1 < p ^ m := Nat.pow_lt_pow_right hp.one_lt (by omega)
      rw [pow_one, h] at hlt
      exact lt_irrefl p hlt
  · rintro ⟨rfl, rfl⟩
    exact pow_one a

/-- No natural number `a` satisfies `a ^ m = p` for a prime `p` and exponent `m ≥ 2`. -/
theorem not_exists_pow_eq_prime_of_two_le {p m : ℕ} (hp : p.Prime) (hm : 2 ≤ m) :
    ¬ ∃ a : ℕ, a ^ m = p := by
  rintro ⟨a, ha⟩
  have hm1 := ((pow_eq_prime_iff hp).mp ha).2
  omega

/-- `n`-fold polynomial composition `polyCompIter f n`
(`0 ↦ X`, `k + 1 ↦ (polyCompIter f k).comp f`). -/
noncomputable def polyCompIter {R : Type*} [Semiring R] (f : Polynomial R) : ℕ → Polynomial R
  | 0 => Polynomial.X
  | k + 1 => (polyCompIter f k).comp f

/-- Base case `polyCompIter f 0 = X`. -/
@[simp]
theorem polyCompIter_zero {R : Type*} [Semiring R] (f : Polynomial R) :
    polyCompIter f 0 = Polynomial.X :=
  rfl

/-- Step case `polyCompIter f (k + 1) = (polyCompIter f k).comp f`. -/
@[simp]
theorem polyCompIter_succ {R : Type*} [Semiring R] (f : Polynomial R) (k : ℕ) :
    polyCompIter f (k + 1) = (polyCompIter f k).comp f :=
  rfl

/-- First iterate `polyCompIter f 1 = f`. -/
@[simp]
theorem polyCompIter_one {R : Type*} [Semiring R] (f : Polynomial R) :
    polyCompIter f 1 = f := by
  simp [polyCompIter]

/-- Additivity of composition iteration:
`polyCompIter f (m + n) = (polyCompIter f m).comp (polyCompIter f n)`. -/
theorem polyCompIter_add {R : Type*} [CommSemiring R] (f : Polynomial R) (m n : ℕ) :
    polyCompIter f (m + n) = (polyCompIter f m).comp (polyCompIter f n) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [← Nat.add_assoc, polyCompIter_succ, ih, polyCompIter_succ, Polynomial.comp_assoc]

/-- Multiplicativity of composition iteration:
`polyCompIter f (m * n) = polyCompIter (polyCompIter f n) m`. -/
theorem polyCompIter_mul {R : Type*} [CommSemiring R] (f : Polynomial R) (m n : ℕ) :
    polyCompIter f (m * n) = polyCompIter (polyCompIter f n) m := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Nat.succ_mul, polyCompIter_add, ih, polyCompIter_succ]

/-- Over any integral domain `R`, `(polyCompIter f m).natDegree = f.natDegree ^ m`. -/
theorem polyCompIter_natDegree_eq_pow {R : Type*} [CommRing R] [IsDomain R]
    (f : Polynomial R) (m : ℕ) :
    (polyCompIter f m).natDegree = f.natDegree ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [polyCompIter_succ, Polynomial.natDegree_comp, ih, pow_succ]

/-- Over any integral domain `R`, no polynomial `f : Polynomial R` has `n`-fold composition
equal to `X ^ p` for prime `p` and `n ≥ 2`. -/
theorem not_exists_polyCompIter_eq_X_pow_prime_domain {R : Type*} [CommRing R] [IsDomain R]
    {p n : ℕ} (hp : p.Prime) (hn : 2 ≤ n) :
    ¬ ∃ f : Polynomial R, polyCompIter f n = Polynomial.X ^ p := by
  rintro ⟨f, hf⟩
  have hdeg := congrArg Polynomial.natDegree hf
  rw [polyCompIter_natDegree_eq_pow, Polynomial.natDegree_X_pow] at hdeg
  exact not_exists_pow_eq_prime_of_two_le hp hn ⟨f.natDegree, hdeg⟩

/-- **Polynomial Fractional-Frobenius No-Go over `ZMod p`:**
For every prime `p` and `n ≥ 2`, no polynomial `f : (ZMod p)[X]` satisfies
`polyCompIter f n = X ^ p`. -/
theorem not_exists_polyCompIter_eq_X_pow_prime {p n : ℕ} [Fact p.Prime] (hn : 2 ≤ n) :
    ¬ ∃ f : Polynomial (ZMod p), polyCompIter f n = Polynomial.X ^ p :=
  not_exists_polyCompIter_eq_X_pow_prime_domain (Fact.out : p.Prime) hn

/-! ## Section 2: Origin-Fixing Formal Uniformizer Jets & Composition No-Go -/

/-- Leading uniformizer data `(a, u)` of an origin-fixing formal map `u * X ^ a + O(X ^ (a + 1))`
with `a ≥ 1` and `u ∈ Rˣ`. -/
structure UniformizerLead (R : Type*) [CommRing R] where
  ord : ℕ
  ord_pos : 1 ≤ ord
  unit : Rˣ

/-- Identity uniformizer leading term `(1, 1)`. -/
def UniformizerLead.id (R : Type*) [CommRing R] : UniformizerLead R :=
  ⟨1, le_rfl, 1⟩

/-- Composition of leading uniformizer data: `(a₁, u₁) ∘ (a₂, u₂) = (a₁ * a₂, u₁ * u₂ ^ a₁)`. -/
def UniformizerLead.comp {R : Type*} [CommRing R]
    (f g : UniformizerLead R) : UniformizerLead R :=
  ⟨f.ord * g.ord, Nat.mul_pos f.ord_pos g.ord_pos, f.unit * g.unit ^ f.ord⟩

/-- `n`-fold iteration of leading uniformizer data. -/
def UniformizerLead.iter {R : Type*} [CommRing R]
    (f : UniformizerLead R) : ℕ → UniformizerLead R
  | 0 => UniformizerLead.id R
  | k + 1 => UniformizerLead.comp (f.iter k) f

/-- Order of the `n`-th iterate of `f : UniformizerLead R` is `f.ord ^ n`. -/
theorem UniformizerLead.iter_ord {R : Type*} [CommRing R]
    (f : UniformizerLead R) (n : ℕ) :
    (f.iter n).ord = f.ord ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [UniformizerLead.iter, UniformizerLead.comp, ih, pow_succ]

/-- No origin-fixing formal uniformizer map has `n`-th iterate of prime order `p` for `n ≥ 2`. -/
theorem UniformizerLead.not_exists_iter_ord_eq_prime {R : Type*} [CommRing R]
    {p n : ℕ} (hp : p.Prime) (hn : 2 ≤ n) :
    ¬ ∃ f : UniformizerLead R, (f.iter n).ord = p := by
  rintro ⟨f, hf⟩
  rw [UniformizerLead.iter_ord] at hf
  exact not_exists_pow_eq_prime_of_two_le hp hn ⟨f.ord, hf⟩

/-- A polynomial `f : Polynomial R` has leading uniformizer data `L = (a, u)` if
`f = C u * X ^ a + X ^ (a + 1) * h` for some `h : Polynomial R`. -/
def HasUniformizerLead {R : Type*} [CommRing R] (f : Polynomial R) (L : UniformizerLead R) : Prop :=
  ∃ h : Polynomial R,
    f = Polynomial.C (L.unit : R) * Polynomial.X ^ L.ord + Polynomial.X ^ (L.ord + 1) * h

/-- `X` has leading uniformizer data `UniformizerLead.id R`. -/
theorem hasUniformizerLead_X (R : Type*) [CommRing R] :
    HasUniformizerLead (Polynomial.X : Polynomial R) (UniformizerLead.id R) :=
  ⟨0, by simp [UniformizerLead.id]⟩

/-- `X ^ m` (`1 ≤ m`) has leading uniformizer data `(m, 1)`. -/
theorem hasUniformizerLead_X_pow {R : Type*} [CommRing R] {m : ℕ} (hm : 1 ≤ m) :
    HasUniformizerLead ((Polynomial.X : Polynomial R) ^ m) ⟨m, hm, 1⟩ :=
  ⟨0, by simp⟩

/-- Helper: `(C u + X * h) ^ a = C (u ^ a) + X * q` for some `q : Polynomial R`. -/
lemma C_add_X_mul_pow {R : Type*} [CommRing R] (u : R) (h : Polynomial R) (a : ℕ) :
    ∃ q : Polynomial R,
      (Polynomial.C u + Polynomial.X * h) ^ a = Polynomial.C (u ^ a) + Polynomial.X * q := by
  induction a with
  | zero => exact ⟨0, by simp⟩
  | succ a ih =>
      rcases ih with ⟨q, hq⟩
      refine ⟨Polynomial.C u * q + h * Polynomial.C (u ^ a) + Polynomial.X * h * q, ?_⟩
      rw [pow_succ', hq, pow_succ', map_mul]
      ring

/-- Polynomial composition preserves `HasUniformizerLead` with `L₁.comp L₂`. -/
theorem HasUniformizerLead.comp {R : Type*} [CommRing R]
    {f g : Polynomial R} {L₁ L₂ : UniformizerLead R}
    (hf : HasUniformizerLead f L₁) (hg : HasUniformizerLead g L₂) :
    HasUniformizerLead (f.comp g) (L₁.comp L₂) := by
  rcases hf with ⟨h₁, rfl⟩
  rcases hg with ⟨h₂, rfl⟩
  set a₁ := L₁.ord
  set a₂ := L₂.ord
  set u₁ : R := (L₁.unit : R)
  set u₂ : R := (L₂.unit : R)
  have hg_fac :
      Polynomial.C u₂ * Polynomial.X ^ a₂ + Polynomial.X ^ (a₂ + 1) * h₂ =
        Polynomial.X ^ a₂ * (Polynomial.C u₂ + Polynomial.X * h₂) := by
    rw [pow_succ]
    ring
  rw [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
    Polynomial.X_comp, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp, hg_fac,
    mul_pow, mul_pow, ← pow_mul, ← pow_mul]
  rcases C_add_X_mul_pow u₂ h₂ a₁ with ⟨q, hq⟩
  rw [hq]
  have hpow_split :
      (Polynomial.X : Polynomial R) ^ (a₂ * (a₁ + 1)) =
        Polynomial.X ^ (a₁ * a₂ + 1) * Polynomial.X ^ (a₂ - 1) := by
    rw [← pow_add]
    congr 1
    have ha₂ : 1 ≤ a₂ := L₂.ord_pos
    have : a₂ * (a₁ + 1) = a₁ * a₂ + a₂ := by ring
    omega
  rw [hpow_split]
  refine ⟨Polynomial.C u₁ * q +
      Polynomial.X ^ (a₂ - 1) * (Polynomial.C u₂ + Polynomial.X * h₂) ^ (a₁ + 1) *
        h₁.comp (Polynomial.X ^ a₂ * (Polynomial.C u₂ + Polynomial.X * h₂)), ?_⟩
  have hord : a₂ * a₁ = a₁ * a₂ := Nat.mul_comm a₂ a₁
  have hunit : ((L₁.comp L₂).unit : R) = u₁ * u₂ ^ a₁ := by
    simp [UniformizerLead.comp, u₁, u₂, a₁]
  change Polynomial.C u₁ *
        (Polynomial.X ^ (a₂ * a₁) * (Polynomial.C (u₂ ^ a₁) + Polynomial.X * q)) +
      Polynomial.X ^ (a₁ * a₂ + 1) * Polynomial.X ^ (a₂ - 1) *
        (Polynomial.C u₂ + Polynomial.X * h₂) ^ (a₁ + 1) *
        h₁.comp (Polynomial.X ^ a₂ * (Polynomial.C u₂ + Polynomial.X * h₂)) =
    Polynomial.C ((L₁.comp L₂).unit : R) * Polynomial.X ^ (a₁ * a₂) +
      Polynomial.X ^ (a₁ * a₂ + 1) * _
  rw [hord, hunit, map_mul, pow_succ]
  ring

/-- `n`-fold polynomial composition preserves `HasUniformizerLead` with `L.iter n`. -/
theorem HasUniformizerLead.iter {R : Type*} [CommRing R]
    {f : Polynomial R} {L : UniformizerLead R} (hf : HasUniformizerLead f L) (n : ℕ) :
    HasUniformizerLead (polyCompIter f n) (L.iter n) := by
  induction n with
  | zero => exact hasUniformizerLead_X R
  | succ n ih => exact ih.comp hf

/-- Over any nontrivial ring `R`, the leading uniformizer order of `f` is uniquely determined. -/
theorem HasUniformizerLead.ord_eq {R : Type*} [CommRing R] [Nontrivial R]
    {f : Polynomial R} {L₁ L₂ : UniformizerLead R}
    (h₁ : HasUniformizerLead f L₁) (h₂ : HasUniformizerLead f L₂) :
    L₁.ord = L₂.ord := by
  have hcoeff_lt : ∀ {L : UniformizerLead R}, HasUniformizerLead f L →
      ∀ k < L.ord, f.coeff k = 0 := by
    rintro L ⟨h, rfl⟩ k hk
    have hne : k ≠ L.ord := ne_of_lt hk
    have hnle : ¬ L.ord + 1 ≤ k := by omega
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X_pow_mul']
    simp only [hne, hnle, ↓reduceIte, mul_zero, add_zero]
  have hcoeff_eq : ∀ {L : UniformizerLead R}, HasUniformizerLead f L →
      f.coeff L.ord = (L.unit : R) := by
    rintro L ⟨h, rfl⟩
    have hnle : ¬ L.ord + 1 ≤ L.ord := by omega
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X_pow_mul']
    simp only [hnle, ↓reduceIte, mul_one, add_zero]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h0 := hcoeff_lt h₂ L₁.ord hlt
    rw [hcoeff_eq h₁] at h0
    exact L₁.unit.ne_zero h0
  · have h0 := hcoeff_lt h₁ L₂.ord hgt
    rw [hcoeff_eq h₂] at h0
    exact L₂.unit.ne_zero h0

/-- No polynomial with leading uniformizer data over a nontrivial ring `R` satisfies
`polyCompIter f n = X ^ p` for prime `p` and `n ≥ 2`. -/
theorem not_exists_hasUniformizerLead_iter_eq_X_pow_prime {R : Type*} [CommRing R] [Nontrivial R]
    {p n : ℕ} (hp : p.Prime) (hn : 2 ≤ n) :
    ¬ ∃ (f : Polynomial R) (L : UniformizerLead R),
        HasUniformizerLead f L ∧ polyCompIter f n = Polynomial.X ^ p := by
  rintro ⟨f, L, hf, hiter⟩
  have h1 : HasUniformizerLead (polyCompIter f n) (L.iter n) := hf.iter n
  rw [hiter] at h1
  have h2 : HasUniformizerLead ((Polynomial.X : Polynomial R) ^ p) ⟨p, hp.one_lt.le, 1⟩ :=
    hasUniformizerLead_X_pow hp.one_lt.le
  have hord : (L.iter n).ord = p := h1.ord_eq h2
  exact UniformizerLead.not_exists_iter_ord_eq_prime hp hn ⟨L, hord⟩

/-! ## Section 3: Smooth Rational-Orbit Theorem (`Frobenius-legs` §2 Theorem 2.1) -/

/-- If `f^[k] x = x`, then `f^[m * k] x = x` for every `m : ℕ`. -/
theorem iterate_fix_mul {α : Type*} (f : α → α) {x : α} {k : ℕ}
    (h : f^[k] x = x) (m : ℕ) :
    f^[m * k] x = x := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Nat.succ_mul, Function.iterate_add_apply, h, ih]

/-- If `f^[a] x = x` and `f^[b] x = x`, then `f^[Nat.gcd a b] x = x`. -/
theorem iterate_fix_gcd {α : Type*} (f : α → α) {x : α} :
    ∀ a b : ℕ, f^[a] x = x → f^[b] x = x → f^[Nat.gcd a b] x = x := by
  intro a b
  induction hsum : a + b using Nat.strong_induction_on generalizing a b with
  | ind s ih =>
      intro ha hb
      by_cases ha0 : a = 0
      · subst ha0; simpa using hb
      · by_cases hb0 : b = 0
        · subst hb0; simpa using ha
        · rcases le_total a b with hab | hba
          · have hsub : f^[b - a] x = x := by
              have h1 : f^[b - a] (f^[a] x) = f^[b] x := by
                rw [← Function.iterate_add_apply, Nat.sub_add_cancel hab]
              rwa [ha, hb] at h1
            have hlt : a + (b - a) < s := by omega
            have hgcd : Nat.gcd a b = Nat.gcd a (b - a) := by
              rw [Nat.gcd_comm, ← Nat.gcd_sub_self_left hab, Nat.gcd_comm]
            rw [hgcd]
            exact ih (a + (b - a)) hlt a (b - a) rfl ha hsub
          · have hsub : f^[a - b] x = x := by
              have h1 : f^[a - b] (f^[b] x) = f^[a] x := by
                rw [← Function.iterate_add_apply, Nat.sub_add_cancel hba]
              rwa [hb, ha] at h1
            have hlt : (a - b) + b < s := by omega
            have hgcd : Nat.gcd a b = Nat.gcd (a - b) b :=
              (Nat.gcd_sub_self_left hba).symm
            rw [hgcd]
            exact ih ((a - b) + b) hlt (a - b) b rfl hsub hb

/-- A pointed locus `(S, P)` equipped with a Frobenius endomorphism `frob` fixing `P`. -/
structure PointedCurveEndoModel (S : Type*) (p : ℕ) where
  P : S
  frob : S → S
  frob_fix : frob P = P

/-- Witness that `ψ : S → S` is an `n`-th compositional root of `M.frob` equipped with a
multiplicative local uniformizer order at every fixing iterate of `M.P`. -/
structure RootFrobeniusWitness {S : Type*} {p : ℕ}
    (M : PointedCurveEndoModel S p) (ψ : S → S) (n : ℕ) where
  iter_eq_frob : ψ^[n] = M.frob
  localOrder : ∀ {k : ℕ}, ψ^[k] M.P = M.P → ℕ
  localOrder_pos : ∀ {k : ℕ} (h : ψ^[k] M.P = M.P), 1 ≤ localOrder h
  localOrder_iterate_mul :
    ∀ {k : ℕ} (m : ℕ) (h : ψ^[k] M.P = M.P) (hm : ψ^[m * k] M.P = M.P),
      localOrder hm = (localOrder h) ^ m
  localOrder_frob : ∀ (hn : ψ^[n] M.P = M.P), localOrder hn = p

/-- **`Frobenius-legs` §2 Theorem 2.1 (Exact Minimal Period `n`):**
If `p` is prime, `1 ≤ n`, and `ψ` is an `n`-th root of `M.frob` with multiplicative local
uniformizer order, then no proper positive iterate `1 ≤ d < n` fixes `M.P`. -/
theorem orbit_minimal_period_eq {S : Type*} {p n : ℕ} {M : PointedCurveEndoModel S p}
    {ψ : S → S} (hp : p.Prime) (W : RootFrobeniusWitness M ψ n) :
    ∀ d : ℕ, 1 ≤ d → d < n → ψ^[d] M.P ≠ M.P := by
  intro d hd1 hdn hfix_d
  have hfix_n : ψ^[n] M.P = M.P := by
    rw [W.iter_eq_frob]
    exact M.frob_fix
  set g := Nat.gcd d n
  have hg_fix : ψ^[g] M.P = M.P := iterate_fix_gcd ψ d n hfix_d hfix_n
  have hg_dvd_d : g ∣ d := Nat.gcd_dvd_left d n
  have hg_dvd_n : g ∣ n := Nat.gcd_dvd_right d n
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left n hd1
  have hg_le_d : g ≤ d := Nat.le_of_dvd hd1 hg_dvd_d
  have hg_lt_n : g < n := lt_of_le_of_lt hg_le_d hdn
  rcases hg_dvd_n with ⟨m, hm⟩
  have hm_mul : m * g = n := by rw [Nat.mul_comm, ← hm]
  have hm_ge2 : 2 ≤ m := by
    by_contra hm_lt
    have hm1 : m ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm1 with rfl | rfl
    · omega
    · omega
  have hfix_mg : ψ^[m * g] M.P = M.P := by rwa [hm_mul]
  have hord_eq : W.localOrder hfix_mg = (W.localOrder hg_fix) ^ m :=
    W.localOrder_iterate_mul m hg_fix hfix_mg
  have hord_p : W.localOrder hfix_mg = p := by
    have hEq : ∀ (k : ℕ) (hk : ψ^[k] M.P = M.P), k = n → W.localOrder hk = p := by
      rintro _ hk rfl
      exact W.localOrder_frob hk
    exact hEq (m * g) hfix_mg hm_mul
  rw [hord_p] at hord_eq
  exact not_exists_pow_eq_prime_of_two_le hp hm_ge2 ⟨W.localOrder hg_fix, hord_eq.symm⟩

/-- The `n` orbit points `i ↦ ψ^[i] M.P` (`i : Fin n`) are pairwise distinct. -/
theorem orbit_fin_injective {S : Type*} {p n : ℕ} {M : PointedCurveEndoModel S p}
    {ψ : S → S} (hp : p.Prime) (W : RootFrobeniusWitness M ψ n) :
    Function.Injective (fun i : Fin n => ψ^[i.1] M.P) := by
  intro i j hij
  by_contra hne
  have hfix_n : ψ^[n] M.P = M.P := by
    rw [W.iter_eq_frob]
    exact M.frob_fix
  have hshift : ∀ a b : ℕ, a < b → b < n → ψ^[a] M.P = ψ^[b] M.P → False := by
    intro a b hab hbn heq
    have h1 : ψ^[n - a] (ψ^[a] M.P) = ψ^[n - a] (ψ^[b] M.P) := congrArg (ψ^[n - a]) heq
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega : a ≤ n), hfix_n,
      ← Function.iterate_add_apply] at h1
    have hsplit : n - a + b = (b - a) + n := by omega
    rw [hsplit, Function.iterate_add_apply, hfix_n] at h1
    exact orbit_minimal_period_eq hp W (b - a) (by omega) (by omega) h1.symm
  rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
  · exact hshift i.1 j.1 hlt j.2 hij
  · exact hshift j.1 i.1 hgt i.2 hij.symm

/-- The orbit image `{ψ^[k] M.P | k < n}` has exact cardinality `n`. -/
theorem orbit_image_card_eq {S : Type*} [DecidableEq S] {p n : ℕ}
    {M : PointedCurveEndoModel S p} {ψ : S → S}
    (hp : p.Prime) (W : RootFrobeniusWitness M ψ n) :
    ((Finset.range n).image (fun k => ψ^[k] M.P)).card = n := by
  have hbij :
      ((Finset.range n).image (fun k => ψ^[k] M.P)) =
        Finset.univ.image (fun i : Fin n => ψ^[i.1] M.P) := by
    ext s
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_univ, true_and]
    exact ⟨fun ⟨k, hk, hks⟩ => ⟨⟨k, hk⟩, hks⟩, fun ⟨i, his⟩ => ⟨i.1, i.2, his⟩⟩
  rw [hbij, Finset.card_image_of_injective _ (orbit_fin_injective hp W), Finset.card_fin]

/-- On any finite locus `S`, every `n`-th root of `M.frob` satisfies `n ≤ Fintype.card S`. -/
theorem root_degree_le_card {S : Type*} [Fintype S] {p n : ℕ}
    {M : PointedCurveEndoModel S p} {ψ : S → S}
    (hp : p.Prime) (W : RootFrobeniusWitness M ψ n) :
    n ≤ Fintype.card S := by
  have hle := Fintype.card_le_of_injective _ (orbit_fin_injective hp W)
  simpa using hle

/-- **Continuous-Frobenius No-Go on Finite `𝔽_p`-Loci:**
For any `n > Fintype.card S`, no `n`-th root of `M.frob` with multiplicative fixed-point
uniformizer order exists on `S`. -/
theorem not_exists_rootFrobeniusWitness_of_card_lt {S : Type*} [Fintype S] {p n : ℕ}
    {M : PointedCurveEndoModel S p} (hp : p.Prime) (hgt : Fintype.card S < n) :
    ¬ ∃ ψ : S → S, Nonempty (RootFrobeniusWitness M ψ n) := by
  rintro ⟨ψ, ⟨W⟩⟩
  have hle := root_degree_le_card hp W
  omega

/-! ## Section 4: `p`-Divisible Monoid-Algebra Perfection & Infinitesimal Collapse -/

/-- Characteristic `p` on `AddMonoidAlgebra (ZMod p) M` for any additive monoid `M`. -/
noncomputable instance addMonoidAlgebra_charP {p : ℕ} [Fact p.Prime]
    {M : Type*} [AddCommMonoid M] :
    CharP (AddMonoidAlgebra (ZMod p) M) p := by
  have hinj : Function.Injective (algebraMap (ZMod p) (AddMonoidAlgebra (ZMod p) M)) := by
    intro a b hab
    have h0 := congrArg (fun f : AddMonoidAlgebra (ZMod p) M => f.coeff 0) hab
    simpa [Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.one_def,
      AddMonoidAlgebra.coeff_single] using h0
  exact charP_of_injective_algebraMap hinj p

/-- Exponential characteristic `p` on `AddMonoidAlgebra (ZMod p) M` for any prime `p`. -/
noncomputable instance addMonoidAlgebra_expChar {p : ℕ} [Fact p.Prime]
    {M : Type*} [AddCommMonoid M] :
    ExpChar (AddMonoidAlgebra (ZMod p) M) p :=
  ExpChar.prime (Fact.out : p.Prime)

/-- If an additive commutative monoid `M` is `p`-divisible (`∀ m, ∃ m', p • m' = m`), then the
Frobenius endomorphism on `AddMonoidAlgebra (ZMod p) M` is surjective. -/
theorem addMonoidAlgebra_frobenius_surjective {p : ℕ} [Fact p.Prime]
    {M : Type*} [AddCommMonoid M]
    (hdiv : ∀ m : M, ∃ m' : M, p • m' = m) :
    Function.Surjective (frobenius (AddMonoidAlgebra (ZMod p) M) p) := by
  intro f
  refine AddMonoidAlgebra.induction_linear f ⟨0, map_zero _⟩
    (fun x y ⟨gx, hgx⟩ ⟨gy, hgy⟩ => ⟨gx + gy, by rw [map_add, hgx, hgy]⟩)
    (fun m r => ?_)
  rcases hdiv m with ⟨m', hm'⟩
  exact ⟨AddMonoidAlgebra.single m' r, by
    rw [frobenius_def, AddMonoidAlgebra.single_pow, hm', ZMod.pow_card]⟩

/-- If `m ↦ p • m` is bijective on `M`, then `frobenius (AddMonoidAlgebra (ZMod p) M) p` is
bijective. -/
theorem addMonoidAlgebra_frobenius_bijective {p : ℕ} [Fact p.Prime]
    {M : Type*} [AddCommMonoid M]
    (hbij : Function.Bijective (fun m : M => p • m)) :
    Function.Bijective (frobenius (AddMonoidAlgebra (ZMod p) M) p) := by
  refine ⟨?_, addMonoidAlgebra_frobenius_surjective hbij.2⟩
  intro f g hfg
  have hzero : frobenius (AddMonoidAlgebra (ZMod p) M) p (f - g) = 0 := by
    rw [map_sub, hfg, sub_self]
  set h := f - g
  have hsum_apply :
      ∀ (s : Finset M) (g : M → (M →₀ ZMod p)) (x : M),
        (∑ i ∈ s, g i) x = ∑ i ∈ s, g i x := by
    intro s g x
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha _ => simp [Finset.sum_insert ha]
  have hh_decomp :
      h = ∑ m ∈ h.coeff.support, AddMonoidAlgebra.single m (h.coeff m) := by
    apply AddMonoidAlgebra.ext
    ext m
    simp only [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single]
    rw [hsum_apply]
    by_cases hm : m ∈ h.coeff.support
    · rw [Finset.sum_eq_single m]
      · simp
      · intro k _ hkm; simp [hkm]
      · intro hnot; exact absurd hm hnot
    · rw [Finset.sum_eq_zero]
      · exact Finsupp.notMem_support_iff.mp hm
      · intro k hk
        have hkm : k ≠ m := fun heq => hm (heq ▸ hk)
        simp [hkm]
  have hsum :
      frobenius (AddMonoidAlgebra (ZMod p) M) p h =
        ∑ m ∈ h.coeff.support, AddMonoidAlgebra.single (p • m) (h.coeff m) := by
    conv_lhs => rw [hh_decomp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [frobenius_def, AddMonoidAlgebra.single_pow, ZMod.pow_card]
  rw [hsum] at hzero
  have hh0 : h = 0 := by
    apply AddMonoidAlgebra.ext
    ext m
    by_cases hm : m ∈ h.coeff.support
    · have heval := congrArg (fun u : AddMonoidAlgebra (ZMod p) M => u.coeff (p • m)) hzero
      simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply,
        AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single] at heval
      rw [hsum_apply, Finset.sum_eq_single m] at heval
      · simpa using heval
      · intro k _ hkm
        have hne : p • k ≠ p • m := fun heq => hkm (hbij.1 heq)
        simp [hne]
      · intro hnot
        exact absurd hm hnot
    · exact Finsupp.notMem_support_iff.mp hm
  exact sub_eq_zero.mp hh0

/-- Multiplication by any prime `p` is bijective on `NNReal` (`ℝ≥0`). -/
theorem nsmul_bijective_nnreal {p : ℕ} (hp : p.Prime) :
    Function.Bijective (fun x : NNReal => p • x) := by
  have hp0 : (p : NNReal) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  constructor
  · intro x y hxy
    simp only [nsmul_eq_mul] at hxy
    exact mul_left_cancel₀ hp0 hxy
  · intro y
    refine ⟨(p : NNReal)⁻¹ * y, ?_⟩
    simp [nsmul_eq_mul, mul_inv_cancel_left₀ hp0]

/-- Multiplication by any prime `p` is bijective on `NNRat` (`ℚ≥0`). -/
theorem nsmul_bijective_nnrat {p : ℕ} (hp : p.Prime) :
    Function.Bijective (fun x : NNRat => p • x) := by
  have hp0 : (p : NNRat) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  constructor
  · intro x y hxy
    simp only [nsmul_eq_mul] at hxy
    exact mul_left_cancel₀ hp0 hxy
  · intro y
    refine ⟨(p : NNRat)⁻¹ * y, ?_⟩
    simp [nsmul_eq_mul, mul_inv_cancel_left₀ hp0]

/-- Frobenius on `(ZMod p)[Q^{ℝ≥0}]` (`AddMonoidAlgebra (ZMod p) NNReal`) is bijective. -/
theorem frobenius_nnreal_monoidAlgebra_bijective {p : ℕ} [Fact p.Prime] :
    Function.Bijective (frobenius (AddMonoidAlgebra (ZMod p) NNReal) p) :=
  addMonoidAlgebra_frobenius_bijective (nsmul_bijective_nnreal (Fact.out : p.Prime))

/-- Frobenius on `(ZMod p)[Q^{ℚ≥0}]` (`AddMonoidAlgebra (ZMod p) NNRat`) is bijective. -/
theorem frobenius_nnrat_monoidAlgebra_bijective {p : ℕ} [Fact p.Prime] :
    Function.Bijective (frobenius (AddMonoidAlgebra (ZMod p) NNRat) p) :=
  addMonoidAlgebra_frobenius_bijective (nsmul_bijective_nnrat (Fact.out : p.Prime))

/-- **Infinitesimal Neighborhood Collapse (`I ^ 2 = I`):**
In any characteristic-`p` commutative ring `A` with surjective Frobenius, every radical ideal
satisfies `I ^ 2 = I`. -/
theorem radical_ideal_sq_eq_self {A : Type*} [CommRing A] {p : ℕ} [ExpChar A p]
    (hp : p.Prime) (hsurj : Function.Surjective (frobenius A p))
    {I : Ideal A} (hI : I.IsRadical) :
    I ^ 2 = I := by
  apply le_antisymm
  · rw [sq]
    exact Ideal.mul_le_right
  · intro x hx
    rcases hsurj x with ⟨y, hy⟩
    rw [frobenius_def] at hy
    have hy_mem : y ∈ I := hI ⟨p, by rwa [hy]⟩
    have hp2 : 2 ≤ p := hp.two_le
    have hx_eq : x = y ^ 2 * y ^ (p - 2) := by
      rw [← pow_add, Nat.add_sub_of_le hp2, hy]
    rw [hx_eq]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hy_mem 2)

/-- In any characteristic-`p` commutative ring `A` with surjective Frobenius, every radical ideal
satisfies `I ^ k = I` for all `k ≥ 1`. -/
theorem radical_ideal_pow_eq_self {A : Type*} [CommRing A] {p : ℕ} [ExpChar A p]
    (hp : p.Prime) (hsurj : Function.Surjective (frobenius A p))
    {I : Ideal A} (hI : I.IsRadical) {k : ℕ} (hk : 1 ≤ k) :
    I ^ k = I := by
  rcases Nat.exists_eq_add_of_le hk with ⟨m, rfl⟩
  induction m with
  | zero => simp
  | succ m ih =>
      rw [← Nat.add_assoc, pow_succ, ih (by omega), ← sq]
      exact radical_ideal_sq_eq_self hp hsurj hI

/-- In any characteristic-`p` commutative ring `A` with surjective Frobenius, the `I`-adic
intersection `⨅ k : ℕ, I ^ (k + 1)` of any radical ideal equals `I` itself. -/
theorem radical_ideal_iInf_pow_eq_self {A : Type*} [CommRing A] {p : ℕ} [ExpChar A p]
    (hp : p.Prime) (hsurj : Function.Surjective (frobenius A p))
    {I : Ideal A} (hI : I.IsRadical) :
    (⨅ k : ℕ, I ^ (k + 1)) = I := by
  have hconst : ∀ k : ℕ, I ^ (k + 1) = I :=
    fun k => radical_ideal_pow_eq_self hp hsurj hI (Nat.succ_pos k)
  simp [hconst]

/-- Instantiation on `(ZMod p)[Q^{ℝ≥0}]`: every radical ideal satisfies `I ^ k = I` for `k ≥ 1`. -/
theorem nnreal_monoidAlgebra_radical_ideal_pow_eq_self {p : ℕ} [Fact p.Prime]
    {I : Ideal (AddMonoidAlgebra (ZMod p) NNReal)} (hI : I.IsRadical)
    {k : ℕ} (hk : 1 ≤ k) :
    I ^ k = I :=
  radical_ideal_pow_eq_self (Fact.out : p.Prime)
    frobenius_nnreal_monoidAlgebra_bijective.2 hI hk

/-- Instantiation on `(ZMod p)[Q^{ℚ≥0}]`: every radical ideal satisfies `I ^ k = I` for `k ≥ 1`. -/
theorem nnrat_monoidAlgebra_radical_ideal_pow_eq_self {p : ℕ} [Fact p.Prime]
    {I : Ideal (AddMonoidAlgebra (ZMod p) NNRat)} (hI : I.IsRadical)
    {k : ℕ} (hk : 1 ≤ k) :
    I ^ k = I :=
  radical_ideal_pow_eq_self (Fact.out : p.Prime)
    frobenius_nnrat_monoidAlgebra_bijective.2 hI hk

/-- **Contrast on `(ZMod p)[X]`:** The ideal `(X)` is radical, yet `(X) ^ 2 ≠ (X)` (ordinary
polynomial rings retain nontrivial infinitesimal neighborhoods). -/
theorem polynomial_span_X_isRadical_and_sq_ne {p : ℕ} [Fact p.Prime] :
    (Ideal.span ({Polynomial.X} : Set (Polynomial (ZMod p)))).IsRadical ∧
      (Ideal.span ({Polynomial.X} : Set (Polynomial (ZMod p)))) ^ 2 ≠
        Ideal.span ({Polynomial.X} : Set (Polynomial (ZMod p))) := by
  set I : Ideal (Polynomial (ZMod p)) := Ideal.span ({Polynomial.X} : Set (Polynomial (ZMod p)))
  refine ⟨?_, ?_⟩
  · intro f ⟨k, hfk⟩
    rw [Ideal.mem_span_singleton] at hfk ⊢
    rcases hfk with ⟨q, hq⟩
    have h0 : f.eval 0 = 0 := by
      have hev := congrArg (Polynomial.eval 0) hq
      simp only [Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_X, zero_mul] at hev
      exact eq_zero_of_pow_eq_zero hev
    simpa using Polynomial.dvd_iff_isRoot.mpr h0
  · intro hsq
    have hX_mem : (Polynomial.X : Polynomial (ZMod p)) ∈ I ^ 2 := by
      rw [hsq]
      exact Ideal.subset_span (Set.mem_singleton _)
    have hsq_eq : I ^ 2 = Ideal.span ({(Polynomial.X : Polynomial (ZMod p)) ^ 2} : Set _) := by
      rw [sq, Ideal.span_singleton_mul_span_singleton, ← sq]
    rw [hsq_eq, Ideal.mem_span_singleton] at hX_mem
    rcases hX_mem with ⟨q, hq⟩
    have hc1 := congrArg (fun P : Polynomial (ZMod p) => P.coeff 1) hq
    rw [Polynomial.coeff_X_one, Polynomial.coeff_X_pow_mul'] at hc1
    simp at hc1

end ArithmeticJets.ContinuousFrobeniusNoGo
