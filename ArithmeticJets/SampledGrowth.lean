/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ArithmeticJets
public import ArithmeticJets.SimultaneousMinima
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Data.Nat.Log

/-!
# Sampled Arithmetic Jet Growth, Zero-Prefix Binomial Minima, and Sparse Mahler Series

This module formalizes the finite extremal, congruence-modulus, and constructive non-polynomial
subsequence theorems of `docs/SampledGrowth.tex` (`README.md`, "Sampling arithmetic jets"):

1. **Exact Mahler Moduli, Frobenius Binomial Periodicity, & Even-Level LCM Identity**:
   - `firstCongModulus`, `mahlerMod1`, & `evenJetModulus`: defines the first-congruence modulus
     `∏_{p^a ≤ d} p`, the full-jet Mahler modulus `∏_{p ≤ d} p^max(0, ⌊log_p d⌋ + 1 - a)`, and the
     even-level prime-power modulus `∏_{p ≤ d} p^(⌊(log_p d) / 2⌋)`.
   - `prime_dvd_choose_add_prime_pow_sub`, `firstCongModulus_dvd_iff`, &
     `prime_dvd_mahlerMod1_mul_choose_sub`: proves Frobenius binomial periodicity modulo `p` for
     `d < p^a` and the exact necessary-and-sufficient modulus characterization for Newton terms
     `u * binom(x, d)` satisfying `f(x + p^a) ≡ f(x) (mod p)`.
   - `mahlerMod1_one_eq_lcmUpTo`, `evenJetModulus_eq_lcmUpTo_sqrt`, &
     `evenJetModulus_sq_eq_lcmUpTo`: proves from the prime-power jump characterization that
     `mahlerMod1 1 d = lcm(1, ..., d)` and `evenJetModulus (j^2) = lcm(1, ..., j)`.
2. **Zero-Prefix Binomial Extremal Theorem & Weighted LCM Product Recovery**:
   - `zero_prefix_newton_multiple`, `zero_prefix_min_sup_norm`, & `zero_prefix_eq_min_iff`: any
     nonzero degree-`≤ n` integer function on `{0, ..., Y}` (`n ≤ Y`) vanishing on `{0, ..., n - 1}`
     with `M ∣ Δ^n f(0)` (`M > 0`) has supremum norm at least `M * binom(Y, n)`, with equality if
     and only if `f(x) = ± M * binom(x, n)` across `{0, ..., Y}`.
   - `even_square_minima_recover_weighted_lcm`: proves the exact finite-grid identity
     `∏_{1 ≤ j < t} (A_j / binom(t^8, j^2))^(2j + 1) = exp(S(t))` (`SampledGrowth.tex`, §2.5).
3. **Constructive Sparse Subsequence Mahler Series & Continuum Non-Polynomial Family**:
   - `sparseJet`, `sparseJet_eq_stage_of_le`, `sparseJet_mod_prime_period`, &
     `sparseJet_fwdDiff_at_gap`: for `a ≥ 1`, any `StrictMono X` and nonzero integer weights `c`,
     constructs
     the convergent Mahler series `∑_{r < x} c_r M_{X_r + 1} binom(x, X_r + 1)` with exact stage-`r`
     truncation on `{0, ..., X_r}`, global mod-`p` period `p^a` at every prime `p`, and exact
     `(X_r + 1)`-th forward difference `c_r * M_{X_r + 1} ≠ 0` at `0`.
   - `sparseJet_not_polynomial`, `signedSparseJet_injective`, &
     `signedSparseJet_family_properties`: proves unconditionally that `sparseJet` agrees with no
     polynomial in `ℚ[X]` on `ℕ`, and that sign choices `ε : ℕ → Bool` embed injectively into
     distinct non-polynomial global jets.
-/

@[expose] public section

namespace ArithmeticJets.SampledGrowth

open Finset Polynomial

/-! ## Section 1: Exact Mahler Moduli, Frobenius Binomial Periodicity, & Even-Level LCM -/

/-- Unit-step forward difference operator `(Δf)(x) = f(x + 1) - f(x)`. -/
def fwdDiff {R : Type*} [AddCommGroup R] (f : ℕ → R) (x : ℕ) : R :=
  f (x + 1) - f x

lemma fwdDiff_apply {R : Type*} [AddCommGroup R] (f : ℕ → R) (x : ℕ) :
    fwdDiff f x = f (x + 1) - f x := rfl

/-- First-congruence Newton modulus `∏_{p prime, p^a ≤ d} p` (`SampledGrowth.tex`, §1). -/
def firstCongModulus (a d : ℕ) : ℕ :=
  ∏ p ∈ (Icc 1 d).filter (fun p ↦ p.Prime ∧ p ^ a ≤ d), p

/-- Full-jet Mahler Newton modulus `∏_{p ≤ d prime} p^max(0, ⌊log_p d⌋ + 1 - a)`. -/
def mahlerMod1 (a d : ℕ) : ℕ :=
  ∏ p ∈ (Icc 1 d).filter Nat.Prime, p ^ ((Nat.log p d + 1) - a)

/-- Even-level prime-power Newton modulus `∏_{p ≤ d prime} p^(⌊(log_p d) / 2⌋)`. -/
def evenJetModulus (d : ℕ) : ℕ :=
  ∏ p ∈ (Icc 1 d).filter Nat.Prime, p ^ (Nat.log p d / 2)

theorem firstCongModulus_pos (a d : ℕ) : 0 < firstCongModulus a d := by
  unfold firstCongModulus
  refine prod_pos fun p hp ↦ ?_
  exact (mem_filter.mp hp).2.1.pos

theorem mahlerMod1_pos (a d : ℕ) : 0 < mahlerMod1 a d := by
  unfold mahlerMod1
  refine prod_pos fun p hp ↦ ?_
  exact Nat.pow_pos (mem_filter.mp hp).2.pos

theorem evenJetModulus_pos (d : ℕ) : 0 < evenJetModulus d := by
  unfold evenJetModulus
  refine prod_pos fun p hp ↦ ?_
  exact Nat.pow_pos (mem_filter.mp hp).2.pos

/-- The squarefree first-congruence modulus divides the full-jet Mahler modulus (`a ≥ 1`). -/
theorem firstCongModulus_dvd_mahlerMod1 {a : ℕ} (_ha : 1 ≤ a) (d : ℕ) :
    firstCongModulus a d ∣ mahlerMod1 a d := by
  unfold firstCongModulus mahlerMod1
  have hsub : (Icc 1 d).filter (fun p ↦ p.Prime ∧ p ^ a ≤ d) ⊆ (Icc 1 d).filter Nat.Prime := by
    intro p hp
    simp only [mem_filter] at hp ⊢
    exact ⟨hp.1, hp.2.1⟩
  refine dvd_trans (prod_dvd_prod_of_dvd _ _ fun p hp ↦ ?_) (prod_dvd_prod_of_subset _ _ _ hsub)
  simp only [mem_filter, mem_Icc] at hp
  have hlog : a ≤ Nat.log p d := Nat.le_log_of_pow_le hp.2.1.one_lt hp.2.2
  have hexp : 1 ≤ (Nat.log p d + 1) - a := by omega
  simpa using Nat.pow_dvd_pow p hexp

/-- **Frobenius Binomial Periodicity:** Whenever `d < p^a` (`p` prime), `binom(x + p^a, d)` and
`binom(x, d)` are congruent modulo `p` for every `x : ℕ`. -/
lemma prime_dvd_choose_add_prime_pow_sub {p a d : ℕ} (hp : p.Prime) (hd : d < p ^ a) (x : ℕ) :
    (p : ℤ) ∣ ((x + p ^ a).choose d : ℤ) - (x.choose d : ℤ) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
    sub_eq_zero]
  have h1 : ((1 + X : (ZMod p)[X]) ^ (x + p ^ a)).coeff d = ((x + p ^ a).choose d : ZMod p) := by
    simpa using Polynomial.coeff_one_add_X_pow (ZMod p) (x + p ^ a) d
  have h2 : ((1 + X : (ZMod p)[X]) ^ x).coeff d = (x.choose d : ZMod p) := by
    simpa using Polynomial.coeff_one_add_X_pow (ZMod p) x d
  rw [← h1, ← h2, pow_add, add_pow_char_pow, one_pow, mul_add, mul_one, Polynomial.coeff_add]
  have hzero : (((1 + X : (ZMod p)[X]) ^ x) * X ^ (p ^ a)).coeff d = 0 := by
    rw [Polynomial.coeff_mul_X_pow']
    simp [not_le.mpr hd]
  rw [hzero, add_zero]

/-- `firstCongModulus a d * binom(x, d)` has mod-`p` period `p^a` at every prime `p`. -/
theorem prime_dvd_firstCongModulus_mul_choose_sub {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a)
    (d x : ℕ) :
    (p : ℤ) ∣ (firstCongModulus a d : ℤ) * (((x + p ^ a).choose d : ℤ) - (x.choose d : ℤ)) := by
  by_cases hle : p ^ a ≤ d
  · refine dvd_mul_of_dvd_left ?_ _
    exact_mod_cast dvd_prod_of_mem (fun q ↦ q) (by
      simp only [mem_filter, mem_Icc]
      have hpa : p ≤ p ^ a := Nat.le_self_pow (by omega) p
      exact ⟨⟨hp.pos, le_trans hpa hle⟩, hp, hle⟩)
  · exact dvd_mul_of_dvd_right (prime_dvd_choose_add_prime_pow_sub hp (lt_of_not_ge hle) x) _

lemma prod_primes_dvd_of_forall {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {m : ℕ}
    (hdvd : ∀ p ∈ S, p ∣ m) : (∏ p ∈ S, p) ∣ m := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p s hp_not_mem ih =>
    rw [prod_insert hp_not_mem]
    have hp_prime : p.Prime := hS p (mem_insert_self p s)
    have hs_primes : ∀ q ∈ s, q.Prime := fun q hq ↦ hS q (mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq ↦ ?_
      have hq_prime : q.Prime := hs_primes q hq
      have hne : p ≠ q := fun heq ↦ hp_not_mem (heq ▸ hq)
      exact (hp_prime.coprime_iff_not_dvd).mpr fun hdiv ↦
        hne ((hq_prime.dvd_iff_eq hp_prime.ne_one).mp hdiv).symm
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd p (mem_insert_self p s))
      (ih hs_primes fun q hq ↦ hdvd q (mem_insert_of_mem hq))

/-- **Exact First-Congruence Modulus Characterization (`SampledGrowth.tex`, §1.1):** For `a ≥ 1`,
`u * binom(x, d)` has mod-`p` period `p^a` across all primes `p` and sites `x` if and only if
`firstCongModulus a d` divides `u`. -/
theorem firstCongModulus_dvd_iff {a d : ℕ} (ha : 1 ≤ a) (u : ℤ) :
    (firstCongModulus a d : ℤ) ∣ u ↔
      ∀ p : ℕ, p.Prime → ∀ x : ℕ,
        (p : ℤ) ∣ u * (((x + p ^ a).choose d : ℤ) - (x.choose d : ℤ)) := by
  constructor
  · rintro ⟨q, rfl⟩ p hp x
    rw [mul_comm (firstCongModulus a d : ℤ) q, mul_assoc]
    exact dvd_mul_of_dvd_right (prime_dvd_firstCongModulus_mul_choose_sub hp ha d x) q
  · intro hall
    rw [Int.ofNat_dvd_left]
    refine prod_primes_dvd_of_forall (fun p hp ↦ (mem_filter.mp hp).2.1) fun p hp ↦ ?_
    simp only [mem_filter, mem_Icc] at hp
    have hpa_pos : 0 < p ^ a := Nat.pow_pos hp.2.1.pos
    have hspec := hall p hp.2.1 (d - p ^ a)
    have hadd : d - p ^ a + p ^ a = d := Nat.sub_add_cancel hp.2.2
    have hlt : d - p ^ a < d := Nat.sub_lt (by omega) hpa_pos
    rw [hadd, Nat.choose_self, Nat.choose_eq_zero_of_lt hlt] at hspec
    simpa [Int.ofNat_dvd_left] using hspec

/-- `mahlerMod1 a d * binom(x, d)` has mod-`p` period `p^a` at every prime `p` (`a ≥ 1`). -/
theorem prime_dvd_mahlerMod1_mul_choose_sub {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) (d x : ℕ) :
    (p : ℤ) ∣ (mahlerMod1 a d : ℤ) * (((x + p ^ a).choose d : ℤ) - (x.choose d : ℤ)) := by
  obtain ⟨q, hq⟩ := firstCongModulus_dvd_mahlerMod1 ha d
  push_cast [hq]
  rw [mul_comm (firstCongModulus a d : ℤ) (q : ℤ), mul_assoc]
  exact dvd_mul_of_dvd_right (prime_dvd_firstCongModulus_mul_choose_sub hp ha d x) (q : ℤ)

/-- At `a = 1`, `mahlerMod1 1 d = ∏_{p ≤ d} p^(⌊log_p d⌋)` equals `lcm(1, ..., d)`. -/
theorem mahlerMod1_one_eq_lcmUpTo (d : ℕ) :
    mahlerMod1 1 d = SimultaneousMinima.lcmUpTo d := by
  unfold mahlerMod1 SimultaneousMinima.lcmUpTo
  rw [Nat.lcmUpto_eq_prod_pow_log]
  simp only [Nat.add_sub_cancel]
  have hset : (Icc 1 d).filter Nat.Prime = Nat.primesLE d := by
    ext p
    rw [Nat.primesLE, Nat.primesBelow]
    simp only [mem_filter, mem_Icc, mem_range]
    constructor
    · rintro ⟨⟨_, hpd⟩, hp⟩
      exact ⟨Nat.lt_succ_of_le hpd, hp⟩
    · rintro ⟨hpd, hp⟩
      exact ⟨⟨hp.pos, Nat.lt_succ_iff.mp hpd⟩, hp⟩
  rw [hset]

lemma nat_log_div_two_eq_log_sqrt {p d : ℕ} (hp : p.Prime) :
    Nat.log p d / 2 = Nat.log p (Nat.sqrt d) := by
  apply le_antisymm
  · by_cases he : Nat.log p d / 2 = 0
    · omega
    · let e := Nat.log p d / 2
      have he1 : 1 ≤ e := by omega
      have h2e : 2 * e ≤ Nat.log p d := Nat.mul_div_le (Nat.log p d) 2
      have hd_pos : d ≠ 0 := by
        intro hd0
        simp [hd0, e] at he1
      have hpow : p ^ (2 * e) ≤ d := Nat.pow_le_of_le_log hd_pos h2e
      have hsq : (p ^ e) * (p ^ e) ≤ d := by
        simpa [two_mul, pow_add] using hpow
      have hle_sq : p ^ e ≤ Nat.sqrt d := Nat.le_sqrt.mpr hsq
      exact Nat.le_log_of_pow_le hp.one_lt hle_sq
  · by_cases he : Nat.log p (Nat.sqrt d) = 0
    · omega
    · let e := Nat.log p (Nat.sqrt d)
      have he1 : 1 ≤ e := by omega
      have hsq_pos : Nat.sqrt d ≠ 0 := by
        intro h0
        simp [h0, e] at he1
      have hpow : p ^ e ≤ Nat.sqrt d := Nat.pow_le_of_le_log hsq_pos le_rfl
      have h2e_pow : p ^ (2 * e) ≤ d := by
        calc p ^ (2 * e) = p ^ e * p ^ e := by rw [two_mul, pow_add]
          _ ≤ Nat.sqrt d * Nat.sqrt d := Nat.mul_le_mul hpow hpow
          _ ≤ d := Nat.sqrt_le d
      have h2e_le : 2 * e ≤ Nat.log p d := Nat.le_log_of_pow_le hp.one_lt h2e_pow
      omega

/-- **Even-Level Modulus Identity (`SampledGrowth.tex`, §2.5):**
`∏_{p ≤ d} p^(⌊(log_p d) / 2⌋) = lcm(1, ..., ⌊√d⌋)` for every `d : ℕ`. -/
theorem evenJetModulus_eq_lcmUpTo_sqrt (d : ℕ) :
    evenJetModulus d = SimultaneousMinima.lcmUpTo (Nat.sqrt d) := by
  rw [← mahlerMod1_one_eq_lcmUpTo (Nat.sqrt d)]
  unfold evenJetModulus mahlerMod1
  simp only [Nat.add_sub_cancel]
  have hsub : (Icc 1 (Nat.sqrt d)).filter Nat.Prime ⊆ (Icc 1 d).filter Nat.Prime := by
    intro p hp
    simp only [mem_filter, mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1, le_trans hp.1.2 (Nat.sqrt_le_self d)⟩, hp.2⟩
  symm
  refine prod_subset_one_on_sdiff hsub ?_ ?_
  · intro p hp
    obtain ⟨hp1, hp2⟩ := mem_sdiff.mp hp
    obtain ⟨hp_icc, hp_pr⟩ := mem_filter.mp hp1
    have hnot : ¬ p ≤ Nat.sqrt d := fun hle ↦
      hp2 (mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hp_icc).1, hle⟩, hp_pr⟩)
    have hgt : Nat.sqrt d < p := lt_of_not_ge hnot
    rw [nat_log_div_two_eq_log_sqrt hp_pr, Nat.log_of_lt hgt, pow_zero]
  · intro p hp
    simp only [mem_filter] at hp
    rw [nat_log_div_two_eq_log_sqrt hp.2]

/-- **Square-Degree Even-Level LCM Formula (`SampledGrowth.tex`, Eq. (689)):**
At every square degree `j^2`, `evenJetModulus (j^2) = lcm(1, ..., j)`. -/
theorem evenJetModulus_sq_eq_lcmUpTo (j : ℕ) :
    evenJetModulus (j ^ 2) = SimultaneousMinima.lcmUpTo j := by
  rw [evenJetModulus_eq_lcmUpTo_sqrt, show j ^ 2 = j * j from sq j, Nat.sqrt_eq]

/-- `evenJetModulus d * binom(x, d)` satisfies the first even-level congruence `a = 2` at every
prime `p`. -/
theorem prime_dvd_evenJetModulus_mul_choose_sub {p : ℕ} (hp : p.Prime) (d x : ℕ) :
    (p : ℤ) ∣ (evenJetModulus d : ℤ) * (((x + p ^ 2).choose d : ℤ) - (x.choose d : ℤ)) := by
  have hdvd : firstCongModulus 2 d ∣ evenJetModulus d := by
    unfold firstCongModulus evenJetModulus
    have hsub : (Icc 1 d).filter (fun q ↦ q.Prime ∧ q ^ 2 ≤ d) ⊆ (Icc 1 d).filter Nat.Prime := by
      intro q hq
      simp only [mem_filter] at hq ⊢
      exact ⟨hq.1, hq.2.1⟩
    refine dvd_trans (prod_dvd_prod_of_dvd _ _ fun q hq ↦ ?_) (prod_dvd_prod_of_subset _ _ _ hsub)
    simp only [mem_filter, mem_Icc] at hq
    have hlog : 2 ≤ Nat.log q d := Nat.le_log_of_pow_le hq.2.1.one_lt hq.2.2
    have hexp : 1 ≤ Nat.log q d / 2 := by omega
    simpa using Nat.pow_dvd_pow q hexp
  obtain ⟨k, hk⟩ := hdvd
  push_cast [hk]
  rw [mul_comm (firstCongModulus 2 d : ℤ) (k : ℤ), mul_assoc]
  exact dvd_mul_of_dvd_right
    (prime_dvd_firstCongModulus_mul_choose_sub hp (by omega) d x) (k : ℤ)

/-! ## Section 2: Zero-Prefix Binomial Extremal Theorem & Weighted LCM Product Recovery -/

lemma fwdDiff_iterate_congr {R : Type*} [AddCommGroup R] {f g : ℕ → R} :
    ∀ (r x : ℕ), (∀ y, x ≤ y → y ≤ x + r → f y = g y) → fwdDiff^[r] f x = fwdDiff^[r] g x
  | 0, x, h => h x le_rfl (by omega)
  | r + 1, x, h => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', fwdDiff_apply, fwdDiff_apply]
    have h1 := fwdDiff_iterate_congr r (x + 1) (fun y hy1 hy2 ↦ h y (by omega) (by omega))
    have h0 := fwdDiff_iterate_congr r x (fun y hy1 hy2 ↦ h y hy1 (by omega))
    rw [h1, h0]

lemma fwdDiff_iterate_zero {R : Type*} [AddCommGroup R] (r : ℕ) :
    fwdDiff^[r] (fun _ : ℕ ↦ (0 : R)) = fun _ ↦ 0 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih]
    funext x
    simp [fwdDiff]

lemma fwdDiff_iterate_add {R : Type*} [AddCommGroup R] (r : ℕ) (f g : ℕ → R) :
    fwdDiff^[r] (fun x ↦ f x + g x) = fun x ↦ fwdDiff^[r] f x + fwdDiff^[r] g x := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih]
    funext x
    simp only [Function.iterate_succ_apply', fwdDiff_apply]
    abel

lemma fwdDiff_iterate_const_mul {R : Type*} [CommRing R] (r : ℕ) (c : R) (f : ℕ → R) :
    fwdDiff^[r] (fun x ↦ c * f x) = fun x ↦ c * fwdDiff^[r] f x := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih]
    funext x
    simp only [Function.iterate_succ_apply', fwdDiff_apply]
    ring

lemma fwdDiff_iterate_sum {R ι : Type*} [AddCommGroup R] (s : Finset ι) (r : ℕ)
    (F : ι → ℕ → R) :
    fwdDiff^[r] (fun x ↦ ∑ i ∈ s, F i x) = fun x ↦ ∑ i ∈ s, fwdDiff^[r] (F i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fwdDiff_iterate_zero r
  | @insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, F i x) = fun x ↦ F a x + ∑ i ∈ s, F i x := by
      funext x
      exact sum_insert ha
    rw [hfun, fwdDiff_iterate_add, ih]
    funext x
    exact (sum_insert (f := fun i ↦ fwdDiff^[r] (F i) x) ha).symm

lemma newton_forward_expansion :
    ∀ (x : ℕ) (f : ℕ → ℤ),
      f x = ∑ j ∈ range (x + 1), (fwdDiff^[j] f 0) * (x.choose j : ℤ)
  | 0, f => by simp
  | x + 1, f => by
    have hx : f (x + 1) = f x + fwdDiff f x := by
      rw [fwdDiff_apply]
      ring
    rw [hx, newton_forward_expansion x f, newton_forward_expansion x (fwdDiff f)]
    rw [sum_range_succ' (fun j ↦ fwdDiff^[j] f 0 * (x.choose j : ℤ)) x]
    rw [sum_range_succ (fun j ↦ fwdDiff^[j] (fwdDiff f) 0 * (x.choose j : ℤ)) x]
    rw [sum_range_succ' (fun j ↦ fwdDiff^[j] f 0 * ((x + 1).choose j : ℤ)) (x + 1)]
    rw [sum_range_succ (fun k ↦ fwdDiff^[k + 1] f 0 * ((x + 1).choose (k + 1) : ℤ)) x]
    simp only [Function.iterate_zero, id_eq, Nat.choose_zero_right, Nat.cast_one, mul_one,
      Nat.choose_self, ← Function.iterate_succ_apply]
    have hcomb :
        (∑ k ∈ range x, fwdDiff^[k + 1] f 0 * (x.choose (k + 1) : ℤ)) +
          ∑ k ∈ range x, fwdDiff^[k + 1] f 0 * (x.choose k : ℤ) =
        ∑ k ∈ range x, fwdDiff^[k + 1] f 0 * ((x + 1).choose (k + 1) : ℤ) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [Nat.choose_succ_succ x k]
      push_cast
      ring
    linarith [hcomb]

lemma fwdDiff_zero_on_grid_of_succ {f : ℕ → ℤ} {r Y : ℕ}
    (h0 : ∀ x, x + r ≤ Y → fwdDiff^[r] f x = 0) :
    ∀ k ≥ r, k ≤ Y → fwdDiff^[k] f 0 = 0 := by
  intro k hkr hkY
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkr
  induction m with
  | zero => exact h0 0 (by omega)
  | succ m ih =>
    have hcongr : fwdDiff^[r + (m + 1)] f 0 = fwdDiff^[m + 1] (fwdDiff^[r] f) 0 := by
      rw [add_comm r (m + 1), Function.iterate_add_apply]
    rw [hcongr]
    have hzero : fwdDiff^[m + 1] (fwdDiff^[r] f) 0 =
        fwdDiff^[m + 1] (fun _ : ℕ ↦ (0 : ℤ)) 0 := by
      refine fwdDiff_iterate_congr (m + 1) 0 fun y _ hy ↦ ?_
      exact h0 y (by omega)
    rw [hzero, fwdDiff_iterate_zero]

/-- Supremum norm `max_{0 ≤ x ≤ Y} |f(x)|` on the finite grid `{0, ..., Y}`. -/
def gridSupNorm (f : ℕ → ℤ) (Y : ℕ) : ℕ :=
  (Iic Y).sup (fun x ↦ (f x).natAbs)

lemma natAbs_le_gridSupNorm (f : ℕ → ℤ) {x Y : ℕ} (hx : x ≤ Y) :
    (f x).natAbs ≤ gridSupNorm f Y :=
  le_sup (f := fun y ↦ (f y).natAbs) (mem_Iic.mpr hx)

/-- **Zero-Prefix Binomial Factorization:** Any degree-`≤ n` integer function on `{0, ..., Y}`
vanishing on `{0, ..., n - 1}` with `M ∣ Δ^n f(0)` is an integer multiple of `M * binom(x, n)`. -/
theorem zero_prefix_newton_multiple {f : ℕ → ℤ} {n Y M : ℕ} (_hnY : n ≤ Y)
    (hpre : ∀ x < n, f x = 0)
    (hdeg : ∀ x, x + (n + 1) ≤ Y → fwdDiff^[n + 1] f x = 0)
    (hdvd : (M : ℤ) ∣ fwdDiff^[n] f 0) :
    ∃ q : ℤ, ∀ x ≤ Y, f x = q * (M : ℤ) * (x.choose n : ℤ) := by
  obtain ⟨q, hq⟩ := hdvd
  refine ⟨q, fun x hx ↦ ?_⟩
  by_cases hxn : x < n
  · rw [hpre x hxn, Nat.choose_eq_zero_of_lt hxn]
    ring
  · rw [newton_forward_expansion x f]
    have hnx : n ∈ range (x + 1) := mem_range.mpr (by omega)
    rw [← add_sum_erase _ _ hnx, hq]
    have hrest : ∑ j ∈ (range (x + 1)).erase n, fwdDiff^[j] f 0 * (x.choose j : ℤ) = 0 := by
      refine sum_eq_zero fun j hj ↦ ?_
      have hj_ne : j ≠ n := ne_of_mem_erase hj
      have hj_lt : j < x + 1 := mem_range.mp (mem_of_mem_erase hj)
      by_cases hjn : j < n
      · have hzero : fwdDiff^[j] f 0 = fwdDiff^[j] (fun _ : ℕ ↦ (0 : ℤ)) 0 :=
          fwdDiff_iterate_congr j 0 fun y _ hy ↦ hpre y (by omega)
        rw [hzero, fwdDiff_iterate_zero, zero_mul]
      · have hgt : n + 1 ≤ j := by omega
        rw [fwdDiff_zero_on_grid_of_succ hdeg j hgt (by omega), zero_mul]
    rw [hrest, add_zero]
    ring

/-- **Zero-Prefix Binomial Extremal Lower Bound (`SampledGrowth.tex`, Theorem 2.1):**
Every nonzero degree-`≤ n` function on `{0, ..., Y}` (`n ≤ Y`) vanishing on `{0, ..., n - 1}`
with `M ∣ Δ^n f(0)` satisfies `max_{x ≤ Y} |f(x)| ≥ M * binom(Y, n)`. -/
theorem zero_prefix_min_sup_norm {f : ℕ → ℤ} {n Y M : ℕ} (hnY : n ≤ Y)
    (hpre : ∀ x < n, f x = 0)
    (hdeg : ∀ x, x + (n + 1) ≤ Y → fwdDiff^[n + 1] f x = 0)
    (hdvd : (M : ℤ) ∣ fwdDiff^[n] f 0)
    (hnz : ∃ x ≤ Y, f x ≠ 0) :
    M * Y.choose n ≤ gridSupNorm f Y := by
  obtain ⟨q, hq⟩ := zero_prefix_newton_multiple hnY hpre hdeg hdvd
  obtain ⟨x₀, hx₀, hfx₀⟩ := hnz
  have hq_ne : q ≠ 0 := by
    intro hq0
    apply hfx₀
    rw [hq x₀ hx₀, hq0]
    ring
  have hq_abs : 1 ≤ q.natAbs := Int.natAbs_pos.mpr hq_ne
  have hY : (f Y).natAbs = q.natAbs * (M * Y.choose n) := by
    rw [hq Y le_rfl, mul_assoc, Int.natAbs_mul, Int.natAbs_mul]
    simp
  calc M * Y.choose n = 1 * (M * Y.choose n) := (one_mul _).symm
    _ ≤ q.natAbs * (M * Y.choose n) := Nat.mul_le_mul_right _ hq_abs
    _ = (f Y).natAbs := hY.symm
    _ ≤ gridSupNorm f Y := natAbs_le_gridSupNorm f le_rfl

/-- **Uniqueness of Zero-Prefix Binomial Minimizers (`SampledGrowth.tex`, Theorem 2.1):**
For `M > 0` and `n ≤ Y`, a nonzero degree-`≤ n` function on `{0, ..., Y}` vanishing on
`{0, ..., n - 1}` with `M ∣ Δ^n f(0)` attains `gridSupNorm f Y = M * binom(Y, n)` if and only if
`f(x) = M * binom(x, n)` on `{0, ..., Y}` or `f(x) = -M * binom(x, n)` on `{0, ..., Y}`. -/
theorem zero_prefix_eq_min_iff {f : ℕ → ℤ} {n Y M : ℕ} (hM : 0 < M) (hnY : n ≤ Y)
    (hpre : ∀ x < n, f x = 0)
    (hdeg : ∀ x, x + (n + 1) ≤ Y → fwdDiff^[n + 1] f x = 0)
    (hdvd : (M : ℤ) ∣ fwdDiff^[n] f 0)
    (hnz : ∃ x ≤ Y, f x ≠ 0) :
    gridSupNorm f Y = M * Y.choose n ↔
      (∀ x ≤ Y, f x = (M : ℤ) * (x.choose n : ℤ)) ∨
        (∀ x ≤ Y, f x = -(M : ℤ) * (x.choose n : ℤ)) := by
  constructor
  · intro heq
    obtain ⟨q, hq⟩ := zero_prefix_newton_multiple hnY hpre hdeg hdvd
    obtain ⟨x₀, hx₀, hfx₀⟩ := hnz
    have hq_ne : q ≠ 0 := fun hq0 ↦ hfx₀ (by rw [hq x₀ hx₀, hq0]; ring)
    have hchoose_pos : 0 < Y.choose n := Nat.choose_pos hnY
    have hprod_pos : 0 < M * Y.choose n := Nat.mul_pos hM hchoose_pos
    have hY_le : q.natAbs * (M * Y.choose n) ≤ M * Y.choose n := by
      have hY_abs : (f Y).natAbs = q.natAbs * (M * Y.choose n) := by
        rw [hq Y le_rfl, mul_assoc, Int.natAbs_mul, Int.natAbs_mul]
        simp
      rw [← hY_abs, ← heq]
      exact natAbs_le_gridSupNorm f le_rfl
    have hq_le_one : q.natAbs ≤ 1 := by
      exact Nat.le_of_mul_le_mul_right (by simpa using hY_le) hprod_pos
    have hq_abs_eq : q.natAbs = 1 := le_antisymm hq_le_one (Int.natAbs_pos.mpr hq_ne)
    rcases Int.natAbs_eq_iff.mp hq_abs_eq with rfl | rfl
    · exact Or.inl fun x hx ↦ by simpa using hq x hx
    · exact Or.inr fun x hx ↦ by rw [hq x hx]; ring
  · rintro (hpos | hneg)
    · apply le_antisymm
      · refine Finset.sup_le fun x hx ↦ ?_
        have hxY : x ≤ Y := mem_Iic.mp hx
        rw [hpos x hxY, Int.natAbs_mul]
        simp only [Int.natAbs_natCast]
        exact Nat.mul_le_mul_left M (Nat.choose_le_choose n hxY)
      · exact zero_prefix_min_sup_norm hnY hpre hdeg hdvd hnz
    · apply le_antisymm
      · refine Finset.sup_le fun x hx ↦ ?_
        have hxY : x ≤ Y := mem_Iic.mp hx
        rw [hneg x hxY, Int.natAbs_mul, Int.natAbs_neg]
        simp only [Int.natAbs_natCast]
        exact Nat.mul_le_mul_left M (Nat.choose_le_choose n hxY)
      · exact zero_prefix_min_sup_norm hnY hpre hdeg hdvd hnz

/-- Closed-form value `A_j(Y) = M_{j^2} * binom(Y, j^2)` for even-level square degree `j^2`.
It is the minimum zero-prefix supremum norm in the degree-restricted model (maps of
interpolation degree at most `j^2`, see `zero_prefix_min_sup_norm`). Minimality over all
even-level jets needs the jet congruences and the growth hypothesis of
`SampledGrowth.tex`, §2.5; the degree bound cannot simply be dropped. -/
def evenSquareMinNorm (j Y : ℕ) : ℕ :=
  evenJetModulus (j ^ 2) * Y.choose (j ^ 2)

/-- `evenSquareMinNorm j Y` is attained on `{0, ..., Y}` (`j^2 ≤ Y`) by
`M_{j^2} * binom(x, j^2)`. -/
theorem evenSquareMinNorm_attained (j Y : ℕ) (_hjY : j ^ 2 ≤ Y) :
    gridSupNorm (fun x ↦ (evenJetModulus (j ^ 2) : ℤ) * (x.choose (j ^ 2) : ℤ)) Y =
      evenSquareMinNorm j Y := by
  apply le_antisymm
  · refine Finset.sup_le fun x hx ↦ ?_
    rw [Int.natAbs_mul]
    simp only [Int.natAbs_natCast]
    exact Nat.mul_le_mul_left _ (Nat.choose_le_choose (j ^ 2) (mem_Iic.mp hx))
  · have hY := natAbs_le_gridSupNorm
      (fun x ↦ (evenJetModulus (j ^ 2) : ℤ) * (x.choose (j ^ 2) : ℤ)) (le_rfl : Y ≤ Y)
    rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at hY
    exact hY

/-- **Weighted LCM Product Recovery (`SampledGrowth.tex`, §2.5, Eq. (712)):**
On the common grid `Y = t^8`, the `(2j + 1)`-weighted product of normalized square-degree even-jet
minima `A_j / binom(t^8, j^2)` equals
`exp(S(t)) = exp(∑_{1 ≤ j < t} (2j + 1) log lcm(1, ..., j))`. -/
theorem even_square_minima_recover_weighted_lcm (t : ℕ) :
    ∏ j ∈ Ico 1 t,
        ((evenSquareMinNorm j (t ^ 8) : ℝ) / ((t ^ 8).choose (j ^ 2) : ℝ)) ^ (2 * j + 1) =
      Real.exp (∑ j ∈ Ico 1 t, (2 * (j : ℝ) + 1) * Real.log (SimultaneousMinima.lcmUpTo j)) := by
  rw [Real.exp_sum]
  refine prod_congr rfl fun j hj ↦ ?_
  obtain ⟨hj1, hjt⟩ := mem_Ico.mp hj
  have ht1 : 1 ≤ t := by omega
  have hj2_le : j ^ 2 ≤ t ^ 8 := by
    calc j ^ 2 ≤ t ^ 2 := Nat.pow_le_pow_left (le_of_lt hjt) 2
      _ ≤ t ^ 8 := Nat.pow_le_pow_right ht1 (by omega)
  have hchoose_pos : (0 : ℝ) < ((t ^ 8).choose (j ^ 2) : ℝ) := by
    exact_mod_cast Nat.choose_pos hj2_le
  have hlcm_pos : (0 : ℝ) < (SimultaneousMinima.lcmUpTo j : ℝ) := by
    exact_mod_cast Nat.lcmUpto_pos j
  unfold evenSquareMinNorm
  rw [evenJetModulus_sq_eq_lcmUpTo, Nat.cast_mul, mul_div_cancel_right₀ _ hchoose_pos.ne']
  conv_lhs => rw [← Real.exp_log hlcm_pos, ← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

/-! ## Section 3: Constructive Sparse Subsequence Mahler Series & Continuum Non-Polynomial Family -/

/-- Constructive sparse Mahler series `∑_{r < x} c_r M_{a, X_r + 1} binom(x, X_r + 1)` supported
at the gap degrees `X_r + 1` (`SampledGrowth.tex`, §§1.1–1.2 & Theorem 1.2). -/
def sparseJet (a : ℕ) (X : ℕ → ℕ) (c : ℕ → ℤ) (x : ℕ) : ℤ :=
  ∑ r ∈ range x, c r * (mahlerMod1 a (X r + 1) : ℤ) * (x.choose (X r + 1) : ℤ)

/-- Stage-`R` polynomial truncation `∑_{r < R} c_r M_{a, X_r + 1} binom(x, X_r + 1)`. -/
def sparseJetStage (a : ℕ) (X : ℕ → ℕ) (c : ℕ → ℤ) (R x : ℕ) : ℤ :=
  ∑ r ∈ range R, c r * (mahlerMod1 a (X r + 1) : ℤ) * (x.choose (X r + 1) : ℤ)

theorem sparseJet_zero (a : ℕ) (X : ℕ → ℕ) (c : ℕ → ℤ) :
    sparseJet a X c 0 = 0 := by
  simp [sparseJet]

lemma sparseJet_eq_sum_range_of_le {a : ℕ} {X : ℕ → ℕ} (hX : StrictMono X) (c : ℕ → ℤ)
    {x R : ℕ} (hxR : x ≤ R) :
    sparseJet a X c x = sparseJetStage a X c R x := by
  unfold sparseJet sparseJetStage
  refine sum_subset (range_mono hxR) fun s hsR hsx ↦ ?_
  have hxs : x ≤ s := not_lt.mp (fun hlt ↦ hsx (mem_range.mpr hlt))
  have hs_le : s ≤ X s := hX.id_le s
  rw [Nat.choose_eq_zero_of_lt (by omega : x < X s + 1)]
  simp

/-- **Stage-`r` Truncation Invariance:** On `{0, ..., X_r}`, every term of index `s ≥ r` vanishes,
so `sparseJet a X c` coincides identically with the finite polynomial `sparseJetStage a X c r`. -/
theorem sparseJet_eq_stage_of_le {a : ℕ} {X : ℕ → ℕ} (hX : StrictMono X) (c : ℕ → ℤ)
    {r x : ℕ} (hx : x ≤ X r) :
    sparseJet a X c x = sparseJetStage a X c r x := by
  rw [sparseJet_eq_sum_range_of_le hX c (le_max_left x r)]
  unfold sparseJetStage
  symm
  refine sum_subset (range_mono (le_max_right x r)) fun s hsM hsr ↦ ?_
  have hrs : r ≤ s := not_lt.mp (fun hlt ↦ hsr (mem_range.mpr hlt))
  have hXrs : X r ≤ X s := hX.monotone hrs
  rw [Nat.choose_eq_zero_of_lt (by omega : x < X s + 1)]
  simp

/-- Explicit archimedean norm bound on `sparseJet a X c` across the sample grid `{0, ..., X_r}`. -/
theorem sparseJet_sup_norm_le {a : ℕ} {X : ℕ → ℕ} (hX : StrictMono X) (c : ℕ → ℤ) (r : ℕ) :
    gridSupNorm (sparseJet a X c) (X r) ≤
      ∑ s ∈ range r, (c s).natAbs * mahlerMod1 a (X s + 1) * (X r).choose (X s + 1) := by
  refine Finset.sup_le fun x hx ↦ ?_
  have hx_le : x ≤ X r := mem_Iic.mp hx
  rw [sparseJet_eq_stage_of_le hX c hx_le]
  unfold sparseJetStage
  have htri : ∀ T : Finset ℕ, (∑ s ∈ T,
      c s * (mahlerMod1 a (X s + 1) : ℤ) * (x.choose (X s + 1) : ℤ)).natAbs ≤
        ∑ s ∈ T, (c s).natAbs * mahlerMod1 a (X s + 1) * (X r).choose (X s + 1) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | @insert s t hs ih =>
      rw [sum_insert hs, sum_insert hs]
      refine le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add ?_ ih)
      rw [Int.natAbs_mul, Int.natAbs_mul]
      simp only [Int.natAbs_natCast]
      exact Nat.mul_le_mul_left _ (Nat.choose_le_choose _ hx_le)
  exact htri (range r)

/-- **Global Prime-Power Congruence:** `sparseJet a X c` satisfies `f(x + p^a) ≡ f(x) (mod p)`
at every prime `p` and every `x : ℕ` (`a ≥ 1`). -/
theorem sparseJet_mod_prime_period {a : ℕ} (ha : 1 ≤ a) {X : ℕ → ℕ} (hX : StrictMono X)
    (c : ℕ → ℤ) {p : ℕ} (hp : p.Prime) (x : ℕ) :
    (p : ℤ) ∣ sparseJet a X c (x + p ^ a) - sparseJet a X c x := by
  rw [sparseJet_eq_sum_range_of_le hX c (le_rfl : x + p ^ a ≤ x + p ^ a),
    sparseJet_eq_sum_range_of_le hX c (Nat.le_add_right x (p ^ a))]
  unfold sparseJetStage
  rw [← sum_sub_distrib]
  refine dvd_sum fun r _ ↦ ?_
  have hsub : c r * (mahlerMod1 a (X r + 1) : ℤ) * (((x + p ^ a).choose (X r + 1) : ℤ)) -
      c r * (mahlerMod1 a (X r + 1) : ℤ) * ((x.choose (X r + 1) : ℤ)) =
        c r * ((mahlerMod1 a (X r + 1) : ℤ) *
          (((x + p ^ a).choose (X r + 1) : ℤ) - (x.choose (X r + 1) : ℤ))) := by ring
  rw [hsub]
  exact dvd_mul_of_dvd_right (prime_dvd_mahlerMod1_mul_choose_sub hp ha (X r + 1) x) (c r)

lemma fwdDiff_choose_succ (m : ℕ) :
    fwdDiff (fun x ↦ (x.choose (m + 1) : ℤ)) = fun x ↦ (x.choose m : ℤ) := by
  funext x
  rw [fwdDiff_apply, Nat.choose_succ_succ x m]
  push_cast
  ring

lemma fwdDiff_iterate_choose_zero :
    ∀ (k m : ℕ), fwdDiff^[k] (fun x ↦ (x.choose m : ℤ)) 0 = if k = m then 1 else 0
  | 0, 0 => by simp
  | 0, m + 1 => by simp
  | k + 1, 0 => by
    rw [Function.iterate_succ_apply]
    have h0 : fwdDiff (fun x : ℕ ↦ (x.choose 0 : ℤ)) = fun _ ↦ 0 := by
      funext x
      simp [fwdDiff]
    rw [h0, fwdDiff_iterate_zero]
    simp
  | k + 1, m + 1 => by
    rw [Function.iterate_succ_apply, fwdDiff_choose_succ, fwdDiff_iterate_choose_zero k m]
    simp

/-- **Exact Gap Forward Difference:** At degree `X_r + 1`, the `(X_r + 1)`-th forward difference
of `sparseJet a X c` at `0` equals `c_r * mahlerMod1 a (X_r + 1)`. -/
theorem sparseJet_fwdDiff_at_gap (a : ℕ) {X : ℕ → ℕ} (hX : StrictMono X) (c : ℕ → ℤ) (r : ℕ) :
    fwdDiff^[X r + 1] (sparseJet a X c) 0 = c r * (mahlerMod1 a (X r + 1) : ℤ) := by
  have hcongr : fwdDiff^[X r + 1] (sparseJet a X c) 0 =
      fwdDiff^[X r + 1] (sparseJetStage a X c (r + 1)) 0 := by
    refine fwdDiff_iterate_congr (X r + 1) 0 fun y _ hy ↦ ?_
    have hXr : X r + 1 ≤ X (r + 1) := hX (Nat.lt_succ_self r)
    exact sparseJet_eq_stage_of_le hX c (by omega : y ≤ X (r + 1))
  rw [hcongr]
  unfold sparseJetStage
  have hlin := congrFun (fwdDiff_iterate_sum (range (r + 1)) (X r + 1)
    (fun s x ↦ (c s * (mahlerMod1 a (X s + 1) : ℤ)) * (x.choose (X s + 1) : ℤ))) 0
  simp only [mul_assoc] at hlin ⊢
  rw [hlin]
  have hr_mem : r ∈ range (r + 1) := mem_range.mpr (Nat.lt_succ_self r)
  rw [← add_sum_erase _ _ hr_mem]
  have hterm_r : fwdDiff^[X r + 1]
      (fun x ↦ c r * ((mahlerMod1 a (X r + 1) : ℤ) * (x.choose (X r + 1) : ℤ))) 0 =
        c r * (mahlerMod1 a (X r + 1) : ℤ) := by
    simp_rw [← mul_assoc]
    have hcm := congrFun (fwdDiff_iterate_const_mul (X r + 1)
      (c r * (mahlerMod1 a (X r + 1) : ℤ)) (fun x ↦ (x.choose (X r + 1) : ℤ))) 0
    rw [hcm, fwdDiff_iterate_choose_zero]
    simp
  have hrest : ∑ s ∈ (range (r + 1)).erase r,
      fwdDiff^[X r + 1]
        (fun x ↦ c s * ((mahlerMod1 a (X s + 1) : ℤ) * (x.choose (X s + 1) : ℤ))) 0 = 0 := by
    refine sum_eq_zero fun s hs ↦ ?_
    have hne : s ≠ r := ne_of_mem_erase hs
    have hXr_ne : X r ≠ X s := fun heq ↦ hne (hX.injective heq).symm
    simp_rw [← mul_assoc]
    have hcm := congrFun (fwdDiff_iterate_const_mul (X r + 1)
      (c s * (mahlerMod1 a (X s + 1) : ℤ)) (fun x ↦ (x.choose (X s + 1) : ℤ))) 0
    rw [hcm, fwdDiff_iterate_choose_zero]
    simp [hXr_ne]
  rw [hterm_r, hrest, add_zero]

/-- For nonzero integer weights `c`, every gap Newton coefficient `Δ^(X_r + 1) f(0)` is nonzero. -/
theorem sparseJet_fwdDiff_ne_zero (a : ℕ) {X : ℕ → ℕ} (hX : StrictMono X)
    {c : ℕ → ℤ} (hc : ∀ r, c r ≠ 0) (r : ℕ) :
    fwdDiff^[X r + 1] (sparseJet a X c) 0 ≠ 0 := by
  rw [sparseJet_fwdDiff_at_gap a hX c r]
  exact mul_ne_zero (hc r) (by exact_mod_cast (mahlerMod1_pos a (X r + 1)).ne')

lemma fwdDiff_iterate_pow_eq_zero_of_lt :
    ∀ (m k : ℕ), m < k → fwdDiff^[k] (fun x : ℕ ↦ (x : ℚ) ^ m) = fun _ ↦ 0
  | 0, 0, h => by omega
  | 0, k + 1, _ => by
    rw [Function.iterate_succ_apply]
    have h0 : fwdDiff (fun x : ℕ ↦ (x : ℚ) ^ 0) = fun _ ↦ 0 := by
      funext x
      simp [fwdDiff]
    rw [h0, fwdDiff_iterate_zero]
  | m + 1, 0, h => by omega
  | m + 1, k + 1, h => by
    rw [Function.iterate_succ_apply]
    have hstep : fwdDiff (fun x : ℕ ↦ (x : ℚ) ^ (m + 1)) =
        fun x : ℕ ↦ ∑ j ∈ range (m + 1), (((m + 1).choose j : ℕ) : ℚ) * (x : ℚ) ^ j := by
      funext x
      rw [fwdDiff_apply]
      push_cast
      have hbinom := add_pow (x : ℚ) 1 (m + 1)
      rw [sum_range_succ] at hbinom
      simp only [Nat.choose_self, Nat.cast_one, one_pow, mul_one] at hbinom
      have hcomm : ∑ j ∈ range (m + 1), (x : ℚ) ^ j * ((m + 1).choose j : ℚ) =
          ∑ j ∈ range (m + 1), ((m + 1).choose j : ℚ) * (x : ℚ) ^ j := by
        refine sum_congr rfl fun j _ ↦ mul_comm _ _
      linarith [hbinom, hcomm]
    rw [hstep, fwdDiff_iterate_sum]
    funext x
    refine sum_eq_zero fun j hj ↦ ?_
    have hj_lt : j < k := by
      have := mem_range.mp hj
      omega
    have hcm := congrFun (fwdDiff_iterate_const_mul k (((m + 1).choose j : ℕ) : ℚ)
      (fun y : ℕ ↦ (y : ℚ) ^ j)) x
    rw [hcm, fwdDiff_iterate_pow_eq_zero_of_lt j k hj_lt, mul_zero]

lemma fwdDiff_iterate_poly_eval_eq_zero (P : ℚ[X]) {k : ℕ} (hk : P.natDegree < k) :
    fwdDiff^[k] (fun x : ℕ ↦ P.eval (x : ℚ)) = fun _ ↦ 0 := by
  have hexp : (fun x : ℕ ↦ P.eval (x : ℚ)) =
      fun x : ℕ ↦ ∑ m ∈ range (P.natDegree + 1), P.coeff m * (x : ℚ) ^ m := by
    funext x
    exact P.eval_eq_sum_range (x : ℚ)
  rw [hexp, fwdDiff_iterate_sum]
  funext x
  refine sum_eq_zero fun m hm ↦ ?_
  have hm_lt : m < k := lt_of_le_of_lt (Nat.lt_succ_iff.mp (mem_range.mp hm)) hk
  have hcm := congrFun (fwdDiff_iterate_const_mul k (P.coeff m) (fun y : ℕ ↦ (y : ℚ) ^ m)) x
  rw [hcm, fwdDiff_iterate_pow_eq_zero_of_lt m k hm_lt, mul_zero]

lemma fwdDiff_iterate_intCast_rat (k : ℕ) (f : ℕ → ℤ) :
    fwdDiff^[k] (fun x : ℕ ↦ (f x : ℚ)) = fun x : ℕ ↦ ((fwdDiff^[k] f x : ℤ) : ℚ) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext x
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    simp [fwdDiff]

/-- **Constructive Subsequence Non-Polynomiality (`SampledGrowth.tex`, §§1.1–1.2):**
For any strictly increasing sequence `X : ℕ → ℕ` and nonzero integer weights `c : ℕ → ℤ`,
`sparseJet a X c` agrees on `ℕ` with NO polynomial `P ∈ ℚ[X]`. -/
theorem sparseJet_not_polynomial (a : ℕ) {X : ℕ → ℕ} (hX : StrictMono X)
    {c : ℕ → ℤ} (hc : ∀ r, c r ≠ 0) (P : Polynomial ℚ) :
    ∃ x : ℕ, (sparseJet a X c x : ℚ) ≠ P.eval (x : ℚ) := by
  by_contra hall
  have hfun : (fun x : ℕ ↦ (sparseJet a X c x : ℚ)) = fun x : ℕ ↦ P.eval (x : ℚ) := by
    funext x
    by_contra hne
    exact hall ⟨x, hne⟩
  have hdeg_lt : P.natDegree < X P.natDegree + 1 :=
    Nat.lt_succ_of_le (hX.id_le P.natDegree)
  have hzero := congrFun (fwdDiff_iterate_poly_eval_eq_zero P hdeg_lt) 0
  rw [← hfun, fwdDiff_iterate_intCast_rat] at hzero
  change ((fwdDiff^[X P.natDegree + 1] (sparseJet a X c) 0 : ℤ) : ℚ) = 0 at hzero
  have hne_int : fwdDiff^[X P.natDegree + 1] (sparseJet a X c) 0 ≠ 0 :=
    sparseJet_fwdDiff_ne_zero a hX hc P.natDegree
  exact hne_int (by exact_mod_cast hzero)

/-- Binary `±1` sign choice `ε r ↦ ±1` for the continuum family of sparse Mahler series. -/
def signWeight (ε : ℕ → Bool) (r : ℕ) : ℤ :=
  if ε r then 1 else -1

lemma signWeight_ne_zero (ε : ℕ → Bool) (r : ℕ) : signWeight ε r ≠ 0 := by
  unfold signWeight
  cases ε r <;> norm_num

/-- Signed sparse Mahler series `ε ↦ sparseJet a X (signWeight ε)`. -/
def signedSparseJet (a : ℕ) (X : ℕ → ℕ) (ε : ℕ → Bool) : ℕ → ℤ :=
  sparseJet a X (signWeight ε)

/-- **Continuum Family Injectivity (`SampledGrowth.tex`, Theorems 1.1 & 2.4):**
Distinct binary sign sequences `ε₁ ≠ ε₂ : ℕ → Bool` produce distinct functions on `ℕ`. -/
theorem signedSparseJet_injective (a : ℕ) {X : ℕ → ℕ} (hX : StrictMono X) :
    Function.Injective (signedSparseJet a X) := by
  intro ε₁ ε₂ heq
  funext r
  have hdiff : fwdDiff^[X r + 1] (signedSparseJet a X ε₁) 0 =
      fwdDiff^[X r + 1] (signedSparseJet a X ε₂) 0 := by
    rw [heq]
  unfold signedSparseJet at hdiff
  rw [sparseJet_fwdDiff_at_gap a hX, sparseJet_fwdDiff_at_gap a hX] at hdiff
  have hmod_ne : (mahlerMod1 a (X r + 1) : ℤ) ≠ 0 := by
    exact_mod_cast (mahlerMod1_pos a (X r + 1)).ne'
  have hsw : signWeight ε₁ r = signWeight ε₂ r := mul_right_cancel₀ hmod_ne hdiff
  unfold signWeight at hsw
  cases h1 : ε₁ r <;> cases h2 : ε₂ r
  · rfl
  · rw [h1, h2] at hsw; norm_num at hsw
  · rw [h1, h2] at hsw; norm_num at hsw
  · rfl

/-- **Continuum Non-Polynomial Jet Family (`SampledGrowth.tex`, §§1–2):**
For `a ≥ 1` and `StrictMono X`, every member `signedSparseJet a X ε` (`ε : ℕ → Bool`) vanishes
at `0`, satisfies `f(x + p^a) ≡ f(x) (mod p)` globally across all primes `p`, and is
non-polynomial over `ℚ`. -/
theorem signedSparseJet_family_properties {a : ℕ} (ha : 1 ≤ a) {X : ℕ → ℕ} (hX : StrictMono X)
    (ε : ℕ → Bool) :
    signedSparseJet a X ε 0 = 0 ∧
      (∀ p : ℕ, p.Prime → ∀ x : ℕ,
        (p : ℤ) ∣ signedSparseJet a X ε (x + p ^ a) - signedSparseJet a X ε x) ∧
      (∀ P : Polynomial ℚ, ∃ x : ℕ, (signedSparseJet a X ε x : ℚ) ≠ P.eval (x : ℚ)) := by
  refine ⟨sparseJet_zero a X (signWeight ε), ?_, ?_⟩
  · intro p hp x
    exact sparseJet_mod_prime_period ha hX (signWeight ε) hp x
  · exact sparseJet_not_polynomial a hX (signWeight_ne_zero ε)

end ArithmeticJets.SampledGrowth

