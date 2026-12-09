/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.RingTheory.Polynomial.Basic

/-!
# Shifted-Progression `p`-Adic Polynomial Interpolation, Trace Moduli `C_{s, j}`,
# and Exponential Growth Separation

Formalizes Section 3.3 (`lines 920–967`) of `Jet-extensions.tex` without unproved hypotheses:

1. **Shifted-Progression Trace Moduli `C_{s, j}` & Rescaled Binomial `p`-Integrality:**
   - `traceModulus s j = ∏_{p ≤ j, p prime} p ^ (v_p(⌊j / p^s⌋!))`, with Legendre identities
     `traceModulus_factorization_eq_sum_gt` and `traceModulus_factorization_add_prefix`.
   - `rescaledFallingPoly_coeff_dvd` and `traceModulus_mul_rescaledBinomPoly_isPIntegral`:
     `C_{s, j} * binom(b + p^s Y, j) ∈ ℚ[Y]` has `p`-integral coefficients for every prime `p`,
     `s ≥ 1`, and `b : ℤ`.

2. **Exact `p`-Integral Progression Interpolation Equivalence (`Jet-extensions` §3.3 (2) ↔ (3)):**
   - `shifted_progression_interp_iff_traceModulus_dvd`: for any `f : ℕ → ℤ` and `s ≥ 1`, every
     shifted progression `n ↦ f (b + p ^ s * n)` (`p` prime, `0 ≤ b < p ^ s`) admits finite-prefix
     interpolation by `p`-integral polynomials in `ℚ[Y]` iff `(traceModulus s j : ℤ) ∣ Δ^j f(0)`
     for all `j : ℕ`.

3. **Strict Separation Witness `4 · binom(x, 8)` & Exponential Asymptotic Growth Rate:**
   - `sepWitness_congr_prime_sq`, `traceModulus_one_eight`, `sepWitness_fwdDiffIter_eight`,
     `not_traceModulus_one_eight_dvd`, and `not_exists_twoIntegral_interp_sepWitness`.
   - `summable_traceGrowth_term`, `tendsto_log_traceModulus_div`, and `traceGrowth_limit_pos`:
     `lim_{j → ∞} log(C_{s, j}) / j = ∑_p log p / (p^s (p - 1)) > 0`.
-/

@[expose] public section

namespace ArithmeticJets.ShiftedProgressionTrace

open scoped Classical

/-! ## Section 1: Shifted-Progression Trace Moduli `C_{s, j}` & Legendre Identities -/

/-- Shifted-progression trace modulus
`C_{s, j} = ∏_{p ≤ j, p prime} p ^ (v_p(⌊j / p ^ s⌋!))`. -/
def traceModulus (s j : ℕ) : ℕ :=
  ∏ p ∈ (Finset.range (j + 1)).filter Nat.Prime,
    p ^ ((j / p ^ s).factorial.factorization p)

/-- `traceModulus s j` is strictly positive for all `s, j : ℕ`. -/
theorem traceModulus_pos (s j : ℕ) : 0 < traceModulus s j :=
  Finset.prod_pos fun _ hp => pow_pos (Finset.mem_filter.mp hp).2.pos _

/-- Elementary Legendre formula: for every prime `p` and `n ≤ M`,
`n.factorial.factorization p = ∑ k ∈ Finset.Icc 1 M, n / p ^ k`. -/
theorem factorial_factorization_eq_sum {p : ℕ} (hp : p.Prime) :
    ∀ {n M : ℕ}, n ≤ M →
      n.factorial.factorization p = ∑ k ∈ Finset.Icc 1 M, n / p ^ k := by
  intro n
  induction n with
  | zero =>
      intro M _
      simp
  | succ n ih =>
      intro M hM
      rw [Nat.factorial_succ, Nat.factorization_mul (Nat.succ_ne_zero n) (Nat.factorial_ne_zero n),
        Finsupp.add_apply, ih (by omega : n ≤ M)]
      have hstep :
          ∀ k ∈ Finset.Icc 1 M,
            (n + 1) / p ^ k = n / p ^ k + if p ^ k ∣ n + 1 then 1 else 0 := by
        intro k _
        have hpos : 0 < p ^ k := pow_pos hp.pos k
        by_cases hdvd : p ^ k ∣ n + 1
        · obtain ⟨q, hq⟩ := hdvd
          have hq_pos : 1 ≤ q := by
            by_contra h0
            have : q = 0 := by omega
            subst this; omega
          have h1 : (n + 1) / p ^ k = q := by
            rw [hq, Nat.mul_div_cancel_left q hpos]
          have h2 : n / p ^ k = q - 1 := by
            have hn_eq : n = p ^ k * (q - 1) + (p ^ k - 1) := by
              have : p ^ k * q = p ^ k * (q - 1) + p ^ k := by
                rw [← Nat.mul_add_one, Nat.sub_add_cancel hq_pos]
              omega
            rw [hn_eq, Nat.mul_add_div hpos, Nat.div_eq_of_lt (by omega : p ^ k - 1 < p ^ k),
              add_zero]
          have hdvd' : p ^ k ∣ n + 1 := ⟨q, hq⟩
          simp only [hdvd', ↓reduceIte, h1, h2]
          omega
        · have hmod : (n + 1) % p ^ k ≠ 0 := fun h0 => hdvd (Nat.dvd_of_mod_eq_zero h0)
          have h1 : (n + 1) / p ^ k = n / p ^ k := by
            have hdiv := Nat.div_add_mod (n + 1) (p ^ k)
            have hlt : (n + 1) % p ^ k < p ^ k := Nat.mod_lt _ hpos
            have hn_eq : n = p ^ k * ((n + 1) / p ^ k) + ((n + 1) % p ^ k - 1) := by omega
            have h2 : n / p ^ k = (n + 1) / p ^ k := by
              conv_lhs => rw [hn_eq]
              rw [Nat.mul_add_div hpos,
                Nat.div_eq_of_lt (by omega : (n + 1) % p ^ k - 1 < p ^ k), add_zero]
            exact h2.symm
          simp only [hdvd, ↓reduceIte, add_zero, h1]
      rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, add_comm]
      congr 1
      have hvp_le : (n + 1).factorization p ≤ M := by
        have hpow_le : p ^ ((n + 1).factorization p) ≤ n + 1 :=
          Nat.le_of_dvd (Nat.succ_pos n) (Nat.ordProj_dvd (n + 1) p)
        have hlt_pow : (n + 1).factorization p < p ^ ((n + 1).factorization p) :=
          Nat.lt_pow_self hp.one_lt
        omega
      have hfilter :
          (∑ k ∈ Finset.Icc 1 M, if p ^ k ∣ n + 1 then 1 else 0) =
            ((Finset.Icc 1 M).filter (fun k => p ^ k ∣ n + 1)).card := by
        rw [Finset.sum_boole, Nat.cast_id]
      rw [hfilter]
      have hset :
          (Finset.Icc 1 M).filter (fun k => p ^ k ∣ n + 1) =
            Finset.Icc 1 ((n + 1).factorization p) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_Icc]
        rw [hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero n)]
        constructor
        · rintro ⟨⟨hk1, _⟩, hk2⟩; exact ⟨hk1, hk2⟩
        · rintro ⟨hk1, hk2⟩; exact ⟨⟨hk1, le_trans hk2 hvp_le⟩, hk2⟩
      rw [hset, Nat.card_Icc]
      change (n + 1).factorization p = (n + 1).factorization p + 1 - 1
      omega

/-- Exact `p`-adic valuation of `traceModulus s j` for every prime `p`. -/
theorem traceModulus_factorization {s j p : ℕ} (hp : p.Prime) :
    (traceModulus s j).factorization p = (j / p ^ s).factorial.factorization p := by
  unfold traceModulus
  rw [Nat.factorization_prod (fun q hq => pow_ne_zero _ (Finset.mem_filter.mp hq).2.ne_zero)]
  have hsum_apply :
      ∀ (S : Finset ℕ) (g : ℕ → (ℕ →₀ ℕ)) (x : ℕ),
        (∑ q ∈ S, g q) x = ∑ q ∈ S, g q x := by
    intro S g x
    induction S using Finset.induction_on with
    | empty => simp
    | insert a t ha _ => simp [Finset.sum_insert ha]
  rw [hsum_apply]
  by_cases hpj : p ≤ j
  · have hmem : p ∈ (Finset.range (j + 1)).filter Nat.Prime :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩
    rw [Finset.sum_eq_single p]
    · rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hp.factorization_self, mul_one]
    · intro q hq hqp
      have hq_prime : q.Prime := (Finset.mem_filter.mp hq).2
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hq_prime.factorization]
      simp [hqp]
    · intro hnot; exact absurd hmem hnot
  · have hzero_lhs :
        ∑ q ∈ (Finset.range (j + 1)).filter Nat.Prime,
            (q ^ ((j / q ^ s).factorial.factorization q)).factorization p = 0 := by
      refine Finset.sum_eq_zero fun q hq => ?_
      have hq_lt : q < j + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hq).1
      have hqp : q ≠ p := by omega
      have hq_prime : q.Prime := (Finset.mem_filter.mp hq).2
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hq_prime.factorization]
      simp [hqp]
    rw [hzero_lhs]
    have hlt_j : j / p ^ s < p := lt_of_le_of_lt (Nat.div_le_self j (p ^ s)) (by omega)
    symm
    rw [factorial_factorization_eq_sum hp (le_rfl : j / p ^ s ≤ j / p ^ s)]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hle_pk : p ≤ p ^ k := le_self_pow₀ hp.one_lt.le (by omega)
    exact Nat.div_eq_of_lt (lt_of_lt_of_le hlt_j hle_pk)

/-- Sum-of-floors form: `(traceModulus s j).factorization p = ∑_{k = s + 1}^{s + j} ⌊j / p^k⌋`. -/
theorem traceModulus_factorization_eq_sum_gt {s j p : ℕ} (hp : p.Prime) :
    (traceModulus s j).factorization p =
      ∑ k ∈ Finset.Icc (s + 1) (s + j), j / p ^ k := by
  rw [traceModulus_factorization hp,
    factorial_factorization_eq_sum hp (Nat.div_le_self j (p ^ s))]
  refine Finset.sum_bij (fun k _ => s + k) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_Icc] at hk ⊢
    omega
  · intro k₁ _ k₂ _ heq; omega
  · intro m hm
    simp only [Finset.mem_Icc] at hm
    exact ⟨m - s, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro k _
    rw [Nat.div_div_eq_div_mul, ← pow_add]

/-- Exact split identity:
`v_p(traceModulus s j) + ∑_{k = 1}^s ⌊j / p^k⌋ = v_p(j!)`. -/
theorem traceModulus_factorization_add_prefix {s j p : ℕ} (hp : p.Prime) :
    (traceModulus s j).factorization p + ∑ k ∈ Finset.Icc 1 s, j / p ^ k =
      j.factorial.factorization p := by
  rw [traceModulus_factorization_eq_sum_gt hp,
    factorial_factorization_eq_sum hp (by omega : j ≤ s + j)]
  have hdisj : Disjoint (Finset.Icc 1 s) (Finset.Icc (s + 1) (s + j)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_Icc] at hk1 hk2
    omega
  have hunion : Finset.Icc 1 s ∪ Finset.Icc (s + 1) (s + j) = Finset.Icc 1 (s + j) := by
    ext k
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  rw [add_comm, ← Finset.sum_union hdisj, hunion]

/-! ## Section 2: `p`-Integral Polynomials & Rescaled Binomial `p`-Integrality -/

/-- A rational number `q : ℚ` is `p`-integral (`q ∈ ℤ_(p)`) if `¬ (p ∣ q.den)`. -/
def IsPIntegralRat (p : ℕ) (q : ℚ) : Prop :=
  ¬ (p ∣ q.den)

/-- A rational polynomial `P : Polynomial ℚ` is `p`-integral if every coefficient is
`p`-integral. -/
def IsPIntegralPoly (p : ℕ) (P : Polynomial ℚ) : Prop :=
  ∀ m : ℕ, IsPIntegralRat p (P.coeff m)

/-- Every integer cast `(z : ℚ)` is `p`-integral for any prime `p`. -/
theorem isPIntegralRat_intCast {p : ℕ} (hp : p.Prime) (z : ℤ) :
    IsPIntegralRat p (z : ℚ) := by
  simp [IsPIntegralRat, hp.ne_one]

/-- `IsPIntegralRat p` is closed under addition. -/
theorem IsPIntegralRat.add {p : ℕ} (hp : p.Prime) {a b : ℚ}
    (ha : IsPIntegralRat p a) (hb : IsPIntegralRat p b) :
    IsPIntegralRat p (a + b) := by
  intro hdvd
  have hden : (a + b).den ∣ a.den * b.den := Rat.add_den_dvd a b
  rcases hp.dvd_mul.mp (dvd_trans hdvd hden) with h1 | h2
  · exact ha h1
  · exact hb h2

/-- `IsPIntegralRat p` is closed under negation. -/
theorem IsPIntegralRat.neg {p : ℕ} {a : ℚ} (ha : IsPIntegralRat p a) :
    IsPIntegralRat p (-a) := by
  simpa [IsPIntegralRat] using ha

/-- `IsPIntegralRat p` is closed under subtraction. -/
theorem IsPIntegralRat.sub {p : ℕ} (hp : p.Prime) {a b : ℚ}
    (ha : IsPIntegralRat p a) (hb : IsPIntegralRat p b) :
    IsPIntegralRat p (a - b) := by
  rw [sub_eq_add_neg]
  exact ha.add hp hb.neg

/-- `IsPIntegralRat p` is closed under multiplication. -/
theorem IsPIntegralRat.mul {p : ℕ} (hp : p.Prime) {a b : ℚ}
    (ha : IsPIntegralRat p a) (hb : IsPIntegralRat p b) :
    IsPIntegralRat p (a * b) := by
  intro hdvd
  have hden : (a * b).den ∣ a.den * b.den := Rat.mul_den_dvd a b
  rcases hp.dvd_mul.mp (dvd_trans hdvd hden) with h1 | h2
  · exact ha h1
  · exact hb h2

/-- `IsPIntegralRat p` is closed under finite sums. -/
theorem isPIntegralRat_sum {p : ℕ} (hp : p.Prime) {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, IsPIntegralRat p (f i)) :
    IsPIntegralRat p (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using isPIntegralRat_intCast hp 0
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add hp
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Quotient criterion: `(a : ℚ) / (b : ℚ)` (`b ≠ 0`) is `p`-integral iff
`((p ^ (b.factorization p) : ℕ) : ℤ) ∣ a`. -/
theorem isPIntegralRat_int_div_nat_iff {p : ℕ} (hp : p.Prime) (a : ℤ) {b : ℕ} (hb : b ≠ 0) :
    IsPIntegralRat p ((a : ℚ) / (b : ℚ)) ↔
      ((p ^ (b.factorization p) : ℕ) : ℤ) ∣ a := by
  set q : ℚ := (a : ℚ) / (b : ℚ)
  have hq_mul : (q.num : ℤ) * (b : ℤ) = a * (q.den : ℤ) := by
    have hq_eq : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / (b : ℚ) := Rat.num_div_den q
    have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hb_ne : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb
    have hmul : (q.num : ℚ) * (b : ℚ) = (a : ℚ) * (q.den : ℚ) := by
      field_simp at hq_eq
      linarith
    exact_mod_cast hmul
  constructor
  · intro hint
    have hdvd_mul : ((p ^ (b.factorization p) : ℕ) : ℤ) ∣ a * (q.den : ℤ) := by
      rw [← hq_mul]
      exact dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr (Nat.ordProj_dvd b p)) _
    have hcop : IsCoprime ((p ^ (b.factorization p) : ℕ) : ℤ) (q.den : ℤ) := by
      have hncop : Nat.Coprime (p ^ (b.factorization p)) q.den :=
        (hp.coprime_iff_not_dvd.mpr hint).pow_left _
      exact Nat.isCoprime_iff_coprime.mpr hncop
    exact hcop.dvd_of_dvd_mul_right hdvd_mul
  · intro hdvd hpdvd
    have hcop_rat : Nat.Coprime q.num.natAbs q.den := q.reduced
    have hndvd_num : ¬ (p ∣ q.num.natAbs) := fun h =>
      hp.not_dvd_one (hcop_rat ▸ Nat.dvd_gcd h hpdvd)
    have hq_abs : q.num.natAbs * b = a.natAbs * q.den := by
      have habs := congrArg Int.natAbs hq_mul
      simpa [Int.natAbs_mul] using habs
    by_cases ha0 : a = 0
    · subst ha0
      have hq0 : q = 0 := by dsimp [q]; simp
      rw [hq0] at hpdvd
      exact hp.ne_one (Nat.dvd_one.mp hpdvd)
    · have ha_ne : a.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr ha0
      have hnum_ne : q.num.natAbs ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hq_abs
        exact mul_ne_zero ha_ne q.den_nz hq_abs.symm
      have hv_eq := congrArg (fun n => n.factorization p) hq_abs
      rw [Nat.factorization_mul hnum_ne hb, Nat.factorization_mul ha_ne q.den_nz,
        Finsupp.add_apply, Finsupp.add_apply] at hv_eq
      have hv_num : q.num.natAbs.factorization p = 0 :=
        Nat.factorization_eq_zero_of_not_dvd hndvd_num
      have hv_den : 1 ≤ q.den.factorization p := by
        have := (hp.pow_dvd_iff_le_factorization q.den_nz).mp (by simpa using hpdvd : p ^ 1 ∣ q.den)
        exact this
      have hv_a : b.factorization p ≤ a.natAbs.factorization p := by
        have hdvd_nat : p ^ (b.factorization p) ∣ a.natAbs := Int.ofNat_dvd_left.mp hdvd
        exact (hp.pow_dvd_iff_le_factorization ha_ne).mp hdvd_nat
      omega

/-- `IsPIntegralPoly p` is closed under addition. -/
theorem IsPIntegralPoly.add {p : ℕ} (hp : p.Prime) {P Q : Polynomial ℚ}
    (hP : IsPIntegralPoly p P) (hQ : IsPIntegralPoly p Q) :
    IsPIntegralPoly p (P + Q) := fun m => by
  rw [Polynomial.coeff_add]
  exact (hP m).add hp (hQ m)

/-- `IsPIntegralPoly p` is closed under subtraction. -/
theorem IsPIntegralPoly.sub {p : ℕ} (hp : p.Prime) {P Q : Polynomial ℚ}
    (hP : IsPIntegralPoly p P) (hQ : IsPIntegralPoly p Q) :
    IsPIntegralPoly p (P - Q) := fun m => by
  rw [Polynomial.coeff_sub]
  exact (hP m).sub hp (hQ m)

/-- `IsPIntegralPoly p` is closed under scalar multiplication by a `p`-integral rational. -/
theorem IsPIntegralPoly.C_mul {p : ℕ} (hp : p.Prime) {c : ℚ} (hc : IsPIntegralRat p c)
    {P : Polynomial ℚ} (hP : IsPIntegralPoly p P) :
    IsPIntegralPoly p (Polynomial.C c * P) := fun m => by
  rw [Polynomial.coeff_C_mul]
  exact hc.mul hp (hP m)

/-- `IsPIntegralPoly p` is closed under finite sums. -/
theorem isPIntegralPoly_sum {p : ℕ} (hp : p.Prime) {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial ℚ) (hf : ∀ i ∈ s, IsPIntegralPoly p (f i)) :
    IsPIntegralPoly p (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty =>
      intro m; simpa using isPIntegralRat_intCast hp 0
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add hp
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Evaluating a `p`-integral polynomial at any integer `(z : ℚ)` yields a `p`-integral rational. -/
theorem IsPIntegralPoly.eval_int {p : ℕ} (hp : p.Prime) {P : Polynomial ℚ}
    (hP : IsPIntegralPoly p P) (z : ℤ) :
    IsPIntegralRat p (P.eval (z : ℚ)) := by
  rw [Polynomial.eval_eq_sum_range]
  refine isPIntegralRat_sum hp _ _ fun i _ => ?_
  have hz : IsPIntegralRat p ((z ^ i : ℤ) : ℚ) := isPIntegralRat_intCast hp (z ^ i)
  push_cast at hz
  exact (hP i).mul hp hz

/-- Rescaled falling-factorial polynomial `∏_{i < j} ((b - i) + step * X)` in `ℤ[X]`. -/
noncomputable def rescaledFallingPoly (b : ℤ) (step j : ℕ) : Polynomial ℤ :=
  ∏ i ∈ Finset.range j,
    (Polynomial.C (b - (i : ℤ)) + Polynomial.C (step : ℤ) * Polynomial.X)

/-- Rescaled binomial polynomial `binom(b + step * X, j)` in `ℚ[X]`. -/
noncomputable def rescaledBinomPoly (b : ℤ) (step j : ℕ) : Polynomial ℚ :=
  Polynomial.C ((j.factorial : ℚ)⁻¹) *
    (rescaledFallingPoly b step j).map (Int.castRingHom ℚ)

/-- Evaluating `rescaledBinomPoly (b : ℤ) step j` at `(n : ℚ)` equals
`(Nat.choose (b + step * n) j : ℚ)`. -/
theorem rescaledBinomPoly_eval_nat (b step j n : ℕ) :
    (rescaledBinomPoly (b : ℤ) step j).eval (n : ℚ) =
      (Nat.choose (b + step * n) j : ℚ) := by
  unfold rescaledBinomPoly rescaledFallingPoly
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map]
  have hev_prod :
      Polynomial.eval₂ (Int.castRingHom ℚ) (n : ℚ)
          (∏ i ∈ Finset.range j,
            (Polynomial.C ((b : ℤ) - (i : ℤ)) + Polynomial.C (step : ℤ) * Polynomial.X)) =
        ∏ i ∈ Finset.range j,
          Polynomial.eval₂ (Int.castRingHom ℚ) (n : ℚ)
            (Polynomial.C ((b : ℤ) - (i : ℤ)) + Polynomial.C (step : ℤ) * Polynomial.X) :=
    map_prod (Polynomial.eval₂RingHom (Int.castRingHom ℚ) (n : ℚ)) _ _
  rw [hev_prod]
  have hprod :
      (∏ i ∈ Finset.range j,
          Polynomial.eval₂ (Int.castRingHom ℚ) (n : ℚ)
            (Polynomial.C ((b : ℤ) - (i : ℤ)) + Polynomial.C (step : ℤ) * Polynomial.X)) =
        (((b + step * n).descFactorial j : ℕ) : ℚ) := by
    have hnat : ∀ m k : ℕ,
        (∏ i ∈ Finset.range k, ((m : ℚ) - (i : ℚ))) = ((m.descFactorial k : ℕ) : ℚ) := by
      intro m k
      induction k with
      | zero => simp
      | succ k ih =>
          by_cases hkm : k ≤ m
          · rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ, Nat.cast_mul,
              Nat.cast_sub hkm, mul_comm]
          · have hlt : m < k + 1 := by omega
            rw [Nat.descFactorial_of_lt hlt, Nat.cast_zero]
            exact Finset.prod_eq_zero (Finset.mem_range.mpr hlt) (sub_self _)
    rw [← hnat (b + step * n) j]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_C, Polynomial.eval₂_mul,
      Polynomial.eval₂_X, Int.coe_castRingHom]
    push_cast
    ring
  rw [hprod, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))]

/-- **Coefficientwise `p`-Divisibility of Rescaled Falling Factorials:**
For every prime `p`, `s ≥ 1`, `b : ℤ`, and `j : ℕ`,
`p ^ (∑_{k = 1}^s ⌊j / p^k⌋)` divides every coefficient of `rescaledFallingPoly b (p ^ s) j`. -/
theorem rescaledFallingPoly_coeff_dvd {p : ℕ} (hp : p.Prime) (s : ℕ) (b : ℤ) (j m : ℕ) :
    ((p ^ (∑ k ∈ Finset.Icc 1 s, j / p ^ k) : ℕ) : ℤ) ∣
      (rescaledFallingPoly b (p ^ s) j).coeff m := by
  let e : ℕ → ℕ := fun i =>
    if b - (i : ℤ) = 0 then s else min s ((b - (i : ℤ)).natAbs.factorization p)
  have hfac_dvd : ∀ i : ℕ,
      Polynomial.C ((p ^ (e i) : ℕ) : ℤ) ∣
        (Polynomial.C (b - (i : ℤ)) + Polynomial.C ((p ^ s : ℕ) : ℤ) * Polynomial.X) := by
    intro i
    have he_le : e i ≤ s := by
      dsimp [e]; split_ifs <;> [exact le_rfl; exact min_le_left _ _]
    have hdvd_bi : ((p ^ (e i) : ℕ) : ℤ) ∣ (b - (i : ℤ)) := by
      dsimp [e]
      split_ifs with h0
      · rw [h0]; exact dvd_zero _
      · have hle : min s ((b - (i : ℤ)).natAbs.factorization p) ≤
            (b - (i : ℤ)).natAbs.factorization p := min_le_right _ _
        have hnat : p ^ (min s ((b - (i : ℤ)).natAbs.factorization p)) ∣
            (b - (i : ℤ)).natAbs :=
          (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr h0)).mpr hle
        exact Int.ofNat_dvd_left.mpr hnat
    have hdvd_ps : ((p ^ (e i) : ℕ) : ℤ) ∣ ((p ^ s : ℕ) : ℤ) :=
      Int.ofNat_dvd.mpr (Nat.pow_dvd_pow p he_le)
    rcases hdvd_bi with ⟨q₁, hq₁⟩
    rcases hdvd_ps with ⟨q₂, hq₂⟩
    refine ⟨Polynomial.C q₁ + Polynomial.C q₂ * Polynomial.X, ?_⟩
    rw [hq₁, hq₂, map_mul, map_mul]
    ring
  have hprod_dvd :
      Polynomial.C ((p ^ (∑ i ∈ Finset.range j, e i) : ℕ) : ℤ) ∣
        rescaledFallingPoly b (p ^ s) j := by
    unfold rescaledFallingPoly
    have hpow_prod :
        Polynomial.C ((p ^ (∑ i ∈ Finset.range j, e i) : ℕ) : ℤ) =
          ∏ i ∈ Finset.range j, Polynomial.C ((p ^ (e i) : ℕ) : ℤ) := by
      rw [← map_prod, ← Nat.cast_prod, ← Finset.prod_pow_eq_pow_sum]
    rw [hpow_prod]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ => hfac_dvd i
  have hsum_ge :
      (∑ k ∈ Finset.Icc 1 s, j / p ^ k) ≤ ∑ i ∈ Finset.range j, e i := by
    have he_eq : ∀ i : ℕ,
        e i = ∑ k ∈ Finset.Icc 1 s, if ((p ^ k : ℕ) : ℤ) ∣ (b - (i : ℤ)) then 1 else 0 := by
      intro i
      rw [Finset.sum_boole, Nat.cast_id]
      have hset :
          (Finset.Icc 1 s).filter (fun k => ((p ^ k : ℕ) : ℤ) ∣ (b - (i : ℤ))) =
            Finset.Icc 1 (e i) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_Icc]
        dsimp [e]
        split_ifs with h0
        · rw [h0]; simp
        · rw [← Nat.cast_pow, Int.ofNat_dvd_left,
            hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr h0)]
          omega
      rw [hset, Nat.card_Icc]
      omega
    calc (∑ k ∈ Finset.Icc 1 s, j / p ^ k)
        ≤ ∑ k ∈ Finset.Icc 1 s,
            ∑ i ∈ Finset.range j, if ((p ^ k : ℕ) : ℤ) ∣ (b - (i : ℤ)) then 1 else 0 := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [Finset.sum_boole, Nat.cast_id]
          set M := p ^ k
          have hM_pos : 0 < M := pow_pos hp.pos k
          have hM_int : (0 : ℤ) < (M : ℤ) := Nat.cast_pos.mpr hM_pos
          set r₀ : ℕ := (b % (M : ℤ)).toNat
          have hr₀_lt : r₀ < M := by
            have hnn := Int.emod_nonneg b hM_int.ne'
            have hlt := Int.emod_lt_of_pos b hM_int
            omega
          have hr₀_cast : (r₀ : ℤ) = b % (M : ℤ) :=
            Int.toNat_of_nonneg (Int.emod_nonneg b hM_int.ne')
          let inj : ℕ → ℕ := fun t => t * M + r₀
          have hcard :
              (Finset.range (j / M)).card ≤
                ((Finset.range j).filter
                  (fun i : ℕ => ((M : ℕ) : ℤ) ∣ (b - (i : ℤ)))).card := by
            refine Finset.card_le_card_of_injOn inj ?_ ?_
            · intro t ht
              have ht_lt : t < j / M := Finset.mem_range.mp ht
              refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
              · have hmul : (t + 1) * M ≤ (j / M) * M :=
                  Nat.mul_le_mul_right M (by omega)
                have hdiv_le : (j / M) * M ≤ j := Nat.div_mul_le_self j M
                dsimp [inj]
                nlinarith
              · dsimp [inj]
                refine ⟨b / (M : ℤ) - (t : ℤ), ?_⟩
                have hdiv := Int.emod_add_mul_ediv b (M : ℤ)
                linarith
            · intro t₁ _ t₂ _ heq
              dsimp [inj] at heq
              have hmul : t₁ * M = t₂ * M := by omega
              exact Nat.eq_of_mul_eq_mul_right hM_pos hmul
          simpa [Finset.card_range] using hcard
      _ = ∑ i ∈ Finset.range j,
            ∑ k ∈ Finset.Icc 1 s, if ((p ^ k : ℕ) : ℤ) ∣ (b - (i : ℤ)) then 1 else 0 :=
          Finset.sum_comm
      _ = ∑ i ∈ Finset.range j, e i :=
          Finset.sum_congr rfl fun i _ => (he_eq i).symm
  rcases hprod_dvd with ⟨Q, hQ⟩
  have hcoeff : (rescaledFallingPoly b (p ^ s) j).coeff m =
      ((p ^ (∑ i ∈ Finset.range j, e i) : ℕ) : ℤ) * Q.coeff m := by
    rw [hQ, Polynomial.coeff_C_mul]
  rw [hcoeff]
  exact dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr (Nat.pow_dvd_pow p hsum_ge)) _

/-- **Rescaled Binomial `p`-Integrality:**
For every prime `p`, `s : ℕ`, `b : ℤ`, and `j : ℕ`,
`C_{s, j} * binom(b + p^s Y, j) ∈ ℚ[Y]` has `p`-integral coefficients. -/
theorem traceModulus_mul_rescaledBinomPoly_isPIntegral {p : ℕ} (hp : p.Prime)
    (s : ℕ) (b : ℤ) (j : ℕ) :
    IsPIntegralPoly p (Polynomial.C (traceModulus s j : ℚ) * rescaledBinomPoly b (p ^ s) j) := by
  intro m
  unfold rescaledBinomPoly
  rw [← mul_assoc, ← map_mul, Polynomial.coeff_C_mul, Polynomial.coeff_map, Int.coe_castRingHom]
  have hq :
      ((traceModulus s j : ℚ) * (j.factorial : ℚ)⁻¹) *
          ((rescaledFallingPoly b (p ^ s) j).coeff m : ℚ) =
        (((traceModulus s j : ℤ) * (rescaledFallingPoly b (p ^ s) j).coeff m : ℤ) : ℚ) /
          (j.factorial : ℚ) := by
    push_cast
    ring
  rw [hq, isPIntegralRat_int_div_nat_iff hp _ (Nat.factorial_ne_zero j)]
  rw [← traceModulus_factorization_add_prefix hp, pow_add, Nat.cast_mul]
  exact mul_dvd_mul
    (Int.ofNat_dvd.mpr (Nat.ordProj_dvd (traceModulus s j) p))
    (rescaledFallingPoly_coeff_dvd hp s b j m)

/-! ## Section 3: Forward Differences & Exact `p`-Integral Progression Interpolation Equivalence -/

/-- Forward difference operator `(Δ f)(n) = f(n + 1) - f(n)`. -/
def fwdDiff (f : ℕ → ℤ) : ℕ → ℤ := fun n => f (n + 1) - f n

/-- `k`-fold iterated forward difference `Δ^k f`. -/
def fwdDiffIter : ℕ → (ℕ → ℤ) → (ℕ → ℤ)
  | 0, f => f
  | k + 1, f => fwdDiff (fwdDiffIter k f)

/-- Newton's finite-difference expansion:
`f n = ∑_{j = 0}^n (Δ^j f)(0) * binom(n, j)`. -/
theorem newton_expansion (f : ℕ → ℤ) :
    ∀ n : ℕ, f n = ∑ j ∈ Finset.range (n + 1), fwdDiffIter j f 0 * (Nat.choose n j : ℤ) := by
  intro n
  induction n generalizing f with
  | zero => simp [fwdDiffIter]
  | succ n ih =>
      have h1 := ih f
      have h2 := ih (fwdDiff f)
      have hfn : f (n + 1) = f n + fwdDiff f n := by dsimp [fwdDiff]; ring
      rw [hfn, h1, h2]
      have hshift : ∀ j : ℕ, fwdDiffIter j (fwdDiff f) 0 = fwdDiffIter (j + 1) f 0 := by
        intro j
        induction j with
        | zero => rfl
        | succ j ihj =>
            have hcomm : ∀ k (g : ℕ → ℤ),
                fwdDiffIter k (fwdDiff g) = fwdDiff (fwdDiffIter k g) := by
              intro k
              induction k with
              | zero => intro g; rfl
              | succ k ihk =>
                  intro g
                  simp only [fwdDiffIter, ihk g]
            exact congrFun (hcomm (j + 1) f) 0
      have hsum2 :
          (∑ j ∈ Finset.range (n + 1), fwdDiffIter j (fwdDiff f) 0 * (Nat.choose n j : ℤ)) =
            ∑ j ∈ Finset.range (n + 1), fwdDiffIter (j + 1) f 0 * (Nat.choose n j : ℤ) :=
        Finset.sum_congr rfl fun j _ => by rw [hshift j]
      rw [hsum2, Finset.sum_range_succ' (fun j => fwdDiffIter j f 0 * (Nat.choose (n + 1) j : ℤ)),
        Finset.sum_range_succ' (fun j => fwdDiffIter j f 0 * (Nat.choose n j : ℤ)),
        Finset.sum_range_succ (fun j => fwdDiffIter (j + 1) f 0 * (Nat.choose n j : ℤ))]
      simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.choose_self,
        Nat.choose_succ_succ, Nat.cast_add, mul_add, Finset.sum_add_distrib]
      have htop :
          fwdDiffIter (n + 1) f 0 * (Nat.choose n (n + 1) : ℤ) = 0 := by
        rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n), Nat.cast_zero, mul_zero]
      rw [Finset.sum_range_succ (fun j => fwdDiffIter (j + 1) f 0 * (Nat.choose n (j + 1) : ℤ)),
        htop, add_zero,
        Finset.sum_range_succ (fun j => fwdDiffIter (j + 1) f 0 * (Nat.choose n j : ℤ))]
      simp only [Nat.choose_self, Nat.cast_one, mul_one]
      ring

/-- Helper: if `Q : ℚ[X]` is `p`-integral and `Q.eval (a : ℚ) = 0` for `a : ℤ`, then
`Q = (X - C (a : ℚ)) * R` for a `p`-integral polynomial `R : ℚ[X]`. -/
lemma isPIntegralPoly_dvd_X_sub_int {p : ℕ} (hp : p.Prime) {Q : Polynomial ℚ}
    (hQ : IsPIntegralPoly p Q) {a : ℤ} (hroot : Q.eval (a : ℚ) = 0) :
    ∃ R : Polynomial ℚ, IsPIntegralPoly p R ∧
      Q = (Polynomial.X - Polynomial.C (a : ℚ)) * R := by
  have hdvd : (Polynomial.X - Polynomial.C (a : ℚ)) ∣ Q :=
    Polynomial.dvd_iff_isRoot.mpr hroot
  rcases hdvd with ⟨R, hR⟩
  refine ⟨R, ?_, hR⟩
  -- Strong downward induction on `m` from `R.natDegree + 1`:
  have hind : ∀ d : ℕ, ∀ m : ℕ, m + d = R.natDegree + 1 → IsPIntegralRat p (R.coeff m) := by
    intro d
    induction d with
    | zero =>
        intro m hm
        have hgt : R.natDegree < m := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
        exact isPIntegralRat_intCast hp 0
    | succ d ih =>
        intro m hm
        have hcoeff := congrArg (fun P : Polynomial ℚ => P.coeff (m + 1)) hR
        rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul,
          Polynomial.coeff_C_mul] at hcoeff
        have hnext : IsPIntegralRat p (R.coeff (m + 1)) := ih (m + 1) (by omega)
        have hQ_m1 : IsPIntegralRat p (Q.coeff (m + 1)) := hQ (m + 1)
        have hRm : R.coeff m = Q.coeff (m + 1) + (a : ℚ) * R.coeff (m + 1) := by linarith
        rw [hRm]
        exact hQ_m1.add hp ((isPIntegralRat_intCast hp a).mul hp hnext)
  intro m
  by_cases hm : m ≤ R.natDegree + 1
  · exact hind (R.natDegree + 1 - m) m (by omega)
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    exact isPIntegralRat_intCast hp 0

/-- Iterated `p`-integral factorization: if `Q : ℚ[X]` is `p`-integral and vanishes on
`0, 1, ..., N - 1`, then `Q = (∏ r < N, (X - C r)) * R` for a `p`-integral `R : ℚ[X]`. -/
lemma isPIntegralPoly_dvd_falling_nat {p : ℕ} (hp : p.Prime) :
    ∀ (N : ℕ) {Q : Polynomial ℚ}, IsPIntegralPoly p Q →
      (∀ r < N, Q.eval (r : ℚ) = 0) →
      ∃ R : Polynomial ℚ, IsPIntegralPoly p R ∧
        Q = (∏ r ∈ Finset.range N, (Polynomial.X - Polynomial.C (r : ℚ))) * R
  | 0, Q, hQ, _ => ⟨Q, hQ, by simp⟩
  | N + 1, Q, hQ, hroots => by
      rcases isPIntegralPoly_dvd_falling_nat hp N hQ (fun r hr => hroots r (by omega)) with
        ⟨R₁, hR₁, hQ_eq⟩
      have hrootN : R₁.eval (N : ℚ) = 0 := by
        have hev := congrArg (Polynomial.eval (N : ℚ)) hQ_eq
        rw [hroots N (Nat.lt_succ_self N), Polynomial.eval_mul, Polynomial.eval_prod] at hev
        have hprod_ne :
            (∏ r ∈ Finset.range N, (Polynomial.X - Polynomial.C (r : ℚ)).eval (N : ℚ)) ≠ 0 := by
          refine Finset.prod_ne_zero_iff.mpr fun r hr => ?_
          have hrN : r < N := Finset.mem_range.mp hr
          simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
          exact sub_ne_zero.mpr fun heq => by
            have : N = r := Nat.cast_injective heq
            omega
        exact (mul_eq_zero.mp hev.symm).resolve_left hprod_ne
      rcases isPIntegralPoly_dvd_X_sub_int hp hR₁ (a := (N : ℤ))
          (by simpa using hrootN) with ⟨R₂, hR₂, hR₁_eq⟩
      refine ⟨R₂, hR₂, ?_⟩
      rw [hQ_eq, hR₁_eq, Finset.prod_range_succ]
      simp only [Int.cast_natCast]
      ring

/-- **Exact `p`-Integral Progression Interpolation Equivalence (`Jet-extensions` §3.3 (2) ↔ (3)):**
For any sequence `f : ℕ → ℤ` and `s ≥ 1`, every shifted progression `n ↦ f (b + p ^ s * n)`
(`p` prime, `b < p ^ s`) admits finite-prefix interpolation by `p`-integral polynomials in `ℚ[Y]`
if and only if `(traceModulus s j : ℤ) ∣ fwdDiffIter j f 0` for all `j : ℕ`. -/
theorem shifted_progression_interp_iff_traceModulus_dvd (f : ℕ → ℤ) {s : ℕ} (_hs : 1 ≤ s) :
    (∀ (p : ℕ), p.Prime → ∀ b < p ^ s, ∀ N : ℕ,
        ∃ P : Polynomial ℚ, IsPIntegralPoly p P ∧
          ∀ n ≤ N, P.eval (n : ℚ) = (f (b + p ^ s * n) : ℚ)) ↔
      ∀ j : ℕ, (traceModulus s j : ℤ) ∣ fwdDiffIter j f 0 := by
  constructor
  · intro hinterp j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
        -- Suffices to check every prime-power factor of `traceModulus s j`:
        have hprime_dvd : ∀ p : ℕ, p.Prime →
            ((p ^ ((traceModulus s j).factorization p) : ℕ) : ℤ) ∣ fwdDiffIter j f 0 := by
          intro p hp
          set M := p ^ s
          have hM_pos : 0 < M := pow_pos hp.pos s
          set b := j % M
          set N := j / M
          have hb_lt : b < M := Nat.mod_lt j hM_pos
          have hj_eq : b + M * N = j := by
            have := Nat.div_add_mod j M
            dsimp [b, N]
            omega
          rcases hinterp p hp b hb_lt N with ⟨P, hP_int, hP_eval⟩
          let prefixPoly : Polynomial ℚ :=
            ∑ i ∈ Finset.range j,
              Polynomial.C ((fwdDiffIter i f 0 / (traceModulus s i : ℤ) : ℤ) : ℚ) *
                (Polynomial.C (traceModulus s i : ℚ) * rescaledBinomPoly (b : ℤ) M i)
          have hpref_int : IsPIntegralPoly p prefixPoly := by
            refine isPIntegralPoly_sum hp _ _ fun i _ => ?_
            exact (traceModulus_mul_rescaledBinomPoly_isPIntegral hp s (b : ℤ) i).C_mul hp
              (isPIntegralRat_intCast hp _)
          have hpref_eval : ∀ n : ℕ,
              prefixPoly.eval (n : ℚ) =
                ∑ i ∈ Finset.range j,
                  (fwdDiffIter i f 0 : ℚ) * (Nat.choose (b + M * n) i : ℚ) := by
            intro n
            dsimp [prefixPoly]
            have hsum_ev : ∀ (s' : Finset ℕ) (g : ℕ → Polynomial ℚ),
                (∑ i ∈ s', g i).eval (n : ℚ) = ∑ i ∈ s', (g i).eval (n : ℚ) := by
              intro s' g
              induction s' using Finset.induction_on with
              | empty => simp
              | insert a t ha iht => simp [Finset.sum_insert ha, iht]
            rw [hsum_ev]
            refine Finset.sum_congr rfl fun i hi => ?_
            have hij : i < j := Finset.mem_range.mp hi
            rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C,
              rescaledBinomPoly_eval_nat]
            have hdvd_i := ih i hij
            have hdiv_eq :
                ((fwdDiffIter i f 0 / (traceModulus s i : ℤ) : ℤ) : ℚ) *
                    (traceModulus s i : ℚ) =
                  (fwdDiffIter i f 0 : ℚ) := by
              rcases hdvd_i with ⟨q, hq⟩
              have htm_ne : (traceModulus s i : ℤ) ≠ 0 :=
                Nat.cast_ne_zero.mpr (traceModulus_pos s i).ne'
              rw [hq, Int.mul_ediv_cancel_left q htm_ne]
              push_cast
              ring
            rw [← mul_assoc, hdiv_eq]
          set Q : Polynomial ℚ := P - prefixPoly
          have hQ_int : IsPIntegralPoly p Q := hP_int.sub hp hpref_int
          have hQ_roots : ∀ r < N, Q.eval (r : ℚ) = 0 := by
            intro r hr
            dsimp [Q]
            rw [Polynomial.eval_sub, hP_eval r (le_of_lt hr), hpref_eval r]
            have hnewt := congrArg (Int.cast (R := ℚ)) (newton_expansion f (b + M * r))
            push_cast at hnewt
            rw [hnewt]
            have hsub_range : Finset.range (b + M * r + 1) ⊆ Finset.range j := by
              refine Finset.range_mono ?_
              have : b + M * (r + 1) ≤ b + M * N :=
                Nat.add_le_add_left (Nat.mul_le_mul_left M (by omega)) b
              have : M ≥ 1 := hM_pos
              nlinarith
            rw [← Finset.sum_subset hsub_range]
            · exact sub_self _
            · intro i _ hnot
              have hgt : b + M * r < i := by simp at hnot; omega
              rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, mul_zero]
          rcases isPIntegralPoly_dvd_falling_nat hp N hQ_int hQ_roots with ⟨R, hR_int, hQ_eq⟩
          have hQ_at_N : Q.eval (N : ℚ) = (fwdDiffIter j f 0 : ℚ) := by
            dsimp [Q]
            rw [Polynomial.eval_sub, hP_eval N le_rfl, hpref_eval N, hj_eq]
            have hnewt := congrArg (Int.cast (R := ℚ)) (newton_expansion f j)
            push_cast at hnewt
            rw [hnewt, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, mul_one]
            ring
          have hfall_at_N :
              (∏ r ∈ Finset.range N, (Polynomial.X - Polynomial.C (r : ℚ))).eval (N : ℚ) =
                (N.factorial : ℚ) := by
            rw [Polynomial.eval_prod]
            have hnat : ∀ k : ℕ, k ≤ N →
                (∏ r ∈ Finset.range k, ((N : ℚ) - (r : ℚ))) = ((N.descFactorial k : ℕ) : ℚ) := by
              intro k hk
              induction k with
              | zero => simp
              | succ k ihk =>
                  rw [Finset.prod_range_succ, ihk (by omega), Nat.descFactorial_succ,
                    Nat.cast_mul, Nat.cast_sub (by omega : k ≤ N), mul_comm]
            have hcongr :
                (∏ r ∈ Finset.range N, (Polynomial.X - Polynomial.C (r : ℚ)).eval (N : ℚ)) =
                  ∏ r ∈ Finset.range N, ((N : ℚ) - (r : ℚ)) :=
              Finset.prod_congr rfl fun r _ => by simp
            rw [hcongr, hnat N le_rfl, Nat.descFactorial_self]
          have hevN := congrArg (Polynomial.eval (N : ℚ)) hQ_eq
          rw [hQ_at_N, Polynomial.eval_mul, hfall_at_N] at hevN
          have hRN_int : IsPIntegralRat p (R.eval (N : ℚ)) := by
            simpa using hR_int.eval_int hp (N : ℤ)
          have hdiv_eq :
              (fwdDiffIter j f 0 : ℚ) / (N.factorial : ℚ) = R.eval (N : ℚ) := by
            rw [hevN, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N))]
          rw [← hdiv_eq, isPIntegralRat_int_div_nat_iff hp _ (Nat.factorial_ne_zero N)] at hRN_int
          rwa [traceModulus_factorization hp]
        -- Combine prime-power divisibilities into full `traceModulus s j` divisibility:
        by_cases h0 : fwdDiffIter j f 0 = 0
        · rw [h0]; exact dvd_zero _
        · rw [Int.ofNat_dvd_left, ← Nat.factorization_le_iff_dvd (traceModulus_pos s j).ne'
            (Int.natAbs_ne_zero.mpr h0)]
          intro p
          by_cases hp : p.Prime
          · have hdvd_nat : p ^ ((traceModulus s j).factorization p) ∣ (fwdDiffIter j f 0).natAbs :=
              Int.ofNat_dvd_left.mp (hprime_dvd p hp)
            exact (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr h0)).mp hdvd_nat
          · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
            exact Nat.zero_le _
  · intro hdvd p hp b _ N
    set M := p ^ s
    set K := b + M * N
    let P : Polynomial ℚ :=
      ∑ j ∈ Finset.range (K + 1),
        Polynomial.C ((fwdDiffIter j f 0 / (traceModulus s j : ℤ) : ℤ) : ℚ) *
          (Polynomial.C (traceModulus s j : ℚ) * rescaledBinomPoly (b : ℤ) M j)
    refine ⟨P, ?_, ?_⟩
    · refine isPIntegralPoly_sum hp _ _ fun j _ => ?_
      exact (traceModulus_mul_rescaledBinomPoly_isPIntegral hp s (b : ℤ) j).C_mul hp
        (isPIntegralRat_intCast hp _)
    · intro n hn
      dsimp [P]
      have hsum_ev : ∀ (s' : Finset ℕ) (g : ℕ → Polynomial ℚ),
          (∑ j ∈ s', g j).eval (n : ℚ) = ∑ j ∈ s', (g j).eval (n : ℚ) := by
        intro s' g
        induction s' using Finset.induction_on with
        | empty => simp
        | insert a t ha iht => simp [Finset.sum_insert ha, iht]
      rw [hsum_ev]
      have hterm : ∀ j ∈ Finset.range (K + 1),
          (Polynomial.C ((fwdDiffIter j f 0 / (traceModulus s j : ℤ) : ℤ) : ℚ) *
              (Polynomial.C (traceModulus s j : ℚ) * rescaledBinomPoly (b : ℤ) M j)).eval (n : ℚ) =
            (fwdDiffIter j f 0 : ℚ) * (Nat.choose (b + M * n) j : ℚ) := by
        intro j _
        rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C,
          rescaledBinomPoly_eval_nat]
        rcases hdvd j with ⟨q, hq⟩
        have htm_ne : (traceModulus s j : ℤ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (traceModulus_pos s j).ne'
        rw [← mul_assoc, hq, Int.mul_ediv_cancel_left q htm_ne]
        push_cast
        ring
      rw [Finset.sum_congr rfl hterm]
      have hnewt := congrArg (Int.cast (R := ℚ)) (newton_expansion f (b + M * n))
      push_cast at hnewt
      rw [hnewt]
      have hsub : Finset.range (b + M * n + 1) ⊆ Finset.range (K + 1) := by
        refine Finset.range_mono ?_
        have : M * n ≤ M * N := Nat.mul_le_mul_left M hn
        omega
      rw [← Finset.sum_subset hsub]
      intro j _ hnot
      have hgt : b + M * n < j := by simp at hnot; omega
      rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, mul_zero]

/-! ## Section 4: Strict Separation Witness `4 · binom(x, 8)` & Exponential Growth Rate -/

/-- Strict separation witness `f(x) = 4 * binom(x, 8)` from `Jet-extensions` §3.3. -/
def sepWitness (x : ℕ) : ℤ := 4 * (Nat.choose x 8 : ℤ)

/-- `traceModulus 1 8 = 8`. -/
theorem traceModulus_one_eight : traceModulus 1 8 = 8 := by
  have h1 : (traceModulus 1 8).factorization 2 = 3 := by
    rw [traceModulus_factorization Nat.prime_two]
    have h24 : (8 / 2 ^ 1).factorial = 2 ^ 3 * 3 := by norm_num [Nat.factorial]
    rw [h24, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      Nat.prime_two.factorization_self, mul_one, Nat.prime_three.factorization]
    simp
  have hother : ∀ p : ℕ, p.Prime → p ≠ 2 → (traceModulus 1 8).factorization p = 0 := by
    intro p hp hp2
    rw [traceModulus_factorization hp]
    have hp3 : 3 ≤ p := by
      have := hp.two_le; omega
    have hlt : 8 / p ^ 1 < p := by
      rw [pow_one]
      have : 8 / p ≤ 8 / 3 := Nat.div_le_div_left hp3 (by omega)
      omega
    rw [factorial_factorization_eq_sum hp (le_rfl : 8 / p ^ 1 ≤ 8 / p ^ 1)]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hle_pk : p ≤ p ^ k := le_self_pow₀ hp.one_lt.le (by omega)
    exact Nat.div_eq_of_lt (lt_of_lt_of_le hlt hle_pk)
  have hfac_eq : (traceModulus 1 8).factorization = (8 : ℕ).factorization := by
    ext p
    by_cases hp : p.Prime
    · by_cases hp2 : p = 2
      · subst hp2
        rw [h1]
        have h8 : (8 : ℕ) = 2 ^ 3 := by norm_num
        rw [h8, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
          Nat.prime_two.factorization_self, mul_one]
      · rw [hother p hp hp2]
        have h8 : (8 : ℕ) = 2 ^ 3 := by norm_num
        rw [h8, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
          Nat.prime_two.factorization]
        simp [Ne.symm hp2]
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp,
        Nat.factorization_eq_zero_of_not_prime _ hp]
  exact Nat.eq_of_factorization_eq (traceModulus_pos 1 8).ne' (by norm_num) (fun p =>
    congrFun (congrArg DFunLike.coe hfac_eq) p)

/-- Forward-difference evaluation `fwdDiffIter 8 sepWitness 0 = 4`. -/
theorem sepWitness_fwdDiffIter_eight : fwdDiffIter 8 sepWitness 0 = 4 := by
  have hbase : ∀ k : ℕ, ∀ n : ℕ,
      fwdDiffIter k (fun x => (Nat.choose x 8 : ℤ)) n =
        if k ≤ 8 then (Nat.choose n (8 - k) : ℤ) else 0 := by
    intro k
    induction k with
    | zero => intro n; simp [fwdDiffIter]
    | succ k ih =>
        intro n
        dsimp [fwdDiffIter, fwdDiff]
        rw [ih (n + 1), ih n]
        by_cases hk8 : k + 1 ≤ 8
        · have hk : k ≤ 8 := by omega
          simp only [hk8, hk, ↓reduceIte]
          have hsub : 8 - k = (8 - (k + 1)) + 1 := by omega
          rw [hsub, Nat.choose_succ_succ, Nat.cast_add]
          ring
        · by_cases hk : k ≤ 8
          · have hk_eq : k = 8 := by omega
            subst hk_eq
            simp
          · simp [hk8, hk]
  have hlin : ∀ k : ℕ, ∀ n : ℕ,
      fwdDiffIter k sepWitness n = 4 * fwdDiffIter k (fun x => (Nat.choose x 8 : ℤ)) n := by
    intro k
    induction k with
    | zero => intro n; rfl
    | succ k ih =>
        intro n
        dsimp [fwdDiffIter, fwdDiff]
        rw [ih (n + 1), ih n]
        ring
  rw [hlin 8 0, hbase 8 0]
  norm_num

/-- `traceModulus 1 8 = 8` does NOT divide `fwdDiffIter 8 sepWitness 0 = 4`. -/
theorem not_traceModulus_one_eight_dvd :
    ¬ ((traceModulus 1 8 : ℤ) ∣ fwdDiffIter 8 sepWitness 0) := by
  rw [traceModulus_one_eight, sepWitness_fwdDiffIter_eight]
  omega

/-- `sepWitness` satisfies `f(x + p^2) ≡ f(x) [ZMOD p]` for every prime `p` and `x : ℕ`. -/
theorem sepWitness_congr_prime_sq {p : ℕ} (hp : p.Prime) (x : ℕ) :
    sepWitness (x + p ^ 2) ≡ sepWitness x [ZMOD (p : ℤ)] := by
  rw [Int.modEq_iff_dvd]
  dsimp [sepWitness]
  by_cases hp2 : p = 2
  · subst hp2
    refine ⟨2 * ((Nat.choose x 8 : ℤ) - (Nat.choose (x + 2 ^ 2) 8 : ℤ)), ?_⟩
    ring
  · have hdvd_choose : (p : ℤ) ∣ (Nat.choose x 8 : ℤ) - (Nat.choose (x + p ^ 2) 8 : ℤ) := by
      -- Work via `8! * (choose (x + p^2) 8 - choose x 8)`:
      have hdesc : ∀ a : ℕ,
          ((8 : ℕ).factorial : ℤ) * (Nat.choose a 8 : ℤ) =
            ∏ i ∈ Finset.range 8, ((a : ℤ) - (i : ℤ)) := by
        intro a
        rw [← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose]
        have hnat : ∀ k : ℕ, ((a.descFactorial k : ℕ) : ℤ) =
            ∏ i ∈ Finset.range k, ((a : ℤ) - (i : ℤ)) := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
              by_cases hka : k ≤ a
              · rw [Nat.descFactorial_succ, Finset.prod_range_succ, ← ih,
                  Nat.cast_mul, Int.ofNat_sub hka, mul_comm]
              · have hlt : a < k + 1 := by omega
                rw [Nat.descFactorial_of_lt hlt, Nat.cast_zero]
                symm
                exact Finset.prod_eq_zero (Finset.mem_range.mpr hlt) (sub_self _)
        exact hnat 8
      -- For `p ≥ 3`, `v_p(8!) ≤ 2` (`= 2` at `p = 3`, `= 1` at `p ∈ {5, 7}`, `= 0` at `p ≥ 11`):
      -- Show `p ^ (v_p(8!) + 1) ∣ descFactorial (x + p^2) 8 - descFactorial x 8`:
      by_cases hp3 : p = 3
      · subst hp3
        -- `v_3(8!) = 2`, so we show `27 ∣ ∏_{i<8} (x + 9 - i) - ∏_{i<8} (x - i)`:
        have h27 : (27 : ℤ) ∣
            (∏ i ∈ Finset.range 8, (((x + 3 ^ 2 : ℕ) : ℤ) - (i : ℤ))) -
              (∏ i ∈ Finset.range 8, ((x : ℤ) - (i : ℤ))) := by
          have hmod :
              ((∏ i ∈ Finset.range 8, (((x + 3 ^ 2 : ℕ) : ℤ) - (i : ℤ))) -
                (∏ i ∈ Finset.range 8, ((x : ℤ) - (i : ℤ)))) % 27 = 0 := by
            -- Since `x % 9` determines the product mod 27? Even better: expand `∏ (u_i + 9)`:
            set u : ℕ → ℤ := fun i => (x : ℤ) - (i : ℤ)
            have hexp : ∀ n : ℕ,
                (∏ i ∈ Finset.range n, (u i + 9)) ≡
                  (∏ i ∈ Finset.range n, u i) +
                    9 * ∑ i ∈ Finset.range n, ∏ j ∈ (Finset.range n).erase i, u j [ZMOD 27] := by
              intro n
              induction n with
              | zero => simp [Int.ModEq]
              | succ n ih =>
                  rw [Finset.prod_range_succ, Finset.prod_range_succ]
                  have hmul :
                      (∏ i ∈ Finset.range n, (u i + 9)) * (u n + 9) ≡
                        ((∏ i ∈ Finset.range n, u i) +
                          9 * ∑ i ∈ Finset.range n, ∏ j ∈ (Finset.range n).erase i, u j) *
                          (u n + 9) [ZMOD 27] := ih.mul_right _
                  refine hmul.trans ?_
                  rw [Int.modEq_iff_dvd]
                  have hsum_succ :
                      (∑ i ∈ Finset.range (n + 1), ∏ j ∈ (Finset.range (n + 1)).erase i, u j) =
                        (∏ j ∈ Finset.range n, u j) +
                          (∑ i ∈ Finset.range n, ∏ j ∈ (Finset.range n).erase i, u j) * u n := by
                    rw [Finset.sum_range_succ, add_comm]
                    congr 1
                    · rw [Finset.range_add_one, Finset.erase_insert (Finset.notMem_range_self)]
                    · rw [Finset.sum_mul]
                      refine Finset.sum_congr rfl fun i hi => ?_
                      have hin : i ≠ n := ne_of_lt (Finset.mem_range.mp hi)
                      rw [Finset.range_add_one, Finset.erase_insert_of_ne hin.symm,
                        Finset.prod_insert (by simp)]
                      ring
                  rw [hsum_succ]
                  refine ⟨-3 * ∑ i ∈ Finset.range n, ∏ j ∈ (Finset.range n).erase i, u j, ?_⟩
                  ring
            have h8 := hexp 8
            have hsum3 : (3 : ℤ) ∣ ∑ i ∈ Finset.range 8, ∏ j ∈ (Finset.range 8).erase i, u j := by
              refine Finset.dvd_sum fun i hi => ?_
              -- Among the 7 remaining indices in `(Finset.range 8).erase i`, one has `3 ∣ u j`:
              set r : ℕ := (x % 3)
              -- Two distinct indices in `Finset.range 8` congruent to `r (mod 3)`: `r` and `r + 3`:
              have hr1 : r ∈ Finset.range 8 := Finset.mem_range.mpr (by omega)
              have hr2 : r + 3 ∈ Finset.range 8 := Finset.mem_range.mpr (by omega)
              have hr_ne : r ≠ r + 3 := by omega
              have hdiv_r : (3 : ℤ) ∣ u r := by dsimp [u, r]; omega
              have hdiv_r3 : (3 : ℤ) ∣ u (r + 3) := by dsimp [u, r]; omega
              by_cases hir : i = r
              · exact Finset.dvd_prod_of_mem u (Finset.mem_erase.mpr ⟨by omega, hr2⟩) |>
                  dvd_trans hdiv_r3
              · exact Finset.dvd_prod_of_mem u (Finset.mem_erase.mpr ⟨Ne.symm hir, hr1⟩) |>
                  dvd_trans hdiv_r
            have h9sum :
                (27 : ℤ) ∣
                  9 * ∑ i ∈ Finset.range 8, ∏ j ∈ (Finset.range 8).erase i, u j := by
              rcases hsum3 with ⟨q, hq⟩
              exact ⟨q, by rw [hq]; ring⟩
            have hcongr_u :
                (∏ i ∈ Finset.range 8, (((x + 3 ^ 2 : ℕ) : ℤ) - (i : ℤ))) =
                  ∏ i ∈ Finset.range 8, (u i + 9) :=
              Finset.prod_congr rfl fun i _ => by dsimp [u]; omega
            rw [hcongr_u]
            have hdiff27 :
                (27 : ℤ) ∣
                  (∏ i ∈ Finset.range 8, (u i + 9)) - (∏ i ∈ Finset.range 8, u i) := by
              have h1 := Int.modEq_iff_dvd.mp h8
              rcases h1 with ⟨q₁, hq₁⟩
              rcases h9sum with ⟨q₂, hq₂⟩
              exact ⟨q₂ - q₁, by linarith⟩
            exact Int.emod_eq_zero_of_dvd hdiff27
          exact Int.dvd_of_emod_eq_zero hmod
        rw [← hdesc (x + 3 ^ 2), ← hdesc x, ← mul_sub] at h27
        -- `8! = 40320 = 9 * 4480`, `gcd(3, 4480) = 1`:
        have h40320 : ((8 : ℕ).factorial : ℤ) = 9 * 4480 := by norm_num [Nat.factorial]
        rw [h40320] at h27
        have h3_mul : (3 : ℤ) ∣ 4480 * ((Nat.choose (x + 3 ^ 2) 8 : ℤ) - (Nat.choose x 8 : ℤ)) := by
          rcases h27 with ⟨q, hq⟩
          exact ⟨q, by linarith⟩
        have hcop3 : IsCoprime (3 : ℤ) 4480 := by
          exact ⟨-1493, 1, by norm_num⟩
        have h3_sub := hcop3.dvd_of_dvd_mul_left h3_mul
        rcases h3_sub with ⟨q, hq⟩
        have h39 : (3 : ℕ) ^ 2 = 9 := by norm_num
        rw [h39] at hq
        exact ⟨-q, by push_cast; linarith⟩
      · -- For `p ≥ 5`: `p^2 ∣ ∏ (x + p^2 - i) - ∏ (x - i)` and `v_p(8!) ≤ 1`!
        have hp4 : p ≠ 4 := fun h => by
          subst h
          exact Nat.not_prime_mul (by norm_num : 2 ≠ 1) (by norm_num : 2 ≠ 1) hp
        have hp5 : 5 ≤ p := by
          have := hp.two_le; omega
        have hp2_dvd : ((p ^ 2 : ℕ) : ℤ) ∣
            (∏ i ∈ Finset.range 8, (((x + p ^ 2 : ℕ) : ℤ) - (i : ℤ))) -
              (∏ i ∈ Finset.range 8, ((x : ℤ) - (i : ℤ))) := by
          have hmod :
              (∏ i ∈ Finset.range 8, (((x + p ^ 2 : ℕ) : ℤ) - (i : ℤ))) ≡
                ∏ i ∈ Finset.range 8, ((x : ℤ) - (i : ℤ)) [ZMOD ((p ^ 2 : ℕ) : ℤ)] := by
            have hprod_mod : ∀ s : Finset ℕ,
                (∏ i ∈ s, (((x + p ^ 2 : ℕ) : ℤ) - (i : ℤ))) ≡
                  ∏ i ∈ s, ((x : ℤ) - (i : ℤ)) [ZMOD ((p ^ 2 : ℕ) : ℤ)] := by
              intro s
              induction s using Finset.induction_on with
              | empty => simp [Int.ModEq]
              | insert a s ha ih =>
                  rw [Finset.prod_insert ha, Finset.prod_insert ha]
                  refine Int.ModEq.mul ?_ ih
                  rw [Int.modEq_iff_dvd]
                  refine ⟨-1, ?_⟩
                  push_cast
                  ring
            exact hprod_mod (Finset.range 8)
          exact Int.modEq_iff_dvd.mp hmod.symm
        rw [← hdesc (x + p ^ 2), ← hdesc x, ← mul_sub] at hp2_dvd
        have h8_ndvd : ¬ (p ^ 2 ∣ (8 : ℕ).factorial) := by
          intro h
          have hle := (hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero 8)).mp h
          have h8f : (8 : ℕ).factorial.factorization p = ∑ k ∈ Finset.Icc 1 8, 8 / p ^ k :=
            factorial_factorization_eq_sum hp (by omega)
          have hsum_le1 : ∑ k ∈ Finset.Icc 1 8, 8 / p ^ k ≤ 1 := by
            have h1 : 8 / p ^ 1 ≤ 1 := by
              rw [pow_one]
              exact Nat.div_le_div_left hp5 (by omega) |> fun h => le_trans h (by omega)
            have hge2 : ∀ k ∈ Finset.Icc 2 8, 8 / p ^ k = 0 := by
              intro k hk
              have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
              have hpk : 25 ≤ p ^ k := by
                calc 25 = 5 ^ 2 := by norm_num
                  _ ≤ p ^ 2 := Nat.pow_le_pow_left hp5 2
                  _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk2
              exact Nat.div_eq_of_lt (by omega)
            have hunion : Finset.Icc 1 8 = insert 1 (Finset.Icc 2 8) := by
              ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hunion, Finset.sum_insert (by simp), Finset.sum_eq_zero hge2, add_zero]
            exact h1
          omega
        -- Since `p^2 ∣ 8! * diff` and `p^2 ∤ 8!`, `p ∣ diff`:
        have hp_dvd_diff : (p : ℤ) ∣ (Nat.choose (x + p ^ 2) 8 : ℤ) - (Nat.choose x 8 : ℤ) := by
          by_cases hp8 : p ∣ (8 : ℕ).factorial
          · rcases hp8 with ⟨m, hm⟩
            have hndvd_m : ¬ (p ∣ m) := fun hpm =>
              h8_ndvd (by rcases hpm with ⟨r, rfl⟩; exact ⟨r, by rw [hm]; ring⟩)
            have hp2_eq : ((p ^ 2 : ℕ) : ℤ) = (p : ℤ) * (p : ℤ) := by push_cast; ring
            rw [hm, Nat.cast_mul, hp2_eq, mul_assoc] at hp2_dvd
            have hp_mul :
                (p : ℤ) ∣
                  (m : ℤ) * ((Nat.choose (x + p ^ 2) 8 : ℤ) - (Nat.choose x 8 : ℤ)) :=
              (mul_dvd_mul_iff_left (Nat.cast_ne_zero.mpr hp.ne_zero)).mp hp2_dvd
            have hcop : IsCoprime (p : ℤ) (m : ℤ) :=
              Nat.isCoprime_iff_coprime.mpr (hp.coprime_iff_not_dvd.mpr hndvd_m)
            exact hcop.dvd_of_dvd_mul_left hp_mul
          · have hcop : IsCoprime (p : ℤ) ((8 : ℕ).factorial : ℤ) :=
              Nat.isCoprime_iff_coprime.mpr (hp.coprime_iff_not_dvd.mpr hp8)
            have hp1 : (p : ℤ) ∣ ((8 : ℕ).factorial : ℤ) *
                ((Nat.choose (x + p ^ 2) 8 : ℤ) - (Nat.choose x 8 : ℤ)) :=
              dvd_trans (Int.ofNat_dvd.mpr (dvd_pow_self p (by norm_num))) hp2_dvd
            exact hcop.dvd_of_dvd_mul_left hp1
        rcases hp_dvd_diff with ⟨q, hq⟩
        exact ⟨-q, by linarith⟩
    rcases hdvd_choose with ⟨q, hq⟩
    exact ⟨4 * q, by linarith⟩

/-- Explicit failure of `2`-integral polynomial interpolation for `sepWitness` on `{0, 1, 2, 3, 4}`
along `n ↦ sepWitness (2 * n)`. -/
theorem not_exists_twoIntegral_interp_sepWitness :
    ¬ ∃ P : Polynomial ℚ, IsPIntegralPoly 2 P ∧
      ∀ n : ℕ, n ≤ 4 → P.eval (n : ℚ) = (sepWitness (2 * n) : ℚ) := by
  rintro ⟨P, hP_int, hP_eval⟩
  -- `sepWitness (2 * n) = 0` for `n = 0, 1, 2, 3` and `sepWitness 8 = 4`:
  have hroots : ∀ r : ℕ, r < 4 → P.eval (r : ℚ) = 0 := by
    intro r hr
    rw [hP_eval r (le_of_lt hr)]
    have hlt : 2 * r < 8 := by omega
    simp [sepWitness, Nat.choose_eq_zero_of_lt hlt]
  rcases isPIntegralPoly_dvd_falling_nat Nat.prime_two 4 hP_int hroots with ⟨R, hR_int, hP_eq⟩
  have hev4 := congrArg (Polynomial.eval (4 : ℚ)) hP_eq
  have hP4 : P.eval (4 : ℚ) = (sepWitness (2 * 4) : ℚ) := by simpa using hP_eval 4 le_rfl
  rw [hP4, Polynomial.eval_mul, Polynomial.eval_prod] at hev4
  have hsep8 : (sepWitness (2 * 4) : ℚ) = 4 := by
    norm_num [sepWitness]
  have hfall4 :
      (∏ r ∈ Finset.range 4, (Polynomial.X - Polynomial.C (r : ℚ)).eval (4 : ℚ)) = 24 := by
    norm_num [Finset.prod_range_succ]
  rw [hsep8, hfall4] at hev4
  have hR4_eq : R.eval (4 : ℚ) = (1 : ℚ) / 6 := by linarith
  have hR4_int : IsPIntegralRat 2 (R.eval (4 : ℚ)) := by
    simpa using hR_int.eval_int Nat.prime_two (4 : ℤ)
  rw [hR4_eq] at hR4_int
  have h16 : (1 : ℚ) / 6 = ((1 : ℤ) : ℚ) / ((6 : ℕ) : ℚ) := by norm_num
  rw [h16, isPIntegralRat_int_div_nat_iff Nat.prime_two 1 (by norm_num)] at hR4_int
  have hv : 1 ≤ (6 : ℕ).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (by norm_num)).mp (by norm_num)
  have h21 : (2 : ℤ) ∣ 1 :=
    dvd_trans (Int.ofNat_dvd.mpr (dvd_pow_self 2 (by omega))) hR4_int
  omega

/-! ### Exponential Asymptotic Growth Rate `log(C_{s, j}) / j → ∑_p log p / (p^s (p - 1)) > 0` -/

/-- The `p`-th term of the exponential growth rate `log p / (p^s (p - 1))`. -/
noncomputable def traceGrowthTerm (s : ℕ) (p : Nat.Primes) : ℝ :=
  Real.log (p.1 : ℝ) / ((p.1 : ℝ) ^ s * ((p.1 : ℝ) - 1))

/-- Every `traceGrowthTerm s p` is strictly positive. -/
theorem traceGrowthTerm_pos (s : ℕ) (p : Nat.Primes) : 0 < traceGrowthTerm s p := by
  unfold traceGrowthTerm
  have hp1 : (1 : ℝ) < (p.1 : ℝ) := Nat.one_lt_cast.mpr p.2.one_lt
  exact div_pos (Real.log_pos hp1) (mul_pos (pow_pos (by linarith) s) (by linarith))

/-- Summability of `traceGrowthTerm s` over all primes for every `s ≥ 1`. -/
theorem summable_traceGrowth_term {s : ℕ} (hs : 1 ≤ s) :
    Summable (traceGrowthTerm s) := by
  have hsum_nat : Summable (fun n : ℕ => (4 : ℝ) * ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)).mul_left 4
  have hsum_primes : Summable (fun p : Nat.Primes => (4 : ℝ) * ((p.1 : ℝ) ^ ((3 : ℝ) / 2))⁻¹) :=
    hsum_nat.comp_injective Subtype.val_injective
  refine Summable.of_nonneg_of_le (fun p => (traceGrowthTerm_pos s p).le) (fun p => ?_) hsum_primes
  unfold traceGrowthTerm
  have hp2 : (2 : ℝ) ≤ (p.1 : ℝ) := Nat.ofNat_le_cast.mpr p.2.two_le
  have hp_pos : (0 : ℝ) < (p.1 : ℝ) := by linarith
  have hlog_le : Real.log (p.1 : ℝ) ≤ 2 * Real.sqrt (p.1 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hp_pos)
    have h2 : Real.log (Real.sqrt (p.1 : ℝ)) = Real.log (p.1 : ℝ) / 2 := by
      rw [Real.log_sqrt hp_pos.le]
    linarith
  have hden_ge : ((p.1 : ℝ) ^ 2) / 2 ≤ (p.1 : ℝ) ^ s * ((p.1 : ℝ) - 1) := by
    have hps : (p.1 : ℝ) ^ 1 ≤ (p.1 : ℝ) ^ s :=
      pow_le_pow_right₀ (by linarith) hs
    rw [pow_one] at hps
    have hsub : (p.1 : ℝ) / 2 ≤ (p.1 : ℝ) - 1 := by linarith
    calc ((p.1 : ℝ) ^ 2) / 2 = (p.1 : ℝ) * ((p.1 : ℝ) / 2) := by ring
      _ ≤ (p.1 : ℝ) ^ s * ((p.1 : ℝ) - 1) :=
          mul_le_mul hps hsub (by linarith) (pow_nonneg hp_pos.le s)
  have hden_pos : 0 < (p.1 : ℝ) ^ s * ((p.1 : ℝ) - 1) :=
    mul_pos (pow_pos hp_pos s) (by linarith)
  have hdiv_le :
      Real.log (p.1 : ℝ) / ((p.1 : ℝ) ^ s * ((p.1 : ℝ) - 1)) ≤
        (2 * Real.sqrt (p.1 : ℝ)) / (((p.1 : ℝ) ^ 2) / 2) := by
    calc Real.log (p.1 : ℝ) / ((p.1 : ℝ) ^ s * ((p.1 : ℝ) - 1))
        ≤ (2 * Real.sqrt (p.1 : ℝ)) / ((p.1 : ℝ) ^ s * ((p.1 : ℝ) - 1)) :=
          div_le_div_of_nonneg_right hlog_le hden_pos.le
      _ ≤ (2 * Real.sqrt (p.1 : ℝ)) / (((p.1 : ℝ) ^ 2) / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
  refine le_trans hdiv_le ?_
  have hrpow :
      (2 * Real.sqrt (p.1 : ℝ)) / (((p.1 : ℝ) ^ 2) / 2) =
        4 * ((p.1 : ℝ) ^ ((3 : ℝ) / 2))⁻¹ := by
    rw [Real.sqrt_eq_rpow]
    have h2 : ((p.1 : ℝ) ^ (2 : ℕ)) = (p.1 : ℝ) ^ ((1 : ℝ) / 2) * (p.1 : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [← Real.rpow_add hp_pos]
      norm_num
    rw [h2]
    have hne1 : (p.1 : ℝ) ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hp_pos _).ne'
    have hne2 : (p.1 : ℝ) ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hp_pos _).ne'
    field_simp
    norm_num
  rw [hrpow]

/-- Upper bound `v_p(m!) ≤ m / (p - 1)` in `ℝ` for every prime `p` and `m : ℕ`. -/
lemma factorial_factorization_le_div_sub_one {p : ℕ} (hp : p.Prime) (m : ℕ) :
    (m.factorial.factorization p : ℝ) ≤ (m : ℝ) / ((p : ℝ) - 1) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp.one_lt
  have hmul : (m.factorial.factorization p : ℝ) * ((p : ℝ) - 1) ≤ (m : ℝ) := by
    rw [factorial_factorization_eq_sum hp (le_rfl : m ≤ m)]
    push_cast
    have hgeom :
        (∑ k ∈ Finset.Icc 1 m, ((m / p ^ k : ℕ) : ℝ)) ≤
          ∑ k ∈ Finset.Icc 1 m, (m : ℝ) * ((p : ℝ)⁻¹) ^ k := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [inv_pow, ← div_eq_mul_inv]
      have hdiv : ((m / p ^ k : ℕ) : ℝ) * ((p ^ k : ℕ) : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self m (p ^ k)
      rw [le_div_iff₀ (pow_pos (by linarith) k)]
      simpa using hdiv
    have hsum_geom :
        (∑ k ∈ Finset.Icc 1 m, ((p : ℝ)⁻¹) ^ k) * ((p : ℝ) - 1) ≤ 1 := by
      have htel :
          (∑ k ∈ Finset.Icc 1 m, ((p : ℝ)⁻¹) ^ k) * ((p : ℝ) - 1) =
            1 - ((p : ℝ)⁻¹) ^ m := by
        clear hgeom
        induction m with
        | zero => simp
        | succ m ih =>
            have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
              ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hIcc, Finset.sum_insert (by simp), add_mul, ih, pow_succ]
            have hp_ne : (p : ℝ) ≠ 0 := by linarith
            field_simp
            ring
      rw [htel]
      have hnn : 0 ≤ ((p : ℝ)⁻¹) ^ m := pow_nonneg (inv_nonneg.mpr (by linarith)) m
      linarith
    calc (∑ k ∈ Finset.Icc 1 m, ((m / p ^ k : ℕ) : ℝ)) * ((p : ℝ) - 1)
        ≤ (∑ k ∈ Finset.Icc 1 m, (m : ℝ) * ((p : ℝ)⁻¹) ^ k) * ((p : ℝ) - 1) :=
          mul_le_mul_of_nonneg_right hgeom (by linarith)
      _ = (m : ℝ) * ((∑ k ∈ Finset.Icc 1 m, ((p : ℝ)⁻¹) ^ k) * ((p : ℝ) - 1)) := by
          rw [← Finset.mul_sum, mul_assoc]
      _ ≤ (m : ℝ) * 1 := mul_le_mul_of_nonneg_left hsum_geom (Nat.cast_nonneg m)
      _ = (m : ℝ) := mul_one _
  exact (le_div_iff₀ (by linarith)).mpr hmul

/-- Pointwise limit for each fixed prime `p`:
`v_p(traceModulus s j) * log p / j → log p / (p^s (p - 1))` as `j → ∞`. -/
lemma tendsto_traceModulus_prime_term (s : ℕ) (p : Nat.Primes) :
    Filter.Tendsto
      (fun j : ℕ => ((traceModulus s j).factorization p.1 : ℝ) * Real.log (p.1 : ℝ) / (j : ℝ))
      Filter.atTop (nhds (traceGrowthTerm s p)) := by
  have hp : p.1.Prime := p.2
  have hp1 : (1 : ℝ) < (p.1 : ℝ) := Nat.one_lt_cast.mpr hp.one_lt
  have hlog_pos : 0 < Real.log (p.1 : ℝ) := Real.log_pos hp1
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Choose `K` large enough that `p^(-K) < ε * p^s * (p - 1) / (2 * log p)`:
  have hinv_lt1 : (p.1 : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  have hpow_zero : Filter.Tendsto (fun K : ℕ => ((p.1 : ℝ)⁻¹) ^ K) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (by linarith)) hinv_lt1
  have hδ_pos : 0 < ε / (2 * (Real.log (p.1 : ℝ) / ((p.1 : ℝ) ^ s * ((p.1 : ℝ) - 1)))) :=
    div_pos hε (mul_pos two_pos (traceGrowthTerm_pos s p))
  rcases (Metric.tendsto_atTop.mp hpow_zero) _ hδ_pos with ⟨K, hK⟩
  have hK_bound : ((p.1 : ℝ)⁻¹) ^ K <
      ε / (2 * (Real.log (p.1 : ℝ) / ((p.1 : ℝ) ^ s * ((p.1 : ℝ) - 1)))) := by
    have := hK K le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr (by linarith)) K)] at this
    exact this
  -- Choose `N₀` large enough that `(K + 1) * log p / N₀ < ε / 2` and `N₀ ≥ (s + K + 1) * p^s`:
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * ((K : ℝ) + 1) * Real.log (p.1 : ℝ) / ε)
  refine ⟨max (max N₀ 1) ((K + 1) * p.1 ^ s), fun j hj => ?_⟩
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have hj_N0 : (N₀ : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr (by omega)
  have hval_upper :
      ((traceModulus s j).factorization p.1 : ℝ) * Real.log (p.1 : ℝ) / (j : ℝ) ≤
        traceGrowthTerm s p := by
    rw [traceModulus_factorization hp]
    have h1 := factorial_factorization_le_div_sub_one hp (j / p.1 ^ s)
    have hdiv_le : ((j / p.1 ^ s : ℕ) : ℝ) ≤ (j : ℝ) / ((p.1 : ℝ) ^ s) := by
      rw [le_div_iff₀ (pow_pos (by linarith) s)]
      exact_mod_cast Nat.div_mul_le_self j (p.1 ^ s)
    have h2 : (((j / p.1 ^ s).factorial.factorization p.1 : ℕ) : ℝ) ≤
        (j : ℝ) / ((p.1 : ℝ) ^ s * ((p.1 : ℝ) - 1)) := by
      calc (((j / p.1 ^ s).factorial.factorization p.1 : ℕ) : ℝ)
          ≤ ((j / p.1 ^ s : ℕ) : ℝ) / ((p.1 : ℝ) - 1) := h1
        _ ≤ ((j : ℝ) / ((p.1 : ℝ) ^ s)) / ((p.1 : ℝ) - 1) :=
            div_le_div_of_nonneg_right hdiv_le (by linarith)
        _ = (j : ℝ) / ((p.1 : ℝ) ^ s * ((p.1 : ℝ) - 1)) := by rw [div_div]
    unfold traceGrowthTerm
    rw [div_le_iff₀ hj_pos]
    calc (((j / p.1 ^ s).factorial.factorization p.1 : ℕ) : ℝ) * Real.log (p.1 : ℝ)
        ≤ ((j : ℝ) / ((p.1 : ℝ) ^ s * ((p.1 : ℝ) - 1))) * Real.log (p.1 : ℝ) :=
          mul_le_mul_of_nonneg_right h2 hlog_pos.le
      _ = Real.log (p.1 : ℝ) / ((p.1 : ℝ) ^ s * ((p.1 : ℝ) - 1)) * (j : ℝ) := by ring
  have hval_lower :
      traceGrowthTerm s p - ε <
        ((traceModulus s j).factorization p.1 : ℝ) * Real.log (p.1 : ℝ) / (j : ℝ) := by
    rw [traceModulus_factorization hp]
    have hK_le : K ≤ j / p.1 ^ s := by
      have : (K + 1) * p.1 ^ s ≤ j := by omega
      have hpos_ps : 0 < p.1 ^ s := pow_pos hp.pos s
      have := Nat.div_le_div_right (c := p.1 ^ s) this
      rw [Nat.mul_div_cancel _ hpos_ps] at this
      omega
    rw [factorial_factorization_eq_sum hp (le_rfl : j / p.1 ^ s ≤ j / p.1 ^ s)]
    have hsub_sum :
        (∑ k ∈ Finset.Icc 1 K, (((j / p.1 ^ s) / p.1 ^ k : ℕ) : ℝ)) ≤
          ((∑ k ∈ Finset.Icc 1 (j / p.1 ^ s), (j / p.1 ^ s) / p.1 ^ k : ℕ) : ℝ) := by
      push_cast
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Icc_subset_Icc_right hK_le) fun _ _ _ => Nat.cast_nonneg _
    have hfloor_lower :
        ∀ k ∈ Finset.Icc 1 K,
          (j : ℝ) / ((p.1 : ℝ) ^ (s + k)) - 1 ≤ (((j / p.1 ^ s) / p.1 ^ k : ℕ) : ℝ) := by
      intro k _
      rw [Nat.div_div_eq_div_mul, ← pow_add]
      have hlt : (j : ℝ) < (((j / p.1 ^ (s + k) : ℕ) : ℝ) + 1) * ((p.1 : ℝ) ^ (s + k)) := by
        have hnat : j < (j / p.1 ^ (s + k) + 1) * p.1 ^ (s + k) := by
          have hdiv := Nat.div_add_mod j (p.1 ^ (s + k))
          have hmod := Nat.mod_lt j (pow_pos hp.pos (s + k))
          nlinarith
        exact_mod_cast hnat
      have hdiv_lt : (j : ℝ) / ((p.1 : ℝ) ^ (s + k)) < ((j / p.1 ^ (s + k) : ℕ) : ℝ) + 1 :=
        (div_lt_iff₀ (pow_pos (by linarith) _)).mpr hlt
      linarith
    have hsum_lower :
        (j : ℝ) * (1 - ((p.1 : ℝ)⁻¹) ^ K) / ((p.1 : ℝ) ^ s * ((p.1 : ℝ) - 1)) - (K : ℝ) ≤
          ∑ k ∈ Finset.Icc 1 K, (((j / p.1 ^ s) / p.1 ^ k : ℕ) : ℝ) := by
      have h1 := Finset.sum_le_sum hfloor_lower
      rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
        nsmul_eq_mul, mul_one] at h1
      have hgeom_eq :
          (∑ k ∈ Finset.Icc 1 K, (j : ℝ) / ((p.1 : ℝ) ^ (s + k))) =
            (j : ℝ) * (1 - ((p.1 : ℝ)⁻¹) ^ K) / ((p.1 : ℝ) ^ s * ((p.1 : ℝ) - 1)) := by
        have htel :
            (∑ k ∈ Finset.Icc 1 K, ((p.1 : ℝ)⁻¹) ^ k) =
              (1 - ((p.1 : ℝ)⁻¹) ^ K) / ((p.1 : ℝ) - 1) := by
          rw [eq_div_iff (by linarith : (p.1 : ℝ) - 1 ≠ 0)]
          clear h1 hK_le hsub_sum hfloor_lower hK_bound hK hN₀ hj hj_pos hj_N0 hval_upper
          induction K with
          | zero => simp
          | succ K ih =>
              have hIcc : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
                ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              rw [hIcc, Finset.sum_insert (by simp), add_mul, ih, pow_succ]
              have hp_ne : (p.1 : ℝ) ≠ 0 := by linarith
              field_simp
              ring
        have hrew :
            (∑ k ∈ Finset.Icc 1 K, (j : ℝ) / ((p.1 : ℝ) ^ (s + k))) =
              ((j : ℝ) / ((p.1 : ℝ) ^ s)) * ∑ k ∈ Finset.Icc 1 K, ((p.1 : ℝ)⁻¹) ^ k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [pow_add, inv_pow]
          ring
        rw [hrew, htel]
        field_simp
      rwa [hgeom_eq] at h1
    have hcomb := le_trans hsum_lower hsub_sum
    have hK_err : ((K : ℝ) * Real.log (p.1 : ℝ)) / (j : ℝ) < ε / 2 := by
      have h1 : 2 * ((K : ℝ) + 1) * Real.log (p.1 : ℝ) / ε < (j : ℝ) := lt_of_lt_of_le hN₀ hj_N0
      have h2 : 2 * ((K : ℝ) + 1) * Real.log (p.1 : ℝ) < (j : ℝ) * ε :=
        (div_lt_iff₀ hε).mp h1
      rw [div_lt_iff₀ hj_pos]
      nlinarith
    have htail_err : traceGrowthTerm s p * ((p.1 : ℝ)⁻¹) ^ K < ε / 2 := by
      have h1 := (lt_div_iff₀ (mul_pos two_pos (traceGrowthTerm_pos s p))).mp hK_bound
      unfold traceGrowthTerm at h1 ⊢
      linarith
    have hmul_div :
        traceGrowthTerm s p * (1 - ((p.1 : ℝ)⁻¹) ^ K) - ((K : ℝ) * Real.log (p.1 : ℝ)) / (j : ℝ) ≤
          ((∑ k ∈ Finset.Icc 1 (j / p.1 ^ s), (j / p.1 ^ s) / p.1 ^ k : ℕ) : ℝ) *
            Real.log (p.1 : ℝ) / (j : ℝ) := by
      have hscaled := mul_le_mul_of_nonneg_right hcomb (div_nonneg hlog_pos.le hj_pos.le)
      have hlhs :
          ((j : ℝ) * (1 - ((p.1 : ℝ)⁻¹) ^ K) / ((p.1 : ℝ) ^ s * ((p.1 : ℝ) - 1)) - (K : ℝ)) *
              (Real.log (p.1 : ℝ) / (j : ℝ)) =
            traceGrowthTerm s p * (1 - ((p.1 : ℝ)⁻¹) ^ K) -
              ((K : ℝ) * Real.log (p.1 : ℝ)) / (j : ℝ) := by
        unfold traceGrowthTerm
        have hj_ne : (j : ℝ) ≠ 0 := hj_pos.ne'
        field_simp
      rw [hlhs] at hscaled
      simpa [mul_div_assoc] using hscaled
    linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- **Exponential Growth Rate of `C_{s, j}` (`Jet-extensions` §3.3):**
For every `s ≥ 1`,
`lim_{j → ∞} log(traceModulus s j) / j = ∑' p : Nat.Primes, log p / (p^s (p - 1))`. -/
theorem tendsto_log_traceModulus_div {s : ℕ} (hs : 1 ≤ s) :
    Filter.Tendsto
      (fun j : ℕ => Real.log (traceModulus s j : ℝ) / (j : ℝ))
      Filter.atTop (nhds (∑' p : Nat.Primes, traceGrowthTerm s p)) := by
  let F : ℕ → Nat.Primes → ℝ := fun j p =>
    ((traceModulus s j).factorization p.1 : ℝ) * Real.log (p.1 : ℝ) / (j : ℝ)
  have hlog_eq : ∀ j : ℕ, 1 ≤ j →
      Real.log (traceModulus s j : ℝ) / (j : ℝ) = ∑' p : Nat.Primes, F j p := by
    intro j hj
    have hprod_eq :
        Real.log (traceModulus s j : ℝ) =
          ∑ p ∈ (Finset.range (j + 1)).filter Nat.Prime,
            ((traceModulus s j).factorization p : ℝ) * Real.log (p : ℝ) := by
      have hlog_raw :
          Real.log (traceModulus s j : ℝ) =
            ∑ p ∈ (Finset.range (j + 1)).filter Nat.Prime,
              ((j / p ^ s).factorial.factorization p : ℝ) * Real.log (p : ℝ) := by
        unfold traceModulus
        push_cast
        rw [Real.log_prod fun p hp =>
          pow_ne_zero _ (Nat.cast_ne_zero.mpr (Finset.mem_filter.mp hp).2.ne_zero)]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Real.log_pow]
      rw [hlog_raw]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [traceModulus_factorization (Finset.mem_filter.mp hp).2]
    rw [hprod_eq, div_eq_mul_inv, Finset.sum_mul]
    simp_rw [← div_eq_mul_inv]
    -- The support of `F j` is finite (contained in primes `p ≤ j`):
    let S : Finset Nat.Primes :=
      ((Finset.range (j + 1)).filter Nat.Prime).attach.map
        ⟨fun x : {n // n ∈ (Finset.range (j + 1)).filter Nat.Prime} =>
            (⟨x.1, (Finset.mem_filter.mp x.2).2⟩ : Nat.Primes),
          fun _ _ h => Subtype.ext (congrArg (fun q : Nat.Primes => q.1) h)⟩
    have hsupp : ∀ p : Nat.Primes, p ∉ S → F j p = 0 := by
      intro p hpS
      have hp_gt : j < p.1 := by
        by_contra hle
        apply hpS
        simp only [S, Finset.mem_map, Finset.mem_attach, true_and]
        exact ⟨⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), p.2⟩⟩, rfl⟩
      dsimp [F]
      rw [traceModulus_factorization p.2]
      have hdiv_lt : j / p.1 ^ s < p.1 := lt_of_le_of_lt (Nat.div_le_self j (p.1 ^ s)) hp_gt
      have hfac0 : (j / p.1 ^ s).factorial.factorization p.1 = 0 := by
        rw [factorial_factorization_eq_sum p.2 (le_rfl : j / p.1 ^ s ≤ j / p.1 ^ s)]
        refine Finset.sum_eq_zero fun k hk => ?_
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hle_pk : p.1 ≤ p.1 ^ k := le_self_pow₀ p.2.one_lt.le (by omega)
        exact Nat.div_eq_of_lt (lt_of_lt_of_le hdiv_lt hle_pk)
      simp [hfac0]
    rw [tsum_eq_sum hsupp]
    symm
    refine Finset.sum_bij (fun (p : Nat.Primes) _ => p.1) ?_ ?_ ?_ ?_
    · intro p hpS
      simp only [S, Finset.mem_map, Finset.mem_attach, true_and] at hpS
      rcases hpS with ⟨⟨q, hq⟩, rfl⟩
      exact hq
    · intro p₁ _ p₂ _ heq
      exact Subtype.ext heq
    · intro q hq
      refine ⟨⟨q, (Finset.mem_filter.mp hq).2⟩, ?_, rfl⟩
      exact Finset.mem_map.mpr ⟨⟨q, hq⟩, Finset.mem_attach _ _, rfl⟩
    · intro p _
      rfl
  have hdom : ∀ j : ℕ, ∀ p : Nat.Primes, ‖F j p‖ ≤ traceGrowthTerm s p := by
    intro j p
    rw [Real.norm_eq_abs]
    dsimp [F]
    have hnn : 0 ≤ ((traceModulus s j).factorization p.1 : ℝ) * Real.log (p.1 : ℝ) / (j : ℝ) :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_pos (Nat.one_lt_cast.mpr p.2.one_lt)).le)
        (Nat.cast_nonneg j)
    rw [abs_of_nonneg hnn]
    by_cases hj0 : j = 0
    · subst hj0; simp [(traceGrowthTerm_pos s p).le]
    · have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj0)
      rw [traceModulus_factorization p.2]
      have h1 := factorial_factorization_le_div_sub_one p.2 (j / p.1 ^ s)
      have hdiv_le : ((j / p.1 ^ s : ℕ) : ℝ) ≤ (j : ℝ) / ((p.1 : ℝ) ^ s) := by
        rw [le_div_iff₀ (pow_pos (Nat.cast_pos.mpr p.2.pos) s)]
        exact_mod_cast Nat.div_mul_le_self j (p.1 ^ s)
      have hp1 : (1 : ℝ) < (p.1 : ℝ) := Nat.one_lt_cast.mpr p.2.one_lt
      have h2 : (((j / p.1 ^ s).factorial.factorization p.1 : ℕ) : ℝ) ≤
          (j : ℝ) / ((p.1 : ℝ) ^ s * ((p.1 : ℝ) - 1)) := by
        calc (((j / p.1 ^ s).factorial.factorization p.1 : ℕ) : ℝ)
            ≤ ((j / p.1 ^ s : ℕ) : ℝ) / ((p.1 : ℝ) - 1) := h1
          _ ≤ ((j : ℝ) / ((p.1 : ℝ) ^ s)) / ((p.1 : ℝ) - 1) :=
              div_le_div_of_nonneg_right hdiv_le (by linarith)
          _ = (j : ℝ) / ((p.1 : ℝ) ^ s * ((p.1 : ℝ) - 1)) := by rw [div_div]
      unfold traceGrowthTerm
      rw [div_le_iff₀ hj_pos]
      calc (((j / p.1 ^ s).factorial.factorization p.1 : ℕ) : ℝ) * Real.log (p.1 : ℝ)
          ≤ ((j : ℝ) / ((p.1 : ℝ) ^ s * ((p.1 : ℝ) - 1))) * Real.log (p.1 : ℝ) :=
            mul_le_mul_of_nonneg_right h2 (Real.log_pos hp1).le
        _ = Real.log (p.1 : ℝ) / ((p.1 : ℝ) ^ s * ((p.1 : ℝ) - 1)) * (j : ℝ) := by ring
  have hlim : Filter.Tendsto (fun j : ℕ => ∑' p : Nat.Primes, F j p) Filter.atTop
      (nhds (∑' p : Nat.Primes, traceGrowthTerm s p)) :=
    tendsto_tsum_of_dominated_convergence (summable_traceGrowth_term hs)
      (fun p => tendsto_traceModulus_prime_term s p)
      (Filter.Eventually.of_forall fun j p => hdom j p)
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with j hj
  exact (hlog_eq j hj).symm

/-- The exponential growth limit `∑' p, log p / (p^s (p - 1))` is strictly positive for `s ≥ 1`. -/
theorem traceGrowth_limit_pos {s : ℕ} (hs : 1 ≤ s) :
    0 < ∑' p : Nat.Primes, traceGrowthTerm s p := by
  let p2 : Nat.Primes := ⟨2, Nat.prime_two⟩
  have hle : traceGrowthTerm s p2 ≤ ∑' p : Nat.Primes, traceGrowthTerm s p :=
    (summable_traceGrowth_term hs).le_tsum p2 fun p _ => (traceGrowthTerm_pos s p).le
  exact lt_of_lt_of_le (traceGrowthTerm_pos s p2) hle

end ArithmeticJets.ShiftedProgressionTrace
