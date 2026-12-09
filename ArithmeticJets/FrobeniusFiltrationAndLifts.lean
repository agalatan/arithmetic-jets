/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ArithmeticJets
public import Mathlib.NumberTheory.Chebyshev

/-!
# Binomial-GCD Frobenius Flow Filtrations, Wronskian Images, and Function-Field Lifts

This module formalizes two unconditionally verified pillars connecting integer-valued
binomial-GCD Frobenius filtrations to three-point Wronskian lattices and function-field
tangent lifts:

1. **Pillar 1 — Binomial-GCD Frobenius Flow Filtration, Scholze Period-`log p` Step Jumps,
   Exact von Mangoldt Terminal Jump, & Three-Point Binomial Wronskian Image:**
   - `binomGcd_eq_div_gcd`: For all `1 ≤ d` and `1 ≤ n`,
     `gcd_{1 ≤ j ≤ d} binom(n, j) = n / gcd(n, lcm(1, ..., d))`.
   - `binomGcd_step_prime_pow`, `binomGcd_step_prime_pow_eq_iff`, &
     `binomGcd_step_prime_pow_eq_one_iff`: At prime powers `p^k` (`1 ≤ k`), the step ratio
     `binomGcd (p^k - 1) n / binomGcd (p^k) n` equals `p` iff `k ≤ v_p(n)` (`p^k ∣ n`),
     and `1` iff `v_p(n) < k`.
   - `binomGcd_self`, `binomGcd_pred_self`, & `log_binomGcd_terminal_jump`: For all `n ≥ 2`,
     `binomGcd n n = 1` and `log (binomGcd (n - 1) n / binomGcd n n) = Λ(n)`.
   - `threePointBinomWronskianGcd_eq`, `threePointBinomWronskianGcd_dvd_abc_div_rad_iff`,
     `exists_intValued_wronskian_eq_abc_div_rad_iff`, &
     `threePointBinomWronskianGcd_eq_abc_div_rad_iff`: For any primitive positive triple
     `a + b = c` (`Nat.Coprime a b`, `0 < a`, `0 < b`) and `2 ≤ d`,
     `gcd_{2 ≤ j ≤ d} |c binom(a, j) - a binom(c, j)| = abc / gcd(abc, lcm(1, ..., d))`,
     with exact degree characterizations for recovering `abc / rad(abc)`.

2. **Pillar 2 — Function-Field Lift Admissible Tangent Multiplier & Extremal
   `(n - 1)^2 + 4 n = (n + 1)^2` Family:**
   - `liftMultiplier`, `isLeast_liftMultiplier`, & `archimedean_radical_bridge`:
     `liftMultiplier a b c u v` is the least positive `K : ℕ` with
     `(abc / rad(abc) : ℤ) ∣ K * (c u - a v)` and satisfies the universal bridge
     `c / rad(abc) ≤ (liftMultiplier * |c u - a v|) / (a b)`.
   - `extremal_even_coprime_a_b`, `extremal_even_coprime_a_c`, `extremal_wronskian_eq`,
     `extremal_even_liftMultiplier_closed_form`, `extremal_even_attains_minimal_wronskian`,
     & `extremal_even_archimedean_radical_eq`: Specialization to `(2m - 1)^2 + 8m = (2m + 1)^2`
     with derivative direction `(2(2m - 1), 2(2m + 1))`, proving `W_0 = 4((2m)^2 - 1)`,
     `liftMultiplier = 2m((2m)^2 - 1) / rad(abc)`, and exact attainment of `abc / rad(abc)`.
-/

@[expose] public section

namespace ArithmeticJets.FrobeniusFiltrationAndLifts

/-! ## Section 1: Binomial-GCD Frobenius Flow Filtration -/

/-- Least common multiple `L(d) = lcm(1, ..., d)` of the initial interval `[1, d]`. -/
def lcmUpTo (d : ℕ) : ℕ :=
  (Finset.Icc 1 d).lcm id

/-- `lcmUpTo d` coincides definitionally with Mathlib's `Nat.lcmUpto d`. -/
theorem lcmUpTo_eq_nat_lcmUpto (d : ℕ) : lcmUpTo d = Nat.lcmUpto d :=
  rfl

/-- `lcmUpTo d` is strictly positive for every `d : ℕ`. -/
theorem lcmUpTo_pos (d : ℕ) : 0 < lcmUpTo d :=
  Nat.lcmUpto_pos d

/-- For any prime `p`, the `p`-adic valuation of `lcmUpTo d` is `⌊log_p d⌋`. -/
theorem factorization_lcmUpTo (d : ℕ) {p : ℕ} (hp : p.Prime) :
    (lcmUpTo d).factorization p = Nat.log p d :=
  Nat.factorization_lcmUpto d hp

/-- Binomial-GCD determinant filtration `gcd_{1 ≤ j ≤ d} binom(n, j)`. -/
def binomGcd (d n : ℕ) : ℕ :=
  (Finset.Icc 1 d).gcd (fun j => Nat.choose n j)

/-- For `1 ≤ d` and `1 ≤ n`, `binomGcd d n` is nonzero. -/
theorem binomGcd_ne_zero {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) :
    binomGcd d n ≠ 0 := by
  intro h0
  have h1 : 1 ∈ Finset.Icc 1 d := Finset.mem_Icc.mpr ⟨le_rfl, hd⟩
  have hc1 : Nat.choose n 1 = 0 := (Finset.gcd_eq_zero_iff.mp h0) 1 h1
  rw [Nat.choose_one_right] at hc1
  omega

/-- For `1 ≤ d` and `1 ≤ n`, `binomGcd d n` is strictly positive. -/
theorem binomGcd_pos {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) :
    0 < binomGcd d n :=
  Nat.pos_of_ne_zero (binomGcd_ne_zero hd hn)

/-- For `1 ≤ d`, `binomGcd d n` divides `n = binom(n, 1)`. -/
theorem binomGcd_dvd_self {d n : ℕ} (hd : 1 ≤ d) :
    binomGcd d n ∣ n := by
  have h1 : 1 ∈ Finset.Icc 1 d := Finset.mem_Icc.mpr ⟨le_rfl, hd⟩
  simpa [binomGcd, Nat.choose_one_right] using
    (Finset.gcd_dvd (s := Finset.Icc 1 d) (f := fun j => Nat.choose n j) h1)

/-- `binomGcd d n` is antitone in `d` under divisibility. -/
theorem binomGcd_anti {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) (n : ℕ) :
    binomGcd d₂ n ∣ binomGcd d₁ n := by
  refine Finset.dvd_gcd fun j hj => ?_
  rcases Finset.mem_Icc.mp hj with ⟨hj1, hjd1⟩
  exact Finset.gcd_dvd (Finset.mem_Icc.mpr ⟨hj1, le_trans hjd1 h⟩)

/-- Lower-bound divisibility: `n / gcd(n, lcmUpTo d)` divides `binomGcd d n` for `1 ≤ n`. -/
theorem div_gcd_dvd_binomGcd (d : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    n / Nat.gcd n (lcmUpTo d) ∣ binomGcd d n := by
  refine Finset.dvd_gcd fun j hj => ?_
  by_cases hcj : Nat.choose n j = 0
  · rw [hcj]
    exact dvd_zero _
  · rcases Finset.mem_Icc.mp hj with ⟨hj1, _⟩
    have hn0 : n ≠ 0 := by omega
    have hL0 : lcmUpTo d ≠ 0 := (lcmUpTo_pos d).ne'
    have hg0 : Nat.gcd n (lcmUpTo d) ≠ 0 := Nat.gcd_ne_zero_left hn0
    have hdiv0 : n / Nat.gcd n (lcmUpTo d) ≠ 0 :=
      Nat.div_ne_zero_iff.mpr ⟨hg0, Nat.gcd_le_left (lcmUpTo d) (by omega)⟩
    refine (Nat.factorization_le_iff_dvd hdiv0 hcj).mp fun p => ?_
    by_cases hp : p.Prime
    · have hid := Nat.add_one_mul_choose_eq (n - 1) (j - 1)
      have hn1 : n - 1 + 1 = n := by omega
      have hj1' : j - 1 + 1 = j := by omega
      rw [hn1, hj1'] at hid
      have hprod_rhs : Nat.choose n j * j ≠ 0 := mul_ne_zero hcj (by omega)
      have hprod_lhs : n * Nat.choose (n - 1) (j - 1) ≠ 0 := by
        rw [hid]; exact hprod_rhs
      have hpred0 : Nat.choose (n - 1) (j - 1) ≠ 0 :=
        right_ne_zero_of_mul hprod_lhs
      have hfeq := congrArg (fun x => x.factorization p) hid
      rw [Nat.factorization_mul hn0 hpred0, Finsupp.add_apply,
        Nat.factorization_mul hcj (by omega), Finsupp.add_apply] at hfeq
      have hjdvd : j ∣ lcmUpTo d := Finset.dvd_lcm hj
      have hjfac : j.factorization p ≤ (lcmUpTo d).factorization p :=
        (Nat.factorization_le_iff_dvd (by omega) hL0).mpr hjdvd p
      rw [Nat.factorization_div (Nat.gcd_dvd_left n (lcmUpTo d)),
        Finsupp.tsub_apply, Nat.factorization_gcd hn0 hL0, Finsupp.inf_apply]
      omega
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- Ultrametric valuation invariance: when `p^k ∣ n` and `1 ≤ i < p^k`, `v_p(n - i) = v_p(i)`. -/
lemma factorization_sub_of_lt_prime_pow {p k n i : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (hpk : p ^ k ∣ n) (hi_pos : 1 ≤ i) (hi_lt : i < p ^ k) :
    (n - i).factorization p = i.factorization p := by
  have hn_ge : p ^ k ≤ n := Nat.le_of_dvd (by omega) hpk
  have hi0 : i ≠ 0 := by omega
  have hni0 : n - i ≠ 0 := by omega
  set v := i.factorization p
  have hvk : v < k := by
    by_contra hge
    have hdvd : p ^ k ∣ i :=
      (hp.pow_dvd_iff_le_factorization hi0).mpr (by omega)
    have hle : p ^ k ≤ i := Nat.le_of_dvd hi_pos hdvd
    omega
  have hpv_i : p ^ v ∣ i := (hp.pow_dvd_iff_le_factorization hi0).mpr le_rfl
  have hpv1_n : p ^ (v + 1) ∣ n :=
    dvd_trans (Nat.pow_dvd_pow p (by omega : v + 1 ≤ k)) hpk
  have hpv_n : p ^ v ∣ n :=
    dvd_trans (Nat.pow_dvd_pow p (Nat.le_succ v)) hpv1_n
  have hle1 : v ≤ (n - i).factorization p :=
    (hp.pow_dvd_iff_le_factorization hni0).mp (Nat.dvd_sub hpv_n hpv_i)
  have hle2 : (n - i).factorization p ≤ v := by
    by_contra hgt
    have hpv1_ni : p ^ (v + 1) ∣ n - i :=
      (hp.pow_dvd_iff_le_factorization hni0).mpr (by omega)
    have hpv1_i : p ^ (v + 1) ∣ i := by
      have hdvd_sub : p ^ (v + 1) ∣ n - (n - i) := Nat.dvd_sub hpv1_n hpv1_ni
      have hsub : n - (n - i) = i := by omega
      rwa [hsub] at hdvd_sub
    have hv1 : v + 1 ≤ v :=
      (hp.pow_dvd_iff_le_factorization hi0).mp hpv1_i
    omega
  omega

/-- Descending-factorial `p`-adic valuation matches factorial valuation below `p^k`
when `p^k ∣ n`. -/
lemma factorization_descFactorial_eq_factorial {p k n j : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (hpk : p ^ k ∣ n) (hj : j ≤ p ^ k - 1) :
    ((n - 1).descFactorial j).factorization p = j.factorial.factorization p := by
  induction j with
  | zero => simp
  | succ j ih =>
      have hn_ge : p ^ k ≤ n := Nat.le_of_dvd (by omega) hpk
      have hpk_pos : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
      have hj_lt : j + 1 < p ^ k := by omega
      have hdesc_ne : (n - 1).descFactorial j ≠ 0 := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]
        exact mul_ne_zero (Nat.factorial_ne_zero j)
          (Nat.choose_pos (by omega : j ≤ n - 1)).ne'
      have hfac_term : n - 1 - j = n - (j + 1) := by omega
      rw [Nat.descFactorial_succ, hfac_term,
        Nat.factorization_mul (by omega) hdesc_ne, Finsupp.add_apply,
        Nat.factorial_succ,
        Nat.factorization_mul (by omega) (Nat.factorial_ne_zero j), Finsupp.add_apply,
        factorization_sub_of_lt_prime_pow hp hn hpk (by omega) hj_lt,
        ih (by omega)]

/-- Exact `p`-adic valuation of `binom(n, p^k)` when `1 ≤ k ≤ v_p(n)`:
`v_p(binom(n, p^k)) = v_p(n) - k`. -/
theorem factorization_choose_prime_pow {p k n : ℕ} (hp : p.Prime) (_hk : 1 ≤ k)
    (hn : 1 ≤ n) (hpk : k ≤ n.factorization p) :
    (Nat.choose n (p ^ k)).factorization p = n.factorization p - k := by
  have hn0 : n ≠ 0 := by omega
  have hdvd : p ^ k ∣ n := (hp.pow_dvd_iff_le_factorization hn0).mpr hpk
  have hn_ge : p ^ k ≤ n := Nat.le_of_dvd (by omega) hdvd
  have hpk_pos : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
  set m := p ^ k - 1
  have hm_le : m ≤ n - 1 := by omega
  have hchoose_m_ne : Nat.choose (n - 1) m ≠ 0 := (Nat.choose_pos hm_le).ne'
  have hdesc_eq := Nat.descFactorial_eq_factorial_mul_choose (n - 1) m
  have hdesc_fac := factorization_descFactorial_eq_factorial hp hn hdvd (le_rfl : m ≤ p ^ k - 1)
  rw [hdesc_eq, Nat.factorization_mul (Nat.factorial_ne_zero m) hchoose_m_ne,
    Finsupp.add_apply] at hdesc_fac
  have hchoose_m_fac : (Nat.choose (n - 1) m).factorization p = 0 := by omega
  have hid := Nat.add_one_mul_choose_eq (n - 1) m
  have hn1 : n - 1 + 1 = n := by omega
  have hm1 : m + 1 = p ^ k := by omega
  rw [hn1, hm1] at hid
  have hchoose_pk_ne : Nat.choose n (p ^ k) ≠ 0 := (Nat.choose_pos hn_ge).ne'
  have hfeq := congrArg (fun x => x.factorization p) hid
  rw [Nat.factorization_mul hn0 hchoose_m_ne, Finsupp.add_apply,
    Nat.factorization_mul hchoose_pk_ne (by omega), Finsupp.add_apply,
    hchoose_m_fac, Nat.factorization_pow, Finsupp.smul_apply,
    hp.factorization_self, smul_eq_mul, mul_one] at hfeq
  omega

/-- **Unconditional Binomial-GCD Frobenius Filtration Identity:**
For all `1 ≤ d` and `1 ≤ n`, `gcd_{1 ≤ j ≤ d} binom(n, j) = n / gcd(n, lcm(1, ..., d))`. -/
theorem binomGcd_eq_div_gcd {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) :
    binomGcd d n = n / Nat.gcd n (lcmUpTo d) := by
  have hn0 : n ≠ 0 := by omega
  have hL0 : lcmUpTo d ≠ 0 := (lcmUpTo_pos d).ne'
  have hg0 : Nat.gcd n (lcmUpTo d) ≠ 0 := Nat.gcd_ne_zero_left hn0
  have hrhs0 : n / Nat.gcd n (lcmUpTo d) ≠ 0 :=
    Nat.div_ne_zero_iff.mpr ⟨hg0, Nat.gcd_le_left (lcmUpTo d) (by omega)⟩
  refine Nat.eq_of_factorization_eq (binomGcd_ne_zero hd hn) hrhs0 fun p => ?_
  by_cases hp : p.Prime
  · have hlow :
        (n / Nat.gcd n (lcmUpTo d)).factorization p ≤ (binomGcd d n).factorization p :=
      (Nat.factorization_le_iff_dvd hrhs0 (binomGcd_ne_zero hd hn)).mpr
        (div_gcd_dvd_binomGcd d hn) p
    have hrhs_fac :
        (n / Nat.gcd n (lcmUpTo d)).factorization p =
          n.factorization p - min (n.factorization p) (Nat.log p d) := by
      rw [Nat.factorization_div (Nat.gcd_dvd_left n (lcmUpTo d)),
        Finsupp.tsub_apply, Nat.factorization_gcd hn0 hL0, Finsupp.inf_apply,
        factorization_lcmUpTo d hp]
    set k := min (n.factorization p) (Nat.log p d)
    have hhigh : (binomGcd d n).factorization p ≤ n.factorization p - k := by
      by_cases hk0 : k = 0
      · rw [hk0, Nat.sub_zero]
        exact (Nat.factorization_le_iff_dvd (binomGcd_ne_zero hd hn) hn0).mpr
          (binomGcd_dvd_self hd) p
      · have hk1 : 1 ≤ k := by omega
        have hk_n : k ≤ n.factorization p := min_le_left _ _
        have hk_d : k ≤ Nat.log p d := min_le_right _ _
        have hpk_le_d : p ^ k ≤ d := Nat.pow_le_of_le_log (by omega) hk_d
        have hpk_pos : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
        have hmem : p ^ k ∈ Finset.Icc 1 d := Finset.mem_Icc.mpr ⟨hpk_pos, hpk_le_d⟩
        have hdvd_choose : binomGcd d n ∣ Nat.choose n (p ^ k) :=
          Finset.gcd_dvd hmem
        have hpk_le_n : p ^ k ≤ n :=
          Nat.le_of_dvd (by omega) ((hp.pow_dvd_iff_le_factorization hn0).mpr hk_n)
        have hchoose_ne : Nat.choose n (p ^ k) ≠ 0 := (Nat.choose_pos hpk_le_n).ne'
        have hle_choose :
            (binomGcd d n).factorization p ≤ (Nat.choose n (p ^ k)).factorization p :=
          (Nat.factorization_le_iff_dvd (binomGcd_ne_zero hd hn) hchoose_ne).mpr
            hdvd_choose p
        rwa [factorization_choose_prime_pow hp hk1 hn hk_n] at hle_choose
    rw [hrhs_fac]
    exact le_antisymm hhigh (by rwa [hrhs_fac] at hlow)
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-! ## Section 2: Scholze Period-`log p` Step Jumps & Exact von Mangoldt Terminal Jump -/

/-- Exact base-`p` logarithm just below a prime power: `⌊log_p (p^k - 1)⌋ = k - 1`. -/
lemma nat_log_prime_pow_pred {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    Nat.log p (p ^ k - 1) = k - 1 := by
  have hpk_eq : p ^ k = p * p ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
  have hp2 : 2 ≤ p := hp.two_le
  have hpow_pos : 1 ≤ p ^ (k - 1) := Nat.one_le_pow (k - 1) p hp.pos
  have hpow_le : p ^ (k - 1) ≤ p ^ k - 1 := by
    have hmul : 2 * p ^ (k - 1) ≤ p ^ k := by
      rw [hpk_eq]; exact Nat.mul_le_mul_right (p ^ (k - 1)) hp2
    omega
  have hle : k - 1 ≤ Nat.log p (p ^ k - 1) :=
    Nat.le_log_of_pow_le hp.one_lt hpow_le
  have hlt : ¬ k ≤ Nat.log p (p ^ k - 1) := by
    intro hge
    have hcontra : p ^ k ≤ p ^ k - 1 :=
      Nat.pow_le_of_le_log (by omega) hge
    omega
  omega

/-- Base-`q` logarithm is unchanged across `p^k - 1` vs `p^k` for distinct primes `q ≠ p`. -/
lemma nat_log_prime_pow_pred_of_ne {p q k : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : q ≠ p) (hk : 1 ≤ k) :
    Nat.log q (p ^ k - 1) = Nat.log q (p ^ k) := by
  have hpk2 : 2 ≤ p ^ k := by
    calc 2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk
  have hle : Nat.log q (p ^ k - 1) ≤ Nat.log q (p ^ k) :=
    Nat.log_mono_right (by omega)
  set r := Nat.log q (p ^ k)
  by_cases hr0 : r = 0
  · omega
  · have hr1 : 1 ≤ r := by omega
    have hqr_le : q ^ r ≤ p ^ k := Nat.pow_le_of_le_log (by omega) le_rfl
    have hqr_ne : q ^ r ≠ p ^ k := by
      intro heq
      have hqdvd_qr : q ∣ q ^ r := dvd_pow_self q (by omega)
      rw [heq] at hqdvd_qr
      have hqdvd_p : q ∣ p := hq.dvd_of_dvd_pow hqdvd_qr
      exact hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp hqdvd_p)
    have hge : r ≤ Nat.log q (p ^ k - 1) :=
      Nat.le_log_of_pow_le hq.one_lt (by omega : q ^ r ≤ p ^ k - 1)
    omega

/-- **Scholze Period-`log p` Step Jump Formula:**
For prime `p`, `1 ≤ k`, and `1 ≤ n`, `binomGcd (p^k - 1) n / binomGcd (p^k) n` equals `p`
when `k ≤ n.factorization p` and `1` otherwise. -/
theorem binomGcd_step_prime_pow {p k n : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    binomGcd (p ^ k - 1) n / binomGcd (p ^ k) n =
      if k ≤ n.factorization p then p else 1 := by
  have hpk2 : 2 ≤ p ^ k := by
    calc 2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk
  have hd1 : 1 ≤ p ^ k - 1 := by omega
  have hd2 : 1 ≤ p ^ k := by omega
  have hdvd : binomGcd (p ^ k) n ∣ binomGcd (p ^ k - 1) n :=
    binomGcd_anti (by omega) n
  have hne1 : binomGcd (p ^ k - 1) n ≠ 0 := binomGcd_ne_zero hd1 hn
  have hne2 : binomGcd (p ^ k) n ≠ 0 := binomGcd_ne_zero hd2 hn
  have hq_ne : binomGcd (p ^ k - 1) n / binomGcd (p ^ k) n ≠ 0 :=
    Nat.div_ne_zero_iff.mpr ⟨hne2, Nat.le_of_dvd (Nat.pos_of_ne_zero hne1) hdvd⟩
  have hrhs_ne : (if k ≤ n.factorization p then p else 1) ≠ 0 := by
    split_ifs
    · exact hp.ne_zero
    · exact one_ne_zero
  refine Nat.eq_of_factorization_eq hq_ne hrhs_ne fun q => ?_
  rw [Nat.factorization_div hdvd, Finsupp.tsub_apply]
  by_cases hq : q.Prime
  · have hn0 : n ≠ 0 := by omega
    have hf1 :
        (binomGcd (p ^ k - 1) n).factorization q =
          n.factorization q - min (n.factorization q) (Nat.log q (p ^ k - 1)) := by
      rw [binomGcd_eq_div_gcd hd1 hn,
        Nat.factorization_div (Nat.gcd_dvd_left n _), Finsupp.tsub_apply,
        Nat.factorization_gcd hn0 (lcmUpTo_pos _).ne', Finsupp.inf_apply,
        factorization_lcmUpTo _ hq]
    have hf2 :
        (binomGcd (p ^ k) n).factorization q =
          n.factorization q - min (n.factorization q) (Nat.log q (p ^ k)) := by
      rw [binomGcd_eq_div_gcd hd2 hn,
        Nat.factorization_div (Nat.gcd_dvd_left n _), Finsupp.tsub_apply,
        Nat.factorization_gcd hn0 (lcmUpTo_pos _).ne', Finsupp.inf_apply,
        factorization_lcmUpTo _ hq]
    rw [hf1, hf2]
    by_cases hqp : q = p
    · subst hqp
      have hlog1 : Nat.log q (q ^ k - 1) = k - 1 := nat_log_prime_pow_pred hq hk
      have hlog2 : Nat.log q (q ^ k) = k := Nat.log_pow hq.one_lt k
      rw [hlog1, hlog2]
      split_ifs with hle
      · rw [hq.factorization_self]
        omega
      · simp
        omega
    · rw [nat_log_prime_pow_pred_of_ne hp hq hqp hk]
      split_ifs
      · have hzero : p.factorization q = 0 :=
          Nat.factorization_eq_zero_of_not_dvd fun hd =>
            hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp hd)
        simp [hzero]
      · simp
  · simp [Nat.factorization_eq_zero_of_not_prime _ hq]

/-- Step jump equals `p` iff `k ≤ n.factorization p`. -/
theorem binomGcd_step_prime_pow_eq_iff {p k n : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (hn : 1 ≤ n) :
    binomGcd (p ^ k - 1) n / binomGcd (p ^ k) n = p ↔ k ≤ n.factorization p := by
  rw [binomGcd_step_prime_pow hp hk hn]
  have hp1 : p ≠ 1 := hp.ne_one
  split_ifs with h
  · simp [h]
  · simp [h, hp1.symm]

/-- Step jump equals `p` iff `p^k ∣ n`. -/
theorem binomGcd_step_prime_pow_eq_iff_dvd {p k n : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (hn : 1 ≤ n) :
    binomGcd (p ^ k - 1) n / binomGcd (p ^ k) n = p ↔ p ^ k ∣ n := by
  rw [binomGcd_step_prime_pow_eq_iff hp hk hn,
    hp.pow_dvd_iff_le_factorization (by omega)]

/-- Step jump equals `1` iff `n.factorization p < k`. -/
theorem binomGcd_step_prime_pow_eq_one_iff {p k n : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (hn : 1 ≤ n) :
    binomGcd (p ^ k - 1) n / binomGcd (p ^ k) n = 1 ↔ n.factorization p < k := by
  rw [binomGcd_step_prime_pow hp hk hn]
  have hp1 : p ≠ 1 := hp.ne_one
  split_ifs with h
  · exact ⟨fun h1 => absurd h1 hp1, fun hlt => by omega⟩
  · exact ⟨fun _ => by omega, fun _ => rfl⟩

/-- At the terminal degree `d = n` (`1 ≤ n`), `binomGcd n n = 1`. -/
theorem binomGcd_self {n : ℕ} (hn : 1 ≤ n) : binomGcd n n = 1 := by
  have hmem : n ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hn, le_rfl⟩
  have hdvd : binomGcd n n ∣ Nat.choose n n := Finset.gcd_dvd hmem
  rw [Nat.choose_self] at hdvd
  exact Nat.dvd_one.mp hdvd

/-- Just before the terminal degree (`d = n - 1`, `2 ≤ n`), `binomGcd (n - 1) n` equals
`n.minFac` if `n` is a prime power and `1` otherwise. -/
theorem binomGcd_pred_self {n : ℕ} (hn : 2 ≤ n) :
    binomGcd (n - 1) n = if IsPrimePow n then n.minFac else 1 := by
  split_ifs with hpp
  · rcases hpp with ⟨p, k, hp_irr, hk, rfl⟩
    have hp : p.Prime := Nat.prime_iff.mpr hp_irr
    have hstep := binomGcd_step_prime_pow hp hk (by omega : 1 ≤ p ^ k)
    rw [binomGcd_self (by omega : 1 ≤ p ^ k), Nat.div_one] at hstep
    have hfac : (p ^ k).factorization p = k := by
      simp [hp.factorization_self]
    have hle : k ≤ (p ^ k).factorization p := by omega
    simp only [hle, ↓reduceIte] at hstep
    rw [hstep]
    have hmf_prime : (p ^ k).minFac.Prime := Nat.minFac_prime (by omega)
    have hmf_dvd : (p ^ k).minFac ∣ p :=
      hmf_prime.dvd_of_dvd_pow (Nat.minFac_dvd (p ^ k))
    exact ((Nat.prime_dvd_prime_iff_eq hmf_prime hp).mp hmf_dvd).symm
  · rw [binomGcd_eq_div_gcd (by omega) (by omega)]
    have hdvd : n ∣ lcmUpTo (n - 1) := by
      refine (Nat.factorization_le_iff_dvd (by omega) (lcmUpTo_pos _).ne').mp fun p => ?_
      by_cases hp : p.Prime
      · by_cases hfp0 : n.factorization p = 0
        · simp [hfp0]
        · set k := n.factorization p
          have hk_pos : 0 < k := Nat.pos_of_ne_zero hfp0
          have hpk_dvd : p ^ k ∣ n :=
            (hp.pow_dvd_iff_le_factorization (by omega)).mpr le_rfl
          have hpk_le : p ^ k ≤ n := Nat.le_of_dvd (by omega) hpk_dvd
          have hpk_ne : p ^ k ≠ n := by
            intro heq
            exact hpp ⟨p, k, Nat.prime_iff.mp hp, hk_pos, heq⟩
          rw [factorization_lcmUpTo _ hp]
          exact Nat.le_log_of_pow_le hp.one_lt (by omega : p ^ k ≤ n - 1)
      · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
    rw [Nat.gcd_eq_left hdvd, Nat.div_self (by omega)]

/-- **Exact von Mangoldt Terminal-Jump Theorem (`∀ n ≥ 2`):**
`log (binomGcd (n - 1) n / binomGcd n n) = Λ(n)`. -/
theorem log_binomGcd_terminal_jump {n : ℕ} (hn : 2 ≤ n) :
    Real.log ((binomGcd (n - 1) n : ℝ) / (binomGcd n n : ℝ)) =
      ArithmeticFunction.vonMangoldt n := by
  rw [binomGcd_self (by omega), binomGcd_pred_self hn,
    ArithmeticFunction.vonMangoldt_apply, Nat.cast_one, div_one]
  split_ifs
  · rfl
  · simp

/-! ## Section 3: Three-Point Integer-Valued Polynomial Wronskian Image -/

/-- Three-point binomial Wronskian `c * binom(a, j) - a * binom(c, j)`. -/
def threePointBinomWronskian (a c j : ℕ) : ℤ :=
  (c : ℤ) * (Nat.choose a j : ℤ) - (a : ℤ) * (Nat.choose c j : ℤ)

/-- GCD of the three-point binomial Wronskians across degrees `2 ≤ j ≤ d`. -/
def threePointBinomWronskianGcd (a c d : ℕ) : ℕ :=
  (Finset.Icc 2 d).gcd (fun j => (threePointBinomWronskian a c j).natAbs)

/-- Cast identity `2 * binom(x, 2) = x * (x - 1)` in `ℤ` for all `x : ℕ`. -/
lemma two_mul_choose_two_int (x : ℕ) :
    2 * (Nat.choose x 2 : ℤ) = (x : ℤ) * ((x : ℤ) - 1) := by
  induction x with
  | zero => simp
  | succ x ih =>
      have hstep : Nat.choose (x + 1) 2 = Nat.choose x 2 + x := by
        simpa [Nat.choose_one_right, add_comm] using Nat.choose_succ_succ x 1
      rw [hstep]
      push_cast
      linear_combination ih

/-- At `j = 2` and `a + b = c`, `2 * threePointBinomWronskian a c 2 = - a * b * c`. -/
theorem threePointBinomWronskian_two {a b c : ℕ} (habc : a + b = c) :
    2 * threePointBinomWronskian a c 2 = -((a : ℤ) * (b : ℤ) * (c : ℤ)) := by
  subst habc
  unfold threePointBinomWronskian
  have ha2 := two_mul_choose_two_int a
  have hc2 := two_mul_choose_two_int (a + b)
  push_cast at hc2 ⊢
  linear_combination ((a : ℤ) + (b : ℤ)) * ha2 - (a : ℤ) * hc2

/-- Absolute-value form at `j = 2`: `2 * |W_2(a, c)| = a * b * c`. -/
lemma two_mul_natAbs_wronskian_two {a b c : ℕ} (habc : a + b = c) :
    2 * (threePointBinomWronskian a c 2).natAbs = a * b * c := by
  have habs := congrArg Int.natAbs (threePointBinomWronskian_two habc)
  simpa [Int.natAbs_mul, mul_assoc] using habs

/-- For `a + b = c` and `2 ≤ d`, `threePointBinomWronskianGcd a c d` divides `a * b * c`. -/
theorem threePointBinomWronskianGcd_dvd_abc {a b c d : ℕ} (habc : a + b = c)
    (hd : 2 ≤ d) :
    threePointBinomWronskianGcd a c d ∣ a * b * c := by
  have h2 : 2 ∈ Finset.Icc 2 d := Finset.mem_Icc.mpr ⟨le_rfl, hd⟩
  have hdvd2 :
      threePointBinomWronskianGcd a c d ∣ (threePointBinomWronskian a c 2).natAbs :=
    Finset.gcd_dvd h2
  refine dvd_trans hdvd2 ⟨2, ?_⟩
  rw [mul_comm _ 2, ← two_mul_natAbs_wronskian_two habc]

/-- For `0 < a`, `0 < b`, `a + b = c`, and `2 ≤ d`, `threePointBinomWronskianGcd a c d ≠ 0`. -/
theorem threePointBinomWronskianGcd_ne_zero {a b c d : ℕ} (ha : 0 < a) (hb : 0 < b)
    (habc : a + b = c) (hd : 2 ≤ d) :
    threePointBinomWronskianGcd a c d ≠ 0 := by
  intro h0
  have hdvd := threePointBinomWronskianGcd_dvd_abc habc hd
  rw [h0, zero_dvd_iff] at hdvd
  have hc : 0 < c := by omega
  have habc_pos : 0 < a * b * c := Nat.mul_pos (Nat.mul_pos ha hb) hc
  omega

/-- Vandermonde expansion of `threePointBinomWronskian a (a + b) j` for `2 ≤ j`. -/
theorem threePointBinomWronskian_vandermonde (a b : ℕ) {j : ℕ} (hj : 2 ≤ j) :
    threePointBinomWronskian a (a + b) j =
      ((b : ℤ) * (Nat.choose a j : ℤ) -
        (a : ℤ) * ∑ k ∈ Finset.range (j - 1),
          (Nat.choose a (k + 1) : ℤ) * (Nat.choose b (j - 1 - k) : ℤ)) -
        (a : ℤ) * (Nat.choose b j : ℤ) := by
  have hvan :
      Nat.choose (a + b) j =
        Nat.choose a j +
          (∑ k ∈ Finset.range (j - 1),
            Nat.choose a (k + 1) * Nat.choose b (j - 1 - k)) +
          Nat.choose b j := by
    rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun x y =>
      Nat.choose a x * Nat.choose b y]
    set m := j - 1
    have hjm : j = m + 1 := by omega
    rw [hjm, Finset.sum_range_succ', Finset.sum_range_succ]
    simp only [Nat.choose_zero_right, mul_one, Nat.sub_zero, Nat.sub_self, one_mul]
    have hcongr :
        (∑ k ∈ Finset.range m, Nat.choose a (k + 1) * Nat.choose b (m + 1 - (k + 1))) =
          ∑ k ∈ Finset.range m, Nat.choose a (k + 1) * Nat.choose b (m - k) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have hsub : m + 1 - (k + 1) = m - k := by omega
      rw [hsub]
    rw [hcongr]
    ring
  unfold threePointBinomWronskian
  rw [hvan]
  push_cast
  ring

/-- **Three-Point Integer-Valued Polynomial Wronskian Image (`Frobenius-gcd` §2):**
For any primitive positive triple `a + b = c` (`Nat.Coprime a b`, `0 < a`, `0 < b`) and `2 ≤ d`,
`gcd_{2 ≤ j ≤ d} |c binom(a, j) - a binom(c, j)| = a * b * c / gcd(a * b * c, lcm(1, ..., d))`. -/
theorem threePointBinomWronskianGcd_eq {a b c d : ℕ} (hab : Nat.Coprime a b)
    (ha : 0 < a) (hb : 0 < b) (habc : a + b = c) (hd : 2 ≤ d) :
    threePointBinomWronskianGcd a c d =
      a * b * c / Nat.gcd (a * b * c) (lcmUpTo d) := by
  have hc : 0 < c := by omega
  have hd1 : 1 ≤ d := by omega
  have hac : Nat.Coprime a c := by
    rw [← habc, Nat.coprime_self_add_right]
    exact hab
  have hbc : Nat.Coprime b c := by
    rw [← habc, add_comm, Nat.coprime_self_add_right]
    exact hab.symm
  set G := threePointBinomWronskianGcd a c d
  have hG0 : G ≠ 0 := threePointBinomWronskianGcd_ne_zero ha hb habc hd
  have habc0 : a * b * c ≠ 0 := (Nat.mul_pos (Nat.mul_pos ha hb) hc).ne'
  have hL0 : lcmUpTo d ≠ 0 := (lcmUpTo_pos d).ne'
  have hrhs0 : a * b * c / Nat.gcd (a * b * c) (lcmUpTo d) ≠ 0 :=
    Nat.div_ne_zero_iff.mpr ⟨Nat.gcd_ne_zero_left habc0,
      Nat.gcd_le_left (lcmUpTo d) (Nat.pos_of_ne_zero habc0)⟩
  have hda : binomGcd d a ∣ G := by
    refine Finset.dvd_gcd fun j hj => Int.natCast_dvd.mp ?_
    rcases Finset.mem_Icc.mp hj with ⟨hj2, hjd⟩
    have hja : binomGcd d a ∣ Nat.choose a j :=
      Finset.gcd_dvd (Finset.mem_Icc.mpr ⟨by omega, hjd⟩)
    have ha_dvd : binomGcd d a ∣ a := binomGcd_dvd_self hd1
    unfold threePointBinomWronskian
    exact dvd_sub (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hja) _)
      (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr ha_dvd) _)
  have hdc : binomGcd d c ∣ G := by
    refine Finset.dvd_gcd fun j hj => Int.natCast_dvd.mp ?_
    rcases Finset.mem_Icc.mp hj with ⟨hj2, hjd⟩
    have hjc : binomGcd d c ∣ Nat.choose c j :=
      Finset.gcd_dvd (Finset.mem_Icc.mpr ⟨by omega, hjd⟩)
    have hc_dvd : binomGcd d c ∣ c := binomGcd_dvd_self hd1
    unfold threePointBinomWronskian
    exact dvd_sub (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hc_dvd) _)
      (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hjc) _)
  have hdb : binomGcd d b ∣ G := by
    refine Finset.dvd_gcd fun j hj => Int.natCast_dvd.mp ?_
    rcases Finset.mem_Icc.mp hj with ⟨hj2, hjd⟩
    rw [← habc, threePointBinomWronskian_vandermonde a b hj2]
    have hb_dvd : (binomGcd d b : ℤ) ∣ (b : ℤ) :=
      Int.natCast_dvd_natCast.mpr (binomGcd_dvd_self hd1)
    have hjb_dvd : (binomGcd d b : ℤ) ∣ (Nat.choose b j : ℤ) :=
      Int.natCast_dvd_natCast.mpr
        (Finset.gcd_dvd (Finset.mem_Icc.mpr ⟨by omega, hjd⟩))
    have hsum_dvd :
        (binomGcd d b : ℤ) ∣
          ∑ k ∈ Finset.range (j - 1),
            (Nat.choose a (k + 1) : ℤ) * (Nat.choose b (j - 1 - k) : ℤ) := by
      refine Finset.dvd_sum fun k hk => dvd_mul_of_dvd_right ?_ _
      have hk_lt : k < j - 1 := Finset.mem_range.mp hk
      exact Int.natCast_dvd_natCast.mpr
        (Finset.gcd_dvd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
    exact dvd_sub (dvd_sub (dvd_mul_of_dvd_left hb_dvd _)
      (dvd_mul_of_dvd_right hsum_dvd _)) (dvd_mul_of_dvd_right hjb_dvd _)
  refine Nat.eq_of_factorization_eq hG0 hrhs0 fun p => ?_
  by_cases hp : p.Prime
  · have hrhs_fac :
        (a * b * c / Nat.gcd (a * b * c) (lcmUpTo d)).factorization p =
          (a * b * c).factorization p -
            min ((a * b * c).factorization p) (Nat.log p d) := by
      rw [Nat.factorization_div (Nat.gcd_dvd_left _ _), Finsupp.tsub_apply,
        Nat.factorization_gcd habc0 hL0, Finsupp.inf_apply,
        factorization_lcmUpTo d hp]
    have habc_fac :
        (a * b * c).factorization p =
          a.factorization p + b.factorization p + c.factorization p := by
      rw [Nat.factorization_mul (mul_ne_zero ha.ne' hb.ne') hc.ne',
        Nat.factorization_mul ha.ne' hb.ne', Finsupp.add_apply, Finsupp.add_apply]
    set k := min ((a * b * c).factorization p) (Nat.log p d)
    rw [hrhs_fac]
    by_cases hpa : p ∣ a
    · have hpb : b.factorization p = 0 :=
        Nat.factorization_eq_zero_of_not_dvd fun h =>
          hp.not_dvd_one (hab.gcd_eq_one ▸ Nat.dvd_gcd hpa h)
      have hpc_ndvd : ¬ p ∣ c := fun h =>
        hp.not_dvd_one (hac.gcd_eq_one ▸ Nat.dvd_gcd hpa h)
      have hpc : c.factorization p = 0 :=
        Nat.factorization_eq_zero_of_not_dvd hpc_ndvd
      have habc_eq_a : (a * b * c).factorization p = a.factorization p := by
        rw [habc_fac, hpb, hpc, add_zero, add_zero]
      have hka : k = min (a.factorization p) (Nat.log p d) := by
        simp [k, habc_eq_a]
      have hlow : a.factorization p - k ≤ G.factorization p := by
        have hle := (Nat.factorization_le_iff_dvd (binomGcd_ne_zero hd1 ha) hG0).mpr hda p
        rw [binomGcd_eq_div_gcd hd1 ha,
          Nat.factorization_div (Nat.gcd_dvd_left _ _), Finsupp.tsub_apply,
          Nat.factorization_gcd ha.ne' hL0, Finsupp.inf_apply,
          factorization_lcmUpTo d hp, ← hka] at hle
        exact hle
      have hhigh : G.factorization p ≤ a.factorization p - k := by
        by_cases hk0 : k = 0
        · have hdvd_abc := threePointBinomWronskianGcd_dvd_abc habc hd
          have hle := (Nat.factorization_le_iff_dvd hG0 habc0).mpr hdvd_abc p
          omega
        · have hk1 : 1 ≤ k := by omega
          have hk_a : k ≤ a.factorization p := by rw [hka]; exact min_le_left _ _
          have hk_d : k ≤ Nat.log p d := min_le_right _ _
          have hpk2 : 2 ≤ p ^ k := by
            calc 2 ≤ p := hp.two_le
              _ = p ^ 1 := (pow_one p).symm
              _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk1
          have hmem : p ^ k ∈ Finset.Icc 2 d :=
            Finset.mem_Icc.mpr ⟨hpk2, Nat.pow_le_of_le_log (by omega) hk_d⟩
          set m := a.factorization p - k
          by_contra hgt
          have hpm_G : p ^ (m + 1) ∣ G :=
            (hp.pow_dvd_iff_le_factorization hG0).mpr (by omega)
          have hpm_W : (p ^ (m + 1) : ℤ) ∣ threePointBinomWronskian a c (p ^ k) :=
            Int.natCast_dvd.mpr (dvd_trans hpm_G (Finset.gcd_dvd hmem))
          have hpm_a : p ^ (m + 1) ∣ a :=
            (hp.pow_dvd_iff_le_factorization ha.ne').mpr (by omega)
          have hpm_term2 :
              (p ^ (m + 1) : ℤ) ∣ (a : ℤ) * (Nat.choose c (p ^ k) : ℤ) :=
            dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hpm_a) _
          have hpm_term1 :
              (p ^ (m + 1) : ℤ) ∣ (c : ℤ) * (Nat.choose a (p ^ k) : ℤ) := by
            have hadd := dvd_add hpm_W hpm_term2
            unfold threePointBinomWronskian at hadd
            simpa using hadd
          have hpm_nat : p ^ (m + 1) ∣ c * Nat.choose a (p ^ k) := by
            exact_mod_cast hpm_term1
          have hcop : Nat.Coprime (p ^ (m + 1)) c :=
            (hp.coprime_iff_not_dvd.mpr hpc_ndvd).pow_left (m + 1)
          have hpm_choose : p ^ (m + 1) ∣ Nat.choose a (p ^ k) :=
            hcop.dvd_of_dvd_mul_left hpm_nat
          have hpk_le_a : p ^ k ≤ a :=
            Nat.le_of_dvd ha ((hp.pow_dvd_iff_le_factorization ha.ne').mpr hk_a)
          have hm1_le : m + 1 ≤ (Nat.choose a (p ^ k)).factorization p :=
            (hp.pow_dvd_iff_le_factorization (Nat.choose_pos hpk_le_a).ne').mp
              hpm_choose
          rw [factorization_choose_prime_pow hp hk1 ha hk_a] at hm1_le
          omega
      rw [habc_eq_a]
      exact le_antisymm hhigh hlow
    · by_cases hpc_dvd : p ∣ c
      · have hpa_fac : a.factorization p = 0 :=
          Nat.factorization_eq_zero_of_not_dvd hpa
        have hpb_fac : b.factorization p = 0 :=
          Nat.factorization_eq_zero_of_not_dvd fun h =>
            hp.not_dvd_one (hbc.gcd_eq_one ▸ Nat.dvd_gcd h hpc_dvd)
        have habc_eq_c : (a * b * c).factorization p = c.factorization p := by
          rw [habc_fac, hpa_fac, hpb_fac, zero_add, zero_add]
        have hkc : k = min (c.factorization p) (Nat.log p d) := by
          simp [k, habc_eq_c]
        have hlow : c.factorization p - k ≤ G.factorization p := by
          have hle := (Nat.factorization_le_iff_dvd (binomGcd_ne_zero hd1 hc) hG0).mpr hdc p
          rw [binomGcd_eq_div_gcd hd1 hc,
            Nat.factorization_div (Nat.gcd_dvd_left _ _), Finsupp.tsub_apply,
            Nat.factorization_gcd hc.ne' hL0, Finsupp.inf_apply,
            factorization_lcmUpTo d hp, ← hkc] at hle
          exact hle
        have hhigh : G.factorization p ≤ c.factorization p - k := by
          by_cases hk0 : k = 0
          · have hdvd_abc := threePointBinomWronskianGcd_dvd_abc habc hd
            have hle := (Nat.factorization_le_iff_dvd hG0 habc0).mpr hdvd_abc p
            omega
          · have hk1 : 1 ≤ k := by omega
            have hk_c : k ≤ c.factorization p := by rw [hkc]; exact min_le_left _ _
            have hk_d : k ≤ Nat.log p d := min_le_right _ _
            have hpk2 : 2 ≤ p ^ k := by
              calc 2 ≤ p := hp.two_le
                _ = p ^ 1 := (pow_one p).symm
                _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk1
            have hmem : p ^ k ∈ Finset.Icc 2 d :=
              Finset.mem_Icc.mpr ⟨hpk2, Nat.pow_le_of_le_log (by omega) hk_d⟩
            set m := c.factorization p - k
            by_contra hgt
            have hpm_G : p ^ (m + 1) ∣ G :=
              (hp.pow_dvd_iff_le_factorization hG0).mpr (by omega)
            have hpm_W : (p ^ (m + 1) : ℤ) ∣ threePointBinomWronskian a c (p ^ k) :=
              Int.natCast_dvd.mpr (dvd_trans hpm_G (Finset.gcd_dvd hmem))
            have hpm_c : p ^ (m + 1) ∣ c :=
              (hp.pow_dvd_iff_le_factorization hc.ne').mpr (by omega)
            have hpm_term1 :
                (p ^ (m + 1) : ℤ) ∣ (c : ℤ) * (Nat.choose a (p ^ k) : ℤ) :=
              dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hpm_c) _
            have hpm_term2 :
                (p ^ (m + 1) : ℤ) ∣ (a : ℤ) * (Nat.choose c (p ^ k) : ℤ) := by
              have hsub := dvd_sub hpm_term1 hpm_W
              unfold threePointBinomWronskian at hsub
              simpa using hsub
            have hpm_nat : p ^ (m + 1) ∣ a * Nat.choose c (p ^ k) := by
              exact_mod_cast hpm_term2
            have hcop : Nat.Coprime (p ^ (m + 1)) a :=
              (hp.coprime_iff_not_dvd.mpr hpa).pow_left (m + 1)
            have hpm_choose : p ^ (m + 1) ∣ Nat.choose c (p ^ k) :=
              hcop.dvd_of_dvd_mul_left hpm_nat
            have hpk_le_c : p ^ k ≤ c :=
              Nat.le_of_dvd hc ((hp.pow_dvd_iff_le_factorization hc.ne').mpr hk_c)
            have hm1_le : m + 1 ≤ (Nat.choose c (p ^ k)).factorization p :=
              (hp.pow_dvd_iff_le_factorization (Nat.choose_pos hpk_le_c).ne').mp
                hpm_choose
            rw [factorization_choose_prime_pow hp hk1 hc hk_c] at hm1_le
            omega
        rw [habc_eq_c]
        exact le_antisymm hhigh hlow
      · have hpa_fac : a.factorization p = 0 :=
          Nat.factorization_eq_zero_of_not_dvd hpa
        have hpc_fac : c.factorization p = 0 :=
          Nat.factorization_eq_zero_of_not_dvd hpc_dvd
        have habc_eq_b : (a * b * c).factorization p = b.factorization p := by
          rw [habc_fac, hpa_fac, hpc_fac, zero_add, add_zero]
        have hkb : k = min (b.factorization p) (Nat.log p d) := by
          simp [k, habc_eq_b]
        have hlow : b.factorization p - k ≤ G.factorization p := by
          have hle := (Nat.factorization_le_iff_dvd (binomGcd_ne_zero hd1 hb) hG0).mpr hdb p
          rw [binomGcd_eq_div_gcd hd1 hb,
            Nat.factorization_div (Nat.gcd_dvd_left _ _), Finsupp.tsub_apply,
            Nat.factorization_gcd hb.ne' hL0, Finsupp.inf_apply,
            factorization_lcmUpTo d hp, ← hkb] at hle
          exact hle
        have hhigh : G.factorization p ≤ b.factorization p - k := by
          by_cases hk0 : k = 0
          · have hdvd_abc := threePointBinomWronskianGcd_dvd_abc habc hd
            have hle := (Nat.factorization_le_iff_dvd hG0 habc0).mpr hdvd_abc p
            omega
          · have hk1 : 1 ≤ k := by omega
            have hk_b : k ≤ b.factorization p := by rw [hkb]; exact min_le_left _ _
            have hk_d : k ≤ Nat.log p d := min_le_right _ _
            have hpk2 : 2 ≤ p ^ k := by
              calc 2 ≤ p := hp.two_le
                _ = p ^ 1 := (pow_one p).symm
                _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk1
            have hmem : p ^ k ∈ Finset.Icc 2 d :=
              Finset.mem_Icc.mpr ⟨hpk2, Nat.pow_le_of_le_log (by omega) hk_d⟩
            set m := b.factorization p - k
            by_contra hgt
            have hpm_G : p ^ (m + 1) ∣ G :=
              (hp.pow_dvd_iff_le_factorization hG0).mpr (by omega)
            have hpm_W : (p ^ (m + 1) : ℤ) ∣ threePointBinomWronskian a c (p ^ k) :=
              Int.natCast_dvd.mpr (dvd_trans hpm_G (Finset.gcd_dvd hmem))
            rw [← habc, threePointBinomWronskian_vandermonde a b hpk2] at hpm_W
            have hpm_b : p ^ (m + 1) ∣ b :=
              (hp.pow_dvd_iff_le_factorization hb.ne').mpr (by omega)
            have hpm_bgcd : p ^ (m + 1) ∣ binomGcd (p ^ k - 1) b := by
              have hbgcd_ne := binomGcd_ne_zero (by omega : 1 ≤ p ^ k - 1) hb
              refine (hp.pow_dvd_iff_le_factorization hbgcd_ne).mpr ?_
              rw [binomGcd_eq_div_gcd (by omega) hb,
                Nat.factorization_div (Nat.gcd_dvd_left _ _), Finsupp.tsub_apply,
                Nat.factorization_gcd hb.ne' (lcmUpTo_pos _).ne', Finsupp.inf_apply,
                factorization_lcmUpTo _ hp, nat_log_prime_pow_pred hp hk1]
              omega
            have hpm_bracket :
                (p ^ (m + 1) : ℤ) ∣
                  (b : ℤ) * (Nat.choose a (p ^ k) : ℤ) -
                    (a : ℤ) * ∑ r ∈ Finset.range (p ^ k - 1),
                      (Nat.choose a (r + 1) : ℤ) *
                        (Nat.choose b (p ^ k - 1 - r) : ℤ) := by
              refine dvd_sub
                (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hpm_b) _)
                (dvd_mul_of_dvd_right (Finset.dvd_sum fun r hr => ?_) _)
              have hr_lt : r < p ^ k - 1 := Finset.mem_range.mp hr
              have hdvd_r : p ^ (m + 1) ∣ Nat.choose b (p ^ k - 1 - r) :=
                dvd_trans hpm_bgcd
                  (Finset.gcd_dvd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
              exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hdvd_r) _
            have hpm_last :
                (p ^ (m + 1) : ℤ) ∣ (a : ℤ) * (Nat.choose b (p ^ k) : ℤ) := by
              have hsub := dvd_sub hpm_bracket hpm_W
              simpa using hsub
            have hpm_nat : p ^ (m + 1) ∣ a * Nat.choose b (p ^ k) := by
              exact_mod_cast hpm_last
            have hcop : Nat.Coprime (p ^ (m + 1)) a :=
              (hp.coprime_iff_not_dvd.mpr hpa).pow_left (m + 1)
            have hpm_choose : p ^ (m + 1) ∣ Nat.choose b (p ^ k) :=
              hcop.dvd_of_dvd_mul_left hpm_nat
            have hpk_le_b : p ^ k ≤ b :=
              Nat.le_of_dvd hb ((hp.pow_dvd_iff_le_factorization hb.ne').mpr hk_b)
            have hm1_le : m + 1 ≤ (Nat.choose b (p ^ k)).factorization p :=
              (hp.pow_dvd_iff_le_factorization (Nat.choose_pos hpk_le_b).ne').mp
                hpm_choose
            rw [factorization_choose_prime_pow hp hk1 hb hk_b] at hm1_le
            omega
        rw [habc_eq_b]
        exact le_antisymm hhigh hlow
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-! ### Radical-Quotient Recovery Degree Characterizations -/

/-- Natural radical `rad(m) = ∏_{p ∣ m} p` of a natural number `m` (`rad(0) = 1`). -/
def naturalRadical (m : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors, p

/-- `naturalRadical m` is strictly positive for all `m : ℕ`. -/
theorem naturalRadical_pos (m : ℕ) : 0 < naturalRadical m :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

/-- Exact `p`-adic valuation of `naturalRadical m` for `m ≠ 0` and prime `p`. -/
theorem factorization_naturalRadical {m p : ℕ} (hm : m ≠ 0) (hp : p.Prime) :
    (naturalRadical m).factorization p = if p ∣ m then 1 else 0 := by
  unfold naturalRadical
  rw [Nat.factorization_prod fun q hq => (Nat.prime_of_mem_primeFactors hq).ne_zero]
  have hsum_apply :
      ∀ t : Finset ℕ, (∑ q ∈ t, q.factorization) p = ∑ q ∈ t, q.factorization p := by
    intro t
    classical
    induction t using Finset.induction_on with
    | empty => simp
    | insert q t hqt ih =>
        rw [Finset.sum_insert hqt, Finsupp.add_apply, ih, Finset.sum_insert hqt]
  rw [hsum_apply]
  split_ifs with hdvd
  · have hpm : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdvd, hm⟩
    rw [Finset.sum_eq_single p]
    · exact hp.factorization_self
    · intro q hq hqp
      have hq_prime := Nat.prime_of_mem_primeFactors hq
      exact Nat.factorization_eq_zero_of_not_dvd fun hd =>
        hqp ((Nat.prime_dvd_prime_iff_eq hp hq_prime).mp hd).symm
    · intro hnot
      exact absurd hpm hnot
  · refine Finset.sum_eq_zero fun q hq => ?_
    have hq_prime := Nat.prime_of_mem_primeFactors hq
    have hqp : q ≠ p := fun h => hdvd (h ▸ Nat.dvd_of_mem_primeFactors hq)
    exact Nat.factorization_eq_zero_of_not_dvd fun hd =>
      hqp ((Nat.prime_dvd_prime_iff_eq hp hq_prime).mp hd).symm

/-- `naturalRadical m` divides `m` for every `m : ℕ`. -/
theorem naturalRadical_dvd (m : ℕ) : naturalRadical m ∣ m := by
  by_cases hm : m = 0
  · rw [hm]; exact dvd_zero _
  · refine (Nat.factorization_le_iff_dvd (naturalRadical_pos m).ne' hm).mp fun p => ?_
    by_cases hp : p.Prime
    · rw [factorization_naturalRadical hm hp]
      split_ifs with hdvd
      · exact (hp.pow_dvd_iff_le_factorization hm).mp (by simpa using hdvd)
      · exact Nat.zero_le _
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- Bézout linear-combination witness for any `Finset.gcd` of integer absolute values. -/
lemma finset_gcd_natAbs_eq_sum (s : Finset ℕ) (f : ℕ → ℤ) :
    ∃ u : ℕ → ℤ,
      ∑ j ∈ s, u j * f j = ((s.gcd (fun j => (f j).natAbs) : ℕ) : ℤ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      exact ⟨fun _ => 0, by simp⟩
  | @insert a s ha ih =>
      rcases ih with ⟨u, hu⟩
      set gs : ℕ := s.gcd (fun j => (f j).natAbs)
      have hsign_ex : ∃ ε : ℤ, ε * f a = ((f a).natAbs : ℤ) := by
        rcases le_total 0 (f a) with hfa | hfa
        · exact ⟨1, by simp [Int.natAbs_of_nonneg hfa]⟩
        · exact ⟨-1, by
            rw [Int.ofNat_natAbs_of_nonpos hfa]
            ring⟩
      rcases hsign_ex with ⟨ε, hε⟩
      have hbez :
          ((Nat.gcd (f a).natAbs gs : ℕ) : ℤ) =
            (ε * Int.gcdA ((f a).natAbs : ℤ) (gs : ℤ)) * f a +
              Int.gcdB ((f a).natAbs : ℤ) (gs : ℤ) * (gs : ℤ) := by
        have hab := Int.gcd_eq_gcd_ab ((f a).natAbs : ℤ) (gs : ℤ)
        have hgcd_eq :
            (Int.gcd ((f a).natAbs : ℤ) (gs : ℤ) : ℤ) =
              ((Nat.gcd (f a).natAbs gs : ℕ) : ℤ) := by
          simp only [Int.gcd, Int.natAbs_natCast]
        calc ((Nat.gcd (f a).natAbs gs : ℕ) : ℤ)
            = (Int.gcd ((f a).natAbs : ℤ) (gs : ℤ) : ℤ) := hgcd_eq.symm
          _ = ((f a).natAbs : ℤ) * Int.gcdA ((f a).natAbs : ℤ) (gs : ℤ) +
                (gs : ℤ) * Int.gcdB ((f a).natAbs : ℤ) (gs : ℤ) := hab
          _ = (ε * f a) * Int.gcdA ((f a).natAbs : ℤ) (gs : ℤ) +
                (gs : ℤ) * Int.gcdB ((f a).natAbs : ℤ) (gs : ℤ) := by rw [hε]
          _ = (ε * Int.gcdA ((f a).natAbs : ℤ) (gs : ℤ)) * f a +
                Int.gcdB ((f a).natAbs : ℤ) (gs : ℤ) * (gs : ℤ) := by ring
      refine ⟨fun j =>
        if j = a then ε * Int.gcdA ((f a).natAbs : ℤ) (gs : ℤ)
        else Int.gcdB ((f a).natAbs : ℤ) (gs : ℤ) * u j, ?_⟩
      rw [Finset.sum_insert ha]
      simp only [↓reduceIte]
      have hsum_s :
          ∑ j ∈ s,
              (if j = a then ε * Int.gcdA ((f a).natAbs : ℤ) (gs : ℤ)
               else Int.gcdB ((f a).natAbs : ℤ) (gs : ℤ) * u j) * f j =
            Int.gcdB ((f a).natAbs : ℤ) (gs : ℤ) * (gs : ℤ) := by
        rw [← hu, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hja : j ≠ a := fun h => ha (h ▸ hj)
        simp only [hja, ↓reduceIte, mul_assoc]
      rw [hsum_s, Finset.gcd_insert]
      exact hbez.symm

/-- **Minimum Degree Divisibility Criterion for `abc / rad(abc)`:**
`threePointBinomWronskianGcd a c d ∣ abc / rad(abc)` iff every prime `p ∣ abc` satisfies
`p ≤ d` (so the minimum degree `d ≥ 2` is the largest prime factor of `abc`). -/
theorem threePointBinomWronskianGcd_dvd_abc_div_rad_iff {a b c d : ℕ}
    (hab : Nat.Coprime a b) (ha : 0 < a) (hb : 0 < b) (habc : a + b = c)
    (hd : 2 ≤ d) :
    threePointBinomWronskianGcd a c d ∣
        a * b * c / naturalRadical (a * b * c) ↔
      ∀ p ∈ (a * b * c).primeFactors, p ≤ d := by
  have hc : 0 < c := by omega
  have hG0 : threePointBinomWronskianGcd a c d ≠ 0 :=
    threePointBinomWronskianGcd_ne_zero ha hb habc hd
  rw [threePointBinomWronskianGcd_eq hab ha hb habc hd] at hG0 ⊢
  set M := a * b * c
  have hM0 : M ≠ 0 := (Nat.mul_pos (Nat.mul_pos ha hb) hc).ne'
  have hL0 : lcmUpTo d ≠ 0 := (lcmUpTo_pos d).ne'
  have hMrad0 : M / naturalRadical M ≠ 0 :=
    Nat.div_ne_zero_iff.mpr ⟨(naturalRadical_pos M).ne',
      Nat.le_of_dvd (Nat.pos_of_ne_zero hM0) (naturalRadical_dvd M)⟩
  rw [← Nat.factorization_le_iff_dvd hG0 hMrad0]
  constructor
  · intro hle p hpm
    rcases Nat.mem_primeFactors.mp hpm with ⟨hp, hdvd, _⟩
    have hp_pos : 1 ≤ M.factorization p :=
      (hp.pow_dvd_iff_le_factorization hM0).mp (by simpa using hdvd)
    have hfp := hle p
    rw [Nat.factorization_div (Nat.gcd_dvd_left _ _), Finsupp.tsub_apply,
      Nat.factorization_gcd hM0 hL0, Finsupp.inf_apply,
      factorization_lcmUpTo d hp,
      Nat.factorization_div (naturalRadical_dvd M), Finsupp.tsub_apply,
      factorization_naturalRadical hM0 hp] at hfp
    simp only [hdvd, ↓reduceIte] at hfp
    have hlog1 : 1 ≤ Nat.log p d := by omega
    simpa using Nat.pow_le_of_le_log (by omega : d ≠ 0) hlog1
  · intro hall p
    by_cases hp : p.Prime
    · rw [Nat.factorization_div (Nat.gcd_dvd_left _ _), Finsupp.tsub_apply,
        Nat.factorization_gcd hM0 hL0, Finsupp.inf_apply,
        factorization_lcmUpTo d hp,
        Nat.factorization_div (naturalRadical_dvd M), Finsupp.tsub_apply,
        factorization_naturalRadical hM0 hp]
      split_ifs with hdvd
      · have hpd : p ≤ d := hall p (Nat.mem_primeFactors.mpr ⟨hp, hdvd, hM0⟩)
        have hlog1 : 1 ≤ Nat.log p d :=
          Nat.le_log_of_pow_le hp.one_lt (by simpa using hpd)
        omega
      · have hfp0 : M.factorization p = 0 :=
          Nat.factorization_eq_zero_of_not_dvd hdvd
        omega
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- **Bézout Wronskian-Image Recovery of `abc / rad(abc)`:**
A degree-`≤ d` integer linear combination of `{c binom(a, j) - a binom(c, j) : 2 ≤ j ≤ d}`
equals `abc / rad(abc)` iff every prime factor `p` of `abc` satisfies `p ≤ d`. -/
theorem exists_intValued_wronskian_eq_abc_div_rad_iff {a b c d : ℕ}
    (hab : Nat.Coprime a b) (ha : 0 < a) (hb : 0 < b) (habc : a + b = c)
    (hd : 2 ≤ d) :
    (∃ u : ℕ → ℤ,
      ∑ j ∈ Finset.Icc 2 d, u j * threePointBinomWronskian a c j =
        ((a * b * c / naturalRadical (a * b * c) : ℕ) : ℤ)) ↔
      ∀ p ∈ (a * b * c).primeFactors, p ≤ d := by
  rw [← threePointBinomWronskianGcd_dvd_abc_div_rad_iff hab ha hb habc hd]
  constructor
  · rintro ⟨u, hu⟩
    have hdvd_int :
        (threePointBinomWronskianGcd a c d : ℤ) ∣
          ((a * b * c / naturalRadical (a * b * c) : ℕ) : ℤ) := by
      rw [← hu]
      refine Finset.dvd_sum fun j hj => dvd_mul_of_dvd_right ?_ _
      exact Int.natCast_dvd.mpr (Finset.gcd_dvd hj)
    exact Int.natCast_dvd_natCast.mp hdvd_int
  · rintro ⟨q, hq⟩
    rcases finset_gcd_natAbs_eq_sum (Finset.Icc 2 d)
        (threePointBinomWronskian a c) with ⟨u₀, hu₀⟩
    refine ⟨fun j => (q : ℤ) * u₀ j, ?_⟩
    have hsum :
        (∑ j ∈ Finset.Icc 2 d,
            ((q : ℤ) * u₀ j) * threePointBinomWronskian a c j) =
          (q : ℤ) * ∑ j ∈ Finset.Icc 2 d, u₀ j * threePointBinomWronskian a c j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
    have hhu₀ :
        ∑ j ∈ Finset.Icc 2 d, u₀ j * threePointBinomWronskian a c j =
          (threePointBinomWronskianGcd a c d : ℤ) := hu₀
    rw [hsum, hhu₀, hq]
    push_cast
    ring

/-- **Exact Generator Equality Characterization (`G(d) = abc / rad(abc)`):**
`threePointBinomWronskianGcd a c d = abc / rad(abc)` iff `p ≤ d` for every prime `p ∣ abc`
and `d < p^2` for every squared prime factor `p^2 ∣ abc`. -/
theorem threePointBinomWronskianGcd_eq_abc_div_rad_iff {a b c d : ℕ}
    (hab : Nat.Coprime a b) (ha : 0 < a) (hb : 0 < b) (habc : a + b = c)
    (hd : 2 ≤ d) :
    threePointBinomWronskianGcd a c d =
        a * b * c / naturalRadical (a * b * c) ↔
      (∀ p ∈ (a * b * c).primeFactors, p ≤ d) ∧
        (∀ p ∈ (a * b * c).primeFactors,
          2 ≤ (a * b * c).factorization p → d < p ^ 2) := by
  have hc : 0 < c := by omega
  have hG0 : threePointBinomWronskianGcd a c d ≠ 0 :=
    threePointBinomWronskianGcd_ne_zero ha hb habc hd
  have hiff_dvd := threePointBinomWronskianGcd_dvd_abc_div_rad_iff hab ha hb habc hd
  rw [threePointBinomWronskianGcd_eq hab ha hb habc hd] at hG0 hiff_dvd ⊢
  set M := a * b * c
  have hM0 : M ≠ 0 := (Nat.mul_pos (Nat.mul_pos ha hb) hc).ne'
  have hL0 : lcmUpTo d ≠ 0 := (lcmUpTo_pos d).ne'
  have hMrad0 : M / naturalRadical M ≠ 0 :=
    Nat.div_ne_zero_iff.mpr ⟨(naturalRadical_pos M).ne',
      Nat.le_of_dvd (Nat.pos_of_ne_zero hM0) (naturalRadical_dvd M)⟩
  constructor
  · intro heq
    refine ⟨hiff_dvd.mp (by rw [heq]), fun p hpm h2 => ?_⟩
    rcases Nat.mem_primeFactors.mp hpm with ⟨hp, hdvd, _⟩
    have hfeq := congrArg (fun x => x.factorization p) heq
    rw [Nat.factorization_div (Nat.gcd_dvd_left _ _), Finsupp.tsub_apply,
      Nat.factorization_gcd hM0 hL0, Finsupp.inf_apply,
      factorization_lcmUpTo d hp,
      Nat.factorization_div (naturalRadical_dvd M), Finsupp.tsub_apply,
      factorization_naturalRadical hM0 hp] at hfeq
    simp only [hdvd, ↓reduceIte] at hfeq
    by_contra hge
    have hlog2 : 2 ≤ Nat.log p d :=
      Nat.le_log_of_pow_le hp.one_lt (by omega : p ^ 2 ≤ d)
    omega
  · rintro ⟨hall1, hall2⟩
    refine Nat.eq_of_factorization_eq hG0 hMrad0 fun p => ?_
    by_cases hp : p.Prime
    · rw [Nat.factorization_div (Nat.gcd_dvd_left _ _), Finsupp.tsub_apply,
        Nat.factorization_gcd hM0 hL0, Finsupp.inf_apply,
        factorization_lcmUpTo d hp,
        Nat.factorization_div (naturalRadical_dvd M), Finsupp.tsub_apply,
        factorization_naturalRadical hM0 hp]
      split_ifs with hdvd
      · have hpm : p ∈ M.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdvd, hM0⟩
        have hpd : p ≤ d := hall1 p hpm
        have hlog1 : 1 ≤ Nat.log p d :=
          Nat.le_log_of_pow_le hp.one_lt (by simpa using hpd)
        by_cases hfp2 : 2 ≤ M.factorization p
        · have hd_lt : d < p ^ 2 := hall2 p hpm hfp2
          have hlog_lt : ¬ 2 ≤ Nat.log p d := fun h2 =>
            not_le_of_gt hd_lt (Nat.pow_le_of_le_log (by omega) h2)
          omega
        · have hfp1 : 1 ≤ M.factorization p :=
            (hp.pow_dvd_iff_le_factorization hM0).mp (by simpa using hdvd)
          omega
      · have hfp0 : M.factorization p = 0 :=
          Nat.factorization_eq_zero_of_not_dvd hdvd
        omega
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- **Full Unit Wronskian Collapse (`G(d) = 1`):**
`threePointBinomWronskianGcd a c d = 1` iff `p ^ v_p(abc) ≤ d` for every prime `p ∣ abc`. -/
theorem threePointBinomWronskianGcd_eq_one_iff {a b c d : ℕ}
    (hab : Nat.Coprime a b) (ha : 0 < a) (hb : 0 < b) (habc : a + b = c)
    (hd : 2 ≤ d) :
    threePointBinomWronskianGcd a c d = 1 ↔
      ∀ p ∈ (a * b * c).primeFactors,
        p ^ ((a * b * c).factorization p) ≤ d := by
  have hc : 0 < c := by omega
  have hG0 : threePointBinomWronskianGcd a c d ≠ 0 :=
    threePointBinomWronskianGcd_ne_zero ha hb habc hd
  rw [threePointBinomWronskianGcd_eq hab ha hb habc hd] at hG0 ⊢
  set M := a * b * c
  have hM0 : M ≠ 0 := (Nat.mul_pos (Nat.mul_pos ha hb) hc).ne'
  have hL0 : lcmUpTo d ≠ 0 := (lcmUpTo_pos d).ne'
  constructor
  · intro heq p hpm
    rcases Nat.mem_primeFactors.mp hpm with ⟨hp, _, _⟩
    have hfeq := congrArg (fun x => x.factorization p) heq
    rw [Nat.factorization_div (Nat.gcd_dvd_left _ _), Finsupp.tsub_apply,
      Nat.factorization_gcd hM0 hL0, Finsupp.inf_apply,
      factorization_lcmUpTo d hp, Nat.factorization_one,
      Finsupp.zero_apply] at hfeq
    have hle_log : M.factorization p ≤ Nat.log p d := by omega
    exact Nat.pow_le_of_le_log (by omega) hle_log
  · intro hall
    refine Nat.eq_of_factorization_eq hG0 one_ne_zero fun p => ?_
    rw [Nat.factorization_one, Finsupp.zero_apply]
    by_cases hp : p.Prime
    · rw [Nat.factorization_div (Nat.gcd_dvd_left _ _), Finsupp.tsub_apply,
        Nat.factorization_gcd hM0 hL0, Finsupp.inf_apply,
        factorization_lcmUpTo d hp]
      by_cases hdvd : p ∣ M
      · have hpm : p ∈ M.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdvd, hM0⟩
        have hle_log : M.factorization p ≤ Nat.log p d :=
          Nat.le_log_of_pow_le hp.one_lt (hall p hpm)
        omega
      · have hfp0 : M.factorization p = 0 :=
          Nat.factorization_eq_zero_of_not_dvd hdvd
        omega
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-! ## Section 4: Function-Field Lift Admissible Tangent Multiplier & Extremal Family -/

/-- Tangent Wronskian `W_0 = c * u - a * v` for a triple `(a, b, c)` and direction `(u, v)`. -/
def tangentWronskian (a c : ℕ) (u v : ℤ) : ℤ :=
  (c : ℤ) * u - (a : ℤ) * v

/-- Minimum Frobenius-admissible tangent multiplier
`liftMultiplier a b c u v = (abc / rad(abc)) / gcd(abc / rad(abc), |c u - a v|)`. -/
def liftMultiplier (a b c : ℕ) (u v : ℤ) : ℕ :=
  let M := a * b * c / naturalRadical (a * b * c)
  M / Nat.gcd M (tangentWronskian a c u v).natAbs

/-- For positive `a, b, c`, `liftMultiplier a b c u v` is strictly positive. -/
theorem liftMultiplier_pos {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (u v : ℤ) :
    0 < liftMultiplier a b c u v := by
  dsimp only [liftMultiplier]
  set P := a * b * c
  have hP_pos : 0 < P := Nat.mul_pos (Nat.mul_pos ha hb) hc
  have hM_pos : 0 < P / naturalRadical P :=
    Nat.div_pos (Nat.le_of_dvd hP_pos (naturalRadical_dvd P)) (naturalRadical_pos P)
  exact Nat.div_pos
    (Nat.gcd_le_left (tangentWronskian a c u v).natAbs hM_pos)
    (Nat.pos_of_ne_zero (Nat.gcd_ne_zero_left hM_pos.ne'))

/-- `(abc / rad(abc) : ℤ)` divides `(liftMultiplier a b c u v : ℤ) * (c u - a v)`. -/
theorem abc_div_rad_dvd_liftMultiplier_mul_wronskian (a b c : ℕ) (u v : ℤ) :
    ((a * b * c / naturalRadical (a * b * c) : ℕ) : ℤ) ∣
      (liftMultiplier a b c u v : ℤ) * tangentWronskian a c u v := by
  dsimp only [liftMultiplier]
  set M := a * b * c / naturalRadical (a * b * c)
  set W := (tangentWronskian a c u v).natAbs
  set g := Nat.gcd M W
  rw [Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_natCast]
  rcases Nat.gcd_dvd_right M W with ⟨q, hq⟩
  refine ⟨q, ?_⟩
  calc (M / g) * W
      = (M / g) * (g * q) := by rw [hq]
    _ = ((M / g) * g) * q := by ring
    _ = M * q := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_left M W)]

/-- For positive `a, b, c`, `liftMultiplier a b c u v` divides every `K : ℕ`
satisfying `(abc / rad(abc) : ℤ) ∣ K * W_0`. -/
theorem liftMultiplier_dvd_of_abc_div_rad_dvd {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) {u v : ℤ} {K : ℕ}
    (h : ((a * b * c / naturalRadical (a * b * c) : ℕ) : ℤ) ∣
      (K : ℤ) * tangentWronskian a c u v) :
    liftMultiplier a b c u v ∣ K := by
  dsimp only [liftMultiplier]
  set P := a * b * c
  set M := P / naturalRadical P
  set W := (tangentWronskian a c u v).natAbs
  set g := Nat.gcd M W
  have hP_pos : 0 < P := Nat.mul_pos (Nat.mul_pos ha hb) hc
  have hM_pos : 0 < M :=
    Nat.div_pos (Nat.le_of_dvd hP_pos (naturalRadical_dvd P)) (naturalRadical_pos P)
  have hg_pos : 0 < g := Nat.pos_of_ne_zero (Nat.gcd_ne_zero_left hM_pos.ne')
  have hdvd_nat : M ∣ K * W := by
    have hn := Int.natCast_dvd.mp h
    rwa [Int.natAbs_mul, Int.natAbs_natCast] at hn
  rcases hdvd_nat with ⟨q, hq⟩
  have hcop : Nat.Coprime (M / g) (W / g) :=
    Nat.coprime_div_gcd_div_gcd hg_pos
  have hmul_eq : (M / g) * q = K * (W / g) := by
    apply Nat.eq_of_mul_eq_mul_right hg_pos
    calc (M / g) * q * g
        = ((M / g) * g) * q := by ring
      _ = M * q := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_left M W)]
      _ = K * W := hq.symm
      _ = K * ((W / g) * g) := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_right M W)]
      _ = K * (W / g) * g := by ring
  exact hcop.dvd_of_dvd_mul_right ⟨q, hmul_eq.symm⟩

/-- **Minimality of `liftMultiplier` (`Frobenius-gcd` §4):**
`liftMultiplier a b c u v` is the least positive `K : ℕ` satisfying
`(abc / rad(abc) : ℤ) ∣ K * (c u - a v)`. -/
theorem isLeast_liftMultiplier {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (u v : ℤ) :
    IsLeast
      {K : ℕ | 0 < K ∧
        ((a * b * c / naturalRadical (a * b * c) : ℕ) : ℤ) ∣
          (K : ℤ) * tangentWronskian a c u v}
      (liftMultiplier a b c u v) := by
  refine ⟨⟨liftMultiplier_pos ha hb hc u v,
      abc_div_rad_dvd_liftMultiplier_mul_wronskian a b c u v⟩, ?_⟩
  rintro K ⟨hK_pos, hK_dvd⟩
  exact Nat.le_of_dvd hK_pos (liftMultiplier_dvd_of_abc_div_rad_dvd ha hb hc hK_dvd)

/-- **Universal Archimedean–Radical Bridge (`Frobenius-gcd` §4):**
For any positive `(a, b, c)` and nondegenerate integral direction `W_0 = c u - a v ≠ 0`,
`c / rad(abc) ≤ (liftMultiplier a b c u v * |W_0|) / (a * b)`. -/
theorem archimedean_radical_bridge {a b c : ℕ} {u v : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hW : tangentWronskian a c u v ≠ 0) :
    (c : ℝ) / (naturalRadical (a * b * c) : ℝ) ≤
      ((liftMultiplier a b c u v : ℝ) *
        ((tangentWronskian a c u v).natAbs : ℝ)) /
        ((a * b : ℕ) : ℝ) := by
  set R := naturalRadical (a * b * c)
  set K := liftMultiplier a b c u v
  set W := (tangentWronskian a c u v).natAbs
  have hR_pos : 0 < R := naturalRadical_pos (a * b * c)
  have hK_pos : 0 < K := liftMultiplier_pos ha hb hc u v
  have hW_pos : 0 < W := Int.natAbs_pos.mpr hW
  have hdvd_int := abc_div_rad_dvd_liftMultiplier_mul_wronskian a b c u v
  have hdvd_nat : a * b * c / R ∣ K * W := by
    have hn := Int.natCast_dvd.mp hdvd_int
    rwa [Int.natAbs_mul, Int.natAbs_natCast] at hn
  have hle_div : a * b * c / R ≤ K * W :=
    Nat.le_of_dvd (Nat.mul_pos hK_pos hW_pos) hdvd_nat
  have hle_mul : a * b * c ≤ K * W * R := by
    calc a * b * c
        = (a * b * c / R) * R := (Nat.div_mul_cancel (naturalRadical_dvd _)).symm
      _ ≤ (K * W) * R := Nat.mul_le_mul_right R hle_div
  have hle_real : ((a * b * c : ℕ) : ℝ) ≤ ((K * W * R : ℕ) : ℝ) :=
    Nat.cast_le.mpr hle_mul
  have hR_real : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR_pos
  have hab_real : (0 : ℝ) < ((a * b : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos ha hb)
  rw [div_le_div_iff₀ hR_real hab_real]
  push_cast at hle_real ⊢
  linarith

/-! ### Extremal Polynomial Family `(n - 1)^2 + 4 n = (n + 1)^2` (`n = 2 m`, `m ≥ 1`) -/

/-- Algebraic identity `(n - 1)^2 + 4 * n = (n + 1)^2` in `ℕ` for `1 ≤ n`. -/
theorem extremal_triple_add {n : ℕ} (hn : 1 ≤ n) :
    (n - 1) ^ 2 + 4 * n = (n + 1) ^ 2 := by
  zify [hn]
  ring

/-- For every `1 ≤ m`, `(2 m - 1)^2` and `8 m` are coprime. -/
theorem extremal_even_coprime_a_b {m : ℕ} (hm : 1 ≤ m) :
    Nat.Coprime ((2 * m - 1) ^ 2) (8 * m) := by
  refine Nat.Coprime.pow_left 2 (Nat.Coprime.mul_right ?_ ?_)
  · change Nat.Coprime (2 * m - 1) (2 ^ 3)
    refine Nat.Coprime.pow_right 3 ?_
    exact Nat.coprime_two_right.mpr ⟨m - 1, by omega⟩
  · rw [Nat.coprime_iff_gcd_eq_one]
    apply Nat.eq_one_of_dvd_one
    have hd1 : Nat.gcd (2 * m - 1) m ∣ 2 * m :=
      dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) 2
    have hd2 : Nat.gcd (2 * m - 1) m ∣ 2 * m - 1 := Nat.gcd_dvd_left _ _
    have hdsub := Nat.dvd_sub hd1 hd2
    have hsub : 2 * m - (2 * m - 1) = 1 := by omega
    rwa [hsub] at hdsub

/-- For every `1 ≤ m`, `(2 m - 1)^2` and `(2 m + 1)^2` are coprime. -/
theorem extremal_even_coprime_a_c {m : ℕ} (hm : 1 ≤ m) :
    Nat.Coprime ((2 * m - 1) ^ 2) ((2 * m + 1) ^ 2) := by
  refine Nat.Coprime.pow 2 2 ?_
  rw [Nat.coprime_iff_gcd_eq_one]
  set g := Nat.gcd (2 * m - 1) (2 * m + 1)
  have hg_dvd2 : g ∣ 2 := by
    have hsub := Nat.dvd_sub (Nat.gcd_dvd_right (2 * m - 1) (2 * m + 1))
      (Nat.gcd_dvd_left (2 * m - 1) (2 * m + 1))
    have heq : (2 * m + 1) - (2 * m - 1) = 2 := by omega
    rwa [heq] at hsub
  have hg_le2 : g ≤ 2 := Nat.le_of_dvd (by omega) hg_dvd2
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hg_ne2 : g ≠ 2 := by
    intro h2
    have hdvd : g ∣ 2 * m - 1 := Nat.gcd_dvd_left (2 * m - 1) (2 * m + 1)
    rw [h2] at hdvd
    rcases hdvd with ⟨q, hq⟩
    omega
  omega

/-- For every `1 ≤ m`, `8 m` and `(2 m + 1)^2` are coprime. -/
theorem extremal_even_coprime_b_c {m : ℕ} (_hm : 1 ≤ m) :
    Nat.Coprime (8 * m) ((2 * m + 1) ^ 2) := by
  refine Nat.Coprime.pow_right 2 (Nat.Coprime.mul_left ?_ ?_)
  · change Nat.Coprime (2 ^ 3) (2 * m + 1)
    exact (Nat.Coprime.pow_left 3 (Nat.coprime_two_left.mpr ⟨m, rfl⟩))
  · rw [Nat.coprime_iff_gcd_eq_one]
    apply Nat.eq_one_of_dvd_one
    have hd1 : Nat.gcd m (2 * m + 1) ∣ 2 * m + 1 := Nat.gcd_dvd_right _ _
    have hd2 : Nat.gcd m (2 * m + 1) ∣ 2 * m :=
      dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) 2
    have hdsub := Nat.dvd_sub hd1 hd2
    rw [Nat.add_sub_cancel_left] at hdsub
    exact hdsub

/-- Exact Wronskian of `(n - 1)^2 + 4 n = (n + 1)^2` along derivative direction
`(u, v) = (2(n - 1), 2(n + 1))`: `c u - a v = 4 (n^2 - 1)`. -/
theorem extremal_wronskian_eq {n : ℕ} (hn : 1 ≤ n) :
    tangentWronskian ((n - 1) ^ 2) ((n + 1) ^ 2)
        (2 * ((n : ℤ) - 1)) (2 * ((n : ℤ) + 1)) =
      4 * ((n : ℤ) ^ 2 - 1) := by
  unfold tangentWronskian
  have hcast : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := Nat.cast_sub hn
  push_cast [hcast]
  ring

/-- For `n = 2 m` (`1 ≤ m`), `4 ((2 m)^2 - 1)` divides `abc / rad(abc)` exactly. -/
theorem extremal_even_wronskian_dvd_abc_div_rad {m : ℕ} (hm : 1 ≤ m) :
    4 * ((2 * m) ^ 2 - 1) ∣
      ((2 * m - 1) ^ 2 * (8 * m) * (2 * m + 1) ^ 2) /
        naturalRadical ((2 * m - 1) ^ 2 * (8 * m) * (2 * m + 1) ^ 2) := by
  set M := (2 * m - 1) ^ 2 * (8 * m) * (2 * m + 1) ^ 2
  set W := 4 * ((2 * m) ^ 2 - 1)
  have hM_pos : 0 < M := by
    refine Nat.mul_pos (Nat.mul_pos ?_ (by omega)) (by positivity)
    exact Nat.pow_pos (by omega)
  have hW_ne : W ≠ 0 := by
    have h4m : 4 ≤ (2 * m) ^ 2 := by nlinarith
    omega
  have hMrad_ne : M / naturalRadical M ≠ 0 :=
    Nat.div_ne_zero_iff.mpr ⟨(naturalRadical_pos M).ne',
      Nat.le_of_dvd hM_pos (naturalRadical_dvd M)⟩
  have hsq : ((2 * m) ^ 2 - 1) ^ 2 ∣ M := by
    refine ⟨8 * m, ?_⟩
    have hprod : (2 * m - 1) * (2 * m + 1) = (2 * m) ^ 2 - 1 := by
      zify [show 1 ≤ 2 * m by omega, show 1 ≤ (2 * m) ^ 2 by nlinarith]
      ring
    calc M = (2 * m - 1) ^ 2 * (8 * m) * (2 * m + 1) ^ 2 := rfl
      _ = ((2 * m - 1) * (2 * m + 1)) ^ 2 * (8 * m) := by ring
      _ = ((2 * m) ^ 2 - 1) ^ 2 * (8 * m) := by rw [hprod]
  refine (Nat.factorization_le_iff_dvd hW_ne hMrad_ne).mp fun p => ?_
  by_cases hp : p.Prime
  · rw [Nat.factorization_div (naturalRadical_dvd M), Finsupp.tsub_apply,
      factorization_naturalRadical hM_pos.ne' hp]
    have hsub_ne : (2 * m) ^ 2 - 1 ≠ 0 := by
      have h4m : 4 ≤ (2 * m) ^ 2 := by nlinarith
      omega
    rw [show W = 2 ^ 2 * ((2 * m) ^ 2 - 1) by rfl,
      Nat.factorization_mul (by omega) hsub_ne, Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    by_cases hp2 : p = 2
    · subst hp2
      rw [Nat.prime_two.factorization_self, mul_one]
      have hodd : ¬ 2 ∣ (2 * m) ^ 2 - 1 := by
        rintro ⟨q, hq⟩
        have hsq4 : (2 * m) ^ 2 = 4 * m ^ 2 := by ring
        omega
      rw [Nat.factorization_eq_zero_of_not_dvd hodd, add_zero]
      have h8_dvd : 2 ^ 3 ∣ M :=
        ⟨(2 * m - 1) ^ 2 * m * (2 * m + 1) ^ 2, by dsimp [M]; ring⟩
      have h2_dvd : 2 ∣ M := dvd_trans (by norm_num : 2 ∣ 2 ^ 3) h8_dvd
      simp only [h2_dvd, ↓reduceIte]
      have h3 : 3 ≤ M.factorization 2 :=
        (Nat.prime_two.pow_dvd_iff_le_factorization hM_pos.ne').mp h8_dvd
      omega
    · have h2fac0 : (2 : ℕ).factorization p = 0 :=
        Nat.factorization_eq_zero_of_not_dvd fun hd =>
          hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
      rw [h2fac0, mul_zero, zero_add]
      by_cases he0 : ((2 * m) ^ 2 - 1).factorization p = 0
      · omega
      · set e := ((2 * m) ^ 2 - 1).factorization p
        have he1 : 1 ≤ e := Nat.pos_of_ne_zero he0
        have hle_M : 2 * e ≤ M.factorization p := by
          have hle_sq :=
            (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hsub_ne) hM_pos.ne').mpr hsq p
          rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hle_sq
          exact hle_sq
        have hp_dvd_M : p ∣ M := by
          have h1 : 1 ≤ M.factorization p := by omega
          simpa using (hp.pow_dvd_iff_le_factorization hM_pos.ne').mpr h1
        simp only [hp_dvd_M, ↓reduceIte]
        omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- Closed-form `liftMultiplier` for the extremal even family `n = 2 m` (`1 ≤ m`):
`liftMultiplier = (abc / rad(abc)) / (4 ((2 m)^2 - 1))`. -/
theorem extremal_even_liftMultiplier_eq {m : ℕ} (hm : 1 ≤ m) :
    liftMultiplier ((2 * m - 1) ^ 2) (8 * m) ((2 * m + 1) ^ 2)
        (2 * ((2 * m : ℤ) - 1)) (2 * ((2 * m : ℤ) + 1)) =
      (((2 * m - 1) ^ 2 * (8 * m) * (2 * m + 1) ^ 2) /
          naturalRadical ((2 * m - 1) ^ 2 * (8 * m) * (2 * m + 1) ^ 2)) /
        (4 * ((2 * m) ^ 2 - 1)) := by
  dsimp only [liftMultiplier]
  have hW :
      (tangentWronskian ((2 * m - 1) ^ 2) ((2 * m + 1) ^ 2)
        (2 * ((2 * m : ℤ) - 1)) (2 * ((2 * m : ℤ) + 1))).natAbs =
        4 * ((2 * m) ^ 2 - 1) := by
    have heq := extremal_wronskian_eq (by omega : 1 ≤ 2 * m)
    have hcast :
        (4 * (((2 * m : ℕ) : ℤ) ^ 2 - 1) : ℤ) =
          ((4 * ((2 * m) ^ 2 - 1) : ℕ) : ℤ) := by
      have h1 : 1 ≤ (2 * m) ^ 2 := by nlinarith
      zify [h1]
    rw [Nat.cast_mul, Nat.cast_two] at heq hcast
    rw [heq, hcast, Int.natAbs_natCast]
  rw [hW, Nat.gcd_eq_right (extremal_even_wronskian_dvd_abc_div_rad hm)]

/-- Direct polynomial closed form of `liftMultiplier` for `n = 2 m` (`1 ≤ m`):
`liftMultiplier = (2 m * ((2 m)^2 - 1)) / rad(abc)`. -/
theorem extremal_even_liftMultiplier_closed_form {m : ℕ} (hm : 1 ≤ m) :
    liftMultiplier ((2 * m - 1) ^ 2) (8 * m) ((2 * m + 1) ^ 2)
        (2 * ((2 * m : ℤ) - 1)) (2 * ((2 * m : ℤ) + 1)) =
      (2 * m * ((2 * m) ^ 2 - 1)) /
        naturalRadical ((2 * m - 1) ^ 2 * (8 * m) * (2 * m + 1) ^ 2) := by
  rw [extremal_even_liftMultiplier_eq hm, Nat.div_div_eq_div_mul]
  have hM_eq :
      (2 * m - 1) ^ 2 * (8 * m) * (2 * m + 1) ^ 2 =
        (2 * m * ((2 * m) ^ 2 - 1)) * (4 * ((2 * m) ^ 2 - 1)) := by
    zify [show 1 ≤ 2 * m by omega, show 1 ≤ (2 * m) ^ 2 by nlinarith]
    ring
  have hW_pos : 0 < 4 * ((2 * m) ^ 2 - 1) := by
    have h4m : 4 ≤ (2 * m) ^ 2 := by nlinarith
    omega
  conv_lhs =>
    arg 1
    rw [hM_eq]
  exact Nat.mul_div_mul_right _ _ hW_pos

/-- **Minimal Positive Admissible Wronskian Attainment (`Frobenius-gcd` §5):**
The extremal family `(2 m - 1)^2 + 8 m = (2 m + 1)^2` attains `(abc / rad(abc) : ℤ)`
with zero overshoot: `liftMultiplier * W_0 = abc / rad(abc)`. -/
theorem extremal_even_attains_minimal_wronskian {m : ℕ} (hm : 1 ≤ m) :
    (liftMultiplier ((2 * m - 1) ^ 2) (8 * m) ((2 * m + 1) ^ 2)
        (2 * ((2 * m : ℤ) - 1)) (2 * ((2 * m : ℤ) + 1)) : ℤ) *
      tangentWronskian ((2 * m - 1) ^ 2) ((2 * m + 1) ^ 2)
        (2 * ((2 * m : ℤ) - 1)) (2 * ((2 * m : ℤ) + 1)) =
      ((((2 * m - 1) ^ 2 * (8 * m) * (2 * m + 1) ^ 2) /
        naturalRadical ((2 * m - 1) ^ 2 * (8 * m) * (2 * m + 1) ^ 2) : ℕ) : ℤ) := by
  rw [extremal_even_liftMultiplier_eq hm]
  have heq := extremal_wronskian_eq (by omega : 1 ≤ 2 * m)
  have hcast :
      (4 * (((2 * m : ℕ) : ℤ) ^ 2 - 1) : ℤ) =
        ((4 * ((2 * m) ^ 2 - 1) : ℕ) : ℤ) := by
    have h1 : 1 ≤ (2 * m) ^ 2 := by nlinarith
    zify [h1]
  rw [Nat.cast_mul, Nat.cast_two] at heq hcast
  rw [heq, hcast, ← Nat.cast_mul,
    Nat.div_mul_cancel (extremal_even_wronskian_dvd_abc_div_rad hm)]

/-- **Exact Equality in the Archimedean–Radical Bridge on the Extremal Family:**
`c / rad(abc) = (liftMultiplier * |W_0|) / (a * b)`. -/
theorem extremal_even_archimedean_radical_eq {m : ℕ} (hm : 1 ≤ m) :
    (((2 * m + 1) ^ 2 : ℕ) : ℝ) /
        (naturalRadical ((2 * m - 1) ^ 2 * (8 * m) * (2 * m + 1) ^ 2) : ℝ) =
      ((liftMultiplier ((2 * m - 1) ^ 2) (8 * m) ((2 * m + 1) ^ 2)
          (2 * ((2 * m : ℤ) - 1)) (2 * ((2 * m : ℤ) + 1)) : ℝ) *
        ((tangentWronskian ((2 * m - 1) ^ 2) ((2 * m + 1) ^ 2)
          (2 * ((2 * m : ℤ) - 1)) (2 * ((2 * m : ℤ) + 1))).natAbs : ℝ)) /
        ((((2 * m - 1) ^ 2 * (8 * m) : ℕ)) : ℝ) := by
  set a := (2 * m - 1) ^ 2
  set b := 8 * m
  set c := (2 * m + 1) ^ 2
  set R := naturalRadical (a * b * c)
  set K := liftMultiplier a b c (2 * ((2 * m : ℤ) - 1)) (2 * ((2 * m : ℤ) + 1))
  set W := (tangentWronskian a c
    (2 * ((2 * m : ℤ) - 1)) (2 * ((2 * m : ℤ) + 1))).natAbs
  have hKW_int := extremal_even_attains_minimal_wronskian hm
  have hKW_nat : K * W = a * b * c / R := by
    have habs := congrArg Int.natAbs hKW_int
    rwa [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at habs
  have hKW_mul : K * W * R = a * b * c := by
    rw [hKW_nat, Nat.div_mul_cancel (naturalRadical_dvd _)]
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (naturalRadical_pos _)
  have hab_pos : (0 : ℝ) < ((a * b : ℕ) : ℝ) := by
    refine Nat.cast_pos.mpr (Nat.mul_pos ?_ (by omega))
    exact Nat.pow_pos (by omega)
  rw [div_eq_div_iff hR_pos.ne' hab_pos.ne']
  have hreal : ((K * W * R : ℕ) : ℝ) = ((a * b * c : ℕ) : ℝ) :=
    congrArg Nat.cast hKW_mul
  push_cast at hreal ⊢
  linarith

end ArithmeticJets.FrobeniusFiltrationAndLifts
