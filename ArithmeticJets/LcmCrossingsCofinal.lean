/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ArithmeticJets
public import ArithmeticJets.LcmCrossings
public import ArithmeticJets.SimultaneousMinima
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Unconditional Cofinal Positivity and Prime-Power Crossing Equivalence for Weighted LCM Sums

This module formalizes an elementary, 100% Zeta-free and measure-theory-free proof of Lemmas 3
and 4 and Theorem 1 of `docs/LcmCrossings.tex`, eliminating the cofinal positivity hypothesis
`hcof` from `ArithmeticJets.LcmCrossings.all_iff_crossings` (`README.md`, "Weighted LCM
crossings"):

1. **Elementary Chebyshev Bound `ψ(x) < 3 x` & Summation-by-Parts Floor `E(u) ≥ -(4/3) u`**:
   - `psi_lt_three_mul`: proves `Chebyshev.psi x < 3 * x` for all `x ≥ 1` from `Chebyshev.psi_le`
     and elementary rational-power bounds on `log 4` and `log(8 / 3)`.
   - `weightedF_le_two_mul` & `neg_four_thirds_mul_le_errE`: finite summation by parts proves
     `F(u) ≤ 2 * u` and `E(u) = (2/3) u - F(u) ≥ -(4/3) u` for all `u ≥ 1`, together with exact
     integer matching `slack b = b^2 (√b - E(b))` (`slack_eq_sq_mul_sqrt_sub_errE`).
2. **Everywhere-`C^1` Potential `Φ(y)` & Divisor-Grouping Alternating Identity**:
   - `phiKernel`, `phiPot`, `altPotH`, & `hasDerivAt_altPotH`: defines the everywhere-differentiable
     potential `H(y) = (2/3)(y - 1) - Φ(y)` with classical derivative `H'(u) = E(u) / u` across all
     `u > 0` (including integer nodes `u = n`, where left and right derivatives vanish).
   - `sum_phiPot_div_eq_psiLog` & `oddIntervalSum_eq_closed`: proves via `vonMangoldt_sum` and
     finite divisor reindexing that for every even scale `X = 2 M`, the odd-interval sum
     `I(M) = ∑_{k=1}^M (H(2M / (2k - 1)) - H(2M / (2k)))` equals
     `(4/3) M ∑_{j=M+1}^{2M} (1 / j) - (Ψ_log(2M) - 2 Ψ_log(M))`.
3. **Integral-Free Trapezoid Telescoping & Unconditional Crossing Theorems**:
   - `abs_antideriv_sub_trapezoid_le` & `oddIntervalSum_upper_linear`: applies a universal
     Mean-Value-Theorem trapezoid bound to `1 / s`, `log s`, `(log s)^2`, and `s^2 log s` to cancel
     all `M log M`, `M log 2`, and `M` terms, proving `I(32 N^2) ≤ N + 51 / 4` for all `N ≥ 9`.
   - `exists_pos_slack_in_Icc`, `cofinal_pos_slack`, `unconditional_failure_witness_lt_64_sq`, &
     `all_pos_slack_iff_crossings_unconditional`: proves that if `slack b ≤ 0` across
     `b ∈ [N, 64 N^2]` (`N ≥ 9`), the `k = 1` interval `[32 N^2, 64 N^2]` alone forces
     `I(32 N^2) ≥ (248 / 75) N + 5 / 6 > N + 51 / 4`, yielding unconditional cofinal positivity,
     explicit `< 64 t^2` prime-power failure witnesses, and the hypothesis-free equivalence
     `(∀ n ≥ 1, 0 < slack n) ↔ (∀ q > 1, IsPrimePow q → Crosses q → 0 < slack q)`.
-/

@[expose] public section

namespace ArithmeticJets.LcmCrossingsCofinal

open Finset

/-! ## Section 1: Elementary Rational Logarithm Bounds & `ψ(x) < 3 x` -/

lemma log_four_lt_three_halves : Real.log 4 < 3 / 2 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have hstep : (23 / 20 : ℝ) < Real.exp (3 / 20) := by
    have h := Real.add_one_lt_exp (x := (3 / 20 : ℝ)) (by norm_num)
    linarith
  have hpow : ((23 / 20 : ℝ) ^ 20) < (Real.exp (3 / 20)) ^ 20 :=
    pow_lt_pow_left₀ hstep (by norm_num) (by norm_num)
  have hexp : (Real.exp (3 / 20)) ^ 20 = Real.exp 3 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [hexp] at hpow
  have h16 : (16 : ℝ) < Real.exp 3 := lt_trans (by norm_num : (16 : ℝ) < (23 / 20) ^ 20) hpow
  have hexp3 : Real.exp 3 = (Real.exp (3 / 2)) ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [hexp3] at h16
  have hpos : 0 < Real.exp (3 / 2) := Real.exp_pos _
  nlinarith

lemma log_eight_thirds_lt_one : Real.log (8 / 3) < 1 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have hstep : (31 / 30 : ℝ) < Real.exp (1 / 30) := by
    have h := Real.add_one_lt_exp (x := (1 / 30 : ℝ)) (by norm_num)
    linarith
  have hpow : ((31 / 30 : ℝ) ^ 30) < (Real.exp (1 / 30)) ^ 30 :=
    pow_lt_pow_left₀ hstep (by norm_num) (by norm_num)
  have hexp : (Real.exp (1 / 30)) ^ 30 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [hexp] at hpow
  exact lt_trans (by norm_num : (8 / 3 : ℝ) < (31 / 30) ^ 30) hpow

lemma log_two_lt_three_quarters : Real.log 2 < 3 / 4 := by
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  linarith [log_four_lt_three_halves]

lemma one_lt_log_three : (1 : ℝ) < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have hstep : (5 / 6 : ℝ) < Real.exp (-1 / 6) := by
    have h := Real.add_one_lt_exp (x := (-1 / 6 : ℝ)) (by norm_num)
    linarith
  have hpow : ((5 / 6 : ℝ) ^ 6) < (Real.exp (-1 / 6)) ^ 6 :=
    pow_lt_pow_left₀ hstep (by norm_num) (by norm_num)
  have hexp_neg : (Real.exp (-1 / 6)) ^ 6 = Real.exp (-1) := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [hexp_neg] at hpow
  have hmul : Real.exp 1 * Real.exp (-1) = 1 := by
    rw [← Real.exp_add]
    norm_num
  have he1_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hnum : (15625 / 46656 : ℝ) < Real.exp (-1) := by
    calc (15625 / 46656 : ℝ) = (5 / 6 : ℝ) ^ 6 := by norm_num
      _ < Real.exp (-1) := hpow
  nlinarith

lemma log_three_lt_five_quarters : Real.log 3 < 5 / 4 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have hstep : (5 / 4 : ℝ) < Real.exp (1 / 4) := by
    have h := Real.add_one_lt_exp (x := (1 / 4 : ℝ)) (by norm_num)
    linarith
  have hpow : ((5 / 4 : ℝ) ^ 5) < (Real.exp (1 / 4)) ^ 5 :=
    pow_lt_pow_left₀ hstep (by norm_num) (by norm_num)
  have hexp : (Real.exp (1 / 4)) ^ 5 = Real.exp (5 / 4) := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [hexp] at hpow
  exact lt_trans (by norm_num : (3 : ℝ) < (5 / 4) ^ 5) hpow

/-- **Elementary Linear Chebyshev Bound (`docs/LcmCrossings.tex`, Lemma 4):**
`ψ(x) < 3 * x` for every real `x ≥ 1`. -/
theorem psi_lt_three_mul {x : ℝ} (hx : 1 ≤ x) : Chebyshev.psi x < 3 * x := by
  have hx_pos : 0 < x := by linarith
  have ht_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hlog_sub := Real.log_le_sub_one_of_pos (mul_pos (by norm_num : (0 : ℝ) < 3 / 8) ht_pos)
  have hlog_split : Real.log (3 / 8 * Real.sqrt x) =
      Real.log (Real.sqrt x) - Real.log (8 / 3) := by
    rw [Real.log_mul (by norm_num) ht_pos.ne',
      show (3 / 8 : ℝ) = (8 / 3 : ℝ)⁻¹ by norm_num, Real.log_inv]
    ring
  have hlog_sqrt : Real.log (Real.sqrt x) < 3 / 8 * Real.sqrt x := by
    linarith [hlog_sub, hlog_split, log_eight_thirds_lt_one]
  have hlog_x : Real.log x = 2 * Real.log (Real.sqrt x) := by
    rw [Real.log_sqrt hx_pos.le]
    ring
  have hterm2 : 2 * Real.sqrt x * Real.log x < 3 / 2 * x := by
    calc 2 * Real.sqrt x * Real.log x
        = 4 * Real.sqrt x * Real.log (Real.sqrt x) := by rw [hlog_x]; ring
      _ < 4 * Real.sqrt x * (3 / 8 * Real.sqrt x) :=
          mul_lt_mul_of_pos_left hlog_sqrt (by positivity)
      _ = 3 / 2 * (Real.sqrt x * Real.sqrt x) := by ring
      _ = 3 / 2 * x := by rw [Real.mul_self_sqrt hx_pos.le]
  have hterm1 : Real.log 4 * x < 3 / 2 * x :=
    mul_lt_mul_of_pos_right log_four_lt_three_halves hx_pos
  linarith [Chebyshev.psi_le hx, hterm1, hterm2]

lemma psi_nat_le_three_mul (n : ℕ) : Chebyshev.psi n ≤ 3 * (n : ℝ) := by
  cases n with
  | zero => simp [Chebyshev.psi_zero]
  | succ m =>
    have h1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    exact le_of_lt (psi_lt_three_mul h1)

/-! ## Section 2: Weighted Profile `F(u)`, Error `E(u)`, & Integer `slack` Matching -/

/-- Normalized weighted von Mangoldt sum `F(u) = ∑_{1 ≤ n ≤ ⌊u⌋} Λ(n) (1 - n^2 / u^2)`. -/
noncomputable def weightedF (u : ℝ) : ℝ :=
  ∑ n ∈ Icc 1 ⌊u⌋₊, ArithmeticFunction.vonMangoldt n * (1 - (n : ℝ) ^ 2 / u ^ 2)

/-- Error profile `E(u) = (2 / 3) u - F(u)` (`docs/LcmCrossings.tex`, §2). -/
noncomputable def errE (u : ℝ) : ℝ :=
  2 / 3 * u - weightedF u

lemma weightedF_eq_sum_max {u : ℝ} {R : ℕ} (hu : 0 < u) (hR : u ≤ R) :
    weightedF u =
      ∑ n ∈ Icc 1 R, ArithmeticFunction.vonMangoldt n * max 0 (1 - (n : ℝ) ^ 2 / u ^ 2) := by
  unfold weightedF
  have hsub : Icc 1 ⌊u⌋₊ ⊆ Icc 1 R := Icc_subset_Icc_right (Nat.floor_le_of_le hR)
  have h0 : ∀ n ∈ Icc 1 R, n ∉ Icc 1 ⌊u⌋₊ →
      ArithmeticFunction.vonMangoldt n * max 0 (1 - (n : ℝ) ^ 2 / u ^ 2) = 0 := by
    intro n hnR hnu
    have hn1 : 1 ≤ n := (mem_Icc.mp hnR).1
    have hnot : ¬ n ≤ ⌊u⌋₊ := fun hle ↦ hnu (mem_Icc.mpr ⟨hn1, hle⟩)
    have hlt : u < (n : ℝ) := Nat.lt_of_floor_lt (lt_of_not_ge hnot)
    have hsq : u ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith
    have hge1 : 1 ≤ (n : ℝ) ^ 2 / u ^ 2 := (one_le_div (sq_pos_of_pos hu)).mpr hsq
    rw [max_eq_left (by linarith), mul_zero]
  rw [← sum_subset hsub h0]
  refine sum_congr rfl fun n hn ↦ ?_
  have hnu : (n : ℝ) ≤ u := le_trans (by exact_mod_cast (mem_Icc.mp hn).2) (Nat.floor_le hu.le)
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hsq : (n : ℝ) ^ 2 ≤ u ^ 2 := by nlinarith
  have hle1 : (n : ℝ) ^ 2 / u ^ 2 ≤ 1 := div_le_one_of_le₀ hsq (sq_nonneg u)
  rw [max_eq_right (by linarith)]

/-- `weightedF` is monotone nondecreasing on `(0, ∞)`. -/
theorem weightedF_mono {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    weightedF u ≤ weightedF v := by
  let R := ⌊v⌋₊ + 1
  have hvR : v ≤ (R : ℝ) := by
    dsimp [R]
    push_cast
    exact le_of_lt (Nat.lt_floor_add_one v)
  rw [weightedF_eq_sum_max hu (le_trans huv hvR), weightedF_eq_sum_max (lt_of_lt_of_le hu huv) hvR]
  refine sum_le_sum fun n _ ↦ ?_
  refine mul_le_mul_of_nonneg_left (max_le_max le_rfl ?_) ArithmeticFunction.vonMangoldt_nonneg
  have hsq : u ^ 2 ≤ v ^ 2 := by nlinarith
  have hdiv : (n : ℝ) ^ 2 / v ^ 2 ≤ (n : ℝ) ^ 2 / u ^ 2 :=
    div_le_div_of_nonneg_left (sq_nonneg (n : ℝ)) (sq_pos_of_pos hu) hsq
  linarith

lemma sum_Ico_mul_two_add_one :
    ∀ K : ℕ, (∑ n ∈ Ico 1 K, (n : ℝ) * (2 * (n : ℝ) + 1)) =
      (4 * (K : ℝ) ^ 3 - 3 * (K : ℝ) ^ 2 - (K : ℝ)) / 6
  | 0 => by simp
  | 1 => by simp; norm_num
  | m + 1 + 1 => by
    have hsplit : Ico 1 (m + 1 + 1) = insert (m + 1) (Ico 1 (m + 1)) := by
      ext x
      simp only [mem_Ico, mem_insert]
      omega
    rw [hsplit, sum_insert (by simp), sum_Ico_mul_two_add_one (m + 1)]
    push_cast
    ring

lemma sum_vonMangoldt_mul_sub_sq_eq (K : ℕ) (u : ℝ) :
    ∑ n ∈ Icc 1 K, ArithmeticFunction.vonMangoldt n * (u ^ 2 - (n : ℝ) ^ 2) =
      (∑ n ∈ Ico 1 K, Chebyshev.psi n * (((n + 1 : ℕ) : ℝ) ^ 2 - (n : ℝ) ^ 2)) +
        Chebyshev.psi K * (u ^ 2 - (K : ℝ) ^ 2) := by
  induction K with
  | zero => simp [Chebyshev.psi_zero]
  | succ m ih =>
    have hIcc : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
      ext x
      simp only [mem_Icc, mem_insert]
      omega
    rw [hIcc, sum_insert (by simp), ih]
    have hstep : ArithmeticFunction.vonMangoldt (m + 1) =
        Chebyshev.psi ((m + 1 : ℕ) : ℝ) - Chebyshev.psi (m : ℝ) := by
      rw [Chebyshev.psi_eq_log_lcmUpto, Chebyshev.psi_eq_log_lcmUpto, LcmCrossings.log_lcm_step]
    rw [hstep]
    cases m with
    | zero => simp [Chebyshev.psi_zero]
    | succ r =>
      have hIco : Ico 1 (r + 1 + 1) = insert (r + 1) (Ico 1 (r + 1)) := by
        ext x
        simp only [mem_Ico, mem_insert]
        omega
      rw [hIco, sum_insert (by simp)]
      push_cast
      ring

/-- **Elementary Summation-by-Parts Upper Bound (`docs/LcmCrossings.tex`, Eq. (133)):**
`F(u) ≤ 2 * u` for every real `u ≥ 1`. -/
theorem weightedF_le_two_mul {u : ℝ} (hu : 1 ≤ u) : weightedF u ≤ 2 * u := by
  have hu_pos : 0 < u := by linarith
  have hu2_pos : 0 < u ^ 2 := sq_pos_of_pos hu_pos
  suffices h : weightedF u * u ^ 2 ≤ 2 * u * u ^ 2 by nlinarith
  have hmul : weightedF u * u ^ 2 =
      ∑ n ∈ Icc 1 ⌊u⌋₊, ArithmeticFunction.vonMangoldt n * (u ^ 2 - (n : ℝ) ^ 2) := by
    unfold weightedF
    rw [sum_mul]
    refine sum_congr rfl fun n _ ↦ ?_
    field_simp [hu_pos.ne']
  rw [hmul, sum_vonMangoldt_mul_sub_sq_eq]
  let K := ⌊u⌋₊
  have hKu : (K : ℝ) ≤ u := Nat.floor_le hu_pos.le
  have huK1 : u < (K : ℝ) + 1 := Nat.lt_floor_add_one u
  have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
  have hsum_le :
      (∑ n ∈ Ico 1 K, Chebyshev.psi n * (((n + 1 : ℕ) : ℝ) ^ 2 - (n : ℝ) ^ 2)) +
        Chebyshev.psi K * (u ^ 2 - (K : ℝ) ^ 2) ≤
      (∑ n ∈ Ico 1 K, (3 * (n : ℝ)) * (2 * (n : ℝ) + 1)) +
        (3 * (K : ℝ)) * (u ^ 2 - (K : ℝ) ^ 2) := by
    refine add_le_add ?_ ?_
    · refine sum_le_sum fun n _ ↦ ?_
      have hdiff : ((n + 1 : ℕ) : ℝ) ^ 2 - (n : ℝ) ^ 2 = 2 * (n : ℝ) + 1 := by
        push_cast
        ring
      rw [hdiff]
      exact mul_le_mul_of_nonneg_right (psi_nat_le_three_mul n) (by positivity)
    · refine mul_le_mul_of_nonneg_right (psi_nat_le_three_mul K) ?_
      nlinarith
  have halg : (∑ n ∈ Ico 1 K, (3 * (n : ℝ)) * (2 * (n : ℝ) + 1)) +
      (3 * (K : ℝ)) * (u ^ 2 - (K : ℝ) ^ 2) ≤ 2 * u * u ^ 2 := by
    have hpull : (∑ n ∈ Ico 1 K, (3 * (n : ℝ)) * (2 * (n : ℝ) + 1)) =
        3 * ∑ n ∈ Ico 1 K, (n : ℝ) * (2 * (n : ℝ) + 1) := by
      rw [mul_sum]
      refine sum_congr rfl fun n _ ↦ by ring
    rw [hpull, sum_Ico_mul_two_add_one K]
    let θ : ℝ := u - (K : ℝ)
    have hθ_nn : 0 ≤ θ := by dsimp [θ]; linarith
    have hu_eq : u = (K : ℝ) + θ := by dsimp [θ]; ring
    rw [hu_eq]
    have hid : 2 * ((K : ℝ) + θ) * ((K : ℝ) + θ) ^ 2 -
        (3 * ((4 * (K : ℝ) ^ 3 - 3 * (K : ℝ) ^ 2 - (K : ℝ)) / 6) +
          3 * (K : ℝ) * (((K : ℝ) + θ) ^ 2 - (K : ℝ) ^ 2)) =
        (3 * (K : ℝ) ^ 2 + (6 * θ ^ 2 + 1) * (K : ℝ) + 4 * θ ^ 3) / 2 := by ring
    have hpos_rhs : 0 ≤ (3 * (K : ℝ) ^ 2 + (6 * θ ^ 2 + 1) * (K : ℝ) + 4 * θ ^ 3) / 2 := by
      positivity
    linarith
  exact le_trans hsum_le halg

/-- **Elementary Error Floor (`docs/LcmCrossings.tex`, Eq. (134)):**
`E(u) ≥ -(4 / 3) * u` for every real `u ≥ 1`. -/
theorem neg_four_thirds_mul_le_errE {u : ℝ} (hu : 1 ≤ u) :
    -(4 / 3 : ℝ) * u ≤ errE u := by
  unfold errE
  linarith [weightedF_le_two_mul hu]

/-- At positive integers `b ≥ 1`, `LcmCrossings.slack b = b^2 * (√b - E(b))`. -/
theorem slack_eq_sq_mul_sqrt_sub_errE {b : ℕ} (hb : 1 ≤ b) :
    LcmCrossings.slack b = (b : ℝ) ^ 2 * (Real.sqrt b - errE b) := by
  unfold LcmCrossings.slack LcmCrossings.target errE weightedF
  rw [weighted_log_lcm b, Nat.floor_natCast]
  have hb_ne : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  have hsum : ∑ u ∈ range b, ((b : ℝ) ^ 2 - (u : ℝ) ^ 2) * ArithmeticFunction.vonMangoldt u =
      (b : ℝ) ^ 2 *
        ∑ n ∈ Icc 1 b, ArithmeticFunction.vonMangoldt n * (1 - (n : ℝ) ^ 2 / (b : ℝ) ^ 2) := by
    rw [mul_sum]
    have hrange : range b = insert 0 (Ico 1 b) := by
      ext x
      simp only [mem_range, mem_insert, mem_Ico]
      omega
    have hIcc : Icc 1 b = insert b (Ico 1 b) := by
      ext x
      simp only [mem_Icc, mem_insert, mem_Ico]
      omega
    rw [hrange, hIcc, sum_insert (by simp), sum_insert (by simp)]
    simp only [ArithmeticFunction.map_zero, mul_zero, zero_add, div_self (pow_ne_zero 2 hb_ne),
      sub_self]
    refine sum_congr rfl fun n _ ↦ ?_
    field_simp [hb_ne]
  rw [hsum]
  ring

/-- If all integer tests `b ∈ [N, X]` fail (`slack b ≤ 0`), then `E(u) ≥ √u - 2 / 3` across the
entire continuous interval `u ∈ [N, X]`. -/
theorem sqrt_sub_two_thirds_le_errE_of_all_nonpos {N X : ℕ} (hN : 1 ≤ N)
    (hfail : ∀ b ∈ Icc N X, LcmCrossings.slack b ≤ 0)
    {u : ℝ} (huN : (N : ℝ) ≤ u) (huX : u ≤ (X : ℝ)) :
    Real.sqrt u - 2 / 3 ≤ errE u := by
  let b : ℕ := ⌈u⌉₊
  have hu_pos : 0 < u := lt_of_lt_of_le (by positivity : (0 : ℝ) < (N : ℝ)) huN
  have hub : u ≤ (b : ℝ) := Nat.le_ceil u
  have hb_lt : (b : ℝ) < u + 1 := Nat.ceil_lt_add_one hu_pos.le
  have hbN : N ≤ b := by exact_mod_cast le_trans huN hub
  have hbX : b ≤ X := Nat.ceil_le.mpr huX
  have hb1 : 1 ≤ b := le_trans hN hbN
  have hslack : LcmCrossings.slack b ≤ 0 := hfail b (mem_Icc.mpr ⟨hbN, hbX⟩)
  rw [slack_eq_sq_mul_sqrt_sub_errE hb1] at hslack
  have hb2_pos : (0 : ℝ) < (b : ℝ) ^ 2 := by positivity
  have hsqrt_b : Real.sqrt b ≤ errE b := by
    by_contra hgt
    have : 0 < (b : ℝ) ^ 2 * (Real.sqrt b - errE b) := mul_pos hb2_pos (by linarith)
    linarith
  have hF_le : weightedF u ≤ weightedF b := weightedF_mono hu_pos hub
  have hsqrt_le : Real.sqrt u ≤ Real.sqrt b := Real.sqrt_le_sqrt hub
  unfold errE at hsqrt_b ⊢
  linarith

/-! ## Section 3: Everywhere-`C^1` Potential `Φ(y)` & Divisor-Grouping Identity -/

lemma hasDerivAt_of_eq {f g : ℝ → ℝ} {f' g' x : ℝ} (h : HasDerivAt f f' x)
    (hfg : ∀ z, f z = g z) (hd : f' = g') : HasDerivAt g g' x := by
  have heq : g = f := funext fun z ↦ (hfg z).symm
  rwa [heq, ← hd]

lemma hasDerivAt_finset_sum {ι : Type*} (s : Finset ι) {A : ι → ℝ → ℝ} {A' : ι → ℝ} {x : ℝ}
    (h : ∀ i ∈ s, HasDerivAt (A i) (A' i) x) :
    HasDerivAt (fun y ↦ ∑ i ∈ s, A i y) (∑ i ∈ s, A' i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const x (0 : ℝ)
  | insert a s ha ih =>
    simp only [sum_insert ha]
    have h1 := h a (mem_insert_self a s)
    have h2 := ih (fun i hi ↦ h i (mem_insert_of_mem hi))
    exact hasDerivAt_of_eq (h1.add h2) (fun _ ↦ rfl) rfl

/-- `C^1` kernel `ϕ(n, y) = max(0, log(y / n) - (1 / 2)(1 - n^2 / y^2))` for `y > 0`. -/
noncomputable def phiKernel (n : ℕ) (y : ℝ) : ℝ :=
  if y ≤ (n : ℝ) then 0 else Real.log (y / n) - 1 / 2 * (1 - (n : ℝ) ^ 2 / y ^ 2)

/-- Classical derivative `(1 - n^2 / y^2) / y` of `phiKernel n` on `(0, ∞)`. -/
noncomputable def phiDeriv (n : ℕ) (y : ℝ) : ℝ :=
  if y ≤ (n : ℝ) then 0 else (1 - (n : ℝ) ^ 2 / y ^ 2) / y

lemma phiKernel_of_le {n : ℕ} {y : ℝ} (h : y ≤ (n : ℝ)) : phiKernel n y = 0 := by
  simp [phiKernel, h]

lemma phiKernel_of_not_le {n : ℕ} {y : ℝ} (h : ¬ y ≤ (n : ℝ)) :
    phiKernel n y = Real.log (y / n) - 1 / 2 * (1 - (n : ℝ) ^ 2 / y ^ 2) := by
  simp [phiKernel, h]

lemma phiDeriv_of_le {n : ℕ} {y : ℝ} (h : y ≤ (n : ℝ)) : phiDeriv n y = 0 := by
  simp [phiDeriv, h]

lemma phiDeriv_of_not_le {n : ℕ} {y : ℝ} (h : ¬ y ≤ (n : ℝ)) :
    phiDeriv n y = (1 - (n : ℝ) ^ 2 / y ^ 2) / y := by
  simp [phiDeriv, h]

lemma hasDerivAt_phiBranch {n : ℕ} (_hn : 1 ≤ n) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun z : ℝ ↦ Real.log z - Real.log n - 1 / 2 + (n : ℝ) ^ 2 / 2 * (z ^ 2)⁻¹)
      ((1 - (n : ℝ) ^ 2 / y ^ 2) / y) y := by
  have hd1 : HasDerivAt (fun z : ℝ ↦ Real.log z - Real.log n - 1 / 2) y⁻¹ y :=
    hasDerivAt_of_eq (((Real.hasDerivAt_log hy.ne').sub_const (Real.log n)).sub_const (1 / 2 : ℝ))
      (fun _ ↦ rfl) (by ring)
  have hpow : HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * y ^ (2 - 1)) y := hasDerivAt_pow 2 y
  have hinv : HasDerivAt (fun z : ℝ ↦ (z ^ 2)⁻¹) (-(2 * y ^ (2 - 1)) / (y ^ 2) ^ 2) y :=
    hpow.inv (pow_ne_zero 2 hy.ne')
  have hd2 := hinv.const_mul ((n : ℝ) ^ 2 / 2)
  refine hasDerivAt_of_eq (hd1.add hd2) (fun _ ↦ rfl) ?_
  have hy_ne : y ≠ 0 := hy.ne'
  dsimp
  field_simp [hy_ne]
  ring

lemma hasDerivAt_phiKernel {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (phiKernel n) (phiDeriv n x) x := by
  let g : ℝ → ℝ := fun z ↦ Real.log z - Real.log n - 1 / 2 + (n : ℝ) ^ 2 / 2 * (z ^ 2)⁻¹
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hgn : ∀ z : ℝ, 0 < z →
      Real.log (z / n) - 1 / 2 * (1 - (n : ℝ) ^ 2 / z ^ 2) = g z := by
    intro z hz
    dsimp [g]
    rw [Real.log_div hz.ne' hn_pos.ne']
    ring
  rcases lt_trichotomy x (n : ℝ) with hlt | rfl | hgt
  · have hzero : phiDeriv n x = 0 := phiDeriv_of_le hlt.le
    rw [hzero]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with z hz
    exact phiKernel_of_le (le_of_lt hz)
  · have hzero : phiDeriv n (n : ℝ) = 0 := phiDeriv_of_le le_rfl
    rw [hzero, ← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := (n : ℝ))]
    refine HasDerivWithinAt.union ?_ ?_
    · refine (hasDerivWithinAt_const (n : ℝ) (Set.Iic (n : ℝ)) (0 : ℝ)).congr ?_
        (phiKernel_of_le le_rfl)
      intro z hz
      exact phiKernel_of_le hz
    · have hbranch := (hasDerivAt_phiBranch hn hn_pos).hasDerivWithinAt (s := Set.Ici (n : ℝ))
      have hd0 : (1 - (n : ℝ) ^ 2 / (n : ℝ) ^ 2) / (n : ℝ) = 0 := by
        rw [div_self (pow_ne_zero 2 hn_pos.ne'), sub_self, zero_div]
      rw [hd0] at hbranch
      have hgn_zero : g (n : ℝ) = 0 := by
        rw [← hgn (n : ℝ) hn_pos, div_self hn_pos.ne', Real.log_one,
          div_self (pow_ne_zero 2 hn_pos.ne')]
        ring
      refine hbranch.congr ?_ ((phiKernel_of_le le_rfl).trans hgn_zero.symm)
      intro z hz
      by_cases hzn : z = (n : ℝ)
      · subst hzn
        exact (phiKernel_of_le le_rfl).trans hgn_zero.symm
      · have hgt_z : ¬ z ≤ (n : ℝ) := not_le.mpr (lt_of_le_of_ne hz (Ne.symm hzn))
        rw [phiKernel_of_not_le hgt_z]
        exact hgn z (lt_of_lt_of_le hn_pos hz)
  · have hnot : ¬ x ≤ (n : ℝ) := not_le.mpr hgt
    rw [phiDeriv_of_not_le hnot]
    refine (hasDerivAt_phiBranch hn hx).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with z hz
    have hnot_z : ¬ z ≤ (n : ℝ) := not_le.mpr hz
    rw [phiKernel_of_not_le hnot_z]
    exact hgn z (lt_trans hn_pos hz)

/-- Integrated von Mangoldt potential `Φ(y) = ∑_{1 ≤ n ≤ ⌊y⌋} Λ(n) ϕ(n, y)`. -/
noncomputable def phiPot (y : ℝ) : ℝ :=
  ∑ n ∈ Icc 1 ⌊y⌋₊, ArithmeticFunction.vonMangoldt n * phiKernel n y

/-- Integrated error potential `H(y) = (2 / 3)(y - 1) - Φ(y)`. -/
noncomputable def altPotH (y : ℝ) : ℝ :=
  2 / 3 * (y - 1) - phiPot y

lemma phiPot_eq_sum_Icc {y : ℝ} {R : ℕ} (_hy : 0 ≤ y) (hR : y ≤ R) :
    phiPot y = ∑ n ∈ Icc 1 R, ArithmeticFunction.vonMangoldt n * phiKernel n y := by
  unfold phiPot
  have hsub : Icc 1 ⌊y⌋₊ ⊆ Icc 1 R := Icc_subset_Icc_right (Nat.floor_le_of_le hR)
  refine sum_subset hsub fun n hnR hny ↦ ?_
  have hn1 : 1 ≤ n := (mem_Icc.mp hnR).1
  have hnot : ¬ n ≤ ⌊y⌋₊ := fun hle ↦ hny (mem_Icc.mpr ⟨hn1, hle⟩)
  have hlt : y < (n : ℝ) := Nat.lt_of_floor_lt (lt_of_not_ge hnot)
  rw [phiKernel_of_le hlt.le, mul_zero]

/-- **Everywhere Differentiability of `H`:** `H'(x) = E(x) / x` at every `x > 0` (including all
positive integers). -/
theorem hasDerivAt_altPotH {x : ℝ} (hx : 0 < x) :
    HasDerivAt altPotH (errE x / x) x := by
  let R : ℕ := ⌊x⌋₊ + 2
  have hx_lt_R : x < (R : ℝ) := by
    dsimp [R]
    push_cast
    linarith [Nat.lt_floor_add_one x]
  have hphi_deriv : HasDerivAt phiPot (weightedF x / x) x := by
    have hsum : HasDerivAt
        (fun y ↦ ∑ n ∈ Icc 1 R, ArithmeticFunction.vonMangoldt n * phiKernel n y)
        (∑ n ∈ Icc 1 R, ArithmeticFunction.vonMangoldt n * phiDeriv n x) x :=
      hasDerivAt_finset_sum (Icc 1 R) fun n hn ↦
        (hasDerivAt_phiKernel (mem_Icc.mp hn).1 hx).const_mul _
    have hval : (∑ n ∈ Icc 1 R, ArithmeticFunction.vonMangoldt n * phiDeriv n x) =
        weightedF x / x := by
      rw [weightedF_eq_sum_max hx hx_lt_R.le, sum_div]
      refine sum_congr rfl fun n _ ↦ ?_
      by_cases hxn : x ≤ (n : ℝ)
      · rw [phiDeriv_of_le hxn]
        have hsq : x ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith
        have hge1 : 1 ≤ (n : ℝ) ^ 2 / x ^ 2 := (one_le_div (sq_pos_of_pos hx)).mpr hsq
        rw [max_eq_left (by linarith)]
        simp
      · rw [phiDeriv_of_not_le hxn]
        have hlt : (n : ℝ) < x := lt_of_not_ge hxn
        have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have hsq : (n : ℝ) ^ 2 ≤ x ^ 2 := by nlinarith
        have hle1 : (n : ℝ) ^ 2 / x ^ 2 ≤ 1 := div_le_one_of_le₀ hsq (sq_nonneg x)
        rw [max_eq_right (by linarith), mul_div_assoc]
    rw [hval] at hsum
    refine hsum.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hx hx_lt_R] with y hy
    exact phiPot_eq_sum_Icc hy.1.le hy.2.le
  have hlin : HasDerivAt (fun y : ℝ ↦ 2 / 3 * (y - 1)) (2 / 3) x :=
    hasDerivAt_of_eq (((hasDerivAt_id x).sub_const (1 : ℝ)).const_mul (2 / 3 : ℝ))
      (fun _ ↦ rfl) (by ring)
  refine hasDerivAt_of_eq (hlin.sub hphi_deriv) (fun _ ↦ rfl) ?_
  unfold errE
  rw [sub_div, mul_div_cancel_right₀ _ hx.ne']

/-- Log-weighted divisor potential `Ψ_log(Y) = ∑_{k=1}^Y (log k) ϕ(k, Y)`. -/
noncomputable def psiLog (Y : ℕ) : ℝ :=
  ∑ k ∈ Icc 1 Y, Real.log k * phiKernel k Y

lemma phiKernel_div_nat {Y m n : ℕ} (hm : 1 ≤ m) :
    phiKernel n ((Y : ℝ) / m) = phiKernel (m * n) Y := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hcond : ((Y : ℝ) / m ≤ (n : ℝ)) ↔ ((Y : ℝ) ≤ ((m * n : ℕ) : ℝ)) := by
    rw [div_le_iff₀ hm_pos, Nat.cast_mul, mul_comm (m : ℝ) (n : ℝ)]
  by_cases hle : (Y : ℝ) ≤ ((m * n : ℕ) : ℝ)
  · rw [phiKernel_of_le (hcond.mpr hle), phiKernel_of_le hle]
  · rw [phiKernel_of_not_le (mt hcond.mp hle), phiKernel_of_not_le hle]
    have hdiv1 : ((Y : ℝ) / m) / n = (Y : ℝ) / ((m * n : ℕ) : ℝ) := by
      push_cast
      rw [div_div]
    have hdiv2 : (n : ℝ) ^ 2 / ((Y : ℝ) / m) ^ 2 = ((m * n : ℕ) : ℝ) ^ 2 / (Y : ℝ) ^ 2 := by
      push_cast
      field_simp [hm_pos.ne']
    rw [hdiv1, hdiv2]

/-- **Divisor-Grouping Identity:** `∑_{m=1}^Y Φ(Y / m) = Ψ_log(Y)` for every integer `Y ≥ 1`. -/
theorem sum_phiPot_div_eq_psiLog {Y : ℕ} (_hY : 1 ≤ Y) :
    ∑ m ∈ Icc 1 Y, phiPot ((Y : ℝ) / m) = psiLog Y := by
  have hrewrite : ∑ m ∈ Icc 1 Y, phiPot ((Y : ℝ) / m) =
      ∑ m ∈ Icc 1 Y, ∑ n ∈ Icc 1 Y,
        ArithmeticFunction.vonMangoldt n * phiKernel (m * n) Y := by
    refine sum_congr rfl fun m hm ↦ ?_
    have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hdiv_le : (Y : ℝ) / m ≤ (Y : ℝ) :=
      div_le_self (Nat.cast_nonneg Y) (by exact_mod_cast hm1)
    rw [phiPot_eq_sum_Icc (by positivity) hdiv_le]
    refine sum_congr rfl fun n _ ↦ ?_
    rw [phiKernel_div_nat hm1]
  rw [hrewrite, ← sum_product']
  let S := (Icc 1 Y ×ˢ Icc 1 Y).filter (fun p : ℕ × ℕ ↦ p.1 * p.2 ≤ Y)
  have hfilt : ∑ p ∈ Icc 1 Y ×ˢ Icc 1 Y,
        ArithmeticFunction.vonMangoldt p.2 * phiKernel (p.1 * p.2) Y =
      ∑ p ∈ S, ArithmeticFunction.vonMangoldt p.2 * phiKernel (p.1 * p.2) Y := by
    symm
    refine sum_subset (filter_subset _ _) fun p hp hnot ↦ ?_
    have hgt : Y < p.1 * p.2 := lt_of_not_ge fun hle ↦ hnot (mem_filter.mpr ⟨hp, hle⟩)
    have hle_real : (Y : ℝ) ≤ ((p.1 * p.2 : ℕ) : ℝ) := by exact_mod_cast hgt.le
    rw [phiKernel_of_le hle_real, mul_zero]
  rw [hfilt]
  have hbij : ∑ p ∈ S, ArithmeticFunction.vonMangoldt p.2 * phiKernel (p.1 * p.2) Y =
      ∑ q ∈ (Icc 1 Y).sigma (fun k ↦ k.divisors),
        ArithmeticFunction.vonMangoldt q.2 * phiKernel q.1 Y := by
    refine sum_bij (fun p _ ↦ (⟨p.1 * p.2, p.2⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hp_prod, hle⟩ := mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := mem_product.mp hp_prod
      have hm1 : 1 ≤ p.1 := (mem_Icc.mp hp1).1
      have hn1 : 1 ≤ p.2 := (mem_Icc.mp hp2).1
      have hprod_pos : 1 ≤ p.1 * p.2 := Nat.mul_pos hm1 hn1
      refine mem_sigma.mpr ⟨mem_Icc.mpr ⟨hprod_pos, hle⟩, ?_⟩
      exact Nat.mem_divisors.mpr ⟨dvd_mul_left p.2 p.1, Nat.ne_of_gt hprod_pos⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      have h2 : p₁.2 = p₂.2 := congrArg Sigma.snd heq
      have h12 : p₁.1 * p₁.2 = p₂.1 * p₂.2 := congrArg Sigma.fst heq
      rw [h2] at h12
      have hn_pos : 0 < p₂.2 := (mem_Icc.mp (mem_product.mp (mem_filter.mp hp₂).1).2).1
      exact Prod.ext (Nat.mul_right_cancel hn_pos h12) h2
    · intro q hq
      obtain ⟨hk_icc, hn_div⟩ := mem_sigma.mp hq
      obtain ⟨hk1, hkY⟩ := mem_Icc.mp hk_icc
      obtain ⟨hdvd, _⟩ := Nat.mem_divisors.mp hn_div
      let m := q.1 / q.2
      have hmn : m * q.2 = q.1 := Nat.div_mul_cancel hdvd
      have hn_pos : 1 ≤ q.2 := by
        by_contra h0
        have hq2 : q.2 = 0 := by omega
        rw [hq2, mul_zero] at hmn
        omega
      have hm_pos : 1 ≤ m := by
        by_contra h0
        have hm0 : m = 0 := Nat.lt_one_iff.mp (not_le.mp h0)
        rw [hm0, zero_mul] at hmn
        omega
      have hn_le : q.2 ≤ Y := le_trans (Nat.le_of_dvd hk1 hdvd) hkY
      have hm_le : m ≤ Y := le_trans (Nat.div_le_self q.1 q.2) hkY
      refine ⟨(m, q.2), ?_, ?_⟩
      · refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hm_pos, hm_le⟩,
          mem_Icc.mpr ⟨hn_pos, hn_le⟩⟩, ?_⟩
        dsimp
        omega
      · ext <;> simp [hmn]
    · intro _ _
      rfl
  rw [hbij, sum_sigma]
  unfold psiLog
  refine sum_congr rfl fun k _ ↦ ?_
  dsimp only
  rw [← sum_mul, ArithmeticFunction.vonMangoldt_sum]

/-- Odd-interval sum `I(M) = ∑_{k=1}^M (H(2M / (2k - 1)) - H(2M / (2k)))`. -/
noncomputable def oddIntervalSum (M : ℕ) : ℝ :=
  ∑ k ∈ Icc 1 M,
    (altPotH ((2 * M : ℝ) / (2 * (k : ℝ) - 1)) - altPotH ((2 * M : ℝ) / (2 * (k : ℝ))))

lemma sum_Icc_two_mul_pair (f : ℕ → ℝ) :
    ∀ M : ℕ, ∑ m ∈ Icc 1 (2 * M), f m = ∑ k ∈ Icc 1 M, (f (2 * k - 1) + f (2 * k))
  | 0 => by simp
  | M + 1 => by
    have hL : Icc 1 (2 * (M + 1)) = insert (2 * M + 2) (insert (2 * M + 1) (Icc 1 (2 * M))) := by
      ext x
      simp only [mem_Icc, mem_insert]
      omega
    have hR : Icc 1 (M + 1) = insert (M + 1) (Icc 1 M) := by
      ext x
      simp only [mem_Icc, mem_insert]
      omega
    rw [hL, sum_insert (by simp), sum_insert (by simp), sum_Icc_two_mul_pair f M,
      hR, sum_insert (by simp)]
    have h1 : 2 * (M + 1) - 1 = 2 * M + 1 := by omega
    have h2 : 2 * (M + 1) = 2 * M + 2 := by omega
    rw [h1, h2]
    ring

lemma sum_alt_harmonic_eq_tail :
    ∀ M : ℕ, ∑ k ∈ Icc 1 M, (1 / (2 * (k : ℝ) - 1) - 1 / (2 * (k : ℝ))) =
      ∑ j ∈ Icc (M + 1) (2 * M), (1 : ℝ) / j
  | 0 => by simp
  | M + 1 => by
    have hL : Icc 1 (M + 1) = insert (M + 1) (Icc 1 M) := by
      ext x
      simp only [mem_Icc, mem_insert]
      omega
    rw [hL, sum_insert (by simp), sum_alt_harmonic_eq_tail M]
    have hR1 : insert (M + 1) (Icc (M + 2) (2 * M + 2)) =
        insert (2 * M + 2) (insert (2 * M + 1) (Icc (M + 1) (2 * M))) := by
      ext x
      simp only [mem_Icc, mem_insert]
      omega
    have hsum_R := congrArg (fun S : Finset ℕ ↦ ∑ j ∈ S, (1 : ℝ) / j) hR1
    rw [sum_insert (by simp), sum_insert (by simp), sum_insert (by simp)] at hsum_R
    have hEq : 2 * (M + 1) = 2 * M + 2 := by omega
    rw [show M + 1 + 1 = M + 2 by omega, hEq]
    have hm1_ne : ((M : ℝ) + 1) ≠ 0 := by positivity
    have h2m2_ne : (2 * (M : ℝ) + 2) ≠ 0 := by positivity
    have hcancel : (1 : ℝ) / ((M : ℝ) + 1) - 1 / (2 * (M : ℝ) + 2) =
        1 / (2 * (M : ℝ) + 2) := by
      field_simp [hm1_ne, h2m2_ne]
      ring
    push_cast at hsum_R ⊢
    have hden1 : 2 * ((M : ℝ) + 1) - 1 = 2 * (M : ℝ) + 1 := by ring
    have hden2 : 2 * ((M : ℝ) + 1) = 2 * (M : ℝ) + 2 := by ring
    rw [hden1, hden2]
    linarith [hsum_R, hcancel]

/-- **Closed-Form Divisor-Cancelled Identity for `I(M)` (`docs/LcmCrossings.tex`, Lemma 3):**
For every `M ≥ 1`, `I(M) = (4/3) M ∑_{j=M+1}^{2M} (1 / j) - (Ψ_log(2M) - 2 Ψ_log(M))`. -/
theorem oddIntervalSum_eq_closed {M : ℕ} (hM : 1 ≤ M) :
    oddIntervalSum M =
      4 / 3 * (M : ℝ) * (∑ j ∈ Icc (M + 1) (2 * M), (1 : ℝ) / j) -
        (psiLog (2 * M) - 2 * psiLog M) := by
  have hphi_alt : ∑ k ∈ Icc 1 M,
        (phiPot ((2 * M : ℝ) / (2 * (k : ℝ) - 1)) - phiPot ((2 * M : ℝ) / (2 * (k : ℝ)))) =
      psiLog (2 * M) - 2 * psiLog M := by
    have hfull := sum_phiPot_div_eq_psiLog (Y := 2 * M) (by omega)
    push_cast at hfull
    rw [sum_Icc_two_mul_pair (fun m ↦ phiPot (2 * (M : ℝ) / (m : ℝ))) M] at hfull
    have hcast_odd : ∑ k ∈ Icc 1 M,
          (phiPot (2 * (M : ℝ) / ((2 * k - 1 : ℕ) : ℝ)) +
            phiPot (2 * (M : ℝ) / ((2 * k : ℕ) : ℝ))) =
        (∑ k ∈ Icc 1 M, phiPot (2 * (M : ℝ) / (2 * (k : ℝ) - 1))) +
          ∑ k ∈ Icc 1 M, phiPot ((M : ℝ) / (k : ℝ)) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
      have hsub : ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * k)]
        push_cast
        ring
      have heven : 2 * (M : ℝ) / ((2 * k : ℕ) : ℝ) = (M : ℝ) / (k : ℝ) := by
        push_cast
        have hk_ne : (k : ℝ) ≠ 0 := by positivity
        field_simp [hk_ne]
      rw [hsub, heven]
    rw [hcast_odd, sum_phiPot_div_eq_psiLog hM] at hfull
    have hsplit : ∑ k ∈ Icc 1 M,
          (phiPot ((2 * M : ℝ) / (2 * (k : ℝ) - 1)) - phiPot ((2 * M : ℝ) / (2 * (k : ℝ)))) =
        (∑ k ∈ Icc 1 M, phiPot (2 * (M : ℝ) / (2 * (k : ℝ) - 1))) - psiLog M := by
      rw [sum_sub_distrib, ← sum_phiPot_div_eq_psiLog hM]
      congr 1
      refine sum_congr rfl fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
      have hk_ne : (k : ℝ) ≠ 0 := by positivity
      congr 1
      field_simp [hk_ne]
    linarith [hfull, hsplit]
  unfold oddIntervalSum altPotH
  have hlin : ∑ k ∈ Icc 1 M,
        ((2 / 3 * ((2 * M : ℝ) / (2 * (k : ℝ) - 1) - 1) -
            phiPot ((2 * M : ℝ) / (2 * (k : ℝ) - 1))) -
          (2 / 3 * ((2 * M : ℝ) / (2 * (k : ℝ)) - 1) -
            phiPot ((2 * M : ℝ) / (2 * (k : ℝ))))) =
      4 / 3 * (M : ℝ) * (∑ k ∈ Icc 1 M, (1 / (2 * (k : ℝ) - 1) - 1 / (2 * (k : ℝ)))) -
        ∑ k ∈ Icc 1 M,
          (phiPot ((2 * M : ℝ) / (2 * (k : ℝ) - 1)) - phiPot ((2 * M : ℝ) / (2 * (k : ℝ)))) := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ ↦ by ring
  rw [hlin, sum_alt_harmonic_eq_tail M, hphi_alt]

/-! ## Section 4: Integral-Free Mean-Value Trapezoid Telescoping & Linear Upper Bound -/

lemma le_of_hasDerivAt_nonneg {g g' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ x ∈ Set.Icc a b, HasDerivAt g (g' x) x)
    (hnn : ∀ x ∈ Set.Icc a b, 0 ≤ g' x) :
    g a ≤ g b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · have hcont : ContinuousOn g (Set.Icc a b) :=
      fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt
    have hdo : ∀ x ∈ Set.Ioo a b, HasDerivAt g (g' x) x :=
      fun x hx ↦ hd x ⟨hx.1.le, hx.2.le⟩
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' hlt hcont hdo
    have hc_nn : 0 ≤ g' c := hnn c ⟨hc.1.le, hc.2.le⟩
    have hba : 0 < b - a := sub_pos.mpr hlt
    rw [eq_div_iff hba.ne'] at hslope
    have hprod : 0 ≤ g' c * (b - a) := mul_nonneg hc_nn hba.le
    linarith

/-- **Universal Integral-Free Trapezoid Bound:** On any unit interval `[a, a + 1]`, if `F' = f`,
`f' = f''`, and `A ≤ f'' ≤ B`, then `|(F(a + 1) - F(a)) - (f(a) + f(a + 1)) / 2| ≤ (B - A) / 8`. -/
lemma abs_antideriv_sub_trapezoid_le {F f f' : ℝ → ℝ} {a A B : ℝ}
    (hF : ∀ x ∈ Set.Icc a (a + 1), HasDerivAt F (f x) x)
    (hf : ∀ x ∈ Set.Icc a (a + 1), HasDerivAt f (f' x) x)
    (hAB : ∀ x ∈ Set.Icc a (a + 1), A ≤ f' x ∧ f' x ≤ B) :
    |(F (a + 1) - F a) - (f a + f (a + 1)) / 2| ≤ (B - A) / 8 := by
  let m : ℝ := a + 1 / 2
  have hlin_deriv (C : ℝ) (y : ℝ) : HasDerivAt (fun z ↦ f a + C * (z - a)) C y :=
    hasDerivAt_of_eq ((((hasDerivAt_id y).sub_const a).const_mul C).const_add (f a))
      (fun _ ↦ rfl) (by ring)
  have hf_lo1 : ∀ x ∈ Set.Icc a m, f a + A * (x - a) ≤ f x := by
    intro x hx
    have hx2 : x ≤ a + 1 / 2 := hx.2
    have hle := le_of_hasDerivAt_nonneg hx.1
      (g := fun y ↦ f y - (f a + A * (y - a))) (g' := fun y ↦ f' y - A)
      (fun y hy ↦ (hf y ⟨hy.1, by linarith [hy.2, hx2]⟩).sub (hlin_deriv A y))
      (fun y hy ↦ by
        have := (hAB y ⟨hy.1, by linarith [hy.2, hx2]⟩).1
        linarith)
    simp only [sub_self, mul_zero, add_zero] at hle
    linarith
  have hf_hi1 : ∀ x ∈ Set.Icc a m, f x ≤ f a + B * (x - a) := by
    intro x hx
    have hx2 : x ≤ a + 1 / 2 := hx.2
    have hle := le_of_hasDerivAt_nonneg hx.1
      (g := fun y ↦ (f a + B * (y - a)) - f y) (g' := fun y ↦ B - f' y)
      (fun y hy ↦ (hlin_deriv B y).sub (hf y ⟨hy.1, by linarith [hy.2, hx2]⟩))
      (fun y hy ↦ by
        have := (hAB y ⟨hy.1, by linarith [hy.2, hx2]⟩).2
        linarith)
    simp only [sub_self, mul_zero, add_zero] at hle
    linarith
  have hf_lo2 : ∀ x ∈ Set.Icc m (a + 1), f (a + 1) - B * (a + 1 - x) ≤ f x := by
    intro x hx
    have hx1 : a + 1 / 2 ≤ x := hx.1
    have hle := le_of_hasDerivAt_nonneg hx.2
      (g := fun y ↦ (f a + B * (y - a)) - f y) (g' := fun y ↦ B - f' y)
      (fun y hy ↦ (hlin_deriv B y).sub (hf y ⟨by linarith [hy.1, hx1], hy.2⟩))
      (fun y hy ↦ by
        have := (hAB y ⟨by linarith [hy.1, hx1], hy.2⟩).2
        linarith)
    linarith
  have hf_hi2 : ∀ x ∈ Set.Icc m (a + 1), f x ≤ f (a + 1) - A * (a + 1 - x) := by
    intro x hx
    have hx1 : a + 1 / 2 ≤ x := hx.1
    have hle := le_of_hasDerivAt_nonneg hx.2
      (g := fun y ↦ f y - (f a + A * (y - a))) (g' := fun y ↦ f' y - A)
      (fun y hy ↦ (hf y ⟨by linarith [hy.1, hx1], hy.2⟩).sub (hlin_deriv A y))
      (fun y hy ↦ by
        have := (hAB y ⟨by linarith [hy.1, hx1], hy.2⟩).1
        linarith)
    linarith
  have hquad1 (C : ℝ) (y : ℝ) :
      HasDerivAt (fun z ↦ f a * (z - a) + C / 2 * (z - a) ^ 2) (f a + C * (y - a)) y := by
    have h1 : HasDerivAt (fun z ↦ f a * (z - a)) (f a) y :=
      hasDerivAt_of_eq (((hasDerivAt_id y).sub_const a).const_mul (f a)) (fun _ ↦ rfl) (by ring)
    have h2 : HasDerivAt (fun z ↦ C / 2 * (z - a) ^ 2) (C * (y - a)) y :=
      hasDerivAt_of_eq ((((hasDerivAt_id y).sub_const a).pow 2).const_mul (C / 2))
        (fun _ ↦ rfl) (by dsimp; ring)
    exact hasDerivAt_of_eq (h1.add h2) (fun _ ↦ rfl) rfl
  have hquad2 (C : ℝ) (y : ℝ) :
      HasDerivAt (fun z ↦ f (a + 1) * (z - (a + 1)) + C / 2 * (a + 1 - z) ^ 2)
        (f (a + 1) - C * (a + 1 - y)) y := by
    have h1 : HasDerivAt (fun z ↦ f (a + 1) * (z - (a + 1))) (f (a + 1)) y :=
      hasDerivAt_of_eq (((hasDerivAt_id y).sub_const (a + 1)).const_mul (f (a + 1)))
        (fun _ ↦ rfl) (by ring)
    have hsub : HasDerivAt (fun z ↦ a + 1 - z) (-1) y :=
      hasDerivAt_of_eq ((hasDerivAt_const y (a + 1)).sub (hasDerivAt_id y))
        (fun _ ↦ rfl) (by ring)
    have h2 : HasDerivAt (fun z ↦ C / 2 * (a + 1 - z) ^ 2) (-(C * (a + 1 - y))) y :=
      hasDerivAt_of_eq ((hsub.pow 2).const_mul (C / 2))
        (fun _ ↦ rfl) (by dsimp; ring)
    exact hasDerivAt_of_eq (h1.add h2) (fun _ ↦ rfl) (by ring)
  have ham : a ≤ m := by dsimp [m]; linarith
  have hm1 : m ≤ a + 1 := by dsimp [m]; linarith
  have hF_lo1 := le_of_hasDerivAt_nonneg ham
    (g := fun z ↦ F z - (f a * (z - a) + A / 2 * (z - a) ^ 2))
    (g' := fun z ↦ f z - (f a + A * (z - a)))
    (fun z hz ↦ (hF z ⟨hz.1, le_trans hz.2 hm1⟩).sub (hquad1 A z))
    (fun z hz ↦ sub_nonneg.mpr (hf_lo1 z hz))
  have hF_hi1 := le_of_hasDerivAt_nonneg ham
    (g := fun z ↦ (f a * (z - a) + B / 2 * (z - a) ^ 2) - F z)
    (g' := fun z ↦ (f a + B * (z - a)) - f z)
    (fun z hz ↦ (hquad1 B z).sub (hF z ⟨hz.1, le_trans hz.2 hm1⟩))
    (fun z hz ↦ sub_nonneg.mpr (hf_hi1 z hz))
  have hF_lo2 := le_of_hasDerivAt_nonneg hm1
    (g := fun z ↦ F z - (f (a + 1) * (z - (a + 1)) + B / 2 * (a + 1 - z) ^ 2))
    (g' := fun z ↦ f z - (f (a + 1) - B * (a + 1 - z)))
    (fun z hz ↦ (hF z ⟨le_trans ham hz.1, hz.2⟩).sub (hquad2 B z))
    (fun z hz ↦ sub_nonneg.mpr (hf_lo2 z hz))
  have hF_hi2 := le_of_hasDerivAt_nonneg hm1
    (g := fun z ↦ (f (a + 1) * (z - (a + 1)) + A / 2 * (a + 1 - z) ^ 2) - F z)
    (g' := fun z ↦ (f (a + 1) - A * (a + 1 - z)) - f z)
    (fun z hz ↦ (hquad2 A z).sub (hF z ⟨le_trans ham hz.1, hz.2⟩))
    (fun z hz ↦ sub_nonneg.mpr (hf_hi2 z hz))
  dsimp [m] at hF_lo1 hF_hi1 hF_lo2 hF_hi2
  rw [abs_le]
  constructor <;> linarith

lemma sum_trapezoid_Ico (f : ℝ → ℝ) {k₀ : ℕ} :
    ∀ {Y : ℕ}, k₀ ≤ Y →
      ∑ k ∈ Ico k₀ Y, (f k + f (k + 1 : ℕ)) / 2 =
        (∑ k ∈ Icc k₀ Y, f k) - (f k₀ + f Y) / 2
  | Y, hk => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    clear hk
    induction d with
    | zero => simp
    | succ d ih =>
      have hIco : Ico k₀ (k₀ + (d + 1)) = insert (k₀ + d) (Ico k₀ (k₀ + d)) := by
        ext x
        simp only [mem_Ico, mem_insert]
        omega
      have hIcc : Icc k₀ (k₀ + (d + 1)) = insert (k₀ + (d + 1)) (Icc k₀ (k₀ + d)) := by
        ext x
        simp only [mem_Icc, mem_insert]
        omega
      rw [hIco, hIcc, sum_insert (by simp), sum_insert (by simp), ih]
      have hsucc : k₀ + d + 1 = k₀ + (d + 1) := by omega
      rw [hsucc]
      ring

lemma sum_telescoping_Ico (g : ℕ → ℝ) {k₀ : ℕ} :
    ∀ {Y : ℕ}, k₀ ≤ Y → ∑ k ∈ Ico k₀ Y, (g (k + 1) - g k) = g Y - g k₀
  | Y, hk => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    clear hk
    induction d with
    | zero => simp
    | succ d ih =>
      have hIco : Ico k₀ (k₀ + (d + 1)) = insert (k₀ + d) (Ico k₀ (k₀ + d)) := by
        ext x
        simp only [mem_Ico, mem_insert]
        omega
      rw [hIco, sum_insert (by simp), ih]
      have hsucc : k₀ + d + 1 = k₀ + (d + 1) := by omega
      rw [hsucc]
      ring

lemma abs_sum_sub_antideriv_of_deriv_mono {F f f' : ℝ → ℝ} {k₀ Y : ℕ} (hkY : k₀ ≤ Y)
    (hF : ∀ x ∈ Set.Icc (k₀ : ℝ) (Y : ℝ), HasDerivAt F (f x) x)
    (hf : ∀ x ∈ Set.Icc (k₀ : ℝ) (Y : ℝ), HasDerivAt f (f' x) x)
    (hmono : ∀ x y, (k₀ : ℝ) ≤ x → x ≤ y → y ≤ (Y : ℝ) → f' x ≤ f' y) :
    |(∑ k ∈ Icc k₀ Y, f k) - ((F Y - F k₀) + (f k₀ + f Y) / 2)| ≤
      (f' Y - f' k₀) / 8 := by
  have heq : (∑ k ∈ Icc k₀ Y, f k) - ((F Y - F k₀) + (f k₀ + f Y) / 2) =
      -(∑ k ∈ Ico k₀ Y, ((F ((k + 1 : ℕ) : ℝ) - F k) - (f k + f ((k + 1 : ℕ) : ℝ)) / 2)) := by
    rw [sum_sub_distrib, sum_telescoping_Ico (fun k ↦ F k) hkY, sum_trapezoid_Ico f hkY]
    ring
  rw [heq, abs_neg]
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  have hbound : ∑ k ∈ Ico k₀ Y,
        |(F ((k + 1 : ℕ) : ℝ) - F k) - (f k + f ((k + 1 : ℕ) : ℝ)) / 2| ≤
      ∑ k ∈ Ico k₀ Y, (f' ((k + 1 : ℕ) : ℝ) - f' k) / 8 := by
    refine sum_le_sum fun k hk ↦ ?_
    obtain ⟨hk0, hk1⟩ := mem_Ico.mp hk
    have hk_lo : (k₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
    have hk_hi : (k : ℝ) + 1 ≤ (Y : ℝ) := by exact_mod_cast hk1
    have hstep := abs_antideriv_sub_trapezoid_le
      (F := F) (f := f) (f' := f') (a := (k : ℝ)) (A := f' k) (B := f' ((k + 1 : ℕ) : ℝ))
      (fun x hx ↦ hF x ⟨le_trans hk_lo hx.1, le_trans hx.2 hk_hi⟩)
      (fun x hx ↦ hf x ⟨le_trans hk_lo hx.1, le_trans hx.2 hk_hi⟩)
      (fun x hx ↦ ⟨hmono k x hk_lo hx.1 (le_trans hx.2 hk_hi),
        by
          push_cast
          exact hmono x (k + 1 : ℝ) (le_trans hk_lo hx.1) hx.2 hk_hi⟩)
    simpa [Nat.cast_add, Nat.cast_one] using hstep
  refine le_trans hbound ?_
  rw [← sum_div, sum_telescoping_Ico (fun k ↦ f' k) hkY]

lemma abs_sum_sub_antideriv_of_deriv_anti {F f f' : ℝ → ℝ} {k₀ Y : ℕ} (hkY : k₀ ≤ Y)
    (hF : ∀ x ∈ Set.Icc (k₀ : ℝ) (Y : ℝ), HasDerivAt F (f x) x)
    (hf : ∀ x ∈ Set.Icc (k₀ : ℝ) (Y : ℝ), HasDerivAt f (f' x) x)
    (hanti : ∀ x y, (k₀ : ℝ) ≤ x → x ≤ y → y ≤ (Y : ℝ) → f' y ≤ f' x) :
    |(∑ k ∈ Icc k₀ Y, f k) - ((F Y - F k₀) + (f k₀ + f Y) / 2)| ≤
      (f' k₀ - f' Y) / 8 := by
  have hneg := abs_sum_sub_antideriv_of_deriv_mono
    (F := fun x ↦ -F x) (f := fun x ↦ -f x) (f' := fun x ↦ -f' x) hkY
    (fun x hx ↦ (hF x hx).neg) (fun x hx ↦ (hf x hx).neg)
    (fun x y h1 h2 h3 ↦ neg_le_neg (hanti x y h1 h2 h3))
  rw [sum_neg_distrib] at hneg
  have hrew : (-∑ k ∈ Icc k₀ Y, f k) - (-F Y - -F k₀ + (-f k₀ + -f Y) / 2) =
      -((∑ k ∈ Icc k₀ Y, f k) - ((F Y - F k₀) + (f k₀ + f Y) / 2)) := by ring
  rw [hrew, abs_neg] at hneg
  linarith

lemma harmonic_tail_bound {M : ℕ} (hM : 1 ≤ M) :
    |4 / 3 * (M : ℝ) * (∑ j ∈ Icc (M + 1) (2 * M), (1 : ℝ) / j) -
        4 / 3 * (M : ℝ) * Real.log 2| ≤ 1 / 2 := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have htrap := abs_sum_sub_antideriv_of_deriv_mono
    (F := Real.log) (f := fun x : ℝ ↦ x⁻¹) (f' := fun x : ℝ ↦ -(x ^ 2)⁻¹)
    (k₀ := M) (Y := 2 * M) (by omega)
    (fun x hx ↦ Real.hasDerivAt_log (lt_of_lt_of_le hM_pos hx.1).ne')
    (fun x hx ↦ by
      have hx_pos : 0 < x := lt_of_lt_of_le hM_pos hx.1
      exact hasDerivAt_of_eq ((hasDerivAt_id x).inv hx_pos.ne') (fun _ ↦ rfl)
        (by dsimp; field_simp [hx_pos.ne']))
    (fun x y hx hxy _ ↦ by
      have hx_pos : 0 < x := lt_of_lt_of_le hM_pos hx
      have hsq : x ^ 2 ≤ y ^ 2 := by nlinarith
      exact neg_le_neg (inv_anti₀ (sq_pos_of_pos hx_pos) hsq))
  have hIcc : Icc M (2 * M) = insert M (Icc (M + 1) (2 * M)) := by
    ext x
    simp only [mem_Icc, mem_insert]
    omega
  rw [hIcc, sum_insert (by simp)] at htrap
  have hlog2 : Real.log ((2 * M : ℕ) : ℝ) - Real.log (M : ℝ) = Real.log 2 := by
    push_cast
    rw [Real.log_mul (by norm_num) hM_pos.ne']
    ring
  rw [hlog2] at htrap
  have hsum_conv : ∑ k ∈ Icc (M + 1) (2 * M), ((k : ℝ)⁻¹ : ℝ) =
      ∑ j ∈ Icc (M + 1) (2 * M), (1 : ℝ) / j := by
    refine sum_congr rfl fun j _ ↦ (one_div (j : ℝ)).symm
  rw [hsum_conv] at htrap
  push_cast at htrap
  have herr_pos : (-((2 * (M : ℝ)) ^ 2)⁻¹ - -((M : ℝ) ^ 2)⁻¹) / 8 =
      3 / (32 * (M : ℝ) ^ 2) := by
    field_simp [hM_pos.ne']
    ring
  have hend : (M : ℝ)⁻¹ - ((M : ℝ)⁻¹ + (2 * (M : ℝ))⁻¹) / 2 = 1 / (4 * (M : ℝ)) := by
    field_simp [hM_pos.ne']
    ring
  rw [herr_pos] at htrap
  have hdiff : |(∑ j ∈ Icc (M + 1) (2 * M), (1 : ℝ) / j) - Real.log 2| ≤
      1 / (4 * (M : ℝ)) + 3 / (32 * (M : ℝ) ^ 2) := by
    have htri : |(∑ j ∈ Icc (M + 1) (2 * M), (1 : ℝ) / j) - Real.log 2| ≤
        |((M : ℝ)⁻¹ + ∑ j ∈ Icc (M + 1) (2 * M), (1 : ℝ) / j) -
            (Real.log 2 + ((M : ℝ)⁻¹ + (2 * (M : ℝ))⁻¹) / 2)| +
          |(M : ℝ)⁻¹ - ((M : ℝ)⁻¹ + (2 * (M : ℝ))⁻¹) / 2| := by
      have hid : (∑ j ∈ Icc (M + 1) (2 * M), (1 : ℝ) / j) - Real.log 2 =
          (((M : ℝ)⁻¹ + ∑ j ∈ Icc (M + 1) (2 * M), (1 : ℝ) / j) -
              (Real.log 2 + ((M : ℝ)⁻¹ + (2 * (M : ℝ))⁻¹) / 2)) -
            ((M : ℝ)⁻¹ - ((M : ℝ)⁻¹ + (2 * (M : ℝ))⁻¹) / 2) := by ring
      rw [hid]
      exact abs_sub _ _
    have habs_end : |(M : ℝ)⁻¹ - ((M : ℝ)⁻¹ + (2 * (M : ℝ))⁻¹) / 2| = 1 / (4 * (M : ℝ)) := by
      rw [hend, abs_of_pos (by positivity)]
    linarith [htri, htrap, habs_end]
  have hmul : |4 / 3 * (M : ℝ) * (∑ j ∈ Icc (M + 1) (2 * M), (1 : ℝ) / j) -
      4 / 3 * (M : ℝ) * Real.log 2| ≤
      4 / 3 * (M : ℝ) * (1 / (4 * (M : ℝ)) + 3 / (32 * (M : ℝ) ^ 2)) := by
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 / 3 * (M : ℝ))]
    exact mul_le_mul_of_nonneg_left hdiff (by positivity)
  have hsimp : 4 / 3 * (M : ℝ) * (1 / (4 * (M : ℝ)) + 3 / (32 * (M : ℝ) ^ 2)) =
      1 / 3 + 1 / (8 * (M : ℝ)) := by
    field_simp [hM_pos.ne']
    ring
  have h1M : 1 / (8 * (M : ℝ)) ≤ 1 / 8 := by
    have : (8 : ℝ) ≤ 8 * (M : ℝ) := by
      have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      linarith
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) this
  linarith [hmul, hsimp, h1M]

lemma sum_log_trapezoid_bound {Y : ℕ} (hY : 1 ≤ Y) :
    |(∑ k ∈ Icc 1 Y, Real.log k) -
        ((Y : ℝ) * Real.log Y - (Y : ℝ) + 1 + 1 / 2 * Real.log Y)| ≤ 1 / 8 := by
  have htrap := abs_sum_sub_antideriv_of_deriv_anti
    (F := fun x : ℝ ↦ x * Real.log x - x) (f := Real.log) (f' := fun x : ℝ ↦ x⁻¹)
    (k₀ := 1) (Y := Y) hY
    (fun x hx ↦ by
      have hx1 : (1 : ℝ) ≤ x := by simpa using hx.1
      have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
      have h1 := (hasDerivAt_id x).mul (Real.hasDerivAt_log hx_pos.ne')
      have h2 := h1.sub (hasDerivAt_id x)
      refine hasDerivAt_of_eq h2 (fun _ ↦ rfl) ?_
      dsimp
      field_simp [hx_pos.ne']
      ring)
    (fun x hx ↦ by
      have hx1 : (1 : ℝ) ≤ x := by simpa using hx.1
      exact Real.hasDerivAt_log (lt_of_lt_of_le zero_lt_one hx1).ne')
    (fun x y hx hxy _ ↦ by
      have hx1 : (1 : ℝ) ≤ x := by simpa using hx
      exact inv_anti₀ (lt_of_lt_of_le zero_lt_one hx1) hxy)
  simp only [Nat.cast_one, Real.log_one, mul_zero, zero_sub, sub_neg_eq_add, zero_add] at htrap
  have herr : ((1 : ℝ)⁻¹ - (Y : ℝ)⁻¹) / 8 ≤ 1 / 8 := by
    have : 0 ≤ (Y : ℝ)⁻¹ := by positivity
    linarith
  have hrew : (Y : ℝ) * Real.log Y - (Y : ℝ) + 1 + Real.log Y / 2 =
      (Y : ℝ) * Real.log Y - (Y : ℝ) + 1 + 1 / 2 * Real.log Y := by ring
  rw [hrew] at htrap
  exact le_trans htrap herr

lemma sum_log_sq_trapezoid_bound {Y : ℕ} (hY : 3 ≤ Y) :
    |(∑ k ∈ Icc 1 Y, (Real.log k) ^ 2) -
        ((Y : ℝ) * (Real.log Y) ^ 2 - 2 * (Y : ℝ) * Real.log Y + 2 * (Y : ℝ) - 2 +
          1 / 2 * (Real.log Y) ^ 2)| ≤ 3 / 4 := by
  have htrap := abs_sum_sub_antideriv_of_deriv_anti
    (F := fun x : ℝ ↦ x * (Real.log x) ^ 2 - 2 * x * Real.log x + 2 * x)
    (f := fun x : ℝ ↦ (Real.log x) ^ 2)
    (f' := fun x : ℝ ↦ 2 * Real.log x / x)
    (k₀ := 3) (Y := Y) hY
    (fun x hx ↦ by
      have hx3 : (3 : ℝ) ≤ x := by simpa using hx.1
      have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3) hx3
      have hlog := Real.hasDerivAt_log hx_pos.ne'
      have h1 := (hasDerivAt_id x).mul (hlog.pow 2)
      have h2 := ((hasDerivAt_id x).const_mul (2 : ℝ)).mul hlog
      have h3 := (hasDerivAt_id x).const_mul (2 : ℝ)
      refine hasDerivAt_of_eq ((h1.sub h2).add h3) (fun _ ↦ rfl) ?_
      dsimp
      field_simp [hx_pos.ne']
      ring)
    (fun x hx ↦ by
      have hx3 : (3 : ℝ) ≤ x := by simpa using hx.1
      have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3) hx3
      refine hasDerivAt_of_eq ((Real.hasDerivAt_log hx_pos.ne').pow 2) (fun _ ↦ rfl) ?_
      dsimp
      field_simp [hx_pos.ne'])
    (fun x y hx hxy _ ↦ by
      have hx3 : (3 : ℝ) ≤ x := by simpa using hx
      have hle := le_of_hasDerivAt_nonneg hxy
        (g := fun z : ℝ ↦ -(2 * Real.log z / z))
        (g' := fun z : ℝ ↦ 2 * (Real.log z - 1) / z ^ 2)
        (fun z hz ↦ by
          have hz_pos : 0 < z := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3) (le_trans hx3 hz.1)
          have hq := (((Real.hasDerivAt_log hz_pos.ne').const_mul 2).div
            (hasDerivAt_id z) hz_pos.ne').neg
          refine hasDerivAt_of_eq hq (fun _ ↦ rfl) ?_
          dsimp
          field_simp [hz_pos.ne']
          ring)
        (fun z hz ↦ by
          have hz3 : (3 : ℝ) ≤ z := le_trans hx3 hz.1
          have hlog3 : (1 : ℝ) < Real.log z :=
            lt_of_lt_of_le one_lt_log_three (Real.log_le_log (by norm_num) hz3)
          have hnum : 0 ≤ 2 * (Real.log z - 1) := by linarith
          exact div_nonneg hnum (sq_nonneg z))
      linarith)
  have hsplit : Icc 1 Y = insert 1 (insert 2 (Icc 3 Y)) := by
    ext k
    simp only [mem_Icc, mem_insert]
    omega
  rw [hsplit, sum_insert (by simp), sum_insert (by simp)]
  simp only [Nat.cast_one, Real.log_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_add, Nat.cast_ofNat] at htrap ⊢
  have herr : (2 * Real.log 3 / 3 - 2 * Real.log Y / (Y : ℝ)) / 8 ≤ 1 / 8 := by
    have hY_nn : 0 ≤ 2 * Real.log Y / (Y : ℝ) := by
      refine div_nonneg (mul_nonneg (by norm_num) ?_) (by positivity)
      exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Y))
    linarith [log_three_lt_five_quarters, hY_nn]
  have hbase : |(Real.log 2) ^ 2 - 5 / 2 * (Real.log 3) ^ 2 + 6 * Real.log 3 - 4| ≤ 1 / 2 := by
    have hsq_id : (Real.log 2) ^ 2 - 5 / 2 * (Real.log 3) ^ 2 + 6 * Real.log 3 - 4 =
        (Real.log 2) ^ 2 - 5 / 2 * (Real.log 3 - 6 / 5) ^ 2 - 2 / 5 := by ring
    rw [hsq_id, abs_le]
    have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hl2_hi : Real.log 2 < 3 / 4 := log_two_lt_three_quarters
    have hl3_lo : 1 < Real.log 3 := one_lt_log_three
    have hl3_hi : Real.log 3 < 5 / 4 := log_three_lt_five_quarters
    have hsq3 : (Real.log 3 - 6 / 5) ^ 2 ≤ (1 / 5 : ℝ) ^ 2 := by nlinarith
    have hsq2 : (Real.log 2) ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by nlinarith
    constructor <;> nlinarith [sq_nonneg (Real.log 2), sq_nonneg (Real.log 3 - 6 / 5)]
  have hid : ((Real.log 2) ^ 2 + ∑ k ∈ Icc 3 Y, (Real.log k) ^ 2) -
      ((Y : ℝ) * (Real.log Y) ^ 2 - 2 * (Y : ℝ) * Real.log Y + 2 * (Y : ℝ) - 2 +
        1 / 2 * (Real.log Y) ^ 2) =
      ((∑ k ∈ Icc 3 Y, (Real.log k) ^ 2) -
        (((Y : ℝ) * (Real.log Y) ^ 2 - 2 * (Y : ℝ) * Real.log Y + 2 * (Y : ℝ) -
          (3 * (Real.log 3) ^ 2 - 2 * 3 * Real.log 3 + 2 * 3)) +
            ((Real.log 3) ^ 2 + (Real.log Y) ^ 2) / 2)) +
        ((Real.log 2) ^ 2 - 5 / 2 * (Real.log 3) ^ 2 + 6 * Real.log 3 - 4) := by ring
  rw [hid]
  linarith [abs_add_le
    ((∑ k ∈ Icc 3 Y, (Real.log k) ^ 2) -
      (((Y : ℝ) * (Real.log Y) ^ 2 - 2 * (Y : ℝ) * Real.log Y + 2 * (Y : ℝ) -
        (3 * (Real.log 3) ^ 2 - 2 * 3 * Real.log 3 + 2 * 3)) +
          ((Real.log 3) ^ 2 + (Real.log Y) ^ 2) / 2))
    ((Real.log 2) ^ 2 - 5 / 2 * (Real.log 3) ^ 2 + 6 * Real.log 3 - 4),
    htrap, herr, hbase]

lemma sum_sq_mul_log_trapezoid_bound {Y : ℕ} (hY : 10 ≤ Y) :
    |1 / (2 * (Y : ℝ) ^ 2) * (∑ k ∈ Icc 1 Y, (k : ℝ) ^ 2 * Real.log k) -
        ((Y : ℝ) / 6 * Real.log Y - (Y : ℝ) / 18 + 1 / 4 * Real.log Y)| ≤ 1 / 4 := by
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by positivity
  have htrap := abs_sum_sub_antideriv_of_deriv_mono
    (F := fun x : ℝ ↦ x ^ 3 / 3 * Real.log x - x ^ 3 / 9)
    (f := fun x : ℝ ↦ x ^ 2 * Real.log x)
    (f' := fun x : ℝ ↦ 2 * x * Real.log x + x)
    (k₀ := 1) (Y := Y) (by omega)
    (fun x hx ↦ by
      have hx1 : (1 : ℝ) ≤ x := by simpa using hx.1
      have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
      have h1 := (((hasDerivAt_pow 3 x).div_const 3).mul (Real.hasDerivAt_log hx_pos.ne'))
      have h2 := (hasDerivAt_pow 3 x).div_const 9
      refine hasDerivAt_of_eq (h1.sub h2) (fun _ ↦ rfl) ?_
      dsimp
      field_simp [hx_pos.ne']
      ring)
    (fun x hx ↦ by
      have hx1 : (1 : ℝ) ≤ x := by simpa using hx.1
      have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
      have h1 := (hasDerivAt_pow 2 x).mul (Real.hasDerivAt_log hx_pos.ne')
      refine hasDerivAt_of_eq h1 (fun _ ↦ rfl) ?_
      dsimp
      field_simp [hx_pos.ne'])
    (fun x y hx hxy _ ↦ by
      have hx1 : (1 : ℝ) ≤ x := by simpa using hx
      have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx1
      have hlog_le : Real.log x ≤ Real.log y := Real.log_le_log (by linarith) hxy
      nlinarith)
  simp only [Nat.cast_one, one_pow, Real.log_one, mul_zero, zero_sub, sub_neg_eq_add,
    mul_one, zero_add] at htrap
  have hdiv : |1 / (2 * (Y : ℝ) ^ 2) * (∑ k ∈ Icc 1 Y, (k : ℝ) ^ 2 * Real.log k) -
      1 / (2 * (Y : ℝ) ^ 2) *
        ((Y : ℝ) ^ 3 / 3 * Real.log Y - (Y : ℝ) ^ 3 / 9 + 1 / 9 +
          (Y : ℝ) ^ 2 * Real.log Y / 2)| ≤
      1 / (2 * (Y : ℝ) ^ 2) * ((2 * (Y : ℝ) * Real.log Y + (Y : ℝ) - 1) / 8) := by
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * (Y : ℝ) ^ 2))]
    exact mul_le_mul_of_nonneg_left htrap (by positivity)
  have halg : 1 / (2 * (Y : ℝ) ^ 2) *
      ((Y : ℝ) ^ 3 / 3 * Real.log Y - (Y : ℝ) ^ 3 / 9 + 1 / 9 +
        (Y : ℝ) ^ 2 * Real.log Y / 2) =
      ((Y : ℝ) / 6 * Real.log Y - (Y : ℝ) / 18 + 1 / 4 * Real.log Y) +
        1 / (18 * (Y : ℝ) ^ 2) := by
    field_simp [hY_pos.ne']
    ring
  rw [halg] at hdiv
  have hlogY : Real.log Y ≤ (Y : ℝ) - 1 := Real.log_le_sub_one_of_pos hY_pos
  have hY10 : (10 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
  have herr1 : 1 / (2 * (Y : ℝ) ^ 2) * ((2 * (Y : ℝ) * Real.log Y + (Y : ℝ) - 1) / 8) ≤
      1 / 8 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    have : 2 * (Y : ℝ) * Real.log Y + (Y : ℝ) - 1 ≤ 2 * (Y : ℝ) ^ 2 := by nlinarith
    linarith
  have herr2 : |1 / (18 * (Y : ℝ) ^ 2)| ≤ 1 / 8 := by
    rw [abs_of_pos (by positivity)]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have htri : |1 / (2 * (Y : ℝ) ^ 2) * (∑ k ∈ Icc 1 Y, (k : ℝ) ^ 2 * Real.log k) -
      ((Y : ℝ) / 6 * Real.log Y - (Y : ℝ) / 18 + 1 / 4 * Real.log Y)| ≤
      |1 / (2 * (Y : ℝ) ^ 2) * (∑ k ∈ Icc 1 Y, (k : ℝ) ^ 2 * Real.log k) -
        (((Y : ℝ) / 6 * Real.log Y - (Y : ℝ) / 18 + 1 / 4 * Real.log Y) +
          1 / (18 * (Y : ℝ) ^ 2))| + |1 / (18 * (Y : ℝ) ^ 2)| := by
    have hid : 1 / (2 * (Y : ℝ) ^ 2) * (∑ k ∈ Icc 1 Y, (k : ℝ) ^ 2 * Real.log k) -
        ((Y : ℝ) / 6 * Real.log Y - (Y : ℝ) / 18 + 1 / 4 * Real.log Y) =
      (1 / (2 * (Y : ℝ) ^ 2) * (∑ k ∈ Icc 1 Y, (k : ℝ) ^ 2 * Real.log k) -
        (((Y : ℝ) / 6 * Real.log Y - (Y : ℝ) / 18 + 1 / 4 * Real.log Y) +
          1 / (18 * (Y : ℝ) ^ 2))) + 1 / (18 * (Y : ℝ) ^ 2) := by ring
    rw [hid]
    exact abs_add_le _ _
  linarith [htri, hdiv, herr1, herr2]

lemma psiLog_approx_bound {Y : ℕ} (hY : 10 ≤ Y) :
    |psiLog Y - (2 / 3 * (Y : ℝ) * Real.log Y - 14 / 9 * (Y : ℝ) + Real.log Y + 3 / 2)| ≤
      1 / 8 * Real.log Y + 1 := by
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by positivity
  have hdecomp : psiLog Y =
      (Real.log Y - 1 / 2) * (∑ k ∈ Icc 1 Y, Real.log k) -
        (∑ k ∈ Icc 1 Y, (Real.log k) ^ 2) +
        1 / (2 * (Y : ℝ) ^ 2) * (∑ k ∈ Icc 1 Y, (k : ℝ) ^ 2 * Real.log k) := by
    unfold psiLog
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun k hk ↦ ?_
    obtain ⟨hk1, hkY⟩ := mem_Icc.mp hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    by_cases hkeq : k = Y
    · subst hkeq
      rw [phiKernel_of_le le_rfl]
      field_simp [hk_pos.ne']
      ring
    · have hlt : (k : ℝ) < (Y : ℝ) := by exact_mod_cast lt_of_le_of_ne hkY hkeq
      rw [phiKernel_of_not_le (not_le.mpr hlt), Real.log_div hY_pos.ne' hk_pos.ne']
      ring
  rw [hdecomp]
  let E₁ := (∑ k ∈ Icc 1 Y, Real.log k) -
    ((Y : ℝ) * Real.log Y - (Y : ℝ) + 1 + 1 / 2 * Real.log Y)
  let E₂ := (∑ k ∈ Icc 1 Y, (Real.log k) ^ 2) -
    ((Y : ℝ) * (Real.log Y) ^ 2 - 2 * (Y : ℝ) * Real.log Y + 2 * (Y : ℝ) - 2 +
      1 / 2 * (Real.log Y) ^ 2)
  let E₃ := 1 / (2 * (Y : ℝ) ^ 2) * (∑ k ∈ Icc 1 Y, (k : ℝ) ^ 2 * Real.log k) -
    ((Y : ℝ) / 6 * Real.log Y - (Y : ℝ) / 18 + 1 / 4 * Real.log Y)
  have hid : ((Real.log Y - 1 / 2) * (∑ k ∈ Icc 1 Y, Real.log k) -
        (∑ k ∈ Icc 1 Y, (Real.log k) ^ 2) +
        1 / (2 * (Y : ℝ) ^ 2) * (∑ k ∈ Icc 1 Y, (k : ℝ) ^ 2 * Real.log k)) -
      (2 / 3 * (Y : ℝ) * Real.log Y - 14 / 9 * (Y : ℝ) + Real.log Y + 3 / 2) =
      (Real.log Y - 1 / 2) * E₁ - E₂ + E₃ := by
    dsimp [E₁, E₂, E₃]
    ring
  rw [hid]
  have hlogY_gt : 1 < Real.log Y :=
    lt_of_lt_of_le one_lt_log_three
      (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ Y)))
  have h1 : |(Real.log Y - 1 / 2) * E₁| ≤ 1 / 8 * Real.log Y := by
    rw [abs_mul, abs_of_pos (by linarith)]
    have hb1 := sum_log_trapezoid_bound (Y := Y) (by omega)
    dsimp [E₁] at hb1 ⊢
    nlinarith
  have h2 : |E₂| ≤ 3 / 4 := sum_log_sq_trapezoid_bound (Y := Y) (by omega)
  have h3 : |E₃| ≤ 1 / 4 := sum_sq_mul_log_trapezoid_bound hY
  have htri1 := abs_add_le ((Real.log Y - 1 / 2) * E₁ - E₂) E₃
  have htri2 := abs_sub ((Real.log Y - 1 / 2) * E₁) E₂
  linarith

/-- **Explicit Linear Upper Bound on `I(32 N^2)`:** For every integer `N ≥ 9`,
`oddIntervalSum (32 * N ^ 2) ≤ N + 51 / 4`. -/
theorem oddIntervalSum_upper_linear {N : ℕ} (hN : 9 ≤ N) :
    oddIntervalSum (32 * N ^ 2) ≤ (N : ℝ) + 51 / 4 := by
  let M : ℕ := 32 * N ^ 2
  have hM10 : 10 ≤ M := by dsimp [M]; nlinarith
  have h2M10 : 10 ≤ 2 * M := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hh := (abs_le.mp (harmonic_tail_bound (M := M) (by omega))).2
  have hp2 := (abs_le.mp (psiLog_approx_bound h2M10)).1
  have hp1 := (abs_le.mp (psiLog_approx_bound hM10)).2
  have hlog2M : Real.log ((2 * M : ℕ) : ℝ) = Real.log 2 + Real.log M := by
    push_cast
    exact Real.log_mul (by norm_num) hM_pos.ne'
  rw [hlog2M] at hp2
  push_cast at hp2
  have hcomb : oddIntervalSum M ≤ 3 / 2 * Real.log M + 6 := by
    rw [oddIntervalSum_eq_closed (M := M) (by omega)]
    have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hl2_hi : Real.log 2 < 3 / 4 := log_two_lt_three_quarters
    have hlogM_nn : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))
    linarith [hh, hp2, hp1]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlogN : Real.log N ≤ (N : ℝ) / 3 + 1 / 4 := by
    have hsub := Real.log_le_sub_one_of_pos (div_pos hN_pos (by norm_num : (0 : ℝ) < 3))
    rw [Real.log_div hN_pos.ne' (by norm_num)] at hsub
    linarith [log_three_lt_five_quarters]
  have hlogM_bound : Real.log M ≤ 2 / 3 * (N : ℝ) + 9 / 2 := by
    have hM_le : (M : ℝ) ≤ (6 * (N : ℝ)) ^ 2 := by
      dsimp [M]
      push_cast
      nlinarith
    have h1 : Real.log M ≤ Real.log ((6 * (N : ℝ)) ^ 2) :=
      Real.log_le_log hM_pos hM_le
    rw [Real.log_pow, show (6 * (N : ℝ)) = 2 * 3 * (N : ℝ) by ring,
      Real.log_mul (by norm_num) hN_pos.ne', Real.log_mul (by norm_num) (by norm_num)] at h1
    push_cast at h1
    linarith [h1, log_two_lt_three_quarters, log_three_lt_five_quarters, hlogN]
  linarith [hcomb, hlogM_bound]

/-! ## Section 5: Lower Bound Under Failure & Unconditional Prime-Power Crossing Theorems -/

lemma sum_clamped_odd_intervals_le (N_real X_real : ℝ) :
    ∀ {m : ℕ}, 2 ≤ m → (2 * (m : ℝ)) ≤ X_real → 1 ≤ N_real →
      ∑ k ∈ Icc 2 m,
        (min N_real (X_real / (2 * (k : ℝ) - 1)) - min N_real (X_real / (2 * (k : ℝ)))) ≤
          N_real - min N_real (X_real / (2 * (m : ℝ))) := by
  intro m hm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction d with
  | zero =>
    intro _ _
    simp only [Nat.add_zero, Icc_self, sum_singleton]
    have hle : min N_real (X_real / (2 * (2 : ℝ) - 1)) ≤ N_real := min_le_left _ _
    linarith
  | succ d ih =>
    intro hX hN1
    have hIcc : Icc 2 (2 + (d + 1)) = insert (2 + (d + 1)) (Icc 2 (2 + d)) := by
      ext x
      simp only [mem_Icc, mem_insert]
      omega
    rw [hIcc, sum_insert (by simp)]
    have hX_pos : 0 < X_real := by
      have : (0 : ℝ) < 2 * ((2 + (d + 1) : ℕ) : ℝ) := by positivity
      linarith
    have hih := ih (by push_cast at hX ⊢; linarith) hN1
    have hgap : X_real / (2 * ((2 + (d + 1) : ℕ) : ℝ) - 1) ≤
        X_real / (2 * ((2 + d : ℕ) : ℝ)) := by
      refine div_le_div_of_nonneg_left hX_pos.le (by positivity) ?_
      push_cast
      linarith
    have hmin_gap : min N_real (X_real / (2 * ((2 + (d + 1) : ℕ) : ℝ) - 1)) ≤
        min N_real (X_real / (2 * ((2 + d : ℕ) : ℝ))) :=
      min_le_min le_rfl hgap
    linarith

lemma oddIntervalSum_lower_of_all_nonpos {N : ℕ} (hN : 9 ≤ N)
    (hfail : ∀ b ∈ Icc N (64 * N ^ 2), LcmCrossings.slack b ≤ 0) :
    (248 / 75 : ℝ) * (N : ℝ) + 5 / 6 ≤ oddIntervalSum (32 * N ^ 2) := by
  let M : ℕ := 32 * N ^ 2
  have hM2 : 2 ≤ M := by dsimp [M]; nlinarith
  have hN1 : 1 ≤ N := by omega
  have hN_real : (9 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hpos_err : ∀ u ∈ Set.Icc (N : ℝ) (2 * (M : ℝ)), 0 ≤ errE u / u := by
    intro u hu
    have huX : u ≤ ((64 * N ^ 2 : ℕ) : ℝ) := by
      have : 2 * (M : ℝ) = ((64 * N ^ 2 : ℕ) : ℝ) := by dsimp [M]; push_cast; ring
      linarith [hu.2]
    have herr := sqrt_sub_two_thirds_le_errE_of_all_nonpos hN1 hfail hu.1 huX
    have hsq3 : (3 : ℝ) ≤ Real.sqrt u := by
      have h9 : Real.sqrt 9 = 3 := by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [← h9]
      exact Real.sqrt_le_sqrt (by linarith [hu.1])
    exact div_nonneg (by linarith) (by linarith [hu.1])
  have hneg_err : ∀ u : ℝ, 1 ≤ u → -(4 / 3 : ℝ) ≤ errE u / u := by
    intro u hu
    have h1 := neg_four_thirds_mul_le_errE hu
    have hu_pos : 0 < u := by linarith
    exact (le_div_iff₀ hu_pos).mpr h1
  unfold oddIntervalSum
  have hsplit : Icc 1 M = insert 1 (Icc 2 M) := by
    ext k
    simp only [mem_Icc, mem_insert]
    omega
  rw [hsplit, sum_insert (by simp)]
  -- 1. Lower bound on the main k = 1 interval [M, 2M] = [32 N^2, 64 N^2]
  have hk1 : (74 / 25 : ℝ) * 0 + 16 * (N : ℝ) * (29 / 100) - 1 / 2 ≤
      altPotH ((2 * (M : ℕ) : ℝ) / (2 * (1 : ℝ) - 1)) -
        altPotH ((2 * (M : ℕ) : ℝ) / (2 * (1 : ℝ))) := by
    have ha1 : (2 * (M : ℕ) : ℝ) / (2 * (1 : ℝ)) = (M : ℝ) := by ring
    have hb1 : (2 * (M : ℕ) : ℝ) / (2 * (1 : ℝ) - 1) = 2 * (M : ℝ) := by ring
    rw [ha1, hb1]
    have hNM : (N : ℝ) ≤ (M : ℝ) := by
      dsimp [M]
      push_cast
      nlinarith
    let G₁ : ℝ → ℝ := fun u ↦ 2 * Real.sqrt u - 2 / 3 * Real.log u
    have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
    have hG₁_le := le_of_hasDerivAt_nonneg (a := (M : ℝ)) (b := 2 * (M : ℝ))
      (by linarith)
      (g := fun u ↦ altPotH u - G₁ u)
      (g' := fun u ↦ errE u / u - (1 / Real.sqrt u - 2 / (3 * u)))
      (fun u hu ↦ by
        have hu_pos : 0 < u := lt_of_lt_of_le hM_pos hu.1
        have hd_sqrt := (Real.hasDerivAt_sqrt hu_pos.ne').const_mul 2
        have hd_log := (Real.hasDerivAt_log hu_pos.ne').const_mul (2 / 3 : ℝ)
        refine (hasDerivAt_altPotH hu_pos).sub ?_
        refine hasDerivAt_of_eq (hd_sqrt.sub hd_log) (fun _ ↦ rfl) ?_
        have hsq_ne : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hu_pos).ne'
        field_simp [hu_pos.ne', hsq_ne])
      (fun u hu ↦ by
        have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hu.1
        have huX : u ≤ ((64 * N ^ 2 : ℕ) : ℝ) := by
          have : 2 * (M : ℝ) = ((64 * N ^ 2 : ℕ) : ℝ) := by dsimp [M]; push_cast; ring
          linarith [hu.2]
        have herr := sqrt_sub_two_thirds_le_errE_of_all_nonpos hN1 hfail
          (le_trans hNM hu.1) huX
        have hdiv : (Real.sqrt u - 2 / 3) / u ≤ errE u / u :=
          div_le_div_of_nonneg_right herr hu_pos.le
        have hrew : (Real.sqrt u - 2 / 3) / u = 1 / Real.sqrt u - 2 / (3 * u) := by
          have hsq_ne : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hu_pos).ne'
          rw [sub_div]
          congr 1
          · nth_rw 2 [← Real.mul_self_sqrt hu_pos.le]
            field_simp [hsq_ne]
          · ring
        linarith)
    dsimp [G₁] at hG₁_le
    have hlog_diff : Real.log (2 * (M : ℝ)) - Real.log (M : ℝ) = Real.log 2 := by
      rw [Real.log_mul (by norm_num) hM_pos.ne']
      ring
    have hsqrt_2M : Real.sqrt (2 * (M : ℝ)) = 8 * (N : ℝ) := by
      have : 2 * (M : ℝ) = (8 * (N : ℝ)) ^ 2 := by dsimp [M]; push_cast; ring
      rw [this, Real.sqrt_sq (by positivity)]
    have hsqrt_M : Real.sqrt (M : ℝ) = 8 * (N : ℝ) / Real.sqrt 2 := by
      have h2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      rw [eq_div_iff h2_pos.ne']
      calc Real.sqrt (M : ℝ) * Real.sqrt 2
          = Real.sqrt ((M : ℝ) * 2) := (Real.sqrt_mul hM_pos.le 2).symm
        _ = Real.sqrt (2 * (M : ℝ)) := by rw [mul_comm]
        _ = 8 * (N : ℝ) := hsqrt_2M
    have hinv_sqrt2 : 1 / Real.sqrt 2 < 71 / 100 := by
      have h2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      rw [div_lt_iff₀ h2_pos]
      have hsq : (1 : ℝ) ^ 2 < (71 / 100 * Real.sqrt 2) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      nlinarith [h2_pos]
    have hsqrt_diff : 16 * (N : ℝ) * (29 / 100) ≤
        2 * (Real.sqrt (2 * (M : ℝ)) - Real.sqrt (M : ℝ)) := by
      rw [hsqrt_2M, hsqrt_M]
      have : 8 * (N : ℝ) / Real.sqrt 2 = 8 * (N : ℝ) * (1 / Real.sqrt 2) := by ring
      rw [this]
      nlinarith
    linarith [hG₁_le, hlog_diff, hsqrt_diff, log_two_lt_three_quarters]
  -- 2. Lower bound on the remaining k ∈ [2, M] intervals
  have htail : -(4 / 3 : ℝ) * ((N : ℝ) - 1) ≤
      ∑ k ∈ Icc 2 M,
        (altPotH ((2 * (M : ℕ) : ℝ) / (2 * (k : ℝ) - 1)) -
          altPotH ((2 * (M : ℕ) : ℝ) / (2 * (k : ℝ)))) := by
    have hterm : ∀ k ∈ Icc 2 M,
        -(4 / 3 : ℝ) *
            (min (N : ℝ) (2 * (M : ℝ) / (2 * (k : ℝ) - 1)) -
              min (N : ℝ) (2 * (M : ℝ) / (2 * (k : ℝ)))) ≤
          altPotH ((2 * (M : ℕ) : ℝ) / (2 * (k : ℝ) - 1)) -
            altPotH ((2 * (M : ℕ) : ℝ) / (2 * (k : ℝ))) := by
      intro k hk
      obtain ⟨hk2, hkM⟩ := mem_Icc.mp hk
      let a_k : ℝ := 2 * (M : ℝ) / (2 * (k : ℝ))
      let b_k : ℝ := 2 * (M : ℝ) / (2 * (k : ℝ) - 1)
      have hak1 : 1 ≤ a_k := by
        dsimp [a_k]
        rw [one_le_div (by positivity)]
        have : (k : ℝ) ≤ (M : ℝ) := by exact_mod_cast hkM
        linarith
      have hab : a_k ≤ b_k := by
        dsimp [a_k, b_k]
        have hk2_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        have hden_pos : (0 : ℝ) < 2 * (k : ℝ) - 1 := by linarith
        exact div_le_div_of_nonneg_left (by positivity) hden_pos (by linarith)
      have hbk_hi : b_k ≤ 2 * (M : ℝ) := by
        dsimp [b_k]
        refine div_le_self (by positivity) ?_
        have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        linarith
      have hlin_bound : ∀ u v : ℝ, 1 ≤ u → u ≤ v →
          -(4 / 3 : ℝ) * (v - u) ≤ altPotH v - altPotH u := by
        intro u v hu1 huv
        have hle := le_of_hasDerivAt_nonneg huv
          (g := fun z ↦ altPotH z + 4 / 3 * z)
          (g' := fun z ↦ errE z / z + 4 / 3)
          (fun z hz ↦ (hasDerivAt_altPotH (by linarith [hz.1])).add
            (hasDerivAt_of_eq ((hasDerivAt_id z).const_mul (4 / 3 : ℝ)) (fun _ ↦ rfl) (by ring)))
          (fun z hz ↦ by linarith [hneg_err z (le_trans hu1 hz.1)])
        linarith
      have hpos_bound : ∀ u v : ℝ, (N : ℝ) ≤ u → u ≤ v → v ≤ 2 * (M : ℝ) →
          0 ≤ altPotH v - altPotH u := by
        intro u v huN huv hvM
        have hle := le_of_hasDerivAt_nonneg huv
          (g := altPotH) (g' := fun z ↦ errE z / z)
          (fun z hz ↦ hasDerivAt_altPotH (by linarith [hz.1]))
          (fun z hz ↦ hpos_err z ⟨le_trans huN hz.1, le_trans hz.2 hvM⟩)
        linarith
      by_cases hNa : (N : ℝ) ≤ a_k
      · rw [min_eq_left (le_trans hNa hab), min_eq_left hNa, sub_self, mul_zero]
        exact hpos_bound a_k b_k hNa hab hbk_hi
      · by_cases hNb : b_k ≤ (N : ℝ)
        · rw [min_eq_right hNb, min_eq_right (le_trans hab hNb)]
          exact hlin_bound a_k b_k hak1 hab
        · have haN : a_k ≤ (N : ℝ) := le_of_not_ge hNa
          have hNb' : (N : ℝ) ≤ b_k := le_of_not_ge hNb
          rw [min_eq_left hNb', min_eq_right haN]
          have h1 := hlin_bound a_k (N : ℝ) hak1 haN
          have h2 := hpos_bound (N : ℝ) b_k le_rfl hNb' hbk_hi
          linarith
    have hsum_le := sum_le_sum hterm
    rw [← mul_sum] at hsum_le
    have hclamp := sum_clamped_odd_intervals_le (N : ℝ) (2 * (M : ℝ)) hM2 (le_refl _)
      (by linarith)
    have hlast : min (N : ℝ) (2 * (M : ℝ) / (2 * (M : ℝ))) = 1 := by
      have hM_ne : (2 * (M : ℝ)) ≠ 0 := by positivity
      rw [div_self hM_ne, min_eq_right (by linarith)]
    rw [hlast] at hclamp
    have hneg_mul : -(4 / 3 : ℝ) * ((N : ℝ) - 1) ≤
        -(4 / 3 : ℝ) * ∑ k ∈ Icc 2 M,
          (min (N : ℝ) (2 * (M : ℝ) / (2 * (k : ℝ) - 1)) -
            min (N : ℝ) (2 * (M : ℝ) / (2 * (k : ℝ)))) := by
      nlinarith [hclamp]
    exact le_trans hneg_mul hsum_le
  linarith [hk1, htail]

/-- **Unconditional Finite-Window Positivity (`docs/LcmCrossings.tex`, Lemma 4):**
For every integer `N ≥ 9`, there exists an integer `b ∈ [N, 64 N^2]` with
`0 < LcmCrossings.slack b`. -/
theorem exists_pos_slack_in_Icc (N : ℕ) (hN : 9 ≤ N) :
    ∃ b ∈ Icc N (64 * N ^ 2), 0 < LcmCrossings.slack b := by
  by_contra hnot
  have hfail : ∀ b ∈ Icc N (64 * N ^ 2), LcmCrossings.slack b ≤ 0 := by
    intro b hb
    by_contra hpos
    exact hnot ⟨b, hb, lt_of_not_ge hpos⟩
  have hlo := oddIntervalSum_lower_of_all_nonpos hN hfail
  have hhi := oddIntervalSum_upper_linear hN
  have hN_real : (9 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  linarith

/-- **Unconditional Cofinal Positivity (`hcof` Resolved):**
For every integer `t ≥ 1`, there exists `b ≥ t` with `0 < LcmCrossings.slack b`. -/
theorem cofinal_pos_slack : ∀ t : ℕ, 1 ≤ t → ∃ b ≥ t, 0 < LcmCrossings.slack b := by
  intro t _
  let N := max t 9
  obtain ⟨b, hb, hpos⟩ := exists_pos_slack_in_Icc N (le_max_right t 9)
  exact ⟨b, le_trans (le_max_left t 9) (mem_Icc.mp hb).1, hpos⟩

/-- **Unconditional `< 64 t^2` Prime-Power Crossing Failure Witness (`docs/LcmCrossings.tex`,
Theorem 1):** Every failure `slack t ≤ 0` at `t ≥ 1` has a prime-power crossing witness
`1 < q < 64 * t^2` with `slack q ≤ slack t`. -/
theorem unconditional_failure_witness_lt_64_sq (t : ℕ) (ht : 1 ≤ t)
    (hbad : LcmCrossings.slack t ≤ 0) :
    ∃ q, 1 < q ∧ q < 64 * t ^ 2 ∧ IsPrimePow q ∧ LcmCrossings.Crosses q ∧
      LcmCrossings.slack q ≤ LcmCrossings.slack t := by
  have ht9 : 9 ≤ t := by
    by_contra hlt9
    have ht25 : t ≤ 25 := by omega
    have hpos_sum := SimultaneousMinima.lcm_rh_target_one_to_twentyFive ht ht25
    rw [SimultaneousMinima.sum_Ico_eq_sum_range_weighted_lcm] at hpos_sum
    have hslack_pos : 0 < LcmCrossings.slack t := by
      unfold LcmCrossings.slack LcmCrossings.target
      linarith
    linarith
  obtain ⟨b, hb, hgood⟩ := exists_pos_slack_in_Icc t ht9
  obtain ⟨htb, hb64⟩ := mem_Icc.mp hb
  obtain ⟨q, hq1, hqb, hpp, hcr, hle⟩ := LcmCrossings.failure_witness ht htb hbad hgood
  exact ⟨q, hq1, lt_of_lt_of_le hqb hb64, hpp, hcr, hle⟩

/-- **Unconditional Prime-Power Crossing Equivalence (`docs/LcmCrossings.tex`, Theorem 1):**
With zero extra hypotheses, `LcmCrossings.slack n > 0` for every integer `n ≥ 1` if and only if
`LcmCrossings.slack q > 0` at every prime-power crossing `q > 1`. -/
theorem all_pos_slack_iff_crossings_unconditional :
    (∀ n : ℕ, 1 ≤ n → 0 < LcmCrossings.slack n) ↔
      ∀ q : ℕ, 1 < q → IsPrimePow q → LcmCrossings.Crosses q → 0 < LcmCrossings.slack q :=
  LcmCrossings.all_iff_crossings cofinal_pos_slack

end ArithmeticJets.LcmCrossingsCofinal

