/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ArithmeticJets.SimultaneousMinima
public import Mathlib

/-!
# Adelic Transition Heights, Lattice Box Cancellation, and Critical Height Collapse

This module formalizes two foundational pillars of Unified Arithmetic Jet Theory (Issue #219),
complementing the scalar Arakelov–Harder–Narasimhan slope identities in `Achievements.lean`
(`ArakelovBostSlopes`) and the LCM covolume bounds in `ArithmeticJets.SimultaneousMinima`:

1. **Discrete Adelic Newton–Archimedean Transition Heights & Asymptotic Box Cancellation
   (`Jet-recovery` §2):**
   - Defines `adelicTransitionHeight n V M j = (M j)^(1 / n) * (V j / V (j + 1))` for `j : Fin D`
     and proves exact `n`-th power multiplicative identities (`adelicTransitionHeight_pow`,
     `adelicTransitionHeight_ratio_pow`).
   - Constructs the finite `D × n` integer lattice box `adelicNewtonBox n T H` and proves its exact
     cardinality `∏ j : Fin D, (2 * ⌊H / T j⌋₊ + 1) ^ n` (`card_adelicNewtonBox`).
   - Proves the sharp two-sided discrete logarithmic sandwich (`adelicNewtonBox_log_card_sandwich`)
     with **zero** lower error and explicit `+ n * activeCount * log 3 ≤ + n * D * log 3` upper
     bound around `adelicLogProfile n T H = n * ∑ j, max 0 (log (H / T j))`, together with
     quantized chamber slopes `0, n, 2n, ..., D * n` across sorted thresholds
     (`adelicLogProfile_chamber_eq`, `adelicLogProfile_chamber_diff`).
   - Establishes **Exact & Asymptotic Archimedean Volume Cancellation** between any two congruence
     filtrations `(M₀, V)` and `(M₁, V)` sharing the same real ball geometry `V`:
     `adelicLogProfile_archimedean_cancellation`, the uniform log-ratio bound
     `adelicNewtonBox_log_ratio_bound`, the sharp `1 ± T_j / (2 H)` discrete multiplicative ratio
     sandwich `adelicNewtonBox_ratio_multiplicative_sandwich`, and exact `H → ∞` convergence
     `tendsto_adelicNewtonBox_card_ratio` of the discrete lattice-point ratio to `∏ j, M₁ j / M₀ j`.

2. **Critical-Threshold Even Cardinalities & Single-Unit Height Collapse
   (`Jet-frontiers` Theorem 2.4):**
   - Establishes the Newton forward-difference bijection (`newtonSeq_newtonEval`,
     `newtonEval_newtonSeq`), the exact `Polynomial ℚ` finite-support characterization
     (`isPolynomialJet_iff_eventually_zero`), and the universal divided-congruence jet space
     `IsDividedCongruenceJet` (`lcmUpTo_dvd_jetMod`,
     `isDividedCongruenceJet_imp_congruencePreserving`).
   - Constructs explicit monotone nondecreasing integer height-cap sequences `criticalHeightCap m`
     (`m : ℕ`) and congruence-preserving Newton series `branchJet m c` realizing **every finite even
     cardinality `2 * m` (`0, 2, 4, 6, ...`)** of nonpolynomial arithmetic jets vanishing at `0`
     under prefix supremum-norm caps (`criticalNonpolyJetSet_eq_evenCardJetFinset`,
     `natCard_criticalNonpolyJetSet`), including the sharp **single-unit height collapse**
     (`single_unit_height_collapse`) admitting **exactly two** nonpolynomial solutions `{f_*, -f_*}`
     at `H₁ = criticalHeightCap 1` and **zero** nonpolynomial solutions at `H₁ - 1`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace ArithmeticJets.AdelicTransitionHeights

open scoped BigOperators Polynomial Classical

/-! ## Part I: Discrete Adelic Newton–Archimedean Transition Heights & Box Cancellation -/

section AdelicBoxAndCancellation

/-- Adelic Newton–Archimedean transition height `T_j = M_j^(1/n) * (V_j / V_{j+1})` for `j : Fin D`
in rank `n` with positive finite-place moduli `M` and real polynomial ball scales `V`. -/
noncomputable def adelicTransitionHeight {D : ℕ} (n : ℕ) (V : ℕ → ℝ) (M : Fin D → ℝ)
    (j : Fin D) : ℝ :=
  (M j) ^ (1 / (n : ℝ)) * (V j.1 / V (j.1 + 1))

theorem adelicTransitionHeight_pos {D n : ℕ} {V : ℕ → ℝ} {M : Fin D → ℝ} {j : Fin D}
    (hM : 0 < M j) (hV₀ : 0 < V j.1) (hV₁ : 0 < V (j.1 + 1)) :
    0 < adelicTransitionHeight n V M j :=
  mul_pos (Real.rpow_pos_of_pos hM _) (div_pos hV₀ hV₁)

theorem adelicTransitionHeight_pow {D n : ℕ} {V : ℕ → ℝ} {M : Fin D → ℝ} {j : Fin D}
    (hn : 0 < n) (hM : 0 < M j) :
    (adelicTransitionHeight n V M j) ^ n = M j * (V j.1 / V (j.1 + 1)) ^ n := by
  unfold adelicTransitionHeight
  rw [mul_pow, ← Real.rpow_natCast ((M j) ^ (1 / (n : ℝ))) n, ← Real.rpow_mul hM.le]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [one_div_mul_cancel hn_ne, Real.rpow_one]

/-- Multiplicative Archimedean cancellation at a single degree `j`: the `n`-th power ratio of
transition heights for two congruence filtrations `M₀, M₁` sharing real ball geometry `V` equals
`M₁ j / M₀ j`, independent of `V`. -/
theorem adelicTransitionHeight_ratio_pow {D n : ℕ} {V : ℕ → ℝ} {M₀ M₁ : Fin D → ℝ} {j : Fin D}
    (hn : 0 < n) (hM₀ : 0 < M₀ j) (hM₁ : 0 < M₁ j)
    (hV₀ : 0 < V j.1) (hV₁ : 0 < V (j.1 + 1)) :
    (adelicTransitionHeight n V M₁ j / adelicTransitionHeight n V M₀ j) ^ n =
      M₁ j / M₀ j := by
  rw [div_pow, adelicTransitionHeight_pow hn hM₁, adelicTransitionHeight_pow hn hM₀]
  have hVp : (V j.1 / V (j.1 + 1)) ^ n ≠ 0 := pow_ne_zero n (div_pos hV₀ hV₁).ne'
  exact mul_div_mul_right (M₁ j) (M₀ j) hVp

/-- Symmetric 1D integer interval `[-B, B] ∩ ℤ` as a `Finset ℤ`. -/
def symmIntBox (B : ℕ) : Finset ℤ :=
  Finset.Icc (-(B : ℤ)) (B : ℤ)

theorem mem_symmIntBox_iff {B : ℕ} {z : ℤ} :
    z ∈ symmIntBox B ↔ z.natAbs ≤ B := by
  simp only [symmIntBox, Finset.mem_Icc]
  omega

theorem card_symmIntBox (B : ℕ) :
    (symmIntBox B).card = 2 * B + 1 := by
  simp only [symmIntBox, Int.card_Icc]
  omega

theorem mem_symmIntBox_floor_iff {R : ℝ} (hR : 0 ≤ R) (z : ℤ) :
    z ∈ symmIntBox ⌊R⌋₊ ↔ |(z : ℝ)| ≤ R := by
  rw [mem_symmIntBox_iff]
  have habs : |(z : ℝ)| = (z.natAbs : ℝ) := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  rw [habs]
  exact Nat.le_floor_iff hR

/-- Finite `D × n` discrete integer lattice box `{c : Fin D → Fin n → ℤ | ∀ j i, |c j i| ≤ H / T_j}`
representing the Newton-lattice points bounded by height `H` across transition thresholds `T`. -/
noncomputable def adelicNewtonBox {D : ℕ} (n : ℕ) (T : Fin D → ℝ) (H : ℝ) :
    Finset (Fin D → Fin n → ℤ) :=
  Fintype.piFinset fun j : Fin D => Fintype.piFinset fun _ : Fin n => symmIntBox ⌊H / T j⌋₊

theorem mem_adelicNewtonBox_iff {D n : ℕ} {T : Fin D → ℝ} {H : ℝ}
    (hH : 0 ≤ H) (hT : ∀ j : Fin D, 0 < T j) (c : Fin D → Fin n → ℤ) :
    c ∈ adelicNewtonBox n T H ↔ ∀ (j : Fin D) (i : Fin n), |(c j i : ℝ)| * T j ≤ H := by
  simp only [adelicNewtonBox, Fintype.mem_piFinset]
  refine forall_congr' fun j => forall_congr' fun i => ?_
  rw [mem_symmIntBox_floor_iff (div_nonneg hH (hT j).le), le_div_iff₀ (hT j)]

/-- Exact product cardinality of the `D × n` discrete Newton lattice box. -/
theorem card_adelicNewtonBox {D : ℕ} (n : ℕ) (T : Fin D → ℝ) (H : ℝ) :
    (adelicNewtonBox n T H).card = ∏ j : Fin D, (2 * ⌊H / T j⌋₊ + 1) ^ n := by
  simp [adelicNewtonBox, Fintype.card_piFinset, card_symmIntBox]

theorem zero_mem_adelicNewtonBox {D : ℕ} (n : ℕ) (T : Fin D → ℝ) (H : ℝ) :
    (0 : Fin D → Fin n → ℤ) ∈ adelicNewtonBox n T H := by
  simp [adelicNewtonBox, Fintype.mem_piFinset, mem_symmIntBox_iff]

theorem adelicNewtonBox_card_pos {D : ℕ} (n : ℕ) (T : Fin D → ℝ) (H : ℝ) :
    0 < (adelicNewtonBox n T H).card :=
  Finset.card_pos.mpr ⟨0, zero_mem_adelicNewtonBox n T H⟩

/-- Piecewise-linear continuous logarithmic profile `n * ∑ j, max 0 (log (H / T_j))`. -/
noncomputable def adelicLogProfile {D : ℕ} (n : ℕ) (T : Fin D → ℝ) (H : ℝ) : ℝ :=
  (n : ℝ) * ∑ j : Fin D, max (0 : ℝ) (Real.log (H / T j))

/-- Sharp lower factor bound with **zero** negative slack: `max 1 x ≤ 2 * ⌊x⌋₊ + 1` for `0 ≤ x`. -/
lemma max_one_le_two_mul_floor_add_one {x : ℝ} (hx : 0 ≤ x) :
    max (1 : ℝ) x ≤ 2 * (⌊x⌋₊ : ℝ) + 1 := by
  by_cases h1 : x < 1
  · rw [max_eq_left h1.le]
    have hf : (0 : ℝ) ≤ (⌊x⌋₊ : ℝ) := Nat.cast_nonneg _
    linarith
  · push Not at h1
    rw [max_eq_right h1]
    have h1_fl : 1 ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx).mpr (by simpa using h1)
    have hfl_ge1 : (1 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast h1_fl
    have hlt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
    linarith

/-- Sharp upper factor bound: `2 * ⌊x⌋₊ + 1 ≤ 3 * max 1 x` for `0 ≤ x`, with equality to `1`
(no `3×` slack) whenever `0 ≤ x < 1`. -/
lemma two_mul_floor_add_one_le_active_factor {x : ℝ} (hx : 0 ≤ x) :
    2 * (⌊x⌋₊ : ℝ) + 1 ≤ (if 1 ≤ x then (3 : ℝ) else 1) * max (1 : ℝ) x := by
  split_ifs with h1
  · rw [max_eq_right h1]
    have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
    linarith
  · push Not at h1
    rw [max_eq_left h1.le, Nat.floor_eq_zero.mpr h1]
    norm_num

lemma log_max_one_eq_max_zero_log {x : ℝ} (hx : 0 < x) :
    Real.log (max 1 x) = max 0 (Real.log x) := by
  by_cases h1 : x ≤ 1
  · rw [max_eq_left h1, Real.log_one, max_eq_left (Real.log_nonpos hx.le h1)]
  · push Not at h1
    rw [max_eq_right h1.le, max_eq_right (Real.log_nonneg h1.le)]

/-- **Active-Threshold Discrete Box-Counting Sandwich:** `log |adelicNewtonBox n T H|` lies between
`adelicLogProfile n T H` (with **zero** lower error) and
`adelicLogProfile n T H + n * #{j | T_j ≤ H} * log 3`. -/
theorem adelicNewtonBox_log_card_active_sandwich {D : ℕ} (n : ℕ) {T : Fin D → ℝ} {H : ℝ}
    (hH : 0 < H) (hT : ∀ j : Fin D, 0 < T j) :
    adelicLogProfile n T H ≤ Real.log ((adelicNewtonBox n T H).card : ℝ) ∧
      Real.log ((adelicNewtonBox n T H).card : ℝ) ≤
        adelicLogProfile n T H +
          (n : ℝ) * ((Finset.univ.filter fun j : Fin D => T j ≤ H).card : ℝ) * Real.log 3 := by
  rw [card_adelicNewtonBox, Nat.cast_prod]
  have hpos_term : ∀ j : Fin D, (0 : ℝ) < (((2 * ⌊H / T j⌋₊ + 1) ^ n : ℕ) : ℝ) := by
    intro j
    exact_mod_cast Nat.pow_pos (Nat.succ_pos _)
  rw [Real.log_prod (fun j _ => (hpos_term j).ne')]
  have hterm_eq : ∀ j : Fin D,
      Real.log (((2 * ⌊H / T j⌋₊ + 1) ^ n : ℕ) : ℝ) =
        (n : ℝ) * Real.log (2 * (⌊H / T j⌋₊ : ℝ) + 1) := by
    intro j
    push_cast
    rw [Real.log_pow]
  simp_rw [hterm_eq, ← Finset.mul_sum]
  unfold adelicLogProfile
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  constructor
  · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) hn0
    have hdiv : 0 < H / T j := div_pos hH (hT j)
    rw [← log_max_one_eq_max_zero_log hdiv]
    exact Real.log_le_log (lt_max_of_lt_left zero_lt_one)
      (max_one_le_two_mul_floor_add_one hdiv.le)
  · have hsum_up : (∑ j : Fin D, Real.log (2 * (⌊H / T j⌋₊ : ℝ) + 1)) ≤
        (∑ j : Fin D, max 0 (Real.log (H / T j))) +
          ((Finset.univ.filter fun j : Fin D => T j ≤ H).card : ℝ) * Real.log 3 := by
      have hcard_sum : ((Finset.univ.filter fun j : Fin D => T j ≤ H).card : ℝ) * Real.log 3 =
          ∑ j : Fin D, (if T j ≤ H then Real.log 3 else 0) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [hcard_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      have hdiv : 0 < H / T j := div_pos hH (hT j)
      have h1_iff : 1 ≤ H / T j ↔ T j ≤ H := one_le_div (hT j)
      have hup := two_mul_floor_add_one_le_active_factor hdiv.le
      have hpos_fl : (0 : ℝ) < 2 * (⌊H / T j⌋₊ : ℝ) + 1 := by positivity
      have hmax_pos : (0 : ℝ) < max 1 (H / T j) := lt_max_of_lt_left zero_lt_one
      by_cases hact : T j ≤ H
      · have h1 : 1 ≤ H / T j := h1_iff.mpr hact
        simp only [h1, ↓reduceIte, hact] at hup ⊢
        calc
          Real.log (2 * (⌊H / T j⌋₊ : ℝ) + 1) ≤ Real.log (3 * max 1 (H / T j)) :=
            Real.log_le_log hpos_fl hup
          _ = Real.log 3 + Real.log (max 1 (H / T j)) :=
            Real.log_mul (by norm_num) hmax_pos.ne'
          _ = max 0 (Real.log (H / T j)) + Real.log 3 := by
            rw [log_max_one_eq_max_zero_log hdiv, add_comm]
      · have hn1 : ¬ 1 ≤ H / T j := fun h => hact (h1_iff.mp h)
        simp only [hn1, ↓reduceIte, one_mul, hact, add_zero] at hup ⊢
        rw [← log_max_one_eq_max_zero_log hdiv]
        exact Real.log_le_log hpos_fl hup
    nlinarith

/-- **Uniform `± 0 / + n D log 3` Discrete Box-Counting Sandwich:** across any `D` transition
heights `T_j > 0` and any `H > 0`. -/
theorem adelicNewtonBox_log_card_sandwich {D : ℕ} (n : ℕ) {T : Fin D → ℝ} {H : ℝ}
    (hH : 0 < H) (hT : ∀ j : Fin D, 0 < T j) :
    adelicLogProfile n T H ≤ Real.log ((adelicNewtonBox n T H).card : ℝ) ∧
      Real.log ((adelicNewtonBox n T H).card : ℝ) ≤
        adelicLogProfile n T H + (n : ℝ) * (D : ℝ) * Real.log 3 := by
  obtain ⟨hlo, hhi⟩ := adelicNewtonBox_log_card_active_sandwich n hH hT
  refine ⟨hlo, hhi.trans ?_⟩
  have hcard : ((Finset.univ.filter fun j : Fin D => T j ≤ H).card : ℝ) ≤ (D : ℝ) := by
    have hle : (Finset.univ.filter fun j : Fin D => T j ≤ H).card ≤ Fintype.card (Fin D) :=
      Finset.card_le_univ _
    rw [Fintype.card_fin] at hle
    exact_mod_cast hle
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hlog3 : (0 : ℝ) ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard hlog3) hn0]

/-- **Piecewise-Linear Chamber Formula with Quantized Slopes `0, n, 2n, ..., D * n`:**
When `k` thresholds are active (`j.1 < k → T j ≤ H` and `k ≤ j.1 → H ≤ T j`), `adelicLogProfile`
is affine-linear in `log H` with exact slope `k * n`. -/
theorem adelicLogProfile_chamber_eq {D : ℕ} (n : ℕ) {T : Fin D → ℝ} {H : ℝ} {k : ℕ}
    (hkD : k ≤ D) (hH : 0 < H) (hT : ∀ j : Fin D, 0 < T j)
    (hact : ∀ j : Fin D, j.1 < k → T j ≤ H)
    (hinact : ∀ j : Fin D, k ≤ j.1 → H ≤ T j) :
    adelicLogProfile n T H =
      ((k * n : ℕ) : ℝ) * Real.log H -
        (n : ℝ) * ∑ j ∈ Finset.univ.filter (fun j : Fin D => j.1 < k), Real.log (T j) := by
  unfold adelicLogProfile
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin D => j.1 < k)]
  have hinact_zero : ∑ j ∈ Finset.univ.filter (fun j : Fin D => ¬ j.1 < k),
      max (0 : ℝ) (Real.log (H / T j)) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hkj : k ≤ j.1 := Nat.not_lt.mp (Finset.mem_filter.mp hj).2
    have hdiv_le : H / T j ≤ 1 := (div_le_one (hT j)).mpr (hinact j hkj)
    exact max_eq_left (Real.log_nonpos (div_pos hH (hT j)).le hdiv_le)
  rw [hinact_zero, add_zero]
  have hact_eq : ∑ j ∈ Finset.univ.filter (fun j : Fin D => j.1 < k),
      max (0 : ℝ) (Real.log (H / T j)) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin D => j.1 < k), (Real.log H - Real.log (T j)) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : j.1 < k := (Finset.mem_filter.mp hj).2
    have h1 : 1 ≤ H / T j := (one_le_div (hT j)).mpr (hact j hjk)
    rw [max_eq_right (Real.log_nonneg h1), Real.log_div hH.ne' (hT j).ne']
  rw [hact_eq, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter fun j : Fin D => j.1 < k).card = k := by
    have hbij : (Finset.univ.filter fun j : Fin D => j.1 < k).card = (Finset.range k).card := by
      refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
      · intro j hj
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
      · intro j₁ _ j₂ _ h
        exact Fin.ext h
      · intro m hm
        have hmk : m < k := Finset.mem_range.mp hm
        exact ⟨⟨m, lt_of_lt_of_le hmk hkD⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmk⟩, rfl⟩
    rw [hbij, Finset.card_range]
  rw [hcard]
  push_cast
  ring

/-- Across sorted thresholds (`Monotone T`), crossing from chamber `k` to chamber `k + 1`
increases the `log H` slope of `adelicLogProfile` by the exact quantum `+n`. -/
theorem adelicLogProfile_chamber_diff {D : ℕ} (n : ℕ) {T : Fin D → ℝ} {H₁ H₂ : ℝ} {k : ℕ}
    (hkD : k ≤ D) (hH₁ : 0 < H₁) (hH₂ : 0 < H₂) (hT : ∀ j : Fin D, 0 < T j)
    (hact₁ : ∀ j : Fin D, j.1 < k → T j ≤ H₁) (hinact₁ : ∀ j : Fin D, k ≤ j.1 → H₁ ≤ T j)
    (hact₂ : ∀ j : Fin D, j.1 < k → T j ≤ H₂) (hinact₂ : ∀ j : Fin D, k ≤ j.1 → H₂ ≤ T j) :
    adelicLogProfile n T H₂ - adelicLogProfile n T H₁ =
      ((k * n : ℕ) : ℝ) * (Real.log H₂ - Real.log H₁) := by
  rw [adelicLogProfile_chamber_eq n hkD hH₂ hT hact₂ hinact₂,
    adelicLogProfile_chamber_eq n hkD hH₁ hT hact₁ hinact₁]
  ring

/-- **Exact Logarithmic Archimedean Cancellation Identity (`Jet-recovery` §2):**
Above `max_j (T_j^{(0)}, T_j^{(1)})`, differencing `adelicLogProfile` between any two congruence
filtrations `(M₀, V)` and `(M₁, V)` sharing real ball scales `V` cancels both `V` and `H`
identically, leaving the pure finite-place log-index shift `∑ j, (log (M₁ j) - log (M₀ j))`. -/
theorem adelicLogProfile_archimedean_cancellation {D n : ℕ} (hn : 0 < n)
    {V : ℕ → ℝ} {M₀ M₁ : Fin D → ℝ} {H : ℝ}
    (hV : ∀ k ≤ D, 0 < V k)
    (hM₀ : ∀ j : Fin D, 0 < M₀ j) (hM₁ : ∀ j : Fin D, 0 < M₁ j)
    (hdom : ∀ j : Fin D,
      max (adelicTransitionHeight n V M₀ j) (adelicTransitionHeight n V M₁ j) ≤ H) :
    adelicLogProfile n (adelicTransitionHeight n V M₀) H -
        adelicLogProfile n (adelicTransitionHeight n V M₁) H =
      ∑ j : Fin D, (Real.log (M₁ j) - Real.log (M₀ j)) := by
  unfold adelicLogProfile
  rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hVj₀ : 0 < V j.1 := hV j.1 j.2.le
  have hVj₁ : 0 < V (j.1 + 1) := hV (j.1 + 1) (Nat.succ_le_of_lt j.2)
  have hT₀_pos : 0 < adelicTransitionHeight n V M₀ j :=
    adelicTransitionHeight_pos (hM₀ j) hVj₀ hVj₁
  have hT₁_pos : 0 < adelicTransitionHeight n V M₁ j :=
    adelicTransitionHeight_pos (hM₁ j) hVj₀ hVj₁
  have hT₀_le : adelicTransitionHeight n V M₀ j ≤ H := (le_max_left _ _).trans (hdom j)
  have hT₁_le : adelicTransitionHeight n V M₁ j ≤ H := (le_max_right _ _).trans (hdom j)
  have hH_pos : 0 < H := lt_of_lt_of_le hT₀_pos hT₀_le
  rw [max_eq_right (Real.log_nonneg ((one_le_div hT₀_pos).mpr hT₀_le)),
    max_eq_right (Real.log_nonneg ((one_le_div hT₁_pos).mpr hT₁_le)),
    Real.log_div hH_pos.ne' hT₀_pos.ne', Real.log_div hH_pos.ne' hT₁_pos.ne']
  have hsub : Real.log H - Real.log (adelicTransitionHeight n V M₀ j) -
      (Real.log H - Real.log (adelicTransitionHeight n V M₁ j)) =
      Real.log (adelicTransitionHeight n V M₁ j / adelicTransitionHeight n V M₀ j) := by
    rw [Real.log_div hT₁_pos.ne' hT₀_pos.ne']
    ring
  rw [hsub, ← Real.log_pow,
    adelicTransitionHeight_ratio_pow hn (hM₀ j) (hM₁ j) hVj₀ hVj₁,
    Real.log_div (hM₁ j).ne' (hM₀ j).ne']

/-- **Discrete Lattice-Box Log-Ratio Bound:** Above `max_j (T_j^{(0)}, T_j^{(1)})`, the discrete
lattice-box log-ratio differs from `∑ j, (log (M₁ j) - log (M₀ j))` by at most `n * D * log 3`. -/
theorem adelicNewtonBox_log_ratio_bound {D n : ℕ} (hn : 0 < n)
    {V : ℕ → ℝ} {M₀ M₁ : Fin D → ℝ} {H : ℝ}
    (hH : 0 < H) (hV : ∀ k ≤ D, 0 < V k)
    (hM₀ : ∀ j : Fin D, 0 < M₀ j) (hM₁ : ∀ j : Fin D, 0 < M₁ j)
    (hdom : ∀ j : Fin D,
      max (adelicTransitionHeight n V M₀ j) (adelicTransitionHeight n V M₁ j) ≤ H) :
    |Real.log ((adelicNewtonBox n (adelicTransitionHeight n V M₀) H).card : ℝ) -
        Real.log ((adelicNewtonBox n (adelicTransitionHeight n V M₁) H).card : ℝ) -
        ∑ j : Fin D, (Real.log (M₁ j) - Real.log (M₀ j))| ≤
      (n : ℝ) * (D : ℝ) * Real.log 3 := by
  have hT₀ : ∀ j : Fin D, 0 < adelicTransitionHeight n V M₀ j := fun j =>
    adelicTransitionHeight_pos (hM₀ j) (hV j.1 j.2.le) (hV (j.1 + 1) (Nat.succ_le_of_lt j.2))
  have hT₁ : ∀ j : Fin D, 0 < adelicTransitionHeight n V M₁ j := fun j =>
    adelicTransitionHeight_pos (hM₁ j) (hV j.1 j.2.le) (hV (j.1 + 1) (Nat.succ_le_of_lt j.2))
  obtain ⟨hlo₀, hhi₀⟩ := adelicNewtonBox_log_card_sandwich n hH hT₀
  obtain ⟨hlo₁, hhi₁⟩ := adelicNewtonBox_log_card_sandwich n hH hT₁
  have hcancel := adelicLogProfile_archimedean_cancellation hn hV hM₀ hM₁ hdom
  rw [abs_le]
  constructor <;> linarith

lemma two_mul_sub_one_le_two_mul_floor_add_one {x : ℝ} (hx : 0 ≤ x) :
    2 * x - 1 ≤ 2 * (⌊x⌋₊ : ℝ) + 1 := by
  have hlt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
  have _ := hx
  linarith

lemma two_mul_floor_add_one_le_two_mul_add_one {x : ℝ} (hx : 0 ≤ x) :
    2 * (⌊x⌋₊ : ℝ) + 1 ≤ 2 * x + 1 := by
  have hle : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
  linarith

lemma finset_prod_le_prod_real {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha_mem : a ∈ insert a s := Finset.mem_insert_self a s
    have hs_sub : ∀ i ∈ s, i ∈ insert a s := fun i hi => Finset.mem_insert_of_mem hi
    have hprod_nn : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => hf i (hs_sub i hi)
    exact mul_le_mul (hfg a ha_mem)
      (ih (fun i hi => hf i (hs_sub i hi)) (fun i hi => hfg i (hs_sub i hi)))
      hprod_nn ((hf a ha_mem).trans (hfg a ha_mem))

lemma tendsto_finset_prod_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a : ι → ℝ}
    (h : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (a i))) :
    Filter.Tendsto (fun x => ∏ i ∈ s, f i x) Filter.atTop (nhds (∏ i ∈ s, a i)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    simp_rw [Finset.prod_insert hb]
    exact (h b (Finset.mem_insert_self b s)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- **Sharp `1 ± T_j / (2 H)` Multiplicative Discrete Box-Count Ratio Sandwich:**
Above `max_j (T_j^{(0)}, T_j^{(1)})`, cancelling `(2 H)^{n D}` and every Archimedean scale `V_j`
shows that the discrete lattice-box ratio is trapped within `∏_j ((1 ± T_j / (2 H)))^n` of
`∏_j (M₁ j / M₀ j)`. -/
theorem adelicNewtonBox_ratio_multiplicative_sandwich {D n : ℕ} (hn : 0 < n)
    {V : ℕ → ℝ} {M₀ M₁ : Fin D → ℝ} {H : ℝ}
    (hV : ∀ k ≤ D, 0 < V k)
    (hM₀ : ∀ j : Fin D, 0 < M₀ j) (hM₁ : ∀ j : Fin D, 0 < M₁ j)
    (hdom : ∀ j : Fin D,
      max (adelicTransitionHeight n V M₀ j) (adelicTransitionHeight n V M₁ j) ≤ H) :
    (∏ j : Fin D, (M₁ j / M₀ j) *
        ((1 - adelicTransitionHeight n V M₀ j / (2 * H)) /
          (1 + adelicTransitionHeight n V M₁ j / (2 * H))) ^ n) ≤
      ((adelicNewtonBox n (adelicTransitionHeight n V M₀) H).card : ℝ) /
        ((adelicNewtonBox n (adelicTransitionHeight n V M₁) H).card : ℝ) ∧
    ((adelicNewtonBox n (adelicTransitionHeight n V M₀) H).card : ℝ) /
        ((adelicNewtonBox n (adelicTransitionHeight n V M₁) H).card : ℝ) ≤
      (∏ j : Fin D, (M₁ j / M₀ j) *
        ((1 + adelicTransitionHeight n V M₀ j / (2 * H)) /
          (1 - adelicTransitionHeight n V M₁ j / (2 * H))) ^ n) := by
  set T₀ := adelicTransitionHeight n V M₀
  set T₁ := adelicTransitionHeight n V M₁
  have hT₀_pos : ∀ j : Fin D, 0 < T₀ j := fun j =>
    adelicTransitionHeight_pos (hM₀ j) (hV j.1 j.2.le) (hV (j.1 + 1) (Nat.succ_le_of_lt j.2))
  have hT₁_pos : ∀ j : Fin D, 0 < T₁ j := fun j =>
    adelicTransitionHeight_pos (hM₁ j) (hV j.1 j.2.le) (hV (j.1 + 1) (Nat.succ_le_of_lt j.2))
  rw [card_adelicNewtonBox, card_adelicNewtonBox, Nat.cast_prod, Nat.cast_prod,
    ← Finset.prod_div_distrib]
  constructor
  · refine finset_prod_le_prod_real Finset.univ (fun j _ => ?_) (fun j _ => ?_)
    · have hle : T₀ j ≤ H := (le_max_left _ _).trans (hdom j)
      have hH_pos : 0 < H := lt_of_lt_of_le (hT₀_pos j) hle
      have hsub_pos : 0 < 1 - T₀ j / (2 * H) := by
        have hlt : T₀ j / (2 * H) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
        linarith
      have hadd_pos : 0 < 1 + T₁ j / (2 * H) :=
        add_pos zero_lt_one (div_pos (hT₁_pos j) (by linarith))
      exact mul_nonneg (div_nonneg (hM₁ j).le (hM₀ j).le)
        (pow_nonneg (div_nonneg hsub_pos.le hadd_pos.le) n)
    · have hle₀ : T₀ j ≤ H := (le_max_left _ _).trans (hdom j)
      have hle₁ : T₁ j ≤ H := (le_max_right _ _).trans (hdom j)
      have hH_pos : 0 < H := lt_of_lt_of_le (hT₀_pos j) hle₀
      have hnum : ((2 * H / T₀ j) * (1 - T₀ j / (2 * H))) ≤ 2 * (⌊H / T₀ j⌋₊ : ℝ) + 1 := by
        have hid : (2 * H / T₀ j) * (1 - T₀ j / (2 * H)) = 2 * (H / T₀ j) - 1 := by
          field_simp [(hT₀_pos j).ne', hH_pos.ne']
        rw [hid]
        exact two_mul_sub_one_le_two_mul_floor_add_one (div_pos hH_pos (hT₀_pos j)).le
      have hden : 2 * (⌊H / T₁ j⌋₊ : ℝ) + 1 ≤ (2 * H / T₁ j) * (1 + T₁ j / (2 * H)) := by
        have hid : (2 * H / T₁ j) * (1 + T₁ j / (2 * H)) = 2 * (H / T₁ j) + 1 := by
          field_simp [(hT₁_pos j).ne', hH_pos.ne']
        rw [hid]
        exact two_mul_floor_add_one_le_two_mul_add_one (div_pos hH_pos (hT₁_pos j)).le
      have hsub_pos : 0 < (2 * H / T₀ j) * (1 - T₀ j / (2 * H)) := by
        refine mul_pos (div_pos (by linarith) (hT₀_pos j)) ?_
        have hlt : T₀ j / (2 * H) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
        linarith
      have hden_pos1 : 0 < (2 * H / T₁ j) * (1 + T₁ j / (2 * H)) :=
        mul_pos (div_pos (by linarith) (hT₁_pos j))
          (add_pos zero_lt_one (div_pos (hT₁_pos j) (by linarith)))
      have hfl₀_nn : (0 : ℝ) ≤ 2 * (⌊H / T₀ j⌋₊ : ℝ) + 1 := by positivity
      have hfl₁_pos : (0 : ℝ) < 2 * (⌊H / T₁ j⌋₊ : ℝ) + 1 := by positivity
      have hdiv_step : ((2 * H / T₀ j) * (1 - T₀ j / (2 * H))) /
          ((2 * H / T₁ j) * (1 + T₁ j / (2 * H))) ≤
          (2 * (⌊H / T₀ j⌋₊ : ℝ) + 1) / (2 * (⌊H / T₁ j⌋₊ : ℝ) + 1) :=
        div_le_div₀ hfl₀_nn hnum hfl₁_pos hden
      have hpow_step := pow_le_pow_left₀ (div_pos hsub_pos hden_pos1).le hdiv_step n
      have halg : (((2 * H / T₀ j) * (1 - T₀ j / (2 * H))) /
          ((2 * H / T₁ j) * (1 + T₁ j / (2 * H)))) ^ n =
          (M₁ j / M₀ j) * ((1 - T₀ j / (2 * H)) / (1 + T₁ j / (2 * H))) ^ n := by
        have hrew : ((2 * H / T₀ j) * (1 - T₀ j / (2 * H))) /
            ((2 * H / T₁ j) * (1 + T₁ j / (2 * H))) =
            (T₁ j / T₀ j) * ((1 - T₀ j / (2 * H)) / (1 + T₁ j / (2 * H))) := by
          field_simp [(hT₀_pos j).ne', (hT₁_pos j).ne', hH_pos.ne']
        rw [hrew, mul_pow,
          adelicTransitionHeight_ratio_pow hn (hM₀ j) (hM₁ j) (hV j.1 j.2.le)
            (hV (j.1 + 1) (Nat.succ_le_of_lt j.2))]
      rw [← halg]
      push_cast
      rw [← div_pow]
      exact hpow_step
  · refine finset_prod_le_prod_real Finset.univ
      (fun j _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (fun j _ => ?_)
    have hle₀ : T₀ j ≤ H := (le_max_left _ _).trans (hdom j)
    have hle₁ : T₁ j ≤ H := (le_max_right _ _).trans (hdom j)
    have hH_pos : 0 < H := lt_of_lt_of_le (hT₀_pos j) hle₀
    have hnum : 2 * (⌊H / T₀ j⌋₊ : ℝ) + 1 ≤ (2 * H / T₀ j) * (1 + T₀ j / (2 * H)) := by
      have hid : (2 * H / T₀ j) * (1 + T₀ j / (2 * H)) = 2 * (H / T₀ j) + 1 := by
        field_simp [(hT₀_pos j).ne', hH_pos.ne']
      rw [hid]
      exact two_mul_floor_add_one_le_two_mul_add_one (div_pos hH_pos (hT₀_pos j)).le
    have hden : (2 * H / T₁ j) * (1 - T₁ j / (2 * H)) ≤ 2 * (⌊H / T₁ j⌋₊ : ℝ) + 1 := by
      have hid : (2 * H / T₁ j) * (1 - T₁ j / (2 * H)) = 2 * (H / T₁ j) - 1 := by
        field_simp [(hT₁_pos j).ne', hH_pos.ne']
      rw [hid]
      exact two_mul_sub_one_le_two_mul_floor_add_one (div_pos hH_pos (hT₁_pos j)).le
    have hnum_pos : 0 < (2 * H / T₀ j) * (1 + T₀ j / (2 * H)) :=
      mul_pos (div_pos (by linarith) (hT₀_pos j))
        (add_pos zero_lt_one (div_pos (hT₀_pos j) (by linarith)))
    have hden_pos : 0 < (2 * H / T₁ j) * (1 - T₁ j / (2 * H)) := by
      refine mul_pos (div_pos (by linarith) (hT₁_pos j)) ?_
      have hlt : T₁ j / (2 * H) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      linarith
    have hfl₀_nn : (0 : ℝ) ≤ 2 * (⌊H / T₀ j⌋₊ : ℝ) + 1 := by positivity
    have hfl₁_nn : (0 : ℝ) ≤ 2 * (⌊H / T₁ j⌋₊ : ℝ) + 1 := by positivity
    have hdiv_step : (2 * (⌊H / T₀ j⌋₊ : ℝ) + 1) / (2 * (⌊H / T₁ j⌋₊ : ℝ) + 1) ≤
        ((2 * H / T₀ j) * (1 + T₀ j / (2 * H))) /
          ((2 * H / T₁ j) * (1 - T₁ j / (2 * H))) :=
      div_le_div₀ hnum_pos.le hnum hden_pos hden
    have hpow_step := pow_le_pow_left₀ (div_nonneg hfl₀_nn hfl₁_nn) hdiv_step n
    have halg : (((2 * H / T₀ j) * (1 + T₀ j / (2 * H))) /
        ((2 * H / T₁ j) * (1 - T₁ j / (2 * H)))) ^ n =
        (M₁ j / M₀ j) * ((1 + T₀ j / (2 * H)) / (1 - T₁ j / (2 * H))) ^ n := by
      have hrew : ((2 * H / T₀ j) * (1 + T₀ j / (2 * H))) /
          ((2 * H / T₁ j) * (1 - T₁ j / (2 * H))) =
          (T₁ j / T₀ j) * ((1 + T₀ j / (2 * H)) / (1 - T₁ j / (2 * H))) := by
        field_simp [(hT₀_pos j).ne', (hT₁_pos j).ne', hH_pos.ne']
      rw [hrew, mul_pow,
        adelicTransitionHeight_ratio_pow hn (hM₀ j) (hM₁ j) (hV j.1 j.2.le)
          (hV (j.1 + 1) (Nat.succ_le_of_lt j.2))]
    rw [← halg]
    push_cast
    rw [← div_pow]
    exact hpow_step

/-- **Exact Asymptotic Discrete Lattice-Box Cancellation Theorem:**
As `H → ∞`, the discrete Newton-lattice box-count ratio between `(M₀, V)` and `(M₁, V)` converges
to the exact finite-place index ratio `∏ j : Fin D, (M₁ j / M₀ j)`, cancelling all Archimedean
volumes `V_k` with zero residual discrete constant. -/
theorem tendsto_adelicNewtonBox_card_ratio {D n : ℕ} (hn : 0 < n)
    {V : ℕ → ℝ} {M₀ M₁ : Fin D → ℝ}
    (hV : ∀ k ≤ D, 0 < V k)
    (hM₀ : ∀ j : Fin D, 0 < M₀ j) (hM₁ : ∀ j : Fin D, 0 < M₁ j) :
    Filter.Tendsto
      (fun H : ℝ =>
        ((adelicNewtonBox n (adelicTransitionHeight n V M₀) H).card : ℝ) /
          ((adelicNewtonBox n (adelicTransitionHeight n V M₁) H).card : ℝ))
      Filter.atTop
      (nhds (∏ j : Fin D, (M₁ j / M₀ j))) := by
  set T₀ := adelicTransitionHeight n V M₀
  set T₁ := adelicTransitionHeight n V M₁
  have hzero : ∀ c : ℝ, Filter.Tendsto (fun H : ℝ => c / (2 * H)) Filter.atTop (nhds 0) := by
    intro c
    have h1 : Filter.Tendsto (fun H : ℝ => (c / 2) * H⁻¹) Filter.atTop (nhds ((c / 2) * 0)) :=
      Filter.Tendsto.const_mul (c / 2) tendsto_inv_atTop_zero
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h1
  have hlo_lim : Filter.Tendsto
      (fun H : ℝ => ∏ j : Fin D, (M₁ j / M₀ j) *
        ((1 - T₀ j / (2 * H)) / (1 + T₁ j / (2 * H))) ^ n)
      Filter.atTop (nhds (∏ j : Fin D, (M₁ j / M₀ j))) := by
    suffices h : Filter.Tendsto
        (fun H : ℝ => ∏ j : Fin D, (M₁ j / M₀ j) *
          ((1 - T₀ j / (2 * H)) / (1 + T₁ j / (2 * H))) ^ n)
        Filter.atTop (nhds (∏ j : Fin D, (M₁ j / M₀ j) * (((1 - 0) / (1 + 0)) ^ n))) by
      simpa using h
    refine tendsto_finset_prod_real Finset.univ fun j _ => ?_
    refine Filter.Tendsto.const_mul (M₁ j / M₀ j) (Filter.Tendsto.pow ?_ n)
    exact Filter.Tendsto.div (tendsto_const_nhds.sub (hzero (T₀ j)))
      (tendsto_const_nhds.add (hzero (T₁ j))) (by norm_num)
  have hhi_lim : Filter.Tendsto
      (fun H : ℝ => ∏ j : Fin D, (M₁ j / M₀ j) *
        ((1 + T₀ j / (2 * H)) / (1 - T₁ j / (2 * H))) ^ n)
      Filter.atTop (nhds (∏ j : Fin D, (M₁ j / M₀ j))) := by
    suffices h : Filter.Tendsto
        (fun H : ℝ => ∏ j : Fin D, (M₁ j / M₀ j) *
          ((1 + T₀ j / (2 * H)) / (1 - T₁ j / (2 * H))) ^ n)
        Filter.atTop (nhds (∏ j : Fin D, (M₁ j / M₀ j) * (((1 + 0) / (1 - 0)) ^ n))) by
      simpa using h
    refine tendsto_finset_prod_real Finset.univ fun j _ => ?_
    refine Filter.Tendsto.const_mul (M₁ j / M₀ j) (Filter.Tendsto.pow ?_ n)
    exact Filter.Tendsto.div (tendsto_const_nhds.add (hzero (T₀ j)))
      (tendsto_const_nhds.sub (hzero (T₁ j))) (by norm_num)
  by_cases hD0 : D = 0
  · subst hD0
    have hconst : (fun H : ℝ =>
        ((adelicNewtonBox n T₀ H).card : ℝ) / ((adelicNewtonBox n T₁ H).card : ℝ)) =
        fun _ => (1 : ℝ) := by
      funext H
      simp [card_adelicNewtonBox]
    have hprod : (∏ j : Fin 0, (M₁ j / M₀ j)) = 1 := by simp
    rw [hconst, hprod]
    exact tendsto_const_nhds
  · have hDpos : 0 < D := Nat.pos_of_ne_zero hD0
    let H₀ : ℝ := Finset.univ.sup' ⟨⟨0, hDpos⟩, Finset.mem_univ _⟩
      (fun j : Fin D => max (T₀ j) (T₁ j))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop H₀] with H hH
      refine (adelicNewtonBox_ratio_multiplicative_sandwich hn hV hM₀ hM₁ ?_).1
      intro j
      exact (Finset.le_sup' (fun i : Fin D => max (T₀ i) (T₁ i)) (Finset.mem_univ j)).trans hH
    · filter_upwards [Filter.eventually_ge_atTop H₀] with H hH
      refine (adelicNewtonBox_ratio_multiplicative_sandwich hn hV hM₀ hM₁ ?_).2
      intro j
      exact (Finset.le_sup' (fun i : Fin D => max (T₀ i) (T₁ i)) (Finset.mem_univ j)).trans hH

end AdelicBoxAndCancellation

/-! ## Part II: Critical-Threshold Even Cardinalities & Single-Unit Height Collapse -/

section CriticalEvenCardinalitiesAndCollapse

/-- Unit forward difference `(Δ f)(x) = f(x + 1) - f(x)` on `ℕ → ℤ`. -/
def fwdDiff (f : ℕ → ℤ) (x : ℕ) : ℤ :=
  f (x + 1) - f x

/-- Finite Newton binomial evaluation `(newtonEval u)(x) = ∑_{k=1}^x u_k binom(x, k)`. -/
def newtonEval (u : ℕ → ℤ) (x : ℕ) : ℤ :=
  ∑ k ∈ Finset.Icc 1 x, u k * (Nat.choose x k : ℤ)

/-- Extracted Newton coefficient sequence `(newtonSeq f)_0 = 0`, `(newtonSeq f)_k = (Δ^k f)(0)`. -/
def newtonSeq (f : ℕ → ℤ) (k : ℕ) : ℤ :=
  if k = 0 then 0 else (fwdDiff^[k] f) 0

@[simp]
theorem newtonEval_zero (u : ℕ → ℤ) : newtonEval u 0 = 0 := by
  simp [newtonEval]

lemma fwdDiff_add (f g : ℕ → ℤ) :
    fwdDiff (fun x => f x + g x) = fun x => fwdDiff f x + fwdDiff g x := by
  funext x
  simp only [fwdDiff]
  ring

lemma fwdDiff_sub (f g : ℕ → ℤ) :
    fwdDiff (fun x => f x - g x) = fun x => fwdDiff f x - fwdDiff g x := by
  funext x
  simp only [fwdDiff]
  ring

lemma fwdDiff_neg (f : ℕ → ℤ) :
    fwdDiff (fun x => -f x) = fun x => -fwdDiff f x := by
  funext x
  simp only [fwdDiff]
  ring

lemma iterate_fwdDiff_sub (r : ℕ) (f g : ℕ → ℤ) :
    (fwdDiff^[r] (fun x => f x - g x)) = fun x => (fwdDiff^[r] f) x - (fwdDiff^[r] g) x := by
  induction r generalizing f g with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply,
      fwdDiff_sub, ih]

lemma iterate_fwdDiff_neg (r : ℕ) (f : ℕ → ℤ) :
    (fwdDiff^[r] (fun x => -f x)) = fun x => -(fwdDiff^[r] f) x := by
  induction r generalizing f with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, fwdDiff_neg, ih]

lemma fwdDiff_const_mul (c : ℤ) (f : ℕ → ℤ) :
    fwdDiff (fun x => c * f x) = fun x => c * fwdDiff f x := by
  funext x
  simp only [fwdDiff]
  ring

lemma fwdDiff_sum {ι : Type*} (s : Finset ι) (g : ι → ℕ → ℤ) :
    fwdDiff (fun x => ∑ i ∈ s, g i x) = fun x => ∑ i ∈ s, fwdDiff (g i) x := by
  funext x
  simp [fwdDiff, Finset.sum_sub_distrib]

lemma iterate_fwdDiff_sum {ι : Type*} (r : ℕ) (s : Finset ι) (g : ι → ℕ → ℤ) :
    (fwdDiff^[r] (fun x => ∑ i ∈ s, g i x)) = fun x => ∑ i ∈ s, (fwdDiff^[r] (g i)) x := by
  induction r generalizing g with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply, fwdDiff_sum, ih]
    funext x
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Function.iterate_succ_apply]

lemma iterate_fwdDiff_const_mul (r : ℕ) (c : ℤ) (f : ℕ → ℤ) :
    (fwdDiff^[r] (fun x => c * f x)) = fun x => c * (fwdDiff^[r] f) x := by
  induction r generalizing f with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, fwdDiff_const_mul, ih]

lemma fwdDiff_choose (k : ℕ) :
    fwdDiff (fun x => (Nat.choose x k : ℤ)) =
      fun x => if k = 0 then 0 else (Nat.choose x (k - 1) : ℤ) := by
  funext x
  cases k with
  | zero => simp [fwdDiff]
  | succ m =>
    simp only [fwdDiff, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
      Nat.choose_succ_succ, Nat.cast_add]
    ring

lemma iterate_fwdDiff_zero_fn (r : ℕ) :
    (fwdDiff^[r] (fun _ : ℕ => (0 : ℤ))) = fun _ => 0 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have h0 : fwdDiff (fun _ : ℕ => (0 : ℤ)) = fun _ => 0 := by
      funext x
      simp [fwdDiff]
    rw [Function.iterate_succ_apply, h0, ih]

lemma iterate_fwdDiff_choose (r k : ℕ) :
    (fwdDiff^[r] (fun x => (Nat.choose x k : ℤ))) =
      fun x => if k < r then 0 else (Nat.choose x (k - r) : ℤ) := by
  induction r generalizing k with
  | zero =>
    funext x
    simp
  | succ r ih =>
    rw [Function.iterate_succ_apply, fwdDiff_choose]
    cases k with
    | zero =>
      funext x
      simp [iterate_fwdDiff_zero_fn]
    | succ m =>
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, ih]
      funext x
      by_cases h : m < r
      · have h1 : m + 1 < r + 1 := Nat.succ_lt_succ h
        simp [h, h1]
      · have h1 : ¬ m + 1 < r + 1 := fun hlt => h (Nat.lt_of_succ_lt_succ hlt)
        simp [h, h1, Nat.succ_sub_succ_eq_sub]

lemma newtonEval_eq_sum_Icc_of_le (u : ℕ → ℤ) {x N : ℕ} (hx : x ≤ N) :
    newtonEval u x = ∑ k ∈ Finset.Icc 1 N, u k * (Nat.choose x k : ℤ) := by
  unfold newtonEval
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right hx) ?_
  intro k hkN hkx
  have hgt : x < k := by
    simp only [Finset.mem_Icc] at hkN hkx
    omega
  simp [Nat.choose_eq_zero_of_lt hgt]

/-- Explicit formula for the `r`-th iterated forward difference of `newtonEval u`. -/
theorem iterate_fwdDiff_newtonEval (u : ℕ → ℤ) {r : ℕ} (hr : 1 ≤ r) (x : ℕ) :
    (fwdDiff^[r] (newtonEval u)) x =
      ∑ k ∈ Finset.Icc r (x + r), u k * (Nat.choose x (k - r) : ℤ) := by
  have hagree : ∀ m ≤ r, ∀ y : ℕ, y + m ≤ x + r →
      (fwdDiff^[m] (newtonEval u)) y =
        (fwdDiff^[m] (fun t => ∑ k ∈ Finset.Icc 1 (x + r), u k * (Nat.choose t k : ℤ))) y := by
    intro m hm
    induction m with
    | zero =>
      intro y hy
      exact newtonEval_eq_sum_Icc_of_le u (by omega)
    | succ m ihm =>
      intro y hy
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      simp only [fwdDiff]
      rw [ihm (by omega) (y + 1) (by omega), ihm (by omega) y (by omega)]
  rw [hagree r le_rfl x (by omega), iterate_fwdDiff_sum]
  simp_rw [iterate_fwdDiff_const_mul, iterate_fwdDiff_choose]
  have hsplit : Finset.Icc 1 (x + r) = Finset.Icc 1 (r - 1) ∪ Finset.Icc r (x + r) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 1 (r - 1)) (Finset.Icc r (x + r)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_Icc] at hk1 hk2
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have hzero : ∑ k ∈ Finset.Icc 1 (r - 1),
      u k * (if k < r then 0 else (Nat.choose x (k - r) : ℤ)) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have hkr : k < r := by
      have h2 := (Finset.mem_Icc.mp hk).2
      omega
    simp [hkr]
  rw [hzero, zero_add]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hnk : ¬ k < r := not_lt.mpr (Finset.mem_Icc.mp hk).1
  simp [hnk]

/-- Recovering Newton coefficients from `newtonEval u` via `newtonSeq` is the exact left inverse. -/
theorem newtonSeq_newtonEval {u : ℕ → ℤ} (hu0 : u 0 = 0) :
    newtonSeq (newtonEval u) = u := by
  funext k
  cases k with
  | zero => simp [newtonSeq, hu0]
  | succ m =>
    have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
    simp only [newtonSeq, Nat.add_one_ne_zero, ↓reduceIte]
    rw [iterate_fwdDiff_newtonEval u hm1 0]
    simp

lemma eq_zero_of_forall_iterate_fwdDiff_zero {h : ℕ → ℤ}
    (h0 : ∀ r : ℕ, (fwdDiff^[r] h) 0 = 0) : ∀ x : ℕ, h x = 0 := by
  suffices hall : ∀ x r : ℕ, (fwdDiff^[r] h) x = 0 from fun x => hall x 0
  intro x
  induction x with
  | zero => exact h0
  | succ x ih =>
    intro r
    have hstep : (fwdDiff^[r + 1] h) x = (fwdDiff^[r] h) (x + 1) - (fwdDiff^[r] h) x := by
      rw [Function.iterate_succ_apply']
      rfl
    have h1 := ih r
    have h2 := ih (r + 1)
    omega

/-- Evaluating `newtonSeq f` via `newtonEval` recovers every map `f : ℕ → ℤ` with `f 0 = 0`. -/
theorem newtonEval_newtonSeq {f : ℕ → ℤ} (hf0 : f 0 = 0) :
    newtonEval (newtonSeq f) = f := by
  funext x
  have hdiff : (fun t => f t - newtonEval (newtonSeq f) t) x = 0 := by
    refine eq_zero_of_forall_iterate_fwdDiff_zero (h := fun t => f t - newtonEval (newtonSeq f) t)
      (fun r => ?_) x
    rw [iterate_fwdDiff_sub]
    cases r with
    | zero => simp [hf0]
    | succ m =>
      dsimp only
      have hseq := congrFun (newtonSeq_newtonEval (u := newtonSeq f) (by simp [newtonSeq])) (m + 1)
      simp only [newtonSeq, Nat.add_one_ne_zero, ↓reduceIte] at hseq
      omega
  dsimp only at hdiff
  omega

/-- Genuine polynomiality on `ℕ → ℤ`: agreement at every `x : ℕ` with some `P ∈ ℚ[X]`. -/
def IsPolynomialJet (f : ℕ → ℤ) : Prop :=
  ∃ P : Polynomial ℚ, ∀ x : ℕ, (f x : ℚ) = P.eval (x : ℚ)

/-- Falling-factorial polynomial `X (X - 1) ... (X - (k - 1))` over `ℚ`. -/
noncomputable def fallingPoly : ℕ → Polynomial ℚ
  | 0 => 1
  | k + 1 => fallingPoly k * (Polynomial.X - Polynomial.C (k : ℚ))

lemma eval_fallingPoly (k x : ℕ) :
    (fallingPoly k).eval (x : ℚ) = ((Nat.descFactorial x k : ℕ) : ℚ) := by
  induction k with
  | zero => simp [fallingPoly]
  | succ k ih =>
    rw [fallingPoly, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, ih, Nat.descFactorial_succ]
    by_cases hkx : k ≤ x
    · push_cast [Nat.cast_sub hkx]
      ring
    · have hlt : x < k := Nat.lt_of_not_ge hkx
      rw [Nat.descFactorial_of_lt hlt]
      simp

/-- Forward difference operator `Q(X + 1) - Q(X)` on `ℚ[X]`. -/
noncomputable def polyFwdDiff (Q : Polynomial ℚ) : Polynomial ℚ :=
  Q.comp (Polynomial.X + 1) - Q

lemma eval_iterate_polyFwdDiff (r : ℕ) (P : Polynomial ℚ) (f : ℕ → ℤ)
    (hf : ∀ x : ℕ, (f x : ℚ) = P.eval (x : ℚ)) :
    ∀ x : ℕ, ((fwdDiff^[r] f) x : ℚ) = (polyFwdDiff^[r] P).eval (x : ℚ) := by
  induction r generalizing P f with
  | zero => exact hf
  | succ r ih =>
    have hstep : ∀ x : ℕ, ((fwdDiff f) x : ℚ) = (polyFwdDiff P).eval (x : ℚ) := by
      intro x
      simp only [fwdDiff, Int.cast_sub, hf (x + 1), hf x, polyFwdDiff, Polynomial.eval_sub,
        Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
        Nat.cast_add, Nat.cast_one]
    intro x
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih (polyFwdDiff P) (fwdDiff f) hstep x

lemma polyFwdDiff_C (q : ℚ) : polyFwdDiff (Polynomial.C q) = 0 := by
  simp [polyFwdDiff]

lemma polyFwdDiff_add (A B : Polynomial ℚ) :
    polyFwdDiff (A + B) = polyFwdDiff A + polyFwdDiff B := by
  simp only [polyFwdDiff, Polynomial.add_comp]
  ring

lemma natDegree_finset_sum_le_rat {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℚ) (B : ℕ)
    (h : ∀ i ∈ s, (f i).natDegree ≤ B) :
    (∑ i ∈ s, f i).natDegree ≤ B := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma eval_finset_sum_rat {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℚ) (q : ℚ) :
    (∑ i ∈ s, f i).eval q = ∑ i ∈ s, (f i).eval q := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Polynomial.eval_add, ih, Finset.sum_insert ha]

lemma natDegree_polyFwdDiff_X_pow {m : ℕ} (_hm : 1 ≤ m) :
    (polyFwdDiff (Polynomial.X ^ m)).natDegree ≤ m - 1 := by
  unfold polyFwdDiff
  rw [Polynomial.X_pow_comp, add_pow (Polynomial.X : Polynomial ℚ) 1 m, Finset.sum_range_succ]
  simp only [Nat.sub_self, pow_zero, one_pow, mul_one, Nat.choose_self, Nat.cast_one,
    add_sub_cancel_right]
  refine natDegree_finset_sum_le_rat _ _ _ fun j hj => ?_
  have hjm : j ≤ m - 1 := by
    have hlt := Finset.mem_range.mp hj
    omega
  rw [← Polynomial.C_eq_natCast]
  exact (Polynomial.natDegree_mul_C_le _ _).trans
    ((Polynomial.natDegree_X_pow_le j).trans hjm)

lemma polyFwdDiff_eq_zero_of_natDegree_eq_zero {Q : Polynomial ℚ} (hQ : Q.natDegree = 0) :
    polyFwdDiff Q = 0 := by
  rw [Polynomial.eq_C_of_natDegree_eq_zero hQ]
  exact polyFwdDiff_C _

lemma natDegree_polyFwdDiff_le_pred {Q : Polynomial ℚ} {d : ℕ}
    (_hd : 1 ≤ d) (hQ : Q.natDegree ≤ d) :
    (polyFwdDiff Q).natDegree ≤ d - 1 := by
  rw [Q.as_sum_range' (d + 1) (Nat.lt_succ_of_le hQ)]
  have hsum : ∀ n : ℕ, polyFwdDiff (∑ i ∈ Finset.range n, Polynomial.monomial i (Q.coeff i)) =
      ∑ i ∈ Finset.range n, polyFwdDiff (Polynomial.monomial i (Q.coeff i)) := by
    intro n
    induction n with
    | zero => simp [polyFwdDiff]
    | succ n ih => rw [Finset.sum_range_succ, polyFwdDiff_add, ih, Finset.sum_range_succ]
  rw [hsum]
  refine natDegree_finset_sum_le_rat _ _ _ fun i hi => ?_
  rw [← Polynomial.C_mul_X_pow_eq_monomial]
  have hcmul : polyFwdDiff (Polynomial.C (Q.coeff i) * Polynomial.X ^ i) =
      Polynomial.C (Q.coeff i) * polyFwdDiff (Polynomial.X ^ i) := by
    simp only [polyFwdDiff, Polynomial.mul_comp, Polynomial.C_comp]
    ring
  rw [hcmul]
  cases i with
  | zero =>
    simp [polyFwdDiff]
  | succ j =>
    have hj_le : j ≤ d - 1 := by
      have hlt := Finset.mem_range.mp hi
      omega
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      ((natDegree_polyFwdDiff_X_pow (Nat.succ_pos j)).trans hj_le)

lemma iterate_polyFwdDiff_eq_zero :
    ∀ (d : ℕ) (Q : Polynomial ℚ), Q.natDegree ≤ d → (polyFwdDiff^[d + 1] Q) = 0
  | 0, Q, hQ => by
    simp [polyFwdDiff_eq_zero_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hQ)]
  | d + 1, Q, hQ => by
    rw [Function.iterate_succ_apply]
    exact iterate_polyFwdDiff_eq_zero d (polyFwdDiff Q)
      (natDegree_polyFwdDiff_le_pred (Nat.succ_pos d) hQ)

/-- **Exact Characterization of Polynomial Jets:** `f : ℕ → ℤ` (with `f 0 = 0`) agrees with a
rational polynomial on `ℕ` if and only if its Newton sequence `newtonSeq f` has finite support. -/
theorem isPolynomialJet_iff_eventually_zero {f : ℕ → ℤ} (hf0 : f 0 = 0) :
    IsPolynomialJet f ↔ ∃ D : ℕ, ∀ k > D, newtonSeq f k = 0 := by
  constructor
  · rintro ⟨P, hP⟩
    refine ⟨P.natDegree, fun k hk => ?_⟩
    have hk_ne : k ≠ 0 := by omega
    simp only [newtonSeq, hk_ne, ↓reduceIte]
    have heval := eval_iterate_polyFwdDiff k P f hP 0
    have hzero : (polyFwdDiff^[k] P) = 0 := by
      have hdecomp : k = (k - (P.natDegree + 1)) + (P.natDegree + 1) := by omega
      rw [hdecomp, Function.iterate_add_apply,
        iterate_polyFwdDiff_eq_zero P.natDegree P le_rfl]
      have h0 : ∀ m : ℕ, (polyFwdDiff^[m] (0 : Polynomial ℚ)) = 0 := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih =>
          rw [Function.iterate_succ_apply]
          simpa [polyFwdDiff] using ih
      exact h0 _
    rw [hzero, Polynomial.eval_zero] at heval
    exact_mod_cast heval
  · rintro ⟨D, hD⟩
    let P : Polynomial ℚ := ∑ k ∈ Finset.Icc 1 D,
      Polynomial.C ((newtonSeq f k : ℚ) * ((k.factorial : ℚ)⁻¹)) * fallingPoly k
    refine ⟨P, fun x => ?_⟩
    rw [← newtonEval_newtonSeq hf0]
    have htrunc : newtonEval (newtonSeq f) x =
        ∑ k ∈ Finset.Icc 1 D, newtonSeq f k * (Nat.choose x k : ℤ) := by
      by_cases hxD : x ≤ D
      · exact newtonEval_eq_sum_Icc_of_le (newtonSeq f) hxD
      · unfold newtonEval
        symm
        refine Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega)) ?_
        intro k hkx hkD
        have hgt : D < k := by
          simp only [Finset.mem_Icc] at hkx hkD
          omega
        simp [hD k hgt]
    rw [htrunc, Int.cast_sum, eval_finset_sum_rat]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, eval_fallingPoly,
      Nat.descFactorial_eq_factorial_mul_choose]
    have hfac : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    push_cast
    field_simp [hfac]

/-- Global arithmetic congruence preservation on `ℕ → ℤ`: `f(x + m) ≡ f(x) (mod m)` for all
`x : ℕ` and `m ≥ 1`. -/
def IsCongruencePreserving (f : ℕ → ℤ) : Prop :=
  ∀ (x m : ℕ), 1 ≤ m → (m : ℤ) ∣ (f (x + m) - f x)

/-- Universal super-multiplicative divided-congruence modulus sequence (independent of the target
cardinality index `m`), satisfying `k! ∣ jetMod k` and `lcm(1, ..., k) ∣ jetMod k`. -/
def jetMod : ℕ → ℕ
  | 0 => 1
  | 1 => 4
  | k + 2 => (k + 2) * 2 ^ (4 * k + 18) * jetMod (k + 1)

theorem jetMod_pos : ∀ k : ℕ, 1 ≤ jetMod k
  | 0 => le_rfl
  | 1 => by norm_num [jetMod]
  | k + 2 => by
    rw [jetMod]
    exact Nat.mul_pos (Nat.mul_pos (by omega) (Nat.two_pow_pos (4 * k + 18))) (jetMod_pos (k + 1))

theorem jetMod_step_eq {r : ℕ} (hr : 2 ≤ r) :
    jetMod r = r * 2 ^ (4 * r + 10) * jetMod (r - 1) := by
  rcases Nat.exists_eq_add_of_le hr with ⟨k, rfl⟩
  rw [show 2 + k = k + 2 by omega, jetMod]
  congr 2

theorem self_lt_jetMod : ∀ k : ℕ, k < jetMod k
  | 0 => by simp [jetMod]
  | 1 => by norm_num [jetMod]
  | k + 2 => by
    rw [jetMod]
    have h1 : 1 ≤ jetMod (k + 1) := jetMod_pos (k + 1)
    have h2 : 2 ≤ 2 ^ (4 * k + 18) :=
      le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h3 : 2 ≤ 2 ^ (4 * k + 18) * jetMod (k + 1) := by nlinarith
    calc
      k + 2 < (k + 2) * 2 := by omega
      _ ≤ (k + 2) * (2 ^ (4 * k + 18) * jetMod (k + 1)) := Nat.mul_le_mul_left (k + 2) h3
      _ = (k + 2) * 2 ^ (4 * k + 18) * jetMod (k + 1) := (Nat.mul_assoc _ _ _).symm

theorem jetMod_dvd_of_le {r k : ℕ} (hrk : r ≤ k) : jetMod r ∣ jetMod k := by
  induction k with
  | zero =>
    obtain rfl : r = 0 := Nat.eq_zero_of_le_zero hrk
    exact dvd_rfl
  | succ m ih =>
    rcases eq_or_lt_of_le hrk with rfl | hlt
    · exact dvd_rfl
    · have hrm : r ≤ m := Nat.lt_succ_iff.mp hlt
      refine dvd_trans (ih hrm) ?_
      cases m with
      | zero => simp [jetMod]
      | succ t =>
        rw [jetMod]
        exact dvd_mul_left (jetMod (t + 1)) _

theorem jetMod_mono {r k : ℕ} (hrk : r ≤ k) : jetMod r ≤ jetMod k :=
  Nat.le_of_dvd (jetMod_pos k) (jetMod_dvd_of_le hrk)

theorem factorial_dvd_jetMod : ∀ k : ℕ, k.factorial ∣ jetMod k
  | 0 => dvd_rfl
  | 1 => by norm_num [jetMod]
  | k + 2 => by
    rw [jetMod, Nat.factorial_succ]
    have hmul : (k + 2) * (k + 1).factorial ∣ (k + 2) * jetMod (k + 1) :=
      Nat.mul_dvd_mul_left (k + 2) (factorial_dvd_jetMod (k + 1))
    refine dvd_trans hmul ?_
    rw [mul_assoc]
    exact ⟨2 ^ (4 * k + 18), by ring⟩

/-- Every modulus `lcmUpTo k = lcm(1, ..., k)` from `ArithmeticJets.SimultaneousMinima` divides
`jetMod k`. -/
theorem lcmUpTo_dvd_jetMod (k : ℕ) :
    ArithmeticJets.SimultaneousMinima.lcmUpTo k ∣ jetMod k := by
  refine dvd_trans ?_ (factorial_dvd_jetMod k)
  unfold ArithmeticJets.SimultaneousMinima.lcmUpTo Nat.lcmUpto
  refine Finset.lcm_dvd fun j hj => ?_
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · simp at hj
  · exact Nat.dvd_factorial hjpos (Finset.mem_Ioc.mp hj).2

/-- Intrinsic translation-invariant divided-difference congruence condition on `f : ℕ → ℤ`:
for every order `r ≥ 1` and basepoint `x : ℕ`, `jetMod r ∣ (Δ^r f)(x)`. -/
def IsDividedCongruenceJet (f : ℕ → ℤ) : Prop :=
  ∀ (r x : ℕ), 1 ≤ r → (jetMod r : ℤ) ∣ (fwdDiff^[r] f) x

/-- Exact Newton-coefficient characterization of `IsDividedCongruenceJet`. -/
theorem isDividedCongruenceJet_iff_newtonSeq {f : ℕ → ℤ} (hf0 : f 0 = 0) :
    IsDividedCongruenceJet f ↔ ∀ k ≥ 1, (jetMod k : ℤ) ∣ newtonSeq f k := by
  constructor
  · intro hf k hk
    have hk0 : k ≠ 0 := by omega
    simpa [newtonSeq, hk0] using hf k 0 hk
  · intro hu r x hr
    rw [← newtonEval_newtonSeq hf0, iterate_fwdDiff_newtonEval (newtonSeq f) hr x]
    refine Finset.dvd_sum fun k hk => ?_
    have hrk : r ≤ k := (Finset.mem_Icc.mp hk).1
    have hdvd_mod : (jetMod r : ℤ) ∣ (jetMod k : ℤ) :=
      Int.natCast_dvd_natCast.mpr (jetMod_dvd_of_le hrk)
    exact dvd_mul_of_dvd_left (dvd_trans hdvd_mod (hu k (hr.trans hrk))) _

lemma descFactorial_cast_succ (y k : ℕ) :
    ((Nat.descFactorial y (k + 1) : ℕ) : ℤ) =
      ((y : ℤ) - (k : ℤ)) * ((Nat.descFactorial y k : ℕ) : ℤ) := by
  rw [Nat.descFactorial_succ]
  by_cases hky : k ≤ y
  · push_cast [Nat.cast_sub hky]
    ring
  · have hlt : y < k := Nat.lt_of_not_ge hky
    rw [Nat.descFactorial_of_lt hlt]
    simp

lemma dvd_descFactorial_add_sub (x m k : ℕ) :
    (m : ℤ) ∣ ((Nat.descFactorial (x + m) k : ℕ) : ℤ) - ((Nat.descFactorial x k : ℕ) : ℤ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [descFactorial_cast_succ, descFactorial_cast_succ]
    have hid : (((x + m : ℕ) : ℤ) - (k : ℤ)) * ((Nat.descFactorial (x + m) k : ℕ) : ℤ) -
        ((x : ℤ) - (k : ℤ)) * ((Nat.descFactorial x k : ℕ) : ℤ) =
        (m : ℤ) * ((Nat.descFactorial (x + m) k : ℕ) : ℤ) +
          ((x : ℤ) - (k : ℤ)) *
            (((Nat.descFactorial (x + m) k : ℕ) : ℤ) - ((Nat.descFactorial x k : ℕ) : ℤ)) := by
      push_cast
      ring
    rw [hid]
    exact dvd_add (dvd_mul_right (m : ℤ) _) (dvd_mul_of_dvd_right ih _)

/-- Every `IsDividedCongruenceJet` map vanishing at `0` is globally congruence-preserving
(`f(x + m) ≡ f(x) (mod m)` for all `x : ℕ` and `m ≥ 1`, hence modulo every prime power `p^j`). -/
theorem isDividedCongruenceJet_imp_congruencePreserving {f : ℕ → ℤ} (hf0 : f 0 = 0)
    (hf : IsDividedCongruenceJet f) : IsCongruencePreserving f := by
  have hu := (isDividedCongruenceJet_iff_newtonSeq hf0).mp hf
  intro x m _hm
  rw [← newtonEval_newtonSeq hf0,
    newtonEval_eq_sum_Icc_of_le (newtonSeq f) (Nat.le_add_right x m),
    newtonEval_eq_sum_Icc_of_le (newtonSeq f) le_rfl, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun k hk => ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hfac_dvd : (k.factorial : ℤ) ∣ newtonSeq f k :=
    dvd_trans (Int.natCast_dvd_natCast.mpr (factorial_dvd_jetMod k)) (hu k hk1)
  rcases hfac_dvd with ⟨q, hq⟩
  have hrew : ∀ y : ℕ, newtonSeq f k * (Nat.choose y k : ℤ) =
      q * ((Nat.descFactorial y k : ℕ) : ℤ) := by
    intro y
    calc
      newtonSeq f k * (Nat.choose y k : ℤ) =
          q * ((k.factorial : ℤ) * (Nat.choose y k : ℤ)) := by
        rw [hq]
        ring
      _ = q * ((k.factorial * Nat.choose y k : ℕ) : ℤ) := by
        push_cast
        ring
      _ = q * ((Nat.descFactorial y k : ℕ) : ℤ) := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]
  rw [hrew (x + m), hrew x, ← mul_sub]
  exact dvd_mul_of_dvd_right (dvd_descFactorial_add_sub x m k) q

/-! ### Explicit Even-Cardinality Family `2 * m` (`0, 2, 4, 6, ...`) & Single-Unit Collapse -/

/-- Starting jump degree `k₀(m) = 2 * (m + 1) ≥ 4` for target even cardinality `2 * m`. -/
def startDeg (m : ℕ) : ℕ :=
  2 * (m + 1)

/-- Alternating Newton coefficient sequence `branchNewton m c` for signed branch index `c : ℤ`. -/
def branchNewton (m : ℕ) (c : ℤ) (k : ℕ) : ℤ :=
  if k = startDeg m then c * (jetMod (startDeg m) : ℤ)
  else if startDeg m < k ∧ Even (k - startDeg m) then
    (if 0 ≤ c then (1 : ℤ) else -1) *
      (if Even ((k - startDeg m) / 2) then (jetMod k : ℤ) else -(jetMod k : ℤ))
  else 0

/-- Constructive nonpolynomial congruence-preserving arithmetic jet for parameter `(m, c)`. -/
def branchJet (m : ℕ) (c : ℤ) : ℕ → ℤ :=
  newtonEval (branchNewton m c)

theorem branchNewton_zero (m : ℕ) (c : ℤ) : branchNewton m c 0 = 0 := by
  have hk0 : 0 ≠ startDeg m := by unfold startDeg; omega
  have hlt : ¬ startDeg m < 0 := by omega
  simp [branchNewton, hk0, hlt]

theorem branchNewton_neg (m : ℕ) {c : ℤ} (hc : c ≠ 0) (k : ℕ) :
    branchNewton m (-c) k = -branchNewton m c k := by
  unfold branchNewton
  by_cases h1 : k = startDeg m
  · simp [h1]
  · by_cases h2 : startDeg m < k ∧ Even (k - startDeg m)
    · simp only [h1, h2.1, h2.2, and_self, ↓reduceIte]
      by_cases hpos : 0 ≤ c
      · have hneg : ¬ 0 ≤ -c := by omega
        simp only [hpos, hneg, ↓reduceIte]
        ring
      · have hneg : 0 ≤ -c := by omega
        simp only [hpos, hneg, ↓reduceIte]
        ring
    · simp [h1, h2]

theorem branchJet_neg (m : ℕ) {c : ℤ} (hc : c ≠ 0) :
    branchJet m (-c) = fun x => -branchJet m c x := by
  funext x
  simp only [branchJet, newtonEval, branchNewton_neg m hc, neg_mul, Finset.sum_neg_distrib]

theorem branchJet_zero_apply (m : ℕ) (c : ℤ) : branchJet m c 0 = 0 :=
  newtonEval_zero _

theorem branchJet_isDividedCongruenceJet (m : ℕ) (c : ℤ) :
    IsDividedCongruenceJet (branchJet m c) := by
  rw [isDividedCongruenceJet_iff_newtonSeq (branchJet_zero_apply m c)]
  rw [branchJet, newtonSeq_newtonEval (branchNewton_zero m c)]
  intro k _
  unfold branchNewton
  by_cases h1 : k = startDeg m
  · subst h1
    simp
  · by_cases h2 : startDeg m < k ∧ Even (k - startDeg m)
    · simp only [h1, h2, ↓reduceIte]
      by_cases hc : 0 ≤ c <;> by_cases he : Even ((k - startDeg m) / 2) <;> simp [hc, he]
    · simp [h1, h2]

theorem branchJet_not_isPolynomialJet (m : ℕ) (c : ℤ) :
    ¬ IsPolynomialJet (branchJet m c) := by
  rw [isPolynomialJet_iff_eventually_zero (branchJet_zero_apply m c)]
  rw [branchJet, newtonSeq_newtonEval (branchNewton_zero m c)]
  rintro ⟨D, hD⟩
  let k := startDeg m + 2 * (D + 1)
  have hkD : D < k := by dsimp [k, startDeg]; omega
  have hkk0 : startDeg m < k := by dsimp [k]; omega
  have hk_ne : k ≠ startDeg m := by dsimp [k]; omega
  have hev : Even (k - startDeg m) := ⟨D + 1, by dsimp [k]; omega⟩
  have hval := hD k hkD
  simp only [branchNewton, hk_ne, hkk0, hev, and_self, ↓reduceIte] at hval
  have hmod_pos : (0 : ℤ) < (jetMod k : ℤ) := by exact_mod_cast jetMod_pos k
  by_cases hc : 0 ≤ c <;> by_cases he : Even ((k - startDeg m) / 2) <;>
    simp only [hc, he, ↓reduceIte] at hval <;> linarith

/-- Finite set `{1, ..., m} ∪ {-m, ..., -1}` of `2 * m` nonzero branch parameters. -/
def branchIndices (m : ℕ) : Finset ℤ :=
  Finset.Icc (1 : ℤ) (m : ℤ) ∪ Finset.Icc (-(m : ℤ)) (-1 : ℤ)

theorem mem_branchIndices_iff {m : ℕ} {c : ℤ} :
    c ∈ branchIndices m ↔ (1 ≤ c ∧ c ≤ (m : ℤ)) ∨ (-(m : ℤ) ≤ c ∧ c ≤ -1) := by
  simp [branchIndices, Finset.mem_union, Finset.mem_Icc]

theorem card_branchIndices (m : ℕ) : (branchIndices m).card = 2 * m := by
  unfold branchIndices
  have hdisj : Disjoint (Finset.Icc (1 : ℤ) (m : ℤ)) (Finset.Icc (-(m : ℤ)) (-1 : ℤ)) := by
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    simp only [Finset.mem_Icc] at hc1 hc2
    omega
  rw [Finset.card_union_of_disjoint hdisj, Int.card_Icc, Int.card_Icc]
  omega

/-- Finite set of `2 * m` explicit nonpolynomial congruence-preserving jets. -/
noncomputable def evenCardJetFinset (m : ℕ) : Finset (ℕ → ℤ) :=
  (branchIndices m).image (branchJet m)

theorem branchJet_injective (m : ℕ) : Function.Injective (branchJet m) := by
  intro c₁ c₂ h
  have hseq : newtonSeq (branchJet m c₁) (startDeg m) =
      newtonSeq (branchJet m c₂) (startDeg m) := by rw [h]
  rw [branchJet, branchJet, newtonSeq_newtonEval (branchNewton_zero m c₁),
    newtonSeq_newtonEval (branchNewton_zero m c₂)] at hseq
  simp only [branchNewton, ↓reduceIte] at hseq
  have hmod_ne : (jetMod (startDeg m) : ℤ) ≠ 0 := by
    have hpos := jetMod_pos (startDeg m)
    omega
  exact mul_right_cancel₀ hmod_ne hseq

theorem card_evenCardJetFinset (m : ℕ) : (evenCardJetFinset m).card = 2 * m := by
  rw [evenCardJetFinset, Finset.card_image_of_injective _ (branchJet_injective m),
    card_branchIndices]

/-- Auxiliary height cap for `m ≥ 1`: linear ramp `r` below `startDeg m`, and the endpoint maximum
`max |branchJet m 1 r| |branchJet m m r|` at `r ≥ startDeg m`. -/
def posHeightCap (m r : ℕ) : ℕ :=
  if r < startDeg m then r
  else max (branchJet m 1 r).natAbs (branchJet m (m : ℤ) r).natAbs

/-- Prescribed integer height cap realizing exact nonpolynomial cardinality `2 * m`, with
`criticalHeightCap 0 r = criticalHeightCap 1 r - 1` encoding single-unit height collapse. -/
def criticalHeightCap (m r : ℕ) : ℕ :=
  match m with
  | 0 => posHeightCap 1 r - 1
  | m' + 1 => posHeightCap (m' + 1) r

@[simp]
theorem criticalHeightCap_zero_right (m : ℕ) : criticalHeightCap m 0 = 0 := by
  cases m with
  | zero =>
    have h0 : 0 < startDeg 1 := by unfold startDeg; omega
    simp [criticalHeightCap, posHeightCap, h0]
  | succ m' =>
    have h0 : 0 < startDeg (m' + 1) := by unfold startDeg; omega
    simp [criticalHeightCap, posHeightCap, h0]

theorem criticalHeightCap_zero_eq_sub_one (r : ℕ) :
    criticalHeightCap 0 r = criticalHeightCap 1 r - 1 := rfl

/-! ### Dominance & Convexity Lemmas for the Critical Height Caps -/

lemma abs_affine_le_max_endpoints {A B c M : ℤ} (hc1 : 1 ≤ c) (hcM : c ≤ M) :
    |A + c * B| ≤ max |A + 1 * B| |A + M * B| := by
  rw [abs_le]
  have h1 := le_abs_self (A + 1 * B)
  have h2 := neg_le_abs (A + 1 * B)
  have h3 := le_abs_self (A + M * B)
  have h4 := neg_le_abs (A + M * B)
  by_cases hB : 0 ≤ B
  · have hlo : A + 1 * B ≤ A + c * B := by nlinarith
    have hhi : A + c * B ≤ A + M * B := by nlinarith
    exact ⟨by linarith [le_max_left |A + 1 * B| |A + M * B|],
      by linarith [le_max_right |A + 1 * B| |A + M * B|]⟩
  · have hlo : A + M * B ≤ A + c * B := by nlinarith
    have hhi : A + c * B ≤ A + 1 * B := by nlinarith
    exact ⟨by linarith [le_max_right |A + 1 * B| |A + M * B|],
      by linarith [le_max_left |A + 1 * B| |A + M * B|]⟩

lemma branchJet_affine_decomp {m r : ℕ} (hr : startDeg m ≤ r) {c : ℤ} (hc : 1 ≤ c) :
    branchJet m c r =
      (∑ k ∈ Finset.Icc (startDeg m + 1) r, branchNewton m 1 k * (Nat.choose r k : ℤ)) +
        c * ((jetMod (startDeg m) : ℤ) * (Nat.choose r (startDeg m) : ℤ)) := by
  unfold branchJet newtonEval
  have hk0_pos : 1 ≤ startDeg m := by unfold startDeg; omega
  have hsplit : Finset.Icc 1 r =
      Finset.Icc 1 (startDeg m - 1) ∪ ({startDeg m} ∪ Finset.Icc (startDeg m + 1) r) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]
    omega
  have hdisj1 : Disjoint (Finset.Icc 1 (startDeg m - 1))
      ({startDeg m} ∪ Finset.Icc (startDeg m + 1) r) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton] at hk1 hk2
    omega
  have hdisj2 : Disjoint ({startDeg m} : Finset ℕ) (Finset.Icc (startDeg m + 1) r) := by
    simp [Finset.mem_Icc]
  rw [hsplit, Finset.sum_union hdisj1, Finset.sum_union hdisj2, Finset.sum_singleton]
  have hlow : ∑ k ∈ Finset.Icc 1 (startDeg m - 1),
      branchNewton m c k * (Nat.choose r k : ℤ) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have hlt : k < startDeg m := by
      have h2 := (Finset.mem_Icc.mp hk).2
      omega
    have hne : k ≠ startDeg m := by omega
    have hng : ¬ startDeg m < k := by omega
    simp [branchNewton, hne, hng]
  have hmid : branchNewton m c (startDeg m) = c * (jetMod (startDeg m) : ℤ) := by
    simp [branchNewton]
  have hhigh : ∑ k ∈ Finset.Icc (startDeg m + 1) r,
      branchNewton m c k * (Nat.choose r k : ℤ) =
      ∑ k ∈ Finset.Icc (startDeg m + 1) r,
        branchNewton m 1 k * (Nat.choose r k : ℤ) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hgt : startDeg m < k := by
      have h1 := (Finset.mem_Icc.mp hk).1
      omega
    have hne : k ≠ startDeg m := by omega
    have hc0 : 0 ≤ c := by omega
    simp [branchNewton, hne, hgt, hc0]
  rw [hlow, hmid, hhigh]
  ring

lemma branchJet_le_posHeightCap {m : ℕ} (hm : 1 ≤ m) {c : ℤ}
    (hc : c ∈ branchIndices m) (r : ℕ) :
    |branchJet m c r| ≤ (posHeightCap m r : ℤ) := by
  have hpos_case : ∀ c' : ℤ, 1 ≤ c' → c' ≤ (m : ℤ) →
      |branchJet m c' r| ≤ (posHeightCap m r : ℤ) := by
    intro c' hc1 hcm
    unfold posHeightCap
    split_ifs with hlt
    · have hzero : branchJet m c' r = 0 := by
        unfold branchJet newtonEval
        refine Finset.sum_eq_zero fun k hk => ?_
        have hkr : k < startDeg m := lt_of_le_of_lt (Finset.mem_Icc.mp hk).2 hlt
        have hne : k ≠ startDeg m := by omega
        have hng : ¬ startDeg m < k := by omega
        simp [branchNewton, hne, hng]
      rw [hzero, abs_zero]
      exact Nat.cast_nonneg r
    · have hr : startDeg m ≤ r := Nat.not_lt.mp hlt
      have hm1 : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
      rw [Nat.cast_max, Int.natCast_natAbs, Int.natCast_natAbs,
        branchJet_affine_decomp hr hc1, branchJet_affine_decomp hr le_rfl,
        branchJet_affine_decomp hr hm1]
      exact abs_affine_le_max_endpoints hc1 hcm
  rcases mem_branchIndices_iff.mp hc with ⟨hc1, hcm⟩ | ⟨hcm, hc1⟩
  · exact hpos_case c hc1 hcm
  · have hc_ne : c ≠ 0 := by omega
    have hneg_eq : branchJet m c r = -branchJet m (-c) r := by
      have h := congrFun (branchJet_neg m (c := -c) (by omega)) r
      simpa using h
    rw [hneg_eq, abs_neg]
    exact hpos_case (-c) (by omega) (by omega)

lemma r_sq_two_pow_le_two_pow_three_mul (r : ℕ) (_hr : 2 ≤ r) :
    r ^ 2 * 2 ^ r ≤ 2 ^ (3 * r) := by
  have hr_le : r ≤ 2 ^ r := Nat.lt_two_pow_self.le
  calc
    r ^ 2 * 2 ^ r = r * r * 2 ^ r := by ring
    _ ≤ 2 ^ r * 2 ^ r * 2 ^ r :=
      Nat.mul_le_mul (Nat.mul_le_mul hr_le hr_le) le_rfl
    _ = 2 ^ (3 * r) := by
      rw [← Nat.pow_add, ← Nat.pow_add]
      congr 1
      omega

lemma sixteen_mul_prefix_budget_lt_jetMod {r d : ℕ} (hr : 2 ≤ r) (hd : d < r) :
    16 * (r ^ 2 * 2 ^ r * jetMod d) < jetMod r := by
  have hmod_le : jetMod d ≤ jetMod (r - 1) := jetMod_mono (by omega)
  have hpow : r ^ 2 * 2 ^ r ≤ 2 ^ (3 * r) := r_sq_two_pow_le_two_pow_three_mul r hr
  have hstep := jetMod_step_eq hr
  have h16 : 16 * 2 ^ (3 * r) < r * 2 ^ (4 * r + 10) := by
    have hexp : 16 * 2 ^ (3 * r) = 2 ^ (3 * r + 4) := by
      rw [Nat.pow_add]
      ring
    rw [hexp]
    have hlt_pow : 2 ^ (3 * r + 4) < 2 ^ (4 * r + 10) :=
      Nat.pow_lt_pow_right (by norm_num) (by omega)
    calc
      2 ^ (3 * r + 4) < 2 ^ (4 * r + 10) := hlt_pow
      _ ≤ r * 2 ^ (4 * r + 10) := Nat.le_mul_of_pos_left _ (by omega)
  have hpos : 1 ≤ jetMod (r - 1) := jetMod_pos (r - 1)
  calc
    16 * (r ^ 2 * 2 ^ r * jetMod d) ≤ 16 * (2 ^ (3 * r) * jetMod (r - 1)) := by
      gcongr
    _ = (16 * 2 ^ (3 * r)) * jetMod (r - 1) := by ring
    _ < (r * 2 ^ (4 * r + 10)) * jetMod (r - 1) :=
      Nat.mul_lt_mul_of_pos_right h16 hpos
    _ = jetMod r := hstep.symm

/-- Universal prefix sum estimate for any Newton sequence `u` bounded by `m * jetMod k₀` at `k₀`
and `jetMod k` up to degree `d < r` (`m ≥ 1`). -/
lemma abs_newton_prefix_sum_le {m d r : ℕ} {u : ℕ → ℤ}
    (hm_pos : 1 ≤ m) (hm_lt : m ≤ r)
    (hlow : ∀ k, 1 ≤ k → k < startDeg m → u k = 0)
    (hk0 : |u (startDeg m)| ≤ (m : ℤ) * (jetMod (startDeg m) : ℤ))
    (hhigh : ∀ k, startDeg m < k → k ≤ d → |u k| ≤ (jetMod k : ℤ)) :
    |∑ k ∈ Finset.Icc 1 d, u k * (Nat.choose r k : ℤ)| ≤
      ((r ^ 2 * 2 ^ r * jetMod d : ℕ) : ℤ) := by
  by_cases hd_lt : d < startDeg m
  · have hsum0 : ∑ k ∈ Finset.Icc 1 d, u k * (Nat.choose r k : ℤ) = 0 :=
      Finset.sum_eq_zero fun k hk => by
        obtain ⟨hk1, hkd⟩ := Finset.mem_Icc.mp hk
        simp [hlow k hk1 (lt_of_le_of_lt hkd hd_lt)]
    rw [hsum0, abs_zero]
    exact Nat.cast_nonneg _
  · have hk0_le_d : startDeg m ≤ d := Nat.not_lt.mp hd_lt
    have hd_le_r : ∀ k ∈ Finset.Icc 1 d,
        |u k * (Nat.choose r k : ℤ)| ≤ ((r * 2 ^ r * jetMod d : ℕ) : ℤ) := by
      intro k hk
      obtain ⟨hk1, hkd⟩ := Finset.mem_Icc.mp hk
      rw [abs_mul]
      have hch : |(Nat.choose r k : ℤ)| ≤ (2 ^ r : ℤ) := by
        rw [abs_of_nonneg (Nat.cast_nonneg (Nat.choose r k))]
        exact_mod_cast Nat.choose_le_two_pow r k
      have huk : |u k| ≤ ((r * jetMod d : ℕ) : ℤ) := by
        rcases lt_trichotomy k (startDeg m) with hlt | rfl | hgt
        · rw [hlow k hk1 hlt, abs_zero]
          exact Nat.cast_nonneg _
        · have hmod : jetMod (startDeg m) ≤ jetMod d := jetMod_mono hk0_le_d
          have h1 : (m : ℤ) * (jetMod (startDeg m) : ℤ) ≤ (r : ℤ) * (jetMod d : ℤ) :=
            mul_le_mul (by exact_mod_cast hm_lt) (by exact_mod_cast hmod)
              (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          exact hk0.trans (by simpa [Nat.cast_mul] using h1)
        · have hmod : jetMod k ≤ jetMod d := jetMod_mono hkd
          have hr1 : (1 : ℤ) ≤ (r : ℤ) := by omega
          have h1 : (jetMod k : ℤ) ≤ (r : ℤ) * (jetMod d : ℤ) := by
            calc
              (jetMod k : ℤ) = 1 * (jetMod k : ℤ) := (one_mul _).symm
              _ ≤ (r : ℤ) * (jetMod d : ℤ) :=
                mul_le_mul hr1 (by exact_mod_cast hmod) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          exact (hhigh k hgt hkd).trans (by simpa [Nat.cast_mul] using h1)
      calc
        |u k| * |(Nat.choose r k : ℤ)| ≤ ((r * jetMod d : ℕ) : ℤ) * (2 ^ r : ℤ) :=
          mul_le_mul huk hch (abs_nonneg _) (Nat.cast_nonneg _)
        _ = ((r * 2 ^ r * jetMod d : ℕ) : ℤ) := by push_cast; ring
    by_cases hdr : d ≤ r
    · calc
        |∑ k ∈ Finset.Icc 1 d, u k * (Nat.choose r k : ℤ)| ≤
            ∑ k ∈ Finset.Icc 1 d, |u k * (Nat.choose r k : ℤ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ Finset.Icc 1 d, ((r * 2 ^ r * jetMod d : ℕ) : ℤ) :=
          Finset.sum_le_sum hd_le_r
        _ = ((Finset.Icc 1 d).card : ℤ) * ((r * 2 ^ r * jetMod d : ℕ) : ℤ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (r : ℤ) * ((r * 2 ^ r * jetMod d : ℕ) : ℤ) := by
          have hcard : (Finset.Icc 1 d).card ≤ r := by
            rw [Nat.card_Icc]
            omega
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg _)
        _ = ((r ^ 2 * 2 ^ r * jetMod d : ℕ) : ℤ) := by push_cast; ring
    · have hsplit : ∑ k ∈ Finset.Icc 1 d, u k * (Nat.choose r k : ℤ) =
          ∑ k ∈ Finset.Icc 1 r, u k * (Nat.choose r k : ℤ) := by
        symm
        refine Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega)) ?_
        intro k hkd hkr
        have hgt : r < k := by
          simp only [Finset.mem_Icc] at hkd hkr
          omega
        simp [Nat.choose_eq_zero_of_lt hgt]
      rw [hsplit]
      calc
        |∑ k ∈ Finset.Icc 1 r, u k * (Nat.choose r k : ℤ)| ≤
            ∑ k ∈ Finset.Icc 1 r, |u k * (Nat.choose r k : ℤ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ Finset.Icc 1 r, ((r * 2 ^ r * jetMod d : ℕ) : ℤ) :=
          Finset.sum_le_sum fun k hk =>
            hd_le_r k (Finset.Icc_subset_Icc_right (by omega) hk)
        _ = ((Finset.Icc 1 r).card : ℤ) * ((r * 2 ^ r * jetMod d : ℕ) : ℤ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (r : ℤ) * ((r * 2 ^ r * jetMod d : ℕ) : ℤ) := by
          have hcard : (Finset.Icc 1 r).card ≤ r := by
            rw [Nat.card_Icc]
            omega
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg _)
        _ = ((r ^ 2 * 2 ^ r * jetMod d : ℕ) : ℤ) := by push_cast; ring

lemma branchNewton_bounds {m : ℕ} {c : ℤ} (hc1 : 1 ≤ c) (hcm : c ≤ (m : ℤ)) :
    (∀ k, 1 ≤ k → k < startDeg m → branchNewton m c k = 0) ∧
      |branchNewton m c (startDeg m)| ≤ (m : ℤ) * (jetMod (startDeg m) : ℤ) ∧
      (∀ k, startDeg m < k → |branchNewton m c k| ≤ (jetMod k : ℤ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k _ hlt
    have hne : k ≠ startDeg m := by omega
    have hng : ¬ startDeg m < k := by omega
    simp [branchNewton, hne, hng]
  · simp only [branchNewton, ↓reduceIte, abs_mul,
      abs_of_nonneg (by omega : (0 : ℤ) ≤ c),
      abs_of_nonneg (Nat.cast_nonneg (α := ℤ) (jetMod (startDeg m)))]
    exact mul_le_mul_of_nonneg_right hcm (Nat.cast_nonneg (α := ℤ) (jetMod (startDeg m)))
  · intro k hgt
    have hne : k ≠ startDeg m := by omega
    have hc0 : 0 ≤ c := by omega
    unfold branchNewton
    by_cases hev : Even (k - startDeg m)
    · simp only [hne, hgt, hev, and_self, hc0, ↓reduceIte, one_mul]
      by_cases he2 : Even ((k - startDeg m) / 2) <;>
        simp [he2, abs_of_nonneg (Nat.cast_nonneg (α := ℤ) (jetMod k))]
    · simp [hne, hgt, hev]

/-- At every odd fill site `r = startDeg m + 2 * i + 1`, `posHeightCap m r < jetMod r / 4`. -/
lemma posHeightCap_odd_lt {m i : ℕ} (hm : 1 ≤ m) :
    4 * posHeightCap m (startDeg m + 2 * i + 1) < jetMod (startDeg m + 2 * i + 1) := by
  set r := startDeg m + 2 * i + 1
  have hr_ge : startDeg m < r := by omega
  have hr2 : 2 ≤ r := by unfold startDeg at hr_ge; omega
  have hm_le_r : m ≤ r := by unfold startDeg at hr_ge; omega
  have hodd : ¬ Even (r - startDeg m) := by
    have hsub : r - startDeg m = 2 * i + 1 := by omega
    rw [hsub]
    exact Nat.not_even_bit1 i
  have hcap_branch : ∀ c : ℤ, 1 ≤ c → c ≤ (m : ℤ) →
      4 * (branchJet m c r).natAbs < jetMod r := by
    intro c hc1 hcm
    obtain ⟨hlow, hk0, hhigh⟩ := branchNewton_bounds hc1 hcm
    have hur0 : branchNewton m c r = 0 := by
      have hne : r ≠ startDeg m := by omega
      simp [branchNewton, hne, hr_ge, hodd]
    have hsum : branchJet m c r =
        ∑ k ∈ Finset.Icc 1 (r - 1), branchNewton m c k * (Nat.choose r k : ℤ) := by
      unfold branchJet newtonEval
      have hsplit : Finset.Icc 1 r = insert r (Finset.Icc 1 (r - 1)) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hsplit, Finset.sum_insert (by simp [Finset.mem_Icc]; omega), hur0, zero_mul, zero_add]
    have habs := abs_newton_prefix_sum_le hm hm_le_r hlow hk0
      (fun k h1 _ => hhigh k h1) (r := r) (d := r - 1)
    rw [← hsum, ← Int.natCast_natAbs] at habs
    have hnat : (branchJet m c r).natAbs ≤ r ^ 2 * 2 ^ r * jetMod (r - 1) := by
      exact_mod_cast habs
    have h16 := sixteen_mul_prefix_budget_lt_jetMod (r := r) (d := r - 1) hr2 (by omega)
    omega
  have hnot_lt : ¬ r < startDeg m := by omega
  simp only [posHeightCap, hnot_lt, ↓reduceIte]
  have h1 := hcap_branch 1 le_rfl (by exact_mod_cast hm)
  have h2 := hcap_branch (m : ℤ) (by exact_mod_cast hm) le_rfl
  omega

/-- At every even jump `r = startDeg m + 2 * (i + 1)`, the partial sum before degree `r` along
`branchJet m c` (`1 ≤ c ≤ m`) opposes the sign `(-1)^(i + 1)` of `branchNewton m c r` and has
magnitude strictly between `5 * jetMod (r - 2)` and `jetMod r / 16`. -/
lemma branchJet_even_jump_partial_bounds {m i : ℕ} (hm : 1 ≤ m) {c : ℤ}
    (hc1 : 1 ≤ c) (hcm : c ≤ (m : ℤ)) :
    let r := startDeg m + 2 * (i + 1)
    let P_prev := ∑ k ∈ Finset.Icc 1 (r - 1), branchNewton m c k * (Nat.choose r k : ℤ)
    (if Even (i + 1) then P_prev ≤ -5 * (jetMod (r - 2) : ℤ)
      else 5 * (jetMod (r - 2) : ℤ) ≤ P_prev) ∧
      |P_prev| ≤ ((jetMod r / 16 : ℕ) : ℤ) ∧
      (branchJet m c r).natAbs ≤ jetMod r - 5 * jetMod (r - 2) ∧
      jetMod r / 2 < (branchJet m c r).natAbs := by
  dsimp only
  set r := startDeg m + 2 * (i + 1)
  set P_prev := ∑ k ∈ Finset.Icc 1 (r - 1), branchNewton m c k * (Nat.choose r k : ℤ)
  have hr_ge : startDeg m + 2 ≤ r := by omega
  have hr6 : 6 ≤ r := by unfold startDeg at hr_ge; omega
  have hm_le : m ≤ r := by unfold startDeg at hr_ge; omega
  obtain ⟨hlow, hk0, hhigh⟩ := branchNewton_bounds hc1 hcm
  have hP_upper : |P_prev| ≤ ((jetMod r / 16 : ℕ) : ℤ) := by
    have habs := abs_newton_prefix_sum_le hm hm_le hlow hk0
      (fun k h1 _ => hhigh k h1) (r := r) (d := r - 1)
    have h16 := sixteen_mul_prefix_budget_lt_jetMod (r := r) (d := r - 1) (by omega) (by omega)
    have hdiv : r ^ 2 * 2 ^ r * jetMod (r - 1) ≤ jetMod r / 16 := by omega
    exact habs.trans (by exact_mod_cast hdiv)
  have hur1 : branchNewton m c (r - 1) = 0 := by
    have hne : r - 1 ≠ startDeg m := by omega
    have hgt : startDeg m < r - 1 := by omega
    have hodd : ¬ Even ((r - 1) - startDeg m) := by
      rw [show (r - 1) - startDeg m = 2 * i + 1 by omega]
      exact Nat.not_even_bit1 i
    simp [branchNewton, hne, hgt, hodd]
  have hchoose_r2 : (6 : ℤ) ≤ (Nat.choose r (r - 2) : ℤ) := by
    have hsymm : Nat.choose r (r - 2) = Nat.choose r 2 := Nat.choose_symm (by omega)
    rw [hsymm, Nat.choose_two_right]
    have h30 : 30 ≤ r * (r - 1) := Nat.mul_le_mul hr6 (by omega : 5 ≤ r - 1)
    have h15 : 6 ≤ r * (r - 1) / 2 := by omega
    exact_mod_cast h15
  have hP_decomp : P_prev =
      (∑ k ∈ Finset.Icc 1 (r - 3), branchNewton m c k * (Nat.choose r k : ℤ)) +
        branchNewton m c (r - 2) * (Nat.choose r (r - 2) : ℤ) := by
    have h1 : Finset.Icc 1 (r - 1) = insert (r - 1) (insert (r - 2) (Finset.Icc 1 (r - 3))) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hPdef : P_prev = ∑ k ∈ Finset.Icc 1 (r - 1), branchNewton m c k * (Nat.choose r k : ℤ) :=
      rfl
    rw [hPdef, h1, Finset.sum_insert (by simp [Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp [Finset.mem_Icc]; omega), hur1, zero_mul, zero_add]
    ring
  have htail_small :
      |∑ k ∈ Finset.Icc 1 (r - 3), branchNewton m c k * (Nat.choose r k : ℤ)| ≤
        (jetMod (r - 2) : ℤ) := by
    cases i with
    | zero =>
      have hzero : ∑ k ∈ Finset.Icc 1 (r - 3), branchNewton m c k * (Nat.choose r k : ℤ) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        obtain ⟨hk1, _⟩ := Finset.mem_Icc.mp hk
        rw [hlow k hk1 (by omega), zero_mul]
      rw [hzero, abs_zero]
      exact Nat.cast_nonneg _
    | succ j =>
      have hmod_step := jetMod_step_eq (r := r - 2) (by omega)
      have habs := abs_newton_prefix_sum_le hm hm_le hlow hk0
        (fun k h1 _ => hhigh k h1) (r := r) (d := r - 3)
      have hdom : r ^ 2 * 2 ^ r * jetMod (r - 3) ≤ jetMod (r - 2) := by
        have hpow := r_sq_two_pow_le_two_pow_three_mul r (by omega)
        have hlt_exp : 2 ^ (3 * r) ≤ (r - 2) * 2 ^ (4 * (r - 2) + 10) := by
          have h1 : 3 * r ≤ 4 * (r - 2) + 10 := by omega
          exact (Nat.pow_le_pow_right (by norm_num) h1).trans
            (Nat.le_mul_of_pos_left _ (by omega))
        calc
          r ^ 2 * 2 ^ r * jetMod (r - 3) ≤ 2 ^ (3 * r) * jetMod (r - 3) :=
            Nat.mul_le_mul_right _ hpow
          _ ≤ (r - 2) * 2 ^ (4 * (r - 2) + 10) * jetMod (r - 3) :=
            Nat.mul_le_mul_right _ hlt_exp
          _ = jetMod (r - 2) := by simpa [show r - 2 - 1 = r - 3 by omega] using hmod_step.symm
      exact habs.trans (by exact_mod_cast hdom)
  have hur2_val :
      (if Even i then (jetMod (r - 2) : ℤ) ≤ branchNewton m c (r - 2)
        else branchNewton m c (r - 2) ≤ -(jetMod (r - 2) : ℤ)) := by
    cases i with
    | zero =>
      have he0 : Even (0 : ℕ) := ⟨0, rfl⟩
      have hr2_eq : r - 2 = startDeg m := by omega
      simp only [he0, ↓reduceIte, hr2_eq, branchNewton]
      exact le_mul_of_one_le_left (Nat.cast_nonneg _) hc1
    | succ j =>
      have hne : r - 2 ≠ startDeg m := by omega
      have hgt : startDeg m < r - 2 := by omega
      have hev : Even ((r - 2) - startDeg m) := ⟨j + 1, by omega⟩
      have hdiv : ((r - 2) - startDeg m) / 2 = j + 1 := by omega
      have hc0 : 0 ≤ c := by omega
      simp only [branchNewton, hne, hgt, hev, and_self, hc0, ↓reduceIte, one_mul, hdiv]
      split_ifs <;> linarith
  have hsign_prev :
      if Even (i + 1) then P_prev ≤ -5 * (jetMod (r - 2) : ℤ)
      else 5 * (jetMod (r - 2) : ℤ) ≤ P_prev := by
    have hpar : Even (i + 1) ↔ ¬ Even i := by rw [Nat.even_add_one]
    have htl := (abs_le.mp htail_small).1
    have htu := (abs_le.mp htail_small).2
    have hch_nn : (0 : ℤ) ≤ (Nat.choose r (r - 2) : ℤ) := Nat.cast_nonneg _
    have hmod_nn : (0 : ℤ) ≤ (jetMod (r - 2) : ℤ) := Nat.cast_nonneg _
    by_cases hei : Even i
    · have hnot : ¬ Even (i + 1) := by rwa [hpar, not_not]
      simp only [hei, ↓reduceIte] at hur2_val
      simp only [hnot, ↓reduceIte, hP_decomp]
      nlinarith
    · have hev1 : Even (i + 1) := hpar.mpr hei
      simp only [hei, ↓reduceIte] at hur2_val
      simp only [hev1, ↓reduceIte, hP_decomp]
      nlinarith
  have hur_cur : branchNewton m c r =
      if Even (i + 1) then (jetMod r : ℤ) else -(jetMod r : ℤ) := by
    have hne : r ≠ startDeg m := by omega
    have hgt : startDeg m < r := by omega
    have hev : Even (r - startDeg m) := ⟨i + 1, by omega⟩
    have hdiv : (r - startDeg m) / 2 = i + 1 := by omega
    have hc0 : 0 ≤ c := by omega
    simp [branchNewton, hne, hgt, hev, hc0, hdiv]
  have hjet_decomp : branchJet m c r = P_prev + branchNewton m c r := by
    unfold branchJet newtonEval
    have hsplit : Finset.Icc 1 r = insert r (Finset.Icc 1 (r - 1)) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hsplit, Finset.sum_insert (by simp [Finset.mem_Icc]; omega), Nat.choose_self,
      Nat.cast_one, mul_one, add_comm]
  have hmod_big : 16 * jetMod (r - 2) < jetMod r := by
    have h16 := sixteen_mul_prefix_budget_lt_jetMod (r := r) (d := r - 2) (by omega) (by omega)
    have h1 : 1 ≤ r ^ 2 * 2 ^ r := Nat.mul_pos (by nlinarith) (Nat.two_pow_pos r)
    nlinarith
  have hP_lt_half : |P_prev| < ((jetMod r / 2 : ℕ) : ℤ) := by
    have hpos_mod : 16 ≤ jetMod r := by
      have : 1 ≤ jetMod (r - 2) := jetMod_pos (r - 2)
      omega
    have hdiv_lt : jetMod r / 16 < jetMod r / 2 := by omega
    exact lt_of_le_of_lt hP_upper (by exact_mod_cast hdiv_lt)
  refine ⟨hsign_prev, hP_upper, ?_, ?_⟩
  · have habs_le : |branchJet m c r| ≤ ((jetMod r - 5 * jetMod (r - 2) : ℕ) : ℤ) := by
      have hsub_cast : ((jetMod r - 5 * jetMod (r - 2) : ℕ) : ℤ) =
          (jetMod r : ℤ) - 5 * (jetMod (r - 2) : ℤ) := by
        have hle : 5 * jetMod (r - 2) ≤ jetMod r := by omega
        simpa using (Nat.cast_sub (R := ℤ) hle)
      rw [hsub_cast, hjet_decomp, hur_cur]
      have hPl := (abs_lt.mp hP_lt_half).1
      have hPu := (abs_lt.mp hP_lt_half).2
      have hhalf : ((jetMod r / 2 : ℕ) : ℤ) ≤ (jetMod r : ℤ) := by
        exact_mod_cast Nat.div_le_self (jetMod r) 2
      by_cases he1 : Even (i + 1)
      · simp only [he1, ↓reduceIte] at hsign_prev ⊢
        rw [abs_le]
        constructor <;> linarith
      · simp only [he1, ↓reduceIte] at hsign_prev ⊢
        rw [abs_le]
        constructor <;> linarith
    rw [← Int.natCast_natAbs] at habs_le
    exact_mod_cast habs_le
  · have habs_gt : ((jetMod r / 2 : ℕ) : ℤ) < |branchJet m c r| := by
      rw [hjet_decomp, hur_cur]
      have hPl := (abs_le.mp hP_upper).1
      have hPu := (abs_le.mp hP_upper).2
      have hpos_mod : 16 ≤ jetMod r := by
        have : 1 ≤ jetMod (r - 2) := jetMod_pos (r - 2)
        omega
      have hgap : ((jetMod r / 2 : ℕ) : ℤ) + ((jetMod r / 16 : ℕ) : ℤ) < (jetMod r : ℤ) := by
        have hnat : jetMod r / 2 + jetMod r / 16 < jetMod r := by omega
        exact_mod_cast hnat
      by_cases he1 : Even (i + 1)
      · simp only [he1, ↓reduceIte]
        have hpos_val : 0 ≤ P_prev + (jetMod r : ℤ) := by linarith
        rw [abs_of_nonneg hpos_val]
        linarith
      · simp only [he1, ↓reduceIte]
        have hneg_val : P_prev + -(jetMod r : ℤ) ≤ 0 := by linarith
        rw [abs_of_nonpos hneg_val]
        linarith
    rw [← Int.natCast_natAbs] at habs_gt
    exact_mod_cast habs_gt

lemma posHeightCap_even_jump_bounds {m i : ℕ} (hm : 1 ≤ m) :
    let r := startDeg m + 2 * (i + 1)
    posHeightCap m r ≤ jetMod r - 5 * jetMod (r - 2) ∧
      jetMod r / 2 < posHeightCap m r := by
  dsimp only
  set r := startDeg m + 2 * (i + 1)
  have hnot_lt : ¬ r < startDeg m := by omega
  simp only [posHeightCap, hnot_lt, ↓reduceIte]
  have hm_cast : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  obtain ⟨_, _, hle1, hgt1⟩ :=
    branchJet_even_jump_partial_bounds (m := m) (i := i) hm le_rfl hm_cast
  obtain ⟨_, _, hlem, _⟩ :=
    branchJet_even_jump_partial_bounds (m := m) (i := i) hm hm_cast le_rfl
  exact ⟨max_le hle1 hlem, lt_of_lt_of_le hgt1 (le_max_left _ _)⟩

lemma posHeightCap_startDeg {m : ℕ} (hm : 1 ≤ m) :
    posHeightCap m (startDeg m) = m * jetMod (startDeg m) := by
  simp only [posHeightCap, lt_irrefl, ↓reduceIte]
  have hval : ∀ c : ℕ, (branchJet m (c : ℤ) (startDeg m)).natAbs = c * jetMod (startDeg m) := by
    intro c
    have hev : branchJet m (c : ℤ) (startDeg m) = (c : ℤ) * (jetMod (startDeg m) : ℤ) := by
      unfold branchJet newtonEval
      have hk0_pos : 1 ≤ startDeg m := by unfold startDeg; omega
      have hsplit : Finset.Icc 1 (startDeg m) =
          insert (startDeg m) (Finset.Icc 1 (startDeg m - 1)) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hsplit, Finset.sum_insert (by simp [Finset.mem_Icc]; omega)]
      have hzero : ∑ k ∈ Finset.Icc 1 (startDeg m - 1),
          branchNewton m (c : ℤ) k * (Nat.choose (startDeg m) k : ℤ) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hlt : k < startDeg m := by
          have h2 := (Finset.mem_Icc.mp hk).2
          omega
        have hne : k ≠ startDeg m := by omega
        have hng : ¬ startDeg m < k := by omega
        simp [branchNewton, hne, hng]
      rw [hzero, add_zero, Nat.choose_self, Nat.cast_one, mul_one]
      simp [branchNewton]
    rw [hev, ← Nat.cast_mul, Int.natAbs_natCast]
  rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, hval 1, hval m, one_mul]
  exact max_eq_right (Nat.le_mul_of_pos_left _ hm)

/-- `posHeightCap m` is monotone nondecreasing across all `r : ℕ` for `m ≥ 1`. -/
theorem monotone_posHeightCap {m : ℕ} (hm : 1 ≤ m) : Monotone (posHeightCap m) := by
  refine monotone_nat_of_le_succ fun r => ?_
  by_cases hr1 : r + 1 < startDeg m
  · have hr0 : r < startDeg m := Nat.lt_of_succ_lt hr1
    simp [posHeightCap, hr0, hr1]
  · by_cases hr0 : r < startDeg m
    · have hreq : r + 1 = startDeg m := by omega
      rw [hreq, posHeightCap_startDeg hm]
      simp only [posHeightCap, hr0, ↓reduceIte]
      have hmod : startDeg m < jetMod (startDeg m) := self_lt_jetMod (startDeg m)
      have hmul : startDeg m ≤ m * jetMod (startDeg m) :=
        (le_of_lt hmod).trans (Nat.le_mul_of_pos_left _ hm)
      omega
    · have hge : startDeg m ≤ r := Nat.not_lt.mp hr0
      rcases Nat.even_or_odd (r - startDeg m) with ⟨i, hi⟩ | ⟨i, hi⟩
      · have hr_eq : r = startDeg m + 2 * i := by omega
        cases i with
        | zero =>
          have h0 : r = startDeg m := by omega
          rw [h0, posHeightCap_startDeg hm]
          have hnot : ¬ startDeg m + 1 < startDeg m := by omega
          simp only [posHeightCap, hnot, ↓reduceIte]
          have heval_m : (branchJet m (m : ℤ) (startDeg m + 1)).natAbs =
              m * jetMod (startDeg m) * (startDeg m + 1) := by
            have hev : branchJet m (m : ℤ) (startDeg m + 1) =
                (m : ℤ) * (jetMod (startDeg m) : ℤ) * ((startDeg m + 1 : ℕ) : ℤ) := by
              rw [branchJet_affine_decomp (by omega) (by exact_mod_cast hm)]
              have hod : branchNewton m 1 (startDeg m + 1) = 0 := by
                unfold branchNewton
                have hne : startDeg m + 1 ≠ startDeg m := by omega
                have hno : ¬ Even ((startDeg m + 1) - startDeg m) := by simp
                simp only [hne, hno, and_false, ↓reduceIte]
              rw [Finset.Icc_self, Finset.sum_singleton, hod, zero_mul, zero_add,
                Nat.choose_succ_self_right]
              push_cast
              ring
            rw [hev, ← Nat.cast_mul, ← Nat.cast_mul, Int.natAbs_natCast]
          refine le_trans ?_ (le_max_right _ _)
          rw [heval_m]
          exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
        | succ j =>
          have hr_j : r = startDeg m + 2 * (j + 1) := by omega
          have hr1_j : r + 1 = startDeg m + 2 * (j + 1) + 1 := by omega
          have hub_r : posHeightCap m r ≤ jetMod r := by
            rw [hr_j]
            exact (posHeightCap_even_jump_bounds hm).1.trans (Nat.sub_le _ _)
          have hlb_r1 : jetMod r ≤ posHeightCap m (r + 1) := by
            have hnot : ¬ r + 1 < startDeg m := by omega
            simp only [posHeightCap, hnot, ↓reduceIte]
            refine le_trans ?_ (le_max_left _ _)
            obtain ⟨hlow, hk0, hhigh⟩ := branchNewton_bounds (m := m) (c := 1) le_rfl
              (by exact_mod_cast hm)
            have hur1 : branchNewton m 1 (r + 1) = 0 := by
              unfold branchNewton
              have hne : r + 1 ≠ startDeg m := by omega
              have hno : ¬ Even ((r + 1) - startDeg m) := by
                have hsub_j : (startDeg m + 2 * (j + 1) + 1) - startDeg m =
                    2 * (j + 1) + 1 := by omega
                rw [hr1_j, hsub_j]
                exact Nat.not_even_bit1 (j + 1)
              simp [hne, hno]
            have hur_abs : |branchNewton m 1 r| = (jetMod r : ℤ) := by
              have hne : r ≠ startDeg m := by omega
              have hgt : startDeg m < r := by omega
              have hev : Even (r - startDeg m) := ⟨j + 1, by omega⟩
              simp only [branchNewton, hne, hgt, hev, and_self, zero_le_one, ↓reduceIte, one_mul]
              by_cases he2 : Even ((r - startDeg m) / 2) <;>
                simp [he2, abs_of_nonneg (Nat.cast_nonneg (α := ℤ) (jetMod r))]
            have hdecomp : branchJet m 1 (r + 1) =
                (∑ k ∈ Finset.Icc 1 (r - 1), branchNewton m 1 k * (Nat.choose (r + 1) k : ℤ)) +
                  branchNewton m 1 r * ((r + 1 : ℕ) : ℤ) := by
              unfold branchJet newtonEval
              have hsp : Finset.Icc 1 (r + 1) =
                  insert (r + 1) (insert r (Finset.Icc 1 (r - 1))) := by
                ext k
                simp only [Finset.mem_Icc, Finset.mem_insert]
                omega
              have hnot1 : r + 1 ∉ insert r (Finset.Icc 1 (r - 1)) := by
                intro hmem
                rw [Finset.mem_insert, Finset.mem_Icc] at hmem
                omega
              have hnot2 : r ∉ Finset.Icc 1 (r - 1) := by
                intro hmem
                rw [Finset.mem_Icc] at hmem
                omega
              rw [hsp, Finset.sum_insert hnot1, Finset.sum_insert hnot2,
                hur1, zero_mul, zero_add, Nat.choose_succ_self_right]
              ring
            have hprev_abs := abs_newton_prefix_sum_le (m := m) (r := r + 1) (d := r - 1)
              hm (by unfold startDeg at hge; omega) hlow hk0 (fun k h1 _ => hhigh k h1)
            have hprev_lt : (r + 1) ^ 2 * 2 ^ (r + 1) * jetMod (r - 1) < jetMod r := by
              have hr2 : 6 ≤ r := by unfold startDeg at hr_j; omega
              have hp := r_sq_two_pow_le_two_pow_three_mul (r + 1) (by omega)
              have hst := jetMod_step_eq (r := r) (by omega)
              have hexp : 2 ^ (3 * (r + 1)) < r * 2 ^ (4 * r + 10) := by
                refine lt_of_lt_of_le
                  (Nat.pow_lt_pow_right (by norm_num) (by omega : 3 * (r + 1) < 4 * r + 10))
                  (Nat.le_mul_of_pos_left _ (by omega))
              calc
                (r + 1) ^ 2 * 2 ^ (r + 1) * jetMod (r - 1) ≤
                    2 ^ (3 * (r + 1)) * jetMod (r - 1) := Nat.mul_le_mul_right _ hp
                _ < (r * 2 ^ (4 * r + 10)) * jetMod (r - 1) :=
                  Nat.mul_lt_mul_of_pos_right hexp (jetMod_pos (r - 1))
                _ = jetMod r := hst.symm
            have htri : |branchNewton m 1 r * ((r + 1 : ℕ) : ℤ)| -
                |∑ k ∈ Finset.Icc 1 (r - 1), branchNewton m 1 k * (Nat.choose (r + 1) k : ℤ)| ≤
                |branchJet m 1 (r + 1)| := by
              rw [hdecomp]
              have h := abs_sub_abs_le_abs_sub (branchNewton m 1 r * ((r + 1 : ℕ) : ℤ))
                (-(∑ k ∈ Finset.Icc 1 (r - 1), branchNewton m 1 k * (Nat.choose (r + 1) k : ℤ)))
              simpa [sub_neg_eq_add, add_comm] using h
            rw [abs_mul, hur_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℤ) (r + 1)),
              ← Int.natCast_natAbs (branchJet m 1 (r + 1))] at htri
            have hprev_z : |∑ k ∈ Finset.Icc 1 (r - 1),
                branchNewton m 1 k * (Nat.choose (r + 1) k : ℤ)| < (jetMod r : ℤ) :=
              lt_of_le_of_lt hprev_abs (by exact_mod_cast hprev_lt)
            have hr_ge2 : (2 : ℤ) ≤ ((r + 1 : ℕ) : ℤ) := by
              have : 1 ≤ r := by unfold startDeg at hge; omega
              exact_mod_cast (by omega : 2 ≤ r + 1)
            have hmain : (2 : ℤ) * (jetMod r : ℤ) ≤ (jetMod r : ℤ) * ((r + 1 : ℕ) : ℤ) := by
              rw [mul_comm (jetMod r : ℤ) _]
              exact mul_le_mul_of_nonneg_right hr_ge2 (Nat.cast_nonneg (α := ℤ) (jetMod r))
            have hge_mod : (jetMod r : ℤ) ≤ ((branchJet m 1 (r + 1)).natAbs : ℤ) := by linarith
            exact_mod_cast hge_mod
          exact hub_r.trans hlb_r1
      · have hr_eq : r = startDeg m + 2 * i + 1 := by omega
        have hr1_eq : r + 1 = startDeg m + 2 * (i + 1) := by omega
        have hodd_ub : 4 * posHeightCap m r < jetMod r := by
          rw [hr_eq]
          exact posHeightCap_odd_lt hm
        have hev_lb : jetMod (r + 1) / 2 < posHeightCap m (r + 1) := by
          rw [hr1_eq]
          exact (posHeightCap_even_jump_bounds hm).2
        have hmod_le : 2 * jetMod r ≤ jetMod (r + 1) := by
          have hst := jetMod_step_eq (r := r + 1) (by unfold startDeg at hr1_eq; omega)
          rw [hst, Nat.add_sub_cancel]
          have h2 : 2 ≤ (r + 1) * 2 ^ (4 * (r + 1) + 10) := by
            have hp : 1 ≤ 2 ^ (4 * (r + 1) + 10) := Nat.one_le_two_pow
            nlinarith
          exact Nat.mul_le_mul_right (jetMod r) h2
        omega

/-- `criticalHeightCap m` is monotone nondecreasing across all `r : ℕ` for every `m : ℕ`. -/
theorem monotone_criticalHeightCap (m : ℕ) : Monotone (criticalHeightCap m) := by
  cases m with
  | zero =>
    intro a b hab
    exact Nat.sub_le_sub_right (monotone_posHeightCap le_rfl hab) 1
  | succ m' =>
    exact monotone_posHeightCap (Nat.succ_pos m')

theorem one_le_criticalHeightCap_succ (m : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    1 ≤ criticalHeightCap (m + 1) r := by
  have h1 : criticalHeightCap (m + 1) 1 ≤ criticalHeightCap (m + 1) r :=
    monotone_criticalHeightCap (m + 1) hr
  have hc1 : criticalHeightCap (m + 1) 1 = 1 := by
    have hlt : 1 < startDeg (m + 1) := by unfold startDeg; omega
    simp [criticalHeightCap, posHeightCap, hlt]
  omega

/-- Because `criticalHeightCap m` is monotone nondecreasing and `f 0 = 0`, prefix supremum-norm
admissibility `∀ r ≥ 1, ∀ x ≤ r, |f x| ≤ criticalHeightCap m r` is equivalent to pointwise
admissibility `∀ r ≥ 1, |f r| ≤ criticalHeightCap m r`. -/
theorem prefix_bound_iff_pointwise_bound (m : ℕ) {f : ℕ → ℤ} (hf0 : f 0 = 0) :
    (∀ r ≥ 1, ∀ x ≤ r, |f x| ≤ (criticalHeightCap m r : ℤ)) ↔
      (∀ r ≥ 1, |f r| ≤ (criticalHeightCap m r : ℤ)) := by
  constructor
  · intro h r hr
    exact h r hr r le_rfl
  · intro h r _ x hxr
    rcases Nat.eq_zero_or_pos x with rfl | hx_pos
    · rw [hf0, abs_zero]
      exact Nat.cast_nonneg _
    · exact (h x hx_pos).trans
        (by exact_mod_cast monotone_criticalHeightCap m hxr)

/-- Set of nonpolynomial divided-congruence arithmetic jets vanishing at `0` under prefix height
cap sequence `H : ℕ → ℕ`. -/
def criticalNonpolyJetSet (H : ℕ → ℕ) : Set (ℕ → ℤ) :=
  {f : ℕ → ℤ | f 0 = 0 ∧ IsDividedCongruenceJet f ∧ ¬ IsPolynomialJet f ∧
    ∀ r ≥ 1, ∀ x ≤ r, |f x| ≤ (H r : ℤ)}

/-! ### Exact Classification of Admissible Nonpolynomial Solutions -/

lemma posHeightCap_lt_jetMod_of_gt {m r : ℕ} (hm : 1 ≤ m) (hr : startDeg m < r) :
    posHeightCap m r < jetMod r := by
  rcases Nat.even_or_odd (r - startDeg m) with ⟨i, hi⟩ | ⟨i, hi⟩
  · cases i with
    | zero => omega
    | succ j =>
      have hr_eq : r = startDeg m + 2 * (j + 1) := by omega
      rw [hr_eq]
      have hpos : 1 ≤ jetMod (startDeg m + 2 * (j + 1) - 2) := jetMod_pos _
      have hrpos : 1 ≤ jetMod (startDeg m + 2 * (j + 1)) := jetMod_pos _
      have hle := (posHeightCap_even_jump_bounds hm (i := j)).1
      omega
  · have hr_eq : r = startDeg m + 2 * i + 1 := by omega
    rw [hr_eq]
    have hlt := posHeightCap_odd_lt hm (i := i)
    omega

/-- Any map in `IsDividedCongruenceJet` bounded by `criticalHeightCap 0 = criticalHeightCap 1 - 1`
is identically zero (`0` nonpolynomial solutions!). -/
theorem eq_zero_of_le_criticalHeightCap_zero {f : ℕ → ℤ} (hf0 : f 0 = 0)
    (hcong : IsDividedCongruenceJet f)
    (hcap : ∀ r ≥ 1, |f r| ≤ (criticalHeightCap 0 r : ℤ)) :
    f = 0 := by
  have hu_dvd := (isDividedCongruenceJet_iff_newtonSeq hf0).mp hcong
  have hu_zero : ∀ k : ℕ, newtonSeq f k = 0 := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · simp [newtonSeq]
      · have hfk : f k = newtonSeq f k := by
          conv_lhs => rw [← newtonEval_newtonSeq hf0]
          unfold newtonEval
          have hsp : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
            ext j
            simp only [Finset.mem_Icc, Finset.mem_insert]
            omega
          rw [hsp, Finset.sum_insert (by simp [Finset.mem_Icc]; omega), Nat.choose_self,
            Nat.cast_one, mul_one]
          have hprev : ∑ j ∈ Finset.Icc 1 (k - 1),
              newtonSeq f j * (Nat.choose k j : ℤ) = 0 := by
            refine Finset.sum_eq_zero fun j hj => ?_
            have hlt : j < k := by
              have h2 := (Finset.mem_Icc.mp hj).2
              omega
            rw [ih j hlt, zero_mul]
          rw [hprev, add_zero]
        have hlt_mod : criticalHeightCap 0 k < jetMod k := by
          simp only [criticalHeightCap]
          rcases lt_trichotomy k (startDeg 1) with hlt | rfl | hgt
          · simp only [posHeightCap, hlt, ↓reduceIte]
            exact lt_of_le_of_lt (Nat.sub_le k 1) (self_lt_jetMod k)
          · rw [posHeightCap_startDeg le_rfl, one_mul]
            have hpos := jetMod_pos (startDeg 1)
            omega
          · exact lt_of_le_of_lt (Nat.sub_le _ _) (posHeightCap_lt_jetMod_of_gt le_rfl hgt)
        rcases hu_dvd k hk_pos with ⟨q, hq⟩
        have hbound := hcap k hk_pos
        rw [hfk, hq, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℤ) (jetMod k))] at hbound
        have hq0 : |q| < 1 := by
          by_contra hge1
          push Not at hge1
          have h1 : (jetMod k : ℤ) ≤ (jetMod k : ℤ) * |q| :=
            le_mul_of_one_le_right (Nat.cast_nonneg _) hge1
          have hlt_z : (criticalHeightCap 0 k : ℤ) < (jetMod k : ℤ) := by exact_mod_cast hlt_mod
          linarith
        have hq_eq : q = 0 := by
          have hnn : 0 ≤ |q| := abs_nonneg q
          have : |q| = 0 := by omega
          exact abs_eq_zero.mp this
        simp [hq, hq_eq]
  rw [← newtonEval_newtonSeq hf0]
  funext x
  simp [newtonEval, hu_zero]

/-- Tail-vanishing lemma: if a divided-congruence jet `g` bounded by `posHeightCap m` has two
consecutive vanishing Newton coefficients `(d + 1, d + 2)` ending on an even jump `≥ startDeg m`,
then every higher Newton coefficient `k > d` vanishes identically (forcing `g` to be polynomial). -/
lemma newtonSeq_eq_zero_after_skipped_jump {m d : ℕ} (hm : 1 ≤ m) {g : ℕ → ℤ}
    (hg0 : g 0 = 0) (hg_cong : IsDividedCongruenceJet g)
    (hg_cap : ∀ r ≥ 1, |g r| ≤ (posHeightCap m r : ℤ))
    (hg_low : ∀ k, 1 ≤ k → k < startDeg m → newtonSeq g k = 0)
    (hd_par : d + 2 = startDeg m ∨ (startDeg m ≤ d ∧ Even (d - startDeg m)))
    (hk0_b : |newtonSeq g (startDeg m)| ≤ (m : ℤ) * (jetMod (startDeg m) : ℤ))
    (hhigh_d : ∀ k, startDeg m < k → k ≤ d → |newtonSeq g k| ≤ (jetMod k : ℤ))
    (hgap : newtonSeq g (d + 1) = 0 ∧ newtonSeq g (d + 2) = 0) :
    ∀ k > d, newtonSeq g k = 0 := by
  have hug_dvd := (isDividedCongruenceJet_iff_newtonSeq hg0).mp hg_cong
  intro k hkd
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hle2 : k ≤ d + 2
    · have hk_cases : k = d + 1 ∨ k = d + 2 := by omega
      rcases hk_cases with rfl | rfl
      · exact hgap.1
      · exact hgap.2
    · have hk_gt_k0 : startDeg m < k := by
        rcases hd_par with _ | ⟨_, _⟩ <;> omega
      have hk2 : 2 ≤ k := by unfold startDeg at hk_gt_k0; omega
      have hm_le_k : m ≤ k := by unfold startDeg at hk_gt_k0; omega
      have hprev_eq_d : ∑ j ∈ Finset.Icc 1 (k - 1),
          newtonSeq g j * (Nat.choose k j : ℤ) =
          ∑ j ∈ Finset.Icc 1 d, newtonSeq g j * (Nat.choose k j : ℤ) := by
        symm
        refine Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega)) ?_
        intro j hjk1 hjd
        have hgt : d < j := by
          simp only [Finset.mem_Icc] at hjk1 hjd
          omega
        have hlt : j < k := by
          have h2 := (Finset.mem_Icc.mp hjk1).2
          omega
        rw [ih j hlt hgt, zero_mul]
      have hgk_decomp : g k =
          (∑ j ∈ Finset.Icc 1 d, newtonSeq g j * (Nat.choose k j : ℤ)) + newtonSeq g k := by
        conv_lhs => rw [← newtonEval_newtonSeq hg0]
        unfold newtonEval
        have hsp : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
          ext j
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        rw [hsp, Finset.sum_insert (by simp [Finset.mem_Icc]; omega), Nat.choose_self,
          Nat.cast_one, mul_one, hprev_eq_d, add_comm]
      have hP_small : |∑ j ∈ Finset.Icc 1 d, newtonSeq g j * (Nat.choose k j : ℤ)| ≤
          ((k ^ 2 * 2 ^ k * jetMod d : ℕ) : ℤ) :=
        abs_newton_prefix_sum_le hm hm_le_k hg_low hk0_b hhigh_d
      have hcap_plus_P_lt : k ^ 2 * 2 ^ k * jetMod d + posHeightCap m k < jetMod k := by
        rcases Nat.even_or_odd (k - startDeg m) with ⟨i, hi⟩ | ⟨i, hi⟩
        · cases i with
          | zero => omega
          | succ j =>
            have hk_eq : k = startDeg m + 2 * (j + 1) := by omega
            have hcap_ev : posHeightCap m k ≤ jetMod k - 5 * jetMod (k - 2) := by
              rw [hk_eq]
              exact (posHeightCap_even_jump_bounds hm (i := j)).1
            have hbud_lt : k ^ 2 * 2 ^ k * jetMod d < 5 * jetMod (k - 2) := by
              have hd_le_k3 : jetMod d ≤ jetMod (k - 3) := jetMod_mono (by omega)
              have hst := jetMod_step_eq (r := k - 2) (by unfold startDeg at hk_eq; omega)
              rw [show k - 2 - 1 = k - 3 by omega] at hst
              have hp := r_sq_two_pow_le_two_pow_three_mul k hk2
              have hexp : 2 ^ (3 * k) < (k - 2) * 2 ^ (4 * (k - 2) + 10) := by
                refine lt_of_lt_of_le
                  (Nat.pow_lt_pow_right (by norm_num) (by unfold startDeg at hk_eq; omega))
                  (Nat.le_mul_of_pos_left _ (by unfold startDeg at hk_eq; omega))
              calc
                k ^ 2 * 2 ^ k * jetMod d ≤ 2 ^ (3 * k) * jetMod (k - 3) :=
                  Nat.mul_le_mul hp hd_le_k3
                _ < ((k - 2) * 2 ^ (4 * (k - 2) + 10)) * jetMod (k - 3) :=
                  Nat.mul_lt_mul_of_pos_right hexp (jetMod_pos (k - 3))
                _ = jetMod (k - 2) := hst.symm
                _ < 5 * jetMod (k - 2) := by
                  have := jetMod_pos (k - 2)
                  omega
            have h5_le : 5 * jetMod (k - 2) ≤ jetMod k := by
              have h16' := sixteen_mul_prefix_budget_lt_jetMod
                (r := k) (d := k - 2) hk2 (by omega)
              have : 1 ≤ k ^ 2 * 2 ^ k := Nat.mul_pos (by nlinarith) (Nat.two_pow_pos k)
              nlinarith
            omega
        · have hk_eq : k = startDeg m + 2 * i + 1 := by omega
          have hcap_od : 4 * posHeightCap m k < jetMod k := by
            rw [hk_eq]
            exact posHeightCap_odd_lt hm (i := i)
          have h16 := sixteen_mul_prefix_budget_lt_jetMod (r := k) (d := d) hk2 (by omega)
          omega
      rcases hug_dvd k (by omega) with ⟨q, hq⟩
      have hq0 : q = 0 := by
        by_contra hne
        have h1 : 1 ≤ |q| := Int.one_le_abs hne
        have hu_ge : (jetMod k : ℤ) ≤ |newtonSeq g k| := by
          rw [hq, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℤ) (jetMod k))]
          exact le_mul_of_one_le_right (Nat.cast_nonneg _) h1
        have hgb := hg_cap k (by omega)
        have htri : |newtonSeq g k| -
            |∑ j ∈ Finset.Icc 1 d, newtonSeq g j * (Nat.choose k j : ℤ)| ≤ |g k| := by
          rw [hgk_decomp, add_comm]
          have h := abs_sub_abs_le_abs_sub (newtonSeq g k)
            (-(∑ j ∈ Finset.Icc 1 d, newtonSeq g j * (Nat.choose k j : ℤ)))
          simpa [sub_neg_eq_add] using h
        have hlt_z : ((k ^ 2 * 2 ^ k * jetMod d : ℕ) : ℤ) + (posHeightCap m k : ℤ) <
            (jetMod k : ℤ) := by exact_mod_cast hcap_plus_P_lt
        linarith
      simp [hq, hq0]

/-- Nonnegative-branch uniqueness: if `g` is a nonpolynomial divided-congruence jet bounded by
`posHeightCap m`, vanishing below `startDeg m`, with `newtonSeq g (startDeg m) = jetMod k₀ * c` and
`0 ≤ c`, then `1 ≤ c ≤ m` and `g = branchJet m c`. -/
lemma eq_branchJet_of_nonneg_init {m : ℕ} (hm : 1 ≤ m) {g : ℕ → ℤ}
    (hg0 : g 0 = 0) (hg_cong : IsDividedCongruenceJet g) (hg_np : ¬ IsPolynomialJet g)
    (hg_cap : ∀ r ≥ 1, |g r| ≤ (posHeightCap m r : ℤ))
    (hg_low : ∀ k, 1 ≤ k → k < startDeg m → newtonSeq g k = 0)
    {c : ℤ} (hc0 : 0 ≤ c) (hgc : newtonSeq g (startDeg m) = (jetMod (startDeg m) : ℤ) * c) :
    1 ≤ c ∧ c ≤ (m : ℤ) ∧ g = branchJet m c := by
  have hug_dvd := (isDividedCongruenceJet_iff_newtonSeq hg0).mp hg_cong
  have hk0_pos : 1 ≤ startDeg m := by unfold startDeg; omega
  have hgk0 : g (startDeg m) = newtonSeq g (startDeg m) := by
    conv_lhs => rw [← newtonEval_newtonSeq hg0]
    unfold newtonEval
    have hsp : Finset.Icc 1 (startDeg m) =
        insert (startDeg m) (Finset.Icc 1 (startDeg m - 1)) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hsp, Finset.sum_insert (by simp [Finset.mem_Icc]; omega), Nat.choose_self,
      Nat.cast_one, mul_one]
    have hprev : ∑ j ∈ Finset.Icc 1 (startDeg m - 1),
        newtonSeq g j * (Nat.choose (startDeg m) j : ℤ) = 0 :=
      Finset.sum_eq_zero fun j hj => by
        obtain ⟨hj1, hjk⟩ := Finset.mem_Icc.mp hj
        rw [hg_low j hj1 (by omega), zero_mul]
    rw [hprev, add_zero]
  have hcm : c ≤ (m : ℤ) := by
    have hb := hg_cap (startDeg m) hk0_pos
    rw [hgk0, hgc, posHeightCap_startDeg hm, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg (α := ℤ) (jetMod (startDeg m))),
      abs_of_nonneg hc0] at hb
    have hmod_pos : (0 : ℤ) < (jetMod (startDeg m) : ℤ) := by
      exact_mod_cast jetMod_pos (startDeg m)
    rw [Nat.cast_mul, mul_comm (m : ℤ) _] at hb
    exact le_of_mul_le_mul_left hb hmod_pos
  have hc1 : 1 ≤ c := by
    by_contra hlt1
    have hc_eq0 : c = 0 := by omega
    have hu_k0_0 : newtonSeq g (startDeg m) = 0 := by simp [hgc, hc_eq0]
    have hzero_all : ∀ k > startDeg m - 2, newtonSeq g k = 0 := by
      refine newtonSeq_eq_zero_after_skipped_jump hm hg0 hg_cong hg_cap hg_low
        (Or.inl (by unfold startDeg; omega)) ?_ ?_ ?_
      · rw [hu_k0_0, abs_zero]
        exact mul_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg _)
      · intro k hgt hkle
        omega
      · refine ⟨?_, ?_⟩
        · have h1 : startDeg m - 2 + 1 = startDeg m - 1 := by unfold startDeg; omega
          rw [h1]
          exact hg_low (startDeg m - 1) (by unfold startDeg; omega) (by unfold startDeg; omega)
        · simpa [show startDeg m - 2 + 2 = startDeg m by unfold startDeg; omega] using hu_k0_0
    exact hg_np ((isPolynomialJet_iff_eventually_zero hg0).mpr ⟨startDeg m - 2, hzero_all⟩)
  -- Pair-step induction on `i` matching `newtonSeq g k = branchNewton m c k` for `k ≤ k₀ + 2*i`:
  have hmatch_blocks : ∀ i : ℕ, ∀ k ≤ startDeg m + 2 * i,
      newtonSeq g k = branchNewton m c k := by
    intro i
    induction i with
    | zero =>
      intro k hk
      simp only [Nat.mul_zero, add_zero] at hk
      rcases Nat.eq_zero_or_pos k with rfl | hk1
      · simp [newtonSeq, branchNewton_zero]
      · rcases lt_or_eq_of_le hk with hlt | rfl
        · rw [hg_low k hk1 hlt]
          exact (branchNewton_bounds hc1 hcm).1 k hk1 hlt |>.symm
        · simp [branchNewton, hgc, mul_comm]
    | succ i ih =>
      set r_odd := startDeg m + 2 * i + 1
      set r_ev := startDeg m + 2 * (i + 1)
      have hr_odd_ge2 : 2 ≤ r_odd := by dsimp [r_odd, startDeg]; omega
      have hm_le_odd : m ≤ r_odd := by dsimp [r_odd, startDeg]; omega
      have hr_ev_ge6 : 6 ≤ r_ev := by dsimp [r_ev, startDeg]; omega
      -- Step A: odd site `r_odd` forces `newtonSeq g r_odd = 0`:
      have hu_odd : newtonSeq g r_odd = 0 := by
        obtain ⟨hlow_b, hk0_b, hhigh_b⟩ := branchNewton_bounds hc1 hcm
        have hg_odd_decomp : g r_odd =
            (∑ k ∈ Finset.Icc 1 (r_odd - 1),
              branchNewton m c k * (Nat.choose r_odd k : ℤ)) + newtonSeq g r_odd := by
          conv_lhs => rw [← newtonEval_newtonSeq hg0]
          unfold newtonEval
          have hsp : Finset.Icc 1 r_odd = insert r_odd (Finset.Icc 1 (r_odd - 1)) := by
            ext k
            simp only [Finset.mem_Icc, Finset.mem_insert]
            omega
          rw [hsp, Finset.sum_insert (by simp [Finset.mem_Icc]; omega), Nat.choose_self,
            Nat.cast_one, mul_one, add_comm]
          congr 1
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [ih k (by have := (Finset.mem_Icc.mp hk).2; omega)]
        have hP_abs := abs_newton_prefix_sum_le (m := m) (r := r_odd) (d := r_odd - 1)
          hm hm_le_odd hlow_b hk0_b (fun k h1 _ => hhigh_b k h1)
        have h16 := sixteen_mul_prefix_budget_lt_jetMod (r := r_odd) (d := r_odd - 1)
          hr_odd_ge2 (by omega)
        have hcap_od := posHeightCap_odd_lt (m := m) (i := i) hm
        rcases hug_dvd r_odd (by omega) with ⟨q, hq⟩
        have hq0 : q = 0 := by
          by_contra hne
          have h1 : 1 ≤ |q| := Int.one_le_abs hne
          have hu_ge : (jetMod r_odd : ℤ) ≤ |newtonSeq g r_odd| := by
            rw [hq, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℤ) (jetMod r_odd))]
            exact le_mul_of_one_le_right (Nat.cast_nonneg _) h1
          have hgb := hg_cap r_odd (by omega)
          have htri : |newtonSeq g r_odd| -
              |∑ k ∈ Finset.Icc 1 (r_odd - 1),
                branchNewton m c k * (Nat.choose r_odd k : ℤ)| ≤ |g r_odd| := by
            rw [hg_odd_decomp, add_comm]
            have h := abs_sub_abs_le_abs_sub (newtonSeq g r_odd)
              (-(∑ k ∈ Finset.Icc 1 (r_odd - 1),
                branchNewton m c k * (Nat.choose r_odd k : ℤ)))
            simpa [sub_neg_eq_add] using h
          have hsum_lt : ((r_odd ^ 2 * 2 ^ r_odd * jetMod (r_odd - 1) : ℕ) : ℤ) +
              (posHeightCap m r_odd : ℤ) < (jetMod r_odd : ℤ) := by
            have hnat : r_odd ^ 2 * 2 ^ r_odd * jetMod (r_odd - 1) + posHeightCap m r_odd <
                jetMod r_odd := by
              change r_odd ^ 2 * 2 ^ r_odd * jetMod (r_odd - 1) +
                posHeightCap m (startDeg m + 2 * i + 1) < jetMod r_odd
              change 4 * posHeightCap m (startDeg m + 2 * i + 1) < jetMod r_odd at hcap_od
              omega
            exact_mod_cast hnat
          linarith
        simp [hq, hq0]
      -- Step B: even jump `r_ev` forces `newtonSeq g r_ev = branchNewton m c r_ev`:
      have hu_ev : newtonSeq g r_ev = branchNewton m c r_ev := by
        obtain ⟨hsign_prev, hP_up, _, _⟩ :=
          branchJet_even_jump_partial_bounds (m := m) (i := i) hm hc1 hcm
        have hcap_ev : posHeightCap m r_ev ≤ jetMod r_ev - 5 * jetMod (r_ev - 2) :=
          (posHeightCap_even_jump_bounds hm (i := i)).1
        set P_prev := ∑ k ∈ Finset.Icc 1 (r_ev - 1),
          branchNewton m c k * (Nat.choose r_ev k : ℤ)
        have hg_ev_decomp : g r_ev = P_prev + newtonSeq g r_ev := by
          conv_lhs => rw [← newtonEval_newtonSeq hg0]
          unfold newtonEval
          have hsp : Finset.Icc 1 r_ev = insert r_ev (Finset.Icc 1 (r_ev - 1)) := by
            ext k
            simp only [Finset.mem_Icc, Finset.mem_insert]
            omega
          rw [hsp, Finset.sum_insert (by simp [Finset.mem_Icc]; omega), Nat.choose_self,
            Nat.cast_one, mul_one, add_comm]
          congr 1
          refine Finset.sum_congr rfl fun k hk => ?_
          have hkle : k ≤ r_odd := by have := (Finset.mem_Icc.mp hk).2; omega
          rcases lt_or_eq_of_le hkle with hlt | rfl
          · rw [ih k (by omega)]
          · rw [hu_odd]
            have hne : r_odd ≠ startDeg m := by omega
            have hgt : startDeg m < r_odd := by omega
            have hno : ¬ Even (r_odd - startDeg m) := by
              rw [show r_odd - startDeg m = 2 * i + 1 by omega]
              exact Nat.not_even_bit1 i
            simp [branchNewton, hne, hgt, hno]
        rcases hug_dvd r_ev (by omega) with ⟨q, hq⟩
        have hgb := hg_cap r_ev (by omega)
        have hmod_big : 16 * jetMod (r_ev - 2) < jetMod r_ev := by
          have h16 := sixteen_mul_prefix_budget_lt_jetMod (r := r_ev) (d := r_ev - 2)
            (by omega) (by omega)
          have h1 : 1 ≤ r_ev ^ 2 * 2 ^ r_ev :=
            Nat.mul_pos (by nlinarith) (Nat.two_pow_pos r_ev)
          nlinarith
        have hcap_lt_mod : (posHeightCap m r_ev : ℤ) < (jetMod r_ev : ℤ) := by
          have hpos2 : 1 ≤ jetMod (r_ev - 2) := jetMod_pos _
          have hpos0 : 1 ≤ jetMod r_ev := jetMod_pos _
          exact_mod_cast (by omega : posHeightCap m r_ev < jetMod r_ev)
        have hP_lt_half : |P_prev| < (jetMod r_ev : ℤ) := by
          have hdiv_le : ((jetMod r_ev / 16 : ℕ) : ℤ) < (jetMod r_ev : ℤ) := by
            have hpos2 : 1 ≤ jetMod (r_ev - 2) := jetMod_pos _
            exact_mod_cast (by omega : jetMod r_ev / 16 < jetMod r_ev)
          exact lt_of_le_of_lt hP_up hdiv_le
        have hPl := (abs_lt.mp hP_lt_half).1
        have hPu := (abs_lt.mp hP_lt_half).2
        have hq_ne0 : q ≠ 0 := by
          intro hq0
          have hu_ev0 : newtonSeq g r_ev = 0 := by simp [hq, hq0]
          obtain ⟨_, hk0_b, hhigh_b⟩ := branchNewton_bounds hc1 hcm
          have hzero_tail := newtonSeq_eq_zero_after_skipped_jump hm hg0 hg_cong hg_cap hg_low
            (Or.inr ⟨by omega, ⟨i, by omega⟩⟩)
            (by rw [ih (startDeg m) (by omega)]; exact hk0_b)
            (fun k hgt hkle => by rw [ih k hkle]; exact hhigh_b k hgt)
            ⟨hu_odd, hu_ev0⟩
          exact hg_np ((isPolynomialJet_iff_eventually_zero hg0).mpr
            ⟨startDeg m + 2 * i, hzero_tail⟩)
        have hbr_cur : branchNewton m c r_ev =
            if Even (i + 1) then (jetMod r_ev : ℤ) else -(jetMod r_ev : ℤ) := by
          have hne : r_ev ≠ startDeg m := by omega
          have hgt : startDeg m < r_ev := by omega
          have hev : Even (r_ev - startDeg m) := ⟨i + 1, by omega⟩
          have hdiv : (r_ev - startDeg m) / 2 = i + 1 := by omega
          simp [branchNewton, hne, hgt, hev, hc0, hdiv]
        rw [hg_ev_decomp, hq] at hgb
        have hgb_l := (abs_le.mp hgb).1
        have hgb_u := (abs_le.mp hgb).2
        have hmod_pos_z : (0 : ℤ) < (jetMod r_ev : ℤ) := by exact_mod_cast jetMod_pos r_ev
        have hmod2_pos : (1 : ℤ) ≤ (jetMod (r_ev - 2) : ℤ) := by
          exact_mod_cast jetMod_pos (r_ev - 2)
        -- First rule out `|q| ≥ 2` linearly (`2 * jetMod ≤ |jetMod * q|` exceeds `|P_prev| + cap`):
        have hq_abs_le1 : |q| ≤ 1 := by
          by_contra hgt1
          push Not at hgt1
          have h2q : 2 ≤ |q| := by omega
          have h2mod : 2 * (jetMod r_ev : ℤ) ≤ |(jetMod r_ev : ℤ) * q| := by
            rw [abs_mul, abs_of_nonneg hmod_pos_z.le, mul_comm 2 (jetMod r_ev : ℤ)]
            exact mul_le_mul_of_nonneg_left h2q hmod_pos_z.le
          have htri : |(jetMod r_ev : ℤ) * q| - |P_prev| ≤ |P_prev + (jetMod r_ev : ℤ) * q| := by
            rw [add_comm]
            have h := abs_sub_abs_le_abs_sub ((jetMod r_ev : ℤ) * q) (-P_prev)
            simpa [sub_neg_eq_add] using h
          have habs_gb : |P_prev + (jetMod r_ev : ℤ) * q| ≤ (posHeightCap m r_ev : ℤ) :=
            abs_le.mpr ⟨hgb_l, hgb_u⟩
          linarith
        -- Since `q ≠ 0` and `|q| ≤ 1`, `q = 1 ∨ q = -1`!
        have hq_pm1 : q = 1 ∨ q = -1 := by
          have hl := (abs_le.mp hq_abs_le1).1
          have hu := (abs_le.mp hq_abs_le1).2
          omega
        rw [hbr_cur, hq]
        by_cases he1 : Even (i + 1)
        · simp only [he1, ↓reduceIte] at hsign_prev ⊢
          rcases hq_pm1 with rfl | rfl
          · ring
          · exfalso
            linarith
        · simp only [he1, ↓reduceIte] at hsign_prev ⊢
          rcases hq_pm1 with rfl | rfl
          · exfalso
            linarith
          · ring
      intro k hk
      have hcases : k ≤ startDeg m + 2 * i ∨ k = r_odd ∨ k = r_ev := by
        dsimp [r_odd, r_ev] at hk ⊢
        omega
      rcases hcases with hle_i | rfl | rfl
      · exact ih k hle_i
      · rw [hu_odd]
        have hne : r_odd ≠ startDeg m := by omega
        have hgt : startDeg m < r_odd := by omega
        have hno : ¬ Even (r_odd - startDeg m) := by
          rw [show r_odd - startDeg m = 2 * i + 1 by omega]
          exact Nat.not_even_bit1 i
        simp [branchNewton, hne, hgt, hno]
      · exact hu_ev
  have hg_eq : g = branchJet m c := by
    rw [← newtonEval_newtonSeq hg0, branchJet]
    congr 1
    funext k
    exact hmatch_blocks k k (by omega)
  exact ⟨hc1, hcm, hg_eq⟩

/-- For `m ≥ 1`, any nonpolynomial divided-congruence jet bounded by `posHeightCap m` belongs to
`evenCardJetFinset m`. -/
theorem mem_evenCardJetFinset_of_le_posHeightCap {m : ℕ} (hm : 1 ≤ m) {f : ℕ → ℤ}
    (hf0 : f 0 = 0) (hcong : IsDividedCongruenceJet f) (hnonpoly : ¬ IsPolynomialJet f)
    (hcap : ∀ r ≥ 1, |f r| ≤ (posHeightCap m r : ℤ)) :
    f ∈ evenCardJetFinset m := by
  have hu_dvd := (isDividedCongruenceJet_iff_newtonSeq hf0).mp hcong
  have hu_low : ∀ k, 1 ≤ k → k < startDeg m → newtonSeq f k = 0 := by
    intro k hk1 hk_lt
    induction k using Nat.strongRecOn with
    | ind k ih =>
      have hfk : f k = newtonSeq f k := by
        conv_lhs => rw [← newtonEval_newtonSeq hf0]
        unfold newtonEval
        have hsp : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
          ext j
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        rw [hsp, Finset.sum_insert (by simp [Finset.mem_Icc]; omega), Nat.choose_self,
          Nat.cast_one, mul_one]
        have hprev : ∑ j ∈ Finset.Icc 1 (k - 1), newtonSeq f j * (Nat.choose k j : ℤ) = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          obtain ⟨hj1, hjk⟩ := Finset.mem_Icc.mp hj
          have hlt : j < k := by omega
          rw [ih j hlt hj1 (lt_trans hlt hk_lt), zero_mul]
        rw [hprev, add_zero]
      have hcap_k : |newtonSeq f k| ≤ (k : ℤ) := by
        have hb := hcap k hk1
        simpa [hfk, posHeightCap, hk_lt] using hb
      have hk_lt_mod : k < jetMod k := self_lt_jetMod k
      rcases hu_dvd k hk1 with ⟨q, hq⟩
      have hq0 : q = 0 := by
        rw [hq, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℤ) (jetMod k))] at hcap_k
        by_contra hne
        have h1 : 1 ≤ |q| := Int.one_le_abs hne
        have h2 : (jetMod k : ℤ) ≤ (jetMod k : ℤ) * |q| :=
          le_mul_of_one_le_right (Nat.cast_nonneg _) h1
        have hlt_z : (k : ℤ) < (jetMod k : ℤ) := by exact_mod_cast hk_lt_mod
        linarith
      simp [hq, hq0]
  have hk0_pos : 1 ≤ startDeg m := by unfold startDeg; omega
  rcases hu_dvd (startDeg m) hk0_pos with ⟨c_init, hc_init⟩
  by_cases hc0 : 0 ≤ c_init
  · obtain ⟨hc1, hcm, hfeq⟩ :=
      eq_branchJet_of_nonneg_init hm hf0 hcong hnonpoly hcap hu_low hc0 hc_init
    rw [evenCardJetFinset, Finset.mem_image]
    exact ⟨c_init, mem_branchIndices_iff.mpr (Or.inl ⟨hc1, hcm⟩), hfeq.symm⟩
  · have hneg0 : (fun x => -f x) 0 = 0 := by simp [hf0]
    have hneg_cong : IsDividedCongruenceJet (fun x => -f x) := by
      intro r x hr
      rw [iterate_fwdDiff_neg]
      exact dvd_neg.mpr (hcong r x hr)
    have hneg_np : ¬ IsPolynomialJet (fun x => -f x) := by
      rintro ⟨P, hP⟩
      refine hnonpoly ⟨-P, fun x => ?_⟩
      have h := hP x
      simp only [Int.cast_neg, Polynomial.eval_neg] at h ⊢
      linarith
    have hneg_cap : ∀ r ≥ 1, |(-f r)| ≤ (posHeightCap m r : ℤ) := by
      intro r hr
      rw [abs_neg]
      exact hcap r hr
    have hneg_seq : ∀ k, newtonSeq (fun x => -f x) k = -newtonSeq f k := by
      intro k
      cases k with
      | zero => simp [newtonSeq]
      | succ t => simp [newtonSeq, iterate_fwdDiff_neg]
    have hneg_low : ∀ k, 1 ≤ k → k < startDeg m → newtonSeq (fun x => -f x) k = 0 := by
      intro k hk1 hlt
      rw [hneg_seq, hu_low k hk1 hlt, neg_zero]
    have hneg_k0 : newtonSeq (fun x => -f x) (startDeg m) =
        (jetMod (startDeg m) : ℤ) * (-c_init) := by
      rw [hneg_seq, hc_init]
      ring
    obtain ⟨hc1, hcm, hnegeq⟩ := eq_branchJet_of_nonneg_init hm hneg0 hneg_cong hneg_np
      hneg_cap hneg_low (by omega : 0 ≤ -c_init) hneg_k0
    have hc_ne0 : -c_init ≠ 0 := by omega
    have hfeq : f = branchJet m c_init := by
      funext x
      have h1 := congrFun hnegeq x
      have h2 := congrFun (branchJet_neg m hc_ne0) x
      simp only [neg_neg] at h2
      change -f x = branchJet m (-c_init) x at h1
      change branchJet m c_init x = -branchJet m (-c_init) x at h2
      omega
    rw [evenCardJetFinset, Finset.mem_image]
    exact ⟨c_init, mem_branchIndices_iff.mpr (Or.inr ⟨by omega, by omega⟩), hfeq.symm⟩

/-- **Critical-Threshold Even Cardinalities Theorem (`Jet-frontiers` Theorem 2.4):**
For every `m : ℕ`, the set of nonpolynomial divided-congruence arithmetic jets vanishing at `0`
under prefix supremum-norm cap `criticalHeightCap m` equals `evenCardJetFinset m` (realizing every
finite even cardinality `0, 2, 4, 6, ...`). -/
theorem criticalNonpolyJetSet_eq_evenCardJetFinset (m : ℕ) :
    criticalNonpolyJetSet (criticalHeightCap m) = (evenCardJetFinset m : Set (ℕ → ℤ)) := by
  ext f
  change (f 0 = 0 ∧ IsDividedCongruenceJet f ∧ ¬ IsPolynomialJet f ∧
      ∀ r ≥ 1, ∀ x ≤ r, |f x| ≤ (criticalHeightCap m r : ℤ)) ↔
    f ∈ evenCardJetFinset m
  cases m with
  | zero =>
    have hempty : evenCardJetFinset 0 = ∅ := by
      rw [← Finset.card_eq_zero, card_evenCardJetFinset]
    simp only [hempty, Finset.notMem_empty, iff_false, not_and]
    intro hf0 hcong hnp hpref
    have hpt := (prefix_bound_iff_pointwise_bound 0 hf0).mp hpref
    have hf_zero := eq_zero_of_le_criticalHeightCap_zero hf0 hcong hpt
    refine hnp ⟨0, fun x => ?_⟩
    simp [hf_zero]
  | succ m' =>
    constructor
    · rintro ⟨hf0, hcong, hnp, hpref⟩
      have hpt := (prefix_bound_iff_pointwise_bound (m' + 1) hf0).mp hpref
      exact mem_evenCardJetFinset_of_le_posHeightCap (Nat.succ_pos m') hf0 hcong hnp hpt
    · intro hmem
      rw [evenCardJetFinset, Finset.mem_image] at hmem
      rcases hmem with ⟨c, hc, rfl⟩
      refine ⟨branchJet_zero_apply _ c, branchJet_isDividedCongruenceJet _ c,
        branchJet_not_isPolynomialJet _ c, ?_⟩
      rw [prefix_bound_iff_pointwise_bound (m' + 1) (branchJet_zero_apply _ c)]
      intro r _
      exact branchJet_le_posHeightCap (Nat.succ_pos m') hc r

/-- Exact cardinality `Nat.card = 2 * m` (`0, 2, 4, 6, ...`) for `criticalNonpolyJetSet`. -/
theorem natCard_criticalNonpolyJetSet (m : ℕ) :
    Nat.card (criticalNonpolyJetSet (criticalHeightCap m)) = 2 * m := by
  rw [criticalNonpolyJetSet_eq_evenCardJetFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset,
    card_evenCardJetFinset]

/-- **Sharp Single-Unit Height Collapse (`Jet-frontiers` Theorem 2.4):**
At positive height cap `H₁ = criticalHeightCap 1` (`∀ r ≥ 1, 1 ≤ H₁ r`), there exist **exactly two**
nonpolynomial divided-congruence arithmetic jets `{f_*, -f_*}` (`f_* = branchJet 1 1`, globally
congruence-preserving with `f_* ≠ -f_*`); reducing the integer cap by **one single unit** to
`fun r => H₁ r - 1` eliminates both and leaves **zero** nonpolynomial solutions. -/
theorem single_unit_height_collapse :
    let H₁ := criticalHeightCap 1
    let f_star := branchJet 1 1
    (∀ r ≥ 1, 1 ≤ H₁ r) ∧
      IsCongruencePreserving f_star ∧
      f_star ≠ (fun x => -f_star x) ∧
      criticalNonpolyJetSet H₁ = {f_star, fun x => -f_star x} ∧
      Nat.card (criticalNonpolyJetSet H₁) = 2 ∧
      criticalNonpolyJetSet (fun r => H₁ r - 1) = ∅ ∧
      Nat.card (criticalNonpolyJetSet (fun r => H₁ r - 1)) = 0 := by
  dsimp only
  have hpair : (evenCardJetFinset 1 : Set (ℕ → ℤ)) =
      {branchJet 1 1, fun x => -branchJet 1 1 x} := by
    have hidx : branchIndices 1 = {1, -1} := by
      ext c
      simp only [mem_branchIndices_iff, Nat.cast_one, Finset.mem_insert, Finset.mem_singleton]
      omega
    rw [evenCardJetFinset, hidx, Finset.image_insert, Finset.image_singleton,
      Finset.coe_insert, Finset.coe_singleton, branchJet_neg 1 one_ne_zero]
  have hne : branchJet 1 1 ≠ (fun x => -branchJet 1 1 x) := by
    rw [← branchJet_neg 1 one_ne_zero]
    exact fun h => absurd (branchJet_injective 1 h) (by norm_num)
  refine ⟨fun r hr => one_le_criticalHeightCap_succ 0 hr,
    isDividedCongruenceJet_imp_congruencePreserving (branchJet_zero_apply 1 1)
      (branchJet_isDividedCongruenceJet 1 1),
    hne, ?_, ?_, ?_, ?_⟩
  · rw [criticalNonpolyJetSet_eq_evenCardJetFinset 1, hpair]
  · simpa using natCard_criticalNonpolyJetSet 1
  · change criticalNonpolyJetSet (criticalHeightCap 0) = ∅
    rw [criticalNonpolyJetSet_eq_evenCardJetFinset 0]
    have hempty : evenCardJetFinset 0 = ∅ := by
      rw [← Finset.card_eq_zero, card_evenCardJetFinset]
    simp [hempty]
  · change Nat.card (criticalNonpolyJetSet (criticalHeightCap 0)) = 0
    exact natCard_criticalNonpolyJetSet 0

end CriticalEvenCardinalitiesAndCollapse

end ArithmeticJets.AdelicTransitionHeights

end
