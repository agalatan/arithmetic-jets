/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ArithmeticJets

/-!
# Simultaneous Jet Minima, Direct Zeta-Free LCM Bounds, and Prime-Power Jump Verification

This module formalizes the simultaneous-minima and direct Zeta-free weighted-LCM theorems
addressing GitHub Issue #2 (`Bound the weighted LCM sum directly using simultaneous jet minima`):

1. **Joint Nested Newton Covolume & Short-Grid Vandermonde Witness**:
   - `evenBlock_card`: `# [j^2, (j + 1)^2) = 2 * j + 1`.
   - `nat_sqrt_eq_on_evenBlock`: `⌊√k⌋ = j` across `k ∈ [j^2, (j + 1)^2)`.
   - `joint_newton_covolume_prod` & `joint_newton_covolume_eq_weighted_lcm`: exact identification
     of the degree-`≤ t^2 - 1` joint Newton-jet covolume `∑_{k=1}^{t^2-1} log L(⌊√k⌋)` with
     `S(t) = ∑_{j=1}^{t-1} (2j + 1) log L(j)`.
   - `shortGridWitness_prefix_zero`, `shortGridWitness_at_k_pos`,
     `shortGridWitness_vandermonde_sum`, & `shortGridWitness_le_choose`: on intermediate grids
     `D < Y ≪ D^2`, `F_{k, D-k}(x) = M * binom(x, k) * binom(Y - x, D - k)` vanishes on `0..k-1`,
     is strictly positive at `x = k`, and satisfies the Vandermonde convolution identity
     `∑_{x=0}^Y binom(x, k) binom(Y - x, D - k) = binom(Y + 1, D + 1)`.
2. **Prime-Free & Zeta-Free Direct Binomial-Beta LCM Divisibility & Uniform Cubic Bounds**:
   - `mul_choose_add_dvd` & `mul_choose_dvd_lcmUpTo`: pure algebraic Pascal-Beta proof (using zero
     prime factorizations) that `k * binom(m, k) ∣ lcm(1, ..., m)` for all `1 ≤ k ≤ m`.
   - `sum_Icc_mul_choose`, `two_pow_pred_le_lcmUpTo` (`2^(m - 1) ≤ L(m)` for `m ≥ 1`), and
     `two_pow_le_lcmUpTo_of_ge_seven` (`2^m ≤ L(m)` for `m ≥ 7`, proved prime-freely from the
     middle-binomial multiplier `(⌊m/2⌋ + 1) binom(m, ⌊m/2⌋ + 1)`).
   - `zeta_free_covolume_two_pow_le`, `zeta_free_weighted_lcm_cubic_lower_exact`,
     `zeta_free_weighted_lcm_cubic_lower_ge_six`, and `zeta_free_weighted_lcm_cubic_lower`:
     unconditional, 100% Zeta-free uniform cubic lower bounds on `S(t)` for all `t ≥ 1`.
3. **Prime-Power Jump Characterization & Extended Kernel-Verified Target `1 ≤ t ≤ 25`**:
   - `log_lcmUpTo_succ_sub`, `lcmUpTo_succ_of_not_isPrimePow`, and `lcmUpTo_prime_pow`: exact
     characterization of the jumps `L(n + 1) / L(n)` at prime powers vs non-prime-powers.
   - `lcm_rh_target_one_to_twentyFive`: kernel-verified proof of `S(t) > 2/3 * t^3 - t^(5/2)` for
     every integer `1 ≤ t ≤ 25` without `decide` or `native_decide`.
-/

@[expose] public section

namespace ArithmeticJets.SimultaneousMinima

/-! ## Section 1: Joint Nested Newton Covolume & Short-Grid Vandermonde Witness -/

/-- Definitional alias `lcmUpTo m = lcm(1, ..., m)` matching `Nat.lcmUpto m`. -/
abbrev lcmUpTo (m : ℕ) : ℕ :=
  Nat.lcmUpto m

/-- Each constant-modulus square block `[j^2, (j + 1)^2)` has cardinality `2 * j + 1`. -/
theorem evenBlock_card (j : ℕ) :
    (Finset.Ico (j ^ 2) ((j + 1) ^ 2)).card = 2 * j + 1 := by
  rw [Nat.card_Ico]
  have hsq : (j + 1) ^ 2 = j ^ 2 + (2 * j + 1) := by ring
  omega

/-- Every degree `k ∈ [j^2, (j + 1)^2)` has integer square root `⌊√k⌋ = j`. -/
theorem nat_sqrt_eq_on_evenBlock {j k : ℕ}
    (hk : k ∈ Finset.Ico (j ^ 2) ((j + 1) ^ 2)) :
    Nat.sqrt k = j := by
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hk
  symm
  rw [Nat.eq_sqrt]
  exact ⟨by simpa [sq] using hlo, by simpa [sq] using hhi⟩

/-- **Multiplicative Joint Covolume Identity:** The product of the even-level Newton moduli
`L(⌊√k⌋)` across degrees `1 ≤ k ≤ t^2 - 1` equals `∏_{j=1}^{t-1} L(j)^(2j + 1)`. -/
theorem joint_newton_covolume_prod (t : ℕ) :
    ∏ k ∈ Finset.Ico 1 (t ^ 2), lcmUpTo (Nat.sqrt k) =
      ∏ j ∈ Finset.Ico 1 t, (lcmUpTo j) ^ (2 * j + 1) := by
  induction t with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => simp
    | succ r =>
      let j : ℕ := r + 1
      change ∏ k ∈ Finset.Ico 1 ((j + 1) ^ 2), lcmUpTo (Nat.sqrt k) =
        ∏ u ∈ Finset.Ico 1 (j + 1), (lcmUpTo u) ^ (2 * u + 1)
      have hj1 : 1 ≤ j := by dsimp [j]; omega
      have hj2 : 1 ≤ j ^ 2 := by nlinarith
      have hunion : Finset.Ico 1 ((j + 1) ^ 2) =
          Finset.Ico 1 (j ^ 2) ∪ Finset.Ico (j ^ 2) ((j + 1) ^ 2) := by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_union]
        have : j ^ 2 ≤ (j + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ j) 2
        omega
      have hdisj : Disjoint (Finset.Ico 1 (j ^ 2)) (Finset.Ico (j ^ 2) ((j + 1) ^ 2)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_Ico] at hx1 hx2
        omega
      rw [hunion, Finset.prod_union hdisj, ih]
      have hblock : ∏ k ∈ Finset.Ico (j ^ 2) ((j + 1) ^ 2), lcmUpTo (Nat.sqrt k) =
          (lcmUpTo j) ^ (2 * j + 1) := by
        have hcongr : ∏ k ∈ Finset.Ico (j ^ 2) ((j + 1) ^ 2), lcmUpTo (Nat.sqrt k) =
            ∏ _k ∈ Finset.Ico (j ^ 2) ((j + 1) ^ 2), lcmUpTo j := by
          apply Finset.prod_congr rfl
          intro k hk
          rw [nat_sqrt_eq_on_evenBlock hk]
        rw [hcongr, Finset.prod_const, evenBlock_card]
      have hIco : Finset.Ico 1 (j + 1) = insert j (Finset.Ico 1 j) := by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      rw [hblock, hIco, Finset.prod_insert (by simp), mul_comm]

/-- **Logarithmic Joint Newton Covolume Identity:** Summing the log-moduli `log L(⌊√k⌋)` across all
degrees `1 ≤ k ≤ t^2 - 1` of the joint nested lattice `Λ_t` recovers `S(t)` identically. -/
theorem joint_newton_covolume_eq_weighted_lcm (t : ℕ) :
    ∑ k ∈ Finset.Ico 1 (t ^ 2), Real.log (lcmUpTo (Nat.sqrt k)) =
      ∑ j ∈ Finset.Ico 1 t, (2 * (j : ℝ) + 1) * Real.log (lcmUpTo j) := by
  induction t with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => simp
    | succ r =>
      let j : ℕ := r + 1
      change ∑ k ∈ Finset.Ico 1 ((j + 1) ^ 2), Real.log (lcmUpTo (Nat.sqrt k)) =
        ∑ u ∈ Finset.Ico 1 (j + 1), (2 * (u : ℝ) + 1) * Real.log (lcmUpTo u)
      have hj1 : 1 ≤ j := by dsimp [j]; omega
      have hj2 : 1 ≤ j ^ 2 := by nlinarith
      have hunion : Finset.Ico 1 ((j + 1) ^ 2) =
          Finset.Ico 1 (j ^ 2) ∪ Finset.Ico (j ^ 2) ((j + 1) ^ 2) := by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_union]
        have : j ^ 2 ≤ (j + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ j) 2
        omega
      have hdisj : Disjoint (Finset.Ico 1 (j ^ 2)) (Finset.Ico (j ^ 2) ((j + 1) ^ 2)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_Ico] at hx1 hx2
        omega
      rw [hunion, Finset.sum_union hdisj, ih]
      have hblock : ∑ k ∈ Finset.Ico (j ^ 2) ((j + 1) ^ 2), Real.log (lcmUpTo (Nat.sqrt k)) =
          (2 * (j : ℝ) + 1) * Real.log (lcmUpTo j) := by
        have hcongr : ∑ k ∈ Finset.Ico (j ^ 2) ((j + 1) ^ 2), Real.log (lcmUpTo (Nat.sqrt k)) =
            ∑ _k ∈ Finset.Ico (j ^ 2) ((j + 1) ^ 2), Real.log (lcmUpTo j) := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [nat_sqrt_eq_on_evenBlock hk]
        rw [hcongr, Finset.sum_const, evenBlock_card, nsmul_eq_mul]
        push_cast
        ring
      have hIco : Finset.Ico 1 (j + 1) = insert j (Finset.Ico 1 j) := by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      rw [hblock, hIco, Finset.sum_insert (by simp), add_comm]

/-- Explicit short-grid witness `F_{k, D-k}(x) = M * binom(x, k) * binom(Y - x, D - k)` showing
that individual zero-prefix minima collapse exponentially on `D < Y < 2D`. -/
def shortGridWitness (M Y D k x : ℕ) : ℕ :=
  M * x.choose k * (Y - x).choose (D - k)

/-- `shortGridWitness` vanishes on the prefix `0 ≤ x < k`. -/
theorem shortGridWitness_prefix_zero (M Y D k x : ℕ) (hx : x < k) :
    shortGridWitness M Y D k x = 0 := by
  unfold shortGridWitness
  rw [Nat.choose_eq_zero_of_lt hx]
  simp

/-- At `x = k` (`k ≤ D ≤ Y`, `M > 0`), `shortGridWitness` is strictly positive, so it lies in the
exact filtration layer `Λ_{t, ≥ k} \ Λ_{t, ≥ k+1}`. -/
theorem shortGridWitness_at_k_pos {M Y D k : ℕ} (hM : 0 < M) (hkD : k ≤ D) (hDY : D ≤ Y) :
    0 < shortGridWitness M Y D k k := by
  unfold shortGridWitness
  rw [Nat.choose_self, mul_one]
  exact Nat.mul_pos hM (Nat.choose_pos (by omega))

lemma sum_range_choose_hockey_stick (k : ℕ) :
    ∀ Y : ℕ, ∑ x ∈ Finset.range (Y + 1), x.choose k = (Y + 1).choose (k + 1) := by
  intro Y
  induction Y with
  | zero =>
    cases k with
    | zero => simp
    | succ r =>
      simp [Nat.choose_eq_zero_of_lt (by omega : 1 < r + 2)]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.add_comm ((m + 1).choose (k + 1)), ← Nat.choose_succ_succ]

/-- **Vandermonde Convolution Sum for the Short-Grid Witness:** For all `k ≤ D` and `Y : ℕ`,
`∑_{x=0}^Y binom(x, k) * binom(Y - x, D - k) = binom(Y + 1, D + 1)`. -/
theorem shortGridWitness_vandermonde_sum (Y D k : ℕ) (hkD : k ≤ D) :
    ∑ x ∈ Finset.range (Y + 1), x.choose k * (Y - x).choose (D - k) =
      (Y + 1).choose (D + 1) := by
  induction Y generalizing D k with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.zero_sub]
    rcases eq_or_lt_of_le hkD with rfl | hlt
    · cases k with
      | zero => simp
      | succ r =>
        simp [Nat.choose_eq_zero_of_lt (by omega : 1 < r + 2)]
    · rw [Nat.choose_eq_zero_of_lt (by omega : 0 < D - k), mul_zero,
        Nat.choose_eq_zero_of_lt (by omega : 1 < D + 1)]
  | succ m ih =>
    rcases eq_or_lt_of_le hkD with rfl | hlt
    · simp only [Nat.sub_self, Nat.choose_zero_right, mul_one]
      exact sum_range_choose_hockey_stick k (m + 1)
    · let r : ℕ := D - k - 1
      have hDk : D - k = r + 1 := by dsimp [r]; omega
      have hD : D = k + r + 1 := by dsimp [r]; omega
      rw [hDk, Finset.sum_range_succ]
      have hlast : (m + 1).choose k * (m + 1 - (m + 1)).choose (r + 1) = 0 := by
        simp
      rw [hlast, add_zero]
      have hsplit : ∑ x ∈ Finset.range (m + 1), x.choose k * (m + 1 - x).choose (r + 1) =
          (∑ x ∈ Finset.range (m + 1), x.choose k * (m - x).choose r) +
            (∑ x ∈ Finset.range (m + 1), x.choose k * (m - x).choose (r + 1)) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro x hx
        have hxm : x ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
        have hsub : m + 1 - x = (m - x) + 1 := by omega
        rw [hsub, Nat.choose_succ_succ, mul_add]
      rw [hsplit]
      have ih1 := ih (k + r) k (by omega)
      have hkr1 : (k + r) - k = r := by omega
      rw [hkr1] at ih1
      have ih2 := ih (k + r + 1) k (by omega)
      have hkr2 : (k + r + 1) - k = r + 1 := by omega
      rw [hkr2] at ih2
      rw [ih1, ih2, ← Nat.choose_succ_succ (m + 1) (k + r + 1)]
      congr 1
      omega

/-- Pointwise `ℓ^∞` upper bound `shortGridWitness M Y D k x ≤ M * binom(Y + 1, D + 1)`
on `[0, Y]`. -/
theorem shortGridWitness_le_choose (M Y D k x : ℕ) (hkD : k ≤ D) (hxY : x ≤ Y) :
    shortGridWitness M Y D k x ≤ M * (Y + 1).choose (D + 1) := by
  rw [← shortGridWitness_vandermonde_sum Y D k hkD, Finset.mul_sum]
  unfold shortGridWitness
  have hmem : x ∈ Finset.range (Y + 1) := Finset.mem_range.mpr (by omega)
  have hterm : M * (x.choose k * (Y - x).choose (D - k)) ≤
      ∑ z ∈ Finset.range (Y + 1), M * (z.choose k * (Y - z).choose (D - k)) :=
    Finset.single_le_sum
      (f := fun z ↦ M * (z.choose k * (Y - z).choose (D - k)))
      (fun _ _ ↦ Nat.zero_le _) hmem
  simpa only [mul_assoc] using hterm

/-! ## Section 2: Zeta-Free Direct Binomial-Beta LCM Divisibility & Uniform Cubic Lower Bounds -/

/-- **Pure Pascal-Beta Divisibility Lemma (Prime-Free):** If an integer `L` is divisible by every
`k + j` for `0 ≤ j ≤ d` (`k ≥ 1`), then `L` is divisible by `k * binom(k + d, k)`. -/
theorem mul_choose_add_dvd {L d : ℕ} :
    ∀ {k : ℕ}, 1 ≤ k → (∀ j ≤ d, k + j ∣ L) → k * (k + d).choose k ∣ L := by
  induction d with
  | zero =>
    intro k _ hdvd
    simpa using hdvd 0 (le_refl 0)
  | succ r ih =>
    intro k hk1 hdvd
    have ih1 : k * (k + r).choose k ∣ L :=
      ih hk1 (fun j hj ↦ hdvd j (Nat.le_succ_of_le hj))
    have ih2 : (k + 1) * (k + r + 1).choose (k + 1) ∣ L := by
      have hshift : ∀ j ≤ r, (k + 1) + j ∣ L := by
        intro j hj
        have heq : (k + 1) + j = k + (j + 1) := by omega
        rw [heq]
        exact hdvd (j + 1) (by omega)
      have h := ih (by omega : 1 ≤ k + 1) hshift
      have hsum : (k + 1) + r = k + r + 1 := by omega
      rwa [hsum] at h
    have idA : (r + 1) * (k * (k + r + 1).choose k) =
        (k + r + 1) * (k * (k + r).choose k) := by
      have h1 := Nat.add_one_mul_choose_eq (k + r) r
      have hs1 : (k + r).choose r = (k + r).choose k := by
        have h := Nat.choose_symm (n := k + r) (k := k) (by omega)
        rwa [Nat.add_sub_cancel_left] at h
      have hs2 : (k + r + 1).choose (r + 1) = (k + r + 1).choose k := by
        have h := Nat.choose_symm (n := k + r + 1) (k := k) (by omega)
        have hsub : k + r + 1 - k = r + 1 := by omega
        rwa [hsub] at h
      rw [hs1, hs2] at h1
      calc (r + 1) * (k * (k + r + 1).choose k)
          = k * ((k + r + 1).choose k * (r + 1)) := by ring
        _ = k * ((k + r + 1) * (k + r).choose k) := by rw [← h1]
        _ = (k + r + 1) * (k * (k + r).choose k) := by ring
    have idB : (r + 1) * (k * (k + r + 1).choose k) =
        k * ((k + 1) * (k + r + 1).choose (k + 1)) := by
      have h2 := Nat.choose_mul (n := k + r + 1) (k := k + 1) (s := k) (Nat.le_succ k)
      have hck : (k + 1).choose k = k + 1 := by
        have h := Nat.choose_symm (n := k + 1) (k := 1) (by omega)
        rw [Nat.add_sub_cancel_right, Nat.choose_one_right] at h
        exact h
      have hsub1 : k + r + 1 - k = r + 1 := by omega
      have hsub2 : k + 1 - k = 1 := by omega
      rw [hck, hsub1, hsub2, Nat.choose_one_right] at h2
      calc (r + 1) * (k * (k + r + 1).choose k)
          = k * ((k + r + 1).choose k * (r + 1)) := by ring
        _ = k * ((k + r + 1).choose (k + 1) * (k + 1)) := by rw [← h2]
        _ = k * ((k + 1) * (k + r + 1).choose (k + 1)) := by ring
    rcases Int.ofNat_dvd.mpr ih1 with ⟨A, hA⟩
    rcases Int.ofNat_dvd.mpr ih2 with ⟨B, hB⟩
    apply Int.ofNat_dvd.mp
    refine ⟨A - B, ?_⟩
    have hr_ne : ((r : ℤ) + 1) ≠ 0 := by positivity
    apply mul_left_cancel₀ hr_ne
    have idA_z : ((r : ℤ) + 1) * ((k * (k + r + 1).choose k : ℕ) : ℤ) =
        ((k + r + 1 : ℕ) : ℤ) * ((k * (k + r).choose k : ℕ) : ℤ) := by
      exact_mod_cast idA
    have idB_z : ((r : ℤ) + 1) * ((k * (k + r + 1).choose k : ℕ) : ℤ) =
        (k : ℤ) * (((k + 1) * (k + r + 1).choose (k + 1) : ℕ) : ℤ) := by
      exact_mod_cast idB
    calc ((r : ℤ) + 1) * (L : ℤ)
        = ((k + r + 1 : ℕ) : ℤ) * (L : ℤ) - (k : ℤ) * (L : ℤ) := by
            push_cast; ring
      _ = ((k + r + 1 : ℕ) : ℤ) * (((k * (k + r).choose k : ℕ) : ℤ) * A) -
            (k : ℤ) * ((((k + 1) * (k + r + 1).choose (k + 1) : ℕ) : ℤ) * B) := by
            rw [← hA, ← hB]
      _ = (((k + r + 1 : ℕ) : ℤ) * ((k * (k + r).choose k : ℕ) : ℤ)) * A -
            ((k : ℤ) * (((k + 1) * (k + r + 1).choose (k + 1) : ℕ) : ℤ)) * B := by
            ring
      _ = (((r : ℤ) + 1) * ((k * (k + r + 1).choose k : ℕ) : ℤ)) * A -
            (((r : ℤ) + 1) * ((k * (k + r + 1).choose k : ℕ) : ℤ)) * B := by
            rw [← idA_z, ← idB_z]
      _ = ((r : ℤ) + 1) * (((k * (k + r + 1).choose k : ℕ) : ℤ) * (A - B)) := by
            ring

/-- **Direct Binomial-Beta LCM Divisibility (Prime-Free):** For all `1 ≤ k ≤ m`,
`k * binom(m, k) ∣ lcm(1, ..., m)`. -/
theorem mul_choose_dvd_lcmUpTo {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    k * m.choose k ∣ lcmUpTo m := by
  let d : ℕ := m - k
  have hkd : k + d = m := by dsimp [d]; omega
  rw [← hkd]
  apply mul_choose_add_dvd hk1
  intro j hj
  rw [hkd]
  have hmem : k + j ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  exact Finset.dvd_lcm hmem

/-- Weighted binomial sum `∑_{k=1}^m k * binom(m, k) = m * 2^(m - 1)` for `m ≥ 1`. -/
theorem sum_Icc_mul_choose {m : ℕ} (hm : 1 ≤ m) :
    ∑ k ∈ Finset.Icc 1 m, k * m.choose k = m * 2 ^ (m - 1) := by
  cases m with
  | zero => omega
  | succ n =>
    simp only [Nat.add_sub_cancel]
    have hbij : ∑ k ∈ Finset.Icc 1 (n + 1), k * (n + 1).choose k =
        ∑ j ∈ Finset.range (n + 1), (j + 1) * (n + 1).choose (j + 1) := by
      refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
      · intro k hk
        obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
        exact Finset.mem_range.mpr (by omega)
      · intro k₁ hk₁ k₂ hk₂ hsub
        obtain ⟨hk₁1, _⟩ := Finset.mem_Icc.mp hk₁
        obtain ⟨hk₂1, _⟩ := Finset.mem_Icc.mp hk₂
        omega
      · intro j hj
        refine ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, ?_⟩, Nat.add_sub_cancel j 1⟩
        have := Finset.mem_range.mp hj
        omega
      · intro k hk
        obtain ⟨hk1, _⟩ := Finset.mem_Icc.mp hk
        have hsub : k - 1 + 1 = k := by omega
        rw [hsub]
    rw [hbij]
    have hcongr : ∑ j ∈ Finset.range (n + 1), (j + 1) * (n + 1).choose (j + 1) =
        ∑ j ∈ Finset.range (n + 1), (n + 1) * n.choose j := by
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_comm (j + 1), ← Nat.add_one_mul_choose_eq n j]
    rw [hcongr, ← Finset.mul_sum, Nat.sum_range_choose]

/-- **Elementary Zeta-Free Exponential Lower Bound (`m ≥ 1`):** Summing `k * binom(m, k) ≤ L(m)`
over `1 ≤ k ≤ m` yields `2^(m - 1) ≤ lcm(1, ..., m)`. -/
theorem two_pow_pred_le_lcmUpTo {m : ℕ} (hm : 1 ≤ m) :
    2 ^ (m - 1) ≤ lcmUpTo m := by
  have hsum_le : ∑ k ∈ Finset.Icc 1 m, k * m.choose k ≤
      ∑ _k ∈ Finset.Icc 1 m, lcmUpTo m := by
    apply Finset.sum_le_sum
    intro k hk
    obtain ⟨hk1, hkm⟩ := Finset.mem_Icc.mp hk
    exact Nat.le_of_dvd (Nat.lcmUpto_pos m) (mul_choose_dvd_lcmUpTo hk1 hkm)
  rw [sum_Icc_mul_choose hm, Finset.sum_const, Nat.card_Icc,
    show m + 1 - 1 = m by omega, smul_eq_mul] at hsum_le
  exact Nat.le_of_mul_le_mul_left hsum_le (by omega)

lemma two_pow_le_mid_mul_choose_odd :
    ∀ {r : ℕ}, 3 ≤ r → 2 ^ (2 * r + 1) ≤ (r + 1) * (2 * r + 1).choose (r + 1) := by
  intro r hr
  obtain ⟨d, rfl⟩ : ∃ d, r = 3 + d := ⟨r - 3, by omega⟩
  induction d with
  | zero => norm_num [Nat.choose]
  | succ s ih =>
    let q : ℕ := 3 + s
    change 2 ^ (2 * (q + 1) + 1) ≤ (q + 2) * (2 * (q + 1) + 1).choose (q + 2)
    have hq_ih : 2 ^ (2 * q + 1) ≤ (q + 1) * (2 * q + 1).choose (q + 1) := ih (by omega)
    have hstep1 := Nat.add_one_mul_choose_eq (2 * q + 2) (q + 1)
    have hstep2 := Nat.add_one_mul_choose_eq (2 * q + 1) q
    have hsymm : (2 * q + 1).choose q = (2 * q + 1).choose (q + 1) := by
      have h := Nat.choose_symm (n := 2 * q + 1) (k := q + 1) (by omega)
      have hsub : 2 * q + 1 - (q + 1) = q := by omega
      rwa [hsub] at h
    rw [hsymm] at hstep2
    have hid : (q + 1) * ((q + 2) * (2 * (q + 1) + 1).choose (q + 2)) =
        2 * (2 * q + 3) * ((q + 1) * (2 * q + 1).choose (q + 1)) := by
      have h2q : 2 * (q + 1) + 1 = 2 * q + 3 := by omega
      rw [h2q]
      calc (q + 1) * ((q + 2) * (2 * q + 3).choose (q + 2))
          = (q + 1) * ((2 * q + 3).choose (q + 2) * (q + 2)) := by ring
        _ = (q + 1) * ((2 * q + 3) * (2 * q + 2).choose (q + 1)) := by rw [← hstep1]
        _ = (2 * q + 3) * ((2 * q + 2).choose (q + 1) * (q + 1)) := by ring
        _ = (2 * q + 3) * ((2 * q + 2) * (2 * q + 1).choose (q + 1)) := by rw [← hstep2]
        _ = 2 * (2 * q + 3) * ((q + 1) * (2 * q + 1).choose (q + 1)) := by ring
    have hmul : (q + 1) * 2 ^ (2 * (q + 1) + 1) ≤
        (q + 1) * ((q + 2) * (2 * (q + 1) + 1).choose (q + 2)) := by
      rw [hid]
      have hpow : (q + 1) * 2 ^ (2 * (q + 1) + 1) = 4 * (q + 1) * 2 ^ (2 * q + 1) := by
        have hexp : 2 * (q + 1) + 1 = (2 * q + 1) + 2 := by omega
        rw [hexp, pow_add]
        ring
      rw [hpow]
      have hcoef : 4 * (q + 1) ≤ 2 * (2 * q + 3) := by omega
      exact Nat.mul_le_mul hcoef hq_ih
    exact Nat.le_of_mul_le_mul_left hmul (by omega)

/-- **Improved Prime-Free Exponential Bound (`m ≥ 7`):** A single middle-binomial divisor
`(⌊m/2⌋ + 1) * binom(m, ⌊m/2⌋ + 1) ∣ L(m)` gives `2^m ≤ lcm(1, ..., m)` for every `m ≥ 7`. -/
theorem two_pow_le_lcmUpTo_of_ge_seven {m : ℕ} (hm : 7 ≤ m) :
    2 ^ m ≤ lcmUpTo m := by
  by_cases hodd : m % 2 = 1
  · let r : ℕ := m / 2
    have hm_eq : m = 2 * r + 1 := by dsimp [r]; omega
    have hr3 : 3 ≤ r := by dsimp [r]; omega
    rw [hm_eq]
    have hmid := two_pow_le_mid_mul_choose_odd hr3
    have hdvd := mul_choose_dvd_lcmUpTo (m := 2 * r + 1) (k := r + 1) (by omega) (by omega)
    exact le_trans hmid (Nat.le_of_dvd (Nat.lcmUpto_pos _) hdvd)
  · let r : ℕ := m / 2 - 1
    have hm_eq : m = 2 * r + 2 := by dsimp [r]; omega
    have hr3 : 3 ≤ r := by dsimp [r]; omega
    rw [hm_eq]
    have hmid := two_pow_le_mid_mul_choose_odd hr3
    have heven_id : (r + 2) * (2 * r + 2).choose (r + 2) =
        2 * ((r + 1) * (2 * r + 1).choose (r + 1)) := by
      have h1 := Nat.add_one_mul_choose_eq (2 * r + 1) (r + 1)
      calc (r + 2) * (2 * r + 2).choose (r + 2)
          = (2 * r + 2).choose (r + 2) * (r + 2) := by ring
        _ = (2 * r + 2) * (2 * r + 1).choose (r + 1) := by rw [← h1]
        _ = 2 * ((r + 1) * (2 * r + 1).choose (r + 1)) := by ring
    have heven_le : 2 ^ (2 * r + 2) ≤ (r + 2) * (2 * r + 2).choose (r + 2) := by
      rw [heven_id, show 2 * r + 2 = (2 * r + 1) + 1 by omega, pow_succ']
      exact Nat.mul_le_mul_left 2 hmid
    have hdvd := mul_choose_dvd_lcmUpTo (m := 2 * r + 2) (k := r + 2) (by omega) (by omega)
    exact le_trans heven_le (Nat.le_of_dvd (Nat.lcmUpto_pos _) hdvd)

/-- **Exact Multiplicative Zeta-Free Covolume Lower Bound (`t ≥ 1`):**
`2^(∑_{j=1}^{t-1} (2j + 1)(j - 1)) ≤ ∏_{j=1}^{t-1} L(j)^(2j + 1)`. -/
theorem zeta_free_covolume_two_pow_le (t : ℕ) :
    2 ^ (∑ j ∈ Finset.Ico 1 t, (2 * j + 1) * (j - 1)) ≤
      ∏ j ∈ Finset.Ico 1 t, (lcmUpTo j) ^ (2 * j + 1) := by
  induction t with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => simp
    | succ r =>
      let j : ℕ := r + 1
      change 2 ^ (∑ u ∈ Finset.Ico 1 (j + 1), (2 * u + 1) * (u - 1)) ≤
        ∏ u ∈ Finset.Ico 1 (j + 1), (lcmUpTo u) ^ (2 * u + 1)
      have hj1 : 1 ≤ j := by dsimp [j]; omega
      have hIco : Finset.Ico 1 (j + 1) = insert j (Finset.Ico 1 j) := by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      rw [hIco, Finset.sum_insert (by simp), Finset.prod_insert (by simp), pow_add,
        mul_comm (2 * j + 1) (j - 1), pow_mul]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left (two_pow_pred_le_lcmUpTo hj1) (2 * j + 1)) ih

/-- **Zero-Slack All-`t ≥ 1` Zeta-Free Cubic Lower Bound:** Summing `(2j + 1) log(2^(j - 1))`
gives `((2/3) t^3 - (3/2) t^2 - (1/6) t + 1) log 2 ≤ S(t)` for every `t ≥ 1` with zero additive
deficit (attaining exact equality at `t = 1, 2, 3`). -/
theorem zeta_free_weighted_lcm_cubic_lower_exact {t : ℕ} (ht : 1 ≤ t) :
    ((2 : ℝ) / 3 * (t : ℝ) ^ 3 - 3 / 2 * (t : ℝ) ^ 2 - 1 / 6 * (t : ℝ) + 1) * Real.log 2 ≤
      ∑ j ∈ Finset.Ico 1 t, (2 * (j : ℝ) + 1) * Real.log (lcmUpTo j) := by
  obtain ⟨m, rfl⟩ : ∃ m, t = 1 + m := ⟨t - 1, by omega⟩
  induction m with
  | zero =>
    simp
    norm_num
  | succ r ih =>
    let j : ℕ := 1 + r
    change ((2 : ℝ) / 3 * ((j + 1 : ℕ) : ℝ) ^ 3 - 3 / 2 * ((j + 1 : ℕ) : ℝ) ^ 2 -
        1 / 6 * ((j + 1 : ℕ) : ℝ) + 1) * Real.log 2 ≤
      ∑ u ∈ Finset.Ico 1 (j + 1), (2 * (u : ℝ) + 1) * Real.log (lcmUpTo u)
    have hj1 : 1 ≤ j := by dsimp [j]; omega
    have hIco : Finset.Ico 1 (j + 1) = insert j (Finset.Ico 1 j) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [hIco, Finset.sum_insert (by simp)]
    have hpow : ((2 : ℝ) ^ (j - 1)) ≤ (lcmUpTo j : ℝ) := by
      exact_mod_cast two_pow_pred_le_lcmUpTo hj1
    have hlog_step : ((j : ℝ) - 1) * Real.log 2 ≤ Real.log (lcmUpTo j) := by
      have hlt := Real.log_le_log (by positivity) hpow
      rw [Real.log_pow, Nat.cast_sub hj1, Nat.cast_one] at hlt
      exact hlt
    have hterm : (2 * (j : ℝ) + 1) * (((j : ℝ) - 1) * Real.log 2) ≤
        (2 * (j : ℝ) + 1) * Real.log (lcmUpTo j) :=
      mul_le_mul_of_nonneg_left hlog_step (by positivity)
    have hpoly : ((2 : ℝ) / 3 * ((j + 1 : ℕ) : ℝ) ^ 3 - 3 / 2 * ((j + 1 : ℕ) : ℝ) ^ 2 -
          1 / 6 * ((j + 1 : ℕ) : ℝ) + 1) * Real.log 2 =
        ((2 : ℝ) / 3 * (j : ℝ) ^ 3 - 3 / 2 * (j : ℝ) ^ 2 - 1 / 6 * (j : ℝ) + 1) * Real.log 2 +
          (2 * (j : ℝ) + 1) * (((j : ℝ) - 1) * Real.log 2) := by
      push_cast
      ring
    rw [hpoly]
    linarith [ih hj1]

lemma log_two_lt_eighteen_twentyFifths : Real.log 2 < 18 / 25 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h1 : (1 / 25 : ℝ) + 1 < Real.exp (1 / 25) := Real.add_one_lt_exp (by norm_num)
  have hpow18 : ((26 / 25 : ℝ) ^ 18) < (Real.exp (1 / 25)) ^ 18 :=
    pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
  have hexp : (Real.exp (1 / 25)) ^ 18 = Real.exp (18 / 25) := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [hexp] at hpow18
  linarith [show (2 : ℝ) < (26 / 25 : ℝ) ^ 18 by norm_num]

lemma sum_Ico_eq_sum_range_weighted_lcm (t : ℕ) :
    ∑ j ∈ Finset.Ico 1 t, (2 * (j : ℝ) + 1) * Real.log (lcmUpTo j) =
      ∑ j ∈ Finset.range t, (2 * (j : ℝ) + 1) * Real.log (Nat.lcmUpto j) := by
  cases t with
  | zero => simp
  | succ m =>
    have hunion : Finset.range (m + 1) = insert 0 (Finset.Ico 1 (m + 1)) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    have h0 : Real.log (Nat.lcmUpto 0) = 0 := by
      rw [← Chebyshev.psi_eq_log_lcmUpto]
      simp [Chebyshev.psi_eq_sum_Icc, ArithmeticFunction.map_zero]
    rw [hunion, Finset.sum_insert (by simp), h0, mul_zero, zero_add]

/-- **Sharp Zeta-Free Cubic Lower Bound for `t ≥ 6` (`- 5` Constant):** From `2^m ≤ L(m)` on
`m ≥ 7`, `((2/3) t^3 - (1/2) t^2 - (1/6) t) log 2 - 5 ≤ S(t)` holds for every integer `t ≥ 6`. -/
theorem zeta_free_weighted_lcm_cubic_lower_ge_six {t : ℕ} (ht : 6 ≤ t) :
    ((2 : ℝ) / 3 * (t : ℝ) ^ 3 - 1 / 2 * (t : ℝ) ^ 2 - 1 / 6 * (t : ℝ)) * Real.log 2 - 5 ≤
      ∑ j ∈ Finset.Ico 1 t, (2 * (j : ℝ) + 1) * Real.log (lcmUpTo j) := by
  have hlog2_hi : Real.log 2 < 18 / 25 := log_two_lt_eighteen_twentyFifths
  have hbase6 : ((2 : ℝ) / 3 * (6 : ℝ) ^ 3 - 1 / 2 * (6 : ℝ) ^ 2 - 1 / 6 * (6 : ℝ)) *
        Real.log 2 - 5 ≤
      ∑ j ∈ Finset.Ico (1 : ℕ) 6, (2 * (j : ℝ) + 1) * Real.log (lcmUpTo j) := by
    rw [sum_Ico_eq_sum_range_weighted_lcm, weighted_log_lcm]
    have h0 : ArithmeticFunction.vonMangoldt 0 = 0 := ArithmeticFunction.map_zero
    have h1 : ArithmeticFunction.vonMangoldt 1 = 0 := ArithmeticFunction.vonMangoldt_apply_one
    have h2 : ArithmeticFunction.vonMangoldt 2 = Real.log 2 := by
      simpa using ArithmeticFunction.vonMangoldt_apply_prime (by norm_num : Nat.Prime 2)
    have h3 : ArithmeticFunction.vonMangoldt 3 = Real.log 3 := by
      simpa using ArithmeticFunction.vonMangoldt_apply_prime (by norm_num : Nat.Prime 3)
    have h4 : ArithmeticFunction.vonMangoldt 4 = Real.log 2 := by
      rw [show (4 : ℕ) = 2 ^ 2 from rfl,
        ArithmeticFunction.vonMangoldt_apply_pow (by norm_num), h2]
    have h5 : ArithmeticFunction.vonMangoldt 5 = Real.log 5 := by
      simpa using ArithmeticFunction.vonMangoldt_apply_prime (by norm_num : Nat.Prime 5)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      h0, h1, h2, h3, h4, h5]
    push_cast
    have hpow : ((2 : ℝ) ^ 68) < (3 : ℝ) ^ 27 * (5 : ℝ) ^ 11 := by norm_num
    have hlt := Real.log_lt_log (by positivity) hpow
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_pow] at hlt
    push_cast at hlt
    linarith
  have hbase7 : ((2 : ℝ) / 3 * (7 : ℝ) ^ 3 - 1 / 2 * (7 : ℝ) ^ 2 - 1 / 6 * (7 : ℝ)) *
        Real.log 2 - 5 ≤
      ∑ j ∈ Finset.Ico (1 : ℕ) 7, (2 * (j : ℝ) + 1) * Real.log (lcmUpTo j) := by
    rw [sum_Ico_eq_sum_range_weighted_lcm, weighted_log_lcm_seven]
    have hpow : ((2 : ℝ) ^ 119) < (3 : ℝ) ^ 40 * (5 : ℝ) ^ 24 := by norm_num
    have hlt := Real.log_lt_log (by positivity) hpow
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_pow] at hlt
    push_cast at hlt
    linarith
  rcases eq_or_lt_of_le ht with rfl | hgt6
  · exact hbase6
  · obtain ⟨m, rfl⟩ : ∃ m, t = 7 + m := ⟨t - 7, by omega⟩
    induction m with
    | zero => simpa using hbase7
    | succ r ih =>
      let j : ℕ := 7 + r
      change ((2 : ℝ) / 3 * ((j + 1 : ℕ) : ℝ) ^ 3 - 1 / 2 * ((j + 1 : ℕ) : ℝ) ^ 2 -
          1 / 6 * ((j + 1 : ℕ) : ℝ)) * Real.log 2 - 5 ≤
        ∑ u ∈ Finset.Ico 1 (j + 1), (2 * (u : ℝ) + 1) * Real.log (lcmUpTo u)
      have hj7 : 7 ≤ j := by dsimp [j]; omega
      have hIco : Finset.Ico 1 (j + 1) = insert j (Finset.Ico 1 j) := by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      rw [hIco, Finset.sum_insert (by simp)]
      have hpow : ((2 : ℝ) ^ j) ≤ (lcmUpTo j : ℝ) := by
        exact_mod_cast two_pow_le_lcmUpTo_of_ge_seven hj7
      have hlog_step : (j : ℝ) * Real.log 2 ≤ Real.log (lcmUpTo j) := by
        have hlt := Real.log_le_log (by positivity) hpow
        rwa [Real.log_pow] at hlt
      have hterm : (2 * (j : ℝ) + 1) * ((j : ℝ) * Real.log 2) ≤
          (2 * (j : ℝ) + 1) * Real.log (lcmUpTo j) :=
        mul_le_mul_of_nonneg_left hlog_step (by positivity)
      have hpoly : ((2 : ℝ) / 3 * ((j + 1 : ℕ) : ℝ) ^ 3 - 1 / 2 * ((j + 1 : ℕ) : ℝ) ^ 2 -
            1 / 6 * ((j + 1 : ℕ) : ℝ)) * Real.log 2 =
          ((2 : ℝ) / 3 * (j : ℝ) ^ 3 - 1 / 2 * (j : ℝ) ^ 2 - 1 / 6 * (j : ℝ)) * Real.log 2 +
            (2 * (j : ℝ) + 1) * ((j : ℝ) * Real.log 2) := by
        push_cast
        ring
      rw [hpoly]
      have hih : ((2 : ℝ) / 3 * (j : ℝ) ^ 3 - 1 / 2 * (j : ℝ) ^ 2 -
            1 / 6 * (j : ℝ)) * Real.log 2 - 5 ≤
          ∑ u ∈ Finset.Ico 1 j, (2 * (u : ℝ) + 1) * Real.log (lcmUpTo u) :=
        ih (by omega) (by omega)
      linarith [hih, hterm]

/-- **All-`t ≥ 1` Uniform Zeta-Free Cubic Lower Bound (`- 11` Global Constant):**
Valid unconditionally across **every** integer `t ≥ 1` (accounting for the global worst-case
finite-range offset `40 log 2 - 16 log 3 ≈ 10.1481 < 11` at `t = 5`). -/
theorem zeta_free_weighted_lcm_cubic_lower {t : ℕ} (ht : 1 ≤ t) :
    ((2 : ℝ) / 3 * (t : ℝ) ^ 3 - 1 / 2 * (t : ℝ) ^ 2 - 1 / 6 * (t : ℝ)) * Real.log 2 - 11 ≤
      ∑ j ∈ Finset.Ico 1 t, (2 * (j : ℝ) + 1) * Real.log (lcmUpTo j) := by
  by_cases ht6 : 6 ≤ t
  · linarith [zeta_free_weighted_lcm_cubic_lower_ge_six ht6]
  · have hlog2_hi : Real.log 2 < 18 / 25 := log_two_lt_eighteen_twentyFifths
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hexact := zeta_free_weighted_lcm_cubic_lower_exact ht
    have ht_cases : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 := by omega
    rcases ht_cases with rfl | rfl | rfl | rfl | rfl
    · push_cast at hexact ⊢; linarith
    · push_cast at hexact ⊢; linarith
    · push_cast at hexact ⊢; linarith
    · push_cast at hexact ⊢; linarith
    · rw [sum_Ico_eq_sum_range_weighted_lcm, weighted_log_lcm]
      have h0 : ArithmeticFunction.vonMangoldt 0 = 0 := ArithmeticFunction.map_zero
      have h1 : ArithmeticFunction.vonMangoldt 1 = 0 := ArithmeticFunction.vonMangoldt_apply_one
      have h2 : ArithmeticFunction.vonMangoldt 2 = Real.log 2 := by
        simpa using ArithmeticFunction.vonMangoldt_apply_prime (by norm_num : Nat.Prime 2)
      have h3 : ArithmeticFunction.vonMangoldt 3 = Real.log 3 := by
        simpa using ArithmeticFunction.vonMangoldt_apply_prime (by norm_num : Nat.Prime 3)
      have h4 : ArithmeticFunction.vonMangoldt 4 = Real.log 2 := by
        rw [show (4 : ℕ) = 2 ^ 2 from rfl,
          ArithmeticFunction.vonMangoldt_apply_pow (by norm_num), h2]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        h0, h1, h2, h3, h4]
      push_cast
      have hpow : ((2 : ℝ) ^ 25) < (3 : ℝ) ^ 16 := by norm_num
      have hlt := Real.log_lt_log (by positivity) hpow
      rw [Real.log_pow, Real.log_pow] at hlt
      push_cast at hlt
      linarith

/-! ## Section 3: Prime-Power Jump Characterization & Exact Target Range `1 ≤ t ≤ 25` -/

/-- **Logarithmic Prime-Power Jump Identity:** `log L(n + 1) - log L(n) = Λ(n + 1)` for all `n`. -/
theorem log_lcmUpTo_succ_sub (n : ℕ) :
    Real.log (lcmUpTo (n + 1)) - Real.log (lcmUpTo n) =
      ArithmeticFunction.vonMangoldt (n + 1) := by
  unfold lcmUpTo
  rw [← Chebyshev.psi_eq_log_lcmUpto, ← Chebyshev.psi_eq_log_lcmUpto,
    Chebyshev.psi_eq_sum_Icc, Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast, Nat.floor_natCast]
  have hIcc : Finset.Icc 0 (n + 1) = insert (n + 1) (Finset.Icc 0 n) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc, Finset.sum_insert (by simp)]
  ring

/-- **No-Jump Characterization off Prime Powers:** Whenever `n + 1` is not a prime power,
`lcmUpTo (n + 1) = lcmUpTo n`. -/
theorem lcmUpTo_succ_of_not_isPrimePow {n : ℕ} (hnp : ¬ IsPrimePow (n + 1)) :
    lcmUpTo (n + 1) = lcmUpTo n := by
  have hdiff := log_lcmUpTo_succ_sub n
  rw [ArithmeticFunction.vonMangoldt_apply] at hdiff
  simp only [hnp, ↓reduceIte] at hdiff
  have hlog_eq : Real.log (lcmUpTo (n + 1)) = Real.log (lcmUpTo n) := by linarith
  have hpos1 : (0 : ℝ) < (lcmUpTo (n + 1) : ℝ) := by exact_mod_cast Nat.lcmUpto_pos (n + 1)
  have hpos0 : (0 : ℝ) < (lcmUpTo n : ℝ) := by exact_mod_cast Nat.lcmUpto_pos n
  have hexp : ((lcmUpTo (n + 1) : ℕ) : ℝ) = ((lcmUpTo n : ℕ) : ℝ) := by
    rw [← Real.exp_log hpos1, hlog_eq, Real.exp_log hpos0]
  exact_mod_cast hexp

/-- **Exact Factor-`p` Jump at Prime Powers:** At every prime power `p^k` (`p` prime, `k ≥ 1`),
`lcmUpTo (p^k) = p * lcmUpTo (p^k - 1)`. -/
theorem lcmUpTo_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    lcmUpTo (p ^ k) = p * lcmUpTo (p ^ k - 1) := by
  have hpk_pos : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
  have hsucc : p ^ k - 1 + 1 = p ^ k := Nat.sub_add_cancel hpk_pos
  have hdiff := log_lcmUpTo_succ_sub (p ^ k - 1)
  rw [hsucc, ArithmeticFunction.vonMangoldt_apply_pow (by omega),
    ArithmeticFunction.vonMangoldt_apply_prime hp] at hdiff
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hpos1 : (0 : ℝ) < (lcmUpTo (p ^ k) : ℝ) := by exact_mod_cast Nat.lcmUpto_pos (p ^ k)
  have hpos0 : (0 : ℝ) < (lcmUpTo (p ^ k - 1) : ℝ) := by
    exact_mod_cast Nat.lcmUpto_pos (p ^ k - 1)
  have hlog_eq : Real.log (lcmUpTo (p ^ k)) =
      Real.log ((p : ℝ) * (lcmUpTo (p ^ k - 1) : ℝ)) := by
    rw [Real.log_mul hp_pos.ne' hpos0.ne']
    linarith
  have hexp : ((lcmUpTo (p ^ k) : ℕ) : ℝ) =
      ((p * lcmUpTo (p ^ k - 1) : ℕ) : ℝ) := by
    push_cast
    rw [← Real.exp_log hpos1, hlog_eq, Real.exp_log (mul_pos hp_pos hpos0)]
  exact_mod_cast hexp

/-- Structural base-2 exponent step function `lbExp j` satisfying `2 ^ (lbExp j) ≤ lcmUpTo j`
via the prime-power jump theorem `lcmUpTo_prime_pow`. -/
def lbExp : ℕ → ℕ
  | 0 | 1 => 0
  | 2 => 1
  | 3 => 2
  | 4 => 3
  | 5 | 6 => 5
  | 7 | 8 => 8
  | 9 | 10 => 11
  | 11 | 12 => 14
  | 13 | 14 | 15 | 16 => 18
  | 17 | 18 => 23
  | 19 | 20 | 21 | 22 => 27
  | _ + 23 => 32

/-- Cumulative `(2j + 1)`-weighted base-2 exponent `∑_{j < t} (2j + 1) * lbExp j`. -/
def lbCoeffSum : ℕ → ℕ
  | 0 => 0
  | t + 1 => lbCoeffSum t + (2 * t + 1) * lbExp t

lemma three_fifths_lt_log_two_aux : (3 / 5 : ℝ) < Real.log 2 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h1 : (-1 / 5 : ℝ) + 1 < Real.exp (-1 / 5) := Real.add_one_lt_exp (by norm_num)
  have h2 : Real.exp (1 / 5) * Real.exp (-1 / 5) = 1 := by
    rw [← Real.exp_add]
    norm_num
  have hexp_pos : 0 < Real.exp (1 / 5) := Real.exp_pos _
  have hlt : Real.exp (1 / 5) < 5 / 4 := by nlinarith
  have hpow3 : Real.exp (3 / 5) = (Real.exp (1 / 5)) ^ 3 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [hpow3]
  nlinarith [sq_nonneg (Real.exp (1 / 5))]

lemma two_pow_lbExp_le_lcmUpTo (j : ℕ) : 2 ^ lbExp j ≤ lcmUpTo j := by
  have hmono : ∀ {a b : ℕ}, a ≤ b → lcmUpTo a ≤ lcmUpTo b := fun hab ↦
    Nat.le_of_dvd (Nat.lcmUpto_pos _) (Nat.lcmUpto_dvd_lcmUpto hab)
  have h2 : 2 ≤ lcmUpTo 2 := by
    have h := lcmUpTo_prime_pow (p := 2) (k := 1) (by norm_num) (le_refl 1)
    norm_num at h
    have h1 : 1 ≤ lcmUpTo 1 := Nat.lcmUpto_pos 1
    omega
  have h3 : 6 ≤ lcmUpTo 3 := by
    have h := lcmUpTo_prime_pow (p := 3) (k := 1) (by norm_num) (le_refl 1)
    norm_num at h
    omega
  have h4 : 12 ≤ lcmUpTo 4 := by
    have h := lcmUpTo_prime_pow (p := 2) (k := 2) (by norm_num) (by norm_num)
    norm_num at h
    omega
  have h5 : 60 ≤ lcmUpTo 5 := by
    have h := lcmUpTo_prime_pow (p := 5) (k := 1) (by norm_num) (le_refl 1)
    norm_num at h
    omega
  have h7 : 420 ≤ lcmUpTo 7 := by
    have h := lcmUpTo_prime_pow (p := 7) (k := 1) (by norm_num) (le_refl 1)
    norm_num at h
    have hm := hmono (by norm_num : 5 ≤ 6)
    omega
  have h8 : 840 ≤ lcmUpTo 8 := by
    have h := lcmUpTo_prime_pow (p := 2) (k := 3) (by norm_num) (by norm_num)
    norm_num at h
    omega
  have h9 : 2520 ≤ lcmUpTo 9 := by
    have h := lcmUpTo_prime_pow (p := 3) (k := 2) (by norm_num) (by norm_num)
    norm_num at h
    omega
  have h11 : 27720 ≤ lcmUpTo 11 := by
    have h := lcmUpTo_prime_pow (p := 11) (k := 1) (by norm_num) (le_refl 1)
    norm_num at h
    have hm := hmono (by norm_num : 9 ≤ 10)
    omega
  have h13 : 360360 ≤ lcmUpTo 13 := by
    have h := lcmUpTo_prime_pow (p := 13) (k := 1) (by norm_num) (le_refl 1)
    norm_num at h
    have hm := hmono (by norm_num : 11 ≤ 12)
    omega
  have h16 : 720720 ≤ lcmUpTo 16 := by
    have h := lcmUpTo_prime_pow (p := 2) (k := 4) (by norm_num) (by norm_num)
    norm_num at h
    have hm := hmono (by norm_num : 13 ≤ 15)
    omega
  have h17 : 12252240 ≤ lcmUpTo 17 := by
    have h := lcmUpTo_prime_pow (p := 17) (k := 1) (by norm_num) (le_refl 1)
    norm_num at h
    omega
  have h19 : 232792560 ≤ lcmUpTo 19 := by
    have h := lcmUpTo_prime_pow (p := 19) (k := 1) (by norm_num) (le_refl 1)
    norm_num at h
    have hm := hmono (by norm_num : 17 ≤ 18)
    omega
  have h23 : 5354228880 ≤ lcmUpTo 23 := by
    have h := lcmUpTo_prime_pow (p := 23) (k := 1) (by norm_num) (le_refl 1)
    norm_num at h
    have hm := hmono (by norm_num : 19 ≤ 22)
    omega
  match j with
  | 0 => exact Nat.lcmUpto_pos 0
  | 1 => exact Nat.lcmUpto_pos 1
  | 2 => simpa [lbExp] using h2
  | 3 => dsimp [lbExp]; omega
  | 4 => dsimp [lbExp]; omega
  | 5 => dsimp [lbExp]; omega
  | 6 => have := hmono (by norm_num : 5 ≤ 6); dsimp [lbExp]; omega
  | 7 => dsimp [lbExp]; omega
  | 8 => dsimp [lbExp]; omega
  | 9 => dsimp [lbExp]; omega
  | 10 => have := hmono (by norm_num : 9 ≤ 10); dsimp [lbExp]; omega
  | 11 => dsimp [lbExp]; omega
  | 12 => have := hmono (by norm_num : 11 ≤ 12); dsimp [lbExp]; omega
  | 13 => dsimp [lbExp]; omega
  | 14 => have := hmono (by norm_num : 13 ≤ 14); dsimp [lbExp]; omega
  | 15 => have := hmono (by norm_num : 13 ≤ 15); dsimp [lbExp]; omega
  | 16 => dsimp [lbExp]; omega
  | 17 => dsimp [lbExp]; omega
  | 18 => have := hmono (by norm_num : 17 ≤ 18); dsimp [lbExp]; omega
  | 19 => dsimp [lbExp]; omega
  | 20 => have := hmono (by norm_num : 19 ≤ 20); dsimp [lbExp]; omega
  | 21 => have := hmono (by norm_num : 19 ≤ 21); dsimp [lbExp]; omega
  | 22 => have := hmono (by norm_num : 19 ≤ 22); dsimp [lbExp]; omega
  | m + 23 =>
    have := hmono (by omega : 23 ≤ m + 23)
    dsimp [lbExp]
    omega

lemma lbCoeffSum_mul_le_weighted_lcm (t : ℕ) :
    ((lbCoeffSum t : ℕ) : ℝ) * (3 / 5) ≤
      ∑ j ∈ Finset.range t, (2 * (j : ℝ) + 1) * Real.log (Nat.lcmUpto j) := by
  induction t with
  | zero =>
    simp [lbCoeffSum]
  | succ m ih =>
    rw [Finset.sum_range_succ, lbCoeffSum]
    push_cast
    rw [add_mul]
    have hpow : ((2 : ℝ) ^ lbExp m) ≤ (Nat.lcmUpto m : ℝ) := by
      exact_mod_cast two_pow_lbExp_le_lcmUpTo m
    have hlog_le : (lbExp m : ℝ) * Real.log 2 ≤ Real.log (Nat.lcmUpto m) := by
      have hlt := Real.log_le_log (by positivity) hpow
      rwa [Real.log_pow] at hlt
    have hlog2 := three_fifths_lt_log_two_aux
    have hexp_nn : (0 : ℝ) ≤ (lbExp m : ℝ) := Nat.cast_nonneg _
    have hstep : (lbExp m : ℝ) * (3 / 5) ≤ Real.log (Nat.lcmUpto m) := by nlinarith
    have hterm : (2 * (m : ℝ) + 1) * ((lbExp m : ℝ) * (3 / 5)) ≤
        (2 * (m : ℝ) + 1) * Real.log (Nat.lcmUpto m) :=
      mul_le_mul_of_nonneg_left hstep (by positivity)
    linarith

lemma lt_mul_sqrt_of_sq_lt {a t : ℝ} (ht : 0 ≤ t) (h : a ^ 2 < t ^ 5) :
    a < t ^ 2 * Real.sqrt t := by
  have hrhs_nn : 0 ≤ t ^ 2 * Real.sqrt t := mul_nonneg (sq_nonneg t) (Real.sqrt_nonneg t)
  have hrhs_sq : (t ^ 2 * Real.sqrt t) ^ 2 = t ^ 5 := by
    calc (t ^ 2 * Real.sqrt t) ^ 2
        = t ^ 4 * (Real.sqrt t) ^ 2 := by ring
      _ = t ^ 4 * t := by rw [Real.sq_sqrt ht]
      _ = t ^ 5 := by ring
  by_contra hge
  push Not at hge
  have hsq_le : (t ^ 2 * Real.sqrt t) ^ 2 ≤ a ^ 2 := by
    simpa only [sq] using mul_self_le_mul_self hrhs_nn hge
  linarith

/-- **Extended Kernel-Verified Exact Target Range (`1 ≤ t ≤ 25`):**
Verifies `S(t) = ∑_{j=1}^{t-1} (2j + 1) log L(j) > (2/3) t^3 - t^(5/2)` across every integer
`1 ≤ t ≤ 25` via the prime-power jump chain `lcmUpTo_prime_pow` and pure standard kernel axioms
(zero `decide` / `native_decide`). -/
theorem lcm_rh_target_one_to_twentyFive {t : ℕ} (ht1 : 1 ≤ t) (ht25 : t ≤ 25) :
    (2 : ℝ) / 3 * (t : ℝ) ^ 3 - (t : ℝ) ^ 2 * Real.sqrt t <
      ∑ j ∈ Finset.Ico 1 t, (2 * (j : ℝ) + 1) * Real.log (lcmUpTo j) := by
  rw [sum_Ico_eq_sum_range_weighted_lcm]
  refine lt_of_lt_of_le ?_ (lbCoeffSum_mul_le_weighted_lcm t)
  rw [sub_lt_iff_lt_add', ← sub_lt_iff_lt_add]
  apply lt_mul_sqrt_of_sq_lt (Nat.cast_nonneg t)
  have ht_cases :
      t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨
      t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 ∨ t = 19 ∨
      t = 20 ∨ t = 21 ∨ t = 22 ∨ t = 23 ∨ t = 24 ∨ t = 25 := by omega
  rcases ht_cases with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  · rw [show lbCoeffSum 1 = 0 from rfl]; norm_num
  · rw [show lbCoeffSum 2 = 0 from rfl]; norm_num
  · rw [show lbCoeffSum 3 = 5 from rfl]; norm_num
  · rw [show lbCoeffSum 4 = 19 from rfl]; norm_num
  · rw [show lbCoeffSum 5 = 46 from rfl]; norm_num
  · rw [show lbCoeffSum 6 = 101 from rfl]; norm_num
  · rw [show lbCoeffSum 7 = 166 from rfl]; norm_num
  · rw [show lbCoeffSum 8 = 286 from rfl]; norm_num
  · rw [show lbCoeffSum 9 = 422 from rfl]; norm_num
  · rw [show lbCoeffSum 10 = 631 from rfl]; norm_num
  · rw [show lbCoeffSum 11 = 862 from rfl]; norm_num
  · rw [show lbCoeffSum 12 = 1184 from rfl]; norm_num
  · rw [show lbCoeffSum 13 = 1534 from rfl]; norm_num
  · rw [show lbCoeffSum 14 = 2020 from rfl]; norm_num
  · rw [show lbCoeffSum 15 = 2542 from rfl]; norm_num
  · rw [show lbCoeffSum 16 = 3100 from rfl]; norm_num
  · rw [show lbCoeffSum 17 = 3694 from rfl]; norm_num
  · rw [show lbCoeffSum 18 = 4499 from rfl]; norm_num
  · rw [show lbCoeffSum 19 = 5350 from rfl]; norm_num
  · rw [show lbCoeffSum 20 = 6403 from rfl]; norm_num
  · rw [show lbCoeffSum 21 = 7510 from rfl]; norm_num
  · rw [show lbCoeffSum 22 = 8671 from rfl]; norm_num
  · rw [show lbCoeffSum 23 = 9886 from rfl]; norm_num
  · rw [show lbCoeffSum 24 = 11390 from rfl]; norm_num
  · rw [show lbCoeffSum 25 = 12958 from rfl]; norm_num

end ArithmeticJets.SimultaneousMinima
