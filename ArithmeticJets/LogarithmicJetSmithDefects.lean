/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Finset.Sort
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Two-Flag Logarithmic Jet Smith Normal Forms, Greedy Contact Bounds, and Extremal Curves

This module formalizes Section 6 of `Jet-extensions.tex` (`lines 1535–1779`, Theorems 6.2, 6.3,
and 6.4), computing the local Smith invariants and global defect divisor of logarithmic jet maps on
curves, proving the optimal greedy contact-order bound with polynomial attainment, and constructing
equality arrangements in every projective dimension `n ≥ 1` alongside the four-line
Browkin–Brzeziński plane curve:

1. **Part I — Two-Flag Simultaneous Basis & Local Logarithmic Wronskian Smith Invariants
   (`Jet-extensions` Theorem 6.3, lines 1657–1695):**
   - For any pair of bounded decreasing subspace filtrations `F, H' : ℕ → Submodule k V` with
     `H' m ≤ F m`, defines `interDim k F H' a m = finrank k (F a ⊓ H' m)` and
     `flagMult k F H' a m = interDim a m + interDim (a + 1) (m + 1) - (interDim (a + 1) m +
     interDim a (m + 1))` (with integer lift `flagMultInt`), proves Grassmann supermodularity and
     `flagMult a m = finrank k (F a ⊓ H' m) - finrank k ((F (a + 1) ⊓ H' m) ⊔ (F a ⊓ H' (m + 1)))`,
     proves `flagMult a m = 0` whenever `a < m`, proves row/column/total telescoping identities and
     the exact two-flag defect sum
     `∑ a < L, ∑ m < L, (a - m) * flagMult a m = ∑ r ∈ Ico 1 L, (finrank k (F r) -
     finrank k (H' r))`, and constructs a simultaneous `k`-basis of `V` adapted to both flags.
   - Formalizes `logDerivPoly` (`p ↦ X * p'`) on `R[X]`, its monomial eigenfunction law
     `(logDerivPoly^[j]) (X ^ a) = (a ^ j : R) • X ^ a`, and the Smith-reduced logarithmic jet
     matrix `reducedLogJetMatrix`, proving its `X = 0` specialization has determinant
     `(∏ i, (f i).coeff (a i)) * (Matrix.vandermonde (fun i ↦ (a i : R))).det`.
2. **Part II — Global Wronskian Defect Ledger, Base-Change Law, & Optimal Greedy Contact Bound
   (`Jet-extensions` Theorem 6.2 & lines 1697–1716):**
   - Proves the global Wronskian capacity-defect balance
     `(q - n - 1) * h + degΔ = binom(n + 1, 2) * (2 * g - 2 + |S|)`, the exact zero-defect
     characterization, and the finite-cover ramification pullback identity adding
     `binom(n + 1, 2) * (e_{b'} - 1)` off `S`.
   - Defines `greedyOrder m` (`b 0 = m 0`, `b (i + 1) = max (m (i + 1)) (b i + 1)`), proves
     `∑ (a_i - m_i) ≥ ∑ (b_i - m_i) ≥ binom(n + 1 - r_b, 2)`, and proves genuine two-flag
     polynomial attainment on `f_i(X) = X^{m_i}` (`b_i = m_i`) / `X^{m_i} + X^{b_i}` (`b_i > m_i`).
3. **Part III — Extremal Rational Normal Curves in All Dimensions `n ≥ 1` & Browkin–Brzeziński
   Four-Line Plane Curve (`Jet-extensions` Theorem 6.4 & lines 1720–1779):**
   - Formalizes `twoPointForm n a b j = (X - C a)^j * (X - C b)^(n - j)`, proves single-pair basis
     and exact contact properties, proves the binomial-Vandermonde Taylor-wedge determinant
     nonvanishing in characteristic zero, verifies capacity attainment `C_n (|S| - 2) > 0` across
     all `n ≥ 1, k ≥ 2` plus an explicit `20`-minor general-position witness in even dimension
     `n = 2` (`(0, 1)` and `(2, 4)` in `ℙ²`), and proves linear nondegeneracy, exact Wronskian, and
     `3 N` four-line sharpness of the Browkin–Brzeziński curve `[-t^{3N} : 3 t^N (t^N - 1) : 1]`.
-/

@[expose] public section

namespace ArithmeticJets.LogarithmicJetSmithDefects

open scoped BigOperators Polynomial Matrix

/-! ## Part I: Two-Flag Simultaneous Basis, Exact Defect Sum, and Logarithmic Jet Smith Form -/

section TwoFlagAlgebra

variable (k : Type*) [Field k] {V : Type*} [AddCommGroup V] [Module k V]

/-- Dimension `d_{a, m} = finrank_k (F_a ⊓ H'_m)` of the intersection of two subspace filtrations
at levels `(a, m)` (`Jet-extensions` §6.2, line 1667). -/
noncomputable def interDim (F H' : ℕ → Submodule k V) (a m : ℕ) : ℕ :=
  Module.finrank k ↥(F a ⊓ H' m)

/-- Natural-number two-flag multiplicity
`ν_{a, m} = d_{a, m} + d_{a+1, m+1} - (d_{a+1, m} + d_{a, m+1})`
(`Jet-extensions` §6.2, eq. (1670)). -/
noncomputable def flagMult (F H' : ℕ → Submodule k V) (a m : ℕ) : ℕ :=
  interDim k F H' a m + interDim k F H' (a + 1) (m + 1) -
    (interDim k F H' (a + 1) m + interDim k F H' a (m + 1))

/-- Integer-valued two-flag multiplicity `d_{a, m} - d_{a+1, m} - d_{a, m+1} + d_{a+1, m+1}`. -/
noncomputable def flagMultInt (F H' : ℕ → Submodule k V) (a m : ℕ) : ℤ :=
  (interDim k F H' a m : ℤ) - (interDim k F H' (a + 1) m : ℤ) -
    (interDim k F H' a (m + 1) : ℤ) + (interDim k F H' (a + 1) (m + 1) : ℤ)

/-- Next-step sub-intersection `(F_{a+1} ⊓ H'_m) ⊔ (F_a ⊓ H'_{m+1})` inside `F_a ⊓ H'_m`. -/
def nextInterSup {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (F H' : ℕ → Submodule k V) (a m : ℕ) : Submodule k V :=
  (F (a + 1) ⊓ H' m) ⊔ (F a ⊓ H' (m + 1))

/-- For decreasing filtrations `F` and `H'`,
`(F_{a+1} ⊓ H'_m) ⊓ (F_a ⊓ H'_{m+1}) = F_{a+1} ⊓ H'_{m+1}`. -/
lemma flag_subspace_inf_eq {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {F H' : ℕ → Submodule k V} (hF : Antitone F) (hH : Antitone H') (a m : ℕ) :
    (F (a + 1) ⊓ H' m) ⊓ (F a ⊓ H' (m + 1)) = F (a + 1) ⊓ H' (m + 1) := by
  have hFa : F (a + 1) ≤ F a := hF (Nat.le_succ a)
  have hHm : H' (m + 1) ≤ H' m := hH (Nat.le_succ m)
  apply le_antisymm
  · exact le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_right)
  · exact le_inf (le_inf inf_le_left (inf_le_right.trans hHm))
      (le_inf (inf_le_left.trans hFa) inf_le_right)

/-- For decreasing filtrations `F` and `H'`, `(F_{a+1} ⊓ H'_m) ⊔ (F_a ⊓ H'_{m+1}) ≤ F_a ⊓ H'_m`. -/
lemma nextInterSup_le_inter {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {F H' : ℕ → Submodule k V} (hF : Antitone F) (hH : Antitone H') (a m : ℕ) :
    nextInterSup F H' a m ≤ F a ⊓ H' m := by
  unfold nextInterSup
  exact sup_le (inf_le_inf_right (H' m) (hF (Nat.le_succ a)))
    (inf_le_inf_left (F a) (hH (Nat.le_succ m)))

/-- Grassmann modular identity on `(F_{a+1} ⊓ H'_m)` and `(F_a ⊓ H'_{m+1})`. -/
lemma finrank_nextInterSup_add_interDim [FiniteDimensional k V] {F H' : ℕ → Submodule k V}
    (hF : Antitone F) (hH : Antitone H') (a m : ℕ) :
    Module.finrank k ↥(nextInterSup F H' a m) + interDim k F H' (a + 1) (m + 1) =
      interDim k F H' (a + 1) m + interDim k F H' a (m + 1) := by
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq (F (a + 1) ⊓ H' m) (F a ⊓ H' (m + 1))
  rw [flag_subspace_inf_eq hF hH a m] at hmod
  exact hmod

/-- **Grassmann Supermodularity of Two-Flag Intersections:**
`d_{a+1, m} + d_{a, m+1} ≤ d_{a, m} + d_{a+1, m+1}` for any two antitone filtrations. -/
theorem interDim_supermodular [FiniteDimensional k V] {F H' : ℕ → Submodule k V}
    (hF : Antitone F) (hH : Antitone H') (a m : ℕ) :
    interDim k F H' (a + 1) m + interDim k F H' a (m + 1) ≤
      interDim k F H' a m + interDim k F H' (a + 1) (m + 1) := by
  have hmod := finrank_nextInterSup_add_interDim k hF hH a m
  have hle : Module.finrank k ↥(nextInterSup F H' a m) ≤ interDim k F H' a m :=
    Submodule.finrank_mono (nextInterSup_le_inter hF hH a m)
  omega

/-- **Quotient/Complement Dimension Formula for `flagMult` (`Jet-extensions` Theorem 6.3 proof):**
`flagMult a m = finrank_k (F_a ⊓ H'_m) - finrank_k ((F_{a+1} ⊓ H'_m) ⊔ (F_a ⊓ H'_{m+1}))`. -/
theorem flagMult_eq_finrank_sub_sup [FiniteDimensional k V] {F H' : ℕ → Submodule k V}
    (hF : Antitone F) (hH : Antitone H') (a m : ℕ) :
    flagMult k F H' a m =
      Module.finrank k ↥(F a ⊓ H' m) - Module.finrank k ↥(nextInterSup F H' a m) := by
  have hmod := finrank_nextInterSup_add_interDim k hF hH a m
  have hle : Module.finrank k ↥(nextInterSup F H' a m) ≤ interDim k F H' a m :=
    Submodule.finrank_mono (nextInterSup_le_inter hF hH a m)
  unfold flagMult interDim at *
  omega

/-- Exact integer cast of `flagMult` under antitone filtrations. -/
theorem flagMult_coe_int [FiniteDimensional k V] {F H' : ℕ → Submodule k V}
    (hF : Antitone F) (hH : Antitone H') (a m : ℕ) :
    (flagMult k F H' a m : ℤ) = flagMultInt k F H' a m := by
  have hsup := interDim_supermodular k hF hH a m
  unfold flagMult flagMultInt
  omega

/-- Nonnegativity `0 ≤ flagMultInt k F H' a m` of the signed two-flag multiplicity. -/
theorem flagMultInt_nonneg [FiniteDimensional k V] {F H' : ℕ → Submodule k V}
    (hF : Antitone F) (hH : Antitone H') (a m : ℕ) :
    0 ≤ flagMultInt k F H' a m := by
  rw [← flagMult_coe_int k hF hH a m]
  exact Nat.cast_nonneg _

/-- **Sub-Diagonal Vanishing (`Jet-extensions` Theorem 6.3, line 1690):**
Whenever `∀ r, H' r ≤ F r` and `Antitone F`, `flagMult k F H' a m = 0` for all `a < m`. -/
theorem flagMult_eq_zero_of_lt {F H' : ℕ → Submodule k V}
    (hF : Antitone F) (hHF : ∀ r, H' r ≤ F r) {a m : ℕ} (ham : a < m) :
    flagMult k F H' a m = 0 := by
  have h1 : H' m ≤ F (a + 1) := (hHF m).trans (hF (by omega))
  have h2 : H' m ≤ F a := h1.trans (hF (Nat.le_succ a))
  have h3 : H' (m + 1) ≤ F (a + 1) := (hHF (m + 1)).trans (hF (by omega))
  have h4 : H' (m + 1) ≤ F a := h3.trans (hF (Nat.le_succ a))
  have hd1 : interDim k F H' a m = interDim k F H' (a + 1) m := by
    unfold interDim
    rw [inf_of_le_right h2, inf_of_le_right h1]
  have hd2 : interDim k F H' a (m + 1) = interDim k F H' (a + 1) (m + 1) := by
    unfold interDim
    rw [inf_of_le_right h4, inf_of_le_right h3]
  unfold flagMult
  omega

/-- Boundary vanishing `interDim k F H' a m = 0` when `F L = ⊥` and `L ≤ a`. -/
lemma interDim_eq_zero_of_le_left {F H' : ℕ → Submodule k V}
    (hF : Antitone F) {L : ℕ} (hFL : F L = ⊥) {a : ℕ} (ha : L ≤ a) (m : ℕ) :
    interDim k F H' a m = 0 := by
  have hbot : F a ⊓ H' m = ⊥ := eq_bot_iff.mpr (inf_le_left.trans ((hF ha).trans hFL.le))
  unfold interDim
  rw [hbot, finrank_bot]

/-- Boundary vanishing `interDim k F H' a m = 0` when `H' L = ⊥` and `L ≤ m`. -/
lemma interDim_eq_zero_of_le_right {F H' : ℕ → Submodule k V}
    (hH : Antitone H') {L : ℕ} (hHL : H' L = ⊥) (a : ℕ) {m : ℕ} (hm : L ≤ m) :
    interDim k F H' a m = 0 := by
  have hbot : F a ⊓ H' m = ⊥ := eq_bot_iff.mpr (inf_le_right.trans ((hH hm).trans hHL.le))
  unfold interDim
  rw [hbot, finrank_bot]

/-- Vanishing of `flagMult` beyond filtration length `L` in the first index (`L ≤ a`). -/
lemma flagMult_eq_zero_of_le_left {F H' : ℕ → Submodule k V}
    (hF : Antitone F) {L : ℕ} (hFL : F L = ⊥) {a : ℕ} (ha : L ≤ a) (m : ℕ) :
    flagMult k F H' a m = 0 := by
  unfold flagMult
  rw [interDim_eq_zero_of_le_left k hF hFL ha m,
    interDim_eq_zero_of_le_left k hF hFL (by omega) m,
    interDim_eq_zero_of_le_left k hF hFL ha (m + 1),
    interDim_eq_zero_of_le_left k hF hFL (by omega) (m + 1)]

/-- Vanishing of `flagMult` beyond filtration length `L` in the second index (`L ≤ m`). -/
lemma flagMult_eq_zero_of_le_right {F H' : ℕ → Submodule k V}
    (hH : Antitone H') {L : ℕ} (hHL : H' L = ⊥) (a : ℕ) {m : ℕ} (hm : L ≤ m) :
    flagMult k F H' a m = 0 := by
  unfold flagMult
  rw [interDim_eq_zero_of_le_right k hH hHL a hm,
    interDim_eq_zero_of_le_right k hH hHL (a + 1) hm,
    interDim_eq_zero_of_le_right k hH hHL a (by omega),
    interDim_eq_zero_of_le_right k hH hHL (a + 1) (by omega)]

variable [FiniteDimensional k V]

/-- Telescoping integer sum over `Finset.Ico a b`:
`∑ i ∈ Ico a b, (g i - g (i + 1)) = g a - g b` whenever `a ≤ b`. -/
lemma sum_Ico_sub_int (g : ℕ → ℤ) {a : ℕ} :
    ∀ {b : ℕ}, a ≤ b → ∑ i ∈ Finset.Ico a b, (g i - g (i + 1)) = g a - g b
  | 0, hab => by
    have ha0 : a = 0 := by omega
    subst ha0
    simp
  | b + 1, hab => by
    by_cases h : a ≤ b
    · rw [Finset.sum_Ico_succ_top h, sum_Ico_sub_int g h]
      ring
    · have hab_eq : a = b + 1 := by omega
      subst hab_eq
      simp

/-- Tail row telescoping sum: for any `m₀ : ℕ`,
`∑ m ∈ Ico m₀ L, flagMult a m = interDim a m₀ - interDim (a + 1) m₀` when `H' L = ⊥`. -/
lemma sum_Ico_row_flagMult {F H' : ℕ → Submodule k V}
    (hF : Antitone F) (hH : Antitone H') {L : ℕ} (hHL : H' L = ⊥) (a m₀ : ℕ) :
    ∑ m ∈ Finset.Ico m₀ L, flagMult k F H' a m =
      interDim k F H' a m₀ - interDim k F H' (a + 1) m₀ := by
  by_cases hmL : m₀ ≤ L
  · have hle_step : interDim k F H' (a + 1) m₀ ≤ interDim k F H' a m₀ :=
      Submodule.finrank_mono (inf_le_inf_right (H' m₀) (hF (Nat.le_succ a)))
    apply Nat.cast_injective (R := ℤ)
    rw [Nat.cast_sum, Nat.cast_sub hle_step]
    have hcongr : ∑ m ∈ Finset.Ico m₀ L, (flagMult k F H' a m : ℤ) =
        ∑ m ∈ Finset.Ico m₀ L,
          (((interDim k F H' a m : ℤ) - (interDim k F H' (a + 1) m : ℤ)) -
           ((interDim k F H' a (m + 1) : ℤ) - (interDim k F H' (a + 1) (m + 1) : ℤ))) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [flagMult_coe_int k hF hH a m]
      unfold flagMultInt
      ring
    rw [hcongr, sum_Ico_sub_int (fun m ↦ (interDim k F H' a m : ℤ) -
        (interDim k F H' (a + 1) m : ℤ)) hmL,
      interDim_eq_zero_of_le_right k hH hHL a le_rfl,
      interDim_eq_zero_of_le_right k hH hHL (a + 1) le_rfl]
    ring
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty,
      interDim_eq_zero_of_le_right k hH hHL a (by omega),
      interDim_eq_zero_of_le_right k hH hHL (a + 1) (by omega)]
    rfl

/-- **Row Telescoping Sum:**
`∑ m < L, flagMult a m = finrank_k (F_a) - finrank_k (F_{a+1})`. -/
theorem sum_range_row_flagMult {F H' : ℕ → Submodule k V}
    (hF : Antitone F) (hH : Antitone H') (hH0 : H' 0 = ⊤) {L : ℕ} (hHL : H' L = ⊥) (a : ℕ) :
    ∑ m ∈ Finset.range L, flagMult k F H' a m =
      Module.finrank k ↥(F a) - Module.finrank k ↥(F (a + 1)) := by
  have hrange : Finset.range L = Finset.Ico 0 L := by ext x; simp
  rw [hrange, sum_Ico_row_flagMult k hF hH hHL a 0]
  unfold interDim
  rw [hH0, inf_top_eq, inf_top_eq]

/-- Tail column telescoping sum: for any `a₀ : ℕ`,
`∑ a ∈ Ico a₀ L, flagMult a m = interDim a₀ m - interDim a₀ (m + 1)` when `F L = ⊥`. -/
lemma sum_Ico_col_flagMult {F H' : ℕ → Submodule k V}
    (hF : Antitone F) (hH : Antitone H') {L : ℕ} (hFL : F L = ⊥) (a₀ m : ℕ) :
    ∑ a ∈ Finset.Ico a₀ L, flagMult k F H' a m =
      interDim k F H' a₀ m - interDim k F H' a₀ (m + 1) := by
  by_cases haL : a₀ ≤ L
  · have hle_step : interDim k F H' a₀ (m + 1) ≤ interDim k F H' a₀ m :=
      Submodule.finrank_mono (inf_le_inf_left (F a₀) (hH (Nat.le_succ m)))
    apply Nat.cast_injective (R := ℤ)
    rw [Nat.cast_sum, Nat.cast_sub hle_step]
    have hcongr : ∑ a ∈ Finset.Ico a₀ L, (flagMult k F H' a m : ℤ) =
        ∑ a ∈ Finset.Ico a₀ L,
          (((interDim k F H' a m : ℤ) - (interDim k F H' a (m + 1) : ℤ)) -
           ((interDim k F H' (a + 1) m : ℤ) - (interDim k F H' (a + 1) (m + 1) : ℤ))) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [flagMult_coe_int k hF hH a m]
      unfold flagMultInt
      ring
    rw [hcongr, sum_Ico_sub_int (fun a ↦ (interDim k F H' a m : ℤ) -
        (interDim k F H' a (m + 1) : ℤ)) haL,
      interDim_eq_zero_of_le_left k hF hFL le_rfl m,
      interDim_eq_zero_of_le_left k hF hFL le_rfl (m + 1)]
    ring
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty,
      interDim_eq_zero_of_le_left k hF hFL (by omega) m,
      interDim_eq_zero_of_le_left k hF hFL (by omega) (m + 1)]
    rfl

/-- **Column Telescoping Sum:**
`∑ a < L, flagMult a m = finrank_k (H'_m) - finrank_k (H'_{m+1})`. -/
theorem sum_range_col_flagMult {F H' : ℕ → Submodule k V}
    (hF : Antitone F) (hH : Antitone H') (hF0 : F 0 = ⊤) {L : ℕ} (hFL : F L = ⊥) (m : ℕ) :
    ∑ a ∈ Finset.range L, flagMult k F H' a m =
      Module.finrank k ↥(H' m) - Module.finrank k ↥(H' (m + 1)) := by
  have hrange : Finset.range L = Finset.Ico 0 L := by ext x; simp
  rw [hrange, sum_Ico_col_flagMult k hF hH hFL 0 m]
  unfold interDim
  rw [hF0, top_inf_eq, top_inf_eq]

/-- **2D Tail Telescoping Sum:** For every `(a₀, m₀ : ℕ)`,
`∑ a ∈ Ico a₀ L, ∑ m ∈ Ico m₀ L, flagMult a m = interDim a₀ m₀`. -/
theorem sum_Ico_sum_Ico_flagMult_eq_interDim {F H' : ℕ → Submodule k V}
    (hF : Antitone F) (hH : Antitone H') {L : ℕ} (hFL : F L = ⊥) (hHL : H' L = ⊥)
    (a₀ m₀ : ℕ) :
    ∑ a ∈ Finset.Ico a₀ L, ∑ m ∈ Finset.Ico m₀ L, flagMult k F H' a m =
      interDim k F H' a₀ m₀ := by
  have hrow : ∑ a ∈ Finset.Ico a₀ L, ∑ m ∈ Finset.Ico m₀ L, flagMult k F H' a m =
      ∑ a ∈ Finset.Ico a₀ L, (interDim k F H' a m₀ - interDim k F H' (a + 1) m₀) :=
    Finset.sum_congr rfl fun a _ ↦ sum_Ico_row_flagMult k hF hH hHL a m₀
  rw [hrow]
  by_cases haL : a₀ ≤ L
  · apply Nat.cast_injective (R := ℤ)
    rw [Nat.cast_sum]
    have hcongr : ∑ a ∈ Finset.Ico a₀ L,
          ((interDim k F H' a m₀ - interDim k F H' (a + 1) m₀ : ℕ) : ℤ) =
        ∑ a ∈ Finset.Ico a₀ L,
          ((interDim k F H' a m₀ : ℤ) - (interDim k F H' (a + 1) m₀ : ℤ)) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      exact Nat.cast_sub (Submodule.finrank_mono (inf_le_inf_right (H' m₀) (hF (Nat.le_succ a))))
    rw [hcongr, sum_Ico_sub_int (fun a ↦ (interDim k F H' a m₀ : ℤ)) haL,
      interDim_eq_zero_of_le_left k hF hFL le_rfl m₀]
    ring
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty,
      interDim_eq_zero_of_le_left k hF hFL (by omega) m₀]

/-- **Total Multiplicity Sum (`Jet-extensions` Theorem 6.3, line 1683):**
`∑ a < L, ∑ m < L, flagMult a m = finrank_k V`. -/
theorem sum_range_sum_range_flagMult_eq_finrank {F H' : ℕ → Submodule k V}
    (hF : Antitone F) (hH : Antitone H') (hF0 : F 0 = ⊤) (hH0 : H' 0 = ⊤)
    {L : ℕ} (hFL : F L = ⊥) (hHL : H' L = ⊥) :
    ∑ a ∈ Finset.range L, ∑ m ∈ Finset.range L, flagMult k F H' a m = Module.finrank k V := by
  have hrange : Finset.range L = Finset.Ico 0 L := by ext x; simp
  rw [hrange, sum_Ico_sum_Ico_flagMult_eq_interDim k hF hH hFL hHL 0 0]
  unfold interDim
  rw [hF0, hH0, top_inf_eq, finrank_top]

/-- Summation by parts for weighted first differences:
`∑ a < L, a * (d_a - d_{a+1}) = (∑ r ∈ Ico 1 L, d_r) - (L - 1) * d_L` in `ℤ`. -/
lemma weighted_telescoping_sum_int (d : ℕ → ℤ) :
    ∀ L : ℕ, ∑ a ∈ Finset.range L, (a : ℤ) * (d a - d (a + 1)) =
      (∑ r ∈ Finset.Ico 1 L, d r) - ((L - 1 : ℕ) : ℤ) * d L
  | 0 => by simp
  | 1 => by simp
  | L + 2 => by
    rw [Finset.sum_range_succ, weighted_telescoping_sum_int d (L + 1),
      Finset.sum_Ico_succ_top (by omega : 1 ≤ L + 1)]
    have h1 : ((L + 1 - 1 : ℕ) : ℤ) = (L : ℤ) := by omega
    have h2 : ((L + 2 - 1 : ℕ) : ℤ) = (L : ℤ) + 1 := by omega
    rw [h1, h2]
    push_cast
    ring

/-- **Exact Two-Flag Defect Sum (`Jet-extensions` Theorem 6.3, line 1675):**
`∑ a < L, ∑ m < L, (a - m) * flagMult a m = ∑ r ∈ Ico 1 L, (finrank_k F_r - finrank_k H'_r)`. -/
theorem two_flag_defect_sum_eq {F H' : ℕ → Submodule k V}
    (hF : Antitone F) (hH : Antitone H') (hF0 : F 0 = ⊤) (hH0 : H' 0 = ⊤)
    {L : ℕ} (hFL : F L = ⊥) (hHL : H' L = ⊥) (hHF : ∀ r, H' r ≤ F r) :
    ∑ a ∈ Finset.range L, ∑ m ∈ Finset.range L, (a - m) * flagMult k F H' a m =
      ∑ r ∈ Finset.Ico 1 L, (Module.finrank k ↥(F r) - Module.finrank k ↥(H' r)) := by
  apply Nat.cast_injective (R := ℤ)
  simp only [Nat.cast_sum, Nat.cast_mul]
  have hcell : ∀ a m : ℕ, ((a - m : ℕ) : ℤ) * (flagMult k F H' a m : ℤ) =
      ((a : ℤ) - (m : ℤ)) * (flagMult k F H' a m : ℤ) := by
    intro a m
    by_cases hma : m ≤ a
    · rw [Nat.cast_sub hma]
    · rw [flagMult_eq_zero_of_lt k hF hHF (by omega : a < m)]
      simp
  have hsplit : ∑ a ∈ Finset.range L, ∑ m ∈ Finset.range L,
        ((a - m : ℕ) : ℤ) * (flagMult k F H' a m : ℤ) =
      (∑ a ∈ Finset.range L, (a : ℤ) * (∑ m ∈ Finset.range L, (flagMult k F H' a m : ℤ))) -
      (∑ m ∈ Finset.range L, (m : ℤ) * (∑ a ∈ Finset.range L, (flagMult k F H' a m : ℤ))) := by
    calc ∑ a ∈ Finset.range L, ∑ m ∈ Finset.range L,
            ((a - m : ℕ) : ℤ) * (flagMult k F H' a m : ℤ)
        = ∑ a ∈ Finset.range L, ∑ m ∈ Finset.range L,
            ((a : ℤ) * (flagMult k F H' a m : ℤ) - (m : ℤ) * (flagMult k F H' a m : ℤ)) := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
          rw [hcell a m]
          ring
      _ = (∑ a ∈ Finset.range L, ∑ m ∈ Finset.range L, (a : ℤ) * (flagMult k F H' a m : ℤ)) -
          (∑ a ∈ Finset.range L, ∑ m ∈ Finset.range L, (m : ℤ) * (flagMult k F H' a m : ℤ)) := by
          simp only [Finset.sum_sub_distrib]
      _ = (∑ a ∈ Finset.range L, (a : ℤ) * (∑ m ∈ Finset.range L, (flagMult k F H' a m : ℤ))) -
          (∑ m ∈ Finset.range L, (m : ℤ) * (∑ a ∈ Finset.range L, (flagMult k F H' a m : ℤ))) := by
          congr 1
          · refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [← Finset.mul_sum]
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [← Finset.mul_sum]
  rw [hsplit]
  have hFsum : ∑ a ∈ Finset.range L,
        (a : ℤ) * (∑ m ∈ Finset.range L, (flagMult k F H' a m : ℤ)) =
      ∑ r ∈ Finset.Ico 1 L, (Module.finrank k ↥(F r) : ℤ) := by
    have h1 : ∑ a ∈ Finset.range L,
          (a : ℤ) * (∑ m ∈ Finset.range L, (flagMult k F H' a m : ℤ)) =
        ∑ a ∈ Finset.range L,
          (a : ℤ) * ((Module.finrank k ↥(F a) : ℤ) - (Module.finrank k ↥(F (a + 1)) : ℤ)) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Nat.cast_sum, sum_range_row_flagMult k hF hH hH0 hHL a,
        Nat.cast_sub (Submodule.finrank_mono (hF (Nat.le_succ a)))]
    rw [h1, weighted_telescoping_sum_int (fun r ↦ (Module.finrank k ↥(F r) : ℤ)) L, hFL,
      finrank_bot]
    simp
  have hHsum : ∑ m ∈ Finset.range L,
        (m : ℤ) * (∑ a ∈ Finset.range L, (flagMult k F H' a m : ℤ)) =
      ∑ r ∈ Finset.Ico 1 L, (Module.finrank k ↥(H' r) : ℤ) := by
    have h1 : ∑ m ∈ Finset.range L,
          (m : ℤ) * (∑ a ∈ Finset.range L, (flagMult k F H' a m : ℤ)) =
        ∑ m ∈ Finset.range L,
          (m : ℤ) * ((Module.finrank k ↥(H' m) : ℤ) - (Module.finrank k ↥(H' (m + 1)) : ℤ)) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← Nat.cast_sum, sum_range_col_flagMult k hF hH hF0 hFL m,
        Nat.cast_sub (Submodule.finrank_mono (hH (Nat.le_succ m)))]
    rw [h1, weighted_telescoping_sum_int (fun r ↦ (Module.finrank k ↥(H' r) : ℤ)) L, hHL,
      finrank_bot]
    simp
  rw [hFsum, hHsum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Nat.cast_sub (Submodule.finrank_mono (hHF r))]

/-- Existence of a direct-sum complement `C ≤ S` to `N ≤ S` inside `V` with `N ⊔ C = S`,
`N ⊓ C = ⊥`, and `finrank_k C = finrank_k S - finrank_k N`. -/
lemma exists_relative_compl_subspace {N S : Submodule k V} (hNS : N ≤ S) :
    ∃ C : Submodule k V, C ≤ S ∧ N ⊔ C = S ∧ N ⊓ C = ⊥ ∧
      Module.finrank k ↥C = Module.finrank k ↥S - Module.finrank k ↥N := by
  obtain ⟨C', hC'⟩ := Submodule.exists_isCompl (N.comap S.subtype)
  refine ⟨C'.map S.subtype, Submodule.map_subtype_le S C', ?_, ?_, ?_⟩
  · apply le_antisymm (sup_le hNS (Submodule.map_subtype_le S C'))
    intro x hxS
    have htop : (⟨x, hxS⟩ : ↥S) ∈ (N.comap S.subtype) ⊔ C' := by
      rw [hC'.sup_eq_top]
      trivial
    rcases Submodule.mem_sup.mp htop with ⟨y, hyN, z, hzC, hyz⟩
    have hx_eq : x = (y : V) + (z : V) := by
      simpa using congr_arg Subtype.val hyz.symm
    rw [hx_eq]
    exact Submodule.add_mem_sup hyN (Submodule.mem_map_of_mem hzC)
  · rw [eq_bot_iff]
    intro x hx
    rcases hx with ⟨hxN, hxC⟩
    rcases Submodule.mem_map.mp hxC with ⟨z, hzC', rfl⟩
    have hz_inf : z ∈ (N.comap S.subtype) ⊓ C' := ⟨hxN, hzC'⟩
    rw [hC'.inf_eq_bot, Submodule.mem_bot] at hz_inf
    simp [hz_inf]
  · have hmod := Submodule.finrank_sup_add_finrank_inf_eq N (C'.map S.subtype)
    have hsup : N ⊔ C'.map S.subtype = S := by
      apply le_antisymm (sup_le hNS (Submodule.map_subtype_le S C'))
      intro x hxS
      have htop : (⟨x, hxS⟩ : ↥S) ∈ (N.comap S.subtype) ⊔ C' := by
        rw [hC'.sup_eq_top]
        trivial
      rcases Submodule.mem_sup.mp htop with ⟨y, hyN, z, hzC, hyz⟩
      have hx_eq : x = (y : V) + (z : V) := by
        simpa using congr_arg Subtype.val hyz.symm
      rw [hx_eq]
      exact Submodule.add_mem_sup hyN (Submodule.mem_map_of_mem hzC)
    have hinf : N ⊓ C'.map S.subtype = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      rcases hx with ⟨hxN, hxC⟩
      rcases Submodule.mem_map.mp hxC with ⟨z, hzC', rfl⟩
      have hz_inf : z ∈ (N.comap S.subtype) ⊓ C' := ⟨hxN, hzC'⟩
      rw [hC'.inf_eq_bot, Submodule.mem_bot] at hz_inf
      simp [hz_inf]
    rw [hsup, hinf, finrank_bot] at hmod
    omega

omit [FiniteDimensional k V] in
/-- Descending two-flag supremum lemma: if `C a m ≤ F a ⊓ H' m` satisfies
`nextInterSup F H' a m ⊔ C a m = F a ⊓ H' m` for all `a, m < L`, then
`⨆ a ∈ Ico a₀ L, ⨆ m ∈ Ico m₀ L, C a m = F a₀ ⊓ H' m₀` for every `(a₀, m₀ : ℕ)`. -/
lemma biSup_cell_eq_inter {F H' : ℕ → Submodule k V}
    (hF : Antitone F) (hH : Antitone H') {L : ℕ} (hFL : F L = ⊥) (hHL : H' L = ⊥)
    (C : ℕ → ℕ → Submodule k V)
    (hC_le : ∀ a m, C a m ≤ F a ⊓ H' m)
    (hC_sup : ∀ a < L, ∀ m < L, nextInterSup F H' a m ⊔ C a m = F a ⊓ H' m) :
    ∀ s a₀ m₀ : ℕ, (L - a₀) + (L - m₀) ≤ s →
      (⨆ a ∈ Finset.Ico a₀ L, ⨆ m ∈ Finset.Ico m₀ L, C a m) = F a₀ ⊓ H' m₀
  | 0, a₀, m₀, hs => by
    have haL : L ≤ a₀ := by omega
    have hmL : L ≤ m₀ := by omega
    rw [Finset.Ico_eq_empty (by omega : ¬ a₀ < L)]
    simp only [Finset.notMem_empty, iSup_false, iSup_bot]
    exact (eq_bot_iff.mpr (inf_le_left.trans ((hF haL).trans hFL.le))).symm
  | s + 1, a₀, m₀, hs => by
    by_cases haL : L ≤ a₀
    · rw [Finset.Ico_eq_empty (by omega : ¬ a₀ < L)]
      simp only [Finset.notMem_empty, iSup_false, iSup_bot]
      exact (eq_bot_iff.mpr (inf_le_left.trans ((hF haL).trans hFL.le))).symm
    · by_cases hmL : L ≤ m₀
      · have hemp : Finset.Ico m₀ L = ∅ := Finset.Ico_eq_empty (by omega)
        simp only [hemp, Finset.notMem_empty, iSup_false, iSup_bot]
        exact (eq_bot_iff.mpr (inf_le_right.trans ((hH hmL).trans hHL.le))).symm
      · have ha_lt : a₀ < L := by omega
        have hm_lt : m₀ < L := by omega
        apply le_antisymm
        · refine iSup₂_le fun a ha ↦ iSup₂_le fun m hm ↦ ?_
          have ha0 : a₀ ≤ a := (Finset.mem_Ico.mp ha).1
          have hm0 : m₀ ≤ m := (Finset.mem_Ico.mp hm).1
          exact (hC_le a m).trans (inf_le_inf (hF ha0) (hH hm0))
        · have ih1 := biSup_cell_eq_inter hF hH hFL hHL C hC_le hC_sup s (a₀ + 1) m₀ (by omega)
          have ih2 := biSup_cell_eq_inter hF hH hFL hHL C hC_le hC_sup s a₀ (m₀ + 1) (by omega)
          have hsub1 : F (a₀ + 1) ⊓ H' m₀ ≤
              ⨆ a ∈ Finset.Ico a₀ L, ⨆ m ∈ Finset.Ico m₀ L, C a m := by
            rw [← ih1]
            refine iSup₂_le fun a ha ↦ iSup₂_le fun m hm ↦ ?_
            rcases Finset.mem_Ico.mp ha with ⟨ha1, ha2⟩
            have ha' : a ∈ Finset.Ico a₀ L := Finset.mem_Ico.mpr ⟨by omega, ha2⟩
            exact le_iSup₂_of_le a ha' (le_iSup₂_of_le m hm le_rfl)
          have hsub2 : F a₀ ⊓ H' (m₀ + 1) ≤
              ⨆ a ∈ Finset.Ico a₀ L, ⨆ m ∈ Finset.Ico m₀ L, C a m := by
            rw [← ih2]
            refine iSup₂_le fun a ha ↦ iSup₂_le fun m hm ↦ ?_
            rcases Finset.mem_Ico.mp hm with ⟨hm1, hm2⟩
            have hm' : m ∈ Finset.Ico m₀ L := Finset.mem_Ico.mpr ⟨by omega, hm2⟩
            exact le_iSup₂_of_le a ha (le_iSup₂_of_le m hm' le_rfl)
          have hsubC : C a₀ m₀ ≤ ⨆ a ∈ Finset.Ico a₀ L, ⨆ m ∈ Finset.Ico m₀ L, C a m := by
            have ha0 : a₀ ∈ Finset.Ico a₀ L := Finset.mem_Ico.mpr ⟨le_rfl, ha_lt⟩
            have hm0 : m₀ ∈ Finset.Ico m₀ L := Finset.mem_Ico.mpr ⟨le_rfl, hm_lt⟩
            exact le_iSup₂_of_le a₀ ha0 (le_iSup₂_of_le m₀ hm0 le_rfl)
          rw [← hC_sup a₀ ha_lt m₀ hm_lt]
          exact sup_le (sup_le hsub1 hsub2) hsubC

/-- Data of a `k`-basis of `V` simultaneously adapted to two bounded decreasing filtrations
`F, H' : ℕ → Submodule k V` (`Jet-extensions` Theorem 6.3, lines 1679–1688). -/
structure TwoFlagSimultaneousBasis (F H' : ℕ → Submodule k V) where
  /-- Simultaneous `k`-basis of `V` indexed by `Fin (Module.finrank k V)`. -/
  basis : Module.Basis (Fin (Module.finrank k V)) k V
  /-- Exact `F`-filtration order `a_i` of `basis i`. -/
  aOrd : Fin (Module.finrank k V) → ℕ
  /-- Exact `H'`-filtration weight `m_i` of `basis i`. -/
  mOrd : Fin (Module.finrank k V) → ℕ
  /-- Every weight satisfies `m_i ≤ a_i`. -/
  weight_le_order : ∀ i, mOrd i ≤ aOrd i
  /-- Every basis vector lies in `F_{a_i} ⊓ H'_{m_i}`. -/
  mem_inter : ∀ i, basis i ∈ F (aOrd i) ⊓ H' (mOrd i)
  /-- `a_i` is the exact `F`-order (`basis i ∉ F_{a_i + 1}`). -/
  not_mem_next_F : ∀ i, basis i ∉ F (aOrd i + 1)
  /-- `m_i` is the exact `H'`-weight (`basis i ∉ H'_{m_i + 1}`). -/
  not_mem_next_H : ∀ i, basis i ∉ H' (mOrd i + 1)
  /-- Cell multiplicity `# {i | a_i = a ∧ m_i = m} = flagMult k F H' a m` for all `a, m : ℕ`. -/
  card_eq_flagMult :
    ∀ a m : ℕ, (Finset.univ.filter fun i ↦ aOrd i = a ∧ mOrd i = m).card = flagMult k F H' a m
  /-- Every intersection `F_a ⊓ H'_m` is spanned by `{basis i | a ≤ a_i ∧ m ≤ m_i}`. -/
  span_inter :
    ∀ a m : ℕ,
      Submodule.span k ((fun i ↦ basis i) '' {i | a ≤ aOrd i ∧ m ≤ mOrd i}) = F a ⊓ H' m

/-- **Existence of a Simultaneous Two-Flag Basis (`Jet-extensions` Theorem 6.3, lines 1679–1688):**
Every pair of bounded antitone filtrations `F, H' : ℕ → Submodule k V` with `F 0 = ⊤`, `H' 0 = ⊤`,
`F L = ⊥`, `H' L = ⊥`, and `∀ r, H' r ≤ F r` admits a `TwoFlagSimultaneousBasis`. -/
theorem exists_twoFlag_simultaneous_basis {F H' : ℕ → Submodule k V}
    (hF : Antitone F) (hH : Antitone H') (hF0 : F 0 = ⊤) (hH0 : H' 0 = ⊤)
    {L : ℕ} (hFL : F L = ⊥) (hHL : H' L = ⊥) (hHF : ∀ r, H' r ≤ F r) :
    Nonempty (TwoFlagSimultaneousBasis k F H') := by
  classical
  have hcell_exists : ∀ a m : ℕ,
      ∃ C : Submodule k V, C ≤ F a ⊓ H' m ∧ nextInterSup F H' a m ⊔ C = F a ⊓ H' m ∧
        nextInterSup F H' a m ⊓ C = ⊥ ∧ Module.finrank k ↥C = flagMult k F H' a m := by
    intro a m
    obtain ⟨C, hCle, hCsup, hCinf, hCdim⟩ :=
      exists_relative_compl_subspace k (nextInterSup_le_inter hF hH a m)
    rw [← flagMult_eq_finrank_sub_sup k hF hH a m] at hCdim
    exact ⟨C, hCle, hCsup, hCinf, hCdim⟩
  choose C hC_le hC_sup hC_inf hC_dim using hcell_exists
  let cellBasis : ∀ a m : ℕ, Module.Basis (Fin (flagMult k F H' a m)) k ↥(C a m) := fun a m ↦
    (Module.Basis.ofVectorSpace k ↥(C a m)).reindex
      ((Fintype.equivFin _).trans (finCongr (by
        rw [← Module.finrank_eq_card_basis (Module.Basis.ofVectorSpace k ↥(C a m)), hC_dim a m])))
  let Idx := Σ p : Fin L × Fin L, Fin (flagMult k F H' p.1.1 p.2.1)
  have hcard_Idx : Fintype.card Idx = Module.finrank k V := by
    simp only [Idx, Fintype.card_sigma, Fintype.card_fin]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ x : Fin L,
        (∑ y : Fin L, flagMult k F H' x.1 y.1) =
          ∑ m ∈ Finset.range L, flagMult k F H' x.1 m :=
      fun x ↦ Fin.sum_univ_eq_sum_range (fun m ↦ flagMult k F H' x.1 m) L
    simp_rw [hinner]
    rw [Fin.sum_univ_eq_sum_range (fun a ↦ ∑ m ∈ Finset.range L, flagMult k F H' a m) L]
    exact sum_range_sum_range_flagMult_eq_finrank k hF hH hF0 hH0 hFL hHL
  let eIdx : Fin (Module.finrank k V) ≃ Idx :=
    (Fintype.equivFinOfCardEq hcard_Idx).symm
  let rawVec : Idx → V := fun x ↦ (cellBasis x.1.1.1 x.1.2.1 x.2 : V)
  let vec : Fin (Module.finrank k V) → V := fun i ↦ rawVec (eIdx i)
  let aOrd : Fin (Module.finrank k V) → ℕ := fun i ↦ (eIdx i).1.1.1
  let mOrd : Fin (Module.finrank k V) → ℕ := fun i ↦ (eIdx i).1.2.1
  have hspan_cell : ∀ a m : ℕ,
      Submodule.span k (Set.range fun t : Fin (flagMult k F H' a m) ↦ (cellBasis a m t : V)) =
        C a m := by
    intro a m
    have hmap : Submodule.span k
          (Set.range fun t : Fin (flagMult k F H' a m) ↦ (cellBasis a m t : V)) =
        (Submodule.span k (Set.range (cellBasis a m))).map (C a m).subtype := by
      rw [Submodule.map_span]
      congr 1
      ext v
      simp
    rw [hmap, (cellBasis a m).span_eq, Submodule.map_top, Submodule.range_subtype]
  have hspan_inter : ∀ a₀ m₀ : ℕ,
      Submodule.span k (vec '' {i | a₀ ≤ aOrd i ∧ m₀ ≤ mOrd i}) = F a₀ ⊓ H' m₀ := by
    intro a₀ m₀
    rw [← biSup_cell_eq_inter k hF hH hFL hHL C hC_le (fun a _ m _ ↦ hC_sup a m)
      ((L - a₀) + (L - m₀)) a₀ m₀ le_rfl]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, ⟨ha0, hm0⟩, rfl⟩
      have ha_mem : aOrd i ∈ Finset.Ico a₀ L :=
        Finset.mem_Ico.mpr ⟨ha0, (eIdx i).1.1.2⟩
      have hm_mem : mOrd i ∈ Finset.Ico m₀ L :=
        Finset.mem_Ico.mpr ⟨hm0, (eIdx i).1.2.2⟩
      have hmemC : vec i ∈ C (aOrd i) (mOrd i) := (cellBasis (aOrd i) (mOrd i) (eIdx i).2).2
      have hsub : C (aOrd i) (mOrd i) ≤
          ⨆ a ∈ Finset.Ico a₀ L, ⨆ m ∈ Finset.Ico m₀ L, C a m :=
        le_iSup₂_of_le (aOrd i) ha_mem (le_iSup₂_of_le (mOrd i) hm_mem le_rfl)
      exact hsub hmemC
    · refine iSup₂_le fun a ha ↦ iSup₂_le fun m hm ↦ ?_
      rw [← hspan_cell a m, Submodule.span_le]
      rintro _ ⟨t, rfl⟩
      rcases Finset.mem_Ico.mp ha with ⟨ha0, haL⟩
      rcases Finset.mem_Ico.mp hm with ⟨hm0, hmL⟩
      let idx : Idx := ⟨(⟨a, haL⟩, ⟨m, hmL⟩), t⟩
      let i : Fin (Module.finrank k V) := eIdx.symm idx
      have hi_eq : eIdx i = idx := eIdx.apply_symm_apply idx
      refine Submodule.subset_span ⟨i, ?_, ?_⟩
      · change a₀ ≤ (eIdx i).1.1.1 ∧ m₀ ≤ (eIdx i).1.2.1
        rw [hi_eq]
        exact ⟨ha0, hm0⟩
      · change rawVec (eIdx i) = (cellBasis a m t : V)
        rw [hi_eq]
  have htop_span : ⊤ ≤ Submodule.span k (Set.range vec) := by
    have h00 := hspan_inter 0 0
    have hset : vec '' {i | 0 ≤ aOrd i ∧ 0 ≤ mOrd i} = Set.range vec := by
      ext v
      simp
    rw [hset, hF0, hH0, top_inf_eq] at h00
    exact h00.ge
  let B : Module.Basis (Fin (Module.finrank k V)) k V :=
    basisOfTopLeSpanOfCardEqFinrank vec htop_span (Fintype.card_fin _)
  have hB_coe : (B : Fin (Module.finrank k V) → V) = vec :=
    coe_basisOfTopLeSpanOfCardEqFinrank vec htop_span (Fintype.card_fin _)
  refine ⟨{
    basis := B
    aOrd := aOrd
    mOrd := mOrd
    weight_le_order := fun i ↦ by
      by_contra hlt
      have hpos : 0 < flagMult k F H' (aOrd i) (mOrd i) :=
        Nat.pos_of_ne_zero (Fin.pos (eIdx i).2).ne'
      have hzero := flagMult_eq_zero_of_lt k hF hHF (by omega : aOrd i < mOrd i)
      omega
    mem_inter := fun i ↦ by
      rw [hB_coe]
      exact hC_le (aOrd i) (mOrd i) (cellBasis (aOrd i) (mOrd i) (eIdx i).2).2
    not_mem_next_F := fun i hmem ↦ by
      have hne : B i ≠ 0 := B.ne_zero i
      rw [hB_coe] at hmem hne
      have hmemC : vec i ∈ C (aOrd i) (mOrd i) := (cellBasis (aOrd i) (mOrd i) (eIdx i).2).2
      have hmemH : vec i ∈ H' (mOrd i) := (hC_le (aOrd i) (mOrd i) hmemC).2
      have hmemN : vec i ∈ nextInterSup F H' (aOrd i) (mOrd i) :=
        Submodule.mem_sup_left ⟨hmem, hmemH⟩
      have hbot : vec i ∈ nextInterSup F H' (aOrd i) (mOrd i) ⊓ C (aOrd i) (mOrd i) :=
        ⟨hmemN, hmemC⟩
      rw [hC_inf (aOrd i) (mOrd i), Submodule.mem_bot] at hbot
      exact hne hbot
    not_mem_next_H := fun i hmem ↦ by
      have hne : B i ≠ 0 := B.ne_zero i
      rw [hB_coe] at hmem hne
      have hmemC : vec i ∈ C (aOrd i) (mOrd i) := (cellBasis (aOrd i) (mOrd i) (eIdx i).2).2
      have hmemF : vec i ∈ F (aOrd i) := (hC_le (aOrd i) (mOrd i) hmemC).1
      have hmemN : vec i ∈ nextInterSup F H' (aOrd i) (mOrd i) :=
        Submodule.mem_sup_right ⟨hmemF, hmem⟩
      have hbot : vec i ∈ nextInterSup F H' (aOrd i) (mOrd i) ⊓ C (aOrd i) (mOrd i) :=
        ⟨hmemN, hmemC⟩
      rw [hC_inf (aOrd i) (mOrd i), Submodule.mem_bot] at hbot
      exact hne hbot
    card_eq_flagMult := fun a m ↦ by
      by_cases haL : a < L
      · by_cases hmL : m < L
        · rw [← Fintype.card_fin (flagMult k F H' a m), ← Finset.card_univ]
          refine Finset.card_bij
            (fun i hi ↦ Fin.cast (by
              rcases (Finset.mem_filter.mp hi).2 with ⟨ha, hm⟩
              dsimp [aOrd, mOrd] at ha hm
              rw [ha, hm]) (eIdx i).2)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun i₁ hi₁ i₂ hi₂ heq ↦ ?_)
            (fun t _ ↦ ?_)
          · rcases (Finset.mem_filter.mp hi₁).2 with ⟨ha₁, hm₁⟩
            rcases (Finset.mem_filter.mp hi₂).2 with ⟨ha₂, hm₂⟩
            apply eIdx.injective
            set x₁ : Idx := eIdx i₁ with h1
            set x₂ : Idx := eIdx i₂ with h2
            rcases x₁ with ⟨⟨a₁, m₁⟩, t₁⟩
            rcases x₂ with ⟨⟨a₂, m₂⟩, t₂⟩
            have ha₁' : a₁.1 = a := by simpa [aOrd, ← h1] using ha₁
            have hm₁' : m₁.1 = m := by simpa [mOrd, ← h1] using hm₁
            have ha₂' : a₂.1 = a := by simpa [aOrd, ← h2] using ha₂
            have hm₂' : m₂.1 = m := by simpa [mOrd, ← h2] using hm₂
            have ha_eq : a₁ = a₂ := Fin.ext (ha₁'.trans ha₂'.symm)
            have hm_eq : m₁ = m₂ := Fin.ext (hm₁'.trans hm₂'.symm)
            subst ha_eq hm_eq
            have ht_val : t₁.1 = t₂.1 := by
              have hval := congr_arg Fin.val heq
              simp only [Fin.val_cast] at hval
              rw [← h1, ← h2] at hval
              exact hval
            exact Sigma.ext rfl (heq_of_eq (Fin.ext ht_val))
          · let idx : Idx := ⟨(⟨a, haL⟩, ⟨m, hmL⟩), t⟩
            refine ⟨eIdx.symm idx, ?_, ?_⟩
            · simp [aOrd, mOrd, idx]
            · ext
              rw [Fin.val_cast, eIdx.apply_symm_apply]
        · have hemp : (Finset.univ.filter fun i ↦ aOrd i = a ∧ mOrd i = m) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro i _ h
            have hlt : mOrd i < L := (eIdx i).1.2.2
            omega
          rw [hemp, Finset.card_empty, flagMult_eq_zero_of_le_right k hH hHL a (by omega)]
      · have hemp : (Finset.univ.filter fun i ↦ aOrd i = a ∧ mOrd i = m) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro i _ h
          have hlt : aOrd i < L := (eIdx i).1.1.2
          omega
        rw [hemp, Finset.card_empty, flagMult_eq_zero_of_le_left k hF hFL (by omega) m]
    span_inter := fun a m ↦ by
      simpa [hB_coe] using hspan_inter a m
  }⟩

/-- **Simultaneous Basis Exponent Sum Equals Two-Flag Defect:**
For any `SB : TwoFlagSimultaneousBasis k F H'`, the sum of individual exponents `a_i - m_i`
equals `∑ r ∈ Ico 1 L, (finrank_k F_r - finrank_k H'_r)`. -/
theorem TwoFlagSimultaneousBasis.sum_exponents_eq_defect {F H' : ℕ → Submodule k V}
    (SB : TwoFlagSimultaneousBasis k F H')
    (hF : Antitone F) (hH : Antitone H') (hF0 : F 0 = ⊤) (hH0 : H' 0 = ⊤)
    {L : ℕ} (hFL : F L = ⊥) (hHL : H' L = ⊥) (hHF : ∀ r, H' r ≤ F r) :
    ∑ i : Fin (Module.finrank k V), (SB.aOrd i - SB.mOrd i) =
      ∑ r ∈ Finset.Ico 1 L, (Module.finrank k ↥(F r) - Module.finrank k ↥(H' r)) := by
  classical
  have ha_lt : ∀ i, SB.aOrd i < L := by
    intro i
    by_contra hge
    have hmem : SB.basis i ∈ F (SB.aOrd i) := (SB.mem_inter i).1
    have hbot : F (SB.aOrd i) = ⊥ := eq_bot_iff.mpr ((hF (by omega)).trans hFL.le)
    rw [hbot, Submodule.mem_bot] at hmem
    exact SB.basis.ne_zero i hmem
  have hm_lt : ∀ i, SB.mOrd i < L := by
    intro i
    have hle := SB.weight_le_order i
    have hlt := ha_lt i
    omega
  rw [← two_flag_defect_sum_eq k hF hH hF0 hH0 hFL hHL hHF]
  have hfiber := Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ)
    (g := fun i : Fin (Module.finrank k V) ↦ (SB.aOrd i, SB.mOrd i))
    (t := Finset.range L ×ˢ Finset.range L)
    (fun i _ ↦ Finset.mem_product.mpr ⟨Finset.mem_range.mpr (ha_lt i),
      Finset.mem_range.mpr (hm_lt i)⟩)
    (fun i ↦ SB.aOrd i - SB.mOrd i)
  rw [← hfiber, Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  have hfilt : (Finset.univ.filter fun i ↦ (SB.aOrd i, SB.mOrd i) = (a, m)) =
      Finset.univ.filter fun i ↦ SB.aOrd i = a ∧ SB.mOrd i = m := by
    ext i
    simp [Prod.ext_iff]
  rw [hfilt]
  calc ∑ i ∈ Finset.univ.filter (fun i ↦ SB.aOrd i = a ∧ SB.mOrd i = m), (SB.aOrd i - SB.mOrd i)
      = ∑ _i ∈ Finset.univ.filter (fun i ↦ SB.aOrd i = a ∧ SB.mOrd i = m), (a - m) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rcases (Finset.mem_filter.mp hi).2 with ⟨rfl, rfl⟩
        rfl
    _ = (a - m) * flagMult k F H' a m := by
        rw [Finset.sum_const, SB.card_eq_flagMult a m, smul_eq_mul, mul_comm]

end TwoFlagAlgebra

section LocalLogarithmicJetMatrix

/-- The logarithmic derivation `X * ∂_X` on `R[X]` as an `R`-linear endomorphism
(`Jet-extensions` §6.2, line 1665). -/
noncomputable def logDerivPoly (R : Type*) [CommRing R] : R[X] →ₗ[R] R[X] where
  toFun p := Polynomial.X * Polynomial.derivative p
  map_add' p q := by simp [Polynomial.derivative_add, mul_add]
  map_smul' c p := by simp

@[simp]
lemma logDerivPoly_apply {R : Type*} [CommRing R] (p : R[X]) :
    logDerivPoly R p = Polynomial.X * Polynomial.derivative p := rfl

/-- Leibniz product rule for the logarithmic derivation `X * ∂_X`. -/
theorem logDerivPoly_mul {R : Type*} [CommRing R] (p q : R[X]) :
    logDerivPoly R (p * q) = logDerivPoly R p * q + p * logDerivPoly R q := by
  simp only [logDerivPoly_apply, Polynomial.derivative_mul]
  ring

/-- Monomial eigenfunction identity `(X ∂_X)(X^a) = a • X^a`. -/
theorem logDerivPoly_X_pow {R : Type*} [CommRing R] (a : ℕ) :
    logDerivPoly R ((Polynomial.X : R[X]) ^ a) = (a : R) • (Polynomial.X : R[X]) ^ a := by
  cases a with
  | zero => simp
  | succ b =>
    simp only [logDerivPoly_apply, Polynomial.derivative_X_pow, Nat.add_sub_cancel,
      Polynomial.smul_eq_C_mul]
    rw [pow_succ']
    ring

/-- **Iterated Logarithmic Derivation on Monomials:**
`((X ∂_X)^[j]) (X^a) = (a^j : R) • X^a` for every `a, j : ℕ`. -/
theorem logDerivPoly_iterate_X_pow {R : Type*} [CommRing R] (a j : ℕ) :
    ((logDerivPoly R)^[j]) ((Polynomial.X : R[X]) ^ a) =
      ((a : R) ^ j) • (Polynomial.X : R[X]) ^ a := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, map_smul, logDerivPoly_X_pow, smul_smul, pow_succ]

/-- Iterated logarithmic derivation on `X^a * g` preserves `X^a`-divisibility with leading
quotient `(a^j : R) • g + X * h`. -/
lemma logDerivPoly_iterate_X_pow_mul_exists {R : Type*} [CommRing R] (a : ℕ) (g : R[X]) :
    ∀ j : ℕ, ∃ h : R[X],
      ((logDerivPoly R)^[j]) ((Polynomial.X : R[X]) ^ a * g) =
        (Polynomial.X : R[X]) ^ a * (((a : R) ^ j) • g + Polynomial.X * h)
  | 0 => ⟨0, by simp⟩
  | j + 1 => by
    obtain ⟨h, ih⟩ := logDerivPoly_iterate_X_pow_mul_exists a g j
    set u : R[X] := ((a : R) ^ j) • g + Polynomial.X * h
    refine ⟨(a : R) • h + Polynomial.derivative u, ?_⟩
    rw [Function.iterate_succ_apply', ih, logDerivPoly_mul, logDerivPoly_X_pow]
    simp only [u, logDerivPoly_apply, Polynomial.smul_eq_C_mul, pow_succ', Polynomial.C_mul]
    ring

/-- If `X^a ∣ f`, then `X^a` divides `((logDerivPoly R)^[j]) f` and dividing by `X^a` via `/ₘ`
evaluates at `X = 0` to `(f.coeff a) * (a : R)^j`. -/
theorem logDerivPoly_iterate_divByMonic_eval_zero {R : Type*} [CommRing R]
    {f : R[X]} {a : ℕ} (hdiv : (Polynomial.X : R[X]) ^ a ∣ f) (j : ℕ) :
    (Polynomial.X : R[X]) ^ a ∣ ((logDerivPoly R)^[j]) f ∧
      ((((logDerivPoly R)^[j]) f) /ₘ ((Polynomial.X : R[X]) ^ a)).eval 0 =
        f.coeff a * (a : R) ^ j := by
  rcases hdiv with ⟨g, rfl⟩
  obtain ⟨h, hh⟩ := logDerivPoly_iterate_X_pow_mul_exists a g j
  refine ⟨⟨((a : R) ^ j) • g + Polynomial.X * h, hh⟩, ?_⟩
  rw [hh, Polynomial.mul_divByMonic_cancel_left _ (Polynomial.monic_X_pow a)]
  have hcoeff : ((Polynomial.X : R[X]) ^ a * g).coeff a = g.eval 0 := by
    have hshift := Polynomial.coeff_X_pow_mul g a 0
    rw [zero_add] at hshift
    rw [hshift, Polynomial.coeff_zero_eq_eval_zero]
  rw [hcoeff]
  simp [Polynomial.smul_eq_C_mul, mul_comm]

/-- Boundary-weighted local logarithmic jet matrix
`J_b(j, i) = (((X ∂_X)^[j]) (f_i)) /ₘ X^{m_i}` over `R[X]` (`Jet-extensions` eq. (1665)). -/
noncomputable def logJetMatrix {R : Type*} [CommRing R] {n : ℕ}
    (f : Fin (n + 1) → R[X]) (m : Fin (n + 1) → ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R[X] :=
  Matrix.of fun j i ↦ (((logDerivPoly R)^[j.1]) (f i)) /ₘ ((Polynomial.X : R[X]) ^ (m i))

/-- Column-extracted (Smith-reduced) logarithmic jet matrix
`(((X ∂_X)^[j]) (f_i)) /ₘ X^{a_i}` obtained after extracting `X^{a_i - m_i}` from column `i`. -/
noncomputable def reducedLogJetMatrix {R : Type*} [CommRing R] {n : ℕ}
    (f : Fin (n + 1) → R[X]) (a : Fin (n + 1) → ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R[X] :=
  Matrix.of fun j i ↦ (((logDerivPoly R)^[j.1]) (f i)) /ₘ ((Polynomial.X : R[X]) ^ (a i))

/-- Exact entrywise relation `logJetMatrix f m j i = reducedLogJetMatrix f a j i * X^{a_i - m_i}`
and quotient equivalence `(logJetMatrix f m j i) /ₘ X^{a_i - m_i} = reducedLogJetMatrix f a j i`
whenever `X^{a_i} ∣ f_i` and `m_i ≤ a_i`. -/
theorem logJetMatrix_entry_eq_reduced_mul_X_pow {R : Type*} [CommRing R] {n : ℕ}
    (f : Fin (n + 1) → R[X]) (a m : Fin (n + 1) → ℕ)
    (hdiv : ∀ i, (Polynomial.X : R[X]) ^ (a i) ∣ f i)
    (hma : ∀ i, m i ≤ a i) (j i : Fin (n + 1)) :
    logJetMatrix f m j i =
      reducedLogJetMatrix f a j i * (Polynomial.X : R[X]) ^ (a i - m i) ∧
    (logJetMatrix f m j i) /ₘ ((Polynomial.X : R[X]) ^ (a i - m i)) =
      reducedLogJetMatrix f a j i := by
  rcases (logDerivPoly_iterate_divByMonic_eval_zero (hdiv i) j.1).1 with ⟨q, hq⟩
  have hpow : (Polynomial.X : R[X]) ^ (a i) =
      (Polynomial.X : R[X]) ^ (m i) * (Polynomial.X : R[X]) ^ (a i - m i) := by
    rw [← pow_add, Nat.add_sub_of_le (hma i)]
  have hred : reducedLogJetMatrix f a j i = q := by
    simp only [reducedLogJetMatrix, Matrix.of_apply, hq,
      Polynomial.mul_divByMonic_cancel_left _ (Polynomial.monic_X_pow (a i))]
  have hlog : logJetMatrix f m j i = (Polynomial.X : R[X]) ^ (a i - m i) * q := by
    simp only [logJetMatrix, Matrix.of_apply, hq, hpow, mul_assoc,
      Polynomial.mul_divByMonic_cancel_left _ (Polynomial.monic_X_pow (m i))]
  refine ⟨by rw [hlog, hred, mul_comm], ?_⟩
  rw [hlog, hred, Polynomial.mul_divByMonic_cancel_left _ (Polynomial.monic_X_pow (a i - m i))]

/-- **Matrix Column Factorization of `logJetMatrix` (`Jet-extensions` Theorem 6.3, line 1690):**
`logJetMatrix f m = reducedLogJetMatrix f a * diag(X^{a_i - m_i})`. -/
theorem logJetMatrix_eq_reduced_mul_diagonal {R : Type*} [CommRing R] {n : ℕ}
    (f : Fin (n + 1) → R[X]) (a m : Fin (n + 1) → ℕ)
    (hdiv : ∀ i, (Polynomial.X : R[X]) ^ (a i) ∣ f i) (hma : ∀ i, m i ≤ a i) :
    logJetMatrix f m =
      reducedLogJetMatrix f a *
        Matrix.diagonal (fun i ↦ (Polynomial.X : R[X]) ^ (a i - m i)) := by
  refine Matrix.ext fun j i ↦ ?_
  rw [Matrix.mul_diagonal]
  exact (logJetMatrix_entry_eq_reduced_mul_X_pow f a m hdiv hma j i).1

/-- Determinant factorization
`det(logJetMatrix f m) = det(reducedLogJetMatrix f a) * X^{∑_i (a_i - m_i)}`. -/
theorem logJetMatrix_det_eq_reduced_mul_X_pow {R : Type*} [CommRing R] {n : ℕ}
    (f : Fin (n + 1) → R[X]) (a m : Fin (n + 1) → ℕ)
    (hdiv : ∀ i, (Polynomial.X : R[X]) ^ (a i) ∣ f i) (hma : ∀ i, m i ≤ a i) :
    (logJetMatrix f m).det =
      (reducedLogJetMatrix f a).det *
        (Polynomial.X : R[X]) ^ (∑ i : Fin (n + 1), (a i - m i)) := by
  rw [logJetMatrix_eq_reduced_mul_diagonal f a m hdiv hma, Matrix.det_mul, Matrix.det_diagonal,
    Finset.prod_pow_eq_pow_sum]

/-- Evaluation at `X = 0` of `reducedLogJetMatrix f a` factors as
`Vandermonde(a)ᵀ * diag((f_i).coeff (a_i))`. -/
theorem reducedLogJetMatrix_eval_zero_eq {R : Type*} [CommRing R] {n : ℕ}
    (f : Fin (n + 1) → R[X]) (a : Fin (n + 1) → ℕ)
    (hdiv : ∀ i, (Polynomial.X : R[X]) ^ (a i) ∣ f i) :
    (Polynomial.evalRingHom (0 : R)).mapMatrix (reducedLogJetMatrix f a) =
      (Matrix.vandermonde (fun i : Fin (n + 1) ↦ (a i : R)))ᵀ *
        Matrix.diagonal (fun i : Fin (n + 1) ↦ (f i).coeff (a i)) := by
  refine Matrix.ext fun j i ↦ ?_
  rw [Matrix.mul_diagonal]
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, reducedLogJetMatrix, Matrix.of_apply,
    Polynomial.coe_evalRingHom, Matrix.transpose_apply, Matrix.vandermonde]
  rw [(logDerivPoly_iterate_divByMonic_eval_zero (hdiv i) j.1).2, mul_comm]

/-- **Vandermonde Evaluation of the Reduced Logarithmic Jet Determinant (`Jet-extensions`
Theorem 6.3, lines 1691–1692):**
Evaluating `reducedLogJetMatrix f a` at `X = 0` gives determinant
`(∏_i (f_i).coeff (a_i)) * det(Vandermonde(a))`. -/
theorem reducedLogJetMatrix_eval_zero_det {R : Type*} [CommRing R] {n : ℕ}
    (f : Fin (n + 1) → R[X]) (a : Fin (n + 1) → ℕ)
    (hdiv : ∀ i, (Polynomial.X : R[X]) ^ (a i) ∣ f i) :
    ((Polynomial.evalRingHom (0 : R)).mapMatrix (reducedLogJetMatrix f a)).det =
      (∏ i : Fin (n + 1), (f i).coeff (a i)) *
        (Matrix.vandermonde (fun i : Fin (n + 1) ↦ (a i : R))).det ∧
    ((reducedLogJetMatrix f a).det).eval 0 =
      (∏ i : Fin (n + 1), (f i).coeff (a i)) *
        (Matrix.vandermonde (fun i : Fin (n + 1) ↦ (a i : R))).det := by
  have hdet : ((Polynomial.evalRingHom (0 : R)).mapMatrix (reducedLogJetMatrix f a)).det =
      (∏ i : Fin (n + 1), (f i).coeff (a i)) *
        (Matrix.vandermonde (fun i : Fin (n + 1) ↦ (a i : R))).det := by
    rw [reducedLogJetMatrix_eval_zero_eq f a hdiv, Matrix.det_mul, Matrix.det_transpose,
      Matrix.det_diagonal, mul_comm]
  refine ⟨hdet, ?_⟩
  have hmap := (Polynomial.evalRingHom (0 : R)).map_det (reducedLogJetMatrix f a)
  simpa only [Polynomial.coe_evalRingHom] using hmap.trans hdet

/-- **Nonvanishing of the Smith-Reduced Logarithmic Jet Determinant Modulo `X`:**
Over any integral domain `R`, if `∀ i, (f_i).coeff (a_i) ≠ 0` and `(a_i : R)` are pairwise
distinct, then `((reducedLogJetMatrix f a).det).eval 0 ≠ 0` and `X` does not divide
`(reducedLogJetMatrix f a).det`. -/
theorem reducedLogJetMatrix_eval_zero_det_ne_zero {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}
    (f : Fin (n + 1) → R[X]) (a : Fin (n + 1) → ℕ)
    (hdiv : ∀ i, (Polynomial.X : R[X]) ^ (a i) ∣ f i)
    (hcoeff : ∀ i, (f i).coeff (a i) ≠ 0)
    (hinj : Function.Injective (fun i : Fin (n + 1) ↦ (a i : R))) :
    ((Polynomial.evalRingHom (0 : R)).mapMatrix (reducedLogJetMatrix f a)).det ≠ 0 ∧
      ((reducedLogJetMatrix f a).det).eval 0 ≠ 0 ∧
      ¬ ((Polynomial.X : R[X]) ∣ (reducedLogJetMatrix f a).det) := by
  have hprod : (∏ i : Fin (n + 1), (f i).coeff (a i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ hcoeff i
  have hvand : (Matrix.vandermonde (fun i : Fin (n + 1) ↦ (a i : R))).det ≠ 0 :=
    (Matrix.det_vandermonde_ne_zero_iff).mpr hinj
  have hne : (∏ i : Fin (n + 1), (f i).coeff (a i)) *
      (Matrix.vandermonde (fun i : Fin (n + 1) ↦ (a i : R))).det ≠ 0 :=
    mul_ne_zero hprod hvand
  rcases reducedLogJetMatrix_eval_zero_det f a hdiv with ⟨h1, h2⟩
  refine ⟨by rw [h1]; exact hne, by rw [h2]; exact hne, ?_⟩
  rintro ⟨q, hq⟩
  apply hne
  rw [← h2, hq, Polynomial.eval_mul, Polynomial.eval_X, zero_mul]

/-- Characteristic-zero specialization: over any `[Field k] [CharZero k]`, distinct vanishing
orders `Function.Injective a` with `(f_i).coeff (a_i) ≠ 0` make the `X = 0` specialization of
`reducedLogJetMatrix f a` invertible (`det ≠ 0`). -/
theorem reducedLogJetMatrix_eval_zero_det_ne_zero_charZero {k : Type*} [Field k] [CharZero k]
    {n : ℕ} (f : Fin (n + 1) → k[X]) (a : Fin (n + 1) → ℕ)
    (hdiv : ∀ i, (Polynomial.X : k[X]) ^ (a i) ∣ f i)
    (hcoeff : ∀ i, (f i).coeff (a i) ≠ 0)
    (hinj : Function.Injective a) :
    ((Polynomial.evalRingHom (0 : k)).mapMatrix (reducedLogJetMatrix f a)).det ≠ 0 ∧
      ¬ ((Polynomial.X : k[X]) ∣ (reducedLogJetMatrix f a).det) := by
  have hinj_k : Function.Injective (fun i : Fin (n + 1) ↦ (a i : k)) :=
    Nat.cast_injective.comp hinj
  rcases reducedLogJetMatrix_eval_zero_det_ne_zero f a hdiv hcoeff hinj_k with ⟨h1, _, h3⟩
  exact ⟨h1, h3⟩

end LocalLogarithmicJetMatrix

/-! ## Part II: Global Wronskian Defect Ledger, Base-Change Law, and Greedy Contact Bound -/

section CurveWronskianDefectAndBaseChange

/-- Normalized logarithmic jet capacity `(q - n - 1) * h` on a curve
(`Jet-extensions` Lemma 6.1). -/
def logJetCapacity (q n h : ℕ) : ℕ :=
  (q - n - 1) * h

/-- Order-`m` logarithmic jet capacity `m * ((q - n - 1) * h)` (`Jet-extensions` Lemma 6.1). -/
def logJetOrderCapacity (m q n h : ℕ) : ℕ :=
  m * ((q - n - 1) * h)

/-- Linear scaling `logJetOrderCapacity m q n h = m * logJetCapacity q n h` (`Lemma 6.1`). -/
theorem logJetOrderCapacity_eq_mul (m q n h : ℕ) :
    logJetOrderCapacity m q n h = m * logJetCapacity q n h := rfl

/-- Local Wronskian defect `δ_b = ∑_{i=0}^n (a_i - i)` at a non-boundary point `b ∉ S`
(`Jet-extensions` eq. (1612)). -/
def offBoundaryDefect {n : ℕ} (a : Fin (n + 1) → ℕ) : ℕ :=
  ∑ i : Fin (n + 1), (a i - i.1)

/-- Local two-flag defect `δ_b = ∑_{1 ≤ r < L} (dim F_r - dim H'_r)` at a boundary point `b ∈ S`
(`Jet-extensions` eq. (1611)). -/
def onBoundaryDefect (L : ℕ) (dimF dimH : ℕ → ℕ) : ℕ :=
  ∑ r ∈ Finset.Ico 1 L, (dimF r - dimH r)

/-- Any strictly monotone sequence `a : Fin m → ℕ` satisfies `i.1 ≤ a i` for all `i : Fin m`. -/
lemma strictMono_fin_id_le {m : ℕ} {a : Fin m → ℕ} (ha : StrictMono a) :
    ∀ i : Fin m, i.1 ≤ a i := by
  intro ⟨k, hk⟩
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hprev : k ≤ a ⟨k, Nat.lt_of_succ_lt hk⟩ := ih (Nat.lt_of_succ_lt hk)
    have hlt : a ⟨k, Nat.lt_of_succ_lt hk⟩ < a ⟨k + 1, hk⟩ :=
      ha (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
    change k + 1 ≤ a ⟨k + 1, hk⟩
    omega

/-- Identity `∑_{i < n + 1} i = binom(n + 1, 2)` over `Fin (n + 1)`. -/
lemma sum_fin_val_eq_choose : ∀ n : ℕ, (∑ i : Fin (n + 1), i.1) = Nat.choose (n + 1) 2
  | 0 => by simp
  | n + 1 => by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [sum_fin_val_eq_choose n, Nat.choose_succ_succ (n + 1) 1, Nat.choose_one_right, add_comm]

/-- For strictly increasing vanishing orders `a : Fin (n + 1) → ℕ`,
`∑_i a_i = binom(n + 1, 2) + offBoundaryDefect a`. -/
theorem sum_orders_eq_choose_add_offBoundaryDefect {n : ℕ} {a : Fin (n + 1) → ℕ}
    (ha : StrictMono a) :
    (∑ i : Fin (n + 1), a i) = Nat.choose (n + 1) 2 + offBoundaryDefect a := by
  unfold offBoundaryDefect
  rw [← sum_fin_val_eq_choose n, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hle := strictMono_fin_id_le ha i
  omega

/-- **Off-Boundary Zero-Defect Characterization (`Jet-extensions` Theorem 6.2, line 1623):**
For `StrictMono a`, `offBoundaryDefect a = 0 ↔ ∀ i, a i = i`. -/
theorem offBoundaryDefect_eq_zero_iff {n : ℕ} {a : Fin (n + 1) → ℕ} (ha : StrictMono a) :
    offBoundaryDefect a = 0 ↔ ∀ i : Fin (n + 1), a i = i.1 := by
  unfold offBoundaryDefect
  rw [Finset.sum_eq_zero_iff]
  constructor
  · intro h i
    have h0 := h i (Finset.mem_univ i)
    have hle := strictMono_fin_id_le ha i
    omega
  · intro h i _
    rw [h i, Nat.sub_self]

/-- **On-Boundary Zero-Defect Characterization (`Jet-extensions` Theorem 6.2, line 1624):**
When `dimH r ≤ dimF r` for `1 ≤ r < L`, `onBoundaryDefect L dimF dimH = 0 ↔ ∀ r ∈ Ico 1 L,
dimF r = dimH r`. -/
theorem onBoundaryDefect_eq_zero_iff {L : ℕ} {dimF dimH : ℕ → ℕ}
    (hle : ∀ r ∈ Finset.Ico 1 L, dimH r ≤ dimF r) :
    onBoundaryDefect L dimF dimH = 0 ↔ ∀ r ∈ Finset.Ico 1 L, dimF r = dimH r := by
  unfold onBoundaryDefect
  rw [Finset.sum_eq_zero_iff]
  constructor
  · intro h r hr
    have h0 := h r hr
    have hle_r := hle r hr
    omega
  · intro h r hr
    rw [h r hr, Nat.sub_self]

/-- Subspace form of the on-boundary zero-defect criterion: when `H' r ≤ F r`,
`onBoundaryDefect = 0 ↔ ∀ r ∈ Ico 1 L, F r = H' r`. -/
theorem onBoundaryDefect_submodules_eq_zero_iff (k : Type*) [Field k] {V : Type*}
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {L : ℕ} {F H' : ℕ → Submodule k V} (hHF : ∀ r, H' r ≤ F r) :
    onBoundaryDefect L (fun r ↦ Module.finrank k ↥(F r))
        (fun r ↦ Module.finrank k ↥(H' r)) = 0 ↔
      ∀ r ∈ Finset.Ico 1 L, F r = H' r := by
  rw [onBoundaryDefect_eq_zero_iff (fun r _ ↦ Submodule.finrank_mono (hHF r))]
  constructor
  · intro h r hr
    exact (Submodule.eq_of_le_of_finrank_eq (hHF r) (h r hr).symm).symm
  · intro h r hr
    rw [h r hr]

/-- Local-to-global divisor ledger on a smooth projective curve `B` of genus `g` mapped to `ℙ^n`
with degree `h` against `q ≥ n + 1` general-position hyperplanes (`Jet-extensions` Theorem 6.2,
lines 1616–1649). -/
structure CurveWronskianLedger (Pt : Type*) [DecidableEq Pt] where
  /-- Genus `g` of the base curve `B`. -/
  g : ℕ
  /-- Ambient projective dimension `n`. -/
  n : ℕ
  /-- Number `q` of general-position boundary hyperplanes. -/
  q : ℕ
  /-- Pullback line-bundle degree `h = deg(γ^* O(1))`. -/
  h : ℕ
  /-- At least `n + 1` hyperplanes (`n + 1 ≤ q`). -/
  hq : n + 1 ≤ q
  /-- Finite active point set containing `S` and all Wronskian ramification points. -/
  Pts : Finset Pt
  /-- Boundary support `S = supp(γ^* D)`. -/
  S : Finset Pt
  /-- Boundary support lies inside `Pts`. -/
  hS : S ⊆ Pts
  /-- Strictly increasing local vanishing orders `0 = a_0 < a_1 < ⋯ < a_n` at each point. -/
  a : Pt → Fin (n + 1) → ℕ
  /-- Strict monotonicity of `a b` at every `b ∈ Pts`. -/
  ha : ∀ b ∈ Pts, StrictMono (a b)
  /-- Filtration length bound `L b` at each `b ∈ S`. -/
  L : Pt → ℕ
  /-- Dimension profile `dim F_r` at `b ∈ S`. -/
  dimF : Pt → ℕ → ℕ
  /-- Boundary subspace dimension profile `dim H'_r` at `b ∈ S`. -/
  dimH : Pt → ℕ → ℕ
  /-- Inclusion dominance `dim H'_r ≤ dim F_r` for `1 ≤ r < L b` at `b ∈ S`. -/
  hHF : ∀ b ∈ S, ∀ r ∈ Finset.Ico 1 (L b), dimH b r ≤ dimF b r
  /-- Layer counting `∑_{1 ≤ r < L b} dim F_r = ∑_i a_i(b)` at `b ∈ S`. -/
  hF_sum : ∀ b ∈ S, ∑ r ∈ Finset.Ico 1 (L b), dimF b r = ∑ i : Fin (n + 1), a b i
  /-- Global degree `(n + 1) h + C_n (2g - 2)` of the Wronskian `W ∈ H^0(A^{n+1} ⊗ K_B^{C_n})`. -/
  hW_deg :
    (∑ b ∈ Pts, ((∑ i : Fin (n + 1), (a b i : ℤ)) - (Nat.choose (n + 1) 2 : ℤ))) =
      ((n + 1 : ℤ) * (h : ℤ)) + (Nat.choose (n + 1) 2 : ℤ) * (2 * (g : ℤ) - 2)
  /-- Global degree `q * h` of the boundary product `∏_{l < q} L_l(s) ∈ H^0(A^q)` on `S`. -/
  hD_deg : (∑ b ∈ S, ∑ r ∈ Finset.Ico 1 (L b), dimH b r) = q * h

/-- Local defect `δ_b` of `D : CurveWronskianLedger Pt` at `b : Pt`
(`Jet-extensions` eq. (1609)). -/
def CurveWronskianLedger.pointDefect {Pt : Type*} [DecidableEq Pt]
    (D : CurveWronskianLedger Pt) (b : Pt) : ℕ :=
  if b ∈ D.S then onBoundaryDefect (D.L b) (D.dimF b) (D.dimH b) else offBoundaryDefect (D.a b)

/-- Global defect degree `deg Δ_γ = ∑_{b ∈ Pts} δ_b`. -/
def CurveWronskianLedger.globalDefect {Pt : Type*} [DecidableEq Pt]
    (D : CurveWronskianLedger Pt) : ℕ :=
  ∑ b ∈ D.Pts, D.pointDefect b

/-- **Exact Global Capacity-Defect Formula (`Jet-extensions` Theorem 6.2, eq. (1619)):**
`((q - n - 1) * h : ℤ) + deg Δ_γ = binom(n + 1, 2) * (2g - 2 + |S|)`. -/
theorem CurveWronskianLedger.capacity_add_globalDefect_int {Pt : Type*} [DecidableEq Pt]
    (D : CurveWronskianLedger Pt) :
    ((D.q : ℤ) - (D.n : ℤ) - 1) * (D.h : ℤ) + (D.globalDefect : ℤ) =
      (Nat.choose (D.n + 1) 2 : ℤ) * (2 * (D.g : ℤ) - 2 + (D.S.card : ℤ)) ∧
    (logJetCapacity D.q D.n D.h : ℤ) + (D.globalDefect : ℤ) =
      (Nat.choose (D.n + 1) 2 : ℤ) * (2 * (D.g : ℤ) - 2 + (D.S.card : ℤ)) := by
  have hpt : ∀ b ∈ D.Pts,
      (D.pointDefect b : ℤ) =
        ((∑ i : Fin (D.n + 1), (D.a b i : ℤ)) - (Nat.choose (D.n + 1) 2 : ℤ)) +
          (if b ∈ D.S then
            (Nat.choose (D.n + 1) 2 : ℤ) - (∑ r ∈ Finset.Ico 1 (D.L b), (D.dimH b r : ℤ))
          else 0) := by
    intro b hb
    unfold CurveWronskianLedger.pointDefect
    by_cases hbS : b ∈ D.S
    · simp only [hbS, ↓reduceIte, onBoundaryDefect, Nat.cast_sum]
      have hcast_sub : ∑ r ∈ Finset.Ico 1 (D.L b),
            ((D.dimF b r - D.dimH b r : ℕ) : ℤ) =
          (∑ r ∈ Finset.Ico 1 (D.L b), (D.dimF b r : ℤ)) -
            (∑ r ∈ Finset.Ico 1 (D.L b), (D.dimH b r : ℤ)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r hr ↦ Nat.cast_sub (D.hHF b hbS r hr)
      rw [hcast_sub]
      have hF : (∑ r ∈ Finset.Ico 1 (D.L b), (D.dimF b r : ℤ)) =
          ∑ i : Fin (D.n + 1), (D.a b i : ℤ) := by
        exact_mod_cast D.hF_sum b hbS
      rw [hF]
      ring
    · simp only [hbS, ↓reduceIte]
      have hsum := sum_orders_eq_choose_add_offBoundaryDefect (D.ha b hb)
      have hsum_int : (∑ i : Fin (D.n + 1), (D.a b i : ℤ)) =
          (Nat.choose (D.n + 1) 2 : ℤ) + (offBoundaryDefect (D.a b) : ℤ) := by
        exact_mod_cast hsum
      linarith
  have hglob : (D.globalDefect : ℤ) =
      (∑ b ∈ D.Pts, ((∑ i : Fin (D.n + 1), (D.a b i : ℤ)) - (Nat.choose (D.n + 1) 2 : ℤ))) +
        (∑ b ∈ D.S, ((Nat.choose (D.n + 1) 2 : ℤ) -
          (∑ r ∈ Finset.Ico 1 (D.L b), (D.dimH b r : ℤ)))) := by
    unfold CurveWronskianLedger.globalDefect
    rw [Nat.cast_sum, Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
    congr 1
    rw [← Finset.sum_filter]
    have hfilt : D.Pts.filter (· ∈ D.S) = D.S := by
      ext b
      simp only [Finset.mem_filter]
      exact ⟨And.right, fun hb ↦ ⟨D.hS hb, hb⟩⟩
    rw [hfilt]
  have hS_sum : (∑ b ∈ D.S, ((Nat.choose (D.n + 1) 2 : ℤ) -
        (∑ r ∈ Finset.Ico 1 (D.L b), (D.dimH b r : ℤ)))) =
      (D.S.card : ℤ) * (Nat.choose (D.n + 1) 2 : ℤ) - (D.q : ℤ) * (D.h : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hD_int : (∑ b ∈ D.S, ∑ r ∈ Finset.Ico 1 (D.L b), (D.dimH b r : ℤ)) =
        (D.q : ℤ) * (D.h : ℤ) := by
      exact_mod_cast D.hD_deg
    rw [hD_int]
  have hmain : ((D.q : ℤ) - (D.n : ℤ) - 1) * (D.h : ℤ) + (D.globalDefect : ℤ) =
      (Nat.choose (D.n + 1) 2 : ℤ) * (2 * (D.g : ℤ) - 2 + (D.S.card : ℤ)) := by
    rw [hglob, D.hW_deg, hS_sum]
    ring
  refine ⟨hmain, ?_⟩
  have hcap : (logJetCapacity D.q D.n D.h : ℤ) = ((D.q : ℤ) - (D.n : ℤ) - 1) * (D.h : ℤ) := by
    unfold logJetCapacity
    have hsub : D.q - D.n - 1 = D.q - (D.n + 1) := Nat.sub_sub D.q D.n 1
    rw [hsub, Nat.cast_mul, Nat.cast_sub D.hq]
    push_cast
    ring
  rw [hcap, hmain]

/-- Natural-number form of the global capacity-defect identity whenever `2 ≤ 2g + |S|`:
`(q - n - 1) * h + deg Δ_γ = binom(n + 1, 2) * (2g + |S| - 2)`. -/
theorem CurveWronskianLedger.capacity_add_globalDefect_nat {Pt : Type*} [DecidableEq Pt]
    (D : CurveWronskianLedger Pt) (hchi : 2 ≤ 2 * D.g + D.S.card) :
    (D.q - D.n - 1) * D.h + D.globalDefect =
      Nat.choose (D.n + 1) 2 * (2 * D.g + D.S.card - 2) := by
  apply Nat.cast_injective (R := ℤ)
  have hcap := (D.capacity_add_globalDefect_int).2
  unfold logJetCapacity at hcap
  rw [Nat.cast_add, hcap, Nat.cast_mul, Nat.cast_sub hchi]
  push_cast
  ring

/-- Upper bound `(q - n - 1) * h ≤ binom(n + 1, 2) * (2g - 2 + |S|)` (`Theorem 6.2`). -/
theorem CurveWronskianLedger.capacity_le_bound_int {Pt : Type*} [DecidableEq Pt]
    (D : CurveWronskianLedger Pt) :
    ((D.q : ℤ) - (D.n : ℤ) - 1) * (D.h : ℤ) ≤
      (Nat.choose (D.n + 1) 2 : ℤ) * (2 * (D.g : ℤ) - 2 + (D.S.card : ℤ)) := by
  have hmain := (D.capacity_add_globalDefect_int).1
  have hnonneg : (0 : ℤ) ≤ (D.globalDefect : ℤ) := Nat.cast_nonneg _
  linarith

/-- **Global Zero-Defect Equality Criterion (`Jet-extensions` Theorem 6.2, lines 1622–1624):**
`deg Δ_γ = 0` (equivalently, capacity attains `binom(n + 1, 2) * (2g - 2 + |S|)`) if and only if
`a_i(b) = i` at every active point `b ∉ S` and `dim F_r(b) = dim H'_r(b)` for all `1 ≤ r < L(b)`
at every boundary point `b ∈ S`. -/
theorem CurveWronskianLedger.globalDefect_eq_zero_iff {Pt : Type*} [DecidableEq Pt]
    (D : CurveWronskianLedger Pt) :
    D.globalDefect = 0 ↔
      (∀ b ∈ D.Pts, b ∉ D.S → ∀ i : Fin (D.n + 1), D.a b i = i.1) ∧
      (∀ b ∈ D.S, ∀ r ∈ Finset.Ico 1 (D.L b), D.dimF b r = D.dimH b r) := by
  unfold CurveWronskianLedger.globalDefect
  rw [Finset.sum_eq_zero_iff]
  constructor
  · intro h
    refine ⟨fun b hbPts hbnotS ↦ ?_, fun b hbS ↦ ?_⟩
    · have h0 := h b hbPts
      simp only [CurveWronskianLedger.pointDefect, hbnotS, ↓reduceIte] at h0
      exact (offBoundaryDefect_eq_zero_iff (D.ha b hbPts)).mp h0
    · have h0 := h b (D.hS hbS)
      simp only [CurveWronskianLedger.pointDefect, hbS, ↓reduceIte] at h0
      exact (onBoundaryDefect_eq_zero_iff (D.hHF b hbS)).mp h0
  · rintro ⟨hoff, hon⟩ b hbPts
    unfold CurveWronskianLedger.pointDefect
    by_cases hbS : b ∈ D.S
    · simp only [hbS, ↓reduceIte]
      exact (onBoundaryDefect_eq_zero_iff (D.hHF b hbS)).mpr (hon b hbS)
    · simp only [hbS, ↓reduceIte]
      exact (offBoundaryDefect_eq_zero_iff (D.ha b hbPts)).mpr (hoff b hbPts hbS)

/-- Off-boundary ramification scaling law: multiplying vanishing orders `a_i` by `e ≥ 1` gives
`offBoundaryDefect (e • a) = e * offBoundaryDefect a + binom(n + 1, 2) * (e - 1)`. -/
theorem offBoundaryDefect_scale_eq {n : ℕ} {a : Fin (n + 1) → ℕ} (ha : StrictMono a)
    {e : ℕ} (he : 1 ≤ e) :
    offBoundaryDefect (fun i ↦ e * a i) =
      e * offBoundaryDefect a + Nat.choose (n + 1) 2 * (e - 1) := by
  apply Nat.cast_injective (R := ℤ)
  unfold offBoundaryDefect
  have hcast_lhs : ((∑ i : Fin (n + 1), (e * a i - i.1) : ℕ) : ℤ) =
      (e : ℤ) * (∑ i : Fin (n + 1), (a i : ℤ)) - (∑ i : Fin (n + 1), (i.1 : ℤ)) := by
    rw [Nat.cast_sum]
    have hterm : ∑ i : Fin (n + 1), ((e * a i - i.1 : ℕ) : ℤ) =
        ∑ i : Fin (n + 1), ((e : ℤ) * (a i : ℤ) - (i.1 : ℤ)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hle1 : i.1 ≤ a i := strictMono_fin_id_le ha i
      have hle2 : a i ≤ e * a i := Nat.le_mul_of_pos_left (a i) (by omega)
      rw [Nat.cast_sub (hle1.trans hle2), Nat.cast_mul]
    rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hcast_lhs]
  have hsum_a : (∑ i : Fin (n + 1), (a i : ℤ)) =
      (Nat.choose (n + 1) 2 : ℤ) + (∑ i : Fin (n + 1), (a i - i.1) : ℕ) := by
    exact_mod_cast sum_orders_eq_choose_add_offBoundaryDefect ha
  have hsum_i : (∑ i : Fin (n + 1), (i.1 : ℤ)) = (Nat.choose (n + 1) 2 : ℤ) := by
    exact_mod_cast sum_fin_val_eq_choose n
  rw [hsum_a, hsum_i, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub he]
  push_cast
  ring

/-- Ceiling-quotient block sum: for `e ≥ 1`,
`∑ r ∈ Ico 1 (e * m + 1), f ((r + e - 1) / e) = e * ∑ k ∈ Ico 1 (m + 1), f k`. -/
lemma sum_Ico_ceil_div_eq_mul (f : ℕ → ℕ) {e : ℕ} (he : 1 ≤ e) :
    ∀ m : ℕ, ∑ r ∈ Finset.Ico 1 (e * m + 1), f ((r + e - 1) / e) =
      e * ∑ k ∈ Finset.Ico 1 (m + 1), f k
  | 0 => by simp
  | m + 1 => by
    have hsplit : e * (m + 1) + 1 = e * m + 1 + e := by ring
    rw [hsplit, ← Finset.sum_Ico_consecutive (fun r ↦ f ((r + e - 1) / e))
      (by omega : 1 ≤ e * m + 1) (by omega : e * m + 1 ≤ e * m + 1 + e)]
    rw [sum_Ico_ceil_div_eq_mul f he m]
    have hblock : ∑ r ∈ Finset.Ico (e * m + 1) (e * m + 1 + e), f ((r + e - 1) / e) =
        e * f (m + 1) := by
      have hconst : ∀ r ∈ Finset.Ico (e * m + 1) (e * m + 1 + e),
          f ((r + e - 1) / e) = f (m + 1) := by
        intro r hr
        rcases Finset.mem_Ico.mp hr with ⟨hr1, hr2⟩
        have hdiv : (r + e - 1) / e = m + 1 := by
          have heq : r + e - 1 = (r - (e * m + 1)) + e * (m + 1) := by omega
          rw [heq, Nat.add_mul_div_left _ _ (by omega : 0 < e),
            Nat.div_eq_zero_iff.mpr (Or.inr (by omega)), zero_add]
        rw [hdiv]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Nat.card_Ico,
        Nat.add_sub_cancel_left, smul_eq_mul]
    rw [hblock, Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1), mul_add]

/-- On-boundary ramification scaling law: stretching filtration indices by `e ≥ 1` (`r ↦ ⌈r / e⌉`)
multiplies `onBoundaryDefect` by `e` whenever `dimF L = 0` and `dimH L = 0`. -/
theorem onBoundaryDefect_stretched_eq {L e : ℕ} (he : 1 ≤ e) {dimF dimH : ℕ → ℕ}
    (hFL : dimF L = 0) (hHL : dimH L = 0) :
    onBoundaryDefect (e * L) (fun r ↦ dimF ((r + e - 1) / e))
        (fun r ↦ dimH ((r + e - 1) / e)) =
      e * onBoundaryDefect L dimF dimH := by
  unfold onBoundaryDefect
  cases L with
  | zero => simp
  | succ m =>
    let g : ℕ → ℕ := fun k ↦ dimF k - dimH k
    have hgL : g (m + 1) = 0 := by simp [g, hFL, hHL]
    have he_pos : 1 ≤ e * (m + 1) := by nlinarith
    have hlhs : ∑ r ∈ Finset.Ico 1 (e * (m + 1) + 1), g ((r + e - 1) / e) =
        ∑ r ∈ Finset.Ico 1 (e * (m + 1)), g ((r + e - 1) / e) := by
      rw [Finset.sum_Ico_succ_top he_pos]
      have htop : (e * (m + 1) + e - 1) / e = m + 1 := by
        have heq : e * (m + 1) + e - 1 = (e - 1) + e * (m + 1) := by omega
        rw [heq, Nat.add_mul_div_left _ _ (by omega : 0 < e),
          Nat.div_eq_zero_iff.mpr (Or.inr (by omega)), zero_add]
      rw [htop, hgL, add_zero]
    have hrhs : ∑ k ∈ Finset.Ico 1 (m + 1 + 1), g k = ∑ k ∈ Finset.Ico 1 (m + 1), g k := by
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1), hgL, add_zero]
    have hmain := sum_Ico_ceil_div_eq_mul g he (m + 1)
    rw [hlhs, hrhs] at hmain
    exact hmain

/-- Pulled-back local defect `Δ_{γ ∘ π}(b')` at a point `b'` of a finite cover `π : B' → B`
with ramification index `e b' ≥ 1` (`Jet-extensions` Theorem 6.2, eq. (1627–1628)). -/
def pullbackPointDefect {Pt Pt' : Type*} [DecidableEq Pt]
    (D : CurveWronskianLedger Pt) (π : Pt' → Pt) (e : Pt' → ℕ) (b' : Pt') : ℕ :=
  if π b' ∈ D.S then
    onBoundaryDefect (e b' * D.L (π b'))
      (fun r ↦ D.dimF (π b') ((r + e b' - 1) / e b'))
      (fun r ↦ D.dimH (π b') ((r + e b' - 1) / e b'))
  else
    offBoundaryDefect (fun i ↦ e b' * D.a (π b') i)

/-- **Finite-Cover Pointwise Base-Change Defect Formula (`Jet-extensions` Theorem 6.2,
eq. (1627–1628)):**
`Δ_{γ ∘ π}(b') = e_{b'} * Δ_γ(π(b'))` on `S`, and adds `binom(n + 1, 2) * (e_{b'} - 1)` off `S`. -/
theorem pullbackPointDefect_eq {Pt Pt' : Type*} [DecidableEq Pt]
    (D : CurveWronskianLedger Pt) (π : Pt' → Pt) (e : Pt' → ℕ) (b' : Pt')
    (he : 1 ≤ e b')
    (ha : π b' ∉ D.S → StrictMono (D.a (π b')))
    (hL : π b' ∈ D.S → D.dimF (π b') (D.L (π b')) = 0 ∧ D.dimH (π b') (D.L (π b')) = 0) :
    pullbackPointDefect D π e b' =
      e b' * D.pointDefect (π b') +
        (if π b' ∈ D.S then 0 else Nat.choose (D.n + 1) 2 * (e b' - 1)) := by
  unfold pullbackPointDefect CurveWronskianLedger.pointDefect
  by_cases hbS : π b' ∈ D.S
  · simp only [hbS, ↓reduceIte, add_zero]
    rcases hL hbS with ⟨hFL, hHL⟩
    exact onBoundaryDefect_stretched_eq he hFL hHL
  · simp only [hbS, ↓reduceIte]
    exact offBoundaryDefect_scale_eq (ha hbS) he

/-- Global base-change defect degree sum over any finite active cover set `Pts'`
(`Jet-extensions` Theorem 6.2, eq. (1627–1628)). -/
theorem pullbackGlobalDefect_eq {Pt Pt' : Type*} [DecidableEq Pt]
    (D : CurveWronskianLedger Pt) (Pts' : Finset Pt') (π : Pt' → Pt) (e : Pt' → ℕ)
    (he : ∀ b' ∈ Pts', 1 ≤ e b')
    (ha : ∀ b' ∈ Pts', π b' ∉ D.S → StrictMono (D.a (π b')))
    (hL : ∀ b' ∈ Pts', π b' ∈ D.S →
      D.dimF (π b') (D.L (π b')) = 0 ∧ D.dimH (π b') (D.L (π b')) = 0) :
    (∑ b' ∈ Pts', pullbackPointDefect D π e b') =
      (∑ b' ∈ Pts', e b' * D.pointDefect (π b')) +
        Nat.choose (D.n + 1) 2 * (∑ b' ∈ Pts'.filter (fun b' ↦ π b' ∉ D.S), (e b' - 1)) := by
  have hcongr : ∑ b' ∈ Pts', pullbackPointDefect D π e b' =
      ∑ b' ∈ Pts', (e b' * D.pointDefect (π b') +
        (if π b' ∈ D.S then 0 else Nat.choose (D.n + 1) 2 * (e b' - 1))) :=
    Finset.sum_congr rfl fun b' hb' ↦
      pullbackPointDefect_eq D π e b' (he b' hb') (ha b' hb') (hL b' hb')
  rw [hcongr, Finset.sum_add_distrib]
  congr 1
  rw [Finset.mul_sum]
  have hite : ∑ b' ∈ Pts',
        (if π b' ∈ D.S then 0 else Nat.choose (D.n + 1) 2 * (e b' - 1)) =
      ∑ b' ∈ Pts',
        (if π b' ∉ D.S then Nat.choose (D.n + 1) 2 * (e b' - 1) else 0) := by
    refine Finset.sum_congr rfl fun b' _ ↦ ?_
    by_cases h : π b' ∈ D.S <;> simp [h]
  rw [hite, ← Finset.sum_filter]

/-- **Unbranched-Off-`S` Preservation of Zero Defect (`Jet-extensions` Theorem 6.4, line 1725):**
Finite covers branched only over `S` (`e_{b'} = 1` whenever `π(b') ∉ S`) preserve zero defect. -/
theorem pullbackGlobalDefect_eq_zero_of_unbranched_off_S {Pt Pt' : Type*} [DecidableEq Pt]
    (D : CurveWronskianLedger Pt) (Pts' : Finset Pt') (π : Pt' → Pt) (e : Pt' → ℕ)
    (hmaps : ∀ b' ∈ Pts', π b' ∈ D.Pts)
    (he : ∀ b' ∈ Pts', 1 ≤ e b')
    (hunbr : ∀ b' ∈ Pts', π b' ∉ D.S → e b' = 1)
    (hL : ∀ b' ∈ Pts', π b' ∈ D.S →
      D.dimF (π b') (D.L (π b')) = 0 ∧ D.dimH (π b') (D.L (π b')) = 0)
    (hzero : D.globalDefect = 0) :
    (∑ b' ∈ Pts', pullbackPointDefect D π e b') = 0 := by
  rw [pullbackGlobalDefect_eq D Pts' π e he (fun b' hb' _ ↦ D.ha (π b') (hmaps b' hb')) hL]
  have hpt_zero : ∀ b ∈ D.Pts, D.pointDefect b = 0 := by
    unfold CurveWronskianLedger.globalDefect at hzero
    exact Finset.sum_eq_zero_iff.mp hzero
  have h1 : (∑ b' ∈ Pts', e b' * D.pointDefect (π b')) = 0 := by
    refine Finset.sum_eq_zero fun b' hb' ↦ ?_
    rw [hpt_zero (π b') (hmaps b' hb'), mul_zero]
  have h2 : (∑ b' ∈ Pts'.filter (fun b' ↦ π b' ∉ D.S), (e b' - 1)) = 0 := by
    refine Finset.sum_eq_zero fun b' hb' ↦ ?_
    rcases Finset.mem_filter.mp hb' with ⟨hbPts', hbnotS⟩
    rw [hunbr b' hbPts' hbnotS]
    simp
  rw [h1, h2, mul_zero, add_zero]

end CurveWronskianDefectAndBaseChange

section OptimalGreedyContactBound

/-- Auxiliary `ℕ`-recursion for the greedy strictly increasing vanishing-order lower bound
`b_0 = m_0`, `b_{k+1} = max(m_{k+1}, b_k + 1)` (`Jet-extensions` §6.2, line 1699). -/
def greedyOrderAux {n : ℕ} (m : Fin (n + 1) → ℕ) : ℕ → ℕ
  | 0 => m 0
  | k + 1 =>
    if h : k + 1 < n + 1 then
      max (m ⟨k + 1, h⟩) (greedyOrderAux m k + 1)
    else
      greedyOrderAux m k + 1

/-- Greedy strictly increasing order tuple `greedyOrder m : Fin (n + 1) → ℕ` associated to
contact weights `m : Fin (n + 1) → ℕ` (`b_0 = m_0`, `b_{i+1} = max(m_{i+1}, b_i + 1)`). -/
def greedyOrder {n : ℕ} (m : Fin (n + 1) → ℕ) (i : Fin (n + 1)) : ℕ :=
  greedyOrderAux m i.1

@[simp]
theorem greedyOrder_zero {n : ℕ} (m : Fin (n + 1) → ℕ) :
    greedyOrder m 0 = m 0 := rfl

/-- Step recurrence `greedyOrder m i.succ = max (m i.succ) (greedyOrder m i.castSucc + 1)`. -/
theorem greedyOrder_succ {n : ℕ} (m : Fin (n + 1) → ℕ) (i : Fin n) :
    greedyOrder m i.succ = max (m i.succ) (greedyOrder m i.castSucc + 1) := by
  simp only [greedyOrder, Fin.val_succ, Fin.val_castSucc, greedyOrderAux]
  split_ifs with h
  · rfl
  · exact False.elim (h i.succ.2)

/-- Pointwise dominance `m i ≤ greedyOrder m i` for every `i : Fin (n + 1)`. -/
theorem le_greedyOrder {n : ℕ} (m : Fin (n + 1) → ℕ) (i : Fin (n + 1)) :
    m i ≤ greedyOrder m i := by
  rcases i with ⟨k, hk⟩
  cases k with
  | zero => exact le_rfl
  | succ k =>
    simp only [greedyOrder, greedyOrderAux, hk, ↓reduceDIte]
    exact le_max_left _ _

/-- Strict step `greedyOrderAux m k < greedyOrderAux m (k + 1)` for every `k : ℕ`. -/
lemma greedyOrderAux_lt_succ {n : ℕ} (m : Fin (n + 1) → ℕ) (k : ℕ) :
    greedyOrderAux m k < greedyOrderAux m (k + 1) := by
  simp only [greedyOrderAux]
  split_ifs
  · exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
  · exact Nat.lt_succ_self _

/-- **Strict Monotonicity of `greedyOrder m` (`Jet-extensions` §6.2, line 1706):**
`StrictMono (greedyOrder m)` for every `m : Fin (n + 1) → ℕ`. -/
theorem strictMono_greedyOrder {n : ℕ} (m : Fin (n + 1) → ℕ) :
    StrictMono (greedyOrder m) := by
  have haux : StrictMono (greedyOrderAux m) :=
    strictMono_nat_of_lt_succ (greedyOrderAux_lt_succ m)
  intro i j hij
  exact haux hij

/-- **Minimality of `greedyOrder m` (`Jet-extensions` §6.2, line 1706):**
For every `StrictMono a` with `∀ i, m i ≤ a i`, `∀ i, greedyOrder m i ≤ a i`. -/
theorem greedyOrder_le_of_strictMono {n : ℕ} {m a : Fin (n + 1) → ℕ}
    (ha : StrictMono a) (hma : ∀ i, m i ≤ a i) :
    ∀ i : Fin (n + 1), greedyOrder m i ≤ a i := by
  intro ⟨k, hk⟩
  induction k with
  | zero => exact hma 0
  | succ k ih =>
    have hk_prev : k < n + 1 := Nat.lt_of_succ_lt hk
    have hprev : greedyOrderAux m k ≤ a ⟨k, hk_prev⟩ := ih hk_prev
    have hlt : a ⟨k, hk_prev⟩ < a ⟨k + 1, hk⟩ := ha (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
    simp only [greedyOrder, greedyOrderAux, hk, ↓reduceDIte]
    exact max_le (hma ⟨k + 1, hk⟩) (by omega)

/-- Filtration tail-count dominance implies pointwise sorted dominance: if `m` and `a` are
`Monotone` and `# {j | k ≤ m j} ≤ # {j | k ≤ a j}` for all `k`, then `∀ i, m i ≤ a i`
(`Jet-extensions` §6.2, line 1705). -/
theorem monotone_le_of_tail_card_le {n : ℕ} {m a : Fin (n + 1) → ℕ}
    (hm : Monotone m) (ha : Monotone a)
    (hcard : ∀ k : ℕ,
      (Finset.univ.filter fun j : Fin (n + 1) ↦ k ≤ m j).card ≤
        (Finset.univ.filter fun j : Fin (n + 1) ↦ k ≤ a j).card) :
    ∀ i : Fin (n + 1), m i ≤ a i := by
  intro i
  by_contra hlt
  have hlt' : a i < m i := by omega
  let S_hi : Finset (Fin (n + 1)) := Finset.univ.filter fun j : Fin (n + 1) ↦ i ≤ j
  let S_gt : Finset (Fin (n + 1)) := Finset.univ.filter fun j : Fin (n + 1) ↦ i < j
  have hsub_m : S_hi ⊆ Finset.univ.filter fun j : Fin (n + 1) ↦ m i ≤ m j := by
    intro j hj
    simp only [S_hi, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hm hj
  have hsub_a : (Finset.univ.filter fun j : Fin (n + 1) ↦ m i ≤ a j) ⊆ S_gt := by
    intro j hj
    simp only [S_gt, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    by_contra hji
    have haj : a j ≤ a i := ha (by omega : j ≤ i)
    omega
  have hstrict : S_gt ⊂ S_hi := by
    refine Finset.ssubset_iff_of_subset (fun j hj ↦ ?_) |>.mpr ⟨i, ?_, ?_⟩
    · simp only [S_gt, S_hi, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact le_of_lt hj
    · simp [S_hi]
    · simp [S_gt]
  have h1 : S_hi.card ≤ (Finset.univ.filter fun j : Fin (n + 1) ↦ m i ≤ m j).card :=
    Finset.card_le_card hsub_m
  have h2 : (Finset.univ.filter fun j : Fin (n + 1) ↦ m i ≤ a j).card ≤ S_gt.card :=
    Finset.card_le_card hsub_a
  have h3 : S_gt.card < S_hi.card := Finset.card_lt_card hstrict
  have h4 := hcard (m i)
  omega

/-- Number `r_b = # {i | 0 < m_i}` of positive contact weights (`Jet-extensions` eq. (1703)). -/
def positiveWeightCount {n : ℕ} (m : Fin (n + 1) → ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin (n + 1) ↦ 0 < m i).card

/-- For `Monotone m`, the first `n + 1 - r_b` weights vanish (`m i = 0`) and satisfy
`greedyOrder m i = i`. -/
lemma weight_zero_and_greedyOrder_eq_of_lt {n : ℕ} {m : Fin (n + 1) → ℕ} (hm : Monotone m) :
    ∀ {i : Fin (n + 1)}, i.1 < n + 1 - positiveWeightCount m →
      m i = 0 ∧ greedyOrder m i = i.1 := by
  have hm0 : ∀ i : Fin (n + 1), i.1 < n + 1 - positiveWeightCount m → m i = 0 := by
    intro i hi
    by_contra hne
    have hpos : 0 < m i := Nat.pos_of_ne_zero hne
    let Tail : Finset (Fin (n + 1)) := Finset.univ.filter fun j : Fin (n + 1) ↦ i.1 ≤ j.1
    have hsub : Tail ⊆ Finset.univ.filter fun j : Fin (n + 1) ↦ 0 < m j := by
      intro j hj
      simp only [Tail, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact lt_of_lt_of_le hpos (hm (Fin.mk_le_mk.mpr hj))
    have hcard_tail : Tail.card = n + 1 - i.1 := by
      rw [← Nat.card_Ico i.1 (n + 1)]
      refine Finset.card_bij (fun j _ ↦ j.1)
        (fun j hj ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2, j.2⟩)
        (fun j₁ _ j₂ _ heq ↦ Fin.ext heq)
        (fun k hk ↦ ⟨⟨k, (Finset.mem_Ico.mp hk).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hk).1⟩, rfl⟩)
    have hle_pos : n + 1 - i.1 ≤ positiveWeightCount m := by
      rw [← hcard_tail]
      exact Finset.card_le_card hsub
    have hpos_le : positiveWeightCount m ≤ n + 1 := by
      unfold positiveWeightCount
      exact (Finset.card_filter_le (Finset.univ : Finset (Fin (n + 1)))
        (fun j ↦ 0 < m j)).trans (by simp)
    omega
  intro ⟨k, hk⟩ hk_lt
  refine ⟨hm0 ⟨k, hk⟩ hk_lt, ?_⟩
  induction k with
  | zero => exact hm0 ⟨0, hk⟩ hk_lt
  | succ k ih =>
    have hk_prev : k < n + 1 := Nat.lt_of_succ_lt hk
    have hk_lt_val : k + 1 < n + 1 - positiveWeightCount m := hk_lt
    have hprev := ih (hk := hk_prev) (show k < n + 1 - positiveWeightCount m by omega)
    have hcur := hm0 ⟨k + 1, hk⟩ hk_lt
    simp only [greedyOrder, greedyOrderAux, hk, ↓reduceDIte] at hprev ⊢
    rw [hcur, hprev, Nat.zero_max]

/-- Triangular sum identity `∑_{k < z} k = binom(z, 2)` over `Finset.range z`. -/
lemma sum_range_id_eq_choose : ∀ z : ℕ, (∑ k ∈ Finset.range z, k) = Nat.choose z 2
  | 0 => by simp
  | z + 1 => by
    rw [Finset.sum_range_succ, sum_range_id_eq_choose z, Nat.choose_succ_succ z 1,
      Nat.choose_one_right, add_comm]

/-- **Optimal Greedy Contact Lower Bounds (`Jet-extensions` §6.2, eq. (1701–1703)):**
For any `Monotone m` and any `StrictMono a` with `∀ i, m i ≤ a i`,
`binom(n + 1 - r_b, 2) ≤ ∑_i (greedyOrder m i - m i) ≤ ∑_i (a i - m i)`. -/
theorem optimal_greedy_contact_bound {n : ℕ} {m a : Fin (n + 1) → ℕ}
    (hm : Monotone m) (ha : StrictMono a) (hma : ∀ i, m i ≤ a i) :
    Nat.choose (n + 1 - positiveWeightCount m) 2 ≤
        ∑ i : Fin (n + 1), (greedyOrder m i - m i) ∧
      ∑ i : Fin (n + 1), (greedyOrder m i - m i) ≤
        ∑ i : Fin (n + 1), (a i - m i) := by
  refine ⟨?_, Finset.sum_le_sum fun i _ ↦
    Nat.sub_le_sub_right (greedyOrder_le_of_strictMono ha hma i) (m i)⟩
  set z : ℕ := n + 1 - positiveWeightCount m
  have hz_le : z ≤ n + 1 := Nat.sub_le (n + 1) _
  let Zset : Finset (Fin (n + 1)) := Finset.univ.filter fun i : Fin (n + 1) ↦ i.1 < z
  have hle_sum : ∑ i ∈ Zset, (greedyOrder m i - m i) ≤
      ∑ i : Fin (n + 1), (greedyOrder m i - m i) :=
    Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  have hZ_eq : ∑ i ∈ Zset, (greedyOrder m i - m i) = Nat.choose z 2 := by
    rw [← sum_range_id_eq_choose z]
    refine Finset.sum_bij (fun i _ ↦ i.1)
      (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
      (fun i₁ _ i₂ _ heq ↦ Fin.ext heq)
      (fun k hk ↦ ⟨⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) hz_le⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
      (fun i hi ↦ ?_)
    rcases weight_zero_and_greedyOrder_eq_of_lt hm (Finset.mem_filter.mp hi).2 with ⟨hmi, hbi⟩
    rw [hbi, hmi, Nat.sub_zero]
  omega

/-- Consecutive-run coverage lemma (`Jet-extensions` §6.2, lines 1710–1711):
when `Monotone m`, every integer `t` with `m i ≤ t ≤ greedyOrder m i` equals `greedyOrder m j`
for some `j ≤ i`. -/
lemma exists_le_greedyOrder_eq_of_mem_Icc {n : ℕ} {m : Fin (n + 1) → ℕ} (hm : Monotone m) :
    ∀ (i : Fin (n + 1)) {t : ℕ}, m i ≤ t → t ≤ greedyOrder m i →
      ∃ j : Fin (n + 1), j ≤ i ∧ greedyOrder m j = t := by
  intro ⟨k, hk⟩
  induction k with
  | zero =>
    intro t h1 h2
    have h0 : (⟨0, hk⟩ : Fin (n + 1)) = 0 := Fin.ext rfl
    rw [h0] at h1 h2 ⊢
    rw [greedyOrder_zero] at h2
    refine ⟨0, le_rfl, ?_⟩
    rw [greedyOrder_zero]
    omega
  | succ k ih =>
    intro t h1 h2
    by_cases hteq : t = greedyOrder m ⟨k + 1, hk⟩
    · exact ⟨⟨k + 1, hk⟩, le_rfl, hteq.symm⟩
    · have hk_prev : k < n + 1 := Nat.lt_of_succ_lt hk
      have hbi : greedyOrder m ⟨k + 1, hk⟩ =
          max (m ⟨k + 1, hk⟩) (greedyOrder m ⟨k, hk_prev⟩ + 1) := by
        simp [greedyOrder, greedyOrderAux, hk]
      have ht_lt : t < max (m ⟨k + 1, hk⟩) (greedyOrder m ⟨k, hk_prev⟩ + 1) := by omega
      have ht_le_prev : t ≤ greedyOrder m ⟨k, hk_prev⟩ := by
        rcases le_total (m ⟨k + 1, hk⟩) (greedyOrder m ⟨k, hk_prev⟩ + 1) with hmax | hmax
        · rw [max_eq_right hmax] at ht_lt
          omega
        · rw [max_eq_left hmax] at ht_lt
          omega
      have hm_prev : m ⟨k, hk_prev⟩ ≤ t :=
        (hm (Fin.mk_le_mk.mpr (Nat.le_succ k))).trans h1
      obtain ⟨j, hj_le, hj_eq⟩ := ih hk_prev hm_prev ht_le_prev
      exact ⟨j, hj_le.trans (Fin.mk_le_mk.mpr (Nat.le_succ k)), hj_eq⟩

/-- Whenever `Monotone m` and `m i < greedyOrder m i`, `m i` already occurred as
`greedyOrder m j` for a strictly earlier index `j < i` (`Jet-extensions` §6.2, line 1710). -/
theorem exists_lt_greedyOrder_eq_of_lt {n : ℕ} {m : Fin (n + 1) → ℕ} (hm : Monotone m)
    {i : Fin (n + 1)} (hlt : m i < greedyOrder m i) :
    ∃ j : Fin (n + 1), j < i ∧ greedyOrder m j = m i := by
  obtain ⟨j, hj_le, hj_eq⟩ :=
    exists_le_greedyOrder_eq_of_mem_Icc hm i le_rfl (le_of_lt hlt)
  refine ⟨j, lt_of_le_of_ne hj_le ?_, hj_eq⟩
  intro hjeq
  subst hjeq
  omega

/-- Local attainment polynomials `f_i(X) = X^{m_i}` (`b_i = m_i`) and `X^{m_i} + X^{b_i}`
(`b_i > m_i`) achieving `greedyOrder m` (`Jet-extensions` §6.2, lines 1708–1709). -/
noncomputable def greedyAttainmentPoly (R : Type*) [Semiring R] {n : ℕ}
    (m : Fin (n + 1) → ℕ) (i : Fin (n + 1)) : R[X] :=
  if greedyOrder m i = m i then
    (Polynomial.X : R[X]) ^ (m i)
  else
    (Polynomial.X : R[X]) ^ (m i) + (Polynomial.X : R[X]) ^ (greedyOrder m i)

/-- Every `greedyAttainmentPoly R m i` is divisible by `X^{m_i}` with `coeff (m_i) = 1` and
`coeff (greedyOrder m i) = 1`. -/
theorem greedyAttainmentPoly_dvd_and_coeffs (R : Type*) [Semiring R] {n : ℕ}
    (m : Fin (n + 1) → ℕ) (i : Fin (n + 1)) :
    (Polynomial.X : R[X]) ^ (m i) ∣ greedyAttainmentPoly R m i ∧
      (greedyAttainmentPoly R m i).coeff (m i) = 1 ∧
      (greedyAttainmentPoly R m i).coeff (greedyOrder m i) = 1 ∧
      (∀ d : ℕ, greedyOrder m i < d → (greedyAttainmentPoly R m i).coeff d = 0) := by
  have hle : m i ≤ greedyOrder m i := le_greedyOrder m i
  unfold greedyAttainmentPoly
  split_ifs with heq
  · refine ⟨dvd_rfl, by simp, by simp [heq], fun d hd ↦ ?_⟩
    rw [Polynomial.coeff_X_pow]
    split_ifs with h
    · omega
    · rfl
  · refine ⟨dvd_add dvd_rfl (pow_dvd_pow Polynomial.X hle), ?_, ?_, fun d hd ↦ ?_⟩
    · rw [Polynomial.coeff_add, Polynomial.coeff_X_pow_self, Polynomial.coeff_X_pow]
      split_ifs with h
      · exact False.elim (heq h.symm)
      · exact add_zero 1
    · rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X_pow_self]
      simp [heq]
    · rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X_pow]
      split_ifs with h1 h2
      · omega
      · omega
      · omega
      · exact add_zero 0

/-- Prefix span equivalence: for `Monotone m` over any commutative ring `R`, the `R`-span of
`{greedyAttainmentPoly R m i | i.1 ≤ r}` equals that of `{X^{greedyOrder m i} | i.1 ≤ r}`. -/
lemma span_greedyAttainmentPoly_prefix_eq (R : Type*) [CommRing R] {n : ℕ}
    {m : Fin (n + 1) → ℕ} (hm : Monotone m) :
    ∀ r : ℕ, r ≤ n →
      Submodule.span R ((greedyAttainmentPoly R m) '' {i : Fin (n + 1) | i.1 ≤ r}) =
        Submodule.span R
          ((fun i : Fin (n + 1) ↦ (Polynomial.X : R[X]) ^ (greedyOrder m i)) ''
            {i : Fin (n + 1) | i.1 ≤ r})
  | 0, _ => by
    have hset : {i : Fin (n + 1) | i.1 ≤ 0} = {(0 : Fin (n + 1))} := by
      ext i
      simp only [Set.mem_singleton_iff]
      change i.1 ≤ 0 ↔ i = 0
      exact ⟨fun h ↦ Fin.ext (by rw [Fin.val_zero]; omega), fun h ↦ by subst h; exact le_rfl⟩
    rw [hset, Set.image_singleton, Set.image_singleton]
    simp [greedyAttainmentPoly]
  | r + 1, hr => by
    have ih := span_greedyAttainmentPoly_prefix_eq R hm r (by omega)
    let ir : Fin (n + 1) := ⟨r + 1, by omega⟩
    have hsplit : {i : Fin (n + 1) | i.1 ≤ r + 1} =
        insert ir {i : Fin (n + 1) | i.1 ≤ r} := by
      ext i
      change i.1 ≤ r + 1 ↔ i = ir ∨ i.1 ≤ r
      constructor
      · intro h
        by_cases heq : i.1 = r + 1
        · exact Or.inl (Fin.ext heq)
        · exact Or.inr (by omega)
      · rintro (rfl | h)
        · exact le_rfl
        · omega
    rw [hsplit, Set.image_insert_eq, Set.image_insert_eq, Submodule.span_insert,
      Submodule.span_insert, ih]
    set S_prev : Submodule R R[X] :=
      Submodule.span R
        ((fun i : Fin (n + 1) ↦ (Polynomial.X : R[X]) ^ (greedyOrder m i)) ''
          {i : Fin (n + 1) | i.1 ≤ r})
    by_cases heq : greedyOrder m ir = m ir
    · have hf : greedyAttainmentPoly R m ir = (Polynomial.X : R[X]) ^ (greedyOrder m ir) := by
        simp [greedyAttainmentPoly, heq]
      rw [hf]
    · have hlt : m ir < greedyOrder m ir :=
        lt_of_le_of_ne (le_greedyOrder m ir) (Ne.symm heq)
      obtain ⟨j, hj_lt, hj_eq⟩ := exists_lt_greedyOrder_eq_of_lt hm hlt
      have hj_le : j.1 ≤ r := by
        have hval : j.1 < r + 1 := hj_lt
        omega
      have hX_prev : (Polynomial.X : R[X]) ^ (m ir) ∈ S_prev := by
        rw [← hj_eq]
        exact Submodule.subset_span ⟨j, hj_le, rfl⟩
      have hf : greedyAttainmentPoly R m ir =
          (Polynomial.X : R[X]) ^ (m ir) + (Polynomial.X : R[X]) ^ (greedyOrder m ir) := by
        simp [greedyAttainmentPoly, heq]
      rw [hf]
      apply le_antisymm
      · refine sup_le ?_ le_sup_right
        rw [Submodule.span_singleton_le_iff_mem]
        exact add_mem (Submodule.mem_sup_right hX_prev)
          (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
      · refine sup_le ?_ le_sup_right
        rw [Submodule.span_singleton_le_iff_mem]
        have hsum_mem : (Polynomial.X : R[X]) ^ (m ir) +
              (Polynomial.X : R[X]) ^ (greedyOrder m ir) ∈
            Submodule.span R {(Polynomial.X : R[X]) ^ (m ir) +
              (Polynomial.X : R[X]) ^ (greedyOrder m ir)} ⊔ S_prev :=
          Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
        have hprev_mem : (Polynomial.X : R[X]) ^ (m ir) ∈
            Submodule.span R {(Polynomial.X : R[X]) ^ (m ir) +
              (Polynomial.X : R[X]) ^ (greedyOrder m ir)} ⊔ S_prev :=
          Submodule.mem_sup_right hX_prev
        simpa using sub_mem hsum_mem hprev_mem

/-- **Span Equivalence of `greedyAttainmentPoly` (`Jet-extensions` §6.2, lines 1711–1712):**
For `Monotone m`, the `R`-span of `greedyAttainmentPoly R m` equals the `R`-span of the pure
monomials `X^{greedyOrder m i}`. -/
theorem span_greedyAttainmentPoly_eq_monomial_span (R : Type*) [CommRing R] {n : ℕ}
    {m : Fin (n + 1) → ℕ} (hm : Monotone m) :
    Submodule.span R (Set.range (greedyAttainmentPoly R m)) =
      Submodule.span R
        (Set.range fun i : Fin (n + 1) ↦ (Polynomial.X : R[X]) ^ (greedyOrder m i)) := by
  have h1 : {i : Fin (n + 1) | i.1 ≤ n} = Set.univ := by
    ext i
    change i.1 ≤ n ↔ True
    simp [Nat.le_of_lt_succ i.2]
  have hpref := span_greedyAttainmentPoly_prefix_eq R hm n le_rfl
  rw [h1, Set.image_univ, Set.image_univ] at hpref
  exact hpref

/-- Coefficient extraction across a finite `R`-linear combination in `R[X]`. -/
lemma poly_sum_smul_coeff {R ι : Type*} [CommRing R] (s : Finset ι)
    (c : ι → R) (p : ι → R[X]) (d : ℕ) :
    (∑ u ∈ s, c u • p u).coeff d = ∑ u ∈ s, c u * (p u).coeff d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha,
      Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul]

/-- Any family of distinct monomials `X^{b_i}` (`Function.Injective b`) is `R`-linearly
independent over any commutative ring `R`. -/
lemma linearIndependent_distinct_X_pow (R : Type*) [CommRing R] {n : ℕ}
    {b : Fin (n + 1) → ℕ} (hb : Function.Injective b) :
    LinearIndependent R (fun i : Fin (n + 1) ↦ (Polynomial.X : R[X]) ^ (b i)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hcoeff := congr_arg (fun p : R[X] ↦ p.coeff (b i)) hc
  rw [poly_sum_smul_coeff, Polynomial.coeff_zero] at hcoeff
  rw [Finset.sum_eq_single i] at hcoeff
  · rw [Polynomial.coeff_X_pow_self, mul_one] at hcoeff
    exact hcoeff
  · intro j _ hji
    have hbij : b i ≠ b j := fun h ↦ hji (hb h).symm
    rw [Polynomial.coeff_X_pow]
    split_ifs with h
    · exact False.elim (hbij h)
    · exact mul_zero _
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ i))

/-- **Linear Independence of `greedyAttainmentPoly`:**
`greedyAttainmentPoly R m` is `R`-linearly independent over any commutative ring `R`. -/
theorem linearIndependent_greedyAttainmentPoly (R : Type*) [CommRing R] {n : ℕ}
    (m : Fin (n + 1) → ℕ) :
    LinearIndependent R (greedyAttainmentPoly R m) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hdesc : ∀ s : ℕ, ∀ i : Fin (n + 1), n + 1 - s ≤ i.1 → c i = 0 := by
    intro s
    induction s with
    | zero =>
      intro i hi
      omega
    | succ s ih =>
      intro i hi
      by_cases hprev : n + 1 - s ≤ i.1
      · exact ih i hprev
      · have hcoeff := congr_arg (fun p : R[X] ↦ p.coeff (greedyOrder m i)) hc
        rw [poly_sum_smul_coeff, Polynomial.coeff_zero] at hcoeff
        rw [Finset.sum_eq_single i] at hcoeff
        · rw [(greedyAttainmentPoly_dvd_and_coeffs R m i).2.2.1, mul_one] at hcoeff
          exact hcoeff
        · intro u _ hui
          by_cases hiu : i < u
          · have hu_ge : n + 1 - s ≤ u.1 := by
              have hlt_val : i.1 < u.1 := hiu
              omega
            rw [ih u hu_ge, zero_mul]
          · have hui_lt : u < i := lt_of_le_of_ne (le_of_not_gt hiu) hui
            have hord_lt : greedyOrder m u < greedyOrder m i :=
              strictMono_greedyOrder m hui_lt
            rw [(greedyAttainmentPoly_dvd_and_coeffs R m u).2.2.2 _ hord_lt, mul_zero]
        · intro hnot
          exact False.elim (hnot (Finset.mem_univ i))
  intro i
  exact hdesc (n + 1) i (by simp)

/-- The `(n + 1)`-dimensional subspace `V_m ⊂ k[X]` spanned by `greedyAttainmentPoly k m`. -/
noncomputable def greedySpace (k : Type*) [Field k] {n : ℕ}
    (m : Fin (n + 1) → ℕ) : Submodule k k[X] :=
  Submodule.span k (Set.range (greedyAttainmentPoly k m))

/-- Submodule `{p ∈ k[X] | X^r ∣ p}` of polynomials vanishing to order at least `r` at `0`. -/
def xPowSubmodule (k : Type*) [Field k] (r : ℕ) : Submodule k k[X] where
  carrier := {p : k[X] | (Polynomial.X : k[X]) ^ r ∣ p}
  add_mem' ha hb := dvd_add ha hb
  zero_mem' := dvd_zero _
  smul_mem' c _ hp := by
    rw [Polynomial.smul_eq_C_mul]
    exact dvd_mul_of_dvd_right hp _

/-- Vanishing-order filtration `F_r = {v ∈ V_m | X^r ∣ v}` on `greedySpace k m`. -/
noncomputable def greedyOrderFiltration (k : Type*) [Field k] {n : ℕ}
    (m : Fin (n + 1) → ℕ) (r : ℕ) : Submodule k ↥(greedySpace k m) :=
  (xPowSubmodule k r).comap (greedySpace k m).subtype

/-- Boundary weight filtration `H'_r = span_k {f_i | r ≤ m_i}` inside `greedySpace k m`. -/
noncomputable def greedyWeightFiltration (k : Type*) [Field k] {n : ℕ}
    (m : Fin (n + 1) → ℕ) (r : ℕ) : Submodule k ↥(greedySpace k m) :=
  (Submodule.span k ((greedyAttainmentPoly k m) '' {i : Fin (n + 1) | r ≤ m i})).comap
    (greedySpace k m).subtype

/-- Helper dimension formula for the span of a filtered subfamily of a linearly independent
`Fin (n + 1)`-indexed family. -/
lemma finrank_span_filtered_family (k : Type*) [Field k] {W : Type*}
    [AddCommGroup W] [Module k W] {n : ℕ} {v : Fin (n + 1) → W}
    (hv : LinearIndependent k v) (P : Fin (n + 1) → Prop) [DecidablePred P] :
    Module.finrank k ↥(Submodule.span k (v '' {i : Fin (n + 1) | P i})) =
      (Finset.univ.filter P).card := by
  let S : Finset (Fin (n + 1)) := Finset.univ.filter P
  let vS : ↥S → W := fun j ↦ v j.1
  have hvS : LinearIndependent k vS := hv.comp Subtype.val Subtype.val_injective
  have hrange : Set.range vS = v '' {i : Fin (n + 1) | P i} := by
    ext w
    simp [vS, S]
  rw [← hrange, finrank_span_eq_card hvS, Fintype.card_coe]

/-- Inclusion `H'_r ≤ F_r` on `greedySpace k m` for all `r : ℕ`. -/
theorem greedyWeightFiltration_le_orderFiltration (k : Type*) [Field k] {n : ℕ}
    (m : Fin (n + 1) → ℕ) (r : ℕ) :
    greedyWeightFiltration k m r ≤ greedyOrderFiltration k m r := by
  intro x hx
  change (x : k[X]) ∈ xPowSubmodule k r
  change (x : k[X]) ∈ Submodule.span k ((greedyAttainmentPoly k m) '' {i | r ≤ m i}) at hx
  refine Submodule.span_le.mpr ?_ hx
  rintro _ ⟨i, hri, rfl⟩
  exact (pow_dvd_pow Polynomial.X hri).trans (greedyAttainmentPoly_dvd_and_coeffs k m i).1

/-- Exact dimension `finrank_k (greedyOrderFiltration k m r) = # {i | r ≤ greedyOrder m i}`
for `Monotone m`. -/
theorem finrank_greedyOrderFiltration (k : Type*) [Field k] {n : ℕ}
    {m : Fin (n + 1) → ℕ} (hm : Monotone m) (r : ℕ) :
    Module.finrank k ↥(greedyOrderFiltration k m r) =
      (Finset.univ.filter fun i : Fin (n + 1) ↦ r ≤ greedyOrder m i).card := by
  classical
  set V := greedySpace k m
  let mon : Fin (n + 1) → k[X] := fun i ↦ (Polynomial.X : k[X]) ^ (greedyOrder m i)
  have hV_eq : V = Submodule.span k (Set.range mon) :=
    span_greedyAttainmentPoly_eq_monomial_span k hm
  have hmap : (greedyOrderFiltration k m r).map V.subtype =
      Submodule.span k (mon '' {i : Fin (n + 1) | r ≤ greedyOrder m i}) := by
    apply le_antisymm
    · rintro _ ⟨⟨p, hpV⟩, hpr, rfl⟩
      have hp_span : p ∈ Submodule.span k (Set.range mon) := by rwa [← hV_eq]
      rcases Submodule.mem_span_range_iff_exists_fun k |>.mp hp_span with ⟨c, rfl⟩
      have hc_zero : ∀ i : Fin (n + 1), greedyOrder m i < r → c i = 0 := by
        intro i hi_lt
        have hdiv : (Polynomial.X : k[X]) ^ r ∣ ∑ u : Fin (n + 1), c u • mon u := hpr
        have hzero := (Polynomial.X_pow_dvd_iff.mp hdiv) (greedyOrder m i) hi_lt
        rw [poly_sum_smul_coeff] at hzero
        rw [Finset.sum_eq_single i] at hzero
        · dsimp only [mon] at hzero
          rw [Polynomial.coeff_X_pow_self, mul_one] at hzero
          exact hzero
        · intro u _ hui
          have hne : greedyOrder m i ≠ greedyOrder m u :=
            fun h ↦ hui ((strictMono_greedyOrder m).injective h).symm
          dsimp only [mon]
          rw [Polynomial.coeff_X_pow]
          split_ifs with h
          · exact False.elim (hne h)
          · exact mul_zero _
        · intro hnot
          exact False.elim (hnot (Finset.mem_univ i))
      have hsum_filt : (∑ u : Fin (n + 1), c u • mon u) =
          ∑ u ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ r ≤ greedyOrder m i),
            c u • mon u := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun u _ hnot ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
        rw [hc_zero u (by omega), zero_smul]
      change (∑ u : Fin (n + 1), c u • mon u) ∈
        Submodule.span k (mon '' {i : Fin (n + 1) | r ≤ greedyOrder m i})
      rw [hsum_filt]
      refine Submodule.sum_mem _ fun u hu ↦ Submodule.smul_mem _ (c u) ?_
      exact Submodule.subset_span ⟨u, (Finset.mem_filter.mp hu).2, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨i, hri, rfl⟩
      have hiV : mon i ∈ V := by
        rw [hV_eq]
        exact Submodule.subset_span ⟨i, rfl⟩
      refine ⟨⟨mon i, hiV⟩, ?_, rfl⟩
      exact pow_dvd_pow Polynomial.X hri
  rw [← Submodule.finrank_map_subtype_eq V (greedyOrderFiltration k m r), hmap]
  exact finrank_span_filtered_family k
    (linearIndependent_distinct_X_pow k (strictMono_greedyOrder m).injective)
    (fun i ↦ r ≤ greedyOrder m i)

/-- **Exact Vanishing-Order Jump Set of `greedySpace k m` (`Jet-extensions` §6.2, line 1712):**
For `Monotone m`, `finrank_k F_r - finrank_k F_{r+1} = 1` if `r ∈ Set.range (greedyOrder m)` and
`0` otherwise. -/
theorem greedyOrderFiltration_jump_eq (k : Type*) [Field k] {n : ℕ}
    {m : Fin (n + 1) → ℕ} (hm : Monotone m) (r : ℕ) :
    open Classical in
    Module.finrank k ↥(greedyOrderFiltration k m r) -
        Module.finrank k ↥(greedyOrderFiltration k m (r + 1)) =
      if r ∈ Set.range (greedyOrder m) then 1 else 0 := by
  classical
  rw [finrank_greedyOrderFiltration k hm r, finrank_greedyOrderFiltration k hm (r + 1)]
  let S_r := Finset.univ.filter fun i : Fin (n + 1) ↦ r ≤ greedyOrder m i
  let S_succ := Finset.univ.filter fun i : Fin (n + 1) ↦ r + 1 ≤ greedyOrder m i
  let S_eq := Finset.univ.filter fun i : Fin (n + 1) ↦ greedyOrder m i = r
  have hdisj : Disjoint S_succ S_eq := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h2
    omega
  have hunion : S_r = S_succ ∪ S_eq := by
    ext i
    simp only [S_r, S_succ, S_eq, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hcard_union : S_r.card = S_succ.card + S_eq.card := by
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  change S_r.card - S_succ.card = if r ∈ Set.range (greedyOrder m) then 1 else 0
  rw [hcard_union, Nat.add_sub_cancel_left]
  split_ifs with hmem
  · rcases hmem with ⟨i₀, rfl⟩
    have hsingle : S_eq = {i₀} := by
      ext j
      simp only [S_eq, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h ↦ (strictMono_greedyOrder m).injective h, fun h ↦ by subst h; rfl⟩
    rw [hsingle, Finset.card_singleton]
  · have hemp : S_eq = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro j _ hj
      exact hmem ⟨j, hj⟩
    rw [hemp, Finset.card_empty]

/-- Exact dimension `finrank_k (greedyWeightFiltration k m r) = # {i | r ≤ m i}`. -/
theorem finrank_greedyWeightFiltration (k : Type*) [Field k] {n : ℕ}
    (m : Fin (n + 1) → ℕ) (r : ℕ) :
    Module.finrank k ↥(greedyWeightFiltration k m r) =
      (Finset.univ.filter fun i : Fin (n + 1) ↦ r ≤ m i).card := by
  set V := greedySpace k m
  have hle : Submodule.span k ((greedyAttainmentPoly k m) '' {i : Fin (n + 1) | r ≤ m i}) ≤ V :=
    Submodule.span_mono (Set.image_subset_range _ _)
  have hmap : (greedyWeightFiltration k m r).map V.subtype =
      Submodule.span k ((greedyAttainmentPoly k m) '' {i : Fin (n + 1) | r ≤ m i}) := by
    unfold greedyWeightFiltration
    rw [Submodule.map_comap_eq, Submodule.range_subtype]
    exact inf_of_le_right hle
  rw [← Submodule.finrank_map_subtype_eq V (greedyWeightFiltration k m r), hmap]
  exact finrank_span_filtered_family k (linearIndependent_greedyAttainmentPoly k m)
    (fun i ↦ r ≤ m i)

/-- Double-counting layer identity: for `u : Fin (n + 1) → ℕ` with `∀ i, u i < L`,
`∑_{1 ≤ r < L} # {i | r ≤ u i} = ∑_i u i`. -/
lemma sum_Ico_card_le_eq_sum {n L : ℕ} (u : Fin (n + 1) → ℕ) (hu : ∀ i, u i < L) :
    ∑ r ∈ Finset.Ico 1 L, (Finset.univ.filter fun i : Fin (n + 1) ↦ r ≤ u i).card =
      ∑ i : Fin (n + 1), u i := by
  have hcard : ∀ r : ℕ,
      (Finset.univ.filter fun i : Fin (n + 1) ↦ r ≤ u i).card =
        ∑ i : Fin (n + 1), (if r ≤ u i then 1 else 0) := by
    intro r
    rw [Finset.card_filter]
  simp_rw [hcard]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsub : (∑ r ∈ Finset.Ico 1 L, (if r ≤ u i then (1 : ℕ) else 0)) =
      (Finset.Ico 1 (u i + 1)).card := by
    rw [← Finset.card_filter]
    congr 1
    ext r
    simp only [Finset.mem_filter, Finset.mem_Ico]
    have hui := hu i
    omega
  rw [hsub, Nat.card_Ico]
  omega

/-- **Exact Two-Flag Polynomial Attainment of the Greedy Contact Bound (`Jet-extensions` §6.2,
lines 1707–1716):**
For every sorted tuple `m : Fin (n + 1) → ℕ` (`Monotone m`) and every bound `L` exceeding
`greedyOrder m ⟨n, _⟩`, the subspaces `(greedyOrderFiltration k m, greedyWeightFiltration k m)`
in `k[X]` attain exact two-flag defect `∑_i (greedyOrder m i - m i)`. -/
theorem greedyAttainment_twoFlag_defect_eq (k : Type*) [Field k] {n L : ℕ}
    {m : Fin (n + 1) → ℕ} (hm : Monotone m)
    (hL : greedyOrder m ⟨n, Nat.lt_succ_self n⟩ < L) :
    onBoundaryDefect L
        (fun r ↦ Module.finrank k ↥(greedyOrderFiltration k m r))
        (fun r ↦ Module.finrank k ↥(greedyWeightFiltration k m r)) =
      ∑ i : Fin (n + 1), (greedyOrder m i - m i) := by
  unfold onBoundaryDefect
  have hb_lt : ∀ i : Fin (n + 1), greedyOrder m i < L := by
    intro i
    by_cases hin : i = ⟨n, Nat.lt_succ_self n⟩
    · subst hin; exact hL
    · have hilt : i < ⟨n, Nat.lt_succ_self n⟩ :=
        Fin.mk_lt_mk.mpr (lt_of_le_of_ne (Nat.le_of_lt_succ i.2) fun h ↦ hin (Fin.ext h))
      exact (strictMono_greedyOrder m hilt).trans hL
  have hm_lt : ∀ i : Fin (n + 1), m i < L := fun i ↦ lt_of_le_of_lt (le_greedyOrder m i) (hb_lt i)
  apply Nat.cast_injective (R := ℤ)
  rw [Nat.cast_sum]
  have hlhs : ∑ r ∈ Finset.Ico 1 L,
        ((Module.finrank k ↥(greedyOrderFiltration k m r) -
          Module.finrank k ↥(greedyWeightFiltration k m r) : ℕ) : ℤ) =
      (∑ r ∈ Finset.Ico 1 L,
        ((Finset.univ.filter fun i : Fin (n + 1) ↦ r ≤ greedyOrder m i).card : ℤ)) -
      (∑ r ∈ Finset.Ico 1 L,
        ((Finset.univ.filter fun i : Fin (n + 1) ↦ r ≤ m i).card : ℤ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [finrank_greedyOrderFiltration k hm r, finrank_greedyWeightFiltration k m r]
    refine Nat.cast_sub (Finset.card_le_card fun i hi ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.trans (le_greedyOrder m i)
  rw [hlhs, ← Nat.cast_sum, ← Nat.cast_sum, sum_Ico_card_le_eq_sum (greedyOrder m) hb_lt,
    sum_Ico_card_le_eq_sum m hm_lt, Nat.cast_sum, Nat.cast_sum, Nat.cast_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ (Nat.cast_sub (le_greedyOrder m i)).symm

end OptimalGreedyContactBound

/-! ## Part III: Extremal Rational Normal Curves in Every Dimension and Browkin–Brzeziński Curve -/

section ExtremalRationalNormalCurves

/-- Subspace `{p ∈ R[X] | ∀ d > n, p.coeff d = 0}` of polynomials of `natDegree ≤ n`. -/
def polyDegLE (R : Type*) [CommRing R] (n : ℕ) : Submodule R R[X] where
  carrier := {p : R[X] | ∀ d : ℕ, n < d → p.coeff d = 0}
  add_mem' ha hb d hd := by rw [Polynomial.coeff_add, ha d hd, hb d hd, add_zero]
  zero_mem' _ _ := Polynomial.coeff_zero _
  smul_mem' c p hp d hd := by
    rw [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, hp d hd, mul_zero]

/-- Characterization `p ∈ polyDegLE R n ↔ p.natDegree ≤ n`. -/
theorem mem_polyDegLE_iff_natDegree_le {R : Type*} [CommRing R] (n : ℕ) (p : R[X]) :
    p ∈ polyDegLE R n ↔ p.natDegree ≤ n := by
  change (∀ d : ℕ, n < d → p.coeff d = 0) ↔ p.natDegree ≤ n
  exact ⟨Polynomial.natDegree_le_iff_coeff_eq_zero.mpr,
    fun hle d hd ↦ Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hle hd)⟩

/-- Monomial expansion of any polynomial `p : R[X]` whose coefficients vanish from index `r` on. -/
lemma poly_eq_sum_range_of_coeff_zero {R : Type*} [CommRing R] {p : R[X]} {r : ℕ}
    (hzero : ∀ d : ℕ, r ≤ d → p.coeff d = 0) :
    p = ∑ s ∈ Finset.range r, (p.coeff s) • (Polynomial.X : R[X]) ^ s := by
  ext d
  rw [poly_sum_smul_coeff]
  by_cases hdr : d < r
  · rw [Finset.sum_eq_single d]
    · rw [Polynomial.coeff_X_pow_self, mul_one]
    · intro s _ hsd
      rw [Polynomial.coeff_X_pow]
      split_ifs with h
      · exact False.elim (hsd h.symm)
      · exact mul_zero _
    · intro hnot
      exact False.elim (hnot (Finset.mem_range.mpr hdr))
  · rw [hzero d (by omega)]
    symm
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hsr : s < r := Finset.mem_range.mp hs
    rw [Polynomial.coeff_X_pow]
    split_ifs with h
    · omega
    · exact mul_zero _

/-- Monomial span identity `polyDegLE R n = span_R {1, X, …, X^n}`. -/
theorem polyDegLE_eq_monomial_span (R : Type*) [CommRing R] (n : ℕ) :
    polyDegLE R n =
      Submodule.span R (Set.range fun i : Fin (n + 1) ↦ (Polynomial.X : R[X]) ^ i.1) := by
  apply le_antisymm
  · intro p hp
    have hexp : p = ∑ i : Fin (n + 1), (p.coeff i.1) • (Polynomial.X : R[X]) ^ i.1 := by
      rw [Fin.sum_univ_eq_sum_range
        (fun s ↦ (p.coeff s) • (Polynomial.X : R[X]) ^ s) (n + 1)]
      exact poly_eq_sum_range_of_coeff_zero fun d hd ↦ hp d (by omega)
    rw [hexp]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ (p.coeff i.1) (Submodule.subset_span ⟨i, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩ d hd
    change ((Polynomial.X : R[X]) ^ i.1).coeff d = 0
    rw [Polynomial.coeff_X_pow]
    split_ifs with h
    · have hi := i.2
      omega
    · rfl

/-- Dimension `finrank_k (polyDegLE k n) = n + 1` over any field `k`. -/
theorem finrank_polyDegLE (k : Type*) [Field k] (n : ℕ) :
    Module.finrank k ↥(polyDegLE k n) = n + 1 := by
  rw [polyDegLE_eq_monomial_span k n,
    finrank_span_eq_card (linearIndependent_distinct_X_pow k Fin.val_injective),
    Fintype.card_fin]

/-- Two-point rational normal curve hyperplane form
`twoPointForm n a b j = (X - C a)^j * (X - C b)^{n - j}` (`Jet-extensions` Theorem 6.4,
eq. (1732)). -/
noncomputable def twoPointForm {R : Type*} [CommRing R] (n : ℕ) (a b : R)
    (j : Fin (n + 1)) : R[X] :=
  (Polynomial.X - Polynomial.C a) ^ j.1 * (Polynomial.X - Polynomial.C b) ^ (n - j.1)

/-- `twoPointForm n a b j` is monic over any commutative ring `R`. -/
theorem twoPointForm_monic {R : Type*} [CommRing R] (n : ℕ) (a b : R) (j : Fin (n + 1)) :
    (twoPointForm n a b j).Monic :=
  ((Polynomial.monic_X_sub_C a).pow j.1).mul ((Polynomial.monic_X_sub_C b).pow (n - j.1))

/-- Degree of `(X - C a)^m` over any nontrivial commutative ring `R`. -/
lemma natDegree_X_sub_C_pow {R : Type*} [CommRing R] [Nontrivial R] (a : R) :
    ∀ m : ℕ, ((Polynomial.X - Polynomial.C a : R[X]) ^ m).natDegree = m
  | 0 => by simp
  | m + 1 => by
    rw [pow_succ,
      ((Polynomial.monic_X_sub_C a).pow m).natDegree_mul (Polynomial.monic_X_sub_C a),
      natDegree_X_sub_C_pow a m, Polynomial.natDegree_X_sub_C]

/-- Over any nontrivial commutative ring `R`, `(twoPointForm n a b j).natDegree = n`. -/
theorem twoPointForm_natDegree {R : Type*} [CommRing R] [Nontrivial R]
    (n : ℕ) (a b : R) (j : Fin (n + 1)) :
    (twoPointForm n a b j).natDegree = n := by
  unfold twoPointForm
  have hm1 : ((Polynomial.X - Polynomial.C a) ^ j.1).Monic := (Polynomial.monic_X_sub_C a).pow j.1
  have hm2 : ((Polynomial.X - Polynomial.C b) ^ (n - j.1)).Monic :=
    (Polynomial.monic_X_sub_C b).pow (n - j.1)
  rw [hm1.natDegree_mul hm2, natDegree_X_sub_C_pow a j.1, natDegree_X_sub_C_pow b (n - j.1)]
  have hj := j.2
  omega

/-- Swap symmetry `twoPointForm n a b j = twoPointForm n b a ⟨n - j, _⟩`. -/
theorem twoPointForm_symm {R : Type*} [CommRing R] (n : ℕ) (a b : R) (j : Fin (n + 1)) :
    twoPointForm n a b j = twoPointForm n b a ⟨n - j.1, by omega⟩ := by
  unfold twoPointForm
  dsimp only
  have hsub : n - (n - j.1) = j.1 := by
    have hj := j.2
    omega
  rw [hsub, mul_comm]

/-- **Exact Vanishing Order `j` at `a` (`Jet-extensions` Theorem 6.4, line 1732):**
Over any integral domain `R` with `a ≠ b`, `(X - C a)^j` divides `twoPointForm n a b j`, while
`(X - C a)^{j + 1}` does not. -/
theorem twoPointForm_exact_vanishing_at_left {R : Type*} [CommRing R] [IsDomain R]
    (n : ℕ) {a b : R} (hab : a ≠ b) (j : Fin (n + 1)) :
    (Polynomial.X - Polynomial.C a) ^ j.1 ∣ twoPointForm n a b j ∧
      ¬ ((Polynomial.X - Polynomial.C a) ^ (j.1 + 1) ∣ twoPointForm n a b j) := by
  unfold twoPointForm
  refine ⟨dvd_mul_right _ _, ?_⟩
  rw [pow_succ]
  intro hdiv
  have hpow_ne : ((Polynomial.X - Polynomial.C a : R[X]) ^ j.1) ≠ 0 :=
    ((Polynomial.monic_X_sub_C a).pow j.1).ne_zero
  have hlin_dvd : (Polynomial.X - Polynomial.C a : R[X]) ∣
      (Polynomial.X - Polynomial.C b) ^ (n - j.1) :=
    (mul_dvd_mul_iff_left hpow_ne).mp hdiv
  rcases hlin_dvd with ⟨q, hq⟩
  have heval := congr_arg (Polynomial.eval a) hq
  simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_mul, sub_self, zero_mul] at heval
  exact pow_ne_zero (n - j.1) (sub_ne_zero.mpr hab) heval

/-- **Exact Vanishing Order `n - j` at `b` (`Jet-extensions` Theorem 6.4, line 1732):**
Over any integral domain `R` with `a ≠ b`, `(X - C b)^{n - j}` divides `twoPointForm n a b j`,
while `(X - C b)^{n - j + 1}` does not. -/
theorem twoPointForm_exact_vanishing_at_right {R : Type*} [CommRing R] [IsDomain R]
    (n : ℕ) {a b : R} (hab : a ≠ b) (j : Fin (n + 1)) :
    (Polynomial.X - Polynomial.C b) ^ (n - j.1) ∣ twoPointForm n a b j ∧
      ¬ ((Polynomial.X - Polynomial.C b) ^ (n - j.1 + 1) ∣ twoPointForm n a b j) := by
  rw [twoPointForm_symm n a b j]
  exact twoPointForm_exact_vanishing_at_left n hab.symm ⟨n - j.1, by omega⟩

/-- **Single-Pair Linear Independence of `twoPointForm n a b`:**
Over any integral domain `R`, if `a ≠ b`, then `{twoPointForm n a b j | 0 ≤ j ≤ n}` is
`R`-linearly independent. -/
theorem linearIndependent_twoPointForm {R : Type*} [CommRing R] [IsDomain R]
    (n : ℕ) {a b : R} (hab : a ≠ b) :
    LinearIndependent R (twoPointForm n a b) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hasc : ∀ s : ℕ, ∀ j : Fin (n + 1), j.1 < s → c j = 0 := by
    intro s
    induction s with
    | zero =>
      intro j hj
      omega
    | succ s ih =>
      intro j hj
      by_cases hprev : j.1 < s
      · exact ih j hprev
      · have hjs : j.1 = s := by omega
        have hsum_rest : (Polynomial.X - Polynomial.C a : R[X]) ^ (j.1 + 1) ∣
            ∑ u ∈ Finset.univ.erase j, c u • twoPointForm n a b u := by
          refine Finset.dvd_sum fun u hu ↦ ?_
          have huj : u ≠ j := (Finset.mem_erase.mp hu).1
          by_cases hlt : u.1 < j.1
          · rw [ih u (by omega), zero_smul]
            exact dvd_zero _
          · have hge : j.1 + 1 ≤ u.1 := by
              have hne_val : u.1 ≠ j.1 := fun h ↦ huj (Fin.ext h)
              omega
            rw [Polynomial.smul_eq_C_mul]
            refine dvd_mul_of_dvd_right ?_ _
            exact (pow_dvd_pow (Polynomial.X - Polynomial.C a) hge).trans (dvd_mul_right _ _)
        have hsplit : c j • twoPointForm n a b j +
              ∑ u ∈ Finset.univ.erase j, c u • twoPointForm n a b u = 0 := by
          rw [Finset.add_sum_erase Finset.univ (fun u ↦ c u • twoPointForm n a b u)
            (Finset.mem_univ j), hc]
        have heq_neg : c j • twoPointForm n a b j =
            - (∑ u ∈ Finset.univ.erase j, c u • twoPointForm n a b u) :=
          eq_neg_of_add_eq_zero_left hsplit
        have hdvd_cj : (Polynomial.X - Polynomial.C a : R[X]) ^ (j.1 + 1) ∣
            c j • twoPointForm n a b j := by
          rw [heq_neg]
          exact dvd_neg.mpr hsum_rest
        have hpow_ne : ((Polynomial.X - Polynomial.C a : R[X]) ^ j.1) ≠ 0 :=
          ((Polynomial.monic_X_sub_C a).pow j.1).ne_zero
        have hmul_eq : c j • twoPointForm n a b j =
            (Polynomial.X - Polynomial.C a) ^ j.1 *
              (Polynomial.C (c j) * (Polynomial.X - Polynomial.C b) ^ (n - j.1)) := by
          unfold twoPointForm
          rw [Polynomial.smul_eq_C_mul]
          ring
        rw [pow_succ, hmul_eq] at hdvd_cj
        have hlin_dvd : (Polynomial.X - Polynomial.C a : R[X]) ∣
            Polynomial.C (c j) * (Polynomial.X - Polynomial.C b) ^ (n - j.1) :=
          (mul_dvd_mul_iff_left hpow_ne).mp hdvd_cj
        rcases hlin_dvd with ⟨q, hq⟩
        have heval := congr_arg (Polynomial.eval a) hq
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_sub, Polynomial.eval_X, sub_self, zero_mul] at heval
        exact (mul_eq_zero.mp heval).resolve_right (pow_ne_zero (n - j.1) (sub_ne_zero.mpr hab))
  intro j
  exact hasc (n + 1) j j.2

/-- **Span of `twoPointForm n a b` Equals `polyDegLE k n`:**
Over any field `k`, for `a ≠ b`, `{twoPointForm n a b j | 0 ≤ j ≤ n}` is a `k`-basis of
`{p ∈ k[X] | p.natDegree ≤ n}`. -/
theorem span_twoPointForm_eq_polyDegLE (k : Type*) [Field k] (n : ℕ) {a b : k} (hab : a ≠ b) :
    Submodule.span k (Set.range (twoPointForm n a b)) = polyDegLE k n ∧
      ∀ p : k[X], p ∈ Submodule.span k (Set.range (twoPointForm n a b)) ↔ p.natDegree ≤ n := by
  have hsub : Submodule.span k (Set.range (twoPointForm n a b)) ≤ polyDegLE k n := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, mem_polyDegLE_iff_natDegree_le, twoPointForm_natDegree n a b j]
  have hdim : Module.finrank k ↥(Submodule.span k (Set.range (twoPointForm n a b))) =
      Module.finrank k ↥(polyDegLE k n) := by
    rw [finrank_span_eq_card (linearIndependent_twoPointForm n hab), Fintype.card_fin,
      finrank_polyDegLE k n]
  have : FiniteDimensional k ↥(polyDegLE k n) := by
    rw [polyDegLE_eq_monomial_span k n]
    exact FiniteDimensional.span_of_finite k (Set.finite_range _)
  have heq : Submodule.span k (Set.range (twoPointForm n a b)) = polyDegLE k n :=
    Submodule.eq_of_le_of_finrank_eq hsub hdim
  exact ⟨heq, fun p ↦ by rw [heq, mem_polyDegLE_iff_natDegree_le]⟩

/-- Falling-factorial polynomial `∏_{i < l} (X - C i)` over `R[X]`. -/
noncomputable def descFactorialPoly (R : Type*) [CommRing R] (l : ℕ) : R[X] :=
  ∏ i ∈ Finset.range l, (Polynomial.X - Polynomial.C (i : R))

/-- Coefficient bounds of `descFactorialPoly R l`: leading coefficient `coeff l = 1` and
`coeff s = 0` for all `s > l`. -/
lemma descFactorialPoly_coeff_top_and_above (R : Type*) [CommRing R] :
    ∀ l : ℕ, (descFactorialPoly R l).coeff l = 1 ∧
      ∀ s : ℕ, l < s → (descFactorialPoly R l).coeff s = 0
  | 0 => by
    unfold descFactorialPoly
    rw [Finset.prod_range_zero]
    refine ⟨by simp, fun s hs ↦ ?_⟩
    rw [Polynomial.coeff_one]
    split_ifs with h
    · omega
    · rfl
  | l + 1 => by
    rcases descFactorialPoly_coeff_top_and_above R l with ⟨htop, habove⟩
    have hstep : descFactorialPoly R (l + 1) =
        descFactorialPoly R l * Polynomial.X -
          Polynomial.C (l : R) * descFactorialPoly R l := by
      unfold descFactorialPoly
      rw [Finset.prod_range_succ]
      ring
    rw [hstep]
    refine ⟨?_, fun s hs ↦ ?_⟩
    · rw [Polynomial.coeff_sub, Polynomial.coeff_mul_X, Polynomial.coeff_C_mul, htop,
        habove (l + 1) (Nat.lt_succ_self l), mul_zero, sub_zero]
    · cases s with
      | zero => omega
      | succ t =>
        rw [Polynomial.coeff_sub, Polynomial.coeff_mul_X, Polynomial.coeff_C_mul,
          habove t (by omega), habove (t + 1) (by omega), mul_zero, sub_self]

/-- Natural evaluation of `descFactorialPoly R l` at `(m : R)` equals `binom(m, l) * l!`. -/
theorem descFactorialPoly_eval_nat (R : Type*) [CommRing R] (m : ℕ) :
    ∀ l : ℕ, (descFactorialPoly R l).eval (m : R) =
      (Nat.choose m l : R) * (l.factorial : R)
  | 0 => by
    unfold descFactorialPoly
    simp
  | l + 1 => by
    have hstep : descFactorialPoly R (l + 1) =
        descFactorialPoly R l * (Polynomial.X - Polynomial.C (l : R)) := by
      unfold descFactorialPoly
      exact Finset.prod_range_succ _ l
    rw [hstep, Polynomial.eval_mul, descFactorialPoly_eval_nat R m l, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C]
    by_cases hlm : l ≤ m
    · have hsub_cast : (m : R) - (l : R) = ((m - l : ℕ) : R) := (Nat.cast_sub hlm).symm
      have hchoose : (Nat.choose m (l + 1) : R) * ((l + 1 : ℕ) : R) =
          (Nat.choose m l : R) * ((m - l : ℕ) : R) := by
        have hnat := congr_arg (Nat.cast (R := R)) (Nat.choose_succ_right_eq m l)
        simpa only [Nat.cast_mul] using hnat
      rw [hsub_cast, Nat.factorial_succ, Nat.cast_mul]
      calc (Nat.choose m l : R) * (l.factorial : R) * ((m - l : ℕ) : R)
          = ((Nat.choose m l : R) * ((m - l : ℕ) : R)) * (l.factorial : R) := by ring
        _ = ((Nat.choose m (l + 1) : R) * ((l + 1 : ℕ) : R)) * (l.factorial : R) := by
          rw [hchoose]
        _ = (Nat.choose m (l + 1) : R) * (((l + 1 : ℕ) : R) * (l.factorial : R)) := by ring
    · have hc1 : Nat.choose m l = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have hc2 : Nat.choose m (l + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [hc1, hc2]

/-- Binomial Taylor-wedge matrix `(u, l) ↦ binom(n - j_u, l)` (`0 ≤ u, l < r`) from the general-
position proof of `Jet-extensions` Theorem 6.4 (line 1740). -/
def binomTaylorMatrix (R : Type*) [CommRing R] {r : ℕ} (n : ℕ) (j : Fin r → ℕ) :
    Matrix (Fin r) (Fin r) R :=
  Matrix.of fun u l ↦ (Nat.choose (n - j u) l.1 : R)

/-- Evaluation of a finite sum of polynomials at a point `x : R`. -/
lemma poly_eval_finset_sum {R ι : Type*} [CommRing R] (s : Finset ι)
    (p : ι → R[X]) (x : R) :
    (∑ u ∈ s, p u).eval x = ∑ u ∈ s, (p u).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Polynomial.eval_add, ih, Finset.sum_insert ha]

/-- **Binomial-Vandermonde Taylor-Wedge Determinant Identity (`Jet-extensions` Theorem 6.4,
line 1740):**
Over any commutative ring `R`,
`det_{0 ≤ u, l < r} (binom(n - j_u, l)) * ∏_{l < r} l! = det(Vandermonde(n - j_u))`. -/
theorem binomTaylorMatrix_det_mul_superfactorial (R : Type*) [CommRing R] {r : ℕ}
    (n : ℕ) (j : Fin r → ℕ) :
    (binomTaylorMatrix R n j).det * (∏ l : Fin r, (l.1.factorial : R)) =
      (Matrix.vandermonde fun u : Fin r ↦ ((n - j u : ℕ) : R)).det := by
  let U : Matrix (Fin r) (Fin r) R :=
    Matrix.of fun s l ↦ (descFactorialPoly R l.1).coeff s.1
  have hU_upper : U.IsUpperTriangular := by
    intro s l hls
    have hlt : l.1 < s.1 := hls
    exact (descFactorialPoly_coeff_top_and_above R l.1).2 s.1 hlt
  have hU_det : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hU_upper]
    refine Finset.prod_eq_one fun l _ ↦ ?_
    exact (descFactorialPoly_coeff_top_and_above R l.1).1
  have hmat : (Matrix.vandermonde fun u : Fin r ↦ ((n - j u : ℕ) : R)) * U =
      binomTaylorMatrix R n j * Matrix.diagonal (fun l : Fin r ↦ (l.1.factorial : R)) := by
    ext u l
    rw [Matrix.mul_diagonal]
    simp only [Matrix.mul_apply, Matrix.vandermonde, U, binomTaylorMatrix, Matrix.of_apply]
    have hpoly := poly_eq_sum_range_of_coeff_zero (p := descFactorialPoly R l.1) (r := r)
      fun d hd ↦ (descFactorialPoly_coeff_top_and_above R l.1).2 d (lt_of_lt_of_le l.2 hd)
    have heval := congr_arg (Polynomial.eval ((n - j u : ℕ) : R)) hpoly
    rw [descFactorialPoly_eval_nat R (n - j u) l.1] at heval
    rw [heval, poly_eval_finset_sum]
    rw [Fin.sum_univ_eq_sum_range
      (fun s ↦ ((n - j u : ℕ) : R) ^ s * (descFactorialPoly R l.1).coeff s) r]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Polynomial.smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
  have hdet := congr_arg Matrix.det hmat
  rw [Matrix.det_mul, hU_det, mul_one, Matrix.det_mul, Matrix.det_diagonal] at hdet
  exact hdet.symm

/-- **Nonvanishing of the Binomial-Vandermonde Taylor-Wedge Determinant (`Jet-extensions`
Theorem 6.4, line 1740):**
Over any field `k` of characteristic zero, for strictly increasing `j : Fin r → ℕ` with
`∀ u, j u ≤ n`, `det_{0 ≤ u, l < r} (binom(n - j_u, l)) ≠ 0`. -/
theorem binomTaylorMatrix_det_ne_zero (k : Type*) [Field k] [CharZero k] {r : ℕ}
    (n : ℕ) {j : Fin r → ℕ} (hj : StrictMono j) (hjn : ∀ u : Fin r, j u ≤ n) :
    (binomTaylorMatrix k n j).det ≠ 0 := by
  have hinj : Function.Injective (fun u : Fin r ↦ ((n - j u : ℕ) : k)) := by
    intro u₁ u₂ heq
    have hnat : n - j u₁ = n - j u₂ := Nat.cast_injective heq
    have h1 := hjn u₁
    have h2 := hjn u₂
    have hjeq : j u₁ = j u₂ := by omega
    exact hj.injective hjeq
  have hvand : (Matrix.vandermonde fun u : Fin r ↦ ((n - j u : ℕ) : k)).det ≠ 0 :=
    (Matrix.det_vandermonde_ne_zero_iff).mpr hinj
  rw [← binomTaylorMatrix_det_mul_superfactorial k n j] at hvand
  exact left_ne_zero_of_mul hvand

/-- Exact `(X - C a)`-Taylor expansion of `twoPointForm n a (a + ε) j`
(`Jet-extensions` Theorem 6.4, line 1736). -/
theorem twoPointForm_taylor_shift_eq {R : Type*} [CommRing R] (n : ℕ) (a ε : R)
    (j : Fin (n + 1)) :
    twoPointForm n a (a + ε) j =
      ∑ l ∈ Finset.range (n - j.1 + 1),
        Polynomial.C ((-ε) ^ l * (Nat.choose (n - j.1) l : R)) *
          (Polynomial.X - Polynomial.C a) ^ (n - l) := by
  unfold twoPointForm
  have hrew : (Polynomial.X - Polynomial.C (a + ε) : R[X]) =
      (Polynomial.X - Polynomial.C a) + Polynomial.C (-ε) := by
    simp [map_add, map_neg]
    ring
  rw [hrew, add_pow]
  rw [Finset.mul_sum]
  have hrev := Finset.sum_range_reflect
    (fun m ↦ (Polynomial.X - Polynomial.C a) ^ j.1 *
      ((Polynomial.X - Polynomial.C a) ^ m * Polynomial.C (-ε) ^ (n - j.1 - m) *
        (Nat.choose (n - j.1) m : R[X])))
    (n - j.1 + 1)
  rw [← hrev]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hle : l ≤ n - j.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  have hj_le : j.1 ≤ n := Nat.le_of_lt_succ j.2
  have h1 : n - j.1 + 1 - 1 - l = n - j.1 - l := by omega
  have h2 : n - j.1 - (n - j.1 - l) = l := by omega
  have h3 : j.1 + (n - j.1 - l) = n - l := by omega
  rw [h1, h2, Nat.choose_symm hle]
  calc (Polynomial.X - Polynomial.C a) ^ j.1 *
        ((Polynomial.X - Polynomial.C a) ^ (n - j.1 - l) * Polynomial.C (-ε) ^ l *
          (Nat.choose (n - j.1) l : R[X]))
      = (Polynomial.C (-ε) ^ l * Polynomial.C (Nat.choose (n - j.1) l : R)) *
          ((Polynomial.X - Polynomial.C a) ^ j.1 *
            (Polynomial.X - Polynomial.C a) ^ (n - j.1 - l)) := by
        simp only [Polynomial.C_eq_natCast]
        ring
    _ = Polynomial.C ((-ε) ^ l * (Nat.choose (n - j.1) l : R)) *
          (Polynomial.X - Polynomial.C a) ^ (n - l) := by
        rw [← Polynomial.C_pow, ← Polynomial.C_mul, ← pow_add, h3]

/-- Leading `r × r` Taylor-wedge coefficient matrix `(-ε)^l * binom(n - j_u, l)` of `r` chosen
forms from `(a, a + ε)` (`Jet-extensions` Theorem 6.4, lines 1736–1741). -/
def twoPointTaylorMinorMatrix (R : Type*) [CommRing R] {r : ℕ} (n : ℕ) (ε : R)
    (j : Fin r → ℕ) : Matrix (Fin r) (Fin r) R :=
  Matrix.of fun u l ↦ (-ε) ^ l.1 * (Nat.choose (n - j u) l.1 : R)

/-- Determinant of `twoPointTaylorMinorMatrix R n ε j` extracts the lowest power
`(-ε)^{binom(r, 2)}` times `(binomTaylorMatrix R n j).det`. -/
theorem twoPointTaylorMinorMatrix_det_eq (R : Type*) [CommRing R] {r : ℕ}
    (n : ℕ) (ε : R) (j : Fin r → ℕ) :
    (twoPointTaylorMinorMatrix R n ε j).det =
      (-ε) ^ (Nat.choose r 2) * (binomTaylorMatrix R n j).det := by
  have hmat : twoPointTaylorMinorMatrix R n ε j =
      binomTaylorMatrix R n j * Matrix.diagonal (fun l : Fin r ↦ (-ε) ^ l.1) := by
    ext u l
    rw [Matrix.mul_diagonal]
    simp [twoPointTaylorMinorMatrix, binomTaylorMatrix, mul_comm]
  rw [hmat, Matrix.det_mul, Matrix.det_diagonal, Finset.prod_pow_eq_pow_sum]
  have hsum : (∑ l : Fin r, l.1) = Nat.choose r 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun l ↦ l) r, sum_range_id_eq_choose r]
  rw [hsum, mul_comm]

/-- Nonvanishing of `(twoPointTaylorMinorMatrix k n ε j).det` for `ε ≠ 0` in characteristic zero. -/
theorem twoPointTaylorMinorMatrix_det_ne_zero (k : Type*) [Field k] [CharZero k] {r : ℕ}
    (n : ℕ) {ε : k} (hε : ε ≠ 0) {j : Fin r → ℕ} (hj : StrictMono j)
    (hjn : ∀ u : Fin r, j u ≤ n) :
    (twoPointTaylorMinorMatrix k n ε j).det ≠ 0 := by
  rw [twoPointTaylorMinorMatrix_det_eq]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr hε))
    (binomTaylorMatrix_det_ne_zero k n hj hjn)

/-- **Arbitrary-Dimension Rational Normal Curve Capacity Optimality (`Jet-extensions` Theorem 6.4,
lines 1720–1750):**
For every projective dimension `n ≥ 1` (both odd and even) and every pair count `k ≥ 2`,
`q = k * (n + 1)` hyperplanes meeting the degree-`n` rational normal curve (`g = 0`) in
`|S| = 2 * k` points achieve `(q - n - 1) * n = binom(n + 1, 2) * (|S| - 2) > 0`. -/
theorem extremal_rnc_capacity_attainment {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) :
    let q : ℕ := k * (n + 1)
    let cardS : ℕ := 2 * k
    logJetCapacity q n n = Nat.choose (n + 1) 2 * (cardS - 2) ∧
      ((q : ℤ) - (n : ℤ) - 1) * (n : ℤ) =
        (Nat.choose (n + 1) 2 : ℤ) * (2 * (0 : ℤ) - 2 + (cardS : ℤ)) ∧
      0 < Nat.choose (n + 1) 2 * (cardS - 2) := by
  dsimp only
  have hchoose : 2 * Nat.choose (n + 1) 2 = (n + 1) * n := by
    clear hn
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Nat.choose_succ_succ (m + 1) 1, Nat.choose_one_right]
      linarith
  have hcap_eq : (k * (n + 1) - n - 1) * n = Nat.choose (n + 1) 2 * (2 * k - 2) := by
    have hq_sub : k * (n + 1) - n - 1 = (k - 1) * (n + 1) := by
      have h1 : k * (n + 1) - n - 1 = k * (n + 1) - (n + 1) := Nat.sub_sub _ n 1
      rw [h1, Nat.sub_mul, one_mul]
    have hS_sub : 2 * k - 2 = 2 * (k - 1) := by omega
    rw [hq_sub, hS_sub]
    calc (k - 1) * (n + 1) * n
        = (k - 1) * ((n + 1) * n) := by ring
      _ = (k - 1) * (2 * Nat.choose (n + 1) 2) := by rw [← hchoose]
      _ = Nat.choose (n + 1) 2 * (2 * (k - 1)) := by ring
  refine ⟨hcap_eq, ?_, ?_⟩
  · have hcast : (((k * (n + 1) : ℕ) : ℤ) - (n : ℤ) - 1) * (n : ℤ) =
        ((Nat.choose (n + 1) 2 * (2 * k - 2) : ℕ) : ℤ) := by
      have hsub : k * (n + 1) - n - 1 = k * (n + 1) - (n + 1) := Nat.sub_sub _ n 1
      have hle : n + 1 ≤ k * (n + 1) := Nat.le_mul_of_pos_left (n + 1) (by omega)
      rw [← hcap_eq, hsub, Nat.cast_mul (k * (n + 1) - (n + 1)) n, Nat.cast_sub hle]
      push_cast
      ring
    rw [hcast, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ 2 * k)]
    push_cast
    ring
  · have hpos_c : 0 < Nat.choose (n + 1) 2 := Nat.choose_pos (by omega : 2 ≤ n + 1)
    have hpos_s : 0 < 2 * k - 2 := by omega
    exact Nat.mul_pos hpos_c hpos_s

/-- Explicit `q = 6` degree-`2` forms in even dimension `n = 2` (`ℙ²`) constructed from the two
disjoint pairs `(0, 1)` and `(2, 4)` via Theorem 6.4 (`k = 2`, `|S| = 4`, capacity `= 6`). -/
noncomputable def evenDimSixForms (R : Type*) [CommRing R] : Fin 6 → R[X]
  | 0 => twoPointForm 2 0 1 0
  | 1 => twoPointForm 2 0 1 1
  | 2 => twoPointForm 2 0 1 2
  | 3 => twoPointForm 2 2 4 0
  | 4 => twoPointForm 2 2 4 1
  | 5 => twoPointForm 2 2 4 2

/-- Explicit `6 × 3` monomial coefficient table `(coeff 0, coeff 1, coeff 2)` of
`evenDimSixForms`. -/
def evenDimSixTable (R : Type*) [CommRing R] : Fin 6 → Fin 3 → R
  | 0, 0 => 1
  | 0, 1 => -2
  | 0, 2 => 1
  | 1, 0 => 0
  | 1, 1 => -1
  | 1, 2 => 1
  | 2, 0 => 0
  | 2, 1 => 0
  | 2, 2 => 1
  | 3, 0 => 16
  | 3, 1 => -8
  | 3, 2 => 1
  | 4, 0 => 8
  | 4, 1 => -6
  | 4, 2 => 1
  | 5, 0 => 4
  | 5, 1 => -4
  | 5, 2 => 1

/-- Every entry `(evenDimSixForms R u).coeff d` matches `evenDimSixTable R u d`. -/
lemma evenDimSixForms_coeff_eq (R : Type*) [CommRing R] (u : Fin 6) (d : Fin 3) :
    (evenDimSixForms R u).coeff d.1 = evenDimSixTable R u d := by
  have hexp : evenDimSixForms R u =
      ∑ v : Fin 3, (evenDimSixTable R u v) • (Polynomial.X : R[X]) ^ v.1 := by
    rcases u with ⟨u, hu⟩
    interval_cases u <;>
      · rw [Fin.sum_univ_three]
        dsimp [evenDimSixForms, twoPointForm, evenDimSixTable]
        simp only [Polynomial.smul_eq_C_mul, map_zero, map_one, map_neg, map_ofNat]
        ring
  rw [hexp, poly_sum_smul_coeff, Finset.sum_eq_single d]
  · rw [Polynomial.coeff_X_pow_self, mul_one]
  · intro v _ hvd
    rw [Polynomial.coeff_X_pow]
    split_ifs with h
    · exact False.elim (hvd (Fin.ext h.symm))
    · exact mul_zero _
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ d))

/-- Cast compatibility of `evenDimSixTable` from `ℤ` to any ring `R`. -/
lemma evenDimSixTable_intCast (R : Type*) [CommRing R] (idx : Fin 6) (d : Fin 3) :
    ((evenDimSixTable ℤ idx d : ℤ) : R) = evenDimSixTable R idx d := by
  rcases idx with ⟨u, hu⟩
  rcases d with ⟨v, hv⟩
  interval_cases u <;> interval_cases v <;> simp [evenDimSixTable]

/-- `3 × 3` monomial-coefficient minor matrix of any triple `(i₀, i₁, i₂)` of forms from
`evenDimSixForms R`. -/
noncomputable def evenDimSixMinorMatrix (R : Type*) [CommRing R] (i₀ i₁ i₂ : Fin 6) :
    Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun u d ↦ (evenDimSixForms R (![i₀, i₁, i₂] u)).coeff d.1

/-- Explicit table representation of `evenDimSixMinorMatrix R i₀ i₁ i₂`. -/
lemma evenDimSixMinorMatrix_eq_table (R : Type*) [CommRing R] (i₀ i₁ i₂ : Fin 6) :
    evenDimSixMinorMatrix R i₀ i₁ i₂ =
      Matrix.of fun u d ↦ evenDimSixTable R (![i₀, i₁, i₂] u) d := by
  ext u d
  exact evenDimSixForms_coeff_eq R (![i₀, i₁, i₂] u) d

/-- **All `binom(6, 3) = 20` Ordered `3 × 3` Minors Are Strictly Negative in Even Dimension
`n = 2`:**
For the `q = 6` forms from pairs `(0, 1)` and `(2, 4)` in `ℙ²`, every ordered triple
`i₀ < i₁ < i₂` has `(evenDimSixMinorMatrix ℤ i₀ i₁ i₂).det ≤ -1`. -/
theorem evenDimSixMinorMatrix_det_ordered_neg {i₀ i₁ i₂ : Fin 6}
    (h01 : i₀ < i₁) (h12 : i₁ < i₂) :
    (evenDimSixMinorMatrix ℤ i₀ i₁ i₂).det ≤ -1 := by
  rw [evenDimSixMinorMatrix_eq_table]
  rcases i₀ with ⟨a, ha⟩
  rcases i₁ with ⟨b, hb⟩
  rcases i₂ with ⟨c, hc⟩
  have hab : a < b := h01
  have hbc : b < c := h12
  interval_cases a <;> interval_cases b <;> interval_cases c <;>
    first
    | omega
    | (rw [Matrix.det_fin_three]; norm_num [evenDimSixTable])

/-- **General Position of All `20` `3`-Subsets (`120` Ordered Distinct Triples) in Even Dimension
`n = 2`:**
Over any field `k` of characteristic zero, `(evenDimSixMinorMatrix k i₀ i₁ i₂).det ≠ 0` and the
three polynomials `![evenDimSixForms k i₀, evenDimSixForms k i₁, evenDimSixForms k i₂]` are
`k`-linearly independent for every pairwise-distinct triple `(i₀, i₁, i₂)` in `Fin 6`. -/
theorem evenDimSixForms_general_position (k : Type*) [Field k] [CharZero k]
    {i₀ i₁ i₂ : Fin 6} (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂) :
    (evenDimSixMinorMatrix k i₀ i₁ i₂).det ≠ 0 ∧
      LinearIndependent k ![evenDimSixForms k i₀, evenDimSixForms k i₁, evenDimSixForms k i₂] := by
  classical
  have hinj_idx : Function.Injective ![i₀, i₁, i₂] := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  let S : Finset (Fin 6) := ({i₀, i₁, i₂} : Finset (Fin 6))
  have hS_card : S.card = 3 := by
    have hnot1 : i₀ ∉ ({i₁, i₂} : Finset (Fin 6)) := by simp [h01, h02]
    have hnot2 : i₁ ∉ ({i₂} : Finset (Fin 6)) := by simp [h12]
    change (insert i₀ (insert i₁ ({i₂} : Finset (Fin 6)))).card = 3
    rw [Finset.card_insert_of_notMem hnot1, Finset.card_insert_of_notMem hnot2,
      Finset.card_singleton]
  let emb := S.orderEmbOfFin hS_card
  have hemb_lt01 : emb 0 < emb 1 := emb.strictMono (by norm_num : (0 : Fin 3) < 1)
  have hemb_lt12 : emb 1 < emb 2 := emb.strictMono (by norm_num : (1 : Fin 3) < 2)
  have hord_neg : (evenDimSixMinorMatrix ℤ (emb 0) (emb 1) (emb 2)).det ≤ -1 :=
    evenDimSixMinorMatrix_det_ordered_neg hemb_lt01 hemb_lt12
  have hsurj : ∀ u : Fin 3, ∃ v : Fin 3, ![emb 0, emb 1, emb 2] v = ![i₀, i₁, i₂] u := by
    intro u
    have hmem : (![i₀, i₁, i₂] u) ∈ S := by
      fin_cases u <;> simp [S]
    have hrange : (![i₀, i₁, i₂] u) ∈ Set.range emb := by
      rw [Finset.range_orderEmbOfFin]
      exact hmem
    rcases hrange with ⟨v, hv⟩
    refine ⟨v, ?_⟩
    fin_cases v <;> simpa using hv
  choose σ_fun hσ_fun using hsurj
  have hσ_inj : Function.Injective σ_fun := by
    intro u₁ u₂ heq
    apply hinj_idx
    rw [← hσ_fun u₁, ← hσ_fun u₂, heq]
  let σ : Equiv.Perm (Fin 3) := Equiv.ofBijective σ_fun (Finite.injective_iff_bijective.mp hσ_inj)
  have hsubmat : evenDimSixMinorMatrix ℤ i₀ i₁ i₂ =
      (evenDimSixMinorMatrix ℤ (emb 0) (emb 1) (emb 2)).submatrix σ id := by
    ext u d
    simp only [evenDimSixMinorMatrix, Matrix.submatrix_apply, Matrix.of_apply, id_eq]
    have hσu : σ u = σ_fun u := rfl
    rw [hσu, hσ_fun u]
  have hdet_int_ne : (evenDimSixMinorMatrix ℤ i₀ i₁ i₂).det ≠ 0 := by
    rw [hsubmat, Matrix.det_permute]
    have hsign_ne : ((Equiv.Perm.sign σ : ℤˣ) : ℤ) ≠ 0 := Units.ne_zero _
    exact mul_ne_zero hsign_ne (by omega)
  have hmap_k : (Int.castRingHom k).mapMatrix (evenDimSixMinorMatrix ℤ i₀ i₁ i₂) =
      evenDimSixMinorMatrix k i₀ i₁ i₂ := by
    ext u d
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, evenDimSixMinorMatrix_eq_table,
      evenDimSixMinorMatrix_eq_table]
    simp only [Matrix.of_apply, Int.coe_castRingHom]
    exact evenDimSixTable_intCast k (![i₀, i₁, i₂] u) d
  have hdet_k : (evenDimSixMinorMatrix k i₀ i₁ i₂).det =
      ((evenDimSixMinorMatrix ℤ i₀ i₁ i₂).det : k) := by
    rw [← hmap_k, ← (Int.castRingHom k).map_det]
    rfl
  have hdet_k_ne : (evenDimSixMinorMatrix k i₀ i₁ i₂).det ≠ 0 := by
    rw [hdet_k]
    exact Int.cast_ne_zero.mpr hdet_int_ne
  refine ⟨hdet_k_ne, ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hvec : (evenDimSixMinorMatrix k i₀ i₁ i₂)ᵀ.mulVec c = 0 := by
    ext d
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, evenDimSixMinorMatrix,
      Matrix.of_apply, Pi.zero_apply]
    have hcd := congr_arg (fun p : k[X] ↦ p.coeff d.1) hc
    rw [poly_sum_smul_coeff, Polynomial.coeff_zero] at hcd
    rw [← hcd]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hu_eq : ![evenDimSixForms k i₀, evenDimSixForms k i₁, evenDimSixForms k i₂] u =
        evenDimSixForms k (![i₀, i₁, i₂] u) := by
      fin_cases u <;> rfl
    rw [hu_eq, mul_comm]
  have hdetT : (evenDimSixMinorMatrix k i₀ i₁ i₂)ᵀ.det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact hdet_k_ne
  intro i
  have hadj := congr_arg ((evenDimSixMinorMatrix k i₀ i₁ i₂)ᵀ.adjugate.mulVec) hvec
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_zero] at hadj
  have hi := congr_fun hadj i
  simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi
  exact (mul_eq_zero.mp hi).resolve_left hdetT

end ExtremalRationalNormalCurves

section BrowkinBrzezinskiPlaneCurve

/-- First coordinate `X₀(t) = - (t^N)^3` of the Browkin–Brzeziński plane curve
(`Jet-extensions` §6.3, eq. (1775)). -/
noncomputable def bbCoord0 (R : Type*) [CommRing R] (N : ℕ) : R[X] :=
  - ((Polynomial.X : R[X]) ^ N) ^ 3

/-- Second coordinate `X₁(t) = 3 * t^N * (t^N - 1)` of the Browkin–Brzeziński plane curve
(`Jet-extensions` §6.3, eq. (1775)). -/
noncomputable def bbCoord1 (R : Type*) [CommRing R] (N : ℕ) : R[X] :=
  3 * (Polynomial.X : R[X]) ^ N * ((Polynomial.X : R[X]) ^ N - 1)

/-- Third coordinate `X₂(t) = 1` of the Browkin–Brzeziński plane curve (`eq. (1775)`). -/
noncomputable def bbCoord2 (R : Type*) [CommRing R] (_N : ℕ) : R[X] :=
  1

/-- Coordinate triple `![X₀, X₁, X₂]` of the Browkin–Brzeziński map `ℙ¹ → ℙ²`. -/
noncomputable def bbCoords (R : Type*) [CommRing R] (N : ℕ) : Fin 3 → R[X] :=
  ![bbCoord0 R N, bbCoord1 R N, bbCoord2 R N]

/-- **Browkin–Brzeziński Four-Line Cube Sum Identity (`Jet-extensions` eq. (1775)):**
`X₀(t) + X₁(t) + X₂(t) = (1 - t^N)^3` over any commutative ring `R`. -/
theorem bbCoord_sum_eq_cube (R : Type*) [CommRing R] (N : ℕ) :
    bbCoord0 R N + bbCoord1 R N + bbCoord2 R N = (1 - (Polynomial.X : R[X]) ^ N) ^ 3 := by
  unfold bbCoord0 bbCoord1 bbCoord2
  ring

/-- The Browkin–Brzeziński parametrization lies on the exceptional plane cubic
`X₁^3 = 27 * X₀ * X₂ * (X₀ + X₁ + X₂)`. -/
theorem bbCoord_lies_on_exceptional_cubic (R : Type*) [CommRing R] (N : ℕ) :
    (bbCoord1 R N) ^ 3 =
      27 * bbCoord0 R N * bbCoord2 R N * (bbCoord0 R N + bbCoord1 R N + bbCoord2 R N) := by
  unfold bbCoord0 bbCoord1 bbCoord2
  ring

/-- **Linear Nondegeneracy of the Browkin–Brzeziński Plane Curve (`Jet-extensions` line 1770):**
Over any field `k` of characteristic zero, `X₀, X₁, X₂` are `k`-linearly independent for every
`N ≥ 1`. -/
theorem linearIndependent_bbCoords (k : Type*) [Field k] [CharZero k] {N : ℕ} (hN : 1 ≤ N) :
    LinearIndependent k (bbCoords k N) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h1 : bbCoord0 k N = - (Polynomial.X : k[X]) ^ (3 * N) := by
    unfold bbCoord0
    rw [← pow_mul, mul_comm]
  have h2 : bbCoord1 k N =
      Polynomial.C (3 : k) * (Polynomial.X : k[X]) ^ (2 * N) -
        Polynomial.C (3 : k) * (Polynomial.X : k[X]) ^ N := by
    unfold bbCoord1
    simp only [Polynomial.C_ofNat]
    rw [show 2 * N = N + N by omega, pow_add]
    ring
  have hc0 : c 0 * (bbCoord0 k N).coeff 0 + c 1 * (bbCoord1 k N).coeff 0 +
      c 2 * (bbCoord2 k N).coeff 0 = 0 := by
    have h := congr_arg (fun p : k[X] ↦ p.coeff 0) hc
    rw [poly_sum_smul_coeff, Polynomial.coeff_zero, Fin.sum_univ_three] at h
    exact h
  have hcN : c 0 * (bbCoord0 k N).coeff N + c 1 * (bbCoord1 k N).coeff N +
      c 2 * (bbCoord2 k N).coeff N = 0 := by
    have h := congr_arg (fun p : k[X] ↦ p.coeff N) hc
    rw [poly_sum_smul_coeff, Polynomial.coeff_zero, Fin.sum_univ_three] at h
    exact h
  have hc3N : c 0 * (bbCoord0 k N).coeff (3 * N) + c 1 * (bbCoord1 k N).coeff (3 * N) +
      c 2 * (bbCoord2 k N).coeff (3 * N) = 0 := by
    have h := congr_arg (fun p : k[X] ↦ p.coeff (3 * N)) hc
    rw [poly_sum_smul_coeff, Polynomial.coeff_zero, Fin.sum_univ_three] at h
    exact h
  rw [h1, h2, bbCoord2] at hc0 hcN hc3N
  have h1_0 : (1 : k[X]).coeff 0 = 1 := by simp
  have h1_N : (1 : k[X]).coeff N = 0 := by
    rw [Polynomial.coeff_one]
    split_ifs with h
    · omega
    · rfl
  have h1_3N : (1 : k[X]).coeff (3 * N) = 0 := by
    rw [Polynomial.coeff_one]
    split_ifs with h
    · omega
    · rfl
  have hpow_ne : ∀ a b : ℕ, a ≠ b → ((Polynomial.X : k[X]) ^ a).coeff b = 0 := by
    intro a b hab
    rw [Polynomial.coeff_X_pow]
    split_ifs with h
    · exact False.elim (hab h.symm)
    · rfl
  have hcoeff0 : c 2 = 0 := by
    simp only [Polynomial.coeff_neg, Polynomial.coeff_sub, Polynomial.coeff_C_mul] at hc0
    rw [h1_0, hpow_ne (3 * N) 0 (by omega), hpow_ne (2 * N) 0 (by omega),
      hpow_ne N 0 (by omega)] at hc0
    ring_nf at hc0
    exact hc0
  have hcoeffN : c 1 = 0 := by
    simp only [Polynomial.coeff_neg, Polynomial.coeff_sub, Polynomial.coeff_C_mul] at hcN
    rw [h1_N, hpow_ne (3 * N) N (by omega), hpow_ne (2 * N) N (by omega),
      Polynomial.coeff_X_pow_self] at hcN
    have h3ne : (3 : k) ≠ 0 := by norm_num
    ring_nf at hcN
    have hmul : c 1 * (3 : k) = 0 := neg_eq_zero.mp hcN
    exact (mul_eq_zero.mp hmul).resolve_right h3ne
  have hcoeff3N : c 0 = 0 := by
    simp only [Polynomial.coeff_neg, Polynomial.coeff_sub, Polynomial.coeff_C_mul] at hc3N
    rw [h1_3N, Polynomial.coeff_X_pow_self, hpow_ne (2 * N) (3 * N) (by omega),
      hpow_ne N (3 * N) (by omega)] at hc3N
    ring_nf at hc3N
    exact neg_eq_zero.mp hc3N
  intro i
  fin_cases i
  · exact hcoeff3N
  · exact hcoeffN
  · exact hcoeff0

/-- Rational (`ℚ`) specialization: `bbCoord0 ℚ N`, `bbCoord1 ℚ N`, `bbCoord2 ℚ N` are
`ℚ`-linearly independent for every `N ≥ 1`. -/
theorem linearIndependent_bbCoords_rat {N : ℕ} (hN : 1 ≤ N) :
    LinearIndependent ℚ (bbCoords ℚ N) :=
  linearIndependent_bbCoords ℚ hN

/-- **Exact Polynomial Wronskian of the Browkin–Brzeziński Curve:**
For every `N ≥ 1` over any commutative ring `R`,
`det_{0 ≤ j, i < 3} (∂_X^j bbCoords_i) = C (18 * N^3) * X^{4N - 3} * (X^N - 1)`
(vanishing exclusively at `X = 0`, `X = ∞`, and the `N` roots of `X^N = 1`, giving `deg Δ = 0`). -/
theorem bbCoords_wronskian_eq (R : Type*) [CommRing R] {N : ℕ} (hN : 1 ≤ N) :
    (Matrix.of fun j i : Fin 3 ↦ (Polynomial.derivative^[j.1]) (bbCoords R N i)).det =
      Polynomial.C (18 * (N : R) ^ 3) * (Polynomial.X : R[X]) ^ (4 * N - 3) *
        ((Polynomial.X : R[X]) ^ N - 1) := by
  have hdet_simp :
      (Matrix.of fun j i : Fin 3 ↦ (Polynomial.derivative^[j.1]) (bbCoords R N i)).det =
        Polynomial.derivative (bbCoord0 R N) *
          Polynomial.derivative (Polynomial.derivative (bbCoord1 R N)) -
        Polynomial.derivative (bbCoord1 R N) *
          Polynomial.derivative (Polynomial.derivative (bbCoord0 R N)) := by
    rw [Matrix.det_fin_three]
    change (bbCoord0 R N) * (Polynomial.derivative (bbCoord1 R N)) *
          (Polynomial.derivative (Polynomial.derivative (1 : R[X]))) -
        (bbCoord0 R N) * (Polynomial.derivative (1 : R[X])) *
          (Polynomial.derivative (Polynomial.derivative (bbCoord1 R N))) -
        (bbCoord1 R N) * (Polynomial.derivative (bbCoord0 R N)) *
          (Polynomial.derivative (Polynomial.derivative (1 : R[X]))) +
        (bbCoord1 R N) * (Polynomial.derivative (1 : R[X])) *
          (Polynomial.derivative (Polynomial.derivative (bbCoord0 R N))) +
        (1 : R[X]) * (Polynomial.derivative (bbCoord0 R N)) *
          (Polynomial.derivative (Polynomial.derivative (bbCoord1 R N))) -
        (1 : R[X]) * (Polynomial.derivative (bbCoord1 R N)) *
          (Polynomial.derivative (Polynomial.derivative (bbCoord0 R N))) = _
    rw [Polynomial.derivative_one, Polynomial.derivative_zero]
    ring
  rw [hdet_simp]
  by_cases hN1 : N = 1
  · subst hN1
    simp only [bbCoord0, bbCoord1, pow_one, Nat.cast_one, one_pow, mul_one]
    have hd0_1 : Polynomial.derivative (- (Polynomial.X : R[X]) ^ 3) =
        - (Polynomial.C (3 : R) * Polynomial.X ^ 2) := by
      rw [Polynomial.derivative_neg, Polynomial.derivative_X_pow]
      norm_num
    have hd0_2 : Polynomial.derivative (- (Polynomial.C (3 : R) * (Polynomial.X : R[X]) ^ 2)) =
        - (Polynomial.C (6 : R) * Polynomial.X) := by
      rw [Polynomial.derivative_neg, Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
      norm_num [← mul_assoc, ← Polynomial.C_mul]
    have hexp1 : 3 * (Polynomial.X : R[X]) * (Polynomial.X - 1) =
        Polynomial.C (3 : R) * Polynomial.X ^ 2 - Polynomial.C (3 : R) * Polynomial.X := by
      simp only [Polynomial.C_ofNat]
      ring
    have hd1_1 : Polynomial.derivative
          (Polynomial.C (3 : R) * (Polynomial.X : R[X]) ^ 2 -
            Polynomial.C (3 : R) * Polynomial.X) =
        Polynomial.C (6 : R) * Polynomial.X - Polynomial.C (3 : R) := by
      rw [Polynomial.derivative_sub, Polynomial.derivative_C_mul, Polynomial.derivative_C_mul,
        Polynomial.derivative_X_pow, Polynomial.derivative_X]
      norm_num [← mul_assoc, ← Polynomial.C_mul]
    have hd1_2 : Polynomial.derivative
          (Polynomial.C (6 : R) * (Polynomial.X : R[X]) - Polynomial.C (3 : R)) =
        Polynomial.C (6 : R) := by
      rw [Polynomial.derivative_sub, Polynomial.derivative_C_mul, Polynomial.derivative_X,
        Polynomial.derivative_C, mul_one, sub_zero]
    rw [hd0_1, hd0_2, hexp1, hd1_1, hd1_2]
    simp only [Polynomial.C_ofNat]
    ring
  · have hN2 : 2 ≤ N := by omega
    have h0 : bbCoord0 R N = - (Polynomial.X : R[X]) ^ (3 * N) := by
      unfold bbCoord0
      rw [← pow_mul, mul_comm]
    have h1 : bbCoord1 R N =
        Polynomial.C (3 : R) * (Polynomial.X : R[X]) ^ (2 * N) -
          Polynomial.C (3 : R) * (Polynomial.X : R[X]) ^ N := by
      unfold bbCoord1
      simp only [Polynomial.C_ofNat]
      rw [show 2 * N = N + N by omega, pow_add]
      ring
    rw [h0, h1]
    simp only [Polynomial.derivative_neg, Polynomial.derivative_sub, Polynomial.derivative_C_mul,
      Polynomial.derivative_X_pow]
    have hcast_3N : ((3 * N - 1 : ℕ) : R) = 3 * (N : R) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 3 * N), Nat.cast_mul]
      norm_num
    have hcast_2N : ((2 * N - 1 : ℕ) : R) = 2 * (N : R) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * N), Nat.cast_mul]
      norm_num
    have hcast_N : ((N - 1 : ℕ) : R) = (N : R) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    rw [hcast_3N, hcast_2N, hcast_N]
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    have hp1 : (Polynomial.X : R[X]) ^ (3 * N - 1) * (Polynomial.X : R[X]) ^ (2 * N - 1 - 1) =
        (Polynomial.X : R[X]) ^ (4 * N - 3) * (Polynomial.X : R[X]) ^ N := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    have hp2 : (Polynomial.X : R[X]) ^ (3 * N - 1) * (Polynomial.X : R[X]) ^ (N - 1 - 1) =
        (Polynomial.X : R[X]) ^ (4 * N - 3) := by
      rw [← pow_add]
      congr 1
      omega
    have hp3 : (Polynomial.X : R[X]) ^ (3 * N - 1 - 1) * (Polynomial.X : R[X]) ^ (2 * N - 1) =
        (Polynomial.X : R[X]) ^ (4 * N - 3) * (Polynomial.X : R[X]) ^ N := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    have hp4 : (Polynomial.X : R[X]) ^ (3 * N - 1 - 1) * (Polynomial.X : R[X]) ^ (N - 1) =
        (Polynomial.X : R[X]) ^ (4 * N - 3) := by
      rw [← pow_add]
      congr 1
      omega
    set X1 : R[X] := (Polynomial.X : R[X]) ^ (3 * N - 1)
    set X2 : R[X] := (Polynomial.X : R[X]) ^ (2 * N - 1 - 1)
    set X3 : R[X] := (Polynomial.X : R[X]) ^ (N - 1 - 1)
    set X4 : R[X] := (Polynomial.X : R[X]) ^ (3 * N - 1 - 1)
    set X5 : R[X] := (Polynomial.X : R[X]) ^ (2 * N - 1)
    set X6 : R[X] := (Polynomial.X : R[X]) ^ (N - 1)
    set cN : R[X] := Polynomial.C (N : R)
    simp only [map_sub, map_mul, map_pow, map_ofNat, Polynomial.C_1]
    calc -(3 * cN * X1) * (3 * (2 * cN * ((2 * cN - 1) * X2)) - 3 * (cN * ((cN - 1) * X3))) -
          (3 * (2 * cN * X5) - 3 * (cN * X6)) * -(3 * cN * ((3 * cN - 1) * X4))
        = -18 * cN ^ 2 * (2 * cN - 1) * (X1 * X2) +
            9 * cN ^ 2 * (cN - 1) * (X1 * X3) +
            18 * cN ^ 2 * (3 * cN - 1) * (X4 * X5) -
            9 * cN ^ 2 * (3 * cN - 1) * (X4 * X6) := by ring
      _ = -18 * cN ^ 2 * (2 * cN - 1) *
            ((Polynomial.X : R[X]) ^ (4 * N - 3) * (Polynomial.X : R[X]) ^ N) +
          9 * cN ^ 2 * (cN - 1) * (Polynomial.X : R[X]) ^ (4 * N - 3) +
          18 * cN ^ 2 * (3 * cN - 1) *
            ((Polynomial.X : R[X]) ^ (4 * N - 3) * (Polynomial.X : R[X]) ^ N) -
          9 * cN ^ 2 * (3 * cN - 1) * (Polynomial.X : R[X]) ^ (4 * N - 3) := by
          rw [hp1, hp2, hp3, hp4]
      _ = 18 * cN ^ 3 * (Polynomial.X : R[X]) ^ (4 * N - 3) *
            ((Polynomial.X : R[X]) ^ N - 1) := by ring

/-- **Browkin–Brzeziński Minimal Four-Line Sharpness in `ℙ²` (`Jet-extensions` lines 1775–1779):**
On `q = 4` lines in `ℙ²` (`n = 2`, `g = 0`, `h = 3N`, `|S| = N + 2`), the capacity equals
`(4 - 2 - 1) * (3N) = 3N = binom(2 + 1, 2) * (2 * 0 - 2 + (N + 2))`, strictly exceeding the naive
coefficient-`1` value `N` for every `N ≥ 1`. -/
theorem bb_four_line_capacity_and_sharpness {N : ℕ} (hN : 1 ≤ N) :
    logJetCapacity 4 2 (3 * N) = 3 * N ∧
      logJetCapacity 4 2 (3 * N) = Nat.choose (2 + 1) 2 * (2 * 0 + (N + 2) - 2) ∧
      ((4 : ℤ) - 2 - 1) * (3 * (N : ℤ)) =
        (Nat.choose (2 + 1) 2 : ℤ) * (2 * (0 : ℤ) - 2 + ((N + 2 : ℕ) : ℤ)) ∧
      N < logJetCapacity 4 2 (3 * N) := by
  unfold logJetCapacity
  have hc : Nat.choose (2 + 1) 2 = 3 := by norm_num
  rw [hc]
  refine ⟨by omega, by omega, ?_, by omega⟩
  push_cast
  ring

/-- Contrast with the collinear two-boundary-point map `[t^N : -t^N : 1]` (`Jet-extensions`
lines 1768–1769): its coordinate polynomials satisfy `X₀ + X₁ = 0` and fail `k`-linear
independence over every field `k`. -/
theorem collinearTwoPoint_not_linearIndependent (k : Type*) [Field k] (N : ℕ) :
    ((Polynomial.X : k[X]) ^ N) + (- (Polynomial.X : k[X]) ^ N) = 0 ∧
      ¬ LinearIndependent k ![(Polynomial.X : k[X]) ^ N, - (Polynomial.X : k[X]) ^ N, 1] := by
  refine ⟨add_neg_cancel _, fun hlin ↦ ?_⟩
  rw [Fintype.linearIndependent_iff] at hlin
  have hrel : ∑ i : Fin 3, (![(1 : k), 1, 0] i) •
      (![(Polynomial.X : k[X]) ^ N, - (Polynomial.X : k[X]) ^ N, 1] i) = 0 := by
    rw [Fin.sum_univ_three]
    simp
  have h0 := hlin ![(1 : k), 1, 0] hrel 0
  exact one_ne_zero h0

end BrowkinBrzezinskiPlaneCurve

end ArithmeticJets.LogarithmicJetSmithDefects
