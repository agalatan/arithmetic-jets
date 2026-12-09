-- ArithmeticJets/LcmCrossings.lean
module

public import ArithmeticJets

/-! # Prime-power tests for the weighted LCM inequality

The slack has an interior minimum only at a prime power whose jump straddles the
slope of the comparison curve in the squared variable. The cofinality input for
the infinite reduction is proved separately in docs/LcmCrossings.tex.
-/

@[expose] public section
namespace ArithmeticJets.LcmCrossings

open Finset

/-- The target in Section 6(a), written with a square root. -/
noncomputable def target (n : ℕ) : ℝ := 2 / 3 * (n : ℝ) ^ 3 - (n : ℝ) ^ 2 * Real.sqrt n

/-- Derivative of the target with respect to the squared argument. -/
noncomputable def slope (n : ℕ) : ℝ := (n : ℝ) - 5 / 4 * Real.sqrt n

/-- Positive slack is exactly the desired strict inequality. -/
noncomputable def slack (n : ℕ) : ℝ :=
  (∑ j ∈ range n, (2 * (j : ℝ) + 1) * Real.log (Nat.lcmUpto j)) - target n

/-- A crossing can be tested using two adjacent LCMs without evaluating the sum. -/
def Crosses (n : ℕ) : Prop :=
  Real.log (Nat.lcmUpto (n - 1)) < slope n ∧ slope n < Real.log (Nat.lcmUpto n)

/-- A polynomial factorization avoids real powers and differentiation. -/
theorem sqrt_support {u v : ℝ} (hu : 0 ≤ u) (hv : 1 ≤ v) (hne : u ≠ v) :
    0 < 2 / 3 * (u ^ 2) ^ 3 - (u ^ 2) ^ 2 * u -
      (2 / 3 * (v ^ 2) ^ 3 - (v ^ 2) ^ 2 * v) -
      (v ^ 2 - 5 / 4 * v) * ((u ^ 2) ^ 2 - (v ^ 2) ^ 2) := by
  have hv0 : 0 < v := by linarith
  have h : 0 < 4 * v - 3 := by linarith
  have hd : 0 < (u - v) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have hp : 0 < (u - v) ^ 2 * (8 * u ^ 4 +
      (4 * v - 3) * (4 * u ^ 3 + 3 * u ^ 2 * v + 2 * u * v ^ 2 + v ^ 3)) := by
    positivity
  linarith only [hp]

/-- Every distinct integer point lies strictly above the tangent at a positive integer. -/
theorem target_support {m n : ℕ} (hn : 1 ≤ n) (hne : m ≠ n) :
    slope n * ((m : ℝ) ^ 2 - (n : ℝ) ^ 2) < target m - target n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hv : 1 ≤ Real.sqrt n := by simpa using Real.sqrt_le_sqrt hn'
  have hne' : Real.sqrt m ≠ Real.sqrt n := by
    intro he
    have hh := congrArg (fun x : ℝ ↦ x ^ 2) he
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hh
    exact hne (by exact_mod_cast hh)
  have hp := sqrt_support (Real.sqrt_nonneg _) hv hne'
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hp
  exact sub_pos.mp hp

theorem slack_step (n : ℕ) :
    slack (n + 1) - slack n =
      (((n + 1 : ℕ) : ℝ) ^ 2 - (n : ℝ) ^ 2) * Real.log (Nat.lcmUpto n) -
      (target (n + 1) - target n) := by
  unfold slack
  rw [sum_range_succ]
  push_cast
  ring

theorem log_lcm_step (n : ℕ) :
    Real.log (Nat.lcmUpto (n + 1)) - Real.log (Nat.lcmUpto n) =
      ArithmeticFunction.vonMangoldt (n + 1) := by
  have h (k : ℕ) : Icc 0 k = range (k + 1) := by ext x; simp
  simp only [← Chebyshev.psi_eq_log_lcmUpto, Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast, h]
  rw [sum_range_succ _ (n + 1)]
  ring

theorem primePower_of_crosses {n : ℕ} (h : Crosses n) : IsPrimePow n := by
  obtain ⟨hl, hr⟩ := h
  cases n with
  | zero => exact False.elim (lt_irrefl _ (hl.trans hr))
  | succ k =>
    apply ArithmeticFunction.vonMangoldt_pos_iff.mp
    rw [← log_lcm_step]
    exact sub_pos.mpr (hl.trans hr)

/-- A weak minimum forces *strict* inequalities on both sides of the jump. -/
theorem crosses_of_local_min {n : ℕ} (hn : 1 ≤ n)
    (hl : slack n ≤ slack (n - 1)) (hr : slack n ≤ slack (n + 1)) :
    Crosses n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Nat.succ_sub_one] at hl
  have pos (i : ℕ) : 0 < ((i + 1 : ℕ) : ℝ) ^ 2 - (i : ℝ) ^ 2 := by
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) i]
  constructor
  · rw [Nat.succ_sub_one]
    apply (mul_lt_mul_iff_right₀ (pos k)).mp
    have hs := target_support (m := k) hn (by omega)
    linarith only [hs, hl, slack_step k]
  · apply (mul_lt_mul_iff_right₀ (pos (k + 1))).mp
    have hs := target_support (m := k + 1 + 1) hn (by omega)
    linarith only [hs, hr, slack_step (k + 1)]

/-- Preserve the actual minimum value, including at a tie or a zero of the slack. -/
theorem interval_min {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∃ n ∈ Icc a b, (n = a ∨ n = b ∨ (IsPrimePow n ∧ Crosses n)) ∧
      ∀ i ∈ Icc a b, slack n ≤ slack i := by
  obtain ⟨n, hn, hmin⟩ := exists_min_image (Icc a b) slack ⟨a, mem_Icc.mpr ⟨le_rfl, hab⟩⟩
  refine ⟨n, hn, ?_, hmin⟩
  obtain ⟨han, hnb⟩ := mem_Icc.mp hn
  by_cases h : n = a
  · exact Or.inl h
  by_cases h' : n = b
  · exact Or.inr (Or.inl h')
  have hc := crosses_of_local_min (ha.trans han)
    (hmin (n - 1) (mem_Icc.mpr (by omega))) (hmin (n + 1) (mem_Icc.mpr (by omega)))
  exact Or.inr (Or.inr ⟨primePower_of_crosses hc, hc⟩)

/-- A bad sample and one later good endpoint give a crossing at least as bad. -/
theorem failure_witness {t b : ℕ} (ht : 1 ≤ t) (htb : t ≤ b)
    (hbad : slack t ≤ 0) (hgood : 0 < slack b) :
    ∃ n, 1 < n ∧ n < b ∧ IsPrimePow n ∧ Crosses n ∧ slack n ≤ slack t := by
  have h1 : 0 < slack 1 := sub_pos.mpr (lcm_rh_base_cases le_rfl (by norm_num))
  obtain ⟨n, hn, hcases, hmin⟩ := interval_min le_rfl (ht.trans htb)
  have hle := hmin t (mem_Icc.mpr ⟨ht, htb⟩)
  have hn1 : n ≠ 1 := fun e ↦ (h1.not_ge (e ▸ hle.trans hbad))
  have hnb : n ≠ b := fun e ↦ (hgood.not_ge (e ▸ hle.trans hbad))
  obtain ⟨hp, hc⟩ := (hcases.resolve_left hn1).resolve_left hnb
  obtain ⟨hlo, hhi⟩ := mem_Icc.mp hn
  exact ⟨n, by omega, by omega, hp, hc, hle⟩

/-- Only cofinal positivity is needed to dispense with the right endpoint.
The analytic proof of this hypothesis is given in the accompanying note. -/
theorem all_iff_crossings (hcof : ∀ t : ℕ, 1 ≤ t → ∃ b ≥ t, 0 < slack b) :
    (∀ n : ℕ, 1 ≤ n → 0 < slack n) ↔
      ∀ n : ℕ, 1 < n → IsPrimePow n → Crosses n → 0 < slack n := by
  constructor
  · exact fun h n hn _ _ ↦ h n hn.le
  intro h t ht
  by_contra! hbad
  obtain ⟨b, hb, hgood⟩ := hcof t ht
  obtain ⟨n, hn, _, hp, hc, hle⟩ := failure_witness ht hb hbad hgood
  exact (h n hn hp hc).not_ge (hle.trans hbad)

end ArithmeticJets.LcmCrossings
