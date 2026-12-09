-- ArithmeticJets/RankTwoIntegral.lean
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.Tactic
public import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
public import Mathlib.Analysis.Complex.Basic

/-! # From an integer sequence to integral roots and coefficients -/

@[expose] public section
noncomputable section
namespace ArithmeticJets.RankTwo

/-- A nonzero initial Hankel determinant rules out cancellation of either root.
Multiplication by a surviving root preserves the integer span of the projected sequence. -/
theorem integral_of_geometric {x : ℕ → ℤ} {s p a : ℂ}
    (hD : x 0 * x 2 - (x 1) ^ 2 ≠ 0)
    (hrec : ∀ n : ℕ, (x (n + 2) : ℂ) = s * (x (n + 1) : ℂ) - p * (x n : ℂ))
    (ha : a ^ 2 - s * a + p = 0) : IsIntegral ℤ a := by
  let y (n : ℕ) := (x (n + 1) : ℂ) - (s - a) * (x n : ℂ)
  have hy (n : ℕ) : a • y n = y (n + 1) := by
    unfold y
    rw [smul_eq_mul, hrec n]
    linear_combination (x n : ℂ) * ha
  let N := Submodule.span ℤ (Set.range y)
  have hmem (n : ℕ) : y n ∈ N := Submodule.subset_span ⟨n, rfl⟩
  have hn : N ≠ ⊥ := by
    intro he
    have hz (n : ℕ) : y n = 0 := Submodule.mem_bot ℤ |>.mp (he ▸ hmem n)
    have h : (x 0 : ℂ) * x 2 - (x 1 : ℂ) ^ 2 = 0 := by
      calc
        _ = (x 0 : ℂ) * y 1 - (x 1 : ℂ) * y 0 := by unfold y; norm_num; ring
        _ = 0 := by rw [hz, hz]; ring
    exact hD (by exact_mod_cast h)
  let L := Submodule.span ℤ ({1, s - a} : Set ℂ)
  have hL : L.FG := Submodule.fg_span ((Set.finite_singleton _).insert _)
  have hle : N ≤ L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n, rfl⟩
    have h₁ : (1 : ℂ) ∈ L := Submodule.subset_span (by simp)
    have h₂ : s - a ∈ L := Submodule.subset_span (by simp)
    simpa [y, zsmul_eq_mul, mul_comm] using
      L.sub_mem (L.smul_mem (x (n + 1)) h₁) (L.smul_mem (x n) h₂)
  apply isIntegral_of_smul_mem_submodule N hn (hL.of_le hle) a
  intro t ht
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨n, rfl⟩ := ht
    rw [hy]
    exact hmem _
  | zero => rw [smul_zero]; exact N.zero_mem
  | add u v _ _ hu hv => rw [smul_add]; exact N.add_mem hu hv
  | smul k u _ hu => rw [smul_comm]; exact N.smul_mem k hu

/-- An algebraic integer with a nonzero integral denominator is an integer. -/
theorem integer_of_multiple {z : ℂ} (hz : IsIntegral ℤ z) {d m : ℤ} (hd : d ≠ 0)
    (he : z * (d : ℂ) = (m : ℂ)) : ∃ t : ℤ, z = (t : ℂ) := by
  let q : ℚ := (m : ℚ) / d
  have hq : z = (q : ℂ) := by
    unfold q
    push_cast
    exact (eq_div_iff (by exact_mod_cast hd : (d : ℂ) ≠ 0)).mpr he
  rw [hq, isIntegral_ratCast_iff] at hz
  obtain ⟨t, ht⟩ := IsIntegrallyClosed.isIntegral_iff.mp hz
  refine ⟨t, hq.trans ?_⟩
  rw [← ht]
  simp

/-- Two consecutive recurrence equations determine both coefficients over the rationals. -/
theorem integer_coefficients {x : ℕ → ℤ} {s p : ℂ}
    (hs : IsIntegral ℤ s) (hp : IsIntegral ℤ p)
    (hD : x 0 * x 2 - (x 1) ^ 2 ≠ 0)
    (hrec : ∀ n : ℕ, (x (n + 2) : ℂ) = s * (x (n + 1) : ℂ) - p * (x n : ℂ)) :
    ∃ S P : ℤ, s = (S : ℂ) ∧ p = (P : ℂ) := by
  have h0 := hrec 0
  have h1 := hrec 1
  norm_num at h0 h1
  obtain ⟨S, hS⟩ := integer_of_multiple hs hD (m := x 0 * x 3 - x 1 * x 2) (by
    push_cast
    linear_combination (x 1 : ℂ) * h0 - (x 0 : ℂ) * h1)
  obtain ⟨P, hP⟩ := integer_of_multiple hp hD (m := x 1 * x 3 - (x 2) ^ 2) (by
    push_cast
    linear_combination (x 2 : ℂ) * h0 - (x 1 : ℂ) * h1)
  exact ⟨S, P, hS, hP⟩

/-- An integral double root with integral trace is an integer. -/
theorem repeated_integer {a : ℂ} (ha : IsIntegral ℤ a) {S : ℤ} (hs : a + a = (S : ℂ)) :
    ∃ b : ℤ, a = (b : ℂ) := by
  apply integer_of_multiple ha (d := 2) (m := S) (by norm_num)
  simpa only [Int.cast_ofNat, mul_two] using hs

/-- At any zero of the repeated-root solution, the nonzero integer first discrepancy
multiplied by one minus the index is the second sample. -/
theorem repeated_nonzero {x : ℕ → ℤ} {A B : ℂ} {a : ℤ} (ha : a ≠ 0) (hB : B ≠ 0)
    (hx : ∀ n : ℕ, (x n : ℂ) = (A + B * n) * (a : ℂ) ^ n)
    {M m : ℕ} (h1 : (x 1).natAbs ≤ M) (hm : 2 * M + 2 ≤ m) : x m ≠ 0 := by
  intro hz
  have hc : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  have hs : ((x 1 - a * x 0 : ℤ) : ℂ) = B * a := by
    push_cast
    rw [hx 1, hx 0]
    simp
    ring
  have hne : x 1 - a * x 0 ≠ 0 := by
    intro he
    rw [he, Int.cast_zero] at hs
    exact mul_ne_zero hB hc hs.symm
  have hz' : A + B * m = 0 := by
    have e := (hx m).symm
    rw [hz, Int.cast_zero] at e
    exact (mul_eq_zero.mp e).resolve_right (pow_ne_zero m hc)
  have he : (1 - (m : ℤ)) * (x 1 - a * x 0) = x 1 := by
    apply Int.cast_injective (α := ℂ)
    rw [Int.cast_mul, hs, hx 1]
    push_cast
    rw [pow_one]
    linear_combination -(a : ℂ) * hz'
  have hm' : (1 - (m : ℤ)).natAbs ≤ M := by
    apply le_trans _ h1
    conv_rhs => rw [← he, Int.natAbs_mul]
    exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr hne)
  omega

/-- Uniform growth from coefficient and initial-value heights, including order zero. -/
theorem term_bound {k H : ℕ} (a : Fin k → ℤ) (u : ℕ → ℤ)
    (h : ∀ m : ℕ, u (m + k) = ∑ i : Fin k, a i * u (m + i))
    (ha : ∀ i, |a i| ≤ (H : ℤ)) (hu : ∀ i < k, |u i| ≤ (H : ℤ)) (n : ℕ) :
    (u n).natAbs ≤ max 1 H * (1 + k * H) ^ n := by
  by_cases hk : k = 0
  · subst k
    simp [show u n = 0 by simpa using h n]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < k
    · have hinit := abs_le.mp (hu n hn)
      exact le_trans (show (u n).natAbs ≤ max 1 H by omega)
        (Nat.le_mul_of_pos_right _ (by positivity))
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hn)
    rw [Nat.add_comm k m, h m]
    refine le_trans (Int.natAbs_sum_le _ _) ?_
    let C := max 1 H * (1 + k * H) ^ (m + k - 1)
    calc
      _ ≤ ∑ _ : Fin k, H * C := by
        apply Finset.sum_le_sum
        intro i _
        rw [Int.natAbs_mul]
        have hai := abs_le.mp (ha i)
        refine Nat.mul_le_mul (by omega) ((ih (m + i) (by omega)).trans ?_)
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
      _ = k * (H * C) := by simp
      _ ≤ (1 + k * H) * C := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
      _ = max 1 H * (1 + k * H) ^ (m + k) := by
        unfold C
        conv_rhs => rw [show m + k = m + k - 1 + 1 by omega, pow_succ]
        ring

end ArithmeticJets.RankTwo
