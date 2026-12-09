-- ArithmeticJets/RankTwoTest.lean
module

public import ArithmeticJets.SkolemRankTwo

/-! # An executable zero test for a second-order integer recurrence -/

@[expose] public section
namespace ArithmeticJets.RankTwo

open SkolemPositivity.Arithmetic.Roth.Subspace Polynomial

/-- Only the first four values are needed to bound the search. -/
def sampleHeight (x : ℕ → ℤ) : ℕ :=
  max 1 (max (x 0).natAbs (max (x 1).natAbs (max (x 2).natAbs (x 3).natAbs)))

def searchLength (x : ℕ → ℤ) : ℕ := max 12 (2 * sampleHeight x + 2)

/-- The state consists of the two consecutive values and the remaining number of tests. -/
def zeroBefore (a b : ℤ) : ℕ → ℤ → ℤ → Bool
  | 0, _, _ => false
  | n + 1, u, v => if u = 0 then true else zeroBefore a b n v (a * u + b * v)

/-- Determine whether the integer recurrence starting at u,v ever hits zero. -/
def hasZero (a b u v : ℤ) : Bool :=
  let w := a * u + b * v
  let z := a * v + b * w
  let M := max 1 (max u.natAbs (max v.natAbs (max w.natAbs z.natAbs)))
  zeroBefore a b (max 12 (2 * M + 2)) u v

/-- Each iteration advances the initial index by one and shrinks the search window by one. -/
theorem zeroBefore_iff (a : Fin 2 → ℤ) (x : ℕ → ℤ) (h : IsLinearRecurrence a x)
    (n j : ℕ) :
    zeroBefore (a 0) (a 1) n (x j) (x (j + 1)) = true ↔ ∃ i < n, x (j + i) = 0 := by
  induction n generalizing j with
  | zero => simp [zeroBefore]
  | succ n ih =>
    have step : x (j + 2) = a 0 * x j + a 1 * x (j + 1) := by
      simpa [Fin.sum_univ_two] using h j
    rw [zeroBefore, ← step]
    split
    next hj => exact iff_of_true rfl ⟨0, Nat.succ_pos _, by simpa using hj⟩
    next hj =>
      rw [show j + 2 = j + 1 + 1 by omega, ih]
      constructor
      · rintro ⟨i, hi, he⟩
        exact ⟨i + 1, by omega, by rwa [show j + (i + 1) = j + 1 + i by omega]⟩
      · rintro ⟨_ | i, hi, he⟩
        · exact (hj he).elim
        · exact ⟨i, by omega, by rwa [show j + 1 + i = j + (i + 1) by omega]⟩

theorem hasZero_iff (a : Fin 2 → ℤ) (x : ℕ → ℤ) (h : IsLinearRecurrence a x) :
    hasZero (a 0) (a 1) (x 0) (x 1) = true ↔ ∃ n < searchLength x, x n = 0 := by
  have hw : x 2 = a 0 * x 0 + a 1 * x 1 := by simpa [Fin.sum_univ_two] using h 0
  have hz : x 3 = a 0 * x 1 + a 1 * x 2 := by simpa [Fin.sum_univ_two] using h 1
  unfold hasZero
  dsimp only
  rw [← hw, ← hz]
  simpa only [Nat.zero_add, searchLength, sampleHeight] using
    zeroBefore_iff a x h (searchLength x) 0


/-- The order-two test includes singular recurrences and the identically zero sequence. -/
theorem hasZero_correct (a : Fin 2 → ℤ) (x : ℕ → ℤ) (h : IsLinearRecurrence a x) :
    hasZero (a 0) (a 1) (x 0) (x 1) = true ↔ ∃ n, x n = 0 := by
  rw [hasZero_iff a x h]
  by_cases ha : a 0 = 0
  · have step (n : ℕ) : x (n + 2) = a 1 * x (n + 1) := by
      simpa [Fin.sum_univ_two, ha] using h n
    refine ⟨fun ⟨n, _, hn⟩ ↦ ⟨n, hn⟩, ?_⟩
    rintro ⟨n, hn⟩
    have hl : 12 ≤ searchLength x := le_max_left _ _
    by_contra! hne
    have hb : a 1 ≠ 0 := by
      intro hz
      exact hne 2 (by omega) (by rw [step 0, hz, zero_mul])
    have hn' (j : ℕ) : x (j + 1) ≠ 0 := by
      induction j with
      | zero => exact hne 1 (by omega)
      | succ j ih => rw [show j.succ + 1 = j + 2 by omega, step]; exact mul_ne_zero hb ih
    cases n with
    | zero => exact hne 0 (by omega) hn
    | succ n => exact hn' n hn
  · have hc : (recurrenceCharPoly a).coeff 0 ≠ 0 := by
      simp [recurrenceCharPoly, Fin.sum_univ_two, coeff_zero_eq_eval_zero, ha]
    have hm : 0 < sampleHeight x := by unfold sampleHeight; omega
    have hx : ∀ j : ℕ, j ≤ 3 → (x (1 * j + 0)).natAbs ≤ sampleHeight x := by
      intro j hj
      interval_cases j <;> norm_num [sampleHeight]
    simpa only [searchLength, one_mul, Nat.add_zero] using
      (finite_zero_test a x h hc 1 0 (fun d hd he ↦ by omega) hm hx).symm

end ArithmeticJets.RankTwo
