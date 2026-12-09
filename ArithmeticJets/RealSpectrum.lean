-- ArithmeticJets/RealSpectrum.lean
module

public import ArithmeticJets.IntegerRootCutoff
public import ArithmeticJets.SpectrumAmplitude
public import ArithmeticJets.SpectrumGap
public import ArithmeticJets.SpectrumHeight
public import ArithmeticJets.SpectrumNumerator
public import ArithmeticJets.SpectrumProduct

/-!
# Signs and zeros for all simple integer recurrences split over the reals

Only splitting is added to the archived simple recurrence hypotheses. In particular,
no enumeration of the roots, bound on amplitudes, or separation oracle is an input.
-/

@[expose] public section
namespace ArithmeticJets.RealSign

open ArithmeticJets.ExplicitBounds Filter

/-- Count parity steps using the binary length of the height parameter. -/
def realCutoff (k H : ℕ) : ℕ :=
  (1 + k * H) ^ (2 * (k - 1)) * (k + (Nat.log 2 (1 + k * H) + 1) * (18 * k))

/-- The nonzero spectrum product controls both gaps and cancellations. -/
theorem real_separated {k H : ℕ} {a : Fin k → ℤ} {u : ℕ → ℤ}
    (h : IsSimpleRecurrence k H a u) (hk : 0 < k) (hH : 0 < H)
    (hs : ((recurrenceCharPoly a).map (Rat.castHom ℝ)).Splits) :
    ∀ r < 2, Separated (fun m ↦ u (2 * m + r)) k (1 + k * H)
      ((1 + k * H) ^ (2 * (k - 1))) := by
  let B := 1 + k * H
  have hB : 2 ≤ B := by
    have := Nat.mul_pos hk hH
    unfold B
    omega
  have h₁ : 1 ≤ (B : ℝ) := by exact_mod_cast (show 1 ≤ B by omega)
  obtain ⟨b, hb, hr⟩ := real_enumeration h hs
  obtain ⟨hp, hh, c, hc⟩ := spectrum_height h b hb hr
  obtain ⟨hn, hg⟩ := spectrum_products a b hb hr
  obtain ⟨N, D, he, hu⟩ := spectrum_numerator h hk hH b c hb hr hc
  intro r h₂
  have bounds := amplitude_bounds hk hB b c hb hp hh hn N D he hu r h₂
  refine spectrum_collect u b c hp hc r ?_ (spectrum_gap hB b hh hg)
  intro i j hi hj
  calc
    _ ≤ (B : ℝ) ^ (6 * k) := (bounds i hi).1
    _ ≤ (B : ℝ) ^ (6 * k) * (|grouped b c r j| * (B : ℝ) ^ (11 * k)) :=
      le_mul_of_one_le_right (by positivity) (bounds j hj).2
    _ = (B : ℝ) ^ (6 * k + 11 * k) * |grouped b c r j| := by rw [pow_add]; ring
    _ ≤ (B : ℝ) ^ (18 * k) * |grouped b c r j| :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h₁ (by omega)) (abs_nonneg _)

/-- An isolated zero can never occur in the stable tail. A zero there forces every
sample on its parity, including the initial sample, to vanish. -/
theorem real_parity_sign {k H : ℕ} {a : Fin k → ℤ} {u : ℕ → ℤ}
    (h : IsSimpleRecurrence k H a u)
    (hs : ((recurrenceCharPoly a).map (Rat.castHom ℝ)).Splits) (r : ℕ) (hr : r < 2) :
    (∀ m, u (2 * m + r) = 0) ∨ (∀ m ≥ realCutoff k H, 0 < u (2 * m + r)) ∨
      (∀ m ≥ realCutoff k H, u (2 * m + r) < 0) := by
  by_cases hk : k = 0
  · subst k
    exact Or.inl fun m ↦ by simpa using h.1 (2 * m + r)
  by_cases hH : H = 0
  · subst H
    exact Or.inl fun m ↦ by simpa using recurrence_height h (2 * m + r)
  have hk' := Nat.pos_of_ne_zero hk
  have hh := Nat.pos_of_ne_zero hH
  have hB : 2 ≤ 1 + k * H := by
    have := Nat.mul_pos hk' hh
    omega
  rcases separated_sign (M := realCutoff k H) (real_separated h hk' hh hs r hr)
    (fun _ hm ↦ block_growth hB (by positivity) hm) with hz | ⟨c, hc⟩
  · exact Or.inl hz
  right
  rcases le_or_gt 0 c with hp | hn
  · left
    intro m hm
    exact_mod_cast pos_of_mul_pos_left (hc m hm) hp
  · right
    intro m hm
    have hneg := ((mul_pos_iff.mp (hc m hm)).resolve_left fun h ↦ hn.not_ge h.2.le).1
    exact_mod_cast hneg

/-- Both parities have constant sign, including zero, starting at index 2 * realCutoff. -/
theorem real_stable {k H : ℕ} {a : Fin k → ℤ} {u : ℕ → ℤ}
    (h : IsSimpleRecurrence k H a u)
    (hs : ((recurrenceCharPoly a).map (Rat.castHom ℝ)).Splits) :
    Stable u (realCutoff k H) := by
  by_cases hk : k = 0
  · subst k
    have hz (n : ℕ) : u n = 0 := by simpa using h.1 n
    intro n j _ _ _
    simp [hz]
  by_cases hH : H = 0
  · subst H
    have hz (n : ℕ) : u n = 0 := by simpa using recurrence_height h n
    intro n j _ _ _
    simp [hz]
  have hk' := Nat.pos_of_ne_zero hk
  have hh := Nat.pos_of_ne_zero hH
  have hB : 2 ≤ 1 + k * H := by
    have := Nat.mul_pos hk' hh
    omega
  exact stable_of_growth u (real_separated h hk' hh hs)
    (fun _ hm ↦ block_growth hB (by positivity) hm)

/-- In particular, the simpler power cutoff from the written proof also suffices. -/
theorem realCutoff_le (k H : ℕ) (hk : 0 < k) :
    realCutoff k H ≤ 20 * k * (1 + k * H) ^ (2 * k - 1) := by
  let B := 1 + k * H
  have hp : 0 < B := by unfold B; omega
  have hd : Nat.log 2 B + 1 ≤ B := Nat.log_lt_self 2 hp.ne'
  have hblocks : k + (Nat.log 2 B + 1) * (18 * k) ≤ 20 * k * B := by
    nlinarith [Nat.mul_le_mul_left k hp, Nat.mul_le_mul_right (18 * k) hd]
  refine (Nat.mul_le_mul_left (B ^ (2 * (k - 1))) hblocks).trans (le_of_eq ?_)
  rw [show 2 * k - 1 = 2 * (k - 1) + 1 by omega, pow_succ]
  unfold B
  ring

/-- The archived thresholds and period, with their original boundary conventions. -/
theorem real_explicit {k H : ℕ} {a : Fin k → ℤ} {u : ℕ → ℤ}
    (h : IsSimpleRecurrence k H a u)
    (hs : ((recurrenceCharPoly a).map (Rat.castHom ℝ)).Splits) :
    ((∀ᶠ n in atTop, 0 ≤ u n) ↔ ∀ n, signsExplicit k H ≤ n → 0 ≤ u n) ∧
    ((∀ n ≤ signsExplicit k H, 0 ≤ u n) ↔ ∀ n, 0 ≤ u n) ∧
    ZerosPeriodicFrom u (skolemPeriod k) (skolemExplicit k H) := by
  by_cases hk : k = 0
  · subst k
    have hz (n : ℕ) : u n = 0 := by simpa using h.1 n
    simp only [hz, le_refl, implies_true, eventually_true, iff_self, true_and]
    exact fun i j _ _ _ ↦ by rw [hz i, hz j]
  have hk' := Nat.pos_of_ne_zero hk
  have st := real_stable h hs
  have hle := Nat.mul_le_mul_left 2 (realCutoff_le k H hk')
  obtain ⟨h₁, h₂⟩ := sign_tests st ((Nat.succ_le_succ hle).trans (signs_bound k H hk'))
  exact ⟨h₁, h₂, zero_test st (period_two k)
    (hle.trans ((Nat.le_succ _).trans (zeros_bound k H hk')))⟩

end ArithmeticJets.RealSign
