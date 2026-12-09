-- ArithmeticJets/MixedPositivity.lean
module

public import ArithmeticJets.PositiveMode
public import ArithmeticJets.RealSpectrum

/-! # The mixed-spectrum case remaining in the archived positivity assertions -/

@[expose] public section
namespace ArithmeticJets.SignGap

open ArithmeticJets.ExplicitBounds

/-- Only simple inputs with a nonreal root and a positive mode remain.
The index ranges and the cutoff are those of the original statement. -/
def MixedPositivity : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsSimpleRecurrence k H a u →
    ¬((recurrenceCharPoly a).map (Rat.castHom ℝ)).Splits → PositiveMode a u →
    ((∀ᶠ n in Filter.atTop, 0 ≤ u n) → ∀ n, signsExplicit k H ≤ n → 0 ≤ u n) ∧
    ((∀ n ≤ signsExplicit k H, 0 ≤ u n) → ∀ n, 0 ≤ u n)

/-- Both hypotheses imply the existence of a long nonnegative block.
This gives a positive mode before invoking either open estimate. -/
theorem positivity_iff_mixed : positivity_explicit ↔ MixedPositivity := by
  constructor
  · exact fun h k H a u hs _ _ ↦ ⟨h.1 k H a u hs, h.2 k H a u hs⟩
  intro hm
  have reduce {k H : ℕ} {a : Fin k → ℤ} {u : ℕ → ℤ} (h : IsSimpleRecurrence k H a u)
      (m : ℕ) (hw : ∀ j < signLength k H, 0 ≤ u (m + j)) :
      ((∀ᶠ n in Filter.atTop, 0 ≤ u n) → ∀ n, signsExplicit k H ≤ n → 0 ≤ u n) ∧
      ((∀ n ≤ signsExplicit k H, 0 ≤ u n) → ∀ n, 0 ≤ u n) := by
    by_cases hz : ∀ n, u n = 0
    · exact ⟨fun _ n _ ↦ (hz n).ge, fun _ n ↦ (hz n).ge⟩
    by_cases hr : ((recurrenceCharPoly a).map (Rat.castHom ℝ)).Splits
    · obtain ⟨h₁, h₂, _⟩ := RealSign.real_explicit h hr
      exact ⟨h₁.mp, h₂.mp⟩
    exact hm k H a u h hr (positive_mode_of_block h hz m hw)
  constructor
  · intro k H a u h he
    obtain ⟨m, hm⟩ := Filter.eventually_atTop.mp he
    exact (reduce h m fun j _ ↦ hm _ (Nat.le_add_right _ _)).1 he
  · intro k H a u h he
    have hw (j : ℕ) (hj : j < signLength k H) : 0 ≤ u (0 + j) := by
      rw [zero_add]
      exact he _ (hj.le.trans (window_le_signs k H))
    exact (reduce h 0 hw).2 he

/-- The periodicity obligation still includes nonsimple recurrences of arbitrary order. -/
theorem skolem_iff_mixed : SkolemStatement ↔
    SkolemZerosPeriodic skolemPeriod skolemExplicit ∧ MixedPositivity := by
  rw [skolemStatement_iff, positivity_iff_mixed]

end ArithmeticJets.SignGap
