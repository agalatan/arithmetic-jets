-- ArithmeticJets/PhaseCutoff.lean
module

public import ArithmeticJets.PhaseSigns

/-! # Two positivity tests from a negative margin and control at the boundary -/

@[expose] public section
noncomputable section
namespace ArithmeticJets.PhaseBox

open Finset Filter

variable {k : ℕ}

theorem tail_bound (b c : Fin k → ℂ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hb : ∀ i, ‖b i‖ ≠ 1 → ‖b i‖ ≤ ρ) (n : ℕ) :
    (leading b c n).re - (signal b c n).re ≤ mass c * ρ ^ n := by
  rw [← Complex.sub_re]
  refine (Complex.re_le_norm _).trans ?_
  unfold leading signal mass
  rw [← sum_sub_distrib, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ ?_)
  by_cases h : ‖b i‖ = 1
  · simp only [topPower, ite_eq_left h, sub_self, norm_zero]
    positivity
  rw [topPower, ite_eq_right h, mul_zero, zero_sub, norm_neg, norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hb i h) n) (norm_nonneg _)

/-- Both index conventions in the Skolem sign problem, on a normalized spectrum.
The first hypothesis after separation concerns only spectra with a negative leading
value. The second concerns only globally nonnegative leading parts. -/
theorem sign_tests (b c : Fin k → ℂ) (hb : ∀ i, ‖b i‖ ≤ 1) (L N : ℕ)
    (hL : 0 < L) {E : ℝ} (hE : 0 ≤ E)
    (hg : Separated b (box (phase b) (boxSize k L)) E)
    (hgap : (∃ n, (leading b c n).re < 0) → ∃ t,
      2 * E * (boxSize k L : ℝ) ^ k * mass c <
        (N : ℝ) * (-(leading b c t).re - mass c * (1 / (L : ℝ))))
    (hpos : (∀ t, 0 ≤ (leading b c t).re) → ∀ n ≥ N, 0 ≤ (signal b c n).re) :
    ((∀ᶠ n in atTop, 0 ≤ (signal b c n).re) → ∀ n ≥ N, 0 ≤ (signal b c n).re) ∧
    ((∀ n ≤ N, 0 ≤ (signal b c n).re) → ∀ n, 0 ≤ (signal b c n).re) := by
  refine ⟨fun h ↦ hpos (eventual_leading b c hb h), fun h n ↦ ?_⟩
  rcases le_total n N with hn | hn
  · exact h n hn
  refine hpos (fun t ↦ ?_) n hn
  by_contra! ht
  obtain ⟨s, hs⟩ := hgap ⟨t, ht⟩
  obtain ⟨m, hm, hneg⟩ := negative_block b c hb s L N hL hE hg hs 0
  rw [zero_add] at hneg
  exact hneg.not_ge (h m hm.le)

end ArithmeticJets.PhaseBox
