-- ArithmeticJets/PhaseSigns.lean
module

public import ArithmeticJets.PhaseBlock

/-! # Negative samples in every sufficiently long block -/

@[expose] public section
noncomputable section
namespace ArithmeticJets.PhaseBox

open Finset Filter
open scoped Classical

variable {k : ℕ}

/-- A finite choice of inverse separation. Equal products contribute zero. -/
def cost (b : Fin k → ℂ) (A : Finset ℂ) : ℝ :=
  ∑ i, ∑ x ∈ A, ∑ y ∈ A, ‖b i * x - y‖⁻¹

theorem cost_nonneg (b : Fin k → ℂ) (A : Finset ℂ) : 0 ≤ cost b A := by
  unfold cost
  positivity

theorem cost_separated (b : Fin k → ℂ) (A : Finset ℂ) : Separated b A (cost b A) := by
  intro i x hx y hy hne
  rw [← div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hne)), one_div]
  unfold cost
  refine le_trans ?_ (single_le_sum (fun _ _ ↦ by positivity) (mem_univ i))
  refine le_trans ?_ (single_le_sum (fun _ _ ↦ by positivity) hx)
  exact single_le_sum (f := fun z ↦ ‖b i * x - z‖⁻¹) (fun _ _ ↦ by positivity) hy

/-- A negative value of the leading part forces negative samples in translated windows.
The witness time does not enter the required window length except through the margin. -/
theorem negative_block (b c : Fin k → ℂ) (hb : ∀ i, ‖b i‖ ≤ 1) (t L N : ℕ)
    (hL : 0 < L) {E : ℝ} (hE : 0 ≤ E)
    (hg : Separated b (box (phase b) (boxSize k L)) E)
    (hN : 2 * E * (boxSize k L : ℝ) ^ k * mass c <
      (N : ℝ) * (-(leading b c t).re - mass c * (1 / (L : ℝ)))) (m : ℕ) :
    ∃ n < N, (signal b c (m + n)).re < 0 := by
  by_contra! h
  linarith only [leading_bound b c hb t N m L hL hE hg h, hN]

theorem bounded_gaps (b c : Fin k → ℂ) (hb : ∀ i, ‖b i‖ ≤ 1) (t : ℕ)
    (ht : (leading b c t).re < 0) :
    ∃ N : ℕ, ∀ m : ℕ, ∃ n < N, (signal b c (m + n)).re < 0 := by
  obtain ⟨L, h⟩ := exists_nat_gt (mass c / -(leading b c t).re)
  have hm : 0 ≤ mass c := sum_nonneg fun _ _ ↦ norm_nonneg _
  have hl : (0 : ℝ) < L := lt_of_le_of_lt (div_nonneg hm (neg_pos.mpr ht).le) h
  have hp : 0 < -(leading b c t).re - mass c * (1 / (L : ℝ)) := by
    rw [sub_pos, ← div_eq_mul_one_div, div_lt_iff₀ hl, mul_comm]
    exact (div_lt_iff₀ (neg_pos.mpr ht)).mp h
  let A := box (phase b) (boxSize k L)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * cost b A * (boxSize k L : ℝ) ^ k * mass c /
    (-(leading b c t).re - mass c * (1 / (L : ℝ))))
  exact ⟨N, negative_block b c hb t L N (by exact_mod_cast hl) (cost_nonneg b A)
    (cost_separated b A) ((div_lt_iff₀ hp).mp hN)⟩

theorem eventual_leading (b c : Fin k → ℂ) (hb : ∀ i, ‖b i‖ ≤ 1)
    (h : ∀ᶠ n in atTop, 0 ≤ (signal b c n).re) (t : ℕ) : 0 ≤ (leading b c t).re := by
  obtain ⟨m, hm⟩ := eventually_atTop.mp h
  by_contra! ht
  obtain ⟨N, hN⟩ := bounded_gaps b c hb t ht
  obtain ⟨n, _, hn⟩ := hN m
  exact hn.not_ge (hm _ (Nat.le_add_right m n))

theorem pure_iff (b c : Fin k → ℂ) (hb : ∀ i, ‖b i‖ = 1) :
    (∀ᶠ n in atTop, 0 ≤ (signal b c n).re) ↔ ∀ n, 0 ≤ (signal b c n).re := by
  refine ⟨fun h t ↦ ?_, fun h ↦ Eventually.of_forall h⟩
  simpa [signal, leading, topPower, hb] using eventual_leading b c (fun i ↦ (hb i).le) h t

end ArithmeticJets.PhaseBox
