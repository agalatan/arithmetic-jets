module

public import ArithmeticJets.SharpMordell.Defs

/-!
# An interval of generators for the large pole orders

For positive genus, subtracting the first order in the interval reduces every
order at or above the omitted endpoint to a strictly smaller admissible order.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpMordellConjecture

/-- An additive predicate holds above the conductor once it holds in the first block. -/
theorem disc_window {P : ℕ → Prop} {g : ℕ} (hg : 0 < g)
    (hadd : ∀ i j, P i → P j → P (i + j)) :
    (∀ k ∈ Set.Ico (2 * g) (4 * g), P k) ↔ ∀ k, 2 * g ≤ k → P k := by
  refine ⟨fun h k => ?_, fun h k hk => h k hk.1⟩
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    by_cases hlt : k < 4 * g
    · exact h k ⟨hk, hlt⟩
    have h₁ := h (2 * g) ⟨le_rfl, by omega⟩
    have h₂ := ih (k - 2 * g) (by omega) (by omega)
    exact Nat.add_sub_of_le hk ▸ hadd (2 * g) (k - 2 * g) h₁ h₂

/-- The upper endpoint comes from doubling the lower one, or from zero in genus zero. -/
theorem disc_window_endpoint {P : ℕ → Prop} (g : ℕ) (hzero : P 0)
    (hadd : ∀ i j, P i → P j → P (i + j)) :
    (∀ k ∈ Set.Icc (2 * g) (4 * g), P k) ↔ ∀ k ∈ Set.Ico (2 * g) (4 * g), P k := by
  refine ⟨fun h k hk => h k ⟨hk.1, hk.2.le⟩, fun h k hk => ?_⟩
  by_cases hg : 0 < g
  · exact (disc_window hg hadd).mp h k hk.1
  obtain ⟨_, hu⟩ := hk
  have : k = 0 := by omega
  exact this.symm ▸ hzero

end SharpMordellConjecture
