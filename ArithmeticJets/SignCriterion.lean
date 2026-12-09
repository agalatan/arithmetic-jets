-- ArithmeticJets/SignCriterion.lean
module

public import ArithmeticJets.PositiveFilter
public import ArithmeticJets.PhasePower
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-! # A spectral criterion for a uniform one-sided window -/

@[expose] public section
noncomputable section
namespace ArithmeticJets.SignGap

open Polynomial ArithmeticJets.Skolem

/-- All solutions, all starting positions, one common finite window. -/
def Window (p : ℂ[X]) (L : ℕ) : Prop :=
  ∀ u : SeqC, aeval shift p u = 0 → ∀ m : ℕ,
    (∀ j ≤ L, 0 ≤ (u (m + j)).re) → (u m).re = 0

/-- A nonnegative real root gives a counterexample even when the root is zero. -/
theorem Window.no_root {p : ℂ[X]} {L : ℕ} (h : Window p L)
    (t : ℝ) (ht : 0 ≤ t) : ¬p.IsRoot (t : ℂ) := by
  intro he
  let x : SeqC := fun n ↦ (t : ℂ) ^ n
  have hx : shift x = (t : ℂ) • x := by
    funext n
    exact pow_succ' _ _
  have hx' : aeval shift p x = 0 := by
    rw [Module.End.aeval_apply_of_mem_apply_eq_smul hx, show p.eval (t : ℂ) = 0 from he,
      zero_smul]
  have hw := h x hx' 0 (by
    intro j _
    simpa only [x, zero_add, ← Complex.ofReal_pow, Complex.ofReal_re] using pow_nonneg ht j)
  simp [x] at hw

/-- Real roots on the right half-line are precisely the obstruction to turning
every root into the closed left half-plane in bounded time. -/
theorem root_alternative {p : ℂ[X]} (hp : ∀ t : ℝ, 0 ≤ t → ¬p.IsRoot (t : ℂ))
    {z : ℂ} (hz : p.IsRoot z) : z ≠ 0 ∧ (z.re ≤ 0 ∨ z ≠ star z) := by
  refine ⟨fun h ↦ hp 0 le_rfl (by simpa [h] using hz), ?_⟩
  refine or_iff_not_imp_left.mpr fun h he ↦ hp z.re (le_of_not_ge h) ?_
  have hi := congrArg Complex.im he
  simp at hi
  rwa [show (z.re : ℂ) = z by apply Complex.ext <;> simp; linarith]

/-- Passing from a bound on each frequency to a window costs at most twice the degree. -/
theorem window_of_powers {p : ℂ[X]} (hm : p.Monic) (N : ℕ)
    (h : ∀ z ∈ p.roots, z ≠ 0 ∧ ∃ n : ℕ, n ≤ N ∧ (z ^ n).re ≤ 0) :
    Window p (p.natDegree * (2 * N)) := by
  have hs := IsAlgClosed.splits p
  intro u hu m hw
  rw [hs.eq_prod_roots_of_monic hm] at hu
  rw [hs.natDegree_eq_card_roots] at hw
  exact filter_window p.roots N h u hu m hw

/-- The criterion is exact, with no simplicity or integrality assumptions. -/
theorem window_iff {p : ℂ[X]} (hm : p.Monic) :
    (∃ L, Window p L) ↔ ∀ t : ℝ, 0 ≤ t → ¬p.IsRoot (t : ℂ) := by
  constructor
  · rintro ⟨L, h⟩
    exact h.no_root
  intro hp
  classical
  let D (z : ℂ) := ⌈‖z‖ / ‖z - star z‖⌉₊
  let B := p.roots.toFinset.sup D + 1
  refine ⟨_, window_of_powers hm (4 * B) ?_⟩
  intro z hz
  obtain ⟨hn, ha⟩ := root_alternative hp (mem_roots'.mp hz).2
  refine ⟨hn, phase_power (by unfold B; omega) z hn (ha.imp_right fun h ↦ ?_)⟩
  have hd : D z ≤ B :=
    (Finset.le_sup (f := D) (Multiset.mem_toFinset.mpr hz)).trans (Nat.le_succ _)
  exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr h))).mp (Nat.ceil_le.mp hd)

end ArithmeticJets.SignGap
