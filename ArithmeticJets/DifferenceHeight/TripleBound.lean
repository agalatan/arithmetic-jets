module

public import ArithmeticJets.DifferenceHeight.Quadruple
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Every three-point restriction of the quadruple has small height

Removing an entry leaves three points in an interval which, after an
invertible affine change of coordinates, has integral length at most twice p.
-/

@[expose] public section

set_option autoImplicit false

namespace ArithmeticJets.DifferenceHeight

open Height

/-- Two integral offsets in a common interval bound the three-point height.
Adjoining one makes the representative primitive even when the offsets are not. -/
theorem integral_triple_le (y : Fin 3 → ℚ) (a b M : ℤ) (c : ℚ) (hc : c ≠ 0)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ M) (hm : 1 ≤ M)
    (h₁ : y 1 - y 0 = c * a) (h₂ : y 2 - y 0 = c * b) :
    height y ≤ Real.log M := by
  let t : Fin 4 → ℤ := ![a, b, a - b, 1]
  have hg : Finset.univ.gcd t = 1 := by
    rw [← Finset.normalize_gcd, normalize_eq_one, isUnit_iff_dvd_one]
    exact Finset.gcd_dvd (f := t) (Finset.mem_univ (3 : Fin 4))
  have hl : 1 ≤ ⨆ i, |t i| := by
    refine Finite.le_ciSup_of_le (3 : Fin 4) ?_
    simp [t]
  have hu : (⨆ i, |t i|) ≤ M := by
    apply ciSup_le
    intro i
    fin_cases i <;> simp [t, abs_le] <;> omega
  have he : ![y 1 - y 0, y 2 - y 0, y 1 - y 2] =
      c • (((↑) : ℤ → ℚ) ∘ t ∘ Fin.castSucc) := by
    have h₃ : y 1 - y 2 = c * (a - b : ℚ) := by rw [mul_sub, ← h₁, ← h₂]; ring
    funext i
    fin_cases i <;> simp [t, h₁, h₂, h₃]
  rw [three, he, logHeight_smul_eq_logHeight _ hc]
  refine (logHeight_comp_le Fin.castSucc (((↑) : ℤ → ℚ) ∘ t)).trans ?_
  rw [Rat.logHeight_eq_max_abs_of_gcd_eq_one hg]
  exact Real.log_le_log (Int.cast_pos.mpr (by omega)) (Int.cast_le.mpr hu)

/-- The four deletions have integral diameters at most 2p after scaling by
the respective common factors p−1, 2p−1, p and 1. -/
theorem quad_omit_le (p : ℕ) (hp : 2 ≤ p) (i : Fin 4) :
    height (quad p ∘ i.succAbove) ≤ Real.log (2 * (p : ℝ)) := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  rw [show 2 * (p : ℝ) = ((2 * (p : ℤ) : ℤ) : ℝ) by simp]
  fin_cases i
  · apply integral_triple_le _ 1 (2 * p) _ (p - 1 : ℚ)
    all_goals first | omega | linarith | norm_num [Fin.succAbove, quad]
    all_goals ring
  · apply integral_triple_le _ 1 p _ (2 * p - 1 : ℚ)
    all_goals first | omega | linarith | norm_num [Fin.succAbove, quad]
    ring
  · apply integral_triple_le _ 1 (2 * (p : ℤ) - 1) _ (p : ℚ)
    all_goals first | omega | linarith | norm_num [Fin.succAbove, quad]
  · apply integral_triple_le _ p (2 * (p : ℤ) - 1) _ 1
    all_goals first | omega | linarith | norm_num [Fin.succAbove, quad]

end ArithmeticJets.DifferenceHeight
