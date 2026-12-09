module

public import ArithmeticJets.DifferenceHeight.Centered
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# An integral quadruple with primitive differences

The two differences from zero to the intermediate coordinates generate the unit
ideal. The largest absolute difference is the distance between the endpoints.
-/

@[expose] public section

set_option autoImplicit false

namespace ArithmeticJets.DifferenceHeight

/-- The intermediate coordinates are coprime and their product is the last entry. -/
def quad (p : ℕ) : Fin 4 → ℚ :=
  ![0, (p : ℚ), 2 * (p : ℚ) - 1, (p : ℚ) * (2 * (p : ℚ) - 1)]

/-- The projective difference height is exactly the logarithm of the diameter. -/
theorem quad_height (p : ℕ) (hp : 2 ≤ p) :
    height (quad p) = Real.log ((p : ℝ) * (2 * (p : ℝ) - 1)) := by
  let y : Fin 4 → ℤ := ![0, (p : ℤ), 2 * (p : ℤ) - 1, (p : ℤ) * (2 * (p : ℤ) - 1)]
  let d := fun a : Fin 4 × Fin 4 ↦ y a.1 - y a.2
  have he (i : Fin 4) : quad p i = (y i : ℚ) := by
    fin_cases i <;> simp [quad, y]
  have hg : Finset.univ.gcd d = 1 := by
    rw [← Finset.normalize_gcd, normalize_eq_one, isUnit_iff_dvd_one]
    have h : 2 * d (1, 0) - d (2, 0) = 1 := by simp [d, y]
    rw [← h]
    exact dvd_sub (dvd_mul_of_dvd_right (Finset.gcd_dvd (Finset.mem_univ _)) _)
      (Finset.gcd_dvd (Finset.mem_univ _))
  have hi (i : Fin 4) : 0 ≤ y i ∧ y i ≤ y 3 := by
    have hp' : (2 : ℤ) ≤ p := by exact_mod_cast hp
    fin_cases i <;> constructor <;> simp [y] <;> nlinarith
  have hd : (⨆ a, |d a|) = y 3 := by
    apply le_antisymm
    · refine ciSup_le fun a ↦ abs_le.mpr ?_
      dsimp [d]
      constructor <;> linarith [(hi a.1).1, (hi a.1).2, (hi a.2).1, (hi a.2).2]
    · refine Finite.le_ciSup_of_le (3, 0) ?_
      simpa [d, show y 0 = 0 from rfl] using le_abs_self (y 3)
  have heq : (fun a : Fin 4 × Fin 4 ↦ quad p a.1 - quad p a.2) = Int.cast ∘ d := by
    funext a
    simp [he, d]
  rw [height, heq, Rat.logHeight_eq_max_abs_of_gcd_eq_one hg, hd]
  simp [y]

/-- A lower bound in the form needed for comparison with the three-point heights. -/
theorem quad_lower (p : ℕ) (hp : 2 ≤ p) :
    Real.log ((p : ℝ) * (2 * (p : ℝ) - 1)) ≤ height (quad p) :=
  (quad_height p hp).ge

end ArithmeticJets.DifferenceHeight
