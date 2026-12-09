module

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Int.Basic

/-!
# Missing values of rational polynomials with diagonal leading form

At large p-adic inputs, the leading terms have distinct valuations modulo the degree.
Reciprocal powers with exponent one more than a multiple of the degree avoid both classes.
-/

@[expose] public section

namespace ArithmeticJets.FueterPolya

/-- The valuation of the target cannot be the valuation of either leading term. -/
theorem inverse_class_gap {n : ℕ} (hn : 3 ≤ n) (k : ℕ) (u : ℤ) :
    -((n : ℤ) * k + 1) ≠ n * u ∧ -((n : ℤ) * k + 1) ≠ 1 + n * u := by
  constructor
  · intro h
    have hd : (n : ℤ) ∣ 1 := ⟨-u - k, by linarith⟩
    have := Int.eq_zero_of_dvd_of_nonneg_of_lt (by norm_num) (by omega) hd
    omega
  · intro h
    have hd : (n : ℤ) ∣ 2 := ⟨-u - k, by linarith⟩
    have := Int.eq_zero_of_dvd_of_nonneg_of_lt (by norm_num) (by omega) hd
    omega

/-- Below any valuation threshold there is a rational number in a missing class. -/
theorem missing_class_below {p n : ℕ} (hp : p.Prime) (hn : 3 ≤ n) (B : ℤ) :
    ∃ z : ℚ, z ≠ 0 ∧ padicValRat p z < B ∧
      ∀ u : ℤ, padicValRat p z ≠ n * u ∧ padicValRat p z ≠ 1 + n * u := by
  have : Fact p.Prime := ⟨hp⟩
  let k := B.natAbs
  refine ⟨((p : ℚ) ^ (n * k + 1))⁻¹, inv_ne_zero (pow_ne_zero _ (by exact_mod_cast hp.ne_zero)), ?_⟩
  rw [padicValRat.self_pow_inv]
  push_cast
  refine ⟨?_, inverse_class_gap hn k⟩
  have hk : -(k : ℤ) ≤ B := by unfold k; omega
  have hnk := Nat.mul_le_mul_right k (show 1 ≤ n by omega)
  rw [one_mul] at hnk
  have : (k : ℤ) ≤ n * (k : ℤ) := by exact_mod_cast hnk
  omega

end ArithmeticJets.FueterPolya
