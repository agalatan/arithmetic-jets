module

public import ArithmeticJets.FueterCollisions
public import Mathlib.NumberTheory.Multiplicity
public import Mathlib.Data.Int.ModEq

/-!
# Lifting a rational power-sum collision at three

Use primitive integer coordinates. A common power of three in either coordinate pair
forces an exponentially large difference in the other pair. Outside those cases the
valuations of the two differences are separated by exactly one.
-/

@[expose] public section

namespace ArithmeticJets.FueterPolya

/-- Odd powering acts as the identity on the three residue classes. -/
theorem odd_pow_mod_three {n : ℕ} (hn : Odd n) (x : ℤ) : x ^ n ≡ x [ZMOD 3] := by
  have h : x ≡ 0 [ZMOD 3] ∨ x ≡ 1 [ZMOD 3] ∨ x ≡ -1 [ZMOD 3] := by
    simp only [Int.modEq_iff_dvd]
    omega
  rcases h with h | h | h
  · exact (show x ^ n ≡ 0 [ZMOD 3] by simpa [zero_pow hn.pos.ne'] using h.pow n).trans h.symm
  · exact (show x ^ n ≡ 1 [ZMOD 3] by simpa using h.pow n).trans h.symm
  · exact (show x ^ n ≡ -1 [ZMOD 3] by simpa [hn.neg_pow] using h.pow n).trans h.symm

theorem three_dvd_pow_gap {n : ℕ} (hn : Odd n) {x y : ℤ} :
    3 ∣ x ^ n - y ^ n ↔ 3 ∣ x - y := by
  rw [← Int.modEq_iff_dvd, ← Int.modEq_iff_dvd]
  exact ⟨fun h ↦ (odd_pow_mod_three hn y).symm.trans (h.trans (odd_pow_mod_three hn x)),
    fun h ↦ h.pow n⟩

/-- The factor lost in descending to a linear gap is only the 3-part of n. -/
theorem three_gap_descent {n j : ℕ} (hn : Odd n) {x y : ℤ}
    (hu : ¬ (3 ∣ x ∧ 3 ∣ y)) (hd : 3 ^ j ∣ x ^ n - y ^ n) :
    3 ^ (j - n.factorization 3) ∣ x - y := by
  by_cases hj : j ≤ n.factorization 3
  · simp [Nat.sub_eq_zero_of_le hj]
  have hxy := (three_dvd_pow_gap hn).mp ((dvd_pow_self _ (by omega : j ≠ 0)).trans hd)
  have hx : ¬ 3 ∣ x := by omega
  have h := pow_dvd_iff_le_emultiplicity.mp hd
  have hv : FiniteMultiplicity 3 n :=
    Nat.finiteMultiplicity_iff.mpr ⟨by norm_num, hn.pos⟩
  have he := Int.emultiplicity_pow_sub_pow Nat.prime_three ⟨1, rfl⟩
    hxy hx n
  norm_num only [Nat.cast_ofNat] at he
  rw [he, hv.emultiplicity_eq_multiplicity, Nat.multiplicity_eq_factorization Nat.prime_three] at h
  rw [pow_dvd_iff_le_emultiplicity, ← ENat.add_le_add_iff_right
    (ENat.natCast_ne_top (n.factorization 3)), ← Nat.cast_add, Nat.sub_add_cancel (by omega)]
  exact h

/-- A common power in a,c loses one factor of three to the coefficient. -/
theorem first_pair_descent {n k : ℕ} (hn : Odd n) {a b c d : ℤ}
    (he : a ^ n - c ^ n = 3 * (d ^ n - b ^ n))
    (ha : 3 ^ k ∣ a) (hc : 3 ^ k ∣ c) (hu : ¬ (3 ∣ d ∧ 3 ∣ b)) :
    3 ^ (k * n - 1 - n.factorization 3) ∣ d - b := by
  apply three_gap_descent hn hu
  by_cases hk : k * n = 0
  · simp [hk]
  have h : 3 ^ (k * n) ∣ a ^ n - c ^ n := by
    rw [pow_mul]
    exact dvd_sub (pow_dvd_pow_of_dvd ha n) (pow_dvd_pow_of_dvd hc n)
  rw [he, ← Nat.sub_add_cancel (by omega : 1 ≤ k * n), pow_succ'] at h
  exact (mul_dvd_mul_iff_left (by norm_num : (3 : ℤ) ≠ 0)).mp h

/-- The coefficient instead contributes an extra power when b,d are both divisible. -/
theorem second_pair_descent {n k : ℕ} (hn : Odd n) {a b c d : ℤ}
    (he : a ^ n - c ^ n = 3 * (d ^ n - b ^ n))
    (hb : 3 ^ k ∣ b) (hd : 3 ^ k ∣ d) (hu : ¬ (3 ∣ a ∧ 3 ∣ c)) :
    3 ^ (k * n + 1 - n.factorization 3) ∣ a - c := by
  apply three_gap_descent hn hu
  rw [he, pow_succ', pow_mul]
  exact mul_dvd_mul_left _ (dvd_sub (pow_dvd_pow_of_dvd hd n) (pow_dvd_pow_of_dvd hb n))

/-- The local size bound when either coordinate pair has a common factor of three. -/
theorem three_collision_size {n : ℕ} (hn : Odd n) {a b c d : ℤ}
    (hne : (a, b) ≠ (c, d)) (he : a ^ n + 3 * b ^ n = c ^ n + 3 * d ^ n)
    (hprim : ¬ (3 ∣ a ∧ 3 ∣ b ∧ 3 ∣ c ∧ 3 ∣ d))
    (hdiv : 3 ∣ a ∨ (3 ∣ b ∧ 3 ∣ d)) :
    3 ^ (n - 1 - n.factorization 3) ≤ 2 * size a b c d := by
  have h : a ^ n - c ^ n = 3 * (d ^ n - b ^ n) := by linarith
  have hac : a ≠ c := by
    intro heq
    subst c
    exact hne (Prod.ext rfl (hn.pow_inj.mp (by dsimp; linarith)))
  have hdb : d ≠ b := by
    intro heq
    subst d
    exact hac (hn.pow_inj.mp (by linarith))
  rcases hdiv with ha | ⟨hb, hd⟩
  · have hmod := (three_dvd_pow_gap hn).mp (show 3 ∣ a ^ n - c ^ n by rw [h]; simp)
    have hc : 3 ∣ c := by omega
    have hl := first_pair_descent (k := 1) hn h (by simpa) (by simpa) (by omega)
    rw [one_mul] at hl
    refine (Int.le_abs_of_dvd (sub_ne_zero.mpr hdb) hl).trans ?_
    simp only [size, abs_eq_max_neg]
    omega
  · have hl := second_pair_descent (k := 1) hn h (by simpa) (by simpa) (by omega)
    rw [one_mul] at hl
    refine (pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 3)
      (by omega : n - 1 - n.factorization 3 ≤ n + 1 - n.factorization 3)).trans ?_
    refine (Int.le_abs_of_dvd (sub_ne_zero.mpr hac) hl).trans ?_
    simp only [size, abs_eq_max_neg]
    omega

/-- Outside the two divisible pairs the first gap has exactly one more factor of three.
The exponent may itself be divisible by three. -/
theorem three_gap_shift {n : ℕ} (hn : Odd n) {a b c d : ℤ}
    (he : a ^ n - c ^ n = 3 * (d ^ n - b ^ n))
    (ha : ¬ 3 ∣ a) (hu : ¬ (3 ∣ d ∧ 3 ∣ b)) :
    emultiplicity 3 (a - c) = 1 + emultiplicity 3 (d - b) := by
  have hac := (three_dvd_pow_gap hn).mp (show 3 ∣ a ^ n - c ^ n by rw [he]; simp)
  have hp : Prime (3 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_three
  have h3 : emultiplicity (3 : ℤ) 3 = 1 := by
    simpa using emultiplicity_pow_self_of_prime hp 1
  have hl := Int.emultiplicity_pow_sub_pow Nat.prime_three ⟨1, rfl⟩ hac ha n
  norm_num only [Nat.cast_ofNat] at hl
  rw [he, emultiplicity_mul hp, h3] at hl
  by_cases hdb : 3 ∣ d - b
  · have hd : ¬ 3 ∣ d := by omega
    have hr := Int.emultiplicity_pow_sub_pow Nat.prime_three ⟨1, rfl⟩ hdb hd n
    norm_num only [Nat.cast_ofNat] at hr
    rw [hr, ← add_assoc] at hl
    have hv : FiniteMultiplicity 3 n :=
      Nat.finiteMultiplicity_iff.mpr ⟨by norm_num, hn.pos⟩
    have hv' := finiteMultiplicity_iff_emultiplicity_ne_top.mp hv
    exact le_antisymm ((ENat.add_le_add_iff_right hv').mp hl.ge)
      ((ENat.add_le_add_iff_right hv').mp hl.le)
  · have hpw := mt (three_dvd_pow_gap hn).mp hdb
    rw [emultiplicity_eq_zero.mpr hpw, add_zero] at hl
    rw [emultiplicity_eq_zero.mpr hdb, add_zero]
    have hlo := pow_dvd_iff_le_emultiplicity.mp (show (3 : ℤ) ^ 1 ∣ a - c by simpa)
    exact le_antisymm (le_self_add.trans hl.ge) (by simpa using hlo)

end ArithmeticJets.FueterPolya
