module

public import ArithmeticJets.FueterDyadic

/-!
# Prime factors of the common value of a collision

A prime of the common value outside the determinant gives both a nontrivial
root of unity and a power residue condition on three. For separately primitive
input pairs, lifting at the remaining primes controls their full multiplicities.
-/

@[expose] public section

set_option autoImplicit false

namespace ArithmeticJets.FueterPolya

/-- The common value divides the power difference of the two cross products. -/
theorem value_cross_dvd {n : ℕ} {a b c d : ℤ}
    (he : a ^ n + 3 * b ^ n = c ^ n + 3 * d ^ n) :
    a ^ n + 3 * b ^ n ∣ (a * d) ^ n - (b * c) ^ n := by
  refine ⟨d ^ n - b ^ n, ?_⟩
  rw [mul_pow, mul_pow]
  linear_combination b ^ n * he

/-- Distinct residues with the same positive power are both units. -/
theorem escape_units {p n : ℕ} (hp : p.Prime) (hn : 0 < n) {x y : ℤ}
    (he : (p : ℤ) ∣ x ^ n - y ^ n) (hne : ¬ (p : ℤ) ∣ x - y) :
    ¬ (p : ℤ) ∣ x ∧ ¬ (p : ℤ) ∣ y := by
  have hp' := Nat.prime_iff_prime_int.mp hp
  constructor
  · intro hx
    have hy := (dvd_sub_right (dvd_pow hx hn.ne')).mp he
    exact hne (dvd_sub hx (hp'.dvd_of_dvd_pow hy))
  · intro hy
    have hx := (dvd_sub_left (dvd_pow hy hn.ne')).mp he
    exact hne (dvd_sub (hp'.dvd_of_dvd_pow hx) hy)

/-- A prime above 13 divides none of the first three even power differences. -/
theorem escape_small_indices {p t : ℕ} (hp : p.Prime) (hp13 : 13 < p)
    (ht : t = 2 ∨ t = 4 ∨ t = 6) (hd : (p : ℤ) ∣ (3 : ℤ) ^ t - 1) : False := by
  have h2 : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have h5 : ¬ p ∣ 5 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have h7 : ¬ p ∣ 7 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have h13 : ¬ p ∣ 13 := Nat.not_dvd_of_pos_of_lt (by omega) hp13
  rcases ht with rfl | rfl | rfl
  · have hh : p ∣ 2 ^ 3 := by norm_num at hd ⊢; exact_mod_cast hd
    exact h2 (hp.dvd_of_dvd_pow hh)
  · have hh : p ∣ 2 ^ 4 * 5 := by norm_num at hd ⊢; exact_mod_cast hd
    exact (hp.dvd_mul.mp hh).elim (fun h ↦ h2 (hp.dvd_of_dvd_pow h)) h5
  · have hh : p ∣ 2 ^ 3 * (7 * 13) := by norm_num at hd ⊢; exact_mod_cast hd
    exact (hp.dvd_mul.mp hh).elim (fun h ↦ h2 (hp.dvd_of_dvd_pow h)) (hp.not_dvd_mul h7 h13)

end ArithmeticJets.FueterPolya
