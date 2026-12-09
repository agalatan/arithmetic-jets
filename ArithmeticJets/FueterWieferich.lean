module

public import ArithmeticJets.FueterDyadic

/-!
# The zero fiber at the exponent prime

On the line a + 3b = 0 modulo q the next digit of the value is controlled
by the base-three Fermat quotient. At q = 11 this digit vanishes identically.
-/

@[expose] public section

namespace ArithmeticJets.FueterPolya

/-- Away from the exceptional primes the coefficient loses at most one factor of q. -/
theorem wieferich_cancel {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q)
    (hnw : ¬ (q : ℤ) ^ 2 ∣ (3 : ℤ) ^ (q - 1) - 1) {x : ℤ}
    (hd : (q : ℤ) ^ 2 ∣ 3 * ((3 : ℤ) ^ (q - 1) - 1) * x) : (q : ℤ) ∣ x := by
  have hp := Nat.prime_iff_prime_int.mp hq
  have h3 : ¬ (q : ℤ) ∣ 3 := by
    intro h
    have := Int.le_abs_of_dvd (by norm_num : (3 : ℤ) ≠ 0) h
    norm_num at this
    omega
  by_contra hx
  exact hnw (hp.pow_dvd_of_dvd_mul_left 2 h3 (hp.pow_dvd_of_dvd_mul_right 2 hx hd))

/-- The exception at eleven is genuine even for a coprime input pair. -/
theorem eleven_zero_lift :
    (11 : ℤ) ^ 2 ∣ 3 ^ 10 - 1 ∧
    (11 : ℤ) ^ 2 ∣ (-3) ^ 11 + 3 * 1 ^ 11 ∧ ¬ (11 : ℤ) ∣ 1 := by
  norm_num

end ArithmeticJets.FueterPolya
