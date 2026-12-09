module

public import ArithmeticJets.FueterDyadic

/-!
# Integer boxes for Fermat and Mersenne prime exponents

When the exponent is one more or one less than a power of two, the odd endpoint
congruence becomes linear modulo four times that power of two.
-/

@[expose] public section

set_option autoImplicit false

namespace ArithmeticJets.FueterPolya

/-- Multiplication by both endpoints turns a power congruence at exponent
one below the period into a congruence of the inverse ratio. -/
theorem inverse_endpoint_mod {q : ℕ} {r s M : ℤ}
    (hr : r ^ (q + 1) ≡ 1 [ZMOD M]) (hs : s ^ (q + 1) ≡ 1 [ZMOD M])
    (h : M ∣ r ^ q - 3 * s ^ q) : M ∣ s - 3 * r := by
  have he : r ^ q ≡ 3 * s ^ q [ZMOD M] := (Int.modEq_iff_dvd.mpr h).symm
  apply Int.modEq_iff_dvd.mp
  symm
  calc
    s = 1 * s := by ring
    _ ≡ r ^ (q + 1) * s [ZMOD M] := hr.symm.mul_right s
    _ = r ^ q * (r * s) := by ring
    _ ≡ 3 * s ^ q * (r * s) [ZMOD M] := he.mul_right _
    _ = 3 * r * s ^ (q + 1) := by ring
    _ ≡ 3 * r * 1 [ZMOD M] := hs.mul_left _
    _ = 3 * r := by ring

/-- At one above the period, the odd endpoint ratio itself is three modulo M. -/
theorem direct_endpoint_mod {k : ℕ} {r s M : ℤ}
    (hr : r ^ k ≡ 1 [ZMOD M]) (hs : s ^ k ≡ 1 [ZMOD M])
    (h : M ∣ r ^ (k + 1) - 3 * s ^ (k + 1)) : M ∣ r - 3 * s := by
  rw [pow_succ, pow_succ] at h
  have he : r ^ k * r ≡ 3 * (s ^ k * s) [ZMOD M] := (Int.modEq_iff_dvd.mpr h).symm
  have ht := ((hr.symm.mul_right r).trans he).trans ((hs.mul_right s).mul_left 3)
  simpa only [one_mul] using Int.modEq_iff_dvd.mp ht.symm

/-- The period modulus is the integer 4 times the period. -/
theorem period_modulus (m : ℕ) :
    (2 : ℤ) ^ (m + 2) = 4 * (↑(2 ^ m : ℕ) : ℤ) := by
  push_cast
  ring

end ArithmeticJets.FueterPolya
