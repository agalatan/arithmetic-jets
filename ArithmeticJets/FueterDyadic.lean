module

public import ArithmeticJets.FueterCenters
public import Mathlib.NumberTheory.Multiplicity

/-!
# Recovering an odd endpoint ratio modulo a power of two

In an odd gap, exactly one signed endpoint survives modulo two after taking powers.
The even endpoint vanishes modulo the much larger modulus 2ⁿ.
-/

@[expose] public section

namespace ArithmeticJets.FueterPolya

/-- Select the odd signed endpoint, retaining the entire power difference modulo 2ⁿ. -/
theorem odd_gap_endpoint {n : ℕ} (hn : Odd n) {a c : ℤ} (hg : ¬ (2 : ℤ) ∣ a - c) :
    ∃ r : ℤ, (r = a ∨ r = -c) ∧ Odd r ∧ |r| ≤ max |a| |c| ∧
      (2 : ℤ) ^ n ∣ a ^ n - c ^ n - r ^ n := by
  by_cases ha : (2 : ℤ) ∣ a
  · refine ⟨-c, Or.inr rfl, ?_, ?_, ?_⟩
    · rw [Int.odd_iff]; omega
    · rw [abs_neg]; exact le_max_right ..
    · rw [hn.neg_pow, show a ^ n - c ^ n - -c ^ n = a ^ n by ring]
      exact pow_dvd_pow_of_dvd ha n
  · refine ⟨a, Or.inl rfl, ?_, le_max_left .., ?_⟩
    · rw [Int.odd_iff]; omega
    · have hc : (2 : ℤ) ∣ c := by omega
      rw [show a ^ n - c ^ n - a ^ n = -(c ^ n) by ring]
      exact dvd_neg.mpr (pow_dvd_pow_of_dvd hc n)

/-- A necessary congruence for a collision with odd gaps, including the endpoint signs. -/
theorem odd_collision_residue {n : ℕ} (hn : Odd n) {a b c d : ℤ}
    (he : a ^ n + 3 * b ^ n = c ^ n + 3 * d ^ n)
    (hac : ¬ (2 : ℤ) ∣ a - c) (hdb : ¬ (2 : ℤ) ∣ d - b) :
    ∃ r s : ℤ, (r = a ∨ r = -c) ∧ (s = d ∨ s = -b) ∧ Odd r ∧ Odd s ∧
      |r| ≤ max |a| |c| ∧ |s| ≤ max |d| |b| ∧ (2 : ℤ) ^ n ∣ r ^ n - 3 * s ^ n := by
  obtain ⟨r, hr, ho, hb, hd⟩ := odd_gap_endpoint hn hac
  obtain ⟨s, hs, ho', hb', hd'⟩ := odd_gap_endpoint hn hdb
  refine ⟨r, s, hr, hs, ho, ho', hb, hb', ?_⟩
  rw [show r ^ n - 3 * s ^ n =
      3 * (d ^ n - b ^ n - s ^ n) - (a ^ n - c ^ n - r ^ n) by linarith]
  exact dvd_sub (dvd_mul_of_dvd_right hd' _) hd

/-- Two odd ratios with n-th powers congruent to three modulo 2ⁿ coincide modulo 2ⁿ. -/
theorem odd_ratio_dvd {n : ℕ} (hn : Odd n) {r s u v : ℤ}
    (hr : Odd r) (hs : Odd s) (hu : Odd u) (hv : Odd v)
    (hrs : (2 : ℤ) ^ n ∣ r ^ n - 3 * s ^ n) (huv : (2 : ℤ) ^ n ∣ u ^ n - 3 * v ^ n) :
    (2 : ℤ) ^ n ∣ r * v - u * s := by
  have hd : (2 : ℤ) ^ n ∣ (r * v) ^ n - (u * s) ^ n := by
    rw [show (r * v) ^ n - (u * s) ^ n =
      (r ^ n - 3 * s ^ n) * v ^ n - (u ^ n - 3 * v ^ n) * s ^ n by
        rw [mul_pow, mul_pow]
        ring]
    exact dvd_sub (dvd_mul_of_dvd_left hrs _) (dvd_mul_of_dvd_left huv _)
  have he := ((hr.mul hv).sub_odd (hu.mul hs)).two_dvd
  have hx : ¬ (2 : ℤ) ∣ r * v := mt even_iff_two_dvd.mpr (Int.not_even_iff_odd.mpr (hr.mul hv))
  have hn' : ¬ (2 : ℤ) ∣ (n : ℤ) := mt Int.ofNat_dvd_natCast.mp hn.not_two_dvd_nat
  rw [pow_dvd_iff_le_emultiplicity,
    emultiplicity_pow_sub_pow_of_prime Int.prime_two he hx hn',
    ← pow_dvd_iff_le_emultiplicity] at hd
  exact hd

/-- In a box whose maximum cross difference is below the modulus, the ratios agree exactly. -/
theorem odd_ratio_eq {n : ℕ} (hn : Odd n) {r s u v : ℤ}
    (hr : Odd r) (hs : Odd s) (hu : Odd u) (hv : Odd v)
    (hrs : (2 : ℤ) ^ n ∣ r ^ n - 3 * s ^ n) (huv : (2 : ℤ) ^ n ∣ u ^ n - 3 * v ^ n)
    {B : ℤ} (hB : 2 * B ^ 2 < 2 ^ n) (hrB : |r| ≤ B) (hsB : |s| ≤ B)
    (huB : |u| ≤ B) (hvB : |v| ≤ B) : r * v = u * s := by
  have hB₀ := (abs_nonneg r).trans hrB
  have hlt : |r * v - u * s| < 2 ^ n := by
    refine lt_of_le_of_lt ((abs_sub _ _).trans ?_) hB
    rw [abs_mul, abs_mul, two_mul, sq]
    exact add_le_add (mul_le_mul hrB hvB (abs_nonneg _) hB₀)
      (mul_le_mul huB hsB (abs_nonneg _) hB₀)
  apply sub_eq_zero.mp
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (odd_ratio_dvd hn hr hs hu hv hrs huv)
  rw [← Int.ofNat_lt, Int.natCast_natAbs, Int.natCast_natAbs]
  exact hlt.trans_le (le_abs_self _)

end ArithmeticJets.FueterPolya
