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

theorem odd_two_power_mod {r : ℤ} (hr : Odd r) {m : ℕ} (hm : 1 ≤ m) :
    r ^ (2 ^ m) ≡ 1 [ZMOD (2 : ℤ) ^ (m + 2)] := by
  rw [Int.modEq_iff_dvd]
  induction m, hm using Nat.le_induction with
  | base =>
    rw [pow_one, show 1 - r ^ 2 = (1 - r) * (1 + r) by ring]
    rw [Int.odd_iff] at hr
    rcases (show 4 ∣ 1 - r ∨ 4 ∣ 1 + r by omega) with h | h
    · exact mul_dvd_mul h (by omega : 2 ∣ 1 + r)
    · exact mul_dvd_mul (by omega : 2 ∣ 1 - r) h
  | succ k _ ih =>
    rw [pow_succ (2 : ℕ), pow_mul, show 1 - (r ^ (2 ^ k)) ^ 2 =
      (1 - r ^ (2 ^ k)) * (1 + r ^ (2 ^ k)) by ring, pow_succ (2 : ℤ) (k + 2)]
    exact mul_dvd_mul ih ((odd_one.add_odd hr.pow).two_dvd)

theorem odd_two_power_cancel {x y : ℤ} {n : ℕ} (hx : Odd x) (h : (2 : ℤ) ^ n ∣ x * y) :
    (2 : ℤ) ^ n ∣ y := by
  have hx' : ¬ (2 : ℤ) ∣ x := mt even_iff_two_dvd.mpr (Int.not_even_iff_odd.mpr hx)
  rw [pow_dvd_iff_le_emultiplicity, emultiplicity_mul Int.prime_two,
    emultiplicity_eq_zero.mpr hx', zero_add, ← pow_dvd_iff_le_emultiplicity] at h
  exact h

/-- Starting with 3² − 1 = 8, each squaring adds exactly one factor of two. -/
theorem three_pow_two_exact (m : ℕ) (hm : 1 ≤ m) :
    ∃ t : ℤ, Odd t ∧ (3 : ℤ) ^ (2 ^ m) - 1 = 2 ^ (m + 2) * t := by
  induction m, hm using Nat.le_induction with
  | base => exact ⟨1, odd_one, by norm_num⟩
  | succ m _ ih =>
    obtain ⟨t, ho, ht⟩ := ih
    refine ⟨t * (2 * (2 ^ m * t) + 1), ho.mul ⟨2 ^ m * t, rfl⟩, ?_⟩
    rw [pow_succ (2 : ℕ) m, pow_mul, eq_add_of_sub_eq ht, Nat.succ_add,
      pow_succ (2 : ℤ) (m + 2), pow_add (2 : ℤ) m 2]
    ring

/-- For q = 2ᵐ − 1 at least five, the exact exponent m + 2 is below q. -/
theorem mersenne_power_small {m q : ℕ} (hq : 5 ≤ q) (he : q + 1 = 2 ^ m) : m + 2 < q := by
  have hm : 3 ≤ m := by
    by_contra! h
    have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : m ≤ 2)
    omega
  suffices m + 3 < 2 ^ m by omega
  clear hq he
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m _ ih =>
    rw [pow_succ]
    omega

/-- The odd second endpoint misses q − 1. The resulting exact ratio is incompatible
with the two consecutive maxima. -/
theorem fermat_ratio_impossible {q : ℕ} (ho : Odd q) {r s u v : ℤ} (hs : Odd s)
    (hmax : max |r| |u| ≤ (q : ℤ)) (hc : max |r| |u| = max |s| |v| + 1)
    (hl : r + u = 3 * (s + v)) (hd : 4 * ((q : ℤ) - 1) ∣ r - 3 * s) : False := by
  have hs' : |s| ≤ (q : ℤ) - 2 := by
    obtain ⟨k, hk⟩ := ho
    obtain ⟨j, hj⟩ := hs
    simp only [abs_eq_max_neg] at hc hmax ⊢
    omega
  have hr : r = 3 * s := by
    apply sub_eq_zero.mp
    apply Int.eq_zero_of_abs_lt_dvd hd
    simp only [abs_eq_max_neg] at hmax hs' ⊢
    omega
  have hu : u = 3 * v := by omega
  rw [hr, hu, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 3)] at hc
  omega

/-- The reversed endpoint congruence already determines equality throughout the q-box. -/
theorem mersenne_ratio_eq {q : ℕ} {r s : ℤ} (hr : |r| ≤ (q : ℤ)) (hs : |s| ≤ (q : ℤ))
    (hd : 4 * ((q : ℤ) + 1) ∣ s - 3 * r) : s = 3 * r := by
  apply sub_eq_zero.mp
  apply Int.eq_zero_of_abs_lt_dvd hd
  simp only [abs_eq_max_neg] at hr hs ⊢
  omega

/-- The inverse ratio cannot lift from the period modulus to the full modulus 2^q. -/
theorem inverse_ratio_no_lift {m q : ℕ} (hq : 5 ≤ q) (he : q + 1 = 2 ^ m)
    {r : ℤ} (hr : Odd r) (hd : (2 : ℤ) ^ q ∣ r ^ q - 3 * (3 * r) ^ q) : False := by
  have hm : 1 ≤ m := by
    by_contra! h
    rw [show m = 0 by omega, pow_zero] at he
    omega
  obtain ⟨t, ht, heq⟩ := three_pow_two_exact m hm
  have hs := mersenne_power_small hq he
  rw [← he, pow_succ] at heq
  have hd' : (2 : ℤ) ^ q ∣ r ^ q * (2 ^ (m + 2) * t) := by
    rw [← heq, show r ^ q * (3 ^ q * 3 - 1) = -(r ^ q - 3 * (3 * r) ^ q) by
      rw [mul_pow]
      ring]
    exact dvd_neg.mpr hd
  have hh := (pow_dvd_pow (2 : ℤ) hs).trans (odd_two_power_cancel hr.pow hd')
  rw [pow_succ] at hh
  have h2 := (mul_dvd_mul_iff_left (by positivity : (2 : ℤ) ^ (m + 2) ≠ 0)).mp hh
  exact (Int.not_even_iff_odd.mpr ht) (even_iff_two_dvd.mpr h2)

/-- A nontrivial integer collision at a prime adjacent to a power of two
has maximum absolute coordinate strictly greater than the exponent. -/
theorem separates_box_dyadic_primes {q m : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q)
    (hform : q = 2 ^ m + 1 ∨ q + 1 = 2 ^ m) {a b c d : ℤ}
    (he : a ^ q + 3 * b ^ q = c ^ q + 3 * d ^ q) (hb : size a b c d ≤ (q : ℤ)) :
    (a, b) = (c, d) := by
  by_contra hne
  obtain ⟨r, s, u, v, hr, hs, _, _, hmax, hc, hl, hd⟩ :=
    small_height_dyadic hq hq5 hne he hb
  have hm : 1 ≤ m := by
    by_contra! h
    rw [show m = 0 by omega, pow_zero] at hform
    omega
  have hm' : m + 2 ≤ q := by
    rcases hform with h | h
    · have := Nat.lt_two_pow_self (n := m)
      omega
    · exact (mersenne_power_small hq5 h).le
  have hdiv := (pow_dvd_pow (2 : ℤ) hm').trans hd
  have hr' := odd_two_power_mod hr hm
  have hs' := odd_two_power_mod hs hm
  rcases hform with h | h
  · apply fermat_ratio_impossible (hq.odd_of_ne_two (by omega)) hs hmax hc hl
    rw [h] at hdiv ⊢
    simpa only [period_modulus, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      using direct_endpoint_mod hr' hs' hdiv
  · rw [← h] at hr' hs'
    have hmod := inverse_endpoint_mod hr' hs' hdiv
    rw [period_modulus, ← h, Nat.cast_add, Nat.cast_one] at hmod
    have hrs := mersenne_ratio_eq ((le_max_left _ _).trans hmax)
      (show |s| ≤ (q : ℤ) by omega) hmod
    rw [hrs] at hd
    exact inverse_ratio_no_lift hq5 h hr hd

/-- A rational collision at either family of primes has projective height above q. -/
theorem dyadic_prime_height {q m : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q)
    (hform : q = 2 ^ m + 1 ∨ q + 1 = 2 ^ m) (x : Fin 4 → ℚ)
    (hs : ∑ i, coefficients i * x i ^ q = 0)
    (hoff : ∀ i j, i ≠ j → coefficients i * x i ^ q + coefficients j * x j ^ q ≠ 0) :
    (q : ℝ) < Height.mulHeight x := by
  obtain ⟨a, b, c, d, hne, he, hu⟩ :=
    offLines_integer_collision (hq.odd_of_ne_two (by omega)) (by omega) x hs hoff
  have hgt : (q : ℤ) < size a b c d :=
    lt_of_not_ge fun hb ↦ hne (separates_box_dyadic_primes hq hq5 hform he hb)
  exact lt_of_lt_of_le (by exact_mod_cast hgt) hu

end ArithmeticJets.FueterPolya
