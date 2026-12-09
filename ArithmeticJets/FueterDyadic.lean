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

/-- Odd powering preserves the precision of the ratio at any power of two. -/
theorem short_odd_ratio_dvd {n k : ℕ} (hn : Odd n) {r s u v : ℤ}
    (hr : Odd r) (hs : Odd s) (hu : Odd u) (hv : Odd v)
    (hrs : (2 : ℤ) ^ k ∣ r ^ n - 3 * s ^ n) (huv : (2 : ℤ) ^ k ∣ u ^ n - 3 * v ^ n) :
    (2 : ℤ) ^ k ∣ r * v - u * s := by
  have hd : (2 : ℤ) ^ k ∣ (r * v) ^ n - (u * s) ^ n := by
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

/-- Two odd ratios with n-th powers congruent to three modulo 2ⁿ coincide modulo 2ⁿ. -/
theorem odd_ratio_dvd {n : ℕ} (hn : Odd n) {r s u v : ℤ}
    (hr : Odd r) (hs : Odd s) (hu : Odd u) (hv : Odd v)
    (hrs : (2 : ℤ) ^ n ∣ r ^ n - 3 * s ^ n) (huv : (2 : ℤ) ^ n ∣ u ^ n - 3 * v ^ n) :
    (2 : ℤ) ^ n ∣ r * v - u * s := by
  exact short_odd_ratio_dvd hn hr hs hu hv hrs huv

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

/-- A local unit test at two rules out an even gap between consecutive maxima. -/
theorem odd_small_gap {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) {a b c d : ℤ}
    (hne : (a, b) ≠ (c, d)) (he : a ^ q + 3 * b ^ q = c ^ q + 3 * d ^ q)
    (hs : size a b c d ≤ (q : ℤ)) : ¬ (2 : ℤ) ∣ d - b := by
  intro hd
  have hm := consecutive_maxima hq hq5 hne he hs
  simp only [size, max_le_iff, abs_le] at hs
  have hl := proportional_small_gaps hq hq5 he (by omega) (by omega)
  have he' : 1 * (a ^ q - c ^ q) = 3 * (d ^ q - b ^ q) := by linarith
  have hdb : d ≠ b := fun h ↦ hne (Prod.ext (by dsimp; omega) h.symm)
  have ha : 1 * (a - c) ≠ 0 := by omega
  have hb : 3 * (d - b) ≠ 0 := by omega
  have has : |1 * (a - c)| ≤ 3 * (2 * (q : ℤ)) := by rw [abs_le]; omega
  have hbs : |3 * (d - b)| ≤ 3 * (2 * (q : ℤ)) := by rw [abs_le]; omega
  have hu : ¬ ((2 : ℤ) ∣ a ∧ 2 ∣ c) ↔ ¬ ((2 : ℤ) ∣ d ∧ 2 ∣ b) :=
    ⟨small_gap_unit Nat.prime_two hq hq5 (by omega) (by omega) he' ha has,
      small_gap_unit Nat.prime_two hq hq5 (by omega) (by omega) he'.symm hb hbs⟩
  have hpar (x y : ℤ) (h : (2 : ℤ) ∣ x - y) :
      (2 : ℤ) ∣ max |x| |y| ↔ (2 : ℤ) ∣ x ∧ 2 ∣ y := by
    simp only [abs_eq_max_neg]
    omega
  rw [← hpar a c (by omega), ← hpar d b hd, max_comm |d|, hm] at hu
  omega

/-- Reorder the two signed endpoints so that the odd endpoint comes first. -/
theorem signed_endpoint_order {a c r : ℤ} (hg : ¬ (2 : ℤ) ∣ a - c)
    (hr : r = a ∨ r = -c) (ho : Odd r) :
    (2 : ℤ) ∣ a - c - r ∧ max |r| |a - c - r| = max |a| |c| := by
  rw [Int.odd_iff] at ho
  constructor
  · omega
  · rcases hr with h | h <;> rw [h]
    · rw [show a - c - a = -c by ring, abs_neg]
    · rw [show a - c - -c = a by ring, abs_neg, max_comm]

/-- Every distinct collision of height at most q yields a solution to a linear system
with a single congruence on the two odd endpoints. -/
theorem small_height_dyadic {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) {a b c d : ℤ}
    (hne : (a, b) ≠ (c, d)) (he : a ^ q + 3 * b ^ q = c ^ q + 3 * d ^ q)
    (hs : size a b c d ≤ (q : ℤ)) :
    ∃ r s u v : ℤ, Odd r ∧ Odd s ∧ 2 ∣ u ∧ 2 ∣ v ∧ max |r| |u| ≤ (q : ℤ) ∧
      max |r| |u| = max |s| |v| + 1 ∧ r + u = 3 * (s + v) ∧
      (2 : ℤ) ^ q ∣ r ^ q - 3 * s ^ q := by
  have hl : a - c = 3 * (d - b) := by
    by_contra h
    exact hs.not_gt (nonproportional_size hq hq5 he (by omega))
  have hd := odd_small_gap hq hq5 hne he hs
  have ha : ¬ (2 : ℤ) ∣ a - c := by omega
  obtain ⟨r, s, hr, ht, ho, hp, _, _, hmod⟩ :=
    odd_collision_residue (hq.odd_of_ne_two (by omega)) he ha hd
  obtain ⟨hu, hru⟩ := signed_endpoint_order ha hr ho
  obtain ⟨hv, hsv⟩ := signed_endpoint_order hd ht hp
  have hm := consecutive_maxima hq hq5 hne he hs
  refine ⟨r, s, a - c - r, d - b - s, ho, hp, hu, hv, ?_, ?_, by omega, hmod⟩
  · rw [hru]
    exact (le_max_left _ _).trans hs
  · rw [hru, hsv, max_comm |d|, hm]

/-- At exponent eleven the residue constraint forces the odd endpoints into the ratio
seven to five. Parity then forces the smaller maximum to be six. -/
theorem eleven_endpoint_exclusion {r s u v : ℤ} (hr : Odd r) (hs : Odd s)
    (hu : (2 : ℤ) ∣ u) (hv : (2 : ℤ) ∣ v) (hb : max |r| |u| ≤ 11)
    (hm : max |r| |u| = max |s| |v| + 1) (hl : r + u = 3 * (s + v))
    (hd : (2048 : ℤ) ∣ r * 5 - 7 * s) : False := by
  have hrb : -11 ≤ r ∧ r ≤ 11 := abs_le.mp ((le_max_left _ _).trans hb)
  have hsb : -10 ≤ s ∧ s ≤ 10 := abs_le.mp ((le_max_left _ |v|).trans (by omega))
  have he : r * 5 = 7 * s := by omega
  obtain ⟨i, hi⟩ := hr
  obtain ⟨j, hj⟩ := hs
  have hp : (r = 7 ∧ s = 5) ∨ (r = -7 ∧ s = -5) := by omega
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num at hb hm hl
  all_goals
    simp only [abs_eq_max_neg] at hb hm
    have hv₆ : v = 6 ∨ v = -6 := by omega
    omega

/-- The residue class of -1/5 cannot occur with the smaller maximum at most four. -/
theorem separates_box_five {a b c d : ℤ} (he : a ^ 5 + 3 * b ^ 5 = c ^ 5 + 3 * d ^ 5)
    (hb : size a b c d ≤ 5) : (a, b) = (c, d) := by
  by_contra hne
  obtain ⟨r, s, u, v, hr, hs, _, _, h, hm, _, hmod⟩ :=
    small_height_dyadic Nat.prime_five le_rfl hne he (by simpa using hb)
  have hd := odd_ratio_dvd (show Odd 5 from ⟨2, rfl⟩) hr hs
    (show Odd (-1 : ℤ) from ⟨-1, rfl⟩) (show Odd (5 : ℤ) from ⟨2, rfl⟩)
    hmod ⟨-293, by norm_num⟩
  norm_num at h hd
  rw [Int.odd_iff] at hr
  simp only [abs_eq_max_neg] at h hm
  omega

/-- At eleven the unique possible odd ratio conflicts with the consecutive maxima. -/
theorem separates_box_eleven {a b c d : ℤ} (he : a ^ 11 + 3 * b ^ 11 = c ^ 11 + 3 * d ^ 11)
    (hb : size a b c d ≤ 11) : (a, b) = (c, d) := by
  by_contra hne
  obtain ⟨r, s, u, v, hr, hs, hu, hv, h, hm, hl, hmod⟩ :=
    small_height_dyadic Nat.prime_eleven (by norm_num) hne he (by simpa using hb)
  have hd := odd_ratio_dvd (show Odd 11 from ⟨5, rfl⟩) hr hs
    (show Odd (7 : ℤ) from ⟨3, rfl⟩) (show Odd (5 : ℤ) from ⟨2, rfl⟩)
    hmod ⟨893966, by norm_num⟩
  exact eleven_endpoint_exclusion hr hs hu hv (by simpa using h) hm hl hd

end ArithmeticJets.FueterPolya
