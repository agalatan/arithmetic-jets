module

public import ArithmeticJets.FueterCenters
public import ArithmeticJets.FueterThree

/-!
# Lifting a proportional collision at its centers

The even terms cancel in the central power difference. Dividing by the gap
then gives a congruence modulo its square, including arbitrary powers of three.
-/

@[expose] public section

namespace ArithmeticJets.FueterPolya

/-- Subtracting the linear term in the centered difference leaves a multiple of h³.
The induction tracks the even and odd remainders together. -/
theorem center_cube_dvd (n : ℕ) (z h : ℤ) :
    h ^ 3 ∣ (z + h) ^ n - (z - h) ^ n - 2 * (n : ℤ) * h * z ^ (n - 1) := by
  suffices (h ^ 2 ∣ (z + h) ^ n + (z - h) ^ n - 2 * z ^ n) ∧
      h ^ 3 ∣ (z + h) ^ n - (z - h) ^ n - 2 * (n : ℤ) * h * z ^ (n - 1) from this.2
  induction n with
  | zero => norm_num
  | succ n ih =>
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := ih
    have hz : (n : ℤ) * z ^ (n - 1) * z = (n : ℤ) * z ^ n := by
      cases n with
      | zero => simp
      | succ k => rw [Nat.succ_sub_one, pow_succ, mul_assoc]
    constructor
    · refine ⟨z * a + h ^ 2 * b + 2 * (n : ℤ) * z ^ (n - 1), ?_⟩
      rw [pow_succ, pow_succ (z - h), pow_succ z]
      linear_combination z * ha + h * hb
    · refine ⟨z * b + a, ?_⟩
      rw [Nat.succ_sub_one, Nat.cast_succ, pow_succ, pow_succ (z - h)]
      linear_combination z * hb + h * ha + 2 * h * hz

/-- At odd exponents congruent to two modulo three, both gaps acquire a factor of three. -/
theorem three_dvd_proportional_gap {n : ℕ} (hn : Odd n) (hn3 : 3 ≤ n) (hnm : n % 3 = 2)
    {a b c d : ℤ} (he : a ^ n - c ^ n = 3 * (d ^ n - b ^ n))
    (hg : a - c = 3 * (d - b)) : (3 : ℤ) ∣ d - b := by
  have hac : a ≡ c [ZMOD 3] := by rw [Int.modEq_iff_dvd]; omega
  have hs : (∑ i ∈ Finset.range n, a ^ i * c ^ (n - 1 - i)) ≡
      (n : ℤ) * c ^ (n - 1) [ZMOD 3] := by
    rw [← geom_sum₂_self, Int.modEq_iff_dvd, ← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro i _
    exact Int.modEq_iff_dvd.mp ((hac.pow i).mul_right _)
  rw [← geom_sum₂_mul, hg, mul_left_comm] at he
  have h := (hs.mul_right (d - b)).symm
  rw [mul_left_cancel₀ (by norm_num : (3 : ℤ) ≠ 0) he] at h
  have hm := h.trans ((odd_pow_mod_three hn d).sub (odd_pow_mod_three hn b))
  have hc : c ^ (n - 1) ≡ 0 [ZMOD 3] ∨ c ^ (n - 1) ≡ 1 [ZMOD 3] := by
    have hr : c ≡ 0 [ZMOD 3] ∨ c ≡ 1 [ZMOD 3] ∨ c ≡ -1 [ZMOD 3] := by
      simp only [Int.modEq_iff_dvd]
      omega
    rcases hr with hr | hr | hr
    · exact Or.inl (by simpa [zero_pow (show n - 1 ≠ 0 by omega)] using hr.pow (n - 1))
    · exact Or.inr (by simpa using hr.pow (n - 1))
    · have heven : Even (n - 1) := by
        obtain ⟨k, hk⟩ := hn
        exact ⟨k, by omega⟩
      exact Or.inr (by simpa [heven.neg_pow] using hr.pow (n - 1))
  have hn' : (n : ℤ) ≡ 2 [ZMOD 3] := by rw [Int.modEq_iff_dvd]; omega
  rcases hc with hc | hc
  · have hh := ((hn'.mul hc).mul_right (d - b)).symm.trans hm
    rw [Int.modEq_iff_dvd] at hh
    omega
  · have hh := ((hn'.mul hc).mul_right (d - b)).symm.trans hm
    rw [Int.modEq_iff_dvd] at hh
    omega

/-- Centering the two intervals removes the quadratic term before dividing by the gap. -/
theorem proportional_center_square {n : ℕ} {a b c d : ℤ}
    (he : a ^ n - c ^ n = 3 * (d ^ n - b ^ n))
    (hg : a - c = 3 * (d - b)) (hd : d ≠ b) :
    (d - b) ^ 2 ∣ 2 * (n : ℤ) * ((a + c) ^ (n - 1) - (d + b) ^ (n - 1)) := by
  obtain ⟨x, hx⟩ := center_cube_dvd n (a + c) (a - c)
  obtain ⟨y, hy⟩ := center_cube_dvd n (d + b) (d - b)
  rw [show a + c + (a - c) = 2 * a by ring, show a + c - (a - c) = 2 * c by ring,
    mul_pow, mul_pow, hg] at hx
  rw [show d + b + (d - b) = 2 * d by ring, show d + b - (d - b) = 2 * b by ring,
    mul_pow, mul_pow] at hy
  refine ⟨y - 9 * x, ?_⟩
  apply mul_left_cancel₀ (show 3 * (d - b) ≠ 0 by omega)
  linear_combination (2 : ℤ) ^ n * he - hx + 3 * hy

/-- Two bases distinct modulo three with matching positive powers must be opposite units. -/
theorem opposite_mod_three {x y : ℤ} {m : ℕ} (hm : 0 < m)
    (hd : ¬ (3 : ℤ) ∣ x - y) (hp : (3 : ℤ) ∣ x ^ m - y ^ m) :
    (3 : ℤ) ∣ x + y ∧ ¬ (3 : ℤ) ∣ x := by
  have h3 : Prime (3 : ℤ) := by simpa using Nat.prime_iff_prime_int.mp Nat.prime_three
  have h : (3 : ℤ) ∣ x ↔ (3 : ℤ) ∣ y := by
    have hu := (h3.dvd_pow_iff_dvd hm.ne' (a := x))
    have hv := (h3.dvd_pow_iff_dvd hm.ne' (a := y))
    rw [← hu, ← hv]
    exact ⟨fun hx ↦ (dvd_sub_right hx).mp hp, fun hy ↦ (dvd_sub_left hy).mp hp⟩
  have rx : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  have ry : y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 := by omega
  rcases rx with hx | hx | hx <;> rcases ry with hy | hy | hy <;> omega

/-- Opposite unit residues lift to the full modulus for an even exponent prime to three. -/
theorem center_sum_lift {m j : ℕ} (hm : Even m) (hm0 : 0 < m) (hm3 : ¬ (3 : ℤ) ∣ (m : ℤ))
    {x y : ℤ} (hne : ¬ (3 : ℤ) ∣ x - y)
    (hp : (3 : ℤ) ^ j ∣ x ^ m - y ^ m) : (3 : ℤ) ^ j ∣ x + y := by
  by_cases hj : j = 0
  · simp [hj]
  obtain ⟨hs, hx⟩ := opposite_mod_three hm0 hne ((dvd_pow_self _ hj).trans hp)
  have h3 : Prime (3 : ℤ) := by simpa using Nat.prime_iff_prime_int.mp Nat.prime_three
  rw [← sub_neg_eq_add] at hs ⊢
  rw [← hm.neg_pow y, pow_dvd_iff_le_emultiplicity,
    emultiplicity_pow_sub_pow_of_prime h3 hs hx hm3, ← pow_dvd_iff_le_emultiplicity] at hp
  exact hp

/-- When the endpoint maxima differ by one, the full square of the three-part of the
shorter gap divides the sum of the two absolute doubled centers. -/
theorem consecutive_center_lift {n e : ℕ} (hn : Odd n) (hn3 : 3 ≤ n) (hnm : n % 3 = 2)
    {a b c d : ℤ} (he : a ^ n - c ^ n = 3 * (d ^ n - b ^ n))
    (hg : a - c = 3 * (d - b)) (hd : d ≠ b)
    (hm : max |a| |c| = max |b| |d| + 1) (hk : (3 : ℤ) ^ e ∣ d - b) :
    (3 : ℤ) ^ (2 * e) ∣ |a + c| + |d + b| := by
  have ht := three_dvd_proportional_gap hn hn3 hnm he hg
  have hn' : Even (n - 1) := by
    obtain ⟨k, hk'⟩ := hn
    exact ⟨k, by omega⟩
  apply center_sum_lift (m := n - 1) hn' (by omega) (by omega)
  · simp only [abs_eq_max_neg] at hm ⊢
    omega
  rw [hn'.pow_abs, hn'.pow_abs]
  have hw := (pow_dvd_pow_of_dvd hk 2).trans (proportional_center_square he hg hd)
  have h3 : Prime (3 : ℤ) := by simpa using Nat.prime_iff_prime_int.mp Nat.prime_three
  have hu : ¬ (3 : ℤ) ∣ 2 * (n : ℤ) := by omega
  rw [← pow_mul, mul_comm e, pow_dvd_iff_le_emultiplicity, emultiplicity_mul h3,
    emultiplicity_eq_zero.mpr hu, zero_add, ← pow_dvd_iff_le_emultiplicity] at hw
  exact hw

/-- The lifted modulus constrains the actual maximum, without a primitivity assumption. -/
theorem consecutive_maximum_residue {n e : ℕ} (hn : Odd n) (hn3 : 3 ≤ n) (hnm : n % 3 = 2)
    {a b c d : ℤ} (he : a ^ n - c ^ n = 3 * (d ^ n - b ^ n))
    (hg : a - c = 3 * (d - b)) (hd : d ≠ b)
    (hm : max |a| |c| = max |b| |d| + 1) (hk : (3 : ℤ) ^ e ∣ d - b) :
    let M := max |a| |c|
    (3 : ℤ) ^ (2 * e) ∣ 2 * M - 2 * |d - b| - 1 ∧
      (3 : ℤ) ^ (2 * e) + 2 * |d - b| + 1 ≤ 2 * M := by
  dsimp only
  have hw := consecutive_center_lift hn hn3 hnm he hg hd hm hk
  have hid : |a + c| + |d + b| = 2 * (2 * max |a| |c| - 2 * |d - b| - 1) := by
    simp only [abs_eq_max_neg] at hm ⊢
    omega
  rw [hid] at hw
  have h3 : Prime (3 : ℤ) := by simpa using Nat.prime_iff_prime_int.mp Nat.prime_three
  rw [pow_dvd_iff_le_emultiplicity, emultiplicity_mul h3,
    emultiplicity_eq_zero.mpr (by norm_num : ¬ (3 : ℤ) ∣ 2), zero_add,
    ← pow_dvd_iff_le_emultiplicity] at hw
  have hpos : 0 < 2 * max |a| |c| - 2 * |d - b| - 1 := by
    have := abs_nonneg (a + c)
    have := abs_nonneg (d + b)
    omega
  exact ⟨hw, by have := Int.le_of_dvd hpos hw; omega⟩

/-- Prime-exponent collisions in the box of radius q must pass the squared modulus test. -/
theorem small_height_three_square {q e : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) (hqm : q % 3 = 2)
    {a b c d : ℤ} (hne : (a, b) ≠ (c, d))
    (he : a ^ q + 3 * b ^ q = c ^ q + 3 * d ^ q) (hs : size a b c d ≤ (q : ℤ))
    (hk : (3 : ℤ) ^ e ∣ d - b) :
    (3 : ℤ) ∣ d - b ∧ (3 : ℤ) ^ (2 * e) + 2 * |d - b| + 1 ≤ 2 * (q : ℤ) := by
  have hl : a - c = 3 * (d - b) := by
    by_contra h
    exact hs.not_gt (nonproportional_size hq hq5 he (by omega))
  have hd : d ≠ b := fun h ↦ hne (Prod.ext (by dsimp; omega) h.symm)
  have he' : a ^ q - c ^ q = 3 * (d ^ q - b ^ q) := by linarith
  have ho := hq.odd_of_ne_two (by omega)
  have hm := consecutive_maxima hq hq5 hne he hs
  have h := (consecutive_maximum_residue ho (by omega) hqm he' hl hd hm hk).2
  unfold size at hs
  exact ⟨three_dvd_proportional_gap ho (by omega) hqm he' hl, by omega⟩

end ArithmeticJets.FueterPolya
