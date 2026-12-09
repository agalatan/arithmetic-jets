module

public import ArithmeticJets.FueterThree
public import ArithmeticJets.FueterCenters

/-!
# Coprimality in proportional collisions

Cancelling the common linear gap identifies two homogeneous geometric sums.
A common prime in either coordinate pair would force a high prime power in both sums.
-/

@[expose] public section

namespace ArithmeticJets.FueterPolya

/-- A common prime in the first pair divides the other linear gap, even at three. -/
theorem first_pair_prime_gap {p n : ℕ} (hp : p.Prime) (hn : Odd n) (hn3 : 3 ≤ n)
    {a b c d : ℤ} (he : a ^ n - c ^ n = 3 * (d ^ n - b ^ n))
    (hg : a - c = 3 * (d - b)) (ha : (p : ℤ) ∣ a) (hc : (p : ℤ) ∣ c) :
    (p : ℤ) ∣ d - b := by
  have h := dvd_sub ha hc
  rw [hg] at h
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_mul.mp h with h3 | hdb
  · have hp3 : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
      (Int.natCast_dvd_natCast.mp (by simpa using h3))
    subst p
    have hv := dvd_sub (pow_dvd_pow_of_dvd ha n) (pow_dvd_pow_of_dvd hc n)
    norm_num only [Nat.cast_ofNat] at hv ⊢
    rw [he] at hv
    have h9 := (pow_dvd_pow (3 : ℤ) (show 2 ≤ n by omega)).trans hv
    rw [sq] at h9
    exact (three_dvd_pow_gap hn).mp ((mul_dvd_mul_iff_left (by norm_num : (3 : ℤ) ≠ 0)).mp h9)
  exact hdb

/-- Proportional input gaps cancel from the two power differences. -/
theorem proportional_geom_eq {n : ℕ} {a b c d : ℤ}
    (he : a ^ n - c ^ n = 3 * (d ^ n - b ^ n)) (hg : a - c = 3 * (d - b)) (hdb : d ≠ b) :
    (∑ i ∈ Finset.range n, a ^ i * c ^ (n - 1 - i)) =
      ∑ i ∈ Finset.range n, d ^ i * b ^ (n - 1 - i) := by
  rw [← (Commute.all a c).mul_geom_sum₂ n, ← (Commute.all d b).mul_geom_sum₂ n,
    hg, ← mul_assoc] at he
  exact mul_left_cancel₀ (mul_ne_zero (by omega : (3 : ℤ) ≠ 0) (sub_ne_zero.mpr hdb)) he

/-- Each term has total degree n − 1, so a common factor occurs to that power. -/
theorem common_pow_dvd_geom {p n : ℕ} {a c : ℤ} (ha : (p : ℤ) ∣ a) (hc : (p : ℤ) ∣ c) :
    (p : ℤ) ^ (n - 1) ∣ ∑ i ∈ Finset.range n, a ^ i * c ^ (n - 1 - i) := by
  refine Finset.dvd_sum fun i hi ↦ ?_
  have hi' := Finset.mem_range.mp hi
  have hd := mul_dvd_mul (pow_dvd_pow_of_dvd ha i) (pow_dvd_pow_of_dvd hc (n - 1 - i))
  rwa [← pow_add, Nat.add_sub_of_le (by omega : i ≤ n - 1)] at hd

/-- On a unit pair the geometric sum cannot absorb a common factor to degree n − 1. -/
theorem not_pow_dvd_geom_sum {p n : ℕ} (hp : p.Prime) (hn : Odd n) (hn3 : 3 ≤ n)
    {x y : ℤ} (hxy : (p : ℤ) ∣ x - y) (hx : ¬ (p : ℤ) ∣ x) (hne : x ≠ y) :
    ¬ (p : ℤ) ^ (n - 1) ∣ ∑ i ∈ Finset.range n, x ^ i * y ^ (n - 1 - i) := by
  have hpZ := Nat.prime_iff_prime_int.mp hp
  intro hd
  rcases hp.eq_two_or_odd with h2 | ho
  · have hpn : ¬ (p : ℤ) ∣ (n : ℤ) := by
      rw [Int.natCast_dvd_natCast, h2]
      exact hn.not_two_dvd_nat
    exact not_dvd_geom_sum₂ hpZ hxy hx hpn ((dvd_pow_self _ (by omega : n - 1 ≠ 0)).trans hd)
  have hf : FiniteMultiplicity (p : ℤ) (x - y) := by
    simp [Int.finiteMultiplicity_iff, hp.ne_one, sub_ne_zero.mpr hne]
  have hpd : p ^ (n - 1) ∣ n := by
    rw [pow_dvd_iff_le_emultiplicity]
    apply (ENat.add_le_add_iff_left (finiteMultiplicity_iff_emultiplicity_ne_top.mp hf)).mp
    rw [← Int.emultiplicity_pow_sub_pow hp (Nat.odd_iff.mpr ho) hxy hx, ← geom_sum₂_mul,
      emultiplicity_mul hpZ, add_comm]
    exact add_le_add (le_emultiplicity_of_pow_dvd hd) le_rfl
  have hp2 : 2 < p := by
    have := hp.two_le
    omega
  have hnle : n ≤ 2 ^ (n - 1) := by
    have := (n - 1).lt_two_pow_self
    omega
  exact (hnle.trans_lt (Nat.pow_lt_pow_left hp2 (by omega))).not_ge
    (Nat.le_of_dvd (by omega) hpd)

/-- No prime divides both entries of either pair of a primitive proportional collision. -/
theorem proportional_coprime {n : ℕ} (hn : Odd n) (hn3 : 3 ≤ n) {a b c d : ℤ}
    (he : a ^ n - c ^ n = 3 * (d ^ n - b ^ n))
    (hg : a - c = 3 * (d - b)) (hdb : d ≠ b)
    (hprim : ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ∣ a ∧ (p : ℤ) ∣ b ∧ (p : ℤ) ∣ c ∧ (p : ℤ) ∣ d)) :
    a.natAbs.Coprime c.natAbs ∧ b.natAbs.Coprime d.natAbs := by
  have hs := proportional_geom_eq he hg hdb
  constructor
  · by_contra h
    obtain ⟨p, hp, ha, hc⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have ha' := Int.natCast_dvd.mpr ha
    have hc' := Int.natCast_dvd.mpr hc
    have hgap := first_pair_prime_gap hp hn hn3 he hg ha' hc'
    have hunit : ¬ (p : ℤ) ∣ d :=
      fun hd ↦ hprim p hp ⟨ha', (dvd_sub_right hd).mp hgap, hc', hd⟩
    apply not_pow_dvd_geom_sum hp hn hn3 hgap hunit hdb
    rw [← hs]
    exact common_pow_dvd_geom ha' hc'
  by_contra h
  obtain ⟨p, hp, hb, hd⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have hb' := Int.natCast_dvd.mpr hb
  have hd' := Int.natCast_dvd.mpr hd
  have hgap : (p : ℤ) ∣ a - c := hg.symm ▸ dvd_mul_of_dvd_right (dvd_sub hd' hb') 3
  have hunit : ¬ (p : ℤ) ∣ a :=
    fun ha ↦ hprim p hp ⟨ha, hb', (dvd_sub_right ha).mp hgap, hd'⟩
  apply not_pow_dvd_geom_sum hp hn hn3 hgap hunit (by omega)
  rw [hs]
  exact common_pow_dvd_geom hd' hb'

/-- Without primitivity the two gcds still coincide, including their multiplicities. -/
theorem proportional_gcd_eq {n : ℕ} (hn : Odd n) (hn3 : 3 ≤ n) {a b c d : ℤ}
    (he : a ^ n - c ^ n = 3 * (d ^ n - b ^ n))
    (hg : a - c = 3 * (d - b)) (hdb : d ≠ b) :
    Nat.gcd a.natAbs c.natAbs = Nat.gcd b.natAbs d.natAbs := by
  induction h : (d - b).natAbs using Nat.strong_induction_on generalizing a b c d with
  | ind m ih =>
    by_cases hp : ∀ p : ℕ, p.Prime →
        ¬ ((p : ℤ) ∣ a ∧ (p : ℤ) ∣ b ∧ (p : ℤ) ∣ c ∧ (p : ℤ) ∣ d)
    · obtain ⟨hl, hr⟩ := proportional_coprime hn hn3 he hg hdb hp
      exact hl.gcd_eq_one.trans hr.gcd_eq_one.symm
    push Not at hp
    obtain ⟨p, hp, ⟨a, rfl⟩, ⟨b, rfl⟩, ⟨c, rfl⟩, ⟨d, rfl⟩⟩ := hp
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hred : a ^ n - c ^ n = 3 * (d ^ n - b ^ n) := by
      apply mul_left_cancel₀ (pow_ne_zero n hp0)
      simp only [mul_pow] at he
      linear_combination he
    have hgap : a - c = 3 * (d - b) := by
      apply mul_left_cancel₀ hp0
      linear_combination hg
    have hne : d ≠ b := fun heq ↦ hdb (by rw [heq])
    rw [← mul_sub, Int.natAbs_mul, Int.natAbs_natCast] at h
    have hlt : (d - b).natAbs < m := by
      rw [← h]
      exact lt_mul_of_one_lt_left (Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)) hp.one_lt
    have hi := ih _ hlt hred hgap hne rfl
    simp only [Int.natAbs_mul, Nat.gcd_mul_left, hi]

/-- A divisor of the difference divides one endpoint exactly when it divides both. -/
theorem dvd_max_of_gap {k x y : ℤ} (h : k ∣ x - y) :
    k ∣ max |x| |y| ↔ k ∣ x ∧ k ∣ y := by
  rcases le_total |x| |y| with hl | hr
  · rw [max_eq_right hl, dvd_abs]
    exact ⟨fun hy ↦ ⟨(dvd_sub_left hy).mp h, hy⟩, And.right⟩
  rw [max_eq_left hr, dvd_abs]
  exact ⟨fun hx ↦ ⟨hx, (dvd_sub_right hx).mp h⟩, And.left⟩

/-- The gap is relatively prime to both maxima when they are consecutive. -/
theorem consecutive_gap_unit {n : ℕ} (hn : Odd n) (hn3 : 3 ≤ n) {a b c d : ℤ}
    (he : a ^ n - c ^ n = 3 * (d ^ n - b ^ n))
    (hg : a - c = 3 * (d - b)) (hd : d ≠ b)
    (hmax : max |a| |c| = max |b| |d| + 1) {k : ℕ} (hk : (k : ℤ) ∣ d - b)
    (hm : (k : ℤ) ∣ max |a| |c| ∨ (k : ℤ) ∣ max |b| |d|) : k = 1 := by
  have hc := proportional_gcd_eq hn hn3 he hg hd
  have hiff : (k : ℤ) ∣ max |a| |c| ↔ (k : ℤ) ∣ max |b| |d| := by
    have hk' : (k : ℤ) ∣ a - c := hg.symm ▸ dvd_mul_of_dvd_right hk 3
    rw [dvd_max_of_gap hk', dvd_max_of_gap (show (k : ℤ) ∣ b - d by
      rw [← neg_sub, dvd_neg]; exact hk)]
    simp only [Int.natCast_dvd, ← Nat.dvd_gcd_iff, hc]
  have hl := hm.elim id hiff.mpr
  have hr := hiff.mp hl
  have h1 := dvd_sub hl hr
  rw [hmax, add_sub_cancel_left] at h1
  exact Nat.dvd_one.mp (by exact_mod_cast h1)

/-- Consecutive maxima force an odd gap of absolute value at least three. -/
theorem consecutive_gap_odd {n : ℕ} (hn : Odd n) (hn3 : 3 ≤ n) {a b c d : ℤ}
    (he : a ^ n - c ^ n = 3 * (d ^ n - b ^ n))
    (hg : a - c = 3 * (d - b)) (hd : d ≠ b)
    (hmax : max |a| |c| = max |b| |d| + 1) : Odd (d - b) ∧ 3 ≤ |d - b| := by
  have hsep := proportional_separation hn hn3 he hg hd
  have h2 : ¬ (2 : ℤ) ∣ d - b := by
    intro ht
    have := consecutive_gap_unit hn hn3 he hg hd hmax (k := 2) (by simpa using ht) (by
      norm_num only [Nat.cast_ofNat]
      omega)
    omega
  rw [Int.odd_iff]
  rw [abs_eq_max_neg] at hsep ⊢
  omega

/-- For prime exponents a collision in the box of radius q has an odd gap of size ≥ 3. -/
theorem small_height_gap_odd {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) {a b c d : ℤ}
    (hne : (a, b) ≠ (c, d)) (he : a ^ q + 3 * b ^ q = c ^ q + 3 * d ^ q)
    (hs : size a b c d ≤ (q : ℤ)) : Odd (d - b) ∧ 3 ≤ |d - b| := by
  have hg : a - c = 3 * (d - b) := by
    by_contra h
    exact hs.not_gt (nonproportional_size hq hq5 he (by omega))
  have hd : d ≠ b := fun h ↦ hne (Prod.ext (by dsimp; omega) h.symm)
  exact consecutive_gap_odd (hq.odd_of_ne_two (by omega)) (by omega) (by linarith) hg hd
    (consecutive_maxima hq hq5 hne he hs)

end ArithmeticJets.FueterPolya
