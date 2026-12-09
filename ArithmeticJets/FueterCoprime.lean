module

public import ArithmeticJets.FueterThree
public import ArithmeticJets.FueterGaps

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

end ArithmeticJets.FueterPolya
