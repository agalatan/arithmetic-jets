module

public import ArithmeticJets.DiscriminantTransfer
public import ArithmeticJets.ExplicitHermite
public import ArithmeticJets.RamificationFinite

/-!
# A uniform count for ramification confined to small primes

Bound all fields of degree at most d ramified only at primes at most d. The resulting
number of extra generators in a coset count fits the original five-exponential constant.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ClassGroupsAndFields.CountingFields

open NumberField Module AbcStatement
open ExplicitBounds.CountingFieldsBounds.TowerConstants

/-- The uniform Hermite cost for fields of degree at most d ramified only at small primes. -/
def wildCost (d : ℕ) : ℕ :=
  let N := d.factorial ^ (2 * d ^ 2)
  let C := (N * 2 ^ d + 2) ^ d * 2 ^ d
  (d + 1) * ((2 * C + 1) ^ (d + 1) * d)

/-- Two exponentials suffice to absorb the cost of the small ramification support. -/
theorem wild_cost_le (d : ℕ) : wildCost d ≤ tower 2 ((d + 4) ^ 4) := by
  let a := (d + 4) ^ 4
  have ha : 8 ≤ a := (by norm_num : 8 ≤ 4 ^ 4).trans (Nat.pow_le_pow_left (by omega) 4)
  have hs (n : ℕ) (hn : 8 ≤ n) : 4 * n * n ≤ 2 ^ n := by
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      rw [pow_succ]
      nlinarith
  have hm : d.factorial ≤ 2 ^ (d * d) := by
    rw [pow_mul]
    exact (Nat.factorial_le_pow d).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le d)
  have pad {w i : ℕ} (hw : w ≤ 2 ^ i) : w + 2 ≤ 2 ^ (i + 2) ∧ 2 * w + 1 ≤ 2 ^ (i + 2) := by
    have hu : 0 < (2 : ℕ) ^ i := by positivity
    rw [pow_add]
    norm_num
    omega
  let e := d * d * (2 * d ^ 2) + d
  let f := (e + 2) * d + d
  have hN : d.factorial ^ (2 * d ^ 2) * 2 ^ d ≤ 2 ^ e := by
    unfold e
    rw [pow_add, pow_mul 2 (d * d)]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hm _)
  have hC : (d.factorial ^ (2 * d ^ 2) * 2 ^ d + 2) ^ d * 2 ^ d ≤ 2 ^ f := by
    unfold f
    rw [pow_add, pow_mul 2 (e + 2)]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (pad hN).1 _)
  have he : d + ((f + 2) * (d + 1) + d) ≤ 4 * a * a := by
    unfold f e a
    ring_nf
    omega
  have hd : d + 1 ≤ 2 ^ d := Nat.lt_two_pow_self
  unfold wildCost
  refine (Nat.mul_le_mul hd (Nat.mul_le_mul (Nat.pow_le_pow_left (pad hC).2 (d + 1))
    Nat.lt_two_pow_self.le)).trans ?_
  rw [← pow_mul, ← pow_add, ← pow_add]
  exact Nat.pow_le_pow_right (by omega) (he.trans (hs a ha))

/-- Count fields of bounded degree with ramification confined to primes at most that degree
bound. The same coefficient box works for each exact degree. -/
theorem small_support_count (d : ℕ) :
    let S := {K : Subfields | finrank ℚ K.1 ≤ d ∧
      ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ d.factorial}
    let N := d.factorial ^ (2 * d ^ 2)
    let C := (N * 2 ^ d + 2) ^ d * 2 ^ d
    S.Finite ∧ S.ncard ≤ (d + 1) * ((2 * C + 1) ^ (d + 1) * d) := by
  intro S N C
  let I := Finset.range (d + 1)
  let T (n : ℕ) := {K : Subfields | finrank ℚ K.1 = n ∧ |discr K.1| ≤ (N : ℤ)}
  have sub : S ⊆ ⋃ n ∈ I, T n := by
    rintro K ⟨hd, hK⟩
    refine Set.mem_iUnion₂.mpr ⟨finrank ℚ K.1, Finset.mem_range.mpr (Nat.lt_succ_of_le hd),
      rfl, ?_⟩
    rw [← Int.natCast_natAbs]
    apply Int.ofNat_le.mpr
    have hm := Nat.factorial_pos d
    exact (Nat.le_of_dvd (pow_pos hm _) (discr_dvd_of_support K.1 hm hK)).trans
      (Nat.pow_le_pow_right hm (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hd 2)))
  have hf : (⋃ n ∈ I, T n).Finite :=
    I.finite_toSet.biUnion fun n _ ↦ (ncard_discr_le n N).1
  refine ⟨hf.subset sub, ?_⟩
  apply ((Set.ncard_le_ncard sub hf).trans (I.set_ncard_biUnion_le T)).trans
  calc
    _ ≤ ∑ _n ∈ I, (2 * C + 1) ^ (d + 1) * d := by
      apply Finset.sum_le_sum
      intro n hn
      have h := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
      apply (ncard_discr_le n N).2.trans
      dsimp only [C]
      gcongr <;> omega
    _ = _ := by rw [Finset.sum_const, smul_eq_mul, Finset.card_range]

/-- The extra generators at small primes and the cost of the prime support bound
fit together in the prescribed five-exponential constant. -/
theorem wild_factorial_cost (d g W : ℕ) (hd : 0 < d)
    (hw : W ≤ tower 2 (3 * (d + 4) ^ 4)) :
    d.factorial ^ W * d.factorial ^ (d.factorial ^ (2 * (g + 1))) ≤
      fiveExponentialsConstant d g := by
  let b := d.factorial
  let t := g + 1
  let a := (d + 4) ^ 4
  let v := 2 ^ (7 * a) * t ^ 6
  have ht : 0 < t := Nat.succ_pos _
  have hs : b ≤ 2 ^ (d * d) := by
    rw [pow_mul]
    exact (Nat.factorial_le_pow d).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le d)
  have he : d * d + 1 ≤ 7 * a := by
    have h : d ^ 2 ≤ d ^ 4 := Nat.pow_le_pow_right hd (by omega)
    unfold a
    rw [← sq]
    ring_nf
    omega
  have hb : b * (2 * t) ≤ v := by
    calc
      _ ≤ 2 ^ (d * d) * (2 * t) := Nat.mul_le_mul_right _ hs
      _ = 2 ^ (d * d + 1) * t := by rw [pow_succ, mul_assoc]
      _ ≤ v := Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) he) (by
        simpa only [pow_one] using Nat.pow_le_pow_right ht (by omega : 1 ≤ 6))
  have hv : 3 * a ≤ v := calc
    _ ≤ 7 * a := by omega
    _ ≤ 2 ^ (7 * a) := Nat.lt_two_pow_self.le
    _ ≤ v := Nat.le_mul_of_pos_right _ (pow_pos ht _)
  have hstep (i : ℕ) : tower i v ≤ tower (i + 1) v := Nat.lt_two_pow_self.le
  have hb' : b ≤ tower 2 v :=
    (Nat.le_mul_of_pos_right b (show 0 < 2 * t by omega)).trans
      (hb.trans ((hstep 0).trans (hstep 1)))
  have hpow (n : ℕ) (hn : n ≤ tower 2 v) : b ^ n ≤ tower 3 (v + 1) := by
    refine (Nat.pow_le_pow_left (show b ≤ 2 ^ b from Nat.lt_two_pow_self.le) n).trans ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by omega)
      ((Nat.mul_le_mul hb' hn).trans (tower_square_step 0 (Nat.lt_succ_self v)))
  have hsmall : b ^ (2 * t) ≤ tower 2 v := by
    refine (Nat.pow_le_pow_left (show b ≤ 2 ^ b from Nat.lt_two_pow_self.le) _).trans ?_
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by omega : 0 < 2) hb).trans (hstep 1)
  have hfinal : v + 2 ≤ 2 ^ (2 ^ v) :=
    (Nat.succ_le_succ (Nat.lt_two_pow_self (n := v))).trans Nat.lt_two_pow_self
  refine (Nat.mul_le_mul (hpow W (hw.trans (tower_mono 2 hv))) (hpow _ hsmall)).trans ?_
  refine (tower_square_step 1 (Nat.lt_succ_self (v + 1))).trans ?_
  change tower 3 (v + 2) ≤ tower 5 v
  rw [tower_succ_input 4, tower_succ_input 3]
  exact tower_mono 3 hfinal

/-- The uniform extra cost and the prime support both fit the archived estimate. -/
theorem wild_factorial_pow_le_five (d g m : ℕ) (hd : 0 < d) (hm : 0 < m) :
    ((d.factorial ^ (wildCost d + m.primeFactors.card) : ℕ) : ℝ) ≤
      fiveExponentialsConstant d g * (m : ℝ) ^ (1 / (g + 1 : ℝ)) := by
  have hp := prime_support_bound (d.factorial - 1) g hm
  rw [Nat.sub_add_cancel (Nat.factorial_pos d)] at hp
  rw [pow_add, Nat.cast_mul]
  refine (mul_le_mul_of_nonneg_left hp
    (by positivity : 0 ≤ ((d.factorial ^ wildCost d : ℕ) : ℝ))).trans ?_
  rw [← mul_assoc, ← Nat.cast_mul]
  have hw := (wild_cost_le d).trans (tower_mono 2
    (show (d + 4) ^ 4 ≤ 3 * (d + 4) ^ 4 by omega))
  refine mul_le_mul (Nat.cast_le.mpr (wild_factorial_cost d g _ hd hw)) ?_
    (by positivity) (by positivity)
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm : (1 : ℝ) ≤ m)
  exact one_div_le_one_div_of_le (by positivity) (by linarith [(Nat.cast_nonneg (α := ℝ) g)])

end ClassGroupsAndFields.CountingFields
