-- ArithmeticJets/KernelSlope.lean
module

public import ArithmeticJets.KernelMass

/-! # Divisor sums as slope jumps in the squared variable -/

@[expose] public section
noncomputable section
namespace ArithmeticJets.Kernel

open Finset

/-- Slope in the squared coordinate between two consecutive knots. -/
def slope (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  (f (n + 1) - f n) / (2 * (n : ℝ) + 1)

/-- At the right endpoint, a newly included multiple contributes zero. -/
theorem slope_rampSum {d : ℕ} (hd : 0 < d) (n : ℕ) :
    slope (rampSum d) n = ↑(n / d : ℕ) := by
  have he : rampSum d (n + 1) = ∑ j ∈ Icc 1 (n / d),
      (((n + 1 : ℕ) : ℝ) ^ 2 - ((d : ℝ) * j) ^ 2) := by
    symm
    refine sum_subset (Icc_subset_Icc le_rfl (Nat.div_le_div_right n.le_succ)) ?_
    intro j hj hout
    obtain ⟨hl, hu⟩ := mem_Icc.mp hj
    have hlo : ¬ j * d ≤ n := fun h =>
      hout (mem_Icc.mpr ⟨hl, (Nat.le_div_iff_mul_le hd).mpr h⟩)
    have hhi := (Nat.le_div_iff_mul_le hd).mp hu
    have hmul : d * j = n + 1 := by rw [Nat.mul_comm]; omega
    rw [show (d : ℝ) * j = ↑(n + 1 : ℕ) by exact_mod_cast hmul, sub_self]
  rw [slope, he, rampSum, ← sum_sub_distrib, Finset.sum_div]
  have hterm : ∀ j : ℕ,
      ((((n + 1 : ℕ) : ℝ) ^ 2 - ((d : ℝ) * j) ^ 2) - (n ^ 2 - ((d : ℝ) * j) ^ 2)) /
        (2 * (n : ℝ) + 1) = 1 := by
    intro j
    rw [div_eq_iff (by positivity)]
    push_cast
    ring
  simp only [hterm]
  simp [Nat.card_Icc]

/-- At each positive knot, the slope depends only on the current floor counts. -/
theorem slope_gap {s : Finset ℕ} {a : ℕ → ℝ} (hs : ∀ d ∈ s, 0 < d)
    {n : ℕ} (hn : 1 ≤ n) :
    slope (gap s a) n = 1 - ∑ d ∈ s, a d * ↑(n / d : ℕ) := by
  have hbase : slope (ramp 1) n = 1 := by
    simp [slope, ramp, hn, hn.trans n.le_succ]
    rw [div_eq_iff (by positivity)]
    ring
  rw [← hbase]
  unfold slope gap
  rw [sub_sub_sub_comm, sub_div, ← sum_sub_distrib, Finset.sum_div]
  congr 1
  refine sum_congr rfl fun d hd ↦ ?_
  rw [← mul_sub, mul_div_assoc, ← slope_rampSum (hs d hd), slope]

/-- Extend the finite set of signed coefficients by zero. -/
def weightAt (s : Finset ℕ) (a : ℕ → ℝ) (p : ℕ) : ℝ := if p ∈ s then a p else 0

/-- At each positive integer, a floor increases exactly when its denominator divides it. -/
theorem sum_floor_jump (s : Finset ℕ) (a : ℕ → ℝ) (n : ℕ) :
    (∑ d ∈ s, a d * ↑((n + 1) / d : ℕ)) - (∑ d ∈ s, a d * ↑(n / d : ℕ)) =
      ∑ d ∈ (n + 1).divisors, weightAt s a d := by
  rw [← sum_sub_distrib]
  calc
    _ = ∑ d ∈ s, if d ∣ n + 1 then a d else 0 := by
      refine sum_congr rfl fun d _ ↦ ?_
      rw [Nat.succ_div]
      split <;> push_cast <;> ring
    _ = _ := by
      unfold weightAt
      rw [← sum_filter, ← sum_filter]
      refine sum_congr ?_ fun _ _ ↦ rfl
      ext d
      simp [Nat.mem_divisors, and_comm]

/-- At an interior knot, the slope drop is the divisor sum of the coefficient vector. -/
theorem slope_gap_jump {s : Finset ℕ} {a : ℕ → ℝ} {n : ℕ}
    (hs : ∀ d ∈ s, 0 < d) (hn : 2 ≤ n) :
    slope (gap s a) (n - 1) - slope (gap s a) n =
      ∑ d ∈ n.divisors, weightAt s a d := by
  rw [slope_gap hs (by omega : 1 ≤ n - 1), slope_gap hs (by omega : 1 ≤ n),
    sub_sub_sub_cancel_left]
  simpa only [Nat.sub_add_cancel (by omega : 1 ≤ n)] using sum_floor_jump s a (n - 1)

/-- At the first knot, the single target ramp contributes the extra unit of slope. -/
theorem slope_gap_one {s : Finset ℕ} {a : ℕ → ℝ} (hs : ∀ d ∈ s, 0 < d) :
    -slope (gap s a) 1 = (∑ d ∈ Nat.divisors 1, weightAt s a d) - 1 := by
  have h := sum_floor_jump s a 0
  simp only [Nat.zero_div, Nat.cast_zero, mul_zero, sum_const_zero, sub_zero, zero_add] at h
  rw [slope_gap hs le_rfl, h, neg_sub]

/-- At a prime, only the unit progression and the prime's own progression jump. -/
theorem slope_gap_prime {s : Finset ℕ} {a : ℕ → ℝ} {p : ℕ}
    (hs : ∀ d ∈ s, 0 < d) (h1 : 1 ∈ s) (hp : Nat.Prime p) :
    slope (gap s a) (p - 1) - slope (gap s a) p = a 1 + weightAt s a p := by
  rw [slope_gap_jump hs hp.two_le, hp.divisors]
  rw [sum_insert (by simpa only [mem_singleton] using hp.ne_one.symm), sum_singleton]
  rw [show weightAt s a 1 = a 1 by simp [weightAt, h1]]

/-- The gap at the first positive ramp value detects the coefficient at one. -/
theorem gap_two {s : Finset ℕ} {a : ℕ → ℝ} (hs : ∀ d ∈ s, 0 < d) (h1 : 1 ∈ s) :
    gap s a 2 = 3 * (1 - a 1) := by
  rw [gap, sum_eq_single_of_mem 1 h1]
  · have hs2 : Icc (1 : ℕ) 2 = {1, 2} := by
      ext k
      simp only [mem_Icc, mem_insert, mem_singleton]
      omega
    norm_num [ramp, rampSum, hs2]
    ring
  · intro d hd hne
    have hd0 := hs d hd
    have he : rampSum d 2 = 0 := by
      apply sum_eq_zero
      intro j hj
      obtain ⟨hl, hu⟩ := mem_Icc.mp hj
      have hhi := (Nat.le_div_iff_mul_le hd0).mp hu
      have hlo := Nat.le_mul_of_pos_left d hl
      have hmul : d * j = 2 := by rw [Nat.mul_comm]; omega
      rw [show (d : ℝ) * j = ↑(2 : ℕ) by exact_mod_cast hmul, sub_self]
    rw [he, mul_zero]

/-- The cost of one missing prime in the cubic coefficient. -/
def primeWeight (p : ℕ) : ℝ := 1 / ((p : ℝ) * ((p : ℝ) ^ 2 - 1))

/-- The total cost for any selection is bounded by the telescoping sum over all
integers starting at three. -/
theorem sum_primeWeight_le {P : Finset ℕ} (hP : ∀ p ∈ P, 3 ≤ p) :
    (∑ p ∈ P, primeWeight p) ≤ 1 / 12 := by
  let N := P.sup id + 3
  let F (n : ℕ) : ℝ := 1 / (2 * (n : ℝ) * (n - 1))
  have hN : 3 ≤ N := by unfold N; omega
  have hsub : P ⊆ Ico 3 N := by
    intro p hp
    have hu : p ≤ P.sup id := Finset.le_sup (f := id) hp
    exact mem_Ico.mpr ⟨hP p hp, by unfold N; omega⟩
  calc
    _ ≤ ∑ p ∈ Ico 3 N, primeWeight p := by
      refine sum_le_sum_of_subset_of_nonneg hsub fun p hp _ ↦ ?_
      have hl : 3 ≤ (p : ℝ) := by exact_mod_cast (mem_Ico.mp hp).1
      have : 0 < (p : ℝ) ^ 2 - 1 := by nlinarith
      unfold primeWeight
      positivity
    _ = ∑ p ∈ Ico 3 N, (F p - F (p + 1)) := by
      refine sum_congr rfl fun p hp ↦ ?_
      have hl : 3 ≤ (p : ℝ) := by exact_mod_cast (mem_Ico.mp hp).1
      have hp0 : 0 < (p : ℝ) := by linarith
      have h₁ : 0 < (p : ℝ) ^ 2 - 1 := by nlinarith
      have h₂ : 0 < (p : ℝ) - 1 := by linarith
      unfold primeWeight F
      push_cast
      rw [add_sub_cancel_right]
      field_simp
      ring
    _ = F 3 - F N := by
      rw [sum_Ico_eq_sub _ hN, sum_range_sub', sum_range_sub']
      ring
    _ ≤ _ := by
      have h : 3 ≤ (N : ℝ) := by exact_mod_cast hN
      have hn : 0 < (N : ℝ) - 1 := by linarith
      have hn' : 0 ≤ F N := by unfold F; positivity
      exact (sub_le_self _ hn').trans (by norm_num [F])

/-- Both slopes at a prime are controlled by the central gap. -/
theorem prime_charge {s : Finset ℕ} {a : ℕ → ℝ} {p : ℕ}
    (hs : ∀ d ∈ s, 0 < d) (h1 : 1 ∈ s) (hg : ∀ n : ℕ, 1 ≤ n → 0 ≤ gap s a n)
    (hp : Nat.Prime p) :
    (a 1 + weightAt s a p) * primeWeight p ≤ knotWeight p * gap s a p := by
  have hp2 := hp.two_le
  have hb : (2 : ℝ) ≤ p := by exact_mod_cast hp2
  have hp0 : 0 < (p : ℝ) := by linarith
  have hd : 0 < (p : ℝ) ^ 2 - 1 := by nlinarith
  have hl : 0 < 2 * ((p : ℝ) - 1) + 1 := by linarith
  have h : a 1 + weightAt s a p ≤ gap s a p / (2 * ((p : ℝ) - 1) + 1) -
      (0 - gap s a p) / (2 * (p : ℝ) + 1) := by
    rw [← slope_gap_prime (a := a) hs h1 hp, slope, slope, Nat.sub_add_cancel hp.pos,
      Nat.cast_sub hp.pos, Nat.cast_one]
    exact sub_le_sub
      (div_le_div_of_nonneg_right (sub_le_self _ (hg _ (by omega))) hl.le)
      (div_le_div_of_nonneg_right (sub_le_sub (hg _ (by omega)) le_rfl) (by positivity))
  refine (mul_le_mul_of_nonneg_right h (by positivity :
    0 ≤ 1 / ((p : ℝ) * ((p : ℝ) ^ 2 - 1)))).trans_eq ?_
  unfold knotWeight
  rw [show 4 * (p : ℝ) ^ 2 - 1 = (2 * (p - 1) + 1) * (2 * p + 1) by ring]
  field_simp
  ring

/-- At the first interior knot all missing weight is visible. -/
theorem charge_two {s : Finset ℕ} {a : ℕ → ℝ} (hs : ∀ d ∈ s, 0 < d) (h1 : 1 ∈ s) :
    knotWeight 2 * gap s a 2 = 4 / 15 * (1 - a 1) := by
  rw [gap_two hs h1, knotWeight]
  push_cast
  ring

theorem coeff_one_le {s : Finset ℕ} {a : ℕ → ℝ} (hs : ∀ d ∈ s, 0 < d) (h1 : 1 ∈ s)
    (hg : ∀ n : ℕ, 1 ≤ n → 0 ≤ gap s a n) : a 1 ≤ 1 := by
  linarith only [hg 2 (by norm_num), gap_two (a := a) hs h1]

/-- The loss from lowering the coefficient at one can be charged separately
at every prime, including those in the support. -/
theorem positive_charge {s : Finset ℕ} {a : ℕ → ℝ} {p : ℕ}
    (hs : ∀ d ∈ s, 0 < d) (h1 : 1 ∈ s) (hg : ∀ n : ℕ, 1 ≤ n → 0 ≤ gap s a n)
    (hp : Nat.Prime p) :
    max 0 (1 + weightAt s a p) * primeWeight p ≤
      (1 - a 1) * primeWeight p + knotWeight p * gap s a p := by
  rcases le_total (1 + weightAt s a p) 0 with h | h
  · rw [max_eq_left h, zero_mul]
    have hprice : 0 ≤ knotWeight p := by
      rw [knotWeight_eq hp.two_le]
      unfold left right
      positivity
    have htoll : 0 ≤ primeWeight p := by
      have hb : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
      have : 0 < (p : ℝ) ^ 2 - 1 := by nlinarith
      unfold primeWeight
      positivity
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr (coeff_one_le hs h1 hg)) htoll)
      (mul_nonneg hprice (hg p hp.pos))
  · rw [max_eq_right h]
    linarith only [prime_charge hs h1 hg hp]

end ArithmeticJets.Kernel
end
