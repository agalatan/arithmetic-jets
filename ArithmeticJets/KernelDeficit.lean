-- ArithmeticJets/KernelDeficit.lean
module

public import ArithmeticJets.KernelLimit
public import ArithmeticJets.KernelBlock

/-! # The cubic deficit as a positive series and the contribution from primes -/

@[expose] public section
namespace ArithmeticJets.Kernel

open Finset

variable {s : Finset ℕ} {a : ℕ → ℝ}

/-- Every progression vanishes at the first positive knot. -/
theorem gap_at_one (hs : ∀ d ∈ s, 0 < d) : gap s a 1 = 0 := by
  have ht : ∀ d ∈ s, rampSum d 1 = 0 := by
    intro d hd
    rw [rampSum_pad (hs d hd) (le_refl 1)]
    refine sum_eq_zero fun j hj ↦ ?_
    have h : 1 ≤ d * j := Nat.mul_pos (hs d hd) (mem_Icc.mp hj).1
    rcases h.eq_or_lt with he | he
    · simp [← he, ramp]
    · simp [ramp, he.not_ge]
  rw [gap, sum_eq_zero (fun d hd ↦ by rw [ht d hd, mul_zero])]
  simp [ramp]

/-- The missing cubic coefficient is the sum of all the nonnegative knot contributions. -/
theorem deficit_series (hs : ∀ d ∈ s, 0 < d) (hz : ∑ d ∈ s, a d / d = 0)
    (hg : ∀ n : ℕ, 1 ≤ n → 0 ≤ gap s a n) :
    HasSum (fun n : ℕ ↦ if 2 ≤ n then knotWeight n * gap s a n else 0)
      (2 / 3 - coefficient s a) := by
  have hL : 0 < ∏ d ∈ s, d := prod_pos hs
  exact hasSum_knots hg (gap_at_one hs) hL
    (mass_gap_limit hL (fun _ hd ↦ dvd_prod_of_mem id hd) hz)

/-- A prime contributes until its own coefficient has cancelled the unit jump.
This bound applies even to primes contained in the support. -/
theorem prime_budget (hs : ∀ d ∈ s, 0 < d) (h1 : 1 ∈ s)
    (hz : ∑ d ∈ s, a d / d = 0) (hg : ∀ n : ℕ, 1 ≤ n → 0 ≤ gap s a n)
    {P : Finset ℕ} (hP : ∀ p ∈ P, 3 ≤ p ∧ Nat.Prime p) :
    (∑ p ∈ P, max 0 (1 + weightAt s a p) * primeWeight p) ≤ 2 / 3 - coefficient s a := by
  have h2 : 2 ∉ P := fun hp ↦ (by have := (hP 2 hp).1; omega)
  have htop : (∑ p ∈ P, primeWeight p) ≤ 4 / 15 :=
    (sum_primeWeight_le (fun p hp ↦ (hP p hp).1)).trans (by norm_num)
  have ha := coeff_one_le hs h1 hg
  calc
    _ ≤ ∑ p ∈ P, ((1 - a 1) * primeWeight p + knotWeight p * gap s a p) :=
      sum_le_sum fun p hp ↦ positive_charge hs h1 hg (hP p hp).2
    _ ≤ ∑ n ∈ insert 2 P, (if 2 ≤ n then knotWeight n * gap s a n else 0) := by
      rw [sum_insert h2, ite_eq_left (le_refl _), charge_two hs h1, sum_add_distrib, ← mul_sum]
      refine add_le_add ?_ (le_of_eq (sum_congr rfl fun p hp ↦ ?_))
      · rw [mul_comm (4 / 15 : ℝ)]
        exact mul_le_mul_of_nonneg_left htop (sub_nonneg.mpr ha)
      · exact (ite_eq_left (le_trans (by norm_num : 2 ≤ 3) (hP p hp).1)).symm
    _ ≤ _ := by
      refine sum_le_hasSum _ (fun n _ ↦ ?_) (deficit_series hs hz hg)
      split
      · rename_i hn
        rw [knotWeight_eq hn]
        exact mul_nonneg (by unfold left right; positivity) (hg n (by omega))
      · exact le_rfl

/-- All primes missing from the support incur their entire cost. -/
theorem prime_deficit (hs : ∀ d ∈ s, 0 < d) (h1 : 1 ∈ s)
    (hz : ∑ d ∈ s, a d / d = 0) (hg : ∀ n : ℕ, 1 ≤ n → 0 ≤ gap s a n)
    {P : Finset ℕ} (hP : ∀ p ∈ P, 3 ≤ p ∧ Nat.Prime p ∧ p ∉ s) :
    (∑ p ∈ P, primeWeight p) ≤ 2 / 3 - coefficient s a := by
  refine le_trans (le_of_eq ?_) (prime_budget hs h1 hz hg
    (P := P) (fun p hp ↦ ⟨(hP p hp).1, (hP p hp).2.1⟩))
  exact sum_congr rfl fun p hp ↦ by simp [weightAt, (hP p hp).2.2]

/-- At most one unit of negative weight per prime can reduce the obstruction. -/
noncomputable def cancellation (v : ℝ) : ℝ := min 1 (max 0 (-v))

/-- The scale M is independent of the support. Sparse or tiny weights on the
primes in this block force a large cubic deficit, even with arbitrarily large D. -/
theorem block_budget (hs : ∀ d ∈ s, 0 < d) (h1 : 1 ∈ s)
    (hz : ∑ d ∈ s, a d / d = 0) (hg : ∀ n : ℕ, 1 ≤ n → 0 ≤ gap s a n)
    {M : ℕ} (hM : 256 ≤ M) :
    (M : ℝ) / Real.log (8 * M) ≤ (8 * (M : ℝ)) ^ 3 * (2 / 3 - coefficient s a) +
      ∑ p ∈ (Ioc M (8 * M)).filter Nat.Prime, cancellation (weightAt s a p) := by
  let P := (Ioc M (8 * M)).filter Nat.Prime
  have hP : ∀ p ∈ P, 3 ≤ p ∧ Nat.Prime p := by
    intro p hp
    obtain ⟨hp', hprime⟩ := mem_filter.mp hp
    exact ⟨le_trans (by omega : 3 ≤ M) (mem_Ioc.mp hp').1.le, hprime⟩
  refine (count_block hM).trans (le_trans ?_ (add_le_add
    (mul_le_mul_of_nonneg_left (prime_budget hs h1 hz hg hP)
      (by positivity : 0 ≤ (8 * (M : ℝ)) ^ 3)) le_rfl))
  rw [mul_sum, ← sum_add_distrib]
  calc
    _ = ∑ _p ∈ P, (1 : ℝ) := by simp [P]
    _ ≤ _ := by
      refine sum_le_sum fun p hp ↦ ?_
      obtain ⟨hl, hu⟩ := mem_Ioc.mp (mem_filter.mp hp).1
      have h := mul_le_mul_of_nonneg_left (primeWeight_scale hM hl hu)
        (le_max_left (0 : ℝ) (1 + weightAt s a p))
      rw [mul_one, mul_left_comm] at h
      refine le_trans ?_ (add_le_add h le_rfl)
      unfold cancellation
      generalize weightAt s a p = v
      rcases le_total v (-1) with hv | hv
      · rw [min_eq_left (le_trans (by linarith : 1 ≤ -v) (le_max_right _ _))]
        linarith [le_max_left (0 : ℝ) (1 + v)]
      · rw [min_eq_right (max_le (by norm_num) (by linarith : -v ≤ 1))]
        linarith [le_max_right (0 : ℝ) (1 + v), le_max_right (0 : ℝ) (-v)]


/-- The contributions of *all* omitted primes can be summed simultaneously. -/
theorem prime_tail_deficit {D : ℕ} (hD : 2 ≤ D) (hs : ∀ d ∈ s, 0 < d ∧ d ≤ D)
    (h1 : 1 ∈ s) (hz : ∑ d ∈ s, a d / d = 0)
    (hg : ∀ n : ℕ, 1 ≤ n → 0 ≤ gap s a n) :
    (∑' p : ℕ, if D < p ∧ p.Prime then primeWeight p else 0) ≤ 2 / 3 - coefficient s a := by
  refine Real.tsum_le_of_sum_le ?_ ?_
  · intro p
    change 0 ≤ if D < p ∧ p.Prime then primeWeight p else 0
    split
    · rename_i h
      have hp : (2 : ℝ) < p := by exact_mod_cast hD.trans_lt h.1
      have hp' : 0 < (p : ℝ) ^ 2 - 1 := by nlinarith
      unfold primeWeight
      positivity
    · exact le_rfl
  · intro P
    rw [← sum_filter]
    refine prime_deficit (fun d hd ↦ (hs d hd).1) h1 hz hg fun p hp ↦ ?_
    obtain ⟨hl, hprime⟩ := (mem_filter.mp hp).2
    exact ⟨by omega, hprime, fun hps ↦ (not_le.mpr hl) (hs p hps).2⟩

end ArithmeticJets.Kernel
