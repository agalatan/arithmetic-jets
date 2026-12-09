-- ArithmeticJets/KernelRigidity.lean
module

public import ArithmeticJets.KernelVariation
public import ArithmeticJets.KernelConvolution
public import ArithmeticJets.KernelSquarefree

/-! # Quantitative Möbius rigidity and the number of coefficients -/

@[expose] public section
namespace ArithmeticJets.Kernel

open Finset ArithmeticFunction

variable {s : Finset ℕ} {a : ℕ → ℝ}

/-- The discrete second differences of the slack charge at most three knots each. -/
theorem divisor_variation (hs : ∀ d ∈ s, 0 < d) (hz : ∑ d ∈ s, a d / d = 0)
    (hg : ∀ n : ℕ, 1 ≤ n → 0 ≤ gap s a n) (N : ℕ) :
    (∑ n ∈ Icc 1 N,
      |(∑ d ∈ n.divisors, weightAt s a d) - (if n = 1 then 1 else 0)| / (n : ℝ) ^ 3) ≤
      21 / 4 * (2 / 3 - coefficient s a) := by
  have he : HasSum (knotMass s a) (2 / 3 - coefficient s a) := deficit_series hs hz hg
  have hbound (f : ℕ → ℕ) (hinj : Set.InjOn f ↑(Icc 1 N)) :
      (∑ n ∈ Icc 1 N, knotMass s a (f n)) ≤ 2 / 3 - coefficient s a := by
    rw [← sum_image hinj]
    exact sum_le_hasSum _ (fun n _ ↦ knotMass_nonneg hg n) he
  have hm := hbound (fun n ↦ n - 1) (by
    intro x hx y hy hxy
    simp only [mem_coe, mem_Icc] at hx hy
    dsimp at hxy
    omega)
  have hc := sum_le_hasSum (Icc 1 N) (fun n _ ↦ knotMass_nonneg hg n) he
  have hp := hbound (fun n ↦ n + 1) (by intro i _ j _ h; exact Nat.succ.inj h)
  refine (sum_le_sum (s := Icc 1 N) (fun n hn ↦ local_variation hs hg (mem_Icc.mp hn).1)).trans ?_
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
  linarith only [hm, hc, hp]

/-- Every near-extremizer agrees with the Möbius function in inverse-cube weighted
absolute error. This simultaneous bound holds for every finite cutoff. -/
theorem moebius_rigidity (hs : ∀ d ∈ s, 0 < d) (hz : ∑ d ∈ s, a d / d = 0)
    (hg : ∀ n : ℕ, 1 ≤ n → 0 ≤ gap s a n) (N : ℕ) :
    (∑ n ∈ Icc 1 N, |weightAt s a n - (moebius n : ℝ)| / (n : ℝ) ^ 3) ≤
      105 / 16 * (2 / 3 - coefficient s a) := by
  let b := fun n : ℕ ↦ |(∑ d ∈ n.divisors, weightAt s a d) - (if n = 1 then 1 else 0)|
  refine le_trans ?_ ((sum_divisor_bound b (fun _ ↦ abs_nonneg _) N).trans ?_)
  · exact sum_le_sum fun n hn ↦ div_le_div_of_nonneg_right
      (inversion_bound (mem_Icc.mp hn).1) (by positivity)
  · unfold b
    linarith only [divisor_variation hs hz hg N]

/-- Missing squarefree coefficients already incur a unit absolute error. -/
theorem missing_squarefree (hs : ∀ d ∈ s, 0 < d) (hz : ∑ d ∈ s, a d / d = 0)
    (hg : ∀ n : ℕ, 1 ≤ n → 0 ≤ gap s a n) (N : ℕ) :
    (((Icc 1 N).filter Squarefree \ s).card : ℝ) ≤
      (N : ℝ) ^ 3 * (105 / 16 * (2 / 3 - coefficient s a)) := by
  let P := (Icc 1 N).filter Squarefree \ s
  have hsub : P ⊆ Icc 1 N := fun _ h ↦ (mem_filter.mp (mem_sdiff.mp h).1).1
  let f := fun n : ℕ ↦ |weightAt s a n - (moebius n : ℝ)| / (n : ℝ) ^ 3
  calc
    _ = ∑ _n ∈ P, (1 : ℝ) := by simp [P]
    _ ≤ ∑ n ∈ P, (N : ℝ) ^ 3 * f n := by
      refine sum_le_sum fun n hn ↦ ?_
      obtain ⟨hn', hout⟩ := mem_sdiff.mp hn
      obtain ⟨hi, hsq⟩ := mem_filter.mp hn'
      obtain ⟨hpos, hu⟩ := mem_Icc.mp hi
      have hm : |(moebius n : ℝ)| = 1 := by exact_mod_cast abs_moebius_eq_one_of_squarefree hsq
      simp only [f, weightAt, ite_eq_right hout, zero_sub, abs_neg, hm]
      rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity), one_mul]
      exact pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hu) 3
    _ ≤ _ := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (sum_le_sum_of_subset_of_nonneg hsub
        (fun n _ _ ↦ by unfold f; positivity)).trans (moebius_rigidity hs hz hg N)

/-- The number of available indices alone forces a loss, no matter how large
the indices themselves are. The cutoff at three times the cardinality balances
the squarefree count against the cubic weight. -/
theorem cardinal_deficit (hs : ∀ d ∈ s, 0 < d) (hz : ∑ d ∈ s, a d / d = 0)
    (hg : ∀ n : ℕ, 1 ≤ n → 0 ≤ gap s a n) (hne : s.Nonempty) :
    8 / (2835 * (s.card : ℝ) ^ 2) ≤ 2 / 3 - coefficient s a := by
  have hpos : 0 < (s.card : ℝ) := by exact_mod_cast card_pos.mpr hne
  let P := (Icc 1 (3 * s.card)).filter Squarefree
  have h1 : 3 * s.card ≤ 2 * P.card := squarefree_count _
  have h2 : P.card ≤ (P \ s).card + s.card := by
    refine le_trans (card_le_card (show P ⊆ (P \ s) ∪ s from ?_)) (card_union_le _ _)
    intro n hn
    by_cases h : n ∈ s <;> simp [h, hn]
  have h3 : (s.card : ℝ) ≤ 2 * ((P \ s).card : ℝ) := by
    exact_mod_cast (show s.card ≤ 2 * (P \ s).card by omega)
  have h4 := missing_squarefree hs hz hg (3 * s.card)
  push_cast at h4
  rw [div_le_iff₀ (by positivity), ← mul_le_mul_iff_right₀ hpos]
  unfold P at h3
  linarith only [h3, h4]

/-- Even a loss-free comparison of this form has a finite reach in terms of
the number of weights. The bound is independent of the largest index. -/
theorem cardinal_height (hs : ∀ d ∈ s, 0 < d) (hz : ∑ d ∈ s, a d / d = 0)
    (hg : ∀ n : ℕ, 1 ≤ n → 0 ≤ gap s a n) (hne : s.Nonempty)
    {t B : ℝ} (ht : 0 < t) (hB : 0 ≤ B)
    (h : 2 / 3 * t ^ 3 - t ^ 2 * Real.sqrt t < coefficient s a * t ^ 3 - B * t ^ 2) :
    t < (2835 / 8 * (s.card : ℝ) ^ 2) ^ 2 := by
  have hc : 0 < (s.card : ℝ) := by exact_mod_cast card_pos.mpr hne
  have he : (2 / 3 - coefficient s a) * t < Real.sqrt t := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg t)
    linarith only [h, mul_nonneg hB (sq_nonneg t)]
  have he' := (mul_le_mul_of_nonneg_right (cardinal_deficit hs hz hg hne) ht.le).trans_lt he
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)] at he'
  have hr := Real.sqrt_pos.mpr ht
  have hsqrt : Real.sqrt t < 2835 / 8 * (s.card : ℝ) ^ 2 := by
    apply lt_of_mul_lt_mul_right _ hr.le
    rw [← sq, Real.sq_sqrt ht.le]
    linarith only [he']
  simpa only [Real.sq_sqrt ht.le] using pow_lt_pow_left₀ hsqrt hr.le (by norm_num : 2 ≠ 0)

end ArithmeticJets.Kernel
