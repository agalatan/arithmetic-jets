-- ArithmeticJets/SmoothedScale.lean
module

public import ArithmeticJets

/-!
# Interpolation for quadratic LCM weights

Between successive integers the weighted kernel is affine in the squared radius.
At the upper endpoint every new summand vanishes, even for signed coefficients.
-/

@[expose] public section

namespace ArithmeticJets.Smoothed

open Finset

/-- No change at the upper endpoint of a cell, including a new multiple of `d`. -/
theorem ramp_endpoint (n k d : ℕ) (hd : 0 < d) (hn : n ≤ k) (hk : k ≤ n + 1) :
    (∑ j ∈ Icc 1 (n / d), ((k : ℝ) ^ 2 - ((d : ℝ) * j) ^ 2)) =
      ∑ j ∈ Icc 1 (k / d), ((k : ℝ) ^ 2 - ((d : ℝ) * j) ^ 2) := by
  refine sum_subset (Icc_subset_Icc le_rfl (Nat.div_le_div_right hn)) ?_
  intro j hj hout
  obtain ⟨hj, hupper⟩ := mem_Icc.mp hj
  have hlo : ¬ j * d ≤ n := fun h =>
    hout (mem_Icc.mpr ⟨hj, (Nat.le_div_iff_mul_le hd).mpr h⟩)
  have hhi := (Nat.le_div_iff_mul_le hd).mp hupper
  have he : d * j = k := by rw [Nat.mul_comm]; omega
  rw [show (d : ℝ) * j = k by exact_mod_cast he, sub_self]

/-- On a fixed cell, the two squared scales occur linearly. -/
theorem ramp_affine (s : Finset ℕ) (a : ℕ → ℝ) (n : ℕ) (x y : ℝ) :
    (∑ d ∈ s, a d * ∑ j ∈ Icc 1 (n / d), (x ^ 2 - (y * d * j) ^ 2)) =
      x ^ 2 * (∑ d ∈ s, a d * ∑ _j ∈ Icc 1 (n / d), (1 : ℝ)) -
      y ^ 2 * (∑ d ∈ s, a d * ∑ j ∈ Icc 1 (n / d), ((d : ℝ) * j) ^ 2) := by
  rw [mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun d _ => ?_
  simp only [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  ring

/-- An affine inequality in the squared radius follows from its two endpoint values.
The slope after subtracting the majorant determines which endpoint suffices. -/
theorem ramp_between {A B Q l r x y : ℝ}
    (hl : l * A - B ≤ Q * (l - 1)) (hr : r * A - B ≤ Q * (r - 1))
    (hy : 0 ≤ y) (hx : l * y ≤ x) (hx' : x ≤ r * y) :
    x * A - y * B ≤ Q * (x - y) := by
  rcases le_total A Q with h | h
  · linarith only [mul_le_mul_of_nonneg_left hl hy,
      mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr h)]
  · linarith only [mul_le_mul_of_nonneg_left hr hy,
      mul_nonneg (sub_nonneg.mpr hx') (sub_nonneg.mpr h)]

/-- Integer checks suffice at every real scale in each cell, in homogeneous coordinates. -/
theorem ramp_cell (s : Finset ℕ) (a : ℕ → ℝ) (Q : ℝ) (hs : ∀ d ∈ s, 0 < d)
    (h : ∀ n : ℕ, 1 ≤ n →
      (∑ d ∈ s, a d * ∑ j ∈ Icc 1 (n / d), ((n : ℝ) ^ 2 - ((d : ℝ) * j) ^ 2)) ≤
        Q * ((n : ℝ) ^ 2 - 1))
    (n : ℕ) (hn : 1 ≤ n) (x y : ℝ) (hy : 0 ≤ y)
    (hlo : (n : ℝ) * y ≤ x) (hhi : x ≤ ((n + 1 : ℕ) : ℝ) * y) :
    (∑ d ∈ s, a d * ∑ j ∈ Icc 1 (n / d), (x ^ 2 - (y * d * j) ^ 2)) ≤
      Q * (x ^ 2 - y ^ 2) := by
  have hx : 0 ≤ x := le_trans (by positivity) hlo
  have ends (k : ℕ) (hk : n ≤ k) (hk' : k ≤ n + 1) := by
    have e := ramp_affine s a n k 1
    simp only [one_mul, one_pow] at e
    apply le_trans e.symm.le
    refine le_trans (le_of_eq ?_) (h k (hn.trans hk))
    refine sum_congr rfl fun d hd => ?_
    rw [ramp_endpoint n k d (hs d hd) hk hk']
  rw [ramp_affine]
  apply ramp_between (ends n le_rfl (Nat.le_succ n)) (ends (n + 1) (Nat.le_succ n) le_rfl)
    (sq_nonneg _)
  · rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hlo _
  · rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hhi _

/-- Integer checks suffice for all rational dilations of the signed quadratic kernel. -/
theorem ramp_scale (s : Finset ℕ) (a : ℕ → ℝ) (Q : ℝ) (hs : ∀ d ∈ s, 0 < d)
    (h : ∀ n : ℕ, 1 ≤ n →
      (∑ d ∈ s, a d * ∑ j ∈ Icc 1 (n / d), ((n : ℝ) ^ 2 - ((d : ℝ) * j) ^ 2)) ≤
        Q * ((n : ℝ) ^ 2 - 1))
    (t u : ℕ) (hu : 0 < u) (hut : u ≤ t) :
    (∑ d ∈ s, a d * ∑ j ∈ Icc 1 (t / (u * d)), ((t : ℝ) ^ 2 - ((u : ℝ) * d * j) ^ 2)) ≤
      Q * ((t : ℝ) ^ 2 - (u : ℝ) ^ 2) := by
  simp only [← Nat.div_div_eq_div_mul]
  apply ramp_cell s a Q hs h (t / u) (Nat.div_pos hut hu) t u (by positivity)
  · exact_mod_cast Nat.div_mul_le_self t u
  · rw [mul_comm]
    exact_mod_cast (Nat.lt_mul_div_succ t hu).le

end ArithmeticJets.Smoothed
