-- ArithmeticJets/SmoothedTransform.lean
module

public import ArithmeticJets

/-!
# Signed factorial bounds for the quadratic LCM mean

Expand each logarithm as a divisor sum and reindex by its divisor first. This leaves
one inequality per von Mangoldt weight, so only the combined quadratic kernels need
to be dominated. The coefficients of the kernels may have either sign.
-/

@[expose] public section

namespace ArithmeticJets.Smoothed

open Finset ArithmeticFunction

/-- Reindex a logarithmically weighted finite sum by positive multiples.
The outer limit may be padded to any common upper bound. -/
theorem sum_log_by_multiples (f : ℕ → ℝ) {N t : ℕ} (hNt : N ≤ t) :
    ∑ m ∈ Icc 1 N, f m * Real.log m =
      ∑ u ∈ Icc 1 t, (∑ j ∈ Icc 1 (N / u), f (j * u)) * vonMangoldt u := by
  calc
    _ = ∑ m ∈ Icc 1 N, ∑ u ∈ Icc 1 t,
        if u ∣ m then f m * vonMangoldt u else 0 := by
      refine sum_congr rfl fun m hm ↦ ?_
      obtain ⟨hm1, hmN⟩ := mem_Icc.mp hm
      have hdiv : (Icc 1 t).filter (· ∣ m) = m.divisors := by
        ext u
        rw [mem_filter]
        exact ⟨fun h ↦ Nat.mem_divisors.mpr ⟨h.2, by omega⟩, fun h ↦
          ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors h, (Nat.divisor_le h).trans (hmN.trans hNt)⟩,
            Nat.dvd_of_mem_divisors h⟩⟩
      rw [← sum_filter, hdiv, ← mul_sum, vonMangoldt_sum]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun u hu ↦ ?_
      have hu0 : 0 < u := (mem_Icc.mp hu).1
      rw [← sum_filter, sum_mul]
      symm
      refine sum_bij (fun j _ ↦ j * u) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro j hj
        obtain ⟨hj1, hjN⟩ := mem_Icc.mp hj
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hj1 hu0,
          (Nat.le_div_iff_mul_le hu0).mp hjN⟩, dvd_mul_left _ _⟩
      · exact fun _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_right hu0 h
      · intro m hm
        obtain ⟨hm, hud⟩ := mem_filter.mp hm
        obtain ⟨hm1, hmN⟩ := mem_Icc.mp hm
        have hmul := Nat.div_mul_cancel hud
        refine ⟨m / u, mem_Icc.mpr ⟨?_, (Nat.le_div_iff_mul_le hu0).mpr ?_⟩, hmul⟩
        · exact (Nat.le_div_iff_mul_le hu0).mpr (by simpa using Nat.le_of_dvd hm1 hud)
        · exact hmul.le.trans hmN

/-- A signed combination of factorial ramps below the single ramp at each scale
gives a lower bound for the weighted logarithm of the LCM. A zero index, if present,
contributes an empty sum on both sides of the transform. -/
theorem weighted_log_lcm_lower (s : Finset ℕ) (a : ℕ → ℝ) (Q : ℝ) (t : ℕ)
    (h : ∀ u : ℕ, 0 < u → u ≤ t →
      ∑ d ∈ s, a d * (∑ j ∈ Icc 1 (t / (u * d)),
        ((t : ℝ) ^ 2 - ((u : ℝ) * d * j) ^ 2)) ≤ Q * ((t : ℝ) ^ 2 - (u : ℝ) ^ 2)) :
    ∑ d ∈ s, a d * (∑ m ∈ Icc 1 (t / d),
      ((t : ℝ) ^ 2 - ((d : ℝ) * m) ^ 2) * Real.log m) ≤
      Q * ∑ j ∈ range t, (2 * (j : ℝ) + 1) * Real.log (Nat.lcmUpto j) := by
  have hpad : ∑ u ∈ range t, ((t : ℝ) ^ 2 - (u : ℝ) ^ 2) * vonMangoldt u =
      ∑ u ∈ Icc 1 t, ((t : ℝ) ^ 2 - (u : ℝ) ^ 2) * vonMangoldt u := by
    have heq : ∑ u ∈ Icc 1 t, ((t : ℝ) ^ 2 - (u : ℝ) ^ 2) * vonMangoldt u =
        ∑ u ∈ range (t + 1), ((t : ℝ) ^ 2 - (u : ℝ) ^ 2) * vonMangoldt u := by
      apply sum_subset
      · exact fun x hx ↦ mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hx).2)
      · intro x hx hx'
        simp only [mem_range] at hx
        simp only [mem_Icc] at hx'
        have : x = 0 := by omega
        simp [this]
    rw [heq, sum_range_succ]
    simp
  rw [weighted_log_lcm, hpad, mul_sum]
  calc
    _ = ∑ d ∈ s, ∑ u ∈ Icc 1 t, a d * (∑ j ∈ Icc 1 (t / (u * d)),
        ((t : ℝ) ^ 2 - ((u : ℝ) * d * j) ^ 2)) * vonMangoldt u := by
      refine sum_congr rfl fun d _ ↦ ?_
      rw [sum_log_by_multiples _ (Nat.div_le_self t d), mul_sum]
      refine sum_congr rfl fun u _ ↦ ?_
      rw [Nat.div_div_eq_div_mul, Nat.mul_comm d u, ← mul_assoc]
      congr 2
      refine sum_congr rfl fun j _ ↦ ?_
      push_cast
      ring
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun u hu ↦ ?_
      rw [← sum_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (h u (mem_Icc.mp hu).1 (mem_Icc.mp hu).2)
        vonMangoldt_nonneg

end ArithmeticJets.Smoothed
