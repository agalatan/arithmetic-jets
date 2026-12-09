-- ArithmeticJets/SmoothedTrapezoid.lean
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic.Linarith

/-! # Composite trapezoids with a final fractional cell -/

@[expose] public section
namespace ArithmeticJets.Smoothed

open Finset intervalIntegral MeasureTheory

/-- On a concave arc, the secant bounds the integral from below. The endpoint
tangents bound the excess using the drop of the derivative across the cell. -/
theorem trapezoid_cell {a b : ℝ} {f g : ℝ → ℝ} (hab : a ≤ b) (hlen : b - a ≤ 1)
    (hf : ∀ u ∈ Set.Icc a b, HasDerivAt f (g u) u) (hg : AntitoneOn g (Set.Icc a b)) :
    (b - a) * (f a + f b) / 2 ≤ (∫ u in a..b, f u) ∧
      (∫ u in a..b, f u) ≤ (b - a) * (f a + f b) / 2 + (g a - g b) / 8 := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  have hc : ContinuousOn f (Set.Icc a b) := fun u hu ↦ (hf u hu).continuousAt.continuousWithinAt
  have hi : IntervalIntegrable f volume a b := ContinuousOn.intervalIntegrable
    (by rwa [Set.uIcc_of_le hab])
  have ha := Set.left_mem_Icc.mpr hab
  have hb := Set.right_mem_Icc.mpr hab
  have hs : ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc a b, u ≤ v →
      g v * (v - u) ≤ f v - f u ∧ f v - f u ≤ g u * (v - u) := by
    intro u hu v hv huv
    rcases huv.eq_or_lt with rfl | huv'
    · simp
    have hsub := Set.Icc_subset_Icc hu.1 hv.2
    obtain ⟨c, hcm, hd⟩ := exists_hasDerivAt_eq_slope f g huv' (hc.mono hsub)
      (fun z hz ↦ hf z (hsub (Set.Ioo_subset_Icc_self hz)))
    have hcu := hsub (Set.Ioo_subset_Icc_self hcm)
    have h1 := hg hcu hv hcm.2.le
    have h2 := hg hu hcu hcm.1.le
    rw [hd] at h1 h2
    exact ⟨(le_div_iff₀ (sub_pos.mpr huv')).mp h1, (div_le_iff₀ (sub_pos.mpr huv')).mp h2⟩
  have haff (c p l r : ℝ) : (∫ u in l..r, c + p * u) =
      (r - l) * c + p * ((r ^ 2 - l ^ 2) / 2) := by
    rw [intervalIntegral.integral_add intervalIntegrable_const
      (show IntervalIntegrable (fun u ↦ p * u) volume l r from
        (continuous_const.mul continuous_id).intervalIntegrable _ _),
      intervalIntegral.integral_const,
      smul_eq_mul, intervalIntegral.integral_const_mul, integral_id]
  have hia (c p l r : ℝ) : IntervalIntegrable (fun u ↦ c + p * u) volume l r :=
    (continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable _ _
  constructor
  · have hl : (∫ u in a..b, (b * f a - a * f b) + (f b - f a) * u) ≤
        ∫ u in a..b, (b - a) * f u := by
      apply integral_mono_on hab (hia _ _ _ _) (hi.const_mul _)
      intro u hu
      linarith only [mul_le_mul_of_nonneg_right (hs a ha u hu hu.1).1 (sub_nonneg.mpr hu.2),
        mul_le_mul_of_nonneg_right (hs u hu b hb hu.2).2 (sub_nonneg.mpr hu.1)]
    rw [haff, intervalIntegral.integral_const_mul] at hl
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hlt)
    linarith only [hl]
  · let m := (a + b) / 2
    have ham : a ≤ m := by unfold m; linarith
    have hmb : m ≤ b := by unfold m; linarith
    have hil : IntervalIntegrable f volume a m := hi.mono_set (by
      rw [Set.uIcc_of_le hab, Set.uIcc_of_le ham]
      exact Set.Icc_subset_Icc le_rfl hmb)
    have hir : IntervalIntegrable f volume m b := hi.mono_set (by
      rw [Set.uIcc_of_le hab, Set.uIcc_of_le hmb]
      exact Set.Icc_subset_Icc ham le_rfl)
    have hl : (∫ u in a..m, f u) ≤ ∫ u in a..m, (f a - g a * a) + g a * u := by
      apply integral_mono_on ham hil (hia _ _ _ _)
      intro u hu
      linarith only [(hs a ha u ⟨hu.1, hu.2.trans hmb⟩ hu.1).2]
    have hr : (∫ u in m..b, f u) ≤ ∫ u in m..b, (f b - g b * b) + g b * u := by
      apply integral_mono_on hmb hir (hia _ _ _ _)
      intro u hu
      linarith only [(hs u ⟨ham.trans hu.1, hu.2⟩ b hb hu.2).1]
    rw [haff] at hl hr
    rw [← integral_add_adjacent_intervals hil hir]
    have hsq : (b - a) ^ 2 ≤ 1 := by nlinarith
    unfold m at hl hr ⊢
    linarith only [hl, hr, mul_le_mul_of_nonneg_right hsq (sub_nonneg.mpr (hg ha hb hab))]

/-- Compare the sum at integer samples to the integral. The lower bound charges only
the endpoint derivative drop. The upper bound retains the fractional-cell correction. -/
theorem trapezoid_sum {x : ℝ} {f g : ℝ → ℝ} (hx : 1 ≤ x) (h1 : f 1 = 0) (h0 : f x = 0)
    (hnn : ∀ u ∈ Set.Icc 1 x, 0 ≤ f u) (hf : ∀ u ∈ Set.Icc 1 x, HasDerivAt f (g u) u)
    (hg : AntitoneOn g (Set.Icc 1 x)) :
    (∫ u in (1 : ℝ)..x, f u) - (g 1 - g x) / 8 ≤ (∑ m ∈ Icc 1 ⌊x⌋₊, f m) ∧
      (∑ m ∈ Icc 1 ⌊x⌋₊, f m) ≤ (∫ u in (1 : ℝ)..x, f u) +
        (1 - (x - ⌊x⌋₊)) * f ⌊x⌋₊ / 2 := by
  have hc : ContinuousOn f (Set.Icc 1 x) :=
    fun u hu ↦ (hf u hu).continuousAt.continuousWithinAt
  have split : ∀ {a b : ℝ}, 1 ≤ a → a ≤ b → b ≤ x →
      (∫ u in (1 : ℝ)..a, f u) + (∫ u in a..b, f u) = (∫ u in (1 : ℝ)..b, f u) := by
    intro a b ha hab hb
    apply integral_add_adjacent_intervals
    · exact (hc.mono (by rw [Set.uIcc_of_le ha]
                         exact Set.Icc_subset_Icc le_rfl (hab.trans hb))).intervalIntegrable
    · exact (hc.mono (by rw [Set.uIcc_of_le hab]
                         exact Set.Icc_subset_Icc ha hb)).intervalIntegrable
  have whole : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ x →
      (∑ m ∈ Icc 1 n, f m) - f n / 2 ≤ (∫ u in (1 : ℝ)..n, f u) ∧
        (∫ u in (1 : ℝ)..n, f u) ≤ (∑ m ∈ Icc 1 n, f m) - f n / 2 + (g 1 - g n) / 8 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp [h1]
    | succ n hn ih =>
      intro hnx
      have ha : 1 ≤ (n : ℝ) := by exact_mod_cast hn
      have hab : (n : ℝ) ≤ ↑(n + 1) := by push_cast; linarith
      have sub := Set.Icc_subset_Icc ha hnx
      have hh := trapezoid_cell hab (by push_cast; linarith)
        (fun u hu ↦ hf u (sub hu)) (hg.mono sub)
      obtain ⟨hl, hr⟩ := ih (hab.trans hnx)
      rw [sum_Icc_succ_top (by omega : 1 ≤ n + 1), ← split ha hab hnx]
      have hlen : (↑(n + 1) : ℝ) - n = 1 := by push_cast; ring
      rw [hlen, one_mul] at hh
      constructor <;> linarith only [hl, hr, hh.1, hh.2]
  have hn : 1 ≤ ⌊x⌋₊ := by simpa
  have ha : 1 ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hn
  have hab := Nat.floor_le (show 0 ≤ x by linarith)
  have hlen : x - ⌊x⌋₊ ≤ 1 := by linarith [Nat.lt_floor_add_one x]
  have sub := Set.Icc_subset_Icc ha (le_refl x)
  have hh := trapezoid_cell hab hlen (fun u hu ↦ hf u (sub hu)) (hg.mono sub)
  rw [h0, add_zero] at hh
  have corr := mul_nonneg (sub_nonneg.mpr hlen) (hnn _ ⟨ha, hab⟩)
  obtain ⟨hl, hr⟩ := whole _ hn hab
  rw [← split ha hab le_rfl]
  constructor <;> linarith only [hl, hr, hh.1, hh.2, corr]

end ArithmeticJets.Smoothed
