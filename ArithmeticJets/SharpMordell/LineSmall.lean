module

public import ArithmeticJets.SharpMordell.Defs
public import ArithmeticJets.DifferenceHeight

/-!
# Line height for at most two points

All nonzero differences of a pair agree up to sign, so the normalized height vanishes.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpMordellConjecture

open Arithmetic Arithmetic.SmoothCurve Arithmetic.MilnorWood NumberField IsDedekindDomain

/-- Nonnegative coefficients give a nonnegative prime and discriminant bound. -/
theorem line_bound_nonneg {F : Type} [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) {a b B : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hB : 0 ≤ B) : 0 ≤ bound S a b B := by
  unfold bound
  rw [Real.log_abs]
  exact add_nonneg (add_nonneg
    (mul_nonneg ha (Finset.sum_nonneg fun _ _ ↦ Real.log_natCast_nonneg _))
    (mul_nonneg hb (Real.log_intCast_nonneg _))) hB

/-- The line height inequality holds for tuples of length at most two. -/
theorem line_height_small {n r : ℕ} {a b B : ℝ} (hn : n ≤ 2) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hB : 0 ≤ B) : LineHeightWith n r a b B := by
  intro F E _ _ _ _ _ P u f α S _ _ _ _
  have hα : diffHeight α = 0 := ArithmeticJets.DifferenceHeight.small hn α
  rw [hα, zero_div]
  exact line_bound_nonneg S ha hb hB

end SharpMordellConjecture
