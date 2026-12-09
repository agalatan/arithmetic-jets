module

public import ArithmeticJets.SharpMordell.MarkIdeal
public import ArithmeticJets.SharpMordell.MarkLift
public import ArithmeticJets.SharpMordell.MarkReduction
public import ArithmeticJets.SharpMordell.Nested

/-!
# Removing the separate marked height estimate

Distinct rational marks cut out a nonzero radical ideal with split quotient.
Separation at a good place also splits the integral quotient. The divisor height
witnesses therefore suffice with the original field, bad set and constants.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpMordellConjecture

open Arithmetic.MilnorWood NumberField Module
open scoped LaurentSeries

/-- Distinct field-valued characters cut out a reduced quotient of dimension
equal to the number of characters. This includes the zero-dimensional empty case. -/
theorem mark_ideal_properties {F A : Type} [Field F] [CommRing A] [Algebra F A] {n : ℕ}
    (χ : Fin n → A →ₐ[F] F) (hi : Function.Injective χ) :
    (⨅ i, RingHom.ker (χ i)).IsRadical ∧ finrank F (A ⧸ (⨅ i, RingHom.ker (χ i))) = n := by
  have sep (i j : Fin n) (h : i ≠ j) : ∃ a, IsUnit (χ i a - χ j a) := by
    obtain ⟨a, ha⟩ := DFunLike.ne_iff.mp (hi.ne h)
    exact ⟨a, isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ha)⟩
  obtain ⟨e⟩ := split_quotient χ sep
  refine ⟨Ideal.isRadical_iInf _ (fun i ↦ (RingHom.ker_isPrime (χ i)).isRadical), ?_⟩
  rw [e.toLinearEquiv.finrank_eq, finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- Every divisor bound gives the corresponding marked bound with no change in constants. -/
theorem marked_height_of_divisor {g n r : ℕ} {ε B : ℝ} (hd : DivisorHeightAt g n r ε B) :
    MarkedHeightAt g n r ε B := by
  intro F _ _ hr A χ S hA hi good
  let I := ⨅ i, RingHom.ker (χ i)
  obtain ⟨rad, dim⟩ := mark_ideal_properties χ hi
  have hv : ∀ i, ∀ f ∈ I, χ i f = 0 :=
    fun i _ hf ↦ RingHom.mem_ker.mp (Ideal.mem_iInf.mp hf i)
  refine marked_of_divisor χ hv dim (hd F hr A I S hA (mark_ideal_ne_bot χ hA) rad dim ?_)
  exact fun w hw ↦ divisor_reduction_of_marked χ (good w hw)

/-- The marked half of the uniform estimate is redundant for every bound function. -/
theorem pair_height_iff_divisor (G : ℕ → ℕ) :
    PairHeightWith G ↔ ∀ s g n : ℕ, 0 < g → g + n ≤ s →
      DivisorHeightAt g n s (1 / (s + 1)) (G s) := by
  refine ⟨fun h s g n hg hn ↦ (h s g n hg hn).2, ?_⟩
  intro h s g n hg hn
  exact ⟨marked_height_of_divisor (h s g n hg hn), h s g n hg hn⟩

/-- The original ring conjunction needs only the point and divisor estimates. -/
theorem rings_iff_point_and_divisor : Rings ↔
    (∀ s g : ℕ, 0 < g → g ≤ s → PointHeightAt g s (1 / (s + 1)) (nestedBound 22 s)) ∧
    ∀ s g n : ℕ, 0 < g → g + n ≤ s →
      DivisorHeightAt g n s (1 / (s + 1)) (nestedBound 23 s) := by
  rw [Rings, PointHeightDiagonal, PairHeightDiagonal, pair_height_iff_divisor]
  exact ⟨fun h ↦ ⟨h.1.2, h.2.2⟩, fun h ↦
    ⟨⟨nested_computable 22, h.1⟩, nested_computable 23, h.2⟩⟩

end SharpMordellConjecture
