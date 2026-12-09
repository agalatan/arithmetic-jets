module

public import ArithmeticJets.SharpMordell.DiscBound
public import ArithmeticJets.SharpMordell.Enumerate
public import ArithmeticJets.SharpMordell.RationalSection
public import ArithmeticJets.SharpMordell.RationalSupport
public import ArithmeticJets.SharpMordell.SectionFiber

/-!
# The canonical estimate from divisor forms

Equality of cardinality and degree forces every closed mark to be rational.
The chosen change of field therefore already carries a splitting, so the
divisor estimate applies directly to the given point and pluriforms.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpMordellConjecture

open Arithmetic Arithmetic.SmoothCurve Arithmetic.MilnorWood AlgebraicGeometry CategoryTheory

/-- After any field extension the rational support has the same number of
distinct centres, even when it is empty. -/
theorem split_rational_support {F E : Type} [Field F] [Field E] [Algebra F E]
    {P : Pair F} {C' : SmoothCurve E} {p : C'.X ⟶ P.C.X} {n : ℕ}
    (hc : P.Δ.card = n) (hd : P.degree = n) (hp : IsBaseChange p) :
    ∃ y : Fin n → C'.Point, Function.Injective y ∧
      p ⁻¹' (P.Δ : Set P.C.X) = Set.range (fun i ↦ (y i).centre) := by
  apply enumerate_fibers (fun z ↦ p z) (fun q : C'.Point ↦ q.centre) hc
  intro z hz
  have he := (card_eq_degree_iff P).mp (hc.trans hd.symm) z hz
  obtain ⟨j, hj⟩ := section_of_degree_one P.C z he
  rw [← hj]
  exact section_fiber hp j

/-- The extension degree, exceptional set, exponent and additive bound are unchanged. -/
theorem canonical_of_divisor_forms {g n r : ℕ} {ε B : ℝ} (h : DivisorFormsAt g n r ε B) :
    CanonicalHeightWith g n r (1 + ε) (1 + ε) B := by
  intro F E _ _ _ _ _ P C' p x S hr hg hc hd hp hx hS
  obtain ⟨y, hi, hy⟩ := split_rational_support hc hd hp
  let σ : P.Split E n := ⟨C', p, x, y, hp, hx, hi, hy⟩
  exact h F E P σ S hr hg hS

/-- In positive genus the archived divisor bound has exactly the required constants. -/
theorem canonical_of_divisor (h : DivisorAckermannBounds) : CanonicalAckermannBounds := by
  intro s g n hg hn
  exact canonical_of_divisor_forms ((h s n).2 g hg hn)

/-- The quantitative inputs left after deriving both disc and canonical estimates. -/
def FourEstimates : Prop :=
  HeightAckermannBounds ∧ DivisorAckermannBounds ∧
  (∀ s g : ℕ, 0 < g → g ≤ s → PointHeightAt g s (1 / (s + 1)) (nestedBound 22 s)) ∧
  PairHeightWith (nestedBound 23)

/-- This equivalence uses the original statement, including the unweighted mass. -/
theorem statement_iff_four_estimates : Statement ↔ Geometry ∧ FourEstimates := by
  rw [statement_iff_without_disc]
  exact ⟨fun ⟨geo, h, _, rest⟩ ↦ ⟨geo, h, rest⟩,
    fun ⟨geo, h, rest⟩ ↦ ⟨geo, h, canonical_of_divisor rest.1, rest⟩⟩

end SharpMordellConjecture
