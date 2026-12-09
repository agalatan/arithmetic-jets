module

public import ArithmeticJets.SharpMordell.DiscBound
public import ArithmeticJets.SharpMordell.EnumerateSupport
public import ArithmeticJets.SharpMordell.ResidueDescent

/-!
# Splitting the marked support over a number field

One finite extension of the prescribed number field realizes every embedding
of every marked residue field. Thus the support becomes rational, and counting
geometric points gives the required number of distinct sections.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpMordellConjecture

open Arithmetic Arithmetic.SmoothCurve AlgebraicGeometry CategoryTheory Module

/-- After a finite extension of the supplied number field, all marks split. -/
theorem splitting_exists : SplittingExists := by
  intro F _ _ P E _ _ _
  let K (i : P.Δ) := ↥(P.C.X.residueField i.val)
  let : ∀ i, Field (K i) := fun i ↦ inferInstanceAs (Field (P.C.X.residueField i.val))
  let : ∀ i, Algebra F (K i) := fun i ↦
    Algebra.compHom _ ((P.C.X.Γevaluation i.val).hom.comp ((Scheme.ΓSpecIso (.of F)).inv ≫
      P.C.hom.appTop).hom)
  have : ∀ i, Module.Finite F (K i) := by
    intro i
    have he : P.C.hom.residueDegree i.val = finrank F (K i) :=
      P.C.hom.residueDegree_eq_finrank i.val
    exact Module.finite_of_finrank_pos
      (he ▸ closed_residue_degree_pos P.C i.val (P.closed i.val i.property))
  obtain ⟨M, hM, nM, a, b, t, h⟩ := common_field F E K
  obtain ⟨D, p, x, hp, hx⟩ := change_curve P M
  refine ⟨M, hM, nM, a, b, t, ?_⟩
  apply split_of_rational_support (P := P) hp x hx
  intro z hz
  exact rational_over_mark hp z (P.closed _ hz) (h ⟨p z, hz⟩)

/-- Both clauses of the archived Sharp Mordell splitting specification. -/
theorem splitting_properties : SplittingProperties :=
  splitting_iff_exists.mpr splitting_exists

open Arithmetic.MilnorWood

/-- The five geometric inputs left after constructing the splitting. -/
def RemainingGeometry : Prop :=
  Complete ∧ FiniteBad ∧ PsiFibre ∧ WeilOfDiscs ∧ DiscsOfWeil

/-- Splitting is no longer an independent geometric hypothesis. -/
theorem geometry_iff_remaining : Geometry ↔ RemainingGeometry :=
  ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, splitting_properties, h.2⟩⟩

/-- Remove both the separate disc estimate and the splitting hypothesis. -/
theorem statement_iff_without_splitting : Statement ↔ RemainingGeometry ∧ RemainingEstimates :=
  statement_iff_without_disc.trans (and_congr_left' geometry_iff_remaining)

end SharpMordellConjecture
