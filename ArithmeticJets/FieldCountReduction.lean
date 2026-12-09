module

public import ArithmeticJets.FieldCounts
public import ArithmeticJets.LocalIndex

/-!
# Reduction to the prescribed-ramification and torsion estimates

The local index bound supplies the missing input for the Malle counting argument.
-/

public section

namespace ClassGroupsAndFields

open Arithmetic.Variants.ExplicitInequalities
open ExplicitBounds.CountingFieldsBounds.TowerConstants

/-- Specialize the inertia theorem to finite subfields of the algebraic closure. -/
theorem local_index_bound : Torsion.LocalIndexBound := by
  intro K p hp
  obtain ⟨hprime, hd, _⟩ := Nat.mem_primeFactors.mp hp
  exact CountingFields.exists_index_le_discr K.1 hprime (Int.natCast_dvd.mpr hd)

/-- The original ten bounds reduce to two estimates with the specified constants. -/
theorem statement_iff_two_bounds :
    Statement ↔
      Torsion.UnramifiedOutsideWith fiveExponentialsConstant ∧
      Torsion.ClassGroupTorsionWith (fun d l g ↦ fiveExponentialsConstant ((d + 1) * l) g) :=
  statement_iff_of_local_index local_index_bound

end ClassGroupsAndFields
