module

public import ArithmeticJets.ExplicitHermite
public import ArithmeticJets.KummerCounting
public import ArithmeticJets.QuadraticCounting
public import ArithmeticJets.RamificationFinite

/-!
# The remaining range in the prescribed-ramification estimate

The explicit Hermite count covers every degree through a fourfold tower in the modulus.
Together with the quadratic bound and the squarefree reduction, this isolates the open
range of the ten field-counting and torsion estimates with their original constants.
-/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ClassGroupsAndFields

open CountingFields Module NumberField AbcStatement
open ExplicitBounds.CountingFieldsBounds.TowerConstants

/-- The prescribed-ramification estimate holds through an explicit fourfold tower. -/
theorem unramified_below_tower (d g m : ℕ) (hm : 0 < m)
    (hb : m ≤ tower 4 (2 ^ (7 * (d + 4) ^ 4) * (g + 1) ^ 6)) :
    AtMost {K | finrank ℚ K.1 = d ∧
        ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m}
      (fiveExponentialsConstant d g * (m : ℝ) ^ (1 / (g + 1 : ℝ))) := by
  obtain ⟨hf, hc⟩ := ncard_discr_le_tower d g m hb
  have sub : {K : Subfields | finrank ℚ K.1 = d ∧
      ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m} ⊆
      {K | finrank ℚ K.1 = d ∧ |discr K.1| ≤ (↑(m ^ (2 * d ^ 2)) : ℤ)} := by
    rintro K ⟨rfl, hK⟩
    refine ⟨rfl, ?_⟩
    rw [← Int.natCast_natAbs]
    exact Int.ofNat_le.mpr (Nat.le_of_dvd (pow_pos hm _) (discr_dvd_of_support K.1 hm hK))
  refine ⟨hf.subset sub, (Nat.cast_le.mpr ((Set.ncard_le_ncard sub hf).trans hc)).trans ?_⟩
  exact le_mul_of_one_le_right (by positivity)
    (Real.one_le_rpow (by exact_mod_cast hm) (by positivity))

/-- The remaining range starts above the fourfold tower and in degree at least three. -/
theorem statement_iff_above_tower :
    Statement ↔ ∀ d g m : ℕ, 3 ≤ d →
      tower 4 (2 ^ (7 * (d + 4) ^ 4) * (g + 1) ^ 6) < m → Squarefree m →
      (({K : Subfields | finrank ℚ K.1 = d ∧
        ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m}.ncard : ℕ) : ℝ) ≤
          fiveExponentialsConstant d g * (m : ℝ) ^ (1 / (g + 1 : ℝ)) := by
  rw [statement_iff_unramified, unramified_iff_squarefree_card]
  refine ⟨fun h d g m _ _ hm ↦ h d g m hm, ?_⟩
  intro h d g m hm
  have hm0 := Nat.pos_of_ne_zero hm.ne_zero
  rcases le_or_gt m (tower 4 (2 ^ (7 * (d + 4) ^ 4) * (g + 1) ^ 6)) with hb | hb
  · exact (unramified_below_tower d g m hm0 hb).2
  rcases le_or_gt 3 d with hd | hd
  · exact h d g m hd hb hm
  · exact (unramified_of_degree_le_two d g m (by omega) hm0).2

end ClassGroupsAndFields
