module

public import ArithmeticJets.CommonClosure
public import ArithmeticJets.DiscriminantTransfer
public import ArithmeticJets.QuadraticCounting
public import ArithmeticJets.TwoGroupCount
public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import Mathlib.FieldTheory.Galois.Basic

/-!
# Prescribed ramification for fields with 2-power normal closure
-/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ClassGroupsAndFields.CountingFields

open NumberField IntermediateField Module

/-- The Galois correspondence with both the field degree and subgroup index fixed. -/
noncomputable def subfieldsEquivIndex (E : Subfields) [IsGalois ℚ E.1] (d : ℕ) :
    {K : Subfields // K.1 ≤ E.1 ∧ finrank ℚ K.1 = d} ≃
      {H : Subgroup Gal(E.1/ℚ) // H.index = d} where
  toFun K := ⟨(restrict K.property.1).fixingSubgroup, by
    rw [← finrank_eq_fixingSubgroup_index,
      ← (restrictAlgEquiv K.property.1).toLinearEquiv.finrank_eq]
    exact K.property.2⟩
  invFun H := ⟨⟨lift (fixedField H.val),
    (liftAlgEquiv (fixedField H.val)).toLinearEquiv.finiteDimensional⟩, lift_le _, by
    rw [← (liftAlgEquiv (fixedField H.val)).toLinearEquiv.finrank_eq,
      finrank_eq_fixingSubgroup_index, fixingSubgroup_fixedField]
    exact H.property⟩
  left_inv K := by
    apply Subtype.ext
    apply Subtype.ext
    change lift (fixedField (restrict K.property.1).fixingSubgroup) = K.val.val
    rw [IsGalois.fixedField_fixingSubgroup, lift_restrict]
  right_inv H := by
    apply Subtype.ext
    change (restrict (lift_le (fixedField H.val))).fixingSubgroup = H.val
    have hr : restrict (lift_le (fixedField H.val)) = fixedField H.val :=
      lift_injective E.1 (lift_restrict _)
    rw [hr, fixingSubgroup_fixedField]

/-- Every degree slice inside a finite Galois extension is finite. -/
theorem finite_subfields_le (E : Subfields) [IsGalois ℚ E.1] (d : ℕ) :
    {K : Subfields | K.1 ≤ E.1 ∧ finrank ℚ K.1 = d}.Finite :=
  Set.finite_coe_iff.mp (Finite.of_injective _ (subfieldsEquivIndex E d).injective)

/-- Degree-`d` subfields in the fixed algebraic closure count exactly the subgroups
of index `d`, including conjugate subgroups individually. -/
theorem ncard_subfields_eq_index (E : Subfields) [IsGalois ℚ E.1] (d : ℕ) :
    {K : Subfields | K.1 ≤ E.1 ∧ finrank ℚ K.1 = d}.ncard =
      Nat.card {H : Subgroup Gal(E.1/ℚ) // H.index = d} := by
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_congr (subfieldsEquivIndex E d)

/-- The discriminant support of a number field bounds its number of quadratic subfields. -/
theorem ncard_quadratic_le_of_support (E : Subfields) (m : ℕ) (hm : 0 < m)
    (he : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr E.1 → p ∣ m) :
    {K : Subfields | K.1 ≤ E.1 ∧ finrank ℚ K.1 = 2}.ncard ≤
      2 ^ (1 + m.primeFactors.card) := by
  obtain ⟨hf, hc⟩ := quadratic_count hm
  rw [pow_add, pow_one]
  refine (Set.ncard_le_ncard ?_ hf).trans hc
  rintro K ⟨hKE, hd⟩
  let : Algebra K.1 E.1 := (IntermediateField.inclusion hKE).toRingHom.toAlgebra
  exact ⟨hd, fun p hp h ↦ he p hp (h.trans (discr_dvd_discr K.1 E.1))⟩

local notation "Ω" => AlgebraicClosure ℚ

/-- Count degree-d subfields whose normal closures have 2-power degree.
Conjugate subfields are counted individually, without a Galois assumption on them. -/
theorem two_group_field_count (d m : ℕ) (hd : 0 < d) (hm : 0 < m) :
    {K : Subfields | finrank ℚ K.1 = d ∧
      (∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m) ∧
      IsPGroup 2 Gal((normalClosure ℚ K.1 Ω)/ℚ)}.ncard ≤
        d.factorial ^ (1 + m.primeFactors.card) := by
  classical
  let S := {K : Subfields | finrank ℚ K.1 = d ∧
    (∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m) ∧
    IsPGroup 2 Gal((normalClosure ℚ K.1 Ω)/ℚ)}
  have hf : S.Finite := (finite_of_ramification_support d m hm).subset
    fun _ h ↦ ⟨h.1, h.2.1⟩
  obtain ⟨E, hE, hsub, hram, htwo⟩ := exists_common_normal_closure hf.toFinset
  have he : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr E.1 → p ∣ m := by
    intro p hp h
    obtain ⟨K, hK, hk⟩ := hram p hp h
    exact (hf.mem_toFinset.mp hK).2.1 p hp hk
  have hg := htwo fun K hK ↦ (hf.mem_toFinset.mp hK).2.2
  have hq := ncard_quadratic_le_of_support E m hm he
  rw [ncard_subfields_eq_index] at hq
  have hin : S ⊆ {K : Subfields | K.1 ≤ E.1 ∧ finrank ℚ K.1 = d} :=
    fun K hK ↦ ⟨hsub K (hf.mem_toFinset.mpr hK), hK.1⟩
  refine (Set.ncard_le_ncard hin (finite_subfields_le E d)).trans ?_
  rw [ncard_subfields_eq_index]
  exact ArithmeticJets.TwoGroup.index_count_le hg (by omega) hq d hd

open ClassGroupsAndFields.AbcStatement
open ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants

/-- The extra factorial and all choices at small primes fit in the prescribed constant. -/
theorem factorial_small_prime_cost (d g : ℕ) (hd : 0 < d) :
    d.factorial * d.factorial ^ (d.factorial ^ (2 * (g + 1))) ≤
      fiveExponentialsConstant d g := by
  let b := d.factorial
  let t := g + 1
  let u := b * (2 * t + 1)
  let v := 2 ^ (7 * (d + 4) ^ 4) * t ^ 6
  have ht : 0 < t := Nat.succ_pos _
  have hb : 0 < b := Nat.factorial_pos d
  have hsize : b ≤ 2 ^ (d * d) := by
    rw [pow_mul]
    exact (Nat.factorial_le_pow d).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le d)
  have he : d * d + 2 < 7 * (d + 4) ^ 4 := by
    have hs : d ^ 2 ≤ d ^ 4 := Nat.pow_le_pow_right hd (by omega)
    rw [← sq]
    ring_nf
    omega
  have huv : u < v := by
    calc
      _ ≤ 2 ^ (d * d) * (4 * t) := Nat.mul_le_mul hsize (by omega)
      _ = 2 ^ (d * d + 2) * t := by rw [pow_add, mul_assoc]; rfl
      _ < 2 ^ (7 * (d + 4) ^ 4) * t :=
        Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by omega) he) ht
      _ ≤ v := Nat.mul_le_mul_left _ (by
        simpa only [pow_one] using Nat.pow_le_pow_right ht (by omega : 1 ≤ 6))
  have hcost : b ^ (b ^ (2 * t)) ≤ tower 2 u := by
    calc
      _ ≤ (2 ^ b) ^ (b ^ (2 * t)) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = 2 ^ (b ^ (2 * t + 1)) := by rw [← pow_mul, pow_succ' b]
      _ ≤ 2 ^ ((2 ^ b) ^ (2 * t + 1)) := Nat.pow_le_pow_right (by omega)
        (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
      _ = tower 2 u := by rw [← pow_mul]; rfl
  have hfirst : b ≤ b ^ (b ^ (2 * t)) := by
    simpa only [pow_one] using Nat.pow_le_pow_right hb (pow_pos hb (2 * t))
  have hstep (i : ℕ) : tower i v ≤ tower (i + 1) v := Nat.lt_two_pow_self.le
  exact (Nat.mul_le_mul (hfirst.trans hcost) hcost).trans
    ((tower_square_step 0 huv).trans ((hstep 2).trans ((hstep 3).trans (hstep 4))))

/-- One factorial per prime and one extra factorial satisfy the ramification estimate. -/
theorem factorial_pow_le_five (d g m : ℕ) (hd : 0 < d) (hm : 0 < m) :
    ((d.factorial ^ (1 + m.primeFactors.card) : ℕ) : ℝ) ≤
      fiveExponentialsConstant d g * (m : ℝ) ^ (1 / (g + 1 : ℝ)) := by
  have hp := prime_support_bound (d.factorial - 1) g hm
  rw [Nat.sub_add_cancel (Nat.factorial_pos d)] at hp
  rw [pow_add, pow_one, Nat.cast_mul]
  refine (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (d.factorial : ℝ))).trans ?_
  rw [← mul_assoc, ← Nat.cast_mul]
  refine mul_le_mul (Nat.cast_le.mpr (factorial_small_prime_cost d g hd)) ?_
    (by positivity) (by positivity)
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm : (1 : ℝ) ≤ m)
  exact one_div_le_one_div_of_le (by positivity) (by linarith [(Nat.cast_nonneg (α := ℝ) g)])

/-- The original constant and exponent suffice in every degree for the subfamily
with 2-power normal closure. -/
theorem unramified_two_group (d g m : ℕ) (hm : 0 < m) :
    AtMost {K : Subfields | finrank ℚ K.1 = d ∧
      (∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m) ∧
      IsPGroup 2 Gal((normalClosure ℚ K.1 Ω)/ℚ)}
      (fiveExponentialsConstant d g * (m : ℝ) ^ (1 / (g + 1 : ℝ))) := by
  refine ⟨(finite_of_ramification_support d m hm).subset fun K h ↦ ⟨h.1, h.2.1⟩, ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · obtain ⟨hf, hc⟩ := unramified_of_degree_le_two 0 g m (by omega) hm
    refine (Nat.cast_le.mpr (Set.ncard_le_ncard ?_ hf)).trans hc
    exact fun K h ↦ ⟨h.1, h.2.1⟩
  · exact (Nat.cast_le.mpr (two_group_field_count d m hd hm)).trans
      (factorial_pow_le_five d g m hd hm)

end ClassGroupsAndFields.CountingFields
