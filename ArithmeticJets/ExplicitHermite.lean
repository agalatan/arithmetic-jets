module

public import ArithmeticJets.FieldCounts
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic

/-!
# An explicit Hermite bound for subfields of fixed degree

We follow Mathlib's proof of Hermite's theorem, retaining the actual degree of the field
in the volume bound. One extra unit in the radius covers the complex-place estimate.
We then count the integer coefficient vectors of the possible minimal polynomials.
Each polynomial contributes at most its degree in roots, including all conjugates.

The volume comparison and primitive-element argument adapt Mathlib's
`NumberTheory/NumberField/Discriminant/Basic.lean` by Xavier Roblot (Apache 2.0).
-/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ClassGroupsAndFields.CountingFields

open Polynomial Module NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped IntermediateField NNReal ENNReal

/-- A bound for the Minkowski threshold using the actual degree of the field. -/
theorem minkowski_le_degree_bound (K : Type) [Field K] [NumberField K]
    {N : ℕ} (hK : |discr K| ≤ (N : ℤ)) :
    minkowskiBound K ↑1 ≤ ↑((N : ℝ≥0) * 2 ^ finrank ℚ K) := by
  have hs : NNReal.sqrt ‖discr K‖₊ ≤ (N : ℝ≥0) := by
    rw [NNReal.sqrt_le_iff_le_sq]
    have hn : ‖discr K‖₊ ≤ (N : ℝ≥0) := by
      rwa [← NNReal.coe_le_coe, coe_nnNorm, Int.norm_eq_abs, ← Int.cast_abs,
        NNReal.coe_natCast, ← Int.cast_natCast, Int.cast_le]
    exact hn.trans (by exact_mod_cast (show N ≤ N ^ 2 by nlinarith))
  rw [minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis, Units.val_one,
    FractionalIdeal.absNorm_one, Rat.cast_one, ENNReal.ofReal_one, one_mul, mixedEmbedding.finrank,
    volume_fundamentalDomain_latticeBasis, ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_ofNat]
  apply mul_le_mul_left
  exact (mul_le_of_le_one_left (by positivity)
    (pow_le_one₀ (by positivity) (by simp))).trans (ENNReal.coe_le_coe.mpr hs)

/-- Every field of absolute discriminant at most `N` admits a small integral generator. -/
theorem exists_small_primitive (K : Type) [Field K] [NumberField K]
    {N : ℕ} (hK : |discr K| ≤ (N : ℤ)) :
    ∃ x : 𝓞 K, ℚ⟮(x : K)⟯ = ⊤ ∧
      ∀ w : InfinitePlace K, w (x : K) ≤ ((N * 2 ^ finrank ℚ K + 2 : ℕ) : ℝ) := by
  let B : ℝ≥0 := (N : ℝ≥0) * 2 ^ finrank ℚ K + 1
  have hB : minkowskiBound K ↑1 < (B : ℝ≥0∞) := by
    refine (minkowski_le_degree_bound K hK).trans_lt (ENNReal.coe_lt_coe.mpr ?_)
    exact lt_add_of_pos_right _ zero_lt_one
  have hbound : ((N * 2 ^ finrank ℚ K + 2 : ℕ) : ℝ) = (B : ℝ) + 1 := by
    simp [B, add_assoc, one_add_one_eq_two]
  obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace K))
  by_cases hw₀ : IsReal w₀
  · have h : minkowskiBound K ↑1 < convexBodyLTFactor K * B := by
      exact hB.trans_le (le_mul_of_one_le_left (by positivity)
        (by exact_mod_cast one_le_convexBodyLTFactor K))
    obtain ⟨x, hx, hw⟩ := exists_primitive_element_lt_of_isReal K hw₀ h
    refine ⟨x, hx, fun w ↦ (hw w).le.trans ?_⟩
    rw [hbound, NNReal.coe_max, NNReal.coe_one]
    exact max_le (by linarith) (by linarith [B.coe_nonneg])
  · have h : minkowskiBound K ↑1 < convexBodyLT'Factor K * B := by
      exact hB.trans_le (le_mul_of_one_le_left (by positivity)
        (by exact_mod_cast one_le_convexBodyLT'Factor K))
    obtain ⟨x, hx, hw⟩ := exists_primitive_element_lt_of_isComplex K
      (not_isReal_iff_isComplex.mp hw₀) h
    refine ⟨x, hx, fun w ↦ (hw w).le.trans ?_⟩
    rw [hbound, Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith [B.coe_nonneg]⟩

/-- At most `(2 C + 1)^(d + 1)` coefficient tuples occur. Each equation gives at most
`d` distinct roots, and each root generates just one subfield. -/
theorem ncard_of_bounded_generators (S : Set Subfields) (d C : ℕ)
    (h : ∀ K ∈ S, ∃ f : ℤ[X], f ≠ 0 ∧ f.natDegree ≤ d ∧
      (∀ i, |f.coeff i| ≤ (C : ℤ)) ∧
      ∃ x ∈ f.rootSet (AlgebraicClosure ℚ), K.1 = ℚ⟮x⟯) :
    S.Finite ∧ S.ncard ≤ (2 * C + 1) ^ (d + 1) * d := by
  classical
  let P := {f : ℤ[X] // f.natDegree ≤ d ∧ ∀ i, |f.coeff i| ≤ (C : ℤ)}
  let J := Finset.Icc (-(C : ℤ)) (C : ℤ)
  let code : P → Fin (d + 1) → J := fun f i ↦
    ⟨f.val.coeff i, Finset.mem_Icc.mpr (abs_le.mp (f.property.2 i))⟩
  have hinj : Function.Injective code := by
    intro f g he
    apply Subtype.ext
    apply (ext_iff_natDegree_le f.property.1 g.property.1).mpr
    intro i hi
    exact congrArg Subtype.val (congrFun he ⟨i, Nat.lt_succ_of_le hi⟩)
  let : Fintype P := Fintype.ofInjective code hinj
  have hcard : Fintype.card P ≤ (2 * C + 1) ^ (d + 1) := by
    have hJ : J.card = 2 * C + 1 := by rw [Int.card_Icc]; omega
    simpa [hJ] using Fintype.card_le_of_injective code hinj
  let roots (f : P) := f.val.rootSet (AlgebraicClosure ℚ)
  let T := ⋃ f : P, roots f
  have ht : T.Finite := Set.finite_iUnion fun f ↦ f.val.rootSet_finite _
  let fieldOf (x : AlgebraicClosure ℚ) := ℚ⟮x⟯
  have hmap : Set.MapsTo Subtype.val S (fieldOf '' T) := by
    intro K hK
    obtain ⟨f, _, hd, hc, x, hx, he⟩ := h K hK
    exact ⟨x, Set.mem_iUnion.mpr ⟨⟨f, hd, hc⟩, hx⟩, he.symm⟩
  have hf := ht.image fieldOf
  refine ⟨hf.of_injOn hmap Subtype.val_injective.injOn, ?_⟩
  calc
    S.ncard ≤ (fieldOf '' T).ncard :=
      Set.ncard_le_ncard_of_injOn Subtype.val (fun _ hx ↦ hmap hx) Subtype.val_injective.injOn hf
    _ ≤ T.ncard := Set.ncard_image_le ht
    _ ≤ ∑ f : P, (roots f).ncard := Set.ncard_iUnion_le_of_fintype roots
    _ ≤ ∑ _f : P, d := Finset.sum_le_sum fun f _ ↦
      (f.val.ncard_rootSet_le _).trans f.property.1
    _ ≤ _ := by simpa using Nat.mul_le_mul_right d hcard

/-- An integral primitive element with bounded conjugates gives a bounded polynomial
and a root that generates the given subfield in the fixed algebraic closure. -/
theorem bounded_generator_of_primitive (K : Subfields) {d B : ℕ} (hd : finrank ℚ K.1 = d)
    (hB : 1 ≤ B) (x : 𝓞 K.1) (hx : ℚ⟮(x : K.1)⟯ = ⊤)
    (hw : ∀ w : InfinitePlace K.1, w (x : K.1) ≤ (B : ℝ)) :
    ∃ f : ℤ[X], f ≠ 0 ∧ f.natDegree ≤ d ∧
      (∀ i, |f.coeff i| ≤ ((B ^ d * 2 ^ d : ℕ) : ℤ)) ∧
      ∃ y ∈ f.rootSet (AlgebraicClosure ℚ), K.1 = ℚ⟮y⟯ := by
  have hi : IsIntegral ℤ (x : K.1) := x.isIntegral_coe
  refine ⟨minpoly ℤ (x : K.1), minpoly.ne_zero hi, ?_, ?_, (x : K.1).val, ?_, ?_⟩
  · rw [Field.primitive_element_iff_minpoly_natDegree_eq,
      minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hi,
      (minpoly.monic hi).natDegree_map] at hx
    exact (hx.trans hd).le
  · intro i
    rw [← @Int.cast_le ℝ]
    refine (Eq.trans_le ?_ <| Embeddings.coeff_bdd_of_norm_le
      ((InfinitePlace.le_iff_le (x : K.1) _).mp hw) i).trans ?_
    · rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hi, coeff_map, eq_intCast,
        Int.norm_cast_rat, Int.norm_eq_abs, Int.cast_abs]
    · rw [hd, max_eq_left (Nat.one_le_cast.mpr hB), Int.cast_natCast, Nat.cast_mul,
        Nat.cast_pow]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.choose_le_two_pow _ _))
        (by positivity)
  · exact mem_rootSet.mpr ⟨minpoly.ne_zero hi,
      (aeval_algebraMap_eq_zero_iff (AlgebraicClosure ℚ) (x : K.1) _).mpr
        (minpoly.aeval ℤ (x : K.1))⟩
  · rw [← (IntermediateField.lift_injective _).eq_iff, eq_comm] at hx
    convert hx
    · simp only [IntermediateField.lift_top]
    · simp only [IntermediateField.lift_adjoin, Set.image_singleton]

/-- An explicit polynomial bound in the discriminant cutoff for each fixed degree.
The count includes all conjugate subfields in the chosen algebraic closure. -/
theorem ncard_discr_le (d N : ℕ) :
    let S := {K : Subfields | finrank ℚ K.1 = d ∧ |discr K.1| ≤ (N : ℤ)}
    let C := (N * 2 ^ d + 2) ^ d * 2 ^ d
    S.Finite ∧ S.ncard ≤ (2 * C + 1) ^ (d + 1) * d := by
  apply ncard_of_bounded_generators
  rintro K ⟨hd, hK⟩
  obtain ⟨x, hx, hw⟩ := exists_small_primitive K.1 hK
  rw [hd] at hw
  exact bounded_generator_of_primitive K hd (by omega) x hx hw

end ClassGroupsAndFields.CountingFields

namespace ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants

open ClassGroupsAndFields.AbcStatement

/-- The coefficient count for every modulus up to the fourth tower fits in the fifth
tower at the very same input. -/
theorem hermite_cost (d b m : ℕ) (hb : (d + 4) ^ 4 ≤ b) (hm : m ≤ tower 4 b) :
    let N := m ^ (2 * d ^ 2)
    let C := (N * 2 ^ d + 2) ^ d * 2 ^ d
    (2 * C + 1) ^ (d + 1) * d ≤ tower 5 b := by
  let a := (d + 4) ^ 4
  let z := 2 ^ b
  let y := 2 ^ z
  let x := 2 ^ y
  have dbl (n : ℕ) : 2 * 2 ^ n ≤ 2 ^ (2 ^ n) := by
    rw [mul_comm, ← pow_succ]
    exact Nat.pow_le_pow_right (by omega) Nat.lt_two_pow_self
  have hz : a ≤ z := hb.trans Nat.lt_two_pow_self.le
  have hx : 2 * a ≤ x :=
    (Nat.mul_le_mul_left 2 hz).trans <| (dbl b).trans Nat.lt_two_pow_self.le
  have hs : x * x ≤ 2 ^ x := by
    change 2 ^ y * 2 ^ y ≤ 2 ^ x
    rw [← pow_add, ← two_mul]
    exact Nat.pow_le_pow_right (by omega) (dbl z)
  have pad {w i : ℕ} (hw : w ≤ 2 ^ i) : w + 2 ≤ 2 ^ (i + 2) ∧ 2 * w + 1 ≤ 2 ^ (i + 2) := by
    have hu : 0 < (2 : ℕ) ^ i := by positivity
    rw [pow_add]
    norm_num
    omega
  let e := x * (2 * d ^ 2) + d
  let f := (e + 2) * d + d
  have hN : m ^ (2 * d ^ 2) * 2 ^ d ≤ 2 ^ e := by
    unfold e
    rw [pow_add, pow_mul 2 x]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hm _)
  have hC : (m ^ (2 * d ^ 2) * 2 ^ d + 2) ^ d * 2 ^ d ≤ 2 ^ f := by
    unfold f
    rw [pow_add, pow_mul 2 (e + 2)]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (pad hN).1 _)
  have hpoly (t : ℕ) (ht : 0 < t) :
      (((t * (2 * d ^ 2) + d + 2) * d + d + 2) * (d + 1) + d) ≤ t * (2 * a) := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
    unfold a
    rw [Nat.succ_eq_add_one s]
    ring_nf
    omega
  have he : (f + 2) * (d + 1) + d ≤ 2 ^ x :=
    (hpoly x (by unfold x; positivity)).trans ((Nat.mul_le_mul_left x hx).trans hs)
  refine (Nat.mul_le_mul (Nat.pow_le_pow_left (pad hC).2 (d + 1)) Nat.lt_two_pow_self.le).trans ?_
  rw [← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right (by omega) he

open NumberField Module CountingFields

/-- All discriminants up to a power of the fourfold tower fit in the original count. -/
theorem ncard_discr_le_tower (d g m : ℕ)
    (hm : m ≤ tower 4 (2 ^ (7 * (d + 4) ^ 4) * (g + 1) ^ 6)) :
    let N := m ^ (2 * d ^ 2)
    let S := {K : Subfields | finrank ℚ K.1 = d ∧ |discr K.1| ≤ (N : ℤ)}
    S.Finite ∧ S.ncard ≤ fiveExponentialsConstant d g := by
  obtain ⟨hf, hc⟩ := ncard_discr_le d (m ^ (2 * d ^ 2))
  refine ⟨hf, hc.trans (hermite_cost d _ m ?_ hm)⟩
  exact (Nat.le_mul_of_pos_left _ (by omega : 0 < 7)).trans
    (Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ (by positivity)))

end ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants
