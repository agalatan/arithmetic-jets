module

public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem

/-!
# Cube classes over one ideal remainder
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ClassGroupsAndFields.CubicKummer

open NumberField NumberField.InfinitePlace
open scoped nonZeroDivisors

/-- If all labels have the same cube and the elements over each label differ by a unit
action, the number of elements is bounded by the kernel size times the number of units. -/
theorem card_le_cube_fibers {ι G H U : Type} [CommGroup G] [Finite G] [Group H] [Finite U]
    (f : ι → G) (a : ι → H) (u : U → H) (ha : Function.Injective a)
    (hf : ∀ i j : ι, f i ^ 3 = f j ^ 3)
    (hu : ∀ i j : ι, f i = f j → ∃ t, a i = u t * a j) :
    Finite ι ∧ Nat.card ι ≤ Nat.card {c : G // c ^ 3 = 1} * Nat.card U := by
  classical
  rcases isEmpty_or_nonempty ι with h | hι
  · exact ⟨inferInstance, by simp⟩
  let i₀ := Classical.choice hι
  choose b hb using (fun x : Set.range f ↦ x.property)
  let r (i : ι) : Set.range f := ⟨f i, i, rfl⟩
  choose t ht using (fun i ↦ hu i (b (r i)) (hb (r i)).symm)
  let key (i : ι) : {c : G // c ^ 3 = 1} × U :=
    (⟨f i / f i₀, by rw [div_pow, hf i i₀, div_self']⟩, t i)
  have hi : Function.Injective key := by
    intro i j h
    have hd : f i / f i₀ = f j / f i₀ := congrArg (fun x ↦ x.1.val) h
    have he : f i = f j := by simpa only [div_mul_cancel] using congrArg (· * f i₀) hd
    have he' : r i = r j := Subtype.ext he
    have ht' : t i = t j := congrArg Prod.snd h
    exact ha (by rw [ht i, ht j, he', ht'])
  rw [← Nat.card_prod]
  exact ⟨Finite.of_injective key hi, Nat.card_le_card_of_injective key hi⟩

/-- The ideal class of a cube factor is a cube root of the inverse remainder class. -/
theorem cube_factor_class {K : Type} [Field K] [NumberField K]
    (J D : (Ideal (𝓞 K))⁰) (a : 𝓞 K)
    (h : Ideal.span {a} = (J : Ideal (𝓞 K)) ^ 3 * D) :
    ClassGroup.mk0 J ^ 3 = (ClassGroup.mk0 D)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← map_pow, ← map_mul]
  exact (ClassGroup.mk0_eq_one_iff (mul_mem (pow_mem J.property 3) D.property)).mpr
    ⟨⟨a, h.symm⟩⟩

/-- Inclusion of integral units into the field induces a homomorphism on cube classes. -/
noncomputable def unitCubeMap (K : Type) [Field K] [NumberField K] :
    ((𝓞 K)ˣ ⧸ (powMonoidHom 3 : (𝓞 K)ˣ →* (𝓞 K)ˣ).range) →*
      (Kˣ ⧸ (powMonoidHom 3 : Kˣ →* Kˣ).range) := by
  let f : (𝓞 K)ˣ →* Kˣ := Units.map (algebraMap (𝓞 K) K)
  refine QuotientGroup.map _ _ f ?_
  rintro _ ⟨u, rfl⟩
  exact ⟨f u, (map_pow f u 3).symm⟩

/-- The induced homomorphism sends an integral unit to its cube class in the field. -/
@[simp] theorem unitCubeMap_mk (K : Type) [Field K] [NumberField K] (u : (𝓞 K)ˣ) :
    unitCubeMap K (QuotientGroup.mk u) = QuotientGroup.mk (Units.map (algebraMap (𝓞 K) K) u) :=
  rfl

/-- With the same residual ideal and the same ideal class, generators of the
two products differ by an integral unit modulo field cubes. -/
theorem cube_classes_eq_up_to_unit {K : Type} [Field K] [NumberField K]
    (D : Ideal (𝓞 K)) (I J : (Ideal (𝓞 K))⁰) (h : ClassGroup.mk0 I = ClassGroup.mk0 J)
    (a b : 𝓞 K) (ha : a ≠ 0) (hb : b ≠ 0)
    (hi : Ideal.span {a} = (I : Ideal (𝓞 K)) ^ 3 * D)
    (hj : Ideal.span {b} = (J : Ideal (𝓞 K)) ^ 3 * D) :
    ∃ u : (𝓞 K)ˣ,
      (QuotientGroup.mk (Units.mk0 (a : K) (RingOfIntegers.coe_ne_zero_iff.mpr ha)) :
        Kˣ ⧸ (powMonoidHom 3 : Kˣ →* Kˣ).range) =
      QuotientGroup.mk (Units.map (algebraMap (𝓞 K) K) u) *
        QuotientGroup.mk (Units.mk0 (b : K) (RingOfIntegers.coe_ne_zero_iff.mpr hb)) := by
  obtain ⟨x, y, hx, hy, hxy⟩ := ClassGroup.mk0_eq_mk0_iff.mp h
  have he : Ideal.span {x ^ 3 * a} = Ideal.span {y ^ 3 * b} := by
    rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_mul_span_singleton,
      ← Ideal.span_singleton_pow, ← Ideal.span_singleton_pow, hi, hj, ← mul_assoc, ← mul_assoc,
      ← mul_pow, ← mul_pow, hxy]
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp he.symm
  refine ⟨u, ?_⟩
  let v (z : 𝓞 K) (hz : z ≠ 0) := Units.mk0 (z : K) (RingOfIntegers.coe_ne_zero_iff.mpr hz)
  let U : Kˣ := Units.map (algebraMap (𝓞 K) K) u
  have hv : v x hx ^ 3 * v a ha = v y hy ^ 3 * v b hb * U := by
    apply Units.ext
    have hu' := congrArg (algebraMap (𝓞 K) K) hu.symm
    rw [map_mul, map_pow, map_mul, map_mul, map_pow] at hu'
    exact hu'
  change (QuotientGroup.mk (v a ha) : Kˣ ⧸ (powMonoidHom 3 : Kˣ →* Kˣ).range) =
    QuotientGroup.mk (U * v b hb)
  refine QuotientGroup.eq_iff_div_mem.mpr ⟨v y hy / v x hx, ?_⟩
  change (v y hy / v x hx) ^ 3 = v a ha / (U * v b hb)
  rw [div_pow, div_eq_div_iff_mul_eq_mul, mul_comm (v a ha), hv]
  ac_rfl

/-- Each fundamental unit and one torsion generator contribute at most three classes. -/
theorem unit_cube_card (K : Type) [Field K] [NumberField K] :
    Finite ((𝓞 K)ˣ ⧸ (powMonoidHom 3 : (𝓞 K)ˣ →* (𝓞 K)ˣ).range) ∧
      Nat.card ((𝓞 K)ˣ ⧸ (powMonoidHom 3 : (𝓞 K)ˣ →* (𝓞 K)ˣ).range) ≤
        3 ^ Module.finrank ℚ K := by
  let H := (powMonoidHom 3 : (𝓞 K)ˣ →* (𝓞 K)ˣ).range
  let f := QuotientGroup.mk' H
  have hp (u : (𝓞 K)ˣ) : f u ^ 3 = 1 := by
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr ⟨u, rfl⟩
  let rem (n : ℤ) : Fin 3 := ⟨(n % 3).toNat, by omega⟩
  have he (u : (𝓞 K)ˣ) (n : ℤ) : f u ^ (rem n).val = f (u ^ n) := by
    rw [map_zpow, zpow_eq_zpow_emod' n (hp u), ← zpow_natCast]
    congr 1
    simp [rem, Int.toNat_of_nonneg (Int.emod_nonneg n (by omega : (3 : ℤ) ≠ 0))]
  obtain ⟨ζ, hζ⟩ := IsCyclic.exists_generator (α := Units.torsion K)
  let t (a : Fin 3 × (Fin (Units.rank K) → Fin 3)) :=
    f ζ.val ^ a.1.val * ∏ i, f (Units.fundSystem K i) ^ (a.2 i).val
  have ht : Function.Surjective t := by
    intro x
    obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective H x
    obtain ⟨⟨z, b⟩, hu, _⟩ := Units.exist_unique_eq_mul_prod K u
    obtain ⟨n, rfl⟩ := hζ z
    refine ⟨⟨rem n, fun i ↦ rem (b i)⟩, ?_⟩
    change _ = f u
    rw [hu, map_mul, map_prod]
    simp only [t, he, Subgroup.coe_zpow]
  refine ⟨Finite.of_surjective t ht, (Nat.card_le_card_of_surjective t ht).trans ?_⟩
  rw [Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_fin, ← pow_succ']
  apply Nat.pow_le_pow_right (by omega)
  rw [Units.rank, card_eq_nrRealPlaces_add_nrComplexPlaces]
  have := card_add_two_mul_card_eq_rank K
  have : 0 < Module.finrank ℚ K := Module.finrank_pos
  omega

set_option maxHeartbeats 650000 in
/-- For a fixed remainder, the class group contributes its three-torsion and units
contribute at most three to the absolute degree. -/
theorem card_fixed_remainder (K : Type) [Field K] [NumberField K]
    (D : (Ideal (𝓞 K))⁰) (T : Set (Kˣ ⧸ (powMonoidHom 3 : Kˣ →* Kˣ).range))
    (hT : ∀ q : T, ∃ (a : 𝓞 K) (ha : a ≠ 0) (J : (Ideal (𝓞 K))⁰),
      q.val = QuotientGroup.mk (Units.mk0 (a : K) (RingOfIntegers.coe_ne_zero_iff.mpr ha)) ∧
        Ideal.span {a} = (J : Ideal (𝓞 K)) ^ 3 * D) :
    T.Finite ∧
      T.ncard ≤ Nat.card {c : ClassGroup (𝓞 K) // c ^ 3 = 1} * 3 ^ Module.finrank ℚ K := by
  classical
  choose a ha J hq hJ using hT
  obtain ⟨hu, hn⟩ := unit_cube_card K
  have hf (i j : T) : ClassGroup.mk0 (J i) ^ 3 = ClassGroup.mk0 (J j) ^ 3 := by
    exact (cube_factor_class (J i) D (a i) (hJ i)).trans
      (cube_factor_class (J j) D (a j) (hJ j)).symm
  have hv (i j : T) (he : ClassGroup.mk0 (J i) = ClassGroup.mk0 (J j)) :
      ∃ t, i.val = unitCubeMap K t * j.val := by
    obtain ⟨u, h⟩ := cube_classes_eq_up_to_unit (K := K) D.val (J i) (J j) he
      (a i) (a j) (ha i) (ha j) (hJ i) (hJ j)
    refine ⟨QuotientGroup.mk u, ?_⟩
    exact ((hq i).trans h).trans (congrArg (unitCubeMap K (QuotientGroup.mk u) * ·) (hq j).symm)
  obtain ⟨hfin, hcard⟩ := card_le_cube_fibers (fun i ↦ ClassGroup.mk0 (J i))
    (fun i : T ↦ i.val) (unitCubeMap K) Subtype.val_injective hf hv
  rw [← Nat.card_coe_set_eq]
  exact ⟨Set.finite_coe_iff.mp hfin, hcard.trans (Nat.mul_le_mul_left _ hn)⟩

end ClassGroupsAndFields.CubicKummer
