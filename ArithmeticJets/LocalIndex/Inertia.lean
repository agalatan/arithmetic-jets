module

public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Unramified.Dedekind

/-!
# Inertia on the embeddings of a number field

A prime dividing the discriminant gives a nontrivial permutation of the embeddings
that preserves their reductions modulo one common prime of the algebraic integers.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ClassGroupsAndFields.CountingFields

open NumberField IntermediateField
local notation "Ω" => AlgebraicClosure ℚ

/-- In a Galois number field a discriminant prime has nontrivial inertia. -/
theorem exists_inertia_of_dvd_discr (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    {p : ℕ} (hp : p.Prime) (hd : (p : ℤ) ∣ discr L) :
    ∃ P : Ideal (𝓞 L), P.IsMaximal ∧ P.LiesOver (Ideal.span {(p : ℤ)}) ∧
      ∃ τ : Gal(L/ℚ), τ ≠ 1 ∧ ∀ x : 𝓞 L, τ • x - x ∈ P := by
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have h := (not_dvd_discr_iff_forall_liesOver L (𝓞 L) hp').not.mp (not_not.mpr hd)
  push Not at h
  obtain ⟨P, hP, hPp, hu⟩ := h
  have := IsGaloisGroup.of_isFractionRing Gal(L/ℚ) ℤ (𝓞 L) ℚ L
  rw [← Ideal.ramificationIdx_eq_one_iff,
    ← Ideal.ramificationIdxIn_eq_ramificationIdx (P.under ℤ) P Gal(L/ℚ),
    ← Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(L/ℚ)) (P.under ℤ) P] at hu
  refine ⟨P, hP, hPp, ?_⟩
  by_contra! h
  apply hu
  refine Nat.card_eq_one_iff_exists.mpr ⟨1, fun τ ↦ Subtype.ext ?_⟩
  exact by_contra fun hn ↦ (h τ.1 hn).elim fun x hx ↦ hx (τ.2 x)

/-- A lift of a nonidentity automorphism of the normal closure moves an embedding. -/
theorem lift_moves_embedding (K : Type) [Field K] [NumberField K]
    (τ : Gal((normalClosure ℚ K Ω)/ℚ)) (ht : τ ≠ 1) :
    AlgEquiv.arrowCongr (AlgEquiv.refl : K ≃ₐ[ℚ] K) (τ.liftNormal Ω) ≠ 1 := by
  let L := normalClosure ℚ K Ω
  let σ := τ.liftNormal Ω
  intro he
  have hfix : L ≤ fixedField (Subgroup.zpowers σ) := by
    refine normalClosure_le_iff.mpr fun φ ↦ ?_
    rw [le_fixedField_iff_le_fixingSubgroup, Subgroup.zpowers_le,
      IntermediateField.mem_fixingSubgroup_iff]
    rintro _ ⟨x, rfl⟩
    exact DFunLike.congr_fun (Equiv.congr_fun he φ) x
  apply ht
  apply AlgEquiv.ext
  intro x
  apply (algebraMap L Ω).injective
  exact (τ.liftNormal_commutes Ω x).symm.trans <|
    (mem_fixedField_iff _ _).mp (hfix x.property) σ (Subgroup.mem_zpowers σ)

/-- All embeddings have the same reduction as their translates by one nontrivial
permutation coming from the absolute Galois group. -/
theorem exists_inertia_on_embeddings (K : Type) [Field K] [NumberField K]
    {p : ℕ} (hp : p.Prime) (hd : (p : ℤ) ∣ discr K) :
    ∃ Q : Ideal (𝓞 Ω), Q.IsMaximal ∧ Q.LiesOver (Ideal.span {(p : ℤ)}) ∧
      ∃ σ : Gal(Ω/ℚ), AlgEquiv.arrowCongr (AlgEquiv.refl : K ≃ₐ[ℚ] K) σ ≠ 1 ∧
        ∀ (φ : K →ₐ[ℚ] Ω) (x : 𝓞 K), RingOfIntegers.mapRingHom (σ.toAlgHom.comp φ).toRingHom x -
          RingOfIntegers.mapRingHom φ.toRingHom x ∈ Q := by
  let ι : K →ₐ[ℚ] Ω := IsAlgClosed.lift
  let : Algebra K Ω := ι.toRingHom.toAlgebra
  have : IsScalarTower ℚ K Ω := IsScalarTower.of_algHom ι
  let L := normalClosure ℚ K Ω
  let : NumberField L := NumberField.of_module_finite ℚ L
  obtain ⟨P, hP, hPp, τ, ht, hτ⟩ :=
    exists_inertia_of_dvd_discr L hp (hd.trans (discr_dvd_discr K L))
  obtain ⟨Q, hQ, hQP⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 Ω) P
  refine ⟨Q, hQ, Ideal.LiesOver.trans Q P _, τ.liftNormal Ω, lift_moves_embedding K τ ht, ?_⟩
  intro φ x
  obtain ⟨ψ, rfl⟩ := (normalClosure.algHomEquiv ℚ K Ω).surjective φ
  let a := RingOfIntegers.mapRingHom ψ.toRingHom x
  have hm := (Ideal.mem_of_liesOver Q P _).mp (hτ a)
  rw [map_sub] at hm
  have he : RingOfIntegers.mapRingHom
      ((τ.liftNormal Ω).toAlgHom.comp ((normalClosure.algHomEquiv ℚ K Ω) ψ)).toRingHom x =
      algebraMap (𝓞 L) (𝓞 Ω) (τ • a) := by
    apply RingOfIntegers.ext
    exact τ.liftNormal_commutes Ω (ψ x)
  rw [he]
  exact hm

end ClassGroupsAndFields.CountingFields
