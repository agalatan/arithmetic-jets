module

public import ArithmeticJets.FieldCounts
public import ArithmeticJets.KummerRamification
public import Mathlib.FieldTheory.Galois.GaloisClosure
public import Mathlib.GroupTheory.PGroup

/-!
# Discriminant primes in common Galois overfields

An inertia element at a prime outside the original discriminants fixes every generating
embedding. It is therefore trivial in the normal closure and in a Galois compositum.
Restriction to the two factors preserves the 2-group condition under composita.
-/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ClassGroupsAndFields.CountingFields

open IntermediateField NumberField
local notation "Ω" => AlgebraicClosure ℚ

local instance normalClosureNumberField (K : Type) [Field K] [NumberField K] :
    NumberField (normalClosure ℚ K Ω) :=
  NumberField.of_module_finite ℚ _

/-- Passing to the normal closure introduces no new discriminant primes. -/
theorem prime_dvd_discr_normalClosure (K : Type) [Field K] [NumberField K]
    {p : ℕ} (hp : p.Prime) (hd : (p : ℤ) ∣ discr (normalClosure ℚ K Ω)) :
    (p : ℤ) ∣ discr K := by
  by_contra hn
  let L := normalClosure ℚ K Ω
  obtain ⟨P, hP, hPp, τ, ht, hτ⟩ := exists_inertia_of_dvd_discr L hp hd
  apply lift_moves_embedding K τ ht
  apply Equiv.ext
  intro φ
  obtain ⟨ψ, rfl⟩ := (normalClosure.algHomEquiv ℚ K Ω).surjective φ
  have he : τ.toAlgHom.comp ψ = ψ :=
    embeddings_eq_of_not_dvd_discr hp hn P _ _ fun x ↦
      hτ (RingOfIntegers.mapRingHom ψ.toRingHom x)
  apply AlgHom.ext
  intro x
  exact (τ.liftNormal_commutes Ω (ψ x)).trans
    (congrArg (algebraMap L Ω) (DFunLike.congr_fun he x))

/-- A prime ramifying in a Galois compositum ramifies in one of the two subfields. -/
theorem prime_dvd_discr_sup (K L : IntermediateField ℚ Ω) [NumberField K] [NumberField L]
    [NumberField (K ⊔ L : IntermediateField ℚ Ω)]
    [IsGalois ℚ (K ⊔ L : IntermediateField ℚ Ω)] {p : ℕ} (hp : p.Prime)
    (hd : (p : ℤ) ∣ discr (K ⊔ L : IntermediateField ℚ Ω)) :
    (p : ℤ) ∣ discr K ∨ (p : ℤ) ∣ discr L := by
  by_contra h
  obtain ⟨hk, hl⟩ := not_or.mp h
  let M := K ⊔ L
  obtain ⟨P, hP, hPp, τ, ht, hτ⟩ := exists_inertia_of_dvd_discr M hp hd
  let σ := τ.liftNormal Ω
  have fix (F : IntermediateField ℚ Ω) [NumberField F] (hF : F ≤ M)
      (hu : ¬ (p : ℤ) ∣ discr F) : F ≤ fixedField (Subgroup.zpowers σ) := by
    let i := IntermediateField.inclusion hF
    have he : τ.toAlgHom.comp i = i := by
      apply embeddings_eq_of_not_dvd_discr hp hu P
      intro x
      exact hτ (RingOfIntegers.mapRingHom i.toRingHom x)
    rw [le_fixedField_iff_le_fixingSubgroup, Subgroup.zpowers_le,
      IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    let y : F := ⟨x, hx⟩
    have he' : τ (i y) = i y := DFunLike.congr_fun he y
    exact (τ.liftNormal_commutes Ω (i y)).trans (congrArg (algebraMap M Ω) he')
  have hf : M ≤ fixedField (Subgroup.zpowers σ) :=
    sup_le (fix K le_sup_left hk) (fix L le_sup_right hl)
  apply ht
  apply AlgEquiv.ext
  intro x
  apply (algebraMap M Ω).injective
  exact (τ.liftNormal_commutes Ω x).symm.trans <|
    (mem_fixedField_iff _ _).mp (hf x.property) σ (Subgroup.mem_zpowers σ)

/-- The compositum of two Galois extensions with 2-group Galois groups again
has a 2-group as its Galois group. -/
theorem isPGroup_sup (K L : IntermediateField ℚ Ω) [IsGalois ℚ K] [IsGalois ℚ L]
    (hK : IsPGroup 2 Gal(K/ℚ)) (hL : IsPGroup 2 Gal(L/ℚ)) :
    IsPGroup 2 Gal((K ⊔ L : IntermediateField ℚ Ω)/ℚ) := by
  have hp : IsPGroup 2 (Gal(K/ℚ) × Gal(L/ℚ)) := by
    rintro ⟨σ, τ⟩
    obtain ⟨m, hm⟩ := hK σ
    obtain ⟨n, hn⟩ := hL τ
    refine ⟨m + n, Prod.ext ?_ ?_⟩
    · change σ ^ (2 ^ (m + n)) = 1
      rw [pow_add, pow_mul, hm, one_pow]
    · change τ ^ (2 ^ (m + n)) = 1
      rw [Nat.add_comm m n, pow_add, pow_mul, hn, one_pow]
  exact hp.of_injective (restrictNormalHomSupProd K L) (restrictNormalHomSupProd_injective K L)

/-- A common finite Galois overfield introduces no new discriminant primes.
When all the individual normal closures have 2-group Galois groups, so does this field. -/
theorem exists_common_normal_closure (S : Finset Subfields) :
    ∃ E : Subfields, IsGalois ℚ E.1 ∧ (∀ K ∈ S, K.1 ≤ E.1) ∧
      (∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr E.1 → ∃ K ∈ S, (p : ℤ) ∣ discr K.1) ∧
      ((∀ K ∈ S, IsPGroup 2 Gal((normalClosure ℚ K.1 Ω)/ℚ)) → IsPGroup 2 Gal(E.1/ℚ)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    let E : Subfields := ⟨⊥, inferInstance⟩
    have hg : IsGalois ℚ E.1 := inferInstanceAs (IsGalois ℚ (⊥ : IntermediateField ℚ Ω))
    have hn : NumberField E.1 := NumberField.of_module_finite ℚ _
    refine ⟨E, hg, by simp, ?_, ?_⟩
    · intro p hp hd
      rw [discr_eq_discr_of_algEquiv E.1 (botEquiv ℚ Ω), Rat.numberField_discr,
        Int.natCast_dvd] at hd
      exact (hp.not_dvd_one hd).elim
    · intro _
      apply IsPGroup.iff_card.mpr
      refine ⟨0, ?_⟩
      rw [IsGalois.card_aut_eq_finrank, pow_zero]
      exact IntermediateField.finrank_bot
  | @insert K S _ ih =>
    obtain ⟨E, hE, hsub, hram, htwo⟩ := ih
    let L := normalClosure ℚ K.1 Ω
    let M : Subfields := ⟨L ⊔ E.1, inferInstance⟩
    have hg : IsGalois ℚ (L ⊔ E.1 : IntermediateField ℚ Ω) := inferInstance
    have hn : NumberField (L ⊔ E.1 : IntermediateField ℚ Ω) :=
      NumberField.of_module_finite ℚ _
    refine ⟨M, hg, ?_, ?_, ?_⟩
    · intro F hF
      rcases Finset.mem_insert.mp hF with rfl | h
      · exact F.1.le_normalClosure.trans le_sup_left
      · exact (hsub F h).trans le_sup_right
    · intro p hp hd
      rcases prime_dvd_discr_sup L E.1 hp hd with h | h
      · exact ⟨K, Finset.mem_insert_self _ _, prime_dvd_discr_normalClosure K.1 hp h⟩
      · obtain ⟨F, hF, hf⟩ := hram p hp h
        exact ⟨F, Finset.mem_insert_of_mem hF, hf⟩
    · intro h
      exact isPGroup_sup L E.1 (h K (Finset.mem_insert_self _ _))
        (htwo fun F hF ↦ h F (Finset.mem_insert_of_mem hF))

end ClassGroupsAndFields.CountingFields
