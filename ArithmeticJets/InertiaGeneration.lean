module

public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.RingTheory.Unramified.Dedekind
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.GroupTheory.Nilpotent

/-!
# Generation by finite-prime inertia over the rationals

A subgroup containing every inertia subgroup has fixed field unramified at
all finite primes. Minkowski forces this field to be the rationals. For a nilpotent
Galois group, one choice of a prime above each discriminant prime suffices.
-/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ClassGroupsAndFields.CountingFields

open NumberField IntermediateField Module

/-- If the inertia at a prime lies in the subgroup, its fixed field is unramified below it. -/
theorem ramificationIdx_eq_one_of_inertia_le (E : Type) [Field E] [NumberField E] [IsGalois ℚ E]
    (H : Subgroup Gal(E/ℚ)) [NumberField (fixedField H)] (p : Ideal ℤ) [p.IsMaximal]
    (Q : Ideal (𝓞 (fixedField H))) [Q.IsMaximal] [Q.LiesOver p]
    (P : Ideal (𝓞 E)) [P.IsMaximal] [P.LiesOver Q]
    (hi : P.inertia Gal(E/ℚ) ≤ H) : Q.ramificationIdx ℤ = 1 := by
  have : P.LiesOver p := Ideal.LiesOver.trans P Q p
  have := IsGaloisGroup.of_isFractionRing Gal(E/ℚ) ℤ (𝓞 E) ℚ E
  have : IsGaloisGroup H (fixedField H) E := IsGaloisGroup.subgroup Gal(E/ℚ) ℚ E H
  have := IsGaloisGroup.of_isFractionRing H (𝓞 (fixedField H)) (𝓞 E) (fixedField H) E
  have he : P.ramificationIdx ℤ = P.ramificationIdx (𝓞 (fixedField H)) := by
    rw [← Ideal.ramificationIdxIn_eq_ramificationIdx p P Gal(E/ℚ),
      ← Ideal.ramificationIdxIn_eq_ramificationIdx Q P H,
      ← Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(E/ℚ)) p P,
      ← Ideal.card_inertia_eq_ramificationIdxIn (G := H) Q P]
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe hi).symm.toEquiv
  apply Nat.eq_of_mul_eq_mul_right (P.ramificationIdx_pos (𝓞 (fixedField H)))
  rw [one_mul, ← Ideal.ramificationIdx_tower Q P, he]

/-- A normal subgroup containing inertia at one prime contains it at every conjugate prime. -/
theorem inertia_le_of_liesOver (E : Type) [Field E] [NumberField E] [IsGalois ℚ E]
    (H : Subgroup Gal(E/ℚ)) [H.Normal] (p : Ideal ℤ) [p.IsMaximal]
    (P Q : Ideal (𝓞 E)) [P.IsMaximal] [Q.IsMaximal] [P.LiesOver p] [Q.LiesOver p]
    (hi : P.inertia Gal(E/ℚ) ≤ H) : Q.inertia Gal(E/ℚ) ≤ H := by
  have := IsGaloisGroup.of_isFractionRing Gal(E/ℚ) ℤ (𝓞 E) ℚ E
  obtain ⟨σ, rfl⟩ := Ideal.exists_smul_eq_of_isGaloisGroup p P Q Gal(E/ℚ)
  rw [Ideal.inertia_smul]
  exact (Subgroup.map_mono hi).trans_eq (Subgroup.normal_iff_map_conj_eq.mp ‹H.Normal› σ)

/-- In a finite nilpotent group every proper subgroup lies in a proper normal subgroup. -/
theorem eq_top_of_normal_overgroups {G : Type*} [Group G] [Finite G] [Group.IsNilpotent G]
    (H : Subgroup G) (h : ∀ M : Subgroup G, M.Normal → H ≤ M → M = ⊤) : H = ⊤ := by
  by_contra hH
  obtain ⟨M, hM, hle⟩ := (eq_top_or_exists_le_coatom H).resolve_left hH
  have hn : M.Normal := Subgroup.NormalizerCondition.normal_of_coatom M
    Group.normalizerCondition_of_isNilpotent hM
  exact hM.1 (h M hn hle)


/-- The inertia groups above the discriminant primes generate the full Galois group. -/
theorem eq_top_of_inertia_le (E : Type) [Field E] [NumberField E] [IsGalois ℚ E]
    (H : Subgroup Gal(E/ℚ))
    (h : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr E →
      ∀ P : Ideal (𝓞 E), P.IsMaximal → P.LiesOver (Ideal.span {(p : ℤ)}) →
        P.inertia Gal(E/ℚ) ≤ H) : H = ⊤ := by
  let K := fixedField H
  let : NumberField K := NumberField.of_module_finite ℚ _
  have hk : K = ⊥ := by
    rw [← IntermediateField.finrank_eq_one_iff]
    refine le_antisymm ?_ Module.finrank_pos
    by_contra! hdeg
    have hl := abs_discr_gt_two (K := K) hdeg
    rw [← Int.natCast_natAbs] at hl
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (show (discr K).natAbs ≠ 1 by omega)
    have hd := Int.natCast_dvd.mpr hpd
    have hprime := Nat.prime_iff_prime_int.mp hp
    have : (Ideal.span {(p : ℤ)}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible hprime.irreducible
    refine (not_dvd_discr_iff_forall_liesOver K (𝓞 K) hprime).mpr ?_ hd
    intro Q hQ hQp
    obtain ⟨P, hP, hPQ⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 E) Q
    have hPp : P.LiesOver (Ideal.span {(p : ℤ)}) := Ideal.LiesOver.trans P Q _
    have hi := h p hp (hd.trans (discr_dvd_discr K E)) P hP hPp
    rw [← Ideal.ramificationIdx_eq_one_iff]
    exact ramificationIdx_eq_one_of_inertia_le E H (Ideal.span {(p : ℤ)}) Q P hi
  rw [← fixingSubgroup_fixedField H, show fixedField H = ⊥ from hk, fixingSubgroup_bot]

/-- One inertia group per ramified rational prime suffices for normal generation. -/
theorem eq_top_of_normal_of_inertia (E : Type) [Field E] [NumberField E] [IsGalois ℚ E]
    (H : Subgroup Gal(E/ℚ)) [H.Normal]
    (h : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr E →
      ∃ P : Ideal (𝓞 E), P.IsMaximal ∧ P.LiesOver (Ideal.span {(p : ℤ)}) ∧
        P.inertia Gal(E/ℚ) ≤ H) : H = ⊤ := by
  apply eq_top_of_inertia_le E H
  intro p hp hd Q hQ hQp
  obtain ⟨P, hP, hPp, hi⟩ := h p hp hd
  have : (Ideal.span {(p : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible
  exact inertia_le_of_liesOver E H (Ideal.span {(p : ℤ)}) P Q hi

/-- In a nilpotent Galois group a choice of one inertia group per prime generates. -/
theorem eq_top_of_nilpotent_of_inertia (E : Type) [Field E] [NumberField E] [IsGalois ℚ E]
    [Group.IsNilpotent Gal(E/ℚ)] (H : Subgroup Gal(E/ℚ))
    (h : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr E →
      ∃ P : Ideal (𝓞 E), P.IsMaximal ∧ P.LiesOver (Ideal.span {(p : ℤ)}) ∧
        P.inertia Gal(E/ℚ) ≤ H) : H = ⊤ := by
  apply eq_top_of_normal_overgroups H
  intro M hM hle
  apply eq_top_of_normal_of_inertia E M
  intro p hp hd
  obtain ⟨P, hP, hPp, hi⟩ := h p hp hd
  exact ⟨P, hP, hPp, hi.trans hle⟩

/-- Cyclic inertia in a nilpotent extension costs at most one generator per
ramified rational prime. The empty support case is included. -/
theorem exists_generators_of_cyclic_inertia (E : Type) [Field E] [NumberField E]
    [IsGalois ℚ E] [Group.IsNilpotent Gal(E/ℚ)]
    (h : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr E →
      ∃ P : Ideal (𝓞 E), P.IsMaximal ∧ P.LiesOver (Ideal.span {(p : ℤ)}) ∧
        IsCyclic (P.inertia Gal(E/ℚ))) :
    ∃ S : Finset Gal(E/ℚ), Subgroup.closure (S : Set Gal(E/ℚ)) = ⊤ ∧
      S.card ≤ (discr E).natAbs.primeFactors.card := by
  classical
  let T := (discr E).natAbs.primeFactors
  have choose_gen (p : T) : ∃ g : Gal(E/ℚ), ∃ P : Ideal (𝓞 E), P.IsMaximal ∧
      P.LiesOver (Ideal.span {((p : ℕ) : ℤ)}) ∧ P.inertia Gal(E/ℚ) ≤ Subgroup.zpowers g := by
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp p.property
    obtain ⟨P, hP, hPp, hc⟩ := h p hp (Int.natCast_dvd.mpr hd)
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := P.inertia Gal(E/ℚ))
    refine ⟨g.val, P, hP, hPp, ?_⟩
    intro x hx
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hg ⟨x, hx⟩)
    exact Subgroup.mem_zpowers_iff.mpr ⟨n, congrArg Subtype.val hn⟩
  choose gen hgen using choose_gen
  refine ⟨Finset.univ.image gen, ?_, Finset.card_image_le.trans ?_⟩
  · apply eq_top_of_nilpotent_of_inertia E
    intro p hp hd
    have hmem : p ∈ T := Nat.mem_primeFactors.mpr
      ⟨hp, Int.natCast_dvd.mp hd, Int.natAbs_ne_zero.mpr (discr_ne_zero E)⟩
    obtain ⟨P, hP, hPp, hi⟩ := hgen ⟨p, hmem⟩
    exact ⟨P, hP, hPp, hi.trans (Subgroup.zpowers_le.mpr
      (Subgroup.subset_closure (Finset.mem_image_of_mem gen (Finset.mem_univ _))))⟩
  · simp [T]

end ClassGroupsAndFields.CountingFields
