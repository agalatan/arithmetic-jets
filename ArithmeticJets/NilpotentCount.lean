module

public import ArithmeticJets.InertiaGeneration
public import ArithmeticJets.TameInertia
public import ArithmeticJets.TwoFieldCount
public import Mathlib.FieldTheory.Galois.GaloisClosure
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.GroupTheory.Nilpotent

/-!
# Counting fields with tame nilpotent normal closure

Tameness is imposed on the ramification indices of the normal closures. It persists
under composita because inertia restricts injectively into the product of the two
inertia groups. The resulting common Galois extension has at most one generator
per ramified prime.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ClassGroupsAndFields.CountingFields

open NumberField IntermediateField Module
open ExplicitBounds.CountingFieldsBounds.TowerConstants

local notation "Ω" => AlgebraicClosure ℚ

local instance closureNF (K : Type) [Field K] [NumberField K] :
    NumberField (normalClosure ℚ K Ω) :=
  NumberField.of_module_finite ℚ _

/-- At every finite prime the ramification index is prime to the residue characteristic. -/
def TameAtFinitePrimes (E : Type) [Field E] [NumberField E] : Prop :=
  ∀ p : ℕ, p.Prime → ∀ P : Ideal (𝓞 E), P.IsMaximal → P.LiesOver (Ideal.span {(p : ℤ)}) →
    ¬ p ∣ P.ramificationIdx ℤ

/-- Tameness can equivalently be tested on the orders of the inertia groups. -/
theorem tame_iff_inertia (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] :
    TameAtFinitePrimes E ↔ ∀ p : ℕ, p.Prime → ∀ P : Ideal (𝓞 E), P.IsMaximal →
      P.LiesOver (Ideal.span {(p : ℤ)}) → ¬ p ∣ Nat.card (P.inertia Gal(E/ℚ)) := by
  have := IsGaloisGroup.of_isFractionRing Gal(E/ℚ) ℤ (𝓞 E) ℚ E
  unfold TameAtFinitePrimes
  refine forall_congr' fun p ↦ forall_congr' fun hp ↦ forall_congr' fun P ↦
    forall_congr' fun hP ↦ forall_congr' fun hPp ↦ ?_
  have : (Ideal.span {(p : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible
  rw [Ideal.card_inertia_eq_ramificationIdxIn (Ideal.span {(p : ℤ)}) P,
    Ideal.ramificationIdxIn_eq_ramificationIdx _ P Gal(E/ℚ)]

/-- Inertia restricts into inertia at the contracted prime in a Galois subfield. -/
theorem inertia_restrict_le (K M : IntermediateField ℚ Ω) [NumberField K] [NumberField M]
    [IsGalois ℚ K] [IsGalois ℚ M] (h : K ≤ M) {p : ℕ} (_hp : p.Prime)
    (P : Ideal (𝓞 M)) [P.IsMaximal] [P.LiesOver (Ideal.span {(p : ℤ)})] :
    letI : Algebra K M := (inclusion h).toAlgebra
    ∃ Q : Ideal (𝓞 K), Q.IsMaximal ∧ Q.LiesOver (Ideal.span {(p : ℤ)}) ∧
      ∀ σ ∈ P.inertia Gal(M/ℚ), AlgEquiv.restrictNormalHom K σ ∈ Q.inertia Gal(K/ℚ) := by
  let : Algebra K M := (inclusion h).toAlgebra
  refine ⟨P.under (𝓞 K), Ideal.isMaximal_under_of_isIntegral_of_isMaximal P,
    inferInstance, ?_⟩
  intro σ hσ x
  change algebraMap (𝓞 K) (𝓞 M) (AlgEquiv.restrictNormalHom K σ • x - x) ∈ P
  have he : algebraMap (𝓞 K) (𝓞 M) (AlgEquiv.restrictNormalHom K σ • x) =
      σ • algebraMap (𝓞 K) (𝓞 M) x := by
    apply RingOfIntegers.ext
    exact AlgEquiv.restrictNormal_commutes σ K (x : K)
  rw [map_sub, he]
  exact hσ _

/-- The order of inertia in a compositum divides the product of the orders at the two
primes obtained by restriction. -/
theorem inertia_card_sup_dvd
    (K L : IntermediateField ℚ Ω) [NumberField K] [NumberField L]
    [IsGalois ℚ K] [IsGalois ℚ L] [NumberField (K ⊔ L : IntermediateField ℚ Ω)]
    {p : ℕ} (hp : p.Prime) (P : Ideal (𝓞 (K ⊔ L : IntermediateField ℚ Ω)))
    [P.IsMaximal] [P.LiesOver (Ideal.span {(p : ℤ)})] :
    ∃ Q : Ideal (𝓞 K), ∃ R : Ideal (𝓞 L),
      Q.IsMaximal ∧ Q.LiesOver (Ideal.span {(p : ℤ)}) ∧
      R.IsMaximal ∧ R.LiesOver (Ideal.span {(p : ℤ)}) ∧
      Nat.card (P.inertia Gal((K ⊔ L : IntermediateField ℚ Ω)/ℚ)) ∣
        Nat.card (Q.inertia Gal(K/ℚ)) * Nat.card (R.inertia Gal(L/ℚ)) := by
  obtain ⟨Q, hQ, hQp, hK⟩ := inertia_restrict_le K (K ⊔ L) le_sup_left hp P
  obtain ⟨R, hR, hRp, hL⟩ := inertia_restrict_le L (K ⊔ L) le_sup_right hp P
  refine ⟨Q, R, hQ, hQp, hR, hRp, ?_⟩
  let S := (Q.inertia Gal(K/ℚ)).prod (R.inertia Gal(L/ℚ))
  have hs : P.inertia Gal(↑(K ⊔ L)/ℚ) ≤ S.comap (restrictNormalHomSupProd K L) :=
    fun σ hσ ↦ ⟨hK σ hσ, hL σ hσ⟩
  rw [← Nat.card_prod, ← Nat.card_congr (Subgroup.prodEquiv _ _).toEquiv]
  exact (Subgroup.card_dvd_of_le hs).trans
    (S.card_comap_dvd_of_injective _ (restrictNormalHomSupProd_injective K L))

/-- Restriction embeds the Galois group of the compositum into a product of nilpotent groups. -/
theorem isNilpotent_sup (K L : IntermediateField ℚ Ω) [IsGalois ℚ K] [IsGalois ℚ L]
    (hK : Group.IsNilpotent Gal(K/ℚ)) (hL : Group.IsNilpotent Gal(L/ℚ)) :
    Group.IsNilpotent Gal((K ⊔ L : IntermediateField ℚ Ω)/ℚ) := by
  exact Group.nilpotent_of_mulEquiv
    (MonoidHom.ofInjective (restrictNormalHomSupProd_injective K L)).symm

/-- The bottom field has trivial Galois group, so all inertia groups have order one. -/
theorem tame_bot (E : Subfields) (hE : E.1 = ⊥) :
    Group.IsNilpotent Gal(E.1/ℚ) ∧
      (∀ p : ℕ, p.Prime → ∀ P : Ideal (𝓞 E.1), P.IsMaximal → P.LiesOver (Ideal.span {(p : ℤ)}) →
        ¬ p ∣ Nat.card (P.inertia Gal(E.1/ℚ))) := by
  have ht : Subsingleton Gal(E.1/ℚ) := by
    refine ⟨fun σ τ ↦ AlgEquiv.ext fun x ↦ ?_⟩
    have hx : (x : Ω) ∈ (⊥ : IntermediateField ℚ Ω) := hE ▸ x.property
    obtain ⟨a, ha⟩ := hx
    have he : algebraMap ℚ E.1 a = x := Subtype.ext ha
    rw [← he, AlgEquiv.commutes, AlgEquiv.commutes]
  refine ⟨inferInstance, ?_⟩
  intro p hp P _ _
  rw [Nat.card_unique]
  exact hp.not_dvd_one

/-- Tameness of two Galois extensions persists in their compositum. -/
theorem tame_sup (K L : IntermediateField ℚ Ω) [NumberField K] [NumberField L]
    [IsGalois ℚ K] [IsGalois ℚ L] [NumberField (K ⊔ L : IntermediateField ℚ Ω)]
    (hk : TameAtFinitePrimes K) (hl : TameAtFinitePrimes L) :
    TameAtFinitePrimes (K ⊔ L : IntermediateField ℚ Ω) := by
  apply (tame_iff_inertia _).mpr
  intro p hp P hP hPp hdiv
  obtain ⟨Q, R, hQ, hQp, hR, hRp, hd⟩ := inertia_card_sup_dvd K L hp P
  exact (hp.dvd_mul.mp (hdiv.trans hd)).elim ((tame_iff_inertia K).mp hk p hp Q hQ hQp)
    ((tame_iff_inertia L).mp hl p hp R hR hRp)

/-- Both hypotheses concern the normal closure, even when the field is non-Galois. -/
def HasTameNilpotentClosure (K : Subfields) : Prop :=
  TameAtFinitePrimes (normalClosure ℚ K.1 Ω) ∧ Group.IsNilpotent Gal((normalClosure ℚ K.1 Ω)/ℚ)

/-- A finite family admits a common tame nilpotent closure with no new ramified primes. -/
theorem exists_common_tame_nilpotent (S : Finset Subfields)
    (h : ∀ K ∈ S, HasTameNilpotentClosure K) :
    ∃ E : Subfields, IsGalois ℚ E.1 ∧ Group.IsNilpotent Gal(E.1/ℚ) ∧ TameAtFinitePrimes E.1 ∧
      (∀ K ∈ S, K.1 ≤ E.1) ∧
      (∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr E.1 → ∃ K ∈ S, (p : ℤ) ∣ discr K.1) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    let E : Subfields := ⟨⊥, inferInstance⟩
    have hg : IsGalois ℚ E.1 := inferInstanceAs (IsGalois ℚ (⊥ : IntermediateField ℚ Ω))
    have hn : NumberField E.1 := NumberField.of_module_finite ℚ _
    obtain ⟨hnil, ht⟩ := tame_bot E rfl
    refine ⟨E, hg, hnil, (tame_iff_inertia E.1).mpr ht, by simp, ?_⟩
    intro p hp hd
    rw [discr_eq_discr_of_algEquiv E.1 (botEquiv ℚ Ω), Rat.numberField_discr,
      Int.natCast_dvd] at hd
    exact (hp.not_dvd_one hd).elim
  | @insert K S _ ih =>
    obtain ⟨E, hE, hnE, htE, hsub, hram⟩ := ih fun F hF ↦ h F (Finset.mem_insert_of_mem hF)
    obtain ⟨htK, hnK⟩ := h K (Finset.mem_insert_self _ _)
    let L := normalClosure ℚ K.1 Ω
    let M : Subfields := ⟨L ⊔ E.1, inferInstance⟩
    have hg : IsGalois ℚ (L ⊔ E.1 : IntermediateField ℚ Ω) := inferInstance
    have hn : NumberField (L ⊔ E.1 : IntermediateField ℚ Ω) :=
      NumberField.of_module_finite ℚ _
    refine ⟨M, hg, isNilpotent_sup L E.1 hnK hnE, tame_sup L E.1 htK htE, ?_, ?_⟩
    · intro F hF
      rcases Finset.mem_insert.mp hF with rfl | h
      · exact F.1.le_normalClosure.trans le_sup_left
      · exact (hsub F h).trans le_sup_right
    · intro p hp hd
      rcases prime_dvd_discr_sup L E.1 hp hd with h | h
      · exact ⟨K, Finset.mem_insert_self _ _, prime_dvd_discr_normalClosure K.1 hp h⟩
      · obtain ⟨F, hF, hf⟩ := hram p hp h
        exact ⟨F, Finset.mem_insert_of_mem hF, hf⟩

/-- Tame nilpotent Galois extensions have at most one generator per support prime. -/
theorem generators_le_support (E : Type) [Field E] [NumberField E] [IsGalois ℚ E]
    [Group.IsNilpotent Gal(E/ℚ)] (ht : TameAtFinitePrimes E)
    {m : ℕ} (hm : 0 < m) (hr : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr E → p ∣ m) :
    ∃ S : Finset Gal(E/ℚ), Subgroup.closure (S : Set Gal(E/ℚ)) = ⊤ ∧
      S.card ≤ m.primeFactors.card := by
  have hc : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr E →
      ∃ P : Ideal (𝓞 E), P.IsMaximal ∧ P.LiesOver (Ideal.span {(p : ℤ)}) ∧
        IsCyclic (P.inertia Gal(E/ℚ)) := by
    intro p hp hd
    obtain ⟨P, hP, hPp, _⟩ := exists_inertia_of_dvd_discr E hp hd
    exact ⟨P, hP, hPp, isCyclic_inertia_of_not_dvd E hp P (ht p hp P hP hPp)⟩
  obtain ⟨S, hS, hsize⟩ := exists_generators_of_cyclic_inertia E hc
  refine ⟨S, hS, hsize.trans (Finset.card_le_card ?_)⟩
  intro p h
  obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp h
  exact Nat.mem_primeFactors.mpr ⟨hp, hr p hp (Int.natCast_dvd.mpr hd), hm.ne'⟩

/-- Every degree slice inside a tame nilpotent overfield satisfies a factorial bound. -/
theorem ncard_tame_subfields_le (E : Subfields) [IsGalois ℚ E.1]
    [Group.IsNilpotent Gal(E.1/ℚ)] (ht : TameAtFinitePrimes E.1)
    {m : ℕ} (hm : 0 < m) (hr : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr E.1 → p ∣ m)
    (d : ℕ) (hd : 0 < d) :
    {K : Subfields | K.1 ≤ E.1 ∧ finrank ℚ K.1 = d}.ncard ≤
      d.factorial ^ m.primeFactors.card := by
  obtain ⟨S, hS, hn⟩ := generators_le_support E.1 ht hm hr
  rw [ncard_subfields_eq_index]
  exact (ArithmeticJets.TwoGroup.index_count_of_generators S hS d hd).trans
    (Nat.pow_le_pow_right (Nat.factorial_pos d) hn)

/-- Count degree-d subfields with tame nilpotent normal closure, including all conjugates. -/
theorem tame_nilpotent_field_count (d m : ℕ) (hd : 0 < d) (hm : 0 < m) :
    {K : Subfields | finrank ℚ K.1 = d ∧
      (∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m) ∧
      HasTameNilpotentClosure K}.ncard ≤
        d.factorial ^ m.primeFactors.card := by
  classical
  let S := {K : Subfields | finrank ℚ K.1 = d ∧
    (∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m) ∧
    HasTameNilpotentClosure K}
  have hf : S.Finite := (finite_of_ramification_support d m hm).subset
    fun _ h ↦ ⟨h.1, h.2.1⟩
  obtain ⟨E, hE, hn, ht, hsub, hram⟩ := exists_common_tame_nilpotent hf.toFinset
    fun K hK ↦ (hf.mem_toFinset.mp hK).2.2
  have he : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr E.1 → p ∣ m := by
    intro p hp h
    obtain ⟨K, hK, hk⟩ := hram p hp h
    exact (hf.mem_toFinset.mp hK).2.1 p hp hk
  have hin : S ⊆ {K : Subfields | K.1 ≤ E.1 ∧ finrank ℚ K.1 = d} :=
    fun K hK ↦ ⟨hsub K (hf.mem_toFinset.mpr hK), hK.1⟩
  exact (Set.ncard_le_ncard hin (finite_subfields_le E d)).trans
    (ncard_tame_subfields_le E ht hm he d hd)

open ClassGroupsAndFields.AbcStatement

/-- The original constant and exponent suffice in every degree for the subfamily
with tame nilpotent normal closure. -/
theorem unramified_tame_nilpotent (d g m : ℕ) (hm : 0 < m) :
    AtMost {K : Subfields | finrank ℚ K.1 = d ∧
      (∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m) ∧
      HasTameNilpotentClosure K}
      (fiveExponentialsConstant d g * (m : ℝ) ^ (1 / (g + 1 : ℝ))) := by
  refine ⟨(finite_of_ramification_support d m hm).subset fun K h ↦ ⟨h.1, h.2.1⟩, ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · obtain ⟨hf, hc⟩ := unramified_of_degree_le_two 0 g m (by omega) hm
    refine le_trans ?_ hc
    exact Nat.cast_le.mpr (Set.ncard_le_ncard (fun K h ↦ ⟨h.1, h.2.1⟩) hf)
  · exact (Nat.cast_le.mpr ((tame_nilpotent_field_count d m hd hm).trans
      (Nat.pow_le_pow_right (Nat.factorial_pos d)
        (show m.primeFactors.card ≤ 1 + m.primeFactors.card by omega)))).trans
      (factorial_pow_le_five d g m hd hm)

end ClassGroupsAndFields.CountingFields
