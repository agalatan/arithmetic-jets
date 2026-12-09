module

public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.RingTheory.Unramified.Dedekind
public import Mathlib.RingTheory.IntegralDomain
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.FieldTheory.Galois.Basic

/-!
# Cyclicity of tame inertia

The action on a local parameter modulo the square of the prime gives a character.
Averaging over the kernel produces an invariant local parameter when the inertia
order is prime to the residue characteristic. Its valuation forces the kernel to be trivial.
-/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ClassGroupsAndFields.CountingFields

open NumberField IntermediateField
open scoped Pointwise

/-- The action of inertia on the line modulo the square of a prime ideal gives a character. -/
theorem exists_inertia_character (E : Type) [Field E] [NumberField E] [IsGalois ℚ E]
    (P : Ideal (𝓞 E)) [P.IsMaximal] (x : 𝓞 E) (hx : x ∈ P) (hx2 : x ∉ P ^ 2) :
    ∃ f : P.inertia Gal(E/ℚ) →* (𝓞 E ⧸ P), ∀ σ, f σ = 1 → σ.val • x - x ∈ P ^ 2 := by
  have hP : P ≠ ⊥ := by
    intro he
    have hz : x = 0 := Ideal.mem_bot.mp (he ▸ hx)
    exact hx2 (hz.symm ▸ (P ^ 2).zero_mem)
  have hmem (σ : P.inertia Gal(E/ℚ)) : σ.val • x ∈ P :=
    (P.sub_mem_iff_left hx).mp (σ.property x)
  have hex (σ : P.inertia Gal(E/ℚ)) : ∃ a : 𝓞 E, σ.val • x - x * a ∈ P ^ 2 := by
    obtain ⟨a, y, hy, he⟩ := Ideal.exists_mul_add_mem_pow_succ hP (i := 1) x (σ.val • x)
      (by rwa [pow_one]) hx2 (by rw [pow_one]; exact hmem σ)
    exact ⟨a, by rwa [← he, add_sub_cancel_left]⟩
  choose a ha using hex
  have uniq (σ : P.inertia Gal(E/ℚ)) (b : 𝓞 E) (hb : σ.val • x - x * b ∈ P ^ 2) :
      Ideal.Quotient.mk P (a σ) = Ideal.Quotient.mk P b := by
    apply Ideal.Quotient.eq.mpr
    have h : x * (a σ - b) ∈ P ^ 2 := by
      rw [mul_sub]
      simpa only [sub_sub_sub_cancel_left] using (P ^ 2).sub_mem hb (ha σ)
    exact (Ideal.IsPrime.mem_pow_mul P h).resolve_left hx2
  have h1 : Ideal.Quotient.mk P (a 1) = 1 := by
    rw [← map_one (Ideal.Quotient.mk P)]
    apply uniq
    simp
  have hmul (σ τ : P.inertia Gal(E/ℚ)) :
      Ideal.Quotient.mk P (a (σ * τ)) = Ideal.Quotient.mk P (a σ) * Ideal.Quotient.mk P (a τ) := by
    rw [← map_mul]
    apply uniq
    have hs : σ.val • P = P := Ideal.inertia_le_stabilizer P σ.property
    have ht := Ideal.smul_mem_pointwise_smul σ.val _ _ (ha τ)
    rw [smul_pow', hs, smul_sub, smul_mul'] at ht
    have hu : σ.val • x * σ.val • a τ - σ.val • x * a τ ∈ P ^ 2 := by
      rw [← mul_sub, sq]
      exact Ideal.mul_mem_mul (hmem σ) (σ.property (a τ))
    have hv := (P ^ 2).mul_mem_right (a τ) (ha σ)
    rw [sub_mul, mul_assoc] at hv
    rw [Subgroup.coe_mul, mul_smul]
    simpa only [sub_add_sub_cancel] using (P ^ 2).add_mem ((P ^ 2).add_mem ht hu) hv
  refine ⟨⟨⟨fun σ ↦ Ideal.Quotient.mk P (a σ), h1⟩, hmul⟩, ?_⟩
  intro σ h
  change Ideal.Quotient.mk P (a σ) = 1 at h
  rw [← map_one (Ideal.Quotient.mk P)] at h
  have h' : x * (a σ - 1) ∈ P ^ 2 := by
    rw [sq]
    exact Ideal.mul_mem_mul hx (Ideal.Quotient.eq.mp h)
  rw [mul_sub, mul_one] at h'
  simpa only [sub_add_sub_cancel] using (P ^ 2).add_mem (ha σ) h'

/-- Summing the translates preserves valuation one when the order is a unit at the prime
and all translates agree with the original element modulo the square of the prime. -/
theorem exists_fixed_uniformizer (E : Type) [Field E] [NumberField E] [IsGalois ℚ E]
    (P : Ideal (𝓞 E)) [P.IsMaximal] (H : Subgroup Gal(E/ℚ)) (ht : (Nat.card H : 𝓞 E) ∉ P)
    (x : 𝓞 E) (hx : x ∈ P) (hx2 : x ∉ P ^ 2)
    (h : ∀ σ : H, σ.val • x - x ∈ P ^ 2) :
    ∃ y : 𝓞 E, y ∈ P ∧ y ∉ P ^ 2 ∧ ∀ σ : H, σ.val • y = y := by
  let := Fintype.ofFinite H
  let y := ∑ σ : H, σ.val • x
  have hc : y - (Nat.card H : 𝓞 E) * x ∈ P ^ 2 := by
    have hs : ∑ σ : H, (σ.val • x - x) ∈ P ^ 2 :=
      (P ^ 2 : Ideal (𝓞 E)).sum_mem fun σ _ ↦ h σ
    simpa only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Nat.card_eq_fintype_card, y] using hs
  refine ⟨y, ?_, ?_, ?_⟩
  · have hc' := Ideal.pow_le_self (by omega : 2 ≠ 0) hc
    exact (sub_add_cancel y _ ▸ P.add_mem hc' (P.mul_mem_left _ hx))
  · intro hy
    have hm : (Nat.card H : 𝓞 E) * x ∈ P ^ 2 := by
      simpa only [sub_sub_cancel] using (P ^ 2 : Ideal (𝓞 E)).sub_mem hy hc
    exact hx2 ((Ideal.IsMaximal.mul_mem_pow P hm).resolve_left ht)
  · intro σ
    unfold y
    rw [Finset.smul_sum]
    simp_rw [← mul_smul]
    exact Equiv.sum_comp (Equiv.mulLeft σ) (fun τ : H ↦ τ.val • x)

/-- A subgroup of inertia that fixes an element of valuation one is trivial. -/
theorem card_eq_one_of_fixed_uniformizer (E : Type) [Field E] [NumberField E] [IsGalois ℚ E]
    (P : Ideal (𝓞 E)) [P.IsMaximal] (H : Subgroup Gal(E/ℚ)) (hi : H ≤ P.inertia Gal(E/ℚ))
    (x : 𝓞 E) (hx : x ∈ P) (hx2 : x ∉ P ^ 2) (hfix : ∀ σ : H, σ.val • x = x) :
    Nat.card H = 1 := by
  let : NumberField (fixedField H) := NumberField.of_module_finite ℚ _
  have : IsGaloisGroup H (fixedField H) E := IsGaloisGroup.subgroup Gal(E/ℚ) ℚ E H
  have hg := IsGaloisGroup.of_isFractionRing H (𝓞 (fixedField H)) (𝓞 E) (fixedField H) E
  let Q := P.under (𝓞 (fixedField H))
  have hm : x ∈ Q.map (algebraMap (𝓞 (fixedField H)) (𝓞 E)) := by
    obtain ⟨y, rfl⟩ := hg.isInvariant.isInvariant x hfix
    exact Ideal.mem_map_of_mem _ (show y ∈ Q from hx)
  have hn : Q.map (algebraMap (𝓞 (fixedField H)) (𝓞 E)) ≠ ⊥ := by
    intro he
    rw [he, Ideal.mem_bot] at hm
    exact hx2 (hm ▸ Ideal.zero_mem _)
  have ht : P.inertia H = ⊤ := top_unique fun σ _ ↦ hi σ.property
  rw [← Subgroup.card_top, ← ht, Ideal.card_inertia_eq_ramificationIdxIn Q P,
    Ideal.ramificationIdxIn_eq_ramificationIdx Q P H,
    ← Ideal.ramificationIdx'_eq_ramificationIdx' Q P hn]
  exact Ideal.ramificationIdx'_spec (by rw [pow_one]; exact Ideal.map_comap_le)
    fun h ↦ hx2 (h hm)

/-- Tame inertia in a finite Galois number field is cyclic. -/
theorem isCyclic_inertia_of_not_dvd (E : Type) [Field E] [NumberField E] [IsGalois ℚ E]
    {p : ℕ} (hp : p.Prime) (P : Ideal (𝓞 E)) [P.IsMaximal]
    [P.LiesOver (Ideal.span {(p : ℤ)})] (ht : ¬ p ∣ P.ramificationIdx ℤ) :
    IsCyclic (P.inertia Gal(E/ℚ)) := by
  let I := P.inertia Gal(E/ℚ)
  let q := Ideal.span {(p : ℤ)}
  have : q.IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible
  have hP : P ≠ ⊥ :=
    Ideal.ne_bot_of_liesOver_of_ne_bot (p := q) (by simp [q, hp.ne_zero]) P
  obtain ⟨x, hx, hx2⟩ := Ideal.exists_mem_pow_notMem_pow_succ P hP
    (Ideal.IsPrime.ne_top inferInstance) 1
  rw [pow_one] at hx
  obtain ⟨f, hf⟩ := exists_inertia_character E P x hx hx2
  let H := f.ker.map I.subtype
  have hi : H ≤ I := Subgroup.map_subtype_le _
  have : IsGaloisGroup Gal(E/ℚ) ℤ (𝓞 E) :=
    IsGaloisGroup.of_isFractionRing Gal(E/ℚ) ℤ (𝓞 E) ℚ E
  have he : Nat.card I = P.ramificationIdx ℤ :=
    (Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(E/ℚ)) q P).trans
      (Ideal.ramificationIdxIn_eq_ramificationIdx q P Gal(E/ℚ))
  have hn : (Nat.card H : 𝓞 E) ∉ P := by
    intro hm
    have hu : (Nat.card H : ℤ) ∈ q :=
      (Ideal.mem_of_liesOver P q _).mpr (by simpa using hm)
    exact ht ((Int.natCast_dvd_natCast.mp (Ideal.mem_span_singleton.mp hu)).trans
      ((Subgroup.card_dvd_of_le hi).trans (dvd_of_eq he)))
  have hh (σ : H) : σ.val • x - x ∈ P ^ 2 := by
    obtain ⟨τ, hτ, heq⟩ := Subgroup.mem_map.mp σ.property
    rw [← heq]
    exact hf τ hτ
  obtain ⟨y, hy, hy2, hfix⟩ := exists_fixed_uniformizer E P H hn x hx hx2 hh
  have hb : H = ⊥ := Subgroup.card_eq_one.mp
    (card_eq_one_of_fixed_uniformizer E P H hi y hy hy2 hfix)
  apply isCyclic_of_injective_ringHom f
  apply f.ker_eq_bot_iff.mp
  apply eq_bot_iff.mpr
  intro σ hσ
  have hσ' : σ.val ∈ H := Subgroup.mem_map.mpr ⟨σ, hσ, rfl⟩
  rw [hb, Subgroup.mem_bot] at hσ'
  exact Subgroup.mem_bot.mpr (Subtype.ext hσ')

end ClassGroupsAndFields.CountingFields
