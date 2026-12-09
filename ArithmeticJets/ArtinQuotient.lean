module

public import ArithmeticJets.ArtinSubfield
public import ArithmeticJets.ArtinSplitting

/-!
# From Artin holomorphy to Dedekind quotients

The fixed vectors of a transitive permutation representation form the line of
constant functions. Its stable complement therefore has no fixed vectors.
The Artin hypothesis applied only to this complement gives the entire quotient.
-/

@[expose] public section

namespace ArithmeticJets.ArtinFactors

open NumberField IsDedekindDomain Module

/-- Transitivity forces a fixed function to be constant. -/
theorem perm_fixed_rank (G X : Type) [Group G] [MulAction G X] [MulAction.IsPretransitive G X]
    [Nonempty X] : finrank ℂ (permRep G X).invariants = 1 := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have he : (permRep G X).invariants = Submodule.span ℂ {fun _ : X ↦ (1 : ℂ)} := by
    ext f
    rw [Submodule.mem_span_singleton]
    constructor
    · intro hf
      refine ⟨f x, ?_⟩
      funext y
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G x y
      have h := congrFun (hf g) y
      change f (g⁻¹ • y) = f y at h
      rw [← hg, inv_smul_smul] at h
      simpa [hg] using h
    · rintro ⟨c, rfl⟩ g
      rfl
  rw [he, finrank_span_singleton]
  intro hz
  exact one_ne_zero (congrFun hz x)

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ (L ≃ₐ[K] L) V}

omit [NumberField K] [NumberField L] in
/-- Every local witness on a trivial line gives the polynomial 1 − z. -/
theorem IsEulerFactor.trivial_line {v : HeightOneSpectrum (𝓞 K)} {P : ℂ → ℂ}
    (h : IsEulerFactor ρ v P) (hd : finrank ℂ V = 1)
    (ht : ∀ g x, ρ g x = x) (z : ℂ) : P z = 1 - z := by
  obtain ⟨Q, _, _, σ, _, A, ha, hp⟩ := h
  have he : inertiaInvariants ρ Q = ⊤ := by
    exact top_unique fun x _ g ↦ ht g.val x
  have hdim : finrank ℂ (inertiaInvariants ρ Q) = 1 := by
    rw [he, finrank_top, hd]
  have hid : A = 1 := LinearMap.ext fun x ↦ Subtype.ext ((ha x).trans (ht σ x))
  have heq : (1 : Module.End ℂ (inertiaInvariants ρ Q)) - z • 1 = (1 - z) •
      (1 : Module.End ℂ (inertiaInvariants ρ Q)) := by
    ext x
    simp [sub_smul]
  rw [hp, hid, heq, LinearMap.det_smul, hdim, pow_one, map_one, mul_one]

variable [IsGalois K L]

/-- An entire factor for the complement of a fixed line gives the quotient equation. -/
theorem quotient_of_fixed_line (hirr : IrreducibleCase K L)
    (hd : finrank ℂ ρ.invariants = 1)
    {Z : ℂ → ℂ} (hz : ∀ P : HeightOneSpectrum (𝓞 K) → ℂ → ℂ,
      (∀ v, IsEulerFactor ρ v (P v)) → ∀ s : ℂ, 1 < s.re →
        HasProd (fun v ↦ (P v ((v.asIdeal.absNorm : ℂ) ^ (-s)))⁻¹) (Z s)) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      ∀ s : ℂ, 1 < s.re → g s * dedekindZeta K s = Z s := by
  classical
  let U : Subrepresentation ρ :=
    ⟨ρ.invariants, fun g x hx ↦ by rwa [show ρ g x = x from hx g]⟩
  obtain ⟨W, hw⟩ := exists_isCompl U
  have hc : IsCompl U.toSubmodule W.toSubmodule := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    exact ⟨congrArg Subrepresentation.toSubmodule hw.inf_eq_bot,
      congrArg Subrepresentation.toSubmodule hw.sup_eq_top⟩
  have hn : EntireFactors W.toRepresentation := by
    apply entireFactors_of_no_fixed hirr
    intro x hx
    apply Subtype.ext
    have hu : x.val ∈ U.toSubmodule := fun g ↦ congrArg Subtype.val (hx g)
    exact (Submodule.disjoint_def.mp hc.disjoint) x.val hu x.property
  choose P hP using exists_eulerFactor ρ
  choose F D hF hD he using fun v ↦ split_eulerFactor U W hc (hP v)
  obtain ⟨g, hg, hp⟩ := hn.2 D hD
  have hf (v) (z : ℂ) : F v z = 1 - z :=
    (hF v).trivial_line hd (fun a x ↦ Subtype.ext (x.property a)) z
  refine ⟨g, hg, fun s hs ↦ ?_⟩
  rw [mul_comm]
  have h := hz P hP s hs
  simp only [he, hf, mul_inv] at h
  exact ((DedekindEuler.dedekind_hasProd K hs).mul (hp s hs)).unique h

/-- Artin holomorphy for L/K implies the Dedekind quotient for every intermediate M/K. -/
theorem subfield_quotient_of_artin (hirr : IrreducibleCase K L) (M : IntermediateField K L) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      ∀ s : ℂ, 1 < s.re → g s * dedekindZeta K s = dedekindZeta M s :=
  quotient_of_fixed_line hirr (perm_fixed_rank (L ≃ₐ[K] L) ((L ≃ₐ[K] L) ⧸ M.fixingSubgroup))
    (fun _ h _ hs ↦ subfield_hasProd M h hs)

end ArithmeticJets.ArtinFactors
