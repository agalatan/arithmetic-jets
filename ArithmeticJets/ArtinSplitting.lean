module

public import ArithmeticJets.ArtinHolomorphic
public import Mathlib.RepresentationTheory.Maschke
public import Mathlib.LinearAlgebra.Projection

/-!
# Splitting the Artin product along complementary subrepresentations

The same choice of prime and Frobenius works on both summands. Inertia-fixed
vectors split because the decomposition is unique and stable under the group.
-/

@[expose] public section

noncomputable section

namespace ArithmeticJets.ArtinFactors

open NumberField IsDedekindDomain

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ (L ≃ₐ[K] L) V}
  (U W : Subrepresentation ρ) (h : IsCompl U.toSubmodule W.toSubmodule)

/-- The direct-sum decomposition restricts to the subspaces fixed by inertia. -/
def splitInertia (Q : Ideal (𝓞 L)) (h : IsCompl U.toSubmodule W.toSubmodule) :
    (inertiaInvariants U.toRepresentation Q × inertiaInvariants W.toRepresentation Q) ≃ₗ[ℂ]
      inertiaInvariants ρ Q := by
  let e := Submodule.prodEquivOfIsCompl U.toSubmodule W.toSubmodule h
  let f : (inertiaInvariants U.toRepresentation Q × inertiaInvariants W.toRepresentation Q) →ₗ[ℂ]
      inertiaInvariants ρ Q :=
    { toFun := fun x ↦ ⟨e (x.1.val, x.2.val), by
        intro a
        have h₁ : ρ a.val x.1.val = x.1.val := congrArg Subtype.val (x.1.property a)
        have h₂ : ρ a.val x.2.val = x.2.val := congrArg Subtype.val (x.2.property a)
        change ρ a.val (x.1.val.val + x.2.val.val) = x.1.val.val + x.2.val.val
        rw [map_add, h₁, h₂]⟩
      map_add' := fun x y ↦ Subtype.ext (map_add e (x.1.val, x.2.val) (y.1.val, y.2.val))
      map_smul' := fun c x ↦ Subtype.ext (map_smul e c (x.1.val, x.2.val)) }
  apply LinearEquiv.ofBijective f
  constructor
  · intro x y he
    have he' := congrArg Subtype.val he
    have hh : (x.1.val, x.2.val) = (y.1.val, y.2.val) :=
      e.injective he'
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hh)) (Subtype.ext (congrArg Prod.snd hh))
  · intro x
    obtain ⟨⟨u, w⟩, he⟩ := e.surjective x.val
    have hf (a : Q.inertia (L ≃ₐ[K] L)) :
        (U.toRepresentation a.val u, W.toRepresentation a.val w) = (u, w) := by
      apply e.injective
      change ρ a.val u + ρ a.val w = e (u, w)
      rw [← map_add]
      change ρ a.val (e (u, w)) = e (u, w)
      rw [he]
      exact x.property a
    exact ⟨(⟨u, fun a ↦ congrArg Prod.fst (hf a)⟩, ⟨w, fun a ↦ congrArg Prod.snd (hf a)⟩),
      Subtype.ext he⟩

variable [FiniteDimensional ℂ V] [IsGalois K L]

include h in
/-- Each determinant witness yields two factor witnesses at the very same prime. -/
theorem split_eulerFactor {v : HeightOneSpectrum (𝓞 K)} {P : ℂ → ℂ}
    (hP : IsEulerFactor ρ v P) :
    ∃ F G : ℂ → ℂ, IsEulerFactor U.toRepresentation v F ∧
      IsEulerFactor W.toRepresentation v G ∧ ∀ z, P z = F z * G z := by
  obtain ⟨Q, hQ, hq, σ, hs, A, ha, hp⟩ := hP
  have hs' : IsArithFrobAt (𝓞 K) σ Q := by
    intro x
    rw [Ideal.under, hq]
    exact hs x
  let B : Module.End ℂ (inertiaInvariants U.toRepresentation Q) :=
    (U.toRepresentation σ).restrict (map_inertiaInvariants _ hs'.mem_stabilizer)
  let C : Module.End ℂ (inertiaInvariants W.toRepresentation Q) :=
    (W.toRepresentation σ).restrict (map_inertiaInvariants _ hs'.mem_stabilizer)
  refine ⟨fun z ↦ LinearMap.det (1 - z • B), fun z ↦ LinearMap.det (1 - z • C),
    ⟨Q, hQ, hq, σ, hs, B, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    ⟨Q, hQ, hq, σ, hs, C, fun _ ↦ rfl, fun _ ↦ rfl⟩, fun z ↦ ?_⟩
  let e := splitInertia U W Q h
  have he (x : inertiaInvariants U.toRepresentation Q × inertiaInvariants W.toRepresentation Q) :
      A (e x) = e (B x.1, C x.2) := by
    apply Subtype.ext
    rw [ha]
    change ρ σ (x.1.val.val + x.2.val.val) = ρ σ x.1.val + ρ σ x.2.val
    exact map_add _ _ _
  rw [hp, ← LinearMap.det_prodMap, ← LinearMap.det_conj (1 - z • A) e.symm]
  congr 1
  apply LinearMap.ext
  intro x
  apply e.injective
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_symm,
    LinearEquiv.apply_symm_apply, LinearMap.sub_apply, one_apply_eq_self,
    LinearMap.smul_apply, he, LinearMap.prodMap_apply]
  exact ((map_sub e x (z • (B x.1, C x.2))).trans
    (congrArg (e x - ·) (map_smul e z (B x.1, C x.2)))).symm

/-- The two conclusions of the archive for one representation. -/
def EntireFactors (ρ : Representation ℂ (L ≃ₐ[K] L) V) : Prop :=
  (∀ v : HeightOneSpectrum (𝓞 K), ∃ P : ℂ → ℂ, IsEulerFactor ρ v P) ∧
  ∀ P : HeightOneSpectrum (𝓞 K) → ℂ → ℂ, (∀ v, IsEulerFactor ρ v (P v)) →
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ ∀ s : ℂ, 1 < s.re →
      HasProd (fun v ↦ (P v ((v.asIdeal.absNorm : ℂ) ^ (-s)))⁻¹) (f s)

include h in
theorem entireFactors_of_split (hu : EntireFactors U.toRepresentation)
    (hw : EntireFactors W.toRepresentation) : EntireFactors ρ := by
  refine ⟨exists_eulerFactor ρ, fun P hP ↦ ?_⟩
  choose F G hF hG he using fun v ↦ split_eulerFactor U W h (hP v)
  obtain ⟨f, hf, hf'⟩ := hu.2 F hF
  obtain ⟨g, hg, hg'⟩ := hw.2 G hG
  refine ⟨f * g, hf.mul hg, fun s hs ↦ ?_⟩
  simp only [he, mul_inv, Pi.mul_apply]
  exact (hf' s hs).mul (hg' s hs)

omit [FiniteDimensional ℂ V] in
theorem entireFactors_zero (ρ : Representation ℂ (L ≃ₐ[K] L) V) [Subsingleton V] :
    EntireFactors ρ := by
  refine ⟨exists_eulerFactor ρ, fun P hP ↦ ⟨fun _ ↦ 1, differentiable_const _, fun s _ ↦ ?_⟩⟩
  have he (v) (z : ℂ) : P v z = 1 := by
    obtain ⟨Q, _, _, _, _, A, _, hA⟩ := hP v
    rw [hA, Subsingleton.elim (1 - z • A) (1 : Module.End ℂ (inertiaInvariants ρ Q)),
      map_one]
  simp only [he, inv_one]
  exact hasProd_one

/-- The irreducibility and nontrivial-action tests from ArtinHolomorphy. -/
def IrreducibleCase (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (L ≃ₐ[K] L) V), Nontrivial V →
    (∀ W : Submodule ℂ V, (∀ g, ∀ x ∈ W, ρ g x ∈ W) → W = ⊥ ∨ W = ⊤) →
    (∃ g, ρ g ≠ 1) → EntireFactors ρ

/-- Induction on dimension. A fixed vector of a summand would also be fixed in V. -/
theorem entireFactors_of_no_fixed (hirr : IrreducibleCase K L)
    (ρ : Representation ℂ (L ≃ₐ[K] L) V)
    (hfix : ∀ x : V, (∀ g, ρ g x = x) → x = 0) : EntireFactors ρ := by
  classical
  generalize hn : Module.finrank ℂ V = n
  induction n using Nat.strong_induction_on generalizing V with
  | ind n ih =>
    rcases subsingleton_or_nontrivial V with hv | hv
    · exact entireFactors_zero ρ
    by_cases hr : ∀ S : Submodule ℂ V, (∀ g, ∀ x ∈ S, ρ g x ∈ S) → S = ⊥ ∨ S = ⊤
    · refine hirr V ρ hv hr ?_
      by_contra! htriv
      obtain ⟨x, hx⟩ := exists_ne (0 : V)
      exact hx (hfix x fun g ↦ by rw [htriv g]; rfl)
    push Not at hr
    obtain ⟨S, hS, hbot, htop⟩ := hr
    let A : Subrepresentation ρ := ⟨S, fun g _ hx ↦ hS g _ hx⟩
    obtain ⟨B, hB⟩ := exists_isCompl A
    have hc : IsCompl A.toSubmodule B.toSubmodule := by
      rw [isCompl_iff, disjoint_iff, codisjoint_iff]
      exact ⟨congrArg Subrepresentation.toSubmodule hB.inf_eq_bot,
        congrArg Subrepresentation.toSubmodule hB.sup_eq_top⟩
    have step (T : Subrepresentation ρ) (ht : T.toSubmodule ≠ ⊤) :
        EntireFactors T.toRepresentation := by
      refine ih _ ((Submodule.finrank_lt ht).trans_le hn.le) T.toRepresentation ?_ rfl
      intro x hx
      exact Subtype.ext (hfix x.val fun g ↦ congrArg Subtype.val (hx g))
    refine entireFactors_of_split A B hc (step A htop) (step B ?_)
    intro he
    have hb := hc.inf_eq_bot
    rw [he, inf_top_eq] at hb
    exact hbot hb

/-- For each finite Galois extension the original irreducible formulation is equivalent
to testing all representations without a nonzero vector fixed by the whole group. -/
theorem artin_iff_no_fixed :
    IrreducibleCase K L ↔
      ∀ (E : Type) [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
        (π : Representation ℂ (L ≃ₐ[K] L) E),
        (∀ x : E, (∀ g, π g x = x) → x = 0) → EntireFactors π := by
  refine ⟨fun h E _ _ _ π ↦ entireFactors_of_no_fixed h π, ?_⟩
  intro h E _ _ _ π _ hirr hact
  apply h E π
  have hstable : ∀ g, ∀ x ∈ π.invariants, π g x ∈ π.invariants := by
    intro g x hx
    rwa [show π g x = x from hx g]
  rcases hirr π.invariants hstable with hbot | htop
  · intro x hx
    exact Submodule.mem_bot ℂ |>.mp (hbot ▸ (show x ∈ π.invariants from hx))
  · obtain ⟨g, hg⟩ := hact
    apply False.elim
    apply hg
    apply LinearMap.ext
    intro x
    have hx : x ∈ π.invariants := by rw [htop]; exact Submodule.mem_top
    exact hx g

end ArithmeticJets.ArtinFactors
