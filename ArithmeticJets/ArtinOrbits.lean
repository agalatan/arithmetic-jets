module

public import ArithmeticJets.ArtinCycles
public import ArithmeticJets.ArtinFactors

/-!
# Frobenius cycles on inertia orbits

The invariant functions on a finite permutation set are functions on the set of inertia
orbits. Frobenius permutes these orbits, so the lengths of its cycles give the exponents
in the local determinant even at ramified primes.
-/

@[expose] public section

namespace ArithmeticJets.ArtinFactors

open MulAction NumberField IsDedekindDomain
open scoped Pointwise

noncomputable section

variable {G Ω : Type} [Group G] [MulAction G Ω]

/-- The action on complex functions by inverse substitution. -/
def permRep (G Ω : Type) [Group G] [MulAction G Ω] : Representation ℂ G (Ω → ℂ) where
  toFun g := LinearMap.funLeft ℂ ℂ (fun x : Ω ↦ g⁻¹ • x)
  map_one' := by ext f x; change f ((1 : G)⁻¹ • x) = f x; simp
  map_mul' g h := by
    ext f x
    change f ((g * h)⁻¹ • x) = f (h⁻¹ • g⁻¹ • x)
    rw [mul_inv_rev, mul_smul]

/-- Pullback identifies functions on orbits with invariant functions. -/
def orbitInv (I : Subgroup G) :
    (orbitRel.Quotient I Ω → ℂ) ≃ₗ[ℂ]
      Representation.invariants ((permRep G Ω).comp I.subtype) where
  toFun f := ⟨fun x ↦ f (Quotient.mk _ x), by
    intro i
    funext x
    exact congrArg f (orbitRel.Quotient.quotient_smul_eq (g := i⁻¹) (a := x))⟩
  invFun v := Quotient.lift v.val (by
    rintro a b ⟨i, rfl⟩
    have h := congrFun (v.property (i⁻¹ : I)) b
    change v.val (((↑(i⁻¹ : I) : G))⁻¹ • b) = v.val b at h
    rw [Subgroup.coe_inv, inv_inv] at h
    exact h)
  left_inv f := by funext o; exact Quotient.inductionOn o (fun _ ↦ rfl)
  right_inv v := by rfl
  map_add' f g := rfl
  map_smul' c f := rfl

/-- An element normalizing the subgroup induces a permutation of its orbits. -/
def orbPerm (I : Subgroup G) (σ : G) (hσ : σ ∈ Subgroup.normalizer I) :
    Equiv.Perm (orbitRel.Quotient I Ω) :=
  Quotient.congr (MulAction.toPerm σ) (by
    intro a b
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨⟨σ * i.val * σ⁻¹, (Subgroup.mem_normalizer_iff.mp hσ _).mp i.property⟩, ?_⟩
      change (σ * i.val * σ⁻¹) • (σ • b) = σ • (i.val • b)
      simp [mul_smul]
    · rintro ⟨i, hi⟩
      refine ⟨⟨σ⁻¹ * i.val * σ, (Subgroup.mem_normalizer_iff''.mp hσ _).mp i.property⟩, ?_⟩
      change i.val • (σ • b) = σ • a at hi
      change (σ⁻¹ * i.val * σ) • b = a
      rw [mul_smul, mul_smul, hi, inv_smul_smul])

/-- The product indexed by cycles, with one term for each fixed point as well. -/
def cycleProduct {α : Type} (τ : Equiv.Perm α) (z : ℂ) : ℂ :=
  ∏ᶠ k : Quotient (Equiv.Perm.SameCycle.setoid τ),
    (1 - z ^ Nat.card {i // Quotient.mk (Equiv.Perm.SameCycle.setoid τ) i = k})

/-- The restricted determinant depends only on the permutation of subgroup orbits. -/
theorem det_orbit_action [Finite Ω] (I : Subgroup G) (σ : G)
    (hσ : σ ∈ Subgroup.normalizer I)
    (A : Module.End ℂ (Representation.invariants ((permRep G Ω).comp I.subtype)))
    (hA : ∀ x, (A x : Ω → ℂ) = permRep G Ω σ x) (z : ℂ) :
    LinearMap.det (1 - z • A) = cycleProduct (orbPerm (Ω := Ω) I σ hσ) z := by
  let e := orbitInv (Ω := Ω) I
  let τ := orbPerm (Ω := Ω) I σ hσ
  let B := (LinearEquiv.funCongrLeft ℂ ℂ τ.symm).toLinearMap
  have he (f : orbitRel.Quotient I Ω → ℂ) : A (e f) = e (B f) := by
    apply Subtype.ext
    rw [hA]
    rfl
  have hb (f : orbitRel.Quotient I Ω → ℂ) (i) : B f (τ i) = f i :=
    congrArg f (τ.symm_apply_apply i)
  unfold cycleProduct
  rw [← det_cycle_product τ B hb, ← LinearMap.det_conj (1 - z • A) e.symm]
  congr 1
  apply LinearMap.ext
  intro f
  apply e.injective
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_symm,
    LinearEquiv.apply_symm_apply, LinearMap.sub_apply, one_apply_eq_self,
    LinearMap.smul_apply, he, map_sub, map_smul]

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- Every local factor of a permutation representation is a Frobenius cycle product. -/
theorem IsEulerFactor.permutation [IsGalois K L] {X : Type} [Finite X]
    [MulAction (L ≃ₐ[K] L) X]
    {v : HeightOneSpectrum (𝓞 K)} {P : ℂ → ℂ}
    (h : IsEulerFactor (permRep (L ≃ₐ[K] L) X) v P) :
    ∃ Q : Ideal (𝓞 L), Q.IsPrime ∧ Q.comap (algebraMap (𝓞 K) (𝓞 L)) = v.asIdeal ∧
      ∃ σ : L ≃ₐ[K] L, IsFrobeniusAt v σ Q ∧
        ∃ hσ : σ ∈ Subgroup.normalizer (Q.inertia (L ≃ₐ[K] L)),
          P = cycleProduct (orbPerm (Ω := X) _ σ hσ) := by
  obtain ⟨Q, hQ, hq, σ, hs, A, ha, hp⟩ := h
  have hs' : IsArithFrobAt (𝓞 K) σ Q := by
    intro x
    rw [Ideal.under, hq]
    exact hs x
  have hmap := Ideal.inertia_smul σ Q
  rw [MulAction.mem_stabilizer_iff.mp hs'.mem_stabilizer] at hmap
  have hn := Subgroup.mem_normalizer_iff_map_conj_eq.mpr hmap.symm
  exact ⟨Q, hQ, hq, σ, hs, hn, funext fun z ↦
    (hp z).trans (det_orbit_action (Ω := X) _ σ hn A ha z)⟩

end

end ArithmeticJets.ArtinFactors
