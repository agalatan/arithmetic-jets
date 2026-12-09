module

public import Mathlib.FieldTheory.Galois.IsGaloisGroup
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.Frobenius
public import Mathlib.Analysis.Complex.Basic

/-!
# Local Artin Euler factors

For a prime above a given finite place, arithmetic Frobenius stabilizes the prime, so
it normalizes inertia and acts on the inertia-fixed subspace. The determinant of this
restricted action gives the local factor, including at ramified primes.
-/

@[expose] public section

noncomputable section

namespace ArithmeticJets.ArtinFactors

open NumberField IsDedekindDomain
open scoped Pointwise

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  {V : Type} [AddCommGroup V] [Module ℂ V]

/-- The subspace fixed by the inertia group of a prime of the upper field. -/
def inertiaInvariants (ρ : Representation ℂ (L ≃ₐ[K] L) V) (Q : Ideal (𝓞 L)) :
    Submodule ℂ V :=
  Representation.invariants (ρ.comp (Q.inertia (L ≃ₐ[K] L)).subtype)

/-- Arithmetic Frobenius acts by the residue-field cardinality power modulo `Q`. -/
def IsFrobeniusAt (v : HeightOneSpectrum (𝓞 K)) (σ : L ≃ₐ[K] L) (Q : Ideal (𝓞 L)) : Prop :=
  ∀ x : 𝓞 L, σ • x - x ^ Nat.card (𝓞 K ⧸ v.asIdeal) ∈ Q

/-- A determinant factor with a prime, Frobenius lift, and restricted endomorphism as witnesses. -/
def IsEulerFactor (ρ : Representation ℂ (L ≃ₐ[K] L) V) (v : HeightOneSpectrum (𝓞 K))
    (P : ℂ → ℂ) : Prop :=
  ∃ Q : Ideal (𝓞 L), Q.IsPrime ∧ Q.comap (algebraMap (𝓞 K) (𝓞 L)) = v.asIdeal ∧
    ∃ σ : L ≃ₐ[K] L, IsFrobeniusAt v σ Q ∧
      ∃ A : Module.End ℂ (inertiaInvariants ρ Q),
        (∀ x : inertiaInvariants ρ Q, (A x : V) = ρ σ x) ∧
        ∀ z : ℂ, P z = LinearMap.det (1 - z • A)

omit [NumberField K] [NumberField L] in
/-- Every element of the decomposition group preserves the inertia-fixed subspace. -/
theorem map_inertiaInvariants (ρ : Representation ℂ (L ≃ₐ[K] L) V) {Q : Ideal (𝓞 L)}
    {σ : L ≃ₐ[K] L} (hσ : σ ∈ MulAction.stabilizer (L ≃ₐ[K] L) Q) (x : V)
    (hx : x ∈ inertiaInvariants ρ Q) : ρ σ x ∈ inertiaInvariants ρ Q := by
  intro u
  have hmap := Ideal.inertia_smul σ Q
  rw [MulAction.mem_stabilizer_iff.mp hσ] at hmap
  have hu : u.val ∈ (Q.inertia (L ≃ₐ[K] L)).map (MulAut.conj σ) := by
    rw [← hmap]
    exact u.property
  obtain ⟨g, hg, heq⟩ := hu
  change σ * g * σ⁻¹ = u.val at heq
  have hgx : ρ g x = x := hx ⟨g, hg⟩
  change ρ u.val (ρ σ x) = ρ σ x
  rw [← mul_apply_eq_comp, ← map_mul, ← heq, inv_mul_cancel_right,
    map_mul, mul_apply_eq_comp, hgx]

/-- The local existence clause of Artin holomorphy holds for every complex representation. -/
theorem exists_eulerFactor [IsGalois K L] (ρ : Representation ℂ (L ≃ₐ[K] L) V)
    (v : HeightOneSpectrum (𝓞 K)) : ∃ P : ℂ → ℂ, IsEulerFactor ρ v P := by
  obtain ⟨Q, hQ, hQv⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) v.asIdeal
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) (L ≃ₐ[K] L) Q
  let A : Module.End ℂ (inertiaInvariants ρ Q) :=
    (ρ σ).restrict (map_inertiaInvariants ρ hσ.mem_stabilizer)
  refine ⟨fun z ↦ LinearMap.det (1 - z • A), Q, hQ.isPrime, hQv.over.symm, σ,
    ?_, A, fun _ ↦ rfl, fun _ ↦ rfl⟩
  intro x
  rw [hQv.over]
  exact hσ x

end ArithmeticJets.ArtinFactors
