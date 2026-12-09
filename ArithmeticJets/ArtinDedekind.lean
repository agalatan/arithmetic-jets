module

public import ArithmeticJets.ArtinQuotient
public import ArithmeticJets.DedekindMaximal
public import Mathlib.FieldTheory.Normal.Closure

/-!
# Artin holomorphy implies the Dedekind quotient clause

The two specifications below retain their original definitions. The proof embeds
the given extension into its finite normal closure over the given base. The
subfield quotient then transfers back along the embedding onto its image.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ArtinHolomorphy

namespace ArtinLSeries

noncomputable section

open NumberField IsDedekindDomain

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  {V : Type} [AddCommGroup V] [Module ℂ V]

def inertiaInvariants (ρ : Representation ℂ (L ≃ₐ[K] L) V) (Q : Ideal (𝓞 L)) :
    Submodule ℂ V :=
  Representation.invariants (ρ.comp (Q.inertia (L ≃ₐ[K] L)).subtype)

def IsFrobeniusAt (v : HeightOneSpectrum (𝓞 K)) (σ : L ≃ₐ[K] L) (Q : Ideal (𝓞 L)) : Prop :=
  ∀ x : 𝓞 L, σ • x - x ^ Nat.card (𝓞 K ⧸ v.asIdeal) ∈ Q

def IsEulerFactor (ρ : Representation ℂ (L ≃ₐ[K] L) V) (v : HeightOneSpectrum (𝓞 K))
    (P : ℂ → ℂ) : Prop :=
  ∃ Q : Ideal (𝓞 L), Q.IsPrime ∧ Q.comap (algebraMap (𝓞 K) (𝓞 L)) = v.asIdeal ∧
    ∃ σ : L ≃ₐ[K] L, IsFrobeniusAt v σ Q ∧
      ∃ A : Module.End ℂ (inertiaInvariants ρ Q),
        (∀ x : inertiaInvariants ρ Q, (A x : V) = ρ σ x) ∧
        ∀ z : ℂ, P z = LinearMap.det (1 - z • A)

def ArtinConjecture : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L] (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (L ≃ₐ[K] L) V), Nontrivial V →
    (∀ W : Submodule ℂ V, (∀ g, ∀ x ∈ W, ρ g x ∈ W) → W = ⊥ ∨ W = ⊤) →
    (∃ g, ρ g ≠ 1) →
    (∀ v : HeightOneSpectrum (𝓞 K), ∃ P : ℂ → ℂ, IsEulerFactor ρ v P) ∧
    ∀ P : HeightOneSpectrum (𝓞 K) → ℂ → ℂ, (∀ v, IsEulerFactor ρ v (P v)) →
      ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ ∀ s : ℂ, 1 < s.re →
        HasProd (fun v => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) (f s)

end

end ArtinLSeries

def Statement : Prop :=
  ArtinLSeries.ArtinConjecture

end ArtinHolomorphy

namespace DedekindConjecture

open NumberField

def Quotient : Prop :=
  ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K],
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      ∀ s : ℂ, 1 < s.re → g s * dedekindZeta k s = dedekindZeta K s

def Compositum : Prop :=
  ∀ (K M : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] [NumberField M]
    [NumberField ↥(K ⊔ M)] [NumberField ↥(K ⊓ M)],
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      ∀ s : ℂ, 1 < s.re →
        g s * (dedekindZeta K s * dedekindZeta M s) =
          dedekindZeta ↥(K ⊔ M) s * dedekindZeta ↥(K ⊓ M) s

def Statement : Prop := Quotient ∧ Compositum

end DedekindConjecture

namespace ArithmeticJets.ArtinFactors

open NumberField IntermediateField

/-- The irreducible hypothesis used for a single extension has exactly the archived scope. -/
theorem artin_statement_iff :
    ArtinHolomorphy.Statement ↔
      ∀ (k L : Type) [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]
        [IsGalois k L], IrreducibleCase k L := Iff.rfl

local instance closureField (k K : Type) [Field k] [NumberField k] [Field K]
    [NumberField K] [Algebra k K] : NumberField (normalClosure k K (AlgebraicClosure k)) :=
  NumberField.of_module_finite k _

/-- Only the Artin assertion for one normal closure is required for a given extension. -/
theorem quotient_of_normal_closure (k K : Type) [Field k] [NumberField k] [Field K]
    [NumberField K] [Algebra k K]
    (hirr : IrreducibleCase k (normalClosure k K (AlgebraicClosure k))) :
    DedekindMaximal.Factor k K := by
  let L := normalClosure k K (AlgebraicClosure k)
  let j : K →ₐ[k] L := (normalClosure.algHomEquiv k K (AlgebraicClosure k)).symm
    (IsAlgClosed.lift : K →ₐ[k] AlgebraicClosure k)
  have h := subfield_quotient_of_artin hirr j.fieldRange
  rw [← DedekindMaximal.zeta_eq j.equivFieldRange.toRingEquiv] at h
  exact h

/-- The full quotient clause follows from the archived Artin hypothesis. -/
theorem artin_imp_quotient (h : ArtinHolomorphy.Statement) : DedekindConjecture.Quotient := by
  intro k K _ _ _ _ _
  exact quotient_of_normal_closure k K (artin_statement_iff.mp h k _)

end ArithmeticJets.ArtinFactors
