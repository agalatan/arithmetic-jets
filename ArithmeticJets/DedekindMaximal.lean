module

public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Dedekind quotients for maximal subfields

The coefficient of each norm is invariant under field isomorphism. Consequently
one can embed both fields in a fixed algebraic closure and test only inclusions
with no intermediate field.
-/

@[expose] public section

namespace ArithmeticJets.DedekindMaximal

open NumberField Ideal IntermediateField Module

variable {F K : Type*} [Field F] [NumberField F] [Field K] [NumberField K]

/-- Transport the whole norm fibre, including the zero ideal at norm zero. -/
theorem ideal_count_eq (e : F ≃+* K) (n : ℕ) :
    Nat.card {I : Ideal (𝓞 F) // absNorm I = n} =
      Nat.card {J : Ideal (𝓞 K) // absNorm J = n} := by
  let f := RingOfIntegers.mapRingEquiv e
  let E := (relIsoOfBijective f f.bijective).symm.toEquiv
  apply Nat.card_congr
  refine E.subtypeEquiv fun I ↦ ?_
  have h : absNorm I = absNorm (E I) := by
    rw [absNorm_apply, absNorm_apply]
    exact Nat.card_congr (Ideal.quotientEquiv I (E I) f rfl).toEquiv
  exact h.congr_left

/-- This is equality of Mathlib's L-series functions at all complex arguments. -/
theorem zeta_eq (e : F ≃+* K) : dedekindZeta F = dedekindZeta K := by
  funext s
  unfold dedekindZeta
  simp_rw [ideal_count_eq e]

abbrev SubfieldQ := IntermediateField ℚ (AlgebraicClosure ℚ)

/-- The factor is only required to agree on the half-plane of absolute convergence. -/
def Factor (A B : Type) [Field A] [NumberField A] [Field B] [NumberField B] : Prop :=
  ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
    ∀ s : ℂ, 1 < s.re → g s * dedekindZeta A s = dedekindZeta B s

/-- A cover means strict inclusion with no field strictly between its endpoints. -/
def MaximalTest : Prop :=
  ∀ (A B : SubfieldQ) [NumberField A] [NumberField B], A ⋖ B → Factor A B

theorem degree_lt {A B : SubfieldQ} [NumberField B] (h : A < B) :
    finrank ℚ A < finrank ℚ B :=
  lt_of_not_ge fun hle ↦ h.ne (eq_of_le_of_finrank_le h.le hle)

theorem factor_of_le (test : MaximalTest) (A B : SubfieldQ)
    [NumberField A] [NumberField B] (h : A ≤ B) : Factor A B := by
  rcases h.eq_or_lt with he | hlt
  · subst B
    exact ⟨fun _ ↦ 1, differentiable_const 1, fun s _ ↦ one_mul _⟩
  by_cases mid : ∃ C : SubfieldQ, A < C ∧ C < B
  · obtain ⟨C, h₁, h₂⟩ := mid
    let : FiniteDimensional ℚ C :=
      FiniteDimensional.of_injective (inclusion h₂.le).toLinearMap (inclusion_injective h₂.le)
    let : NumberField C := ⟨⟩
    have d₁ := degree_lt h₁
    have d₂ := degree_lt h₂
    obtain ⟨g, hg, eg⟩ := factor_of_le test A C h₁.le
    obtain ⟨f, hf, ef⟩ := factor_of_le test C B h₂.le
    refine ⟨fun s ↦ f s * g s, hf.mul hg, fun s hs ↦ ?_⟩
    rw [mul_assoc, eg s hs, ef s hs]
  · exact test A B ⟨hlt, fun C h₁ h₂ ↦ mid ⟨C, h₁, h₂⟩⟩
termination_by finrank ℚ B - finrank ℚ A
decreasing_by all_goals omega

/-- The quotient clause of the archived statement, with the original field quantifiers. -/
theorem quotient_iff_maximal :
    (∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K],
      ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
        ∀ s : ℂ, 1 < s.re → g s * dedekindZeta k s = dedekindZeta K s) ↔ MaximalTest := by
  constructor
  · intro h A B _ _ hAB
    let : Algebra A B := (inclusion hAB.le).toRingHom.toAlgebra
    exact h A B
  · intro test k K _ _ _ _ _
    let j : K →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
    let i := j.comp (algebraMap k K).toRatAlgHom
    let : NumberField i.fieldRange := of_ringEquiv k _ i.equivFieldRange.toRingEquiv
    let : NumberField j.fieldRange := of_ringEquiv K _ j.equivFieldRange.toRingEquiv
    have h : i.fieldRange ≤ j.fieldRange := by
      rintro _ ⟨x, rfl⟩
      exact ⟨algebraMap k K x, rfl⟩
    rw [zeta_eq i.equivFieldRange.toRingEquiv, zeta_eq j.equivFieldRange.toRingEquiv]
    exact factor_of_le test _ _ h

end ArithmeticJets.DedekindMaximal
