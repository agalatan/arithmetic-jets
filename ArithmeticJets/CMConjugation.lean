module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.NumberTheory.NumberField.CMField

/-!
# Uniform conjugation for the torsion problem

A single element of the ambient field must realize complex conjugation simultaneously
under every embedding. For a root of unity we can use its inverse. For a number subfield,
we can transport the identity or the canonical CM involution through the inclusion.
-/

@[expose] public section

namespace ArithmeticJets.CMConjugation

open NumberField

variable {L : Type*} [Field L]

/-- The same witness realizes complex conjugation for all complex embeddings of `L`. -/
def IsCM (x : L) : Prop := ∃ y, ∀ e : L →+* ℂ, e y = starRingEnd ℂ (e x)

/-- Inversion conjugates a root of unity in every complex embedding. -/
theorem isCM_of_isOfFinOrder {ζ : L} (h : IsOfFinOrder ζ) : IsCM ζ := by
  obtain ⟨n, hn, hpow⟩ := h.exists_pow_eq_one
  refine ⟨ζ⁻¹, fun e ↦ ?_⟩
  rw [map_inv₀]
  exact Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one
    (by rw [← map_pow, hpow, map_one]) hn.ne')

/-- Conjugation on a totally real or CM field works in any ambient field. -/
theorem isCM_map {F : Type*} [Field F] [NumberField F] (i : F →+* L)
    (h : IsTotallyReal F ∨ IsCMField F) (x : F) : IsCM (i x) := by
  rcases h with h | h
  · refine ⟨i x, fun e ↦ ?_⟩
    have hr := IsTotallyReal.complexEmbedding_isReal (e.comp i)
    exact (DFunLike.congr_fun (ComplexEmbedding.isReal_iff.mp hr) x).symm
  · refine ⟨i (IsCMField.complexConj F x), fun e ↦ ?_⟩
    exact IsCMField.complexEmbedding_complexConj F (e.comp i) x

/-- The `CMFieldProperties` conjunct of the torsion conjecture over the algebraic closure. -/
theorem cmFieldProperties :
    (∀ ζ : AlgebraicClosure ℚ, IsOfFinOrder ζ → IsCM ζ) ∧
      ∀ (F : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField F],
        IsTotallyReal F ∨ IsCMField F → ∀ x ∈ F, IsCM x := by
  refine ⟨fun _ h ↦ isCM_of_isOfFinOrder h, ?_⟩
  intro F _ h x hx
  exact isCM_map (algebraMap F (AlgebraicClosure ℚ)) h ⟨x, hx⟩

end ArithmeticJets.CMConjugation
