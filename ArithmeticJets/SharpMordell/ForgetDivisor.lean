module

public import ArithmeticJets.SharpMordell.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Forgetting divisor constraints

The finite linear combinations in a divisor disc give the span witnesses of
an ordinary disc. For the unit ideal the quotient has dimension zero, so every
ordinary disc also satisfies the empty list of evaluation bounds.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpMordellConjecture

open Arithmetic.MilnorWood Module
open scoped LaurentSeries

variable {F : Type} [Field F] {g : ℕ} {A : Subalgebra F F⸨X⸩}

section Disc

variable {E : Type} [Field E] [Algebra F E] {n : ℕ} {v : AbsoluteValue E ℝ}
  {ι : A →ₐ[F] E⸨X⸩} {μ : E}

/-- A divisor disc gives an ordinary disc with the same scaling factor. -/
theorem disc_of_divisor_disc {χ : Fin n → A →ₐ[F] E} (hd : IsDivisorDisc g χ v ι μ) :
    IsDisc g v ι μ := by
  refine ⟨hd.1, hd.2.1, fun k hk ↦ ?_⟩
  obtain ⟨c, f, he, ho, hl, hv, -⟩ := hd.2.2 k hk
  exact ⟨f, Finsupp.mem_span_range_iff_exists_finsupp.mpr ⟨c, he.symm⟩, ho, hl, hv⟩

/-- An empty family of characters imposes no extra conditions on a disc. -/
theorem divisor_disc_of_empty [IsEmpty (Fin n)] (χ : Fin n → A →ₐ[F] E) (hd : IsDisc g v ι μ) :
    IsDivisorDisc g χ v ι μ := by
  refine ⟨hd.1, hd.2.1, fun k hk ↦ ?_⟩
  obtain ⟨f, hf, ho, hl, hv⟩ := hd.2.2 k hk
  obtain ⟨c, he⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hf
  exact ⟨c, f, he.symm, ho, hl, hv, fun i ↦ isEmptyElim i⟩

end Disc

/-- Forgetting the divisor preserves the field, all local witnesses and the height bound. -/
theorem height_of_divisor {I : Ideal A} {h : ℝ} (hd : DivisorHeightLe g I h) :
    HeightLe g A h := by
  obtain ⟨E, fE, nf, alg, χ, μ, ν, -, -, hi, hf, hs, hb⟩ := hd
  refine ⟨E, fE, nf, alg, μ, ν, ?_, ?_, hs, hb⟩
  · intro v
    obtain ⟨ι, hd⟩ := hi v
    exact ⟨ι, disc_of_divisor_disc hd⟩
  · intro v
    obtain ⟨ι, hd⟩ := hf v
    exact ⟨ι, disc_of_divisor_disc hd⟩

/-- The empty divisor and the ordinary pointed height have exactly the same bounds. -/
theorem divisor_height_top_iff {h : ℝ} :
    DivisorHeightLe g (⊤ : Ideal A) h ↔ HeightLe g A h := by
  refine ⟨height_of_divisor, fun hd ↦ ?_⟩
  obtain ⟨E, fE, nf, alg, μ, ν, hi, hf, hs, hb⟩ := hd
  have : Subsingleton (A ⧸ (⊤ : Ideal A)) := Ideal.Quotient.subsingleton_iff.mpr rfl
  have : IsEmpty (Fin (finrank F (A ⧸ (⊤ : Ideal A)))) := by
    rw [Module.finrank_eq_zero_of_subsingleton]
    infer_instance
  let χ : Fin (finrank F (A ⧸ (⊤ : Ideal A))) → A →ₐ[F] E := isEmptyElim
  refine ⟨E, fE, nf, alg, χ, μ, ν, fun i ↦ isEmptyElim i, fun i ↦ isEmptyElim i, ?_, ?_, hs, hb⟩
  · intro v
    obtain ⟨ι, hd⟩ := hi v
    exact ⟨ι, divisor_disc_of_empty χ hd⟩
  · intro v
    obtain ⟨ι, hd⟩ := hf v
    exact ⟨ι, divisor_disc_of_empty χ hd⟩

end SharpMordellConjecture
