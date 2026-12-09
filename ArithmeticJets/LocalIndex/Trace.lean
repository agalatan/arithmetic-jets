module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.Ideal.Over

/-!
# Reduction of the integral trace form

After reduction to a residue field the trace form is the Gram matrix of the reduced
embeddings. Its rank is therefore bounded by the number of distinct reduced rows.
-/

@[expose] public section

noncomputable section

open NumberField Module Matrix
open scoped nonZeroDivisors

namespace ArithmeticJets.TraceRank

/-- A rank-size identity block survives extension of scalars. -/
theorem rank_le_map {ι F E : Type*} [Fintype ι] [Field F] [Field E]
    (f : F →+* E) (M : Matrix ι ι F) : M.rank ≤ (M.map f).rank := by
  classical
  obtain ⟨V, U, e, _, _, h⟩ := M.exists_rank_normal_form
  let i : Fin M.rank → ι := fun j ↦ e.symm (Sum.inl j)
  have he : ((V * M * U).map f).submatrix i i = 1 := by
    rw [h]
    ext x y
    simp [i, Matrix.one_apply, apply_ite f]
  have hr := Matrix.rank_submatrix_le ((V * M * U).map f) i i
  rw [he, Matrix.rank_one, Fintype.card_fin, Matrix.map_mul, Matrix.map_mul] at hr
  exact hr.trans ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _))

/-- The rank of a Gram matrix is at most the number of distinct rows. -/
theorem gram_rank_le {ι κ F : Type*} [Fintype ι] [Fintype κ] [Field F]
    (B : Matrix κ ι F) : (Bᵀ * B).rank ≤ (Set.range B.row).ncard := by
  refine (Matrix.rank_mul_le_right _ _).trans ?_
  rw [Matrix.rank_eq_finrank_span_row]
  exact finrank_span_le_ncard _ (Set.finite_range _)

variable (K : Type*) [Field K] [NumberField K]
variable {E : Type*} [Field E] [Algebra ℚ E] [IsAlgClosed E]

/-- Integral version of the sum-of-embeddings formula for the field trace. -/
theorem integral_trace_eq (x : 𝓞 K) :
    (Algebra.trace ℤ (𝓞 K) x : 𝓞 E) =
      ∑ σ : K →ₐ[ℚ] E, RingOfIntegers.mapRingHom σ.toRingHom x := by
  apply RingOfIntegers.coe_injective
  rw [map_intCast, map_sum]
  have h := trace_eq_sum_embeddings (K := ℚ) E (x := algebraMap (𝓞 K) K x)
  rw [Algebra.trace_localization ℤ (nonZeroDivisors ℤ), eq_intCast,
    map_intCast] at h
  exact h

variable {k : Type*} [Field k]

/-- The row of an embedding records its reduced values on the integral basis. -/
def reducedRows {L : Type*} [CommRing L] (ρ : 𝓞 E →+* L) :
    Matrix (K →ₐ[ℚ] E) (Free.ChooseBasisIndex ℤ (𝓞 K)) L :=
  Matrix.of fun σ i ↦ ρ (RingOfIntegers.mapRingHom σ.toRingHom (RingOfIntegers.basis K i))

/-- Reduction of the integral trace matrix is the Gram matrix of the reduced rows. -/
theorem trace_gram (ρ : 𝓞 E →+* k) :
    (Algebra.traceMatrix ℤ (RingOfIntegers.basis K)).map (algebraMap ℤ k) =
      (reducedRows K ρ)ᵀ * reducedRows K ρ := by
  ext i j
  simp only [Matrix.map_apply, Algebra.traceMatrix_apply, Algebra.traceForm_apply,
    Matrix.mul_apply, Matrix.transpose_apply, reducedRows, Matrix.of_apply]
  simpa only [map_intCast, map_sum, map_mul, eq_intCast] using
    congrArg ρ (integral_trace_eq K (E := E) (RingOfIntegers.basis K i * RingOfIntegers.basis K j))

/-- A reduction of the algebraic integers into any field of characteristic `p` suffices. -/
theorem trace_rank_le (p : ℕ) [Fact p.Prime] [CharP k p] (ρ : 𝓞 E →+* k) :
    ((Algebra.traceMatrix ℤ (RingOfIntegers.basis K)).map (algebraMap ℤ (ZMod p))).rank ≤
      (Set.range (reducedRows K ρ).row).ncard := by
  refine (rank_le_map (ZMod.castHom (dvd_refl p) k) _).trans ?_
  have h : (ZMod.castHom (dvd_refl p) k) ∘ (algebraMap ℤ (ZMod p)) =
      algebraMap ℤ k := by ext z; simp
  rw [Matrix.map_map, h, trace_gram K ρ]
  exact gram_rank_le _

/-- Specialization to reduction at a maximal ideal above the rational prime. -/
theorem trace_rank_le_mod_prime (p : ℕ) [hp : Fact p.Prime]
    (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsMaximal] [Q.LiesOver (Ideal.span {(p : ℤ)})] :
    ((Algebra.traceMatrix ℤ (RingOfIntegers.basis K)).map (algebraMap ℤ (ZMod p))).rank ≤
      (Set.range (reducedRows K (Ideal.Quotient.mk Q)).row).ncard := by
  let := Ideal.Quotient.field Q
  have hc : CharP (𝓞 (AlgebraicClosure ℚ) ⧸ Q) p := by
    apply (CharP.charP_iff_prime_eq_zero hp.out).mpr
    rw [← map_natCast (Ideal.Quotient.mk Q), Ideal.Quotient.eq_zero_iff_mem]
    simpa using (Ideal.mem_of_liesOver Q (Ideal.span {(p : ℤ)}) (p : ℤ)).mp
      (Ideal.subset_span (Set.mem_singleton _))
  exact trace_rank_le K p (Ideal.Quotient.mk Q)

end ArithmeticJets.TraceRank
