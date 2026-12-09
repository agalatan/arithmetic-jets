module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic

/-!
# Archimedean factors after a field extension

Counting each infinite place with its multiplicity amounts to counting complex embeddings.
Every embedding of the base field extends in as many ways as the relative degree.
-/

@[expose] public section

set_option autoImplicit false

namespace ArithmeticJets.DifferenceHeight

open NumberField Module

/-- The multiplicity at infinity counts complex embeddings inducing the place. -/
theorem infinite_part_eq_prod_embeddings {ι K : Type} [Field K] [NumberField K]
    (x : ι → K) :
    (∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult) = ∏ φ : K →+* ℂ, ⨆ i, ‖φ (x i)‖ := by
  classical
  have h := Finset.prod_fiberwise' Finset.univ InfinitePlace.mk
    (fun v : InfinitePlace K ↦ ⨆ i, v (x i))
  simp only [Finset.prod_const, InfinitePlace.card_filter_mk_eq, InfinitePlace.apply] at h
  exact h

/-- Extending scalars raises the archimedean factor of projective height to the relative degree. -/
theorem infinite_part_map {ι K L : Type} [Finite ι] [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] (x : ι → K) :
    (∏ v : InfinitePlace L, (⨆ i, v (algebraMap K L (x i))) ^ v.mult) =
      (∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult) ^ finrank K L := by
  classical
  let ρ (φ : L →+* ℂ) := φ.comp (algebraMap K L)
  have hc (ψ : K →+* ℂ) : Fintype.card {φ // ρ φ = ψ} = finrank K L := by
    let : Algebra K ℂ := ψ.toAlgebra
    let e : {φ // ρ φ = ψ} ≃ (L →ₐ[K] ℂ) := {
      toFun := fun φ ↦ ⟨φ.1, fun a ↦ DFunLike.congr_fun φ.2 a⟩
      invFun := fun f ↦ ⟨f.toRingHom, RingHom.ext f.commutes⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
    exact (Fintype.card_congr e).trans (AlgHom.card K L ℂ)
  have h := Fintype.prod_fiberwise' ρ (fun ψ ↦ ⨆ i, ‖ψ (x i)‖)
  simp only [Finset.prod_const, Finset.card_univ, hc, Finset.prod_pow] at h
  rw [infinite_part_eq_prod_embeddings, infinite_part_eq_prod_embeddings]
  exact h.symm

end ArithmeticJets.DifferenceHeight
