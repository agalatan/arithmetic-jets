module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.Normal.Closure
public import Mathlib.FieldTheory.SeparableDegree
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.NumberTheory.NumberField.Basic

/-!
# A common field for residue embeddings

Take the compositum of the normal closures of the specified extensions and the
initial number field. Every embedding of each extension into the algebraic
closure then lands in this finite compositum. The resulting maximal count of
embeddings persists over arbitrary further extensions.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpMordellConjecture

open IntermediateField

/-- A single finite extension of the given number field realizes all embeddings
of each member of a finite family of finite extensions of the ground field. -/
theorem common_field {ι : Type} [Finite ι] (F E : Type) [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] (K : ι → Type) [∀ i, Field (K i)]
    [∀ i, Algebra F (K i)] [∀ i, Module.Finite F (K i)] :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra F M) (_ : Algebra E M)
      (_ : IsScalarTower F E M), ∀ i, Nat.card (K i →ₐ[F] M) = Module.finrank F (K i) := by
  let D (i : ι) := normalClosure F (K i) (AlgebraicClosure F)
  let M := normalClosure F E (AlgebraicClosure F) ⊔ ⨆ i, D i
  have hE : normalClosure F E (AlgebraicClosure F) ≤ M := le_sup_left
  let φ : E →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  let u : E →ₐ[F] M := φ.codRestrict M.toSubalgebra fun a ↦
    hE (φ.fieldRange_le_normalClosure ⟨a, rfl⟩)
  let : Algebra E M := u.toRingHom.toAlgebra
  have ht : IsScalarTower F E M := IsScalarTower.of_algebraMap_eq fun a ↦ (u.commutes a).symm
  refine ⟨M, inferInstance, NumberField.of_module_finite F M, inferInstance, inferInstance, ht, ?_⟩
  intro i
  have hi : D i ≤ M := (le_iSup D i).trans le_sup_right
  let e : (K i →ₐ[F] M) ≃ (K i →ₐ[F] AlgebraicClosure F) :=
    { toFun := M.val.comp
      invFun := fun f ↦ f.codRestrict M.toSubalgebra fun a ↦
        hi (f.fieldRange_le_normalClosure ⟨a, rfl⟩) }
  rw [Nat.card_congr e, ← Field.finSepDegree_eq_of_isAlgClosed F (K i) (AlgebraicClosure F),
    Field.finSepDegree_eq_finrank_of_isSeparable]

/-- Once an extension realizes the full degree in embeddings, every embedding
into any larger field descends to it. -/
theorem embeddings_descend {F K M L : Type} [Field F] [Field K] [Field M] [Field L]
    [Algebra F K] [Module.Finite F K] [Algebra F M] [Algebra F L] [Algebra M L]
    [IsScalarTower F M L] (h : Nat.card (K →ₐ[F] M) = Module.finrank F K) (f : K →ₐ[F] L) :
    ∃ e : K →ₐ[F] M, (IsScalarTower.toAlgHom F M L).comp e = f := by
  let u := IsScalarTower.toAlgHom F M L
  have hi : Function.Injective (fun e : K →ₐ[F] M ↦ u.comp e) := by
    intro e g he
    exact AlgHom.ext fun a ↦ u.injective (DFunLike.congr_fun he a)
  exact (hi.bijective_of_nat_card_le ((card_algHom_le_finrank F K L).trans_eq h.symm)).2 f

end SharpMordellConjecture
