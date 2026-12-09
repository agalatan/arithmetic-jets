module

public import ArithmeticJets.SharpMordell.ChangeCurve
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

/-!
# Enumerating the split support

A finite extension gives a finite inverse image of the marked support.
Choosing a section at each rational point of this inverse image gives a splitting.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpMordellConjecture

open Arithmetic Arithmetic.SmoothCurve AlgebraicGeometry CategoryTheory

/-- Rationality of the pulled-back support suffices to enumerate it by distinct sections. -/
theorem split_of_rational_support {F M : Type} [Field F] [NumberField F] [Field M]
    [NumberField M] [Algebra F M] {P : Pair F} {D : SmoothCurve M} {p : D.X ⟶ P.C.X}
    (hp : IsBaseChange p) (x : D.Point) (hx : p x.centre = P.x.centre)
    (hr : ∀ z : D.X, p z ∈ P.Δ → ∃ y : D.Point, y.centre = z) :
    ∃ n : ℕ, Nonempty (P.Split M n) := by
  classical
  have ha : AlgebraicGeometry.IsFinite
      (Spec.map (CommRingCat.ofHom (algebraMap F M))) := by
    rw [AlgebraicGeometry.IsFinite.SpecMap_iff]
    exact RingHom.finite_algebraMap.mpr (inferInstance : Module.Finite F M)
  unfold SmoothCurve.IsBaseChange at hp
  have : AlgebraicGeometry.IsFinite p := MorphismProperty.of_isPullback hp.flip ha
  let T := p ⁻¹' (P.Δ : Set P.C.X)
  have ht : T.Finite := p.finite_preimage P.Δ.finite_toSet
  let : Fintype T := ht.fintype
  let e := (Fintype.equivFin T).symm
  have h (i : Fin (Fintype.card T)) : ∃ y : D.Point, y.centre = (e i).1 :=
    hr (e i).1 (e i).2
  let y (i : Fin (Fintype.card T)) := (h i).choose
  have hy (i : Fin (Fintype.card T)) : (y i).centre = (e i).1 := (h i).choose_spec
  refine ⟨_, ⟨⟨D, p, x, y, hp, hx, ?_, ?_⟩⟩⟩
  · intro i j hij
    apply e.injective
    apply Subtype.ext
    rw [← hy i, ← hy j, hij]
  · ext z
    constructor
    · intro hz
      obtain ⟨i, hi⟩ := e.surjective (⟨z, hz⟩ : T)
      exact ⟨i, (hy i).trans (congrArg Subtype.val hi)⟩
    · rintro ⟨i, rfl⟩
      change (y i).centre ∈ T
      rw [hy]
      exact (e i).2

end SharpMordellConjecture
