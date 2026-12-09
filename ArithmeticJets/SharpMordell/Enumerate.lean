module

public import Mathlib.Data.Fintype.EquivFin

/-!
# Enumerating singleton fibers

A finite set of points whose fibers each consist of the centre of one
section can be indexed after base change without changing its size.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpMordellConjecture

/-- Index the preimage by distinct sections, including the case of empty support. -/
theorem enumerate_fibers {X Y Z : Type*} (p : Y → X) (centre : Z → Y)
    {s : Finset X} {n : ℕ} (hs : s.card = n)
    (hf : ∀ x ∈ s, ∃ q : Z, ∀ z, p z = x ↔ z = centre q) :
    ∃ y : Fin n → Z, Function.Injective y ∧
      p ⁻¹' (s : Set X) = Set.range (fun i ↦ centre (y i)) := by
  let e := (Finset.equivFinOfCardEq hs).symm
  have hex (i : Fin n) : ∃ q : Z, ∀ z, p z = (e i).val ↔ z = centre q :=
    hf _ (e i).property
  obtain ⟨y, hy⟩ := Classical.axiomOfChoice hex
  have hproj (i : Fin n) : p (centre (y i)) = (e i).val := (hy i _).mpr rfl
  refine ⟨y, ?_, ?_⟩
  · intro i j h
    apply e.injective
    apply Subtype.ext
    rw [← hproj i, ← hproj j, h]
  · ext z
    constructor
    · intro hz
      obtain ⟨i, hi⟩ := e.surjective ⟨p z, hz⟩
      exact ⟨i, ((hy i z).mp (congrArg Subtype.val hi.symm)).symm⟩
    · rintro ⟨i, rfl⟩
      change p (centre (y i)) ∈ s
      rw [hproj]
      exact (e i).property

end SharpMordellConjecture
