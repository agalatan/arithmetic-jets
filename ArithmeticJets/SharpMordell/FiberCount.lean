module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Counting the points above a finite support

An injective enumeration of the entire inverse image restricts to a bijection on each
fiber. This also handles empty fibers and requires no separate positivity hypothesis.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpMordellConjecture

/-- Count a finite inverse image by summing the cardinalities of its fibers. -/
theorem count_fibers {X Y : Type*} {n : ℕ} (f : Fin n → Y) (p : Y → X) (s : Finset X)
    (d : X → ℕ) (hf : Function.Injective f) (hr : Set.range f = p ⁻¹' (s : Set X))
    (hd : ∀ x ∈ s, Nat.card {y // p y = x} = d x) : n = ∑ x ∈ s, d x := by
  classical
  have hm : Set.MapsTo (p ∘ f) (Finset.univ : Finset (Fin n)) s := by
    intro i _
    change f i ∈ p ⁻¹' (s : Set X)
    rw [← hr]
    exact ⟨i, rfl⟩
  calc
    n = (Finset.univ : Finset (Fin n)).card := by simp
    _ = ∑ x ∈ s, (Finset.univ.filter fun i ↦ p (f i) = x).card :=
      Finset.card_eq_sum_card_fiberwise hm
    _ = ∑ x ∈ s, d x := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      let g : {i // p (f i) = x} → {y // p y = x} := fun i ↦ ⟨f i, i.property⟩
      have hg : Function.Bijective g := by
        refine ⟨fun i j h ↦ Subtype.ext (hf (congrArg Subtype.val h)), ?_⟩
        rintro ⟨y, hy⟩
        have hmem : y ∈ Set.range f := by
          rw [hr, Set.mem_preimage, hy]
          exact hx
        obtain ⟨i, rfl⟩ := hmem
        exact ⟨⟨i, hy⟩, rfl⟩
      rw [← hd x hx, ← Nat.card_congr (Equiv.ofBijective g hg), Nat.card_eq_fintype_card,
        Fintype.card_subtype]

end SharpMordellConjecture
