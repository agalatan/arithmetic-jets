module

public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Multiset

/-!
# Permutation indices and invariant maps

An invariant map takes at most one value per cycle, counting each fixed point as a cycle.
-/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ClassGroupsAndFields.CountingFields

open Equiv Equiv.Perm Finset

variable {ι α : Type*} [Fintype ι] [DecidableEq ι]

/-- Every nonidentity permutation contributes a positive cycle index. -/
theorem perm_index_pos {σ : Perm ι} (hσ : σ ≠ 1) :
    0 < (σ.cycleType.map (· - 1)).sum := by
  obtain ⟨n, hn⟩ := Multiset.card_pos_iff_exists_mem.mp (card_cycleType_pos.mpr hσ)
  have hmem : n - 1 ∈ σ.cycleType.map (· - 1) := Multiset.mem_map.mpr ⟨n, hn, rfl⟩
  exact lt_of_lt_of_le (Nat.sub_pos_of_lt (one_lt_of_mem_cycleType hn))
    (Multiset.le_sum_of_mem hmem)

/-- Each cycle of length `n` loses at least `n - 1` distinct values under an invariant map. -/
theorem card_image_add_perm_index_le [DecidableEq α] (σ : Perm ι) (f : ι → α)
    (hf : ∀ i, f (σ i) = f i) :
    (univ.image f).card + (σ.cycleType.map (· - 1)).sum ≤ Fintype.card ι := by
  have hs : (σ.support.image f).card ≤ σ.cycleFactorsFinset.card := by
    obtain ⟨u, hu, hinj, heq⟩ := exists_subset_injOn_image_eq_of_surjOn
      (f := f) (σ.support : Set ι) (σ.support.image f) (by
        rw [coe_image]
        exact Set.surjOn_image _ _)
    rw [← heq, card_image_of_injOn hinj]
    apply card_le_card_of_injOn σ.cycleOf
    · exact fun _ hi ↦ cycleOf_mem_cycleFactorsFinset_iff.mpr (hu hi)
    intro i hi j hj hij
    apply hinj hi hj
    have hc := (sameCycle_iff_cycleOf_eq_of_mem_support (hu hi) (hu hj)).mpr hij
    obtain ⟨n, rfl⟩ := hc.exists_nat_pow_eq
    clear hj hij hc
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', mul_apply, hf, ih]
  have hi : σ.cycleFactorsFinset.card + (σ.cycleType.map (· - 1)).sum = σ.support.card := by
    have hc : σ.cycleType.card = σ.cycleFactorsFinset.card := by simp [cycleType]
    rw [← hc, ← sum_cycleType]
    have hn : ∀ n ∈ σ.cycleType, 2 ≤ n := fun _ h ↦ two_le_of_mem_cycleType h
    revert hn
    induction σ.cycleType using Multiset.induction_on with
    | empty => simp
    | cons n s ih =>
      intro hn
      have h := hn n (Multiset.mem_cons_self _ _)
      have ht := ih fun m hm ↦ hn m (Multiset.mem_cons_of_mem hm)
      rw [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons]
      omega
  have hcard : (univ.image f).card ≤ (σ.support.image f).card + σ.supportᶜ.card := by
    rw [← Finset.union_compl σ.support, image_union]
    exact (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  have htotal := card_add_card_compl σ.support
  omega

end ClassGroupsAndFields.CountingFields
