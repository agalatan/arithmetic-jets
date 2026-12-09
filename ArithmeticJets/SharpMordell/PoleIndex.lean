module

public import ArithmeticJets.SharpMordell.GapCount

/-!
# Enumerating the first positive pole orders

Every gap occurs below twice the number of gaps. Removing zero and all gaps
from the interval through `2 * g + 1` leaves exactly `g + 1` positive orders.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpMordellConjecture

/-- The positive nongaps through `2 * g + 1` admit an enumeration without repetitions. -/
theorem pole_indices {G : Set ℕ} {g : ℕ} (hg : G.encard = g) (h0 : 0 ∉ G)
    (hadd : ∀ i j, i ∉ G → j ∉ G → i + j ∉ G) :
    ∃ e : Fin (g + 1) → ℕ, Function.Injective e ∧
      Set.range e = {k | 0 < k ∧ k ≤ 2 * g + 1 ∧ k ∉ G} := by
  have hsub : insert 0 G ⊆ {k : ℕ | k < 2 * g + 2} := by
    rintro k (rfl | hk)
    · exact Nat.succ_pos _
    · exact (gap_lt_twice_card hg hadd hk).trans (by omega)
  let S := {k : ℕ | k < 2 * g + 2} \ insert 0 G
  have hfin := Set.finite_of_encard_eq_coe hg
  have hs : S.Finite := (Set.finite_of_encard_eq_coe (Set.Nat.encard_range _)).sdiff
  let : Fintype S := hs.fintype
  have hc : Fintype.card S = g + 1 := by
    rw [Set.fintypeCard_eq_ncard, Set.ncard_sdiff hsub (hfin.insert 0),
      Set.ncard_insert_of_notMem h0 hfin, Set.ncard_def, Set.Nat.encard_range,
      Set.ncard_def, hg, ENat.toNat_natCast, ENat.toNat_natCast]
    omega
  let e := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨Subtype.val ∘ e, Subtype.val_injective.comp e.injective, ?_⟩
  rw [e.surjective.range_comp, Subtype.range_val]
  ext k
  simp only [S, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_insert_iff, not_or,
    Nat.lt_succ_iff, ← Nat.pos_iff_ne_zero]
  exact and_left_comm

end SharpMordellConjecture
