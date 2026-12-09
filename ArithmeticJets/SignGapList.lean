-- ArithmeticJets/SignGapList.lean
module

public import ArithmeticJets.SkolemWindow

/-! # Two positivity decisions from the initial list alone -/

@[expose] public section
namespace ArithmeticJets.SignGap

open Filter ArithmeticJets.ExplicitBounds

/-- Under the spectral promise, neither decision requires generating a new term. -/
def zeroInitial (p : List ℤ × List ℤ) : Bool := p.2.all (· == 0)

theorem zeroInitial_primrec : Primrec zeroInitial :=
  Primrec.list_all Primrec.snd (Primrec.beq.comp₂ .right (.const 0))

/-- The two tests agree even for repeated roots and empty inputs. -/
theorem zeroInitial_correct (a init : List ℤ) (hlen : init.length = a.length)
    (h0 : (recurrenceCharPoly a.get).coeff 0 ≠ 0) (hp : NoPositive (characteristic a.get)) :
    (zeroInitial (a, init) = true ↔ ∀ n, 0 ≤ listRecurrence a init n) ∧
    (zeroInitial (a, init) = true ↔ ∀ᶠ n in atTop, 0 ≤ listRecurrence a init n) := by
  have h := list_linear a init hlen
  have hi (i : ℕ) (hi : i < init.length) : listRecurrence a init i = init[i] := by
    rw [listRecurrence_initial a init hlen i (by omega), List.getD_eq_getElem _ _ hi]
  have early (he : zeroInitial (a, init) = true) (n : ℕ) : 0 ≤ listRecurrence a init n := by
    refine (zero_block h h0 0 ?_ n).ge
    intro i hidx
    rw [zero_add, hi i (by omega)]
    exact beq_iff_eq.mp (List.all_eq_true.mp he _ (List.getElem_mem _))
  have late (hl : ∀ᶠ n in atTop, 0 ≤ listRecurrence a init n) : zeroInitial (a, init) = true := by
    obtain ⟨B, hw⟩ := uniform_window h0 hp
    obtain ⟨m, hm⟩ := eventually_atTop.mp hl
    have hz := hw _ h m (fun j _ ↦ hm _ (Nat.le_add_right _ _))
    apply List.all_eq_true.mpr
    intro x hx
    obtain ⟨i, hidx, rfl⟩ := List.mem_iff_getElem.mp hx
    exact beq_iff_eq.mpr ((hi i hidx).symm.trans (hz i))
  exact ⟨⟨early, fun h ↦ late (Eventually.of_forall h)⟩,
    ⟨fun h ↦ Eventually.of_forall (early h), late⟩⟩

end ArithmeticJets.SignGap
