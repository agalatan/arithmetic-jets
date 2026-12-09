module

public import ArithmeticJets.PrimrecInt
public import ArithmeticJets.SkolemPeriod
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.List.GetD

/-!
# Primitive recursive evaluation of integer linear recurrences

The coefficient list fixes the dimension. A shorter initial list supplies zeros at missing
coordinates, and entries beyond the dimension never enter the recurrence. The list transition
below respects these conventions even at the first step.
-/

@[expose] public section

namespace ArithmeticJets.ExplicitBounds

/-- The list presentation of the Skolem sequence, with the first coefficient acting on
the most recent state entry. -/
def recSeqList (c u0 : List ℤ) (k : ℕ) : ℤ :=
  recSeq c.length (fun i ↦ c.get i) (fun i ↦ u0.getD i 0) k

/-- Read the first `n` entries of a state, padding with zeros. -/
def stateView (n : ℕ) (w : List ℤ) (i : Fin n) : ℤ := w.getD i 0

/-- The new final coordinate, evaluated in reverse chronological order. -/
def recDot (c w : List ℤ) : ℤ :=
  ((List.range c.length).map fun i ↦ c.getD i 0 * w.getD (c.length - (i + 1)) 0).sum

/-- A list transition that reads only the first `c.length` coordinates. -/
def recListStep (c w : List ℤ) : List ℤ :=
  (List.range c.length).map fun j ↦
    if j + 1 < c.length then w.getD (j + 1) 0 else recDot c w

theorem recDot_eq_sum (c w : List ℤ) :
    recDot c w = ∑ i : Fin c.length, c.get i * stateView c.length w (Fin.rev i) := by
  rw [recDot, ← Fin.sum_ofFn]
  congr 1
  apply List.ext_getElem (by simp)
  intro j hj _
  simp only [List.length_map, List.length_range] at hj
  rw [List.getElem_map, List.getElem_range, List.getElem_ofFn, List.getD_eq_getElem _ _ hj]
  rfl

/-- Projection to a fixed-size state intertwines the list and finite-vector transitions. -/
theorem stateView_semiconj (c : List ℤ) :
    Function.Semiconj (stateView c.length) (recListStep c) (recStep c.length c.get) := by
  intro w
  funext j
  have hj : j.val < (recListStep c w).length := by simp [recListStep]
  rw [stateView, List.getD_eq_getElem _ _ hj]
  simp only [recListStep, List.getElem_map, List.getElem_range, recStep, recDot_eq_sum]
  split <;> rfl

/-- Equality of the two evaluators for arbitrary input lengths and every iteration count. -/
theorem recSeqList_eq_iterate (c w : List ℤ) (k : ℕ) :
    recSeqList c w k = if 0 < c.length then ((recListStep c)^[k] w).getD 0 0 else 0 := by
  unfold recSeqList recSeq
  by_cases hn : 0 < c.length
  · rw [dite_eq_left hn, ite_eq_left hn]
    exact congrFun ((stateView_semiconj c).iterate_right k w).symm ⟨0, hn⟩
  · rw [dite_eq_right hn, ite_eq_right hn]

open Primrec

theorem primrec_int_list_sum : Primrec (List.sum : List ℤ → ℤ) := by
  refine (list_foldr (Primrec.id (α := List ℤ)) (.const 0)
    (primrec_int_add.comp (fst.comp snd) (snd.comp snd)).to₂).of_eq ?_
  intro l
  dsimp
  induction l <;> simp [*]

theorem primrec_recDot : Primrec₂ recDot := by
  have term : Primrec₂ fun (p : List ℤ × List ℤ) (i : ℕ) ↦
      p.1.getD i 0 * p.2.getD (p.1.length - (i + 1)) 0 :=
    primrec_int_mul.comp₂ ((list_getD 0).comp₂ (fst.comp₂ .left) .right)
      ((list_getD 0).comp₂ (snd.comp₂ .left)
        (nat_sub.comp₂ (list_length.comp₂ (fst.comp₂ .left)) (succ.comp₂ .right)))
  exact primrec_int_list_sum.comp (list_map (list_range.comp (list_length.comp fst)) term)

theorem primrec_recListStep : Primrec₂ recListStep := by
  have entry : Primrec₂ fun (p : List ℤ × List ℤ) (j : ℕ) ↦
      if j + 1 < p.1.length then p.2.getD (j + 1) 0 else recDot p.1 p.2 :=
    Primrec.ite (nat_lt.comp (succ.comp snd) (list_length.comp (fst.comp fst)))
      ((list_getD 0).comp (snd.comp fst) (succ.comp snd))
      (primrec_recDot.comp (fst.comp fst) (snd.comp fst))
  exact list_map (list_range.comp (list_length.comp fst)) entry

/-- Uniform primitive recursion in both lists and the requested time index. -/
theorem primrec_recSeqList :
    Primrec₂ fun (p : List ℤ × List ℤ) (k : ℕ) ↦ recSeqList p.1 p.2 k := by
  have orbit : Primrec fun q : (List ℤ × List ℤ) × ℕ ↦
      (recListStep q.1.1)^[q.2] q.1.2 :=
    nat_iterate snd (snd.comp fst) (primrec_recListStep.comp₂ (fst.comp₂ (fst.comp₂ .left)) .right)
  refine (Primrec.ite (nat_lt.comp (.const 0) (list_length.comp (fst.comp fst)))
    ((list_getD 0).comp orbit (.const 0)) (.const 0)).to₂.of_eq ?_
  exact fun p k ↦ (recSeqList_eq_iterate p.1 p.2 k).symm

end ArithmeticJets.ExplicitBounds
