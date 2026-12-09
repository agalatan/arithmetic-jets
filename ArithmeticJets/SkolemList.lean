module

public import ArithmeticJets.SkolemEvaluator

/-!
# Relating the two list presentations of a linear recurrence

The positivity problem pairs coefficients with the state from left to right. The Skolem
evaluator uses the opposite order. Reversing the coefficients therefore lets the same
primitive recursive evaluator compute every term used by the positivity problem.
-/

@[expose] public section

namespace ArithmeticJets.ExplicitBounds

def IsLinearRecurrence {k : ℕ} (a : Fin k → ℤ) (u : ℕ → ℤ) : Prop :=
  ∀ m, u (m + k) = ∑ i : Fin k, a i * u (m + i)

def recurrenceStep (a w : List ℤ) : List ℤ := w.tail ++ [(List.zipWith (· * ·) a w).sum]

def listRecurrence (a init : List ℤ) (m : ℕ) : ℤ := ((recurrenceStep a)^[m] init).headD 0

/-- Each entry of the initial state shifts to the head before any new term is read. -/
theorem listRecurrence_initial (a init : List ℤ) (hlen : init.length = a.length)
    (i : ℕ) (hi : i < a.length) : listRecurrence a init i = init.getD i 0 := by
  induction i generalizing init with
  | zero => exact List.headD_eq_getD
  | succ i ih =>
    have hstep : (recurrenceStep a init).length = a.length := by
      simp [recurrenceStep, hlen]
      omega
    rw [listRecurrence, Function.iterate_succ_apply, ← listRecurrence,
      ih _ hstep (by omega), List.getD_eq_getElem _ _ (by omega),
      List.getD_eq_getElem _ _ (by omega)]
    have ht : i < init.tail.length := by rw [List.length_tail]; omega
    simp only [recurrenceStep, List.getElem_append_left ht, List.getElem_tail]

/-- At time `m`, the current list contains the next full window of sequence values. -/
theorem listRecurrence_window (a init : List ℤ) (hlen : init.length = a.length)
    (hn : 0 < a.length) (m : ℕ) :
    (recurrenceStep a)^[m] init =
      List.ofFn fun i : Fin a.length ↦ listRecurrence a init (m + i) := by
  have hw : ((recurrenceStep a)^[m] init).length = a.length := by
    induction m with
    | zero => exact hlen
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      simp [recurrenceStep, ih]
      omega
  apply List.ext_getElem (by rw [hw, List.length_ofFn])
  intro i hi _
  rw [List.getElem_ofFn]
  change _ = listRecurrence a init (m + i)
  rw [Nat.add_comm m, listRecurrence, Function.iterate_add_apply, ← listRecurrence,
    listRecurrence_initial _ _ hw _ (by omega), List.getD_eq_getElem _ _ hi]

/-- The state update gives the scalar recurrence, including the zero-dimensional case. -/
theorem list_linear (a init : List ℤ) (hlen : init.length = a.length) :
    IsLinearRecurrence (fun i : Fin a.length ↦ a.get i) (listRecurrence a init) := by
  intro m
  by_cases hn : 0 < a.length
  · have hs := listRecurrence_window a init hlen hn (m + 1)
    rw [Function.iterate_succ_apply', listRecurrence_window a init hlen hn m, recurrenceStep] at hs
    have he := congrArg (fun w : List ℤ ↦ w.getD (a.length - 1) 0) hs
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (by simp),
      List.getElem_singleton, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; omega),
      List.getElem_ofFn] at he
    rw [show m + a.length = m + 1 + (a.length - 1) by omega, ← he, ← Fin.sum_ofFn]
    congr 1
    apply List.ext_getElem (by simp)
    intro i _ _
    rw [List.getElem_zipWith, List.getElem_ofFn, List.getElem_ofFn]
    rfl
  · have ha := List.length_eq_zero_iff.mp (Nat.eq_zero_of_not_pos hn)
    have hi := List.length_eq_zero_iff.mp (hlen.trans (Nat.eq_zero_of_not_pos hn))
    subst a init
    have hzero (n : ℕ) : (recurrenceStep [])^[n + 1] [] = [0] := by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', ih]; rfl
    cases m <;> simp [listRecurrence, hzero]

/-- A scalar solution is recovered by the Skolem evaluator with reversed coefficients. -/
theorem IsLinearRecurrence.eq_recSeqList {a init : List ℤ} {u : ℕ → ℤ}
    (hu : IsLinearRecurrence a.get u) (hinit : ∀ i < a.length, u i = init.getD i 0) :
    u = recSeqList a.reverse init := by
  have hdot (m : ℕ) :
      ∑ i : Fin a.reverse.length, a.reverse.get i * u (m + (Fin.rev i).val) =
        u (m + a.length) := by
    rw [hu m, ← Fin.sum_ofFn, ← Fin.sum_ofFn]
    symm
    rw [← List.sum_reverse]
    congr 1
    apply List.ext_getElem (by simp)
    intro i hi _
    simp only [List.getElem_reverse, List.getElem_ofFn, List.length_ofFn, List.get_eq_getElem,
      Fin.val_rev, List.length_reverse, Fin.val_cast]
    rw [Nat.add_comm i, ← Nat.sub_sub]
  let window (m : ℕ) (i : Fin a.reverse.length) := u (m + i)
  have he (m : ℕ) : recStep _ a.reverse.get (window m) = window (m + 1) := by
    funext j
    simp only [window, recStep]
    split
    · congr 1
      omega
    · rw [hdot]
      congr 1
      have hl : a.reverse.length = a.length := by simp
      omega
  funext k
  by_cases hn : 0 < a.reverse.length
  · have hstate : (recStep _ a.reverse.get)^[k] (fun i ↦ init.getD i 0) = window k := by
      induction k with
      | zero =>
        funext i
        simpa [window] using (hinit i (by simpa using i.isLt)).symm
      | succ k ih => rw [Function.iterate_succ_apply', ih, he]
    rw [recSeqList, recSeq, dite_eq_left hn, hstate]
    simp [window]
  · have ha : a = [] := List.length_eq_zero_iff.mp (by simpa using hn)
    subst a
    simpa [recSeqList, recSeq] using hu k

/-- The positivity and zero-search presentations agree after reversing the coefficients. -/
theorem listRecurrence_eq_recSeqList (a init : List ℤ) (hlen : init.length = a.length) :
    listRecurrence a init = recSeqList a.reverse init :=
  (list_linear a init hlen).eq_recSeqList (listRecurrence_initial a init hlen)

end ArithmeticJets.ExplicitBounds
