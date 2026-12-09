-- ArithmeticJets/SpectrumList.lean
module

public import ArithmeticJets.RealSpectrum

/-!
# One-pass sign and zero tests on simple real-split input lists

The state stores the current recurrence window and two flags for the inclusive prefix.
A single traversal suffices for all three tests. The cutoff can be large even at low order.
-/

@[expose] public section

namespace ArithmeticJets.RealSign

open Filter ArithmeticJets.ExplicitBounds

/-- Advance one window and incorporate its head into the two prefix flags. -/
def scanStep (a : List ℤ) (p : List ℤ × Bool × Bool) : List ℤ × Bool × Bool :=
  let w := recurrenceStep a p.1
  let x := w.headD 0
  (w, p.2.1 && (if 0 ≤ x then true else false), p.2.2 || (x == 0))

/-- After n updates the flags include the initial value and all terms through index n. -/
def scan (a init : List ℤ) (n : ℕ) : List ℤ × Bool × Bool :=
  let x := init.headD 0
  (scanStep a)^[n] (init, (if 0 ≤ x then true else false), x == 0)

theorem scan_spec (a init : List ℤ) (n : ℕ) :
    (scan a init n).1 = (recurrenceStep a)^[n] init ∧
    ((scan a init n).2.1 = true ↔ ∀ m ≤ n, 0 ≤ listRecurrence a init m) ∧
    ((scan a init n).2.2 = true ↔ ∃ m ≤ n, listRecurrence a init m = 0) := by
  induction n with
  | zero => simp [scan, listRecurrence]
  | succ n ih =>
    obtain ⟨hw, ha, hz⟩ := ih
    have hs : scan a init (n + 1) = scanStep a (scan a init n) :=
      Function.iterate_succ_apply' _ _ _
    have ht : (recurrenceStep a ((scan a init n).1)).headD 0 =
        listRecurrence a init (n + 1) := by
      rw [hw, listRecurrence, Function.iterate_succ_apply']
    rw [hs]
    refine ⟨?_, ?_, ?_⟩
    · simp only [scanStep, hw, Function.iterate_succ_apply']
    · simp only [scanStep, Bool.and_eq_true, ht, ha, ite_eq_left_iff, Bool.false_eq_true,
        imp_false, not_not]
      constructor
      · rintro ⟨hp, hl⟩ m hm
        rcases Nat.eq_or_lt_of_le hm with rfl | hh
        · exact hl
        · exact hp m (Nat.le_of_lt_succ hh)
      · exact fun h ↦ ⟨fun m hm ↦ h m (hm.trans (Nat.le_succ _)), h _ le_rfl⟩
    · simp only [scanStep, Bool.or_eq_true, ht, hz, beq_iff_eq]
      constructor
      · rintro (⟨m, hm, he⟩ | he)
        · exact ⟨m, hm.trans (Nat.le_succ _), he⟩
        · exact ⟨n + 1, le_rfl, he⟩
      · rintro ⟨m, hm, he⟩
        rcases Nat.eq_or_lt_of_le hm with rfl | hh
        · exact Or.inr he
        · exact Or.inl ⟨m, Nat.le_of_lt_succ hh, he⟩

/-- The three booleans mean global nonnegativity, eventual nonnegativity and existence
of a zero. The first and third inspect the prefix. The second uses its last two terms. -/
def scanTests (a init : List ℤ) (M : ℕ) : Bool × Bool × Bool :=
  let even := scan a init (2 * M)
  let odd := scanStep a even
  (odd.2.1, (if 0 ≤ even.1.headD 0 then true else false) &&
    (if 0 ≤ odd.1.headD 0 then true else false), odd.2.2)

theorem scanTests_correct (a init : List ℤ) (M : ℕ) (h : Stable (listRecurrence a init) M) :
    ((scanTests a init M).1 = true ↔ ∀ n, 0 ≤ listRecurrence a init n) ∧
    ((scanTests a init M).2.1 = true ↔ ∀ᶠ n in atTop, 0 ≤ listRecurrence a init n) ∧
    ((scanTests a init M).2.2 = true ↔ ∃ n, listRecurrence a init n = 0) := by
  obtain ⟨ht, ha, hz⟩ := finite_tests h
  have hs : scanStep a (scan a init (2 * M)) = scan a init (2 * M + 1) :=
    (Function.iterate_succ_apply' _ _ _).symm
  obtain ⟨hw, hp, he⟩ := scan_spec a init (2 * M + 1)
  simp only [scanTests, hs]
  refine ⟨hp.trans ha.symm, ?_, he.trans hz.symm⟩
  rw [ht, hw, (scan_spec a init (2 * M)).1]
  simp [listRecurrence]

/-- Use the positivity convention, with the first coefficient acting on the oldest term.
All operations on the input lists are integral. No factorization or root data are needed. -/
def realTests (a init : List ℤ) : Bool × Bool × Bool :=
  scanTests a init (realCutoff a.length (inputHeight (a, init)))

/-- Correctness on simple real-split input, including order zero. -/
theorem realTests_correct (a init : List ℤ) (h : IsSimpleList a init)
    (hs : ((recurrenceCharPoly a.get).map (Rat.castHom ℝ)).Splits) :
    ((realTests a init).1 = true ↔ ∀ n, 0 ≤ listRecurrence a init n) ∧
    ((realTests a init).2.1 = true ↔ ∀ᶠ n in atTop, 0 ≤ listRecurrence a init n) ∧
    ((realTests a init).2.2 = true ↔ ∃ n, listRecurrence a init n = 0) := by
  obtain ⟨hlen, hsep, hcoeff⟩ := h
  obtain ⟨ha, hi⟩ := inputHeight_bounds (a, init)
  refine scanTests_correct a init _ (real_stable (a := a.get) ?_ hs)
  refine ⟨list_linear a init hlen, hsep, hcoeff, ha, ?_⟩
  intro i hidx
  rw [listRecurrence_initial a init hlen i hidx]
  exact hi ⟨i, hidx⟩

end ArithmeticJets.RealSign
