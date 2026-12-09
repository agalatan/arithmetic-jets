module

public import ArithmeticJets.SkolemAlgorithms
public import ArithmeticJets.SkolemList
public import Mathlib.FieldTheory.Separable

/-!
# Reduction of the seven Skolem assertions to two effective estimates

The zero-set algorithm uses the explicit periodicity assertion. For positivity, the
bounded test uses the same primitive recursive evaluator, reversing the coefficient
list to account for the two different conventions in the statement.
-/

@[expose] public section

namespace ArithmeticJets.ExplicitBounds

noncomputable section

def recurrenceCharPoly {k : ℕ} (a : Fin k → ℤ) : Polynomial ℚ :=
  Polynomial.X ^ k - ∑ i : Fin k, Polynomial.C (a i : ℚ) * Polynomial.X ^ (i : ℕ)

def IsSimpleRecurrence (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ) : Prop :=
  IsLinearRecurrence a u ∧ (recurrenceCharPoly a).Separable ∧ (recurrenceCharPoly a).coeff 0 ≠ 0 ∧
    (∀ i, |a i| ≤ H) ∧ ∀ i < k, |u i| ≤ H

def PositivityThresholdWith (N : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsSimpleRecurrence k H a u →
    (∀ᶠ m in Filter.atTop, 0 ≤ u m) → ∀ m, N k H ≤ m → 0 ≤ u m

def PositivityFiniteWith (N : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsSimpleRecurrence k H a u →
    (∀ m ≤ N k H, 0 ≤ u m) → ∀ m, 0 ≤ u m

def IsSimpleList (a init : List ℤ) : Prop :=
  init.length = a.length ∧ (recurrenceCharPoly fun i : Fin a.length ↦ a.get i).Separable ∧
    (recurrenceCharPoly fun i : Fin a.length ↦ a.get i).coeff 0 ≠ 0

def positivityDecision : Prop :=
  ∃ f : List ℤ × List ℤ → Bool, Computable f ∧ ∀ a init : List ℤ, IsSimpleList a init →
    (f (a, init) = true ↔ ∀ m, 0 ≤ listRecurrence a init m)

end

def signsExplicit (k H : ℕ) : ℕ := (fun x : ℕ ↦ 2 ^ x)^[7] (k.factorial + H + 490)

def positivity_explicit : Prop :=
  PositivityThresholdWith signsExplicit ∧ PositivityFiniteWith signsExplicit

theorem primrec_signsExplicit : Primrec₂ signsExplicit := by
  have step : Primrec₂ fun (_ : ℕ × ℕ) (x : ℕ) ↦ 2 ^ x :=
    primrec_pow.comp₂ (.const 2) .right
  exact Primrec.nat_iterate (.const 7) (Primrec.nat_add.comp
    (Primrec.nat_add.comp (primrec_factorial.comp .fst) .snd) (.const 490)) step

/-- Decide positivity on simple lists by checking the inclusive finite range. -/
theorem positivityDecision_of_finite {N : ℕ → ℕ → ℕ} (hN : Primrec₂ N)
    (h : PositivityFiniteWith N) : positivityDecision := by
  have he : Primrec₂ fun k (p : List ℤ × List ℤ) ↦ recSeqList p.1.reverse p.2 k :=
    primrec_recSeqList.comp₂ (Primrec₂.pair.comp₂
      (Primrec.list_reverse.comp₂ (Primrec.fst.comp₂ .right)) (Primrec.snd.comp₂ .right)) .left
  have hr : PrimrecRel fun k (p : List ℤ × List ℤ) ↦ 0 ≤ recSeqList p.1.reverse p.2 k := by
    refine (Primrec.eq.comp₂ (primrec_int_neg_toNat.comp₂ he) (.const 0)).of_eq ?_
    intro k p
    omega
  have hc := hN.comp (Primrec.list_length.comp Primrec.fst) primrec_inputHeight
  have hs := Primrec.list_range.comp (Primrec.succ.comp hc)
  obtain ⟨f, hf, heq⟩ := ComputablePred.computable_iff.mp
    (hr.forall_mem_list.comp hs .id).computablePred
  refine ⟨f, hf, ?_⟩
  rintro a init ⟨hlen, hsep, hcoeff⟩
  have htest := congrFun heq (a, init)
  dsimp only [id_eq] at htest
  rw [← htest, ← listRecurrence_eq_recSeqList a init hlen]
  constructor
  · intro hm
    obtain ⟨ha, hi⟩ := inputHeight_bounds (a, init)
    refine h a.length (inputHeight (a, init)) a.get (listRecurrence a init)
      ⟨list_linear a init hlen, hsep, hcoeff, ha, ?_⟩ ?_
    · intro i hidx
      rw [listRecurrence_initial a init hlen i hidx]
      exact hi ⟨i, hidx⟩
    · exact fun m hle ↦ hm m (List.mem_range.mpr (Nat.lt_succ_of_le hle))
  · exact fun hall k _ ↦ hall k

/-- The seven assertions of the Skolem problem, in their original order. -/
def SkolemStatement : Prop :=
  SkolemDecidable ∧ SkolemZeroSet ∧ SkolemBound skolemExplicit ∧ Computable₂ skolemExplicit ∧
    positivityDecision ∧ SkolemZerosPeriodic skolemPeriod skolemExplicit ∧ positivity_explicit

/-- Only the explicit periodicity and sign estimates remain. -/
theorem skolemStatement_iff : SkolemStatement ↔
    SkolemZerosPeriodic skolemPeriod skolemExplicit ∧ positivity_explicit := by
  constructor
  · exact fun h ↦ h.2.2.2.2.2
  · rintro ⟨hp, hs⟩
    obtain ⟨ha, hz, hb, hc⟩ := skolem_algorithms_of_periodic hp
    exact ⟨ha, hz, hb, hc, positivityDecision_of_finite primrec_signsExplicit hs.2, hp, hs⟩

end ArithmeticJets.ExplicitBounds
