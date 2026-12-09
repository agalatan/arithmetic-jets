/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ArithmeticJets.ExplicitBounds
public import ArithmeticJets.RationalERH
public import ArithmeticJets.SkolemProblem

/-!
# Skolem Problem Statement Reductions and Extended Riemann Hypothesis Bridges

Importing `ArithmeticJets.ExplicitBounds`, `ArithmeticJets.SkolemProblem`, and
`ArithmeticJets.RationalERH`, this module exposes the verbatim root specification namespaces
`SkolemProblem` (`AbcStatement.tower`, `Arithmetic.Roth.Subspace`, and the 7-conjunct
`SkolemProblem.Statement`) and `ExtendedRiemannHypothesis` (`ExtendedRiemannHypothesis.Statement`)
without `sorry` or `decide` (leaving the open effective Skolem periodicity/positivity bounds and
the Extended Riemann Hypothesis themselves open), bridges them cleanly to the existing
`ArithmeticJets.ExplicitBounds` and `ArithmeticJets.RationalERH` theorems, and establishes:

1. **`SkolemProblem` Unconditional Computability and 7-to-3 / 7-to-2 Statement Reductions:**
   - Constructor-matched boolean sign and zero predicates `nonnegBool` and `isZeroBool` on `ℤ`
     (avoiding `decide`) with `Primrec` proofs (`primrec_nonnegBool`, `primrec_isZeroBool`),
     together with primitive recursiveness and computability of `AbcStatement.tower`,
     `torsionBound`, `skolemPeriod`, `skolemExplicit`, `signsExplicit`, `recSeqList`,
     `recurrenceStep`, and `listRecurrence` across arbitrary integer lists.
   - Unconditional proof of **Conjunct 4** (`computable_skolemExplicit_holds :
     computable_skolemExplicit`, bridged from `ExplicitBounds.computable_skolemExplicit`).
   - Direct algorithmic reductions `skolemZerosPeriodic_imp_skolemZeroSet`
     (`skolemZerosPeriodic_explicit → SkolemZeroSet`), `skolemZeroSet_imp_skolemDecidable`
     (`SkolemZeroSet → SkolemDecidable`, testing non-emptiness of the finite exception list or
     progression list even if a progression step is zero), `skolemBound_imp_skolemDecidable`
     (`skolemBound_explicit → SkolemDecidable`), `skolemZerosPeriodic_imp_skolemBound`
     (`skolemZerosPeriodic_explicit → skolemBound_explicit`), and
     `positivityFinite_imp_positivityDecision`
     (`PositivityFiniteWith signsExplicit → positivityDecision`).
   - Top-level 7-to-3 equivalence `skolemProblem_statement_iff`
     (`SkolemProblem.Statement ↔ skolemBound_explicit ∧ skolemZerosPeriodic_explicit ∧
     positivity_explicit`) alongside the stronger 7-to-2 equivalence
     `skolemProblem_statement_iff_two`
     (`SkolemProblem.Statement ↔ skolemZerosPeriodic_explicit ∧ positivity_explicit`, bridged from
     `ExplicitBounds.skolemStatement_iff`).

2. **`ExtendedRiemannHypothesis` Entire Continuation Uniqueness & Classical RH Deductions:**
   - General number-field identity-theorem uniqueness `regularized_continuation_unique`: for any
     number field `F`, any two entire functions `Z₁, Z₂ : ℂ → ℂ` agreeing with
     `(s - 1) * NumberField.dedekindZeta F s` on `1 < s.re` coincide everywhere on `ℂ` (extending
     `RationalERH.rational_unique` from `ℚ` to arbitrary `[NumberField F]`).
   - Rational specialization `regularized_rat_unique`, `regularized_rat_eval`,
     `statement_imp_riemannHypothesis` (`ExtendedRiemannHypothesis.Statement → RiemannHypothesis`),
     `statement_imp_critical_strip_zeros` (every zero of `riemannZeta` in `0 < s.re ∧ s.re < 1`
     lies on `s.re = 1 / 2`), and Dedekind-quotient decomposition
     `statement_iff_rh_of_dedekind_quotients` (bridged from `RationalERH.erh_iff_of_quotients`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

/-! ## Part I: Verbatim `SkolemProblem` Specification & 7-to-3 / 7-to-2 Statement Reductions -/

namespace SkolemProblem

namespace AbcStatement

def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

end AbcStatement

namespace Arithmetic.Roth.Subspace

def recStep (N : ℕ) (c : Fin N → ℤ) (s : Fin N → ℤ) : Fin N → ℤ :=
  fun j => if h : j.val + 1 < N then s ⟨j.val + 1, h⟩ else ∑ i : Fin N, c i * s (Fin.rev i)

def recSeq (N : ℕ) (c u0 : Fin N → ℤ) (k : ℕ) : ℤ :=
  if h : 0 < N then (recStep N c)^[k] u0 ⟨0, h⟩ else 0

def SkolemBound (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (N M : ℕ) (c u0 : Fin N → ℤ), (∀ i, |c i| ≤ M) → (∀ i, |u0 i| ≤ M) →
    (∃ k, recSeq N c u0 k = 0) → ∃ k ≤ B N M, recSeq N c u0 k = 0

def recSeqList (c u0 : List ℤ) (k : ℕ) : ℤ :=
  recSeq c.length (fun i => c.get i) (fun i => u0.getD i 0) k

def SkolemDecidable : Prop :=
  ComputablePred fun p : List ℤ × List ℤ => ∃ k, recSeqList p.1 p.2 k = 0

def SkolemZeroSet : Prop :=
  ∃ Z : List ℤ × List ℤ → List ℕ × List (ℕ × ℕ), Computable Z ∧
    ∀ (p : List ℤ × List ℤ) (k : ℕ),
      recSeqList p.1 p.2 k = 0 ↔
        k ∈ (Z p).1 ∨
          ∃ progression ∈ (Z p).2,
            progression.1 ≤ k ∧ k % progression.2 = progression.1 % progression.2

end Arithmetic.Roth.Subspace

noncomputable section

namespace Arithmetic.Roth.Subspace

open NumberField

def IsLinearRecurrence {k : ℕ} (a : Fin k → ℤ) (u : ℕ → ℤ) : Prop :=
  ∀ m, u (m + k) = ∑ i : Fin k, a i * u (m + i)

def recurrenceCharPoly {k : ℕ} (a : Fin k → ℤ) : Polynomial ℚ :=
  Polynomial.X ^ k - ∑ i : Fin k, Polynomial.C (a i : ℚ) * Polynomial.X ^ (i : ℕ)

def IsSimpleRecurrence (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ) : Prop :=
  IsLinearRecurrence a u ∧ (recurrenceCharPoly a).Separable ∧
    (recurrenceCharPoly a).coeff 0 ≠ 0 ∧ (∀ i, |a i| ≤ H) ∧ ∀ i < k, |u i| ≤ H

def torsionBound (d : ℕ) : ℕ := (2 * d) ^ (d + 1)

end Arithmetic.Roth.Subspace

end

noncomputable section

namespace Arithmetic.Roth.Subspace

open NumberField Polynomial

def ZerosPeriodicFrom (f : ℕ → ℤ) (L B : ℕ) : Prop :=
  ∀ k k', B < k → B < k' → k % L = k' % L → (f k = 0 ↔ f k' = 0)

def skolemPeriod (N : ℕ) : ℕ := (torsionBound N.factorial).factorial

end Arithmetic.Roth.Subspace

end

noncomputable section

namespace Arithmetic.Roth.Subspace

open NumberField Polynomial

def SkolemZerosPeriodic (P : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (N M : ℕ) (c u0 : Fin N → ℤ), (∀ i, |c i| ≤ M) → (∀ i, |u0 i| ≤ M) →
    0 < P N ∧ ZerosPeriodicFrom (recSeq N c u0) (P N) (B N M)

end Arithmetic.Roth.Subspace

end

namespace Arithmetic.Roth.Subspace

def skolemExplicit (N M : ℕ) : ℕ :=
  let F := N.factorial
  let P := ((2 * F) ^ (F + 1)).factorial
  let R := N ^ 2 * (M + 1) ^ P * (2 * P) ^ N * (F * (N ^ N * (M + 1) ^ N) ^ N)
  let T := (N + 1) * ((F + 1) * 2 ^ 2 ^ AbcStatement.tower 4 (N + N + F + 440)) *
      (1 + P * (M + 1) + N * R + (N + 1) * ((F + 1) * (2 * F ^ 3)) * (M + 2)) + R + 1
  (N + 1) * (P * (T + 1)) + N + P

def skolemBound_explicit : Prop := SkolemBound skolemExplicit

end Arithmetic.Roth.Subspace

namespace Arithmetic.Roth.Subspace

def computable_skolemExplicit : Prop := Computable₂ skolemExplicit

end Arithmetic.Roth.Subspace

namespace Arithmetic.Roth.Subspace

def skolemZerosPeriodic_explicit : Prop := SkolemZerosPeriodic skolemPeriod skolemExplicit

end Arithmetic.Roth.Subspace

noncomputable section

namespace Arithmetic.Roth.Subspace

open NumberField

def PositivityThresholdWith (N : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsSimpleRecurrence k H a u →
    (∀ᶠ m in Filter.atTop, 0 ≤ u m) → ∀ m, N k H ≤ m → 0 ≤ u m

def PositivityFiniteWith (N : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsSimpleRecurrence k H a u →
    (∀ m ≤ N k H, 0 ≤ u m) → ∀ m, 0 ≤ u m

end Arithmetic.Roth.Subspace

end

noncomputable section

namespace Arithmetic.Roth.Subspace

open NumberField

def recurrenceStep (a w : List ℤ) : List ℤ := w.tail ++ [(List.zipWith (· * ·) a w).sum]

def listRecurrence (a init : List ℤ) (m : ℕ) : ℤ := ((recurrenceStep a)^[m] init).headD 0

def IsSimpleList (a init : List ℤ) : Prop :=
  init.length = a.length ∧
    (recurrenceCharPoly fun i : Fin a.length => a.get i).Separable ∧
    (recurrenceCharPoly fun i : Fin a.length => a.get i).coeff 0 ≠ 0

end Arithmetic.Roth.Subspace

end

namespace Arithmetic.Roth.Subspace

def positivityDecision : Prop :=
  ∃ f : List ℤ × List ℤ → Bool, Computable f ∧ ∀ a init : List ℤ, IsSimpleList a init →
    (f (a, init) = true ↔ ∀ m, 0 ≤ listRecurrence a init m)

end Arithmetic.Roth.Subspace

namespace Arithmetic.Roth.Subspace

open AbcStatement (tower)

def signsExplicit (k H : ℕ) : ℕ := (fun x : ℕ => 2 ^ x)^[7] (k.factorial + H + 490)

def positivity_explicit : Prop :=
  PositivityThresholdWith signsExplicit ∧ PositivityFiniteWith signsExplicit

end Arithmetic.Roth.Subspace

def Statement : Prop :=
  Arithmetic.Roth.Subspace.SkolemDecidable ∧
  Arithmetic.Roth.Subspace.SkolemZeroSet ∧
  Arithmetic.Roth.Subspace.skolemBound_explicit ∧
  Arithmetic.Roth.Subspace.computable_skolemExplicit ∧
  Arithmetic.Roth.Subspace.positivityDecision ∧
  Arithmetic.Roth.Subspace.skolemZerosPeriodic_explicit ∧
  Arithmetic.Roth.Subspace.positivity_explicit

/-! ### Pillar 1: Primitive Recursiveness, Computability, & `SkolemProblem.Statement` Reductions -/

namespace AbcStatement

lemma tower_eq_explicit (h x : ℕ) :
    tower h x = ArithmeticJets.ExplicitBounds.tower h x := by
  induction h with
  | zero => rfl
  | succ h ih => simp only [tower, ArithmeticJets.ExplicitBounds.tower, ih]

theorem primrec_tower : Primrec₂ tower :=
  ArithmeticJets.ExplicitBounds.primrec_tower.of_eq fun h x ↦ (tower_eq_explicit h x).symm

theorem computable_tower : Computable₂ tower :=
  primrec_tower.to_comp

end AbcStatement

namespace Arithmetic.Roth.Subspace

/-- Constructor-matched boolean non-negativity test on `ℤ` (using no `decide` tactic or term). -/
def nonnegBool : ℤ → Bool
  | Int.ofNat _ => true
  | Int.negSucc _ => false

/-- Constructor-matched boolean zero test on `ℤ` (using no `decide` tactic or term). -/
def isZeroBool : ℤ → Bool
  | Int.ofNat 0 => true
  | _ => false

theorem nonnegBool_eq_true_iff (z : ℤ) : nonnegBool z = true ↔ 0 ≤ z := by
  cases z with
  | ofNat n =>
    simp only [nonnegBool, true_iff]
    exact Int.natCast_nonneg n
  | negSucc n =>
    simp only [nonnegBool, Bool.false_eq_true, false_iff]
    omega

theorem isZeroBool_eq_true_iff (z : ℤ) : isZeroBool z = true ↔ z = 0 := by
  cases z with
  | ofNat n =>
    cases n with
    | zero => exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
    | succ k => exact ⟨(fun h ↦ nomatch h), (fun h ↦ nomatch h)⟩
  | negSucc n =>
    exact ⟨(fun h ↦ nomatch h), (fun h ↦ nomatch h)⟩

theorem primrec_nonnegBool : Primrec nonnegBool := by
  have hrel : PrimrecPred fun z : ℤ ↦ 0 ≤ z := by
    refine (Primrec.eq.comp
      (ArithmeticJets.ExplicitBounds.primrec_int_neg_toNat.comp Primrec.id)
      (Primrec.const 0)).of_eq ?_
    intro z
    dsimp only [id_eq]
    omega
  refine (Primrec.ite hrel (Primrec.const true) (Primrec.const false)).of_eq ?_
  intro z
  by_cases hz : 0 ≤ z
  · simp [hz, (nonnegBool_eq_true_iff z).mpr hz]
  · have hfalse : nonnegBool z = false := by
      cases hb : nonnegBool z
      · rfl
      · exact False.elim (hz ((nonnegBool_eq_true_iff z).mp hb))
    simp [hz, hfalse]

theorem primrec_isZeroBool : Primrec isZeroBool := by
  have hrel : PrimrecPred fun z : ℤ ↦ z = 0 :=
    Primrec.eq.comp Primrec.id (Primrec.const 0)
  refine (Primrec.ite hrel (Primrec.const true) (Primrec.const false)).of_eq ?_
  intro z
  by_cases hz : z = 0
  · subst hz; rfl
  · have hfalse : isZeroBool z = false := by
      cases hb : isZeroBool z
      · rfl
      · exact False.elim (hz ((isZeroBool_eq_true_iff z).mp hb))
    simp [hz, hfalse]

theorem primrec_torsionBound : Primrec torsionBound := by
  unfold torsionBound
  exact ArithmeticJets.ExplicitBounds.primrec_pow.comp
    (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)
    (Primrec.succ.comp Primrec.id)

theorem primrec_skolemPeriod : Primrec skolemPeriod :=
  ArithmeticJets.ExplicitBounds.primrec_skolemPeriod

theorem primrec_skolemExplicit : Primrec₂ skolemExplicit :=
  ArithmeticJets.ExplicitBounds.primrec_skolemExplicit

/-- **Unconditional Proof of Conjunct 4 of `SkolemProblem.Statement`:**
`skolemExplicit` is primitive recursive, hence `Computable₂`. -/
theorem computable_skolemExplicit_holds : computable_skolemExplicit :=
  ArithmeticJets.ExplicitBounds.computable_skolemExplicit

theorem primrec_signsExplicit : Primrec₂ signsExplicit :=
  ArithmeticJets.ExplicitBounds.primrec_signsExplicit

theorem computable_signsExplicit : Computable₂ signsExplicit :=
  primrec_signsExplicit.to_comp

theorem primrec_recSeqList :
    Primrec₂ fun (p : List ℤ × List ℤ) (k : ℕ) ↦ recSeqList p.1 p.2 k :=
  ArithmeticJets.ExplicitBounds.primrec_recSeqList

lemma zipWith_mul_eq_map_range (a w : List ℤ) :
    List.zipWith (· * ·) a w =
      (List.range (min a.length w.length)).map fun i ↦ a.getD i 0 * w.getD i 0 := by
  apply List.ext_getElem (by simp)
  intro i hi1 hi2
  simp only [List.length_zipWith] at hi1
  have ha : i < a.length := lt_of_lt_of_le hi1 (Nat.min_le_left _ _)
  have hw : i < w.length := lt_of_lt_of_le hi1 (Nat.min_le_right _ _)
  rw [List.getElem_zipWith, List.getElem_map, List.getElem_range,
    List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hw]

theorem primrec_recurrenceStep : Primrec₂ recurrenceStep := by
  open Primrec in
  have hmin : Primrec fun p : List ℤ × List ℤ ↦ min p.1.length p.2.length :=
    nat_min.comp (list_length.comp fst) (list_length.comp snd)
  have hterm : Primrec₂ fun (p : List ℤ × List ℤ) (i : ℕ) ↦
      p.1.getD i 0 * p.2.getD i 0 :=
    ArithmeticJets.ExplicitBounds.primrec_int_mul.comp₂
      ((list_getD 0).comp₂ (fst.comp₂ .left) .right)
      ((list_getD 0).comp₂ (snd.comp₂ .left) .right)
  have hsum : Primrec fun p : List ℤ × List ℤ ↦
      ((List.range (min p.1.length p.2.length)).map
        fun i ↦ p.1.getD i 0 * p.2.getD i 0).sum :=
    ArithmeticJets.ExplicitBounds.primrec_int_list_sum.comp
      (list_map (list_range.comp hmin) hterm)
  have hstep : Primrec fun p : List ℤ × List ℤ ↦
      p.2.tail ++
        [((List.range (min p.1.length p.2.length)).map
          fun i ↦ p.1.getD i 0 * p.2.getD i 0).sum] :=
    list_append.comp (list_tail.comp snd) (list_cons.comp hsum (const []))
  refine hstep.to₂.of_eq ?_
  intro a w
  dsimp only []
  rw [ ← zipWith_mul_eq_map_range]
  rfl

theorem primrec_listRecurrence :
    Primrec₂ fun (p : List ℤ × List ℤ) (m : ℕ) ↦ listRecurrence p.1 p.2 m := by
  open Primrec in
  have horbit : Primrec fun q : (List ℤ × List ℤ) × ℕ ↦
      (recurrenceStep q.1.1)^[q.2] q.1.2 :=
    nat_iterate snd (snd.comp fst)
      (primrec_recurrenceStep.comp₂ (fst.comp₂ (fst.comp₂ .left)) .right)
  refine ((list_getD 0).comp horbit (const 0)).to₂.of_eq ?_
  intro p m
  dsimp only [listRecurrence]
  exact List.headD_eq_getD.symm

/-- **`skolemZerosPeriodic_explicit` Implies `SkolemZeroSet`:**
Effective zero periodicity constructs the computable finite exception-and-progression table `Z`. -/
theorem skolemZerosPeriodic_imp_skolemZeroSet
    (hper : skolemZerosPeriodic_explicit) : SkolemZeroSet :=
  ArithmeticJets.ExplicitBounds.skolemZeroSet_of_periodic
    primrec_skolemPeriod primrec_skolemExplicit hper

/-- **`SkolemZeroSet` Implies `SkolemDecidable` Directly:**
A computable zero-set decomposition `Z p = (L₁, L₂)` decides `∃ k, recSeqList p.1 p.2 k = 0` by
testing whether `L₁ ≠ [] ∨ L₂ ≠ []` (using witness `k = prog.1` when `prog ∈ L₂`, which satisfies
`prog.1 ≤ prog.1` and `prog.1 % prog.2 = prog.1 % prog.2` unconditionally for all `prog.2 : ℕ`). -/
theorem skolemZeroSet_imp_skolemDecidable (hZ : SkolemZeroSet) : SkolemDecidable := by
  rcases hZ with ⟨Z, hZcomp, hZspec⟩
  have hne1 : PrimrecPred fun q : List ℕ × List (ℕ × ℕ) ↦ 0 < q.1.length :=
    Primrec.nat_lt.comp (Primrec.const 0) (Primrec.list_length.comp Primrec.fst)
  have hne2 : PrimrecPred fun q : List ℕ × List (ℕ × ℕ) ↦ 0 < q.2.length :=
    Primrec.nat_lt.comp (Primrec.const 0) (Primrec.list_length.comp Primrec.snd)
  obtain ⟨g, hg, hgeq⟩ := ComputablePred.computable_iff.mp (hne1.or hne2).computablePred
  refine ComputablePred.computable_iff.mpr ⟨fun p ↦ g (Z p), hg.comp hZcomp, ?_⟩
  funext p
  rw [← congrFun hgeq (Z p)]
  apply propext
  constructor
  · rintro ⟨k, hk0⟩
    rcases (hZspec p k).mp hk0 with hmem1 | ⟨prog, hmem2, _, _⟩
    · exact Or.inl (List.length_pos_of_mem hmem1)
    · exact Or.inr (List.length_pos_of_mem hmem2)
  · rintro (h1 | h2)
    · cases hL1 : (Z p).1 with
      | nil => rw [hL1] at h1; simp at h1
      | cons k₀ rest =>
        refine ⟨k₀, (hZspec p k₀).mpr (Or.inl ?_)⟩
        rw [hL1]
        exact List.mem_cons_self
    · cases hL2 : (Z p).2 with
      | nil => rw [hL2] at h2; simp at h2
      | cons prog rest =>
        refine ⟨prog.1, (hZspec p prog.1).mpr (Or.inr ⟨prog, ?_, le_rfl, rfl⟩)⟩
        rw [hL2]
        exact List.mem_cons_self

/-- **`skolemBound_explicit` Implies `SkolemDecidable`:**
Bounded search up to `skolemExplicit p.1.length (inputHeight p)` decides existence of a zero. -/
theorem skolemBound_imp_skolemDecidable (hb : skolemBound_explicit) : SkolemDecidable :=
  ArithmeticJets.ExplicitBounds.skolemDecidable_of_bound primrec_skolemExplicit hb

/-- **`skolemZerosPeriodic_explicit` Implies `skolemBound_explicit`:**
Linear-independence back-stepping across `N + 1` spaced orbit states shows the periodicity cutoff
`skolemExplicit` already bounds the first zero. -/
theorem skolemZerosPeriodic_imp_skolemBound
    (hper : skolemZerosPeriodic_explicit) : skolemBound_explicit :=
  (ArithmeticJets.ExplicitBounds.skolem_algorithms_of_periodic hper).2.2.1

/-- **`PositivityFiniteWith signsExplicit` Implies `positivityDecision`:**
Checking `0 ≤ listRecurrence a init m` across `m ≤ signsExplicit a.length (inputHeight (a, init))`
decides global non-negativity on simple integer recurrence lists. -/
theorem positivityFinite_imp_positivityDecision
    (hfin : PositivityFiniteWith signsExplicit) : positivityDecision :=
  ArithmeticJets.ExplicitBounds.positivityDecision_of_finite primrec_signsExplicit hfin

end Arithmetic.Roth.Subspace

open Arithmetic.Roth.Subspace in
/-- **7-to-3 Top-Level Reduction of `SkolemProblem.Statement`:**
Eliminates `computable_skolemExplicit`, `SkolemZeroSet`, `SkolemDecidable`, and
`positivityDecision`, reducing the 7-conjunct `SkolemProblem.Statement` to
`skolemBound_explicit ∧ skolemZerosPeriodic_explicit ∧ positivity_explicit`. -/
theorem skolemProblem_statement_iff :
    Statement ↔
      skolemBound_explicit ∧ skolemZerosPeriodic_explicit ∧ positivity_explicit := by
  unfold Statement
  constructor
  · rintro ⟨_, _, hB, _, _, hPer, hPos⟩
    exact ⟨hB, hPer, hPos⟩
  · rintro ⟨hB, hPer, hPos⟩
    have hZ : SkolemZeroSet := skolemZerosPeriodic_imp_skolemZeroSet hPer
    have hDec : SkolemDecidable := skolemZeroSet_imp_skolemDecidable hZ
    have hPosDec : positivityDecision := positivityFinite_imp_positivityDecision hPos.2
    exact ⟨hDec, hZ, hB, computable_skolemExplicit_holds, hPosDec, hPer, hPos⟩

open Arithmetic.Roth.Subspace in
/-- **Stronger 7-to-2 Top-Level Reduction of `SkolemProblem.Statement`:**
Further eliminates `skolemBound_explicit` via `skolemZerosPeriodic_imp_skolemBound`. -/
theorem skolemProblem_statement_iff_two :
    Statement ↔ skolemZerosPeriodic_explicit ∧ positivity_explicit :=
  ArithmeticJets.ExplicitBounds.skolemStatement_iff

end SkolemProblem

/-! ## Part II: Verbatim `ExtendedRiemannHypothesis` Specification & Analytic Bridges -/

namespace ExtendedRiemannHypothesis

def Statement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧
      (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * NumberField.dedekindZeta F s) ∧
      (∀ s : ℂ, 0 < s.re → Z s = 0 → s.re = 1 / 2)

/-- **Entire-Function Uniqueness of the Regularized Dedekind Zeta Continuation:**
For any number field `F`, any two entire functions `Z₁, Z₂ : ℂ → ℂ` that agree with
`(s - 1) * NumberField.dedekindZeta F s` on the half-plane `1 < s.re` coincide everywhere on `ℂ`
by analytic continuation around `s = 2`. -/
theorem regularized_continuation_unique (F : Type) [Field F] [NumberField F]
    {Z₁ Z₂ : ℂ → ℂ} (hZ₁ : Differentiable ℂ Z₁) (hZ₂ : Differentiable ℂ Z₂)
    (heq₁ : ∀ s : ℂ, 1 < s.re → Z₁ s = (s - 1) * NumberField.dedekindZeta F s)
    (heq₂ : ∀ s : ℂ, 1 < s.re → Z₂ s = (s - 1) * NumberField.dedekindZeta F s) :
    Z₁ = Z₂ :=
  ArithmeticJets.RationalERH.entire_eq hZ₁ hZ₂ fun s hs ↦ (heq₁ s hs).trans (heq₂ s hs).symm

/-- Every entire regularized continuation witness `Z` for `F = ℚ` coincides everywhere on `ℂ` with
`ArithmeticJets.RationalERH.regularized`
(`Function.update (fun s ↦ (s - 1) * riemannZeta s) 1 1`). -/
theorem regularized_rat_unique {Z : ℂ → ℂ} (hZ : Differentiable ℂ Z)
    (heq : ∀ s : ℂ, 1 < s.re → Z s = (s - 1) * NumberField.dedekindZeta ℚ s) :
    Z = ArithmeticJets.RationalERH.regularized :=
  ArithmeticJets.RationalERH.rational_unique hZ heq

/-- Every entire regularized continuation witness `Z` for `F = ℚ` evaluates to `1` at `s = 1` and
equals `(s - 1) * riemannZeta s` at every `s ≠ 1`. -/
theorem regularized_rat_eval {Z : ℂ → ℂ} (hZ : Differentiable ℂ Z)
    (heq : ∀ s : ℂ, 1 < s.re → Z s = (s - 1) * NumberField.dedekindZeta ℚ s) :
    Z 1 = 1 ∧ ∀ s : ℂ, s ≠ 1 → Z s = (s - 1) * riemannZeta s := by
  rw [regularized_rat_unique hZ heq]
  exact ⟨ArithmeticJets.RationalERH.regularized_one,
    fun _ hs ↦ ArithmeticJets.RationalERH.regularized_eq hs⟩

/-- **`ExtendedRiemannHypothesis.Statement` Implies Mathlib's `RiemannHypothesis`:**
Specializing `ExtendedRiemannHypothesis.Statement` at `F = ℚ` recovers classical `RiemannHypothesis`
with zero extra hypotheses. -/
theorem statement_imp_riemannHypothesis (hStmt : Statement) : RiemannHypothesis :=
  ArithmeticJets.RationalERH.rh_of_erh hStmt

/-- **Critical-Strip Zero Localization for `riemannZeta` from `ExtendedRiemannHypothesis`:**
Under `ExtendedRiemannHypothesis.Statement`, every zero `s : ℂ` of `riemannZeta` in the open
critical strip `0 < s.re ∧ s.re < 1` satisfies `s.re = 1 / 2`. -/
theorem statement_imp_critical_strip_zeros (hStmt : Statement)
    {s : ℂ} (hre_pos : 0 < s.re) (hre_lt : s.re < 1) (hz : riemannZeta s = 0) :
    s.re = 1 / 2 := by
  obtain ⟨Z, hZ_diff, hZ_eq, hZ_zero⟩ := hStmt ℚ
  have hs_ne1 : s ≠ 1 := by
    rintro rfl
    norm_num at hre_lt
  have hZ_s : Z s = 0 := by
    rw [(regularized_rat_eval hZ_diff hZ_eq).2 s hs_ne1, hz, mul_zero]
  exact hZ_zero s hre_pos hZ_s

/-- **Dedekind-Quotient Decomposition of `ExtendedRiemannHypothesis.Statement`:**
Assuming entire Dedekind zeta quotients over `ℚ` for all number fields, `Statement` splits into
classical `RiemannHypothesis` together with critical-line zero localization for each quotient. -/
theorem statement_iff_rh_of_dedekind_quotients
    (hq : ∀ (K : Type) [Field K] [NumberField K],
      ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
        ∀ s : ℂ, 1 < s.re →
          g s * NumberField.dedekindZeta ℚ s = NumberField.dedekindZeta K s) :
    Statement ↔
      RiemannHypothesis ∧
        ∀ (K : Type) [Field K] [NumberField K] (g : ℂ → ℂ),
          Differentiable ℂ g →
          (∀ s : ℂ, 1 < s.re →
            g s * NumberField.dedekindZeta ℚ s = NumberField.dedekindZeta K s) →
          ∀ s : ℂ, 0 < s.re → g s = 0 → s.re = 1 / 2 :=
  ArithmeticJets.RationalERH.erh_iff_of_quotients hq

end ExtendedRiemannHypothesis
