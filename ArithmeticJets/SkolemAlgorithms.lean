module

public import ArithmeticJets.SkolemEvaluator
public import ArithmeticJets.SkolemZeroTable
public import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# Effective Skolem search from a period and cutoff

The list encoding permits unequal lengths. Bound every coefficient and initial entry by
the sum of all absolute values, including any unused entries. The period and cutoff then
give a finite list of zeros and a finite list of arithmetic progressions.
-/

@[expose] public section

namespace ArithmeticJets.ExplicitBounds

def SkolemDecidable : Prop :=
  ComputablePred fun p : List ℤ × List ℤ ↦ ∃ k, recSeqList p.1 p.2 k = 0

def SkolemZeroSet : Prop :=
  ∃ Z : List ℤ × List ℤ → List ℕ × List (ℕ × ℕ), Computable Z ∧
    ∀ (p : List ℤ × List ℤ) (k : ℕ), recSeqList p.1 p.2 k = 0 ↔
      k ∈ (Z p).1 ∨ ∃ q ∈ (Z p).2, q.1 ≤ k ∧ k % q.2 = q.1 % q.2

/-- A computable height valid for both coefficient and initial lists, including zero padding. -/
def inputHeight (p : List ℤ × List ℤ) : ℕ := ((p.1 ++ p.2).map Int.natAbs).sum

theorem primrec_inputHeight : Primrec inputHeight :=
  ((Primrec.list_append.comp Primrec.fst Primrec.snd).list_map
    (primrec_natAbs.comp₂ .right)).list_sum

theorem inputHeight_bounds (p : List ℤ × List ℤ) :
    (∀ i, |p.1.get i| ≤ (inputHeight p : ℤ)) ∧
    ∀ i : Fin p.1.length, |p.2.getD i 0| ≤ (inputHeight p : ℤ) := by
  have bound (z : ℤ) (hz : z ∈ p.1 ++ p.2) : |z| ≤ (inputHeight p : ℤ) := by
    have h : z.natAbs ≤ inputHeight p := List.le_sum_of_mem (List.mem_map_of_mem hz)
    rw [← Int.natCast_natAbs]
    exact_mod_cast h
  constructor
  · intro i
    exact bound _ (List.mem_append_left _ (List.get_mem ..))
  · intro i
    by_cases h : i.val < p.2.length
    · rw [List.getD_eq_getElem _ _ h]
      exact bound _ (List.mem_append_right _ (List.getElem_mem h))
    · rw [List.getD_eq_default _ _ (le_of_not_gt h)]
      simp

/-- Any primitive recursive search bound for the states gives a decision on all list inputs. -/
theorem skolemDecidable_of_bound {B : ℕ → ℕ → ℕ} (hB : Primrec₂ B)
    (hb : SkolemBound B) : SkolemDecidable := by
  have hR : PrimrecRel fun k (p : List ℤ × List ℤ) ↦ recSeqList p.1 p.2 k = 0 :=
    Primrec.eq.comp₂ (primrec_recSeqList.comp₂ .right .left) (.const 0)
  have hc := hB.comp (Primrec.list_length.comp Primrec.fst) primrec_inputHeight
  have hs := Primrec.list_range.comp (Primrec.succ.comp hc)
  apply (hR.exists_mem_list.comp hs .id).computablePred.of_eq
  intro p
  constructor
  · exact fun ⟨k, _, hk⟩ ↦ ⟨k, hk⟩
  · intro hz
    obtain ⟨hc₁, hc₂⟩ := inputHeight_bounds p
    obtain ⟨k, hk, hzero⟩ := hb _ _ _ _ hc₁ hc₂ hz
    exact ⟨k, List.mem_range.mpr (Nat.lt_succ_of_le hk), hzero⟩

/-- Effective periodicity recovers the complete zero set, including all exceptional indices. -/
theorem skolemZeroSet_of_periodic {P : ℕ → ℕ} {B : ℕ → ℕ → ℕ}
    (hP : Primrec P) (hB : Primrec₂ B) (hp : SkolemZerosPeriodic P B) : SkolemZeroSet := by
  have hn : Primrec fun p : List ℤ × List ℤ ↦ p.1.length :=
    Primrec.list_length.comp Primrec.fst
  refine ⟨_, (primrec_zeroTable primrec_recSeqList (hB.comp hn primrec_inputHeight)
    (hP.comp hn)).to_comp, ?_⟩
  intro p k
  obtain ⟨hc, hu⟩ := inputHeight_bounds p
  obtain ⟨hpos, hper⟩ := hp _ _ _ _ hc hu
  exact zeroTable_spec hpos hper k

theorem primrec_skolemPeriod : Primrec skolemPeriod :=
  primrec_factorial.comp (primrec_pow.comp (Primrec.nat_mul.comp (.const 2) primrec_factorial)
    (Primrec.succ.comp primrec_factorial))

/-- The effective periodicity conjunct suffices for both algorithms and the first-zero bound. -/
theorem skolem_algorithms_of_periodic (h : SkolemZerosPeriodic skolemPeriod skolemExplicit) :
    SkolemDecidable ∧ SkolemZeroSet ∧ SkolemBound skolemExplicit ∧ Computable₂ skolemExplicit := by
  have hb := skolemBound_explicit_of_periodic h
  exact ⟨skolemDecidable_of_bound primrec_skolemExplicit hb,
    skolemZeroSet_of_periodic primrec_skolemPeriod primrec_skolemExplicit h, hb,
    computable_skolemExplicit⟩

end ArithmeticJets.ExplicitBounds
