-- ArithmeticJets/SkolemTame.lean
module

public import ArithmeticJets.SkolemClasses
public import Mathlib.Computability.Partrec

/-! # List semantics and the order-five consequence of tame positivity -/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace SkolemPositivity.Arithmetic.Roth.Subspace

def recurrenceStep (a w : List ℤ) : List ℤ := w.tail ++ [(List.zipWith (· * ·) a w).sum]

def listRecurrence (a init : List ℤ) (m : ℕ) : ℤ := ((recurrenceStep a)^[m] init).headD 0

def IsSimpleList (a init : List ℤ) : Prop :=
  init.length = a.length ∧ (recurrenceCharPoly fun i : Fin a.length => a.get i).Separable ∧
    (recurrenceCharPoly fun i : Fin a.length => a.get i).coeff 0 ≠ 0

/-- Each position in the current window eventually becomes the head. -/
theorem listRecurrence_get (a w : List ℤ) (i : ℕ) (hi : i < w.length) :
    listRecurrence a w i = w[i] := by
  induction i generalizing w with
  | zero => cases w with
    | nil => simp at hi
    | cons b w => rfl
  | succ i ih =>
    rw [listRecurrence, Function.iterate_succ_apply]
    have ht : i < w.tail.length := by simp only [List.length_tail]; omega
    have hs : i < (recurrenceStep a w).length := by simp [recurrenceStep]; omega
    rw [← listRecurrence, ih _ hs]
    simp only [recurrenceStep, List.getElem_append_left ht, List.getElem_tail]

theorem listRecurrence_next (a w : List ℤ) (hw : 0 < w.length) :
    listRecurrence a w w.length = (List.zipWith (· * ·) a w).sum := by
  cases w with
  | nil => simp at hw
  | cons b w =>
    rw [List.length_cons, listRecurrence, Function.iterate_succ_apply, ← listRecurrence,
      listRecurrence_get _ _ _ (by simp [recurrenceStep])]
    simp [recurrenceStep]

theorem zip_dot (a w : List ℤ) (h : w.length = a.length) :
    (List.zipWith (· * ·) a w).sum = ∑ i : Fin a.length, a.get i * w[i.val]'(by omega) := by
  induction a generalizing w with
  | nil => simp
  | cons b a ih =>
    cases w with
    | nil => simp at h
    | cons c w =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      erw [Fin.sum_univ_succ (n := a.length)]
      simp [ih w h]

/-- Initial data of matching length produce a solution of the scalar recurrence. -/
theorem list_linear (a init : List ℤ) (hlen : init.length = a.length) :
    IsLinearRecurrence (fun i : Fin a.length => a.get i) (listRecurrence a init) := by
  intro m
  by_cases hk : a.length = 0
  · have ha := List.length_eq_zero_iff.mp hk
    have hi := List.length_eq_zero_iff.mp (hlen.trans hk)
    subst a init
    have he (n : ℕ) : (recurrenceStep [])^[n + 1] [] = [0] := by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', ih]; rfl
    cases m with
    | zero => simp [listRecurrence]
    | succ m => simp [listRecurrence, he]
  let w := (recurrenceStep a)^[m] init
  have hw : w.length = a.length := by
    unfold w
    induction m with
    | zero => exact hlen
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      simp only [recurrenceStep, List.length_append, List.length_tail, List.length_cons,
        List.length_nil, ih]
      omega
  have ht (i : ℕ) : listRecurrence a init (m + i) = listRecurrence a w i := by
    rw [Nat.add_comm, listRecurrence, Function.iterate_add_apply]
    rfl
  rw [ht, ← show listRecurrence a w w.length = listRecurrence a w a.length by rw [hw],
    listRecurrence_next a w (by omega), zip_dot a w hw]
  apply Finset.sum_congr rfl
  intro i _
  rw [ht, listRecurrence_get _ _ _ (by omega)]

end SkolemPositivity.Arithmetic.Roth.Subspace

set_option autoImplicit false
namespace SkolemPositivity.Arithmetic.Roth.Positivity

open SkolemPositivity.Arithmetic.Roth.Subspace Polynomial

def IsRecList (a init : List ℤ) : Prop :=
  init.length = a.length ∧ (recurrenceCharPoly fun i : Fin a.length => a.get i).coeff 0 ≠ 0

def dominantModulus {s : ℕ} (β : Fin s → ℂ) : ℝ :=
  ((Finset.univ.sup fun i => ‖β i‖₊ : NNReal) : ℝ)

def dominantIndices {s : ℕ} (β : Fin s → ℂ) : Finset (Fin s) :=
  Finset.univ.filter fun i => ‖β i‖ = dominantModulus β

def dominantPart {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) (x : ℝ) (m : ℕ) : ℝ :=
  (∑ i ∈ dominantIndices β, (Q i).eval (x : ℂ) * β i ^ m).re

def dominantDegree {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : ℕ :=
  (dominantIndices β).sup fun i => (Q i).natDegree

def dominantLead {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) (m : ℕ) : ℝ :=
  (∑ i ∈ dominantIndices β, (Q i).coeff (dominantDegree β Q) * β i ^ m).re

def dominantCount {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : ℕ :=
  ∑ i ∈ dominantIndices β, ((Q i).natDegree + 1)

def IsStableClass {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : Prop :=
  ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ m : ℕ, 0 ≤ dominantPart β Q x m

def IsOscillatingClass {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : Prop :=
  ∃ m : ℕ, dominantLead β Q m < 0

def IsCriticalClass (c : ℝ) {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : Prop :=
  ∃ (l z : ℂ) (A B C : ℝ), ‖l‖ = 1 ∧ ‖z‖ = 1 ∧ 0 < A ∧ 0 < |B| ∧ |B| < c * A ∧
    ∀ (x : ℝ) (m : ℕ), dominantPart β Q x m =
      dominantModulus β ^ m * ((A * x + C) * (1 - (l ^ m / z).re) + B * (l ^ m / z).im)

def IsTameClass {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : Prop :=
  IsStableClass β Q ∨ IsOscillatingClass β Q ∨ dominantCount β Q ≤ 5 ∨ dominantCount β Q = 7 ∨
    (dominantCount β Q = 6 ∧ ¬IsCriticalClass 7 β Q)

def ClassesSatisfy (P : (s : ℕ) → (Fin s → ℂ) → (Fin s → ℂ[X]) → Prop) (k : ℕ) (u : ℕ → ℤ) :
    Prop :=
  ∀ r < skolemPeriod k, ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]),
    IsClassForm u (skolemPeriod k) r β Q → 0 < s → P s β Q

def SignThresholdWith (N : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsRecurrence k H a u → ∀ r < skolemPeriod k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), IsClassForm u (skolemPeriod k) r β Q →
      0 < s → ∀ m, N k H ≤ m →
        0 < (u (skolemPeriod k * m + r) : ℝ) * dominantPart β Q m m

def SignThresholdEffective : Prop := ∃ N : ℕ → ℕ → ℕ, Computable₂ N ∧ SignThresholdWith N

def ClassDichotomyWith (P : (s : ℕ) → (Fin s → ℂ) → (Fin s → ℂ[X]) → Prop)
    (N N' : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsRecurrence k H a u → ∀ r < skolemPeriod k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), IsClassForm u (skolemPeriod k) r β Q →
      0 < s → P s β Q →
        (∀ m, N k H ≤ m → 0 ≤ u (skolemPeriod k * m + r)) ∨
          ((∃ m, N k H ≤ m ∧ m ≤ N' k H ∧ u (skolemPeriod k * m + r) < 0) ∧
            ∀ M, ∃ m, M ≤ m ∧ u (skolemPeriod k * m + r) < 0)

def ClassDichotomyEffective (P : (s : ℕ) → (Fin s → ℂ) → (Fin s → ℂ[X]) → Prop) : Prop :=
  ∃ N N' : ℕ → ℕ → ℕ, Computable₂ N ∧ Computable₂ N' ∧ ClassDichotomyWith P N N'

def PositivityDecisionOn (P : (s : ℕ) → (Fin s → ℂ) → (Fin s → ℂ[X]) → Prop) : Prop :=
  ∃ f : List ℤ × List ℤ → Bool, Computable f ∧ ∀ a init : List ℤ, IsRecList a init →
    ClassesSatisfy P a.length (listRecurrence a init) →
      (f (a, init) = true ↔ ∀ m, 0 ≤ listRecurrence a init m)

def UltimatePositivityDecisionOn (P : (s : ℕ) → (Fin s → ℂ) → (Fin s → ℂ[X]) → Prop) : Prop :=
  ∃ f : List ℤ × List ℤ → Bool, Computable f ∧ ∀ a init : List ℤ, IsRecList a init →
    ClassesSatisfy P a.length (listRecurrence a init) →
      (f (a, init) = true ↔ ∀ᶠ m in Filter.atTop, 0 ≤ listRecurrence a init m)

def PositivityStableOrOscillating : Prop :=
  ClassDichotomyEffective (fun _ β Q => IsStableClass β Q ∨ IsOscillatingClass β Q) ∧
    PositivityDecisionOn (fun _ β Q => IsStableClass β Q ∨ IsOscillatingClass β Q) ∧
      UltimatePositivityDecisionOn (fun _ β Q => IsStableClass β Q ∨ IsOscillatingClass β Q)

def PositivitySimpleDominant : Prop :=
  PositivityDecisionOn (fun _ β Q => dominantDegree β Q = 0) ∧
    UltimatePositivityDecisionOn (fun _ β Q => dominantDegree β Q = 0)

def PositivityTame : Prop :=
  ClassDichotomyEffective (fun _ β Q => IsTameClass β Q) ∧
    PositivityDecisionOn (fun _ β Q => IsTameClass β Q) ∧
      UltimatePositivityDecisionOn (fun _ β Q => IsTameClass β Q)

def PositivityOrderFive : Prop :=
  ∃ f g : List ℤ × List ℤ → Bool, Computable f ∧ Computable g ∧
    ∀ a init : List ℤ, IsRecList a init → a.length ≤ 5 →
      (f (a, init) = true ↔ ∀ m, 0 ≤ listRecurrence a init m) ∧
        (g (a, init) = true ↔ ∀ᶠ m in Filter.atTop, 0 ≤ listRecurrence a init m)

/-- Dominant terms alone cannot cost more than the length of the recurrence. -/
theorem dominantCount_le_order {a init : List ℤ} (ha : IsRecList a init)
    {L r s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]}
    (hf : IsClassForm (listRecurrence a init) L r β Q) :
    dominantCount β Q ≤ a.length := by
  refine le_trans ?_ (classFormCount_of_linear _ _ (list_linear a init ha.1) ha.2 hf)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ Nat.zero_le _)

/-- Every nonempty class of a recurrence of order at most five is tame. -/
theorem tameClasses_of_orderFive {a init : List ℤ} (ha : IsRecList a init)
    (hk : a.length ≤ 5) :
    ClassesSatisfy (fun _ β Q => IsTameClass β Q) a.length (listRecurrence a init) := by
  intro r _ s β Q hf _
  exact Or.inr (Or.inr (Or.inl ((dominantCount_le_order ha hf).trans hk)))

/-- The order-five decision conjunct follows from the two tame decision procedures.
No new effectiveness assertion is needed for this implication. -/
theorem positivityOrderFive_of_tame (h : PositivityTame) : PositivityOrderFive := by
  obtain ⟨_, ⟨f, hf, hpos⟩, g, hg, hult⟩ := h
  refine ⟨f, g, hf, hg, ?_⟩
  intro a init ha hk
  have ht := tameClasses_of_orderFive ha hk
  exact ⟨hpos a init ha ht, hult a init ha ht⟩

end SkolemPositivity.Arithmetic.Roth.Positivity
