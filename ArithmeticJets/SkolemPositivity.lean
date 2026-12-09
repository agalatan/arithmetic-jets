-- ArithmeticJets/SkolemPositivity.lean
module

public import ArithmeticJets.SkolemSimple
public import ArithmeticJets.SkolemTame
public import ArithmeticJets.SkolemHankel

/-! # Reduction of the archived SkolemPositivity statement to two obligations

The final equivalence does not assume or supply either effective bound.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace SkolemPositivity
namespace Arithmetic.Roth.Positivity

open Arithmetic.Roth.Subspace Polynomial ArithmeticJets.Skolem

def simpleListDominant : Prop :=
    ∀ a init : List ℤ, IsSimpleList a init → IsRecList a init ∧
      ClassesSatisfy (fun _ β Q => dominantDegree β Q = 0) a.length (listRecurrence a init)

def positivitySimple : Prop :=
    ∃ f : List ℤ × List ℤ → Bool, Computable f ∧ ∀ a init : List ℤ, IsSimpleList a init →
      (f (a, init) = true ↔ ∀ m, 0 ≤ listRecurrence a init m)

def ultimatePositivitySimple : Prop :=
    ∃ g : List ℤ × List ℤ → Bool, Computable g ∧ ∀ a init : List ℤ, IsSimpleList a init →
      (g (a, init) = true ↔ ∀ᶠ m in Filter.atTop, 0 ≤ listRecurrence a init m)

/-- A finite certificate for low multiplicity, valid even when roots collide. -/
theorem count_le_of_dets {k D : ℕ} (a : Fin k → ℤ) (u : ℕ → ℤ)
    (h : IsLinearRecurrence a u) (ha : (recurrenceCharPoly a).coeff 0 ≠ 0)
    {L r s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]} (hf : IsClassForm u L r β Q)
    (hc : ∀ d : ℕ, D < d → d ≤ k → classDet u L r d = 0) :
    ∑ i, ((Q i).natDegree + 1) ≤ D := by
  obtain ⟨⟨hle, hne⟩, _⟩ := classFormHankel a u h ha hf
  exact le_of_not_gt fun hgt ↦ hne (hc _ hgt hle)

/-- A finite sufficient condition for tameness, with no restriction on the input order. -/
theorem tame_of_dets {k : ℕ} (a : Fin k → ℤ) (u : ℕ → ℤ)
    (h : IsLinearRecurrence a u) (ha : (recurrenceCharPoly a).coeff 0 ≠ 0)
    {L r s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]} (hf : IsClassForm u L r β Q)
    (hc : ∀ d : ℕ, 5 < d → d ≤ k → classDet u L r d = 0) :
    IsTameClass β Q := by
  refine Or.inr (Or.inr (Or.inl (le_trans ?_ (count_le_of_dets a u h ha hf hc))))
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ Nat.zero_le _)

/-- The sign threshold is zero on every nonempty class of rank at most one.
The condition uses only integer samples, regardless of the original recurrence order. -/
theorem sign_of_dets {k : ℕ} (a : Fin k → ℤ) (u : ℕ → ℤ)
    (h : IsLinearRecurrence a u) (ha : (recurrenceCharPoly a).coeff 0 ≠ 0)
    {L r s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]} (hf : IsClassForm u L r β Q)
    (hs : 0 < s) (hc : ∀ d : ℕ, 1 < d → d ≤ k → classDet u L r d = 0) (m : ℕ) :
    0 < (u (L * m + r) : ℝ) * dominantPart β Q m m := by
  have ht := count_le_of_dets a u h ha hf hc
  have hsize : s ≤ 1 := by
    refine le_trans ?_ ht
    simpa using (Finset.sum_le_sum (s := Finset.univ)
      (fun i _ ↦ Nat.le_add_left 1 (Q i).natDegree))
  have h1 : s = 1 := by omega
  subst s
  simp only [Fin.sum_univ_one] at ht
  have hd : (Q 0).natDegree = 0 := by omega
  have he := hf.2.2.2 m
  rw [expPolySum, Fin.sum_univ_one] at he
  have hn : (u (L * m + r) : ℂ) ≠ 0 := by
    rw [he]
    apply mul_ne_zero _ (pow_ne_zero _ (hf.2.1 0))
    have hq := hf.2.2.1 0
    rw [eq_C_of_natDegree_eq_zero hd, eval_C]
    exact fun hz ↦ hq (by rw [eq_C_of_natDegree_eq_zero hd, hz, map_zero])
  have hi : dominantIndices β = Finset.univ := by
    ext i
    fin_cases i
    simp [dominantIndices, dominantModulus, Finset.univ_unique]
  have hp : dominantPart β Q m m = (u (L * m + r) : ℝ) := by
    unfold dominantPart
    rw [hi, Fin.sum_univ_one]
    simpa using (congrArg Complex.re he).symm
  rw [hp]
  exact mul_self_pos.mpr (by exact_mod_cast hn)


/-- Sampling a separable recurrence cannot introduce polynomial factors, even at
frequencies that coincide after sampling. This includes the subdominant terms. -/
theorem degree_zero_of_simple {k : ℕ} (a : Fin k → ℤ) (u : ℕ → ℤ)
    (h : IsLinearRecurrence a u) (hs : (recurrenceCharPoly a).Separable)
    {L r s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]} (hf : IsClassForm u L r β Q) :
    ∀ i, (Q i).natDegree = 0 := by
  apply pure_degree β Q hf.1 hf.2.1 hf.2.2.1
  have he : (fun m ↦ (u (L * m + r) : ℂ)) = ∑ i, wave (β i) (Q i) := by
    funext m
    simpa only [Finset.sum_apply, wave, expPolySum] using hf.2.2.2 m
  rw [← he]
  exact simple_space a u h hs L r

/-- The eighth conjunct, with its original list semantics. -/
theorem simpleListDominant_proof : simpleListDominant := by
  intro a init ha
  refine ⟨⟨ha.1, ha.2.2⟩, ?_⟩
  intro r _ s β Q hf _
  have hd := degree_zero_of_simple _ _ (list_linear a init ha.1) ha.2.1 hf
  exact Nat.eq_zero_of_le_zero (Finset.sup_le fun i _ ↦ (hd i).le)

/-- At dominant degree zero the real parameter disappears identically. -/
theorem stable_or_oscillating_of_degree_zero {s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]}
    (hd : dominantDegree β Q = 0) : IsStableClass β Q ∨ IsOscillatingClass β Q := by
  by_cases ho : IsOscillatingClass β Q
  · exact Or.inr ho
  refine Or.inl ⟨0, fun x _ m ↦ ?_⟩
  have he : dominantPart β Q x m = dominantLead β Q m := by
    unfold dominantPart dominantLead
    rw [hd]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hle : (Q i).natDegree ≤ dominantDegree β Q :=
      Finset.le_sup (f := fun j ↦ (Q j).natDegree) hi
    have hc := eq_C_of_natDegree_le_zero (hle.trans hd.le)
    exact congrArg (· * β i ^ m) ((congrArg (fun P : ℂ[X] ↦ P.eval (x : ℂ)) hc).trans eval_C)
  rw [he]
  exact le_of_not_gt fun h ↦ ho ⟨m, h⟩

theorem stableOrOscillating_of_tame (h : PositivityTame) : PositivityStableOrOscillating := by
  obtain ⟨⟨N, M, hN, hM, hd⟩, ⟨f, hf, hp⟩, g, hg, hu⟩ := h
  have lift {s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]}
      (hc : IsStableClass β Q ∨ IsOscillatingClass β Q) : IsTameClass β Q :=
    hc.elim Or.inl (fun ho ↦ Or.inr (Or.inl ho))
  refine ⟨⟨N, M, hN, hM, ?_⟩, ⟨f, hf, ?_⟩, g, hg, ?_⟩
  · intro k H a u hrec r hr s β Q hf hs hc
    exact hd k H a u hrec r hr s β Q hf hs (lift hc)
  · intro a init ha hc
    exact hp a init ha fun r hr s β Q hq hs ↦ lift (hc r hr s β Q hq hs)
  · intro a init ha hc
    exact hu a init ha fun r hr s β Q hq hs ↦ lift (hc r hr s β Q hq hs)

theorem simpleDominant_of_stable (h : PositivityStableOrOscillating) :
    PositivitySimpleDominant := by
  obtain ⟨_, ⟨f, hf, hp⟩, g, hg, hu⟩ := h
  refine ⟨⟨f, hf, ?_⟩, g, hg, ?_⟩
  · intro a init ha hc
    exact hp a init ha fun r hr s β Q hq hs ↦
      stable_or_oscillating_of_degree_zero (hc r hr s β Q hq hs)
  · intro a init ha hc
    exact hu a init ha fun r hr s β Q hq hs ↦
      stable_or_oscillating_of_degree_zero (hc r hr s β Q hq hs)

theorem simple_of_simpleDominant (h : PositivitySimpleDominant) :
    positivitySimple ∧ ultimatePositivitySimple := by
  obtain ⟨⟨f, hf, hp⟩, g, hg, hu⟩ := h
  refine ⟨⟨f, hf, ?_⟩, g, hg, ?_⟩
  · intro a init ha
    obtain ⟨hr, hc⟩ := simpleListDominant_proof a init ha
    exact hp a init hr hc
  · intro a init ha
    obtain ⟨hr, hc⟩ := simpleListDominant_proof a init ha
    exact hu a init hr hc

end Arithmetic.Roth.Positivity

def Statement : Prop :=
  Arithmetic.Roth.Positivity.ClassFormExists ∧
  Arithmetic.Roth.Positivity.ClassFormCount ∧
  Arithmetic.Roth.Positivity.SignThresholdEffective ∧
  Arithmetic.Roth.Positivity.PositivityStableOrOscillating ∧
  Arithmetic.Roth.Positivity.PositivityTame ∧
  Arithmetic.Roth.Positivity.PositivitySimpleDominant ∧
  Arithmetic.Roth.Positivity.PositivityOrderFive ∧
  Arithmetic.Roth.Positivity.simpleListDominant ∧
  Arithmetic.Roth.Positivity.positivitySimple ∧
  Arithmetic.Roth.Positivity.ultimatePositivitySimple

open Arithmetic.Roth.Positivity

/-- The two remaining effective assertions imply all ten original conjuncts. -/
theorem statement_iff : Statement ↔ SignThresholdEffective ∧ PositivityTame := by
  constructor
  · exact fun h ↦ ⟨h.2.2.1, h.2.2.2.2.1⟩
  · rintro ⟨hs, ht⟩
    have ho := stableOrOscillating_of_tame ht
    have hd := simpleDominant_of_stable ho
    exact ⟨classFormExists, classFormCount, hs, ho, ht, hd, positivityOrderFive_of_tame ht,
      simpleListDominant_proof, simple_of_simpleDominant hd⟩

end SkolemPositivity
