-- ArithmeticJets/SkolemClasses.lean
module

public import ArithmeticJets.SkolemDimension
public import ArithmeticJets.SkolemSample

/-! # The class-form conjuncts of SkolemPositivity

The definitions below follow the identically named declarations in Alpöge's
`statements_only/SkolemPositivity.lean`. Only the final specializations use the period.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace SkolemPositivity.Arithmetic.Roth.Subspace

open Polynomial

def IsLinearRecurrence {k : ℕ} (a : Fin k → ℤ) (u : ℕ → ℤ) : Prop :=
  ∀ m, u (m + k) = ∑ i : Fin k, a i * u (m + i)

def recurrenceCharPoly {k : ℕ} (a : Fin k → ℤ) : Polynomial ℚ :=
  Polynomial.X ^ k - ∑ i : Fin k, Polynomial.C (a i : ℚ) * Polynomial.X ^ (i : ℕ)

def torsionBound (d : ℕ) : ℕ := (2 * d) ^ (d + 1)

def expPolySum {F : Type*} [Field F] {n : ℕ} (α : Fin n → F) (P : Fin n → F[X]) (k : ℕ) : F :=
  ∑ i, (P i).eval (k : F) * α i ^ k

def skolemPeriod (N : ℕ) : ℕ := (torsionBound N.factorial).factorial

end SkolemPositivity.Arithmetic.Roth.Subspace

namespace SkolemPositivity.Arithmetic.Roth.Positivity

open SkolemPositivity.Arithmetic.Roth.Subspace Polynomial

def IsRecurrence (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ) : Prop :=
  IsLinearRecurrence a u ∧ (recurrenceCharPoly a).coeff 0 ≠ 0 ∧ (∀ i, |a i| ≤ H) ∧
    ∀ i < k, |u i| ≤ H

def IsClassForm (u : ℕ → ℤ) (L r : ℕ) {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : Prop :=
  Function.Injective β ∧ (∀ i, β i ≠ 0) ∧ (∀ i, Q i ≠ 0) ∧
    ∀ m, (u (L * m + r) : ℂ) = expPolySum β Q m

def ClassFormExists : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsRecurrence k H a u → ∀ r < skolemPeriod k,
    ∃ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), IsClassForm u (skolemPeriod k) r β Q

def ClassFormCount : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsRecurrence k H a u → ∀ r < skolemPeriod k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), IsClassForm u (skolemPeriod k) r β Q →
      ∑ i, ((Q i).natDegree + 1) ≤ k

open ArithmeticJets.Skolem

/-- At positive order the constant term is minus the first recurrence coefficient. -/
theorem first_coeff {k : ℕ} {a : Fin k → ℤ} (h : (recurrenceCharPoly a).coeff 0 ≠ 0) :
    ∀ i : Fin k, i.val = 0 → a i ≠ 0 := by
  unfold recurrenceCharPoly at h
  intro i hi he
  apply h
  have hk : k ≠ 0 := by omega
  rw [coeff_zero_eq_eval_zero, eval_sub, eval_pow, eval_X, zero_pow hk, eval_finsetSum]
  simp only [zero_sub, neg_eq_zero]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : j.val = 0
  · have eq : j = i := Fin.ext (hj.trans hi.symm)
    simp [eq, he]
  · simp [zero_pow hj]

/-- Neither a height bound nor a specific period or residue range is needed. -/
theorem classFormExists_of_linear {k : ℕ} (a : Fin k → ℤ) (u : ℕ → ℤ)
    (h : IsLinearRecurrence a u) (ha : (recurrenceCharPoly a).coeff 0 ≠ 0) (L r : ℕ) :
    ∃ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), IsClassForm u L r β Q := by
  obtain ⟨V, hx, hfd, _, hv, hi⟩ := sample_space a u h (first_coeff ha) L r
  obtain ⟨s, β, Q, hinj, hb, hp, he⟩ := decompose V hv hi ⟨_, hx⟩
  refine ⟨s, β, Q, hinj, hb, hp, fun m ↦ ?_⟩
  simpa only [Finset.sum_apply, wave, expPolySum] using congrFun he m

/-- Every representation with distinct frequencies pays for its full multiplicities. -/
theorem classFormCount_of_linear {k : ℕ} (a : Fin k → ℤ) (u : ℕ → ℤ)
    (h : IsLinearRecurrence a u) (ha : (recurrenceCharPoly a).coeff 0 ≠ 0)
    {L r s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]} (hf : IsClassForm u L r β Q) :
    ∑ i, ((Q i).natDegree + 1) ≤ k := by
  obtain ⟨V, hx, hfd, hk, hv, _⟩ := sample_space a u h (first_coeff ha) L r
  obtain ⟨hinj, hb, hp, hrep⟩ := hf
  have hw (i : Fin s) : wave (β i) (Q i) ∈ shift.maxGenEigenspace (β i) :=
    (shift.mem_maxGenEigenspace _ _).mpr ⟨_, (wave_order (hb i) (hp i)).1⟩
  have he : (fun m ↦ (u (L * m + r) : ℂ)) = ∑ i, wave (β i) (Q i) := by
    funext m
    simpa only [Finset.sum_apply, wave, expPolySum] using hrep m
  rw [he] at hx
  exact (total_cost V hv β Q hinj hb hp (separate V hv β hinj _ hw hx)).trans hk

/-- First conjunct of the archived statement. -/
theorem classFormExists : ClassFormExists := by
  intro k H a u hu r _
  exact classFormExists_of_linear a u hu.1 hu.2.1 (skolemPeriod k) r

/-- Second conjunct of the archived statement. -/
theorem classFormCount : ClassFormCount := by
  intro k H a u hu r _ s β Q hf
  exact classFormCount_of_linear a u hu.1 hu.2.1 hf

end SkolemPositivity.Arithmetic.Roth.Positivity
