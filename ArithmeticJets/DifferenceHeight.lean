module

public import Mathlib.NumberTheory.Height.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Difference heights on the affine line

These tuples are exactly the ones in the Sharp Mordell difference height.
Squaring the coordinates forgets the orientation of an edge. The height is
then twice the original height, and adding a zero coordinate costs nothing.
-/

@[expose] public section

set_option autoImplicit false

namespace ArithmeticJets.DifferenceHeight

open Height

variable {K ι : Type*} [Field K] [AdmissibleAbsValues K] [Finite ι]

/-- The projective logarithmic height of all ordered differences. -/
noncomputable def height (y : ι → K) : ℝ :=
  logHeight fun p : ι × ι ↦ y p.1 - y p.2

/-- The height is invariant under invertible affine changes of coordinate. -/
theorem affine (y : ι → K) {a : K} (ha : a ≠ 0) (b : K) :
    height (fun i ↦ a * y i + b) = height y := by
  unfold height
  simp only [add_sub_add_right_eq_sub, ← mul_sub]
  exact logHeight_smul_eq_logHeight (fun p : ι × ι ↦ y p.1 - y p.2) ha

/-- Dropping entries or repeating them cannot increase the height. -/
theorem restrict_le {κ : Type*} [Finite κ] (y : ι → K) (f : κ → ι) :
    height (y ∘ f) ≤ height y :=
  logHeight_comp_le (Prod.map f f) (fun p : ι × ι ↦ y p.1 - y p.2)

/-- The height bounds every ratio of two differences, with arbitrary endpoints. -/
theorem ratio_le (y : ι → K) (i j k l : ι) :
    logHeight₁ ((y i - y j) / (y k - y l)) ≤ height y := by
  let D := fun p : ι × ι ↦ y p.1 - y p.2
  have he : ![y i - y j, y k - y l] = D ∘ ![(i, j), (k, l)] := by
    funext a
    fin_cases a <;> rfl
  rw [logHeight₁_div_eq_logHeight, he]
  exact logHeight_comp_le _ D

/-- Zeros, opposite signs and repetitions do not increase projective height. -/
theorem signed_le {n : ℕ} (x : ι → K) (t : Fin n → K)
    (h : ∀ i, x i = 0 ∨ ∃ j, x i = t j ∨ x i = -t j) :
    logHeight x ≤ logHeight t := by
  have he : ∀ i, ∃ j, (x ^ 2) i = (Matrix.vecCons 0 t ^ 2) j := by
    intro i
    rcases h i with hi | ⟨j, hj | hj⟩
    · exact ⟨0, by simp [hi]⟩
    · exact ⟨j.succ, by simp [hj]⟩
    · exact ⟨j.succ, by simp [hj]⟩
  choose f hf using he
  have eq : x ^ 2 = (Matrix.vecCons 0 t ^ 2) ∘ f := funext hf
  have hl := logHeight_comp_le f (Matrix.vecCons 0 t ^ 2)
  rw [← eq, logHeight_pow, logHeight_pow, logHeight_cons_zero] at hl
  norm_num at hl
  linarith

/-- Any tuple supported on at most two values has zero difference height. -/
theorem two_values (y : ι → K) (a b : K) (hy : ∀ i, y i = a ∨ y i = b) :
    height y = 0 := by
  apply le_antisymm _ (logHeight_nonneg _)
  refine (signed_le (fun p : ι × ι ↦ y p.1 - y p.2) ![a - b] ?_).trans_eq
    (logHeight_eq_zero_of_subsingleton _)
  rintro ⟨i, j⟩
  rcases hy i with hi | hi <;> rcases hy j with hj | hj <;> simp [hi, hj, neg_sub]

/-- This covers the empty tuple as well as one and two entries. -/
theorem small {n : ℕ} (hn : n ≤ 2) (y : Fin n → K) : height y = 0 := by
  have h : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases h with rfl | rfl | rfl
  · exact two_values y 0 0 fun i ↦ Fin.elim0 i
  · exact two_values y (y 0) (y 0) fun i ↦ Or.inl (congrArg y (Subsingleton.elim _ _))
  · exact two_values y (y 0) (y 1) fun i ↦ by fin_cases i <;> simp

/-- Three entries contribute only their three unoriented differences. -/
theorem three (y : Fin 3 → K) :
    height y = logHeight ![y 1 - y 0, y 2 - y 0, y 1 - y 2] := by
  let D := fun p : Fin 3 × Fin 3 ↦ y p.1 - y p.2
  let t := ![y 1 - y 0, y 2 - y 0, y 1 - y 2]
  change logHeight D = logHeight t
  apply le_antisymm
  · apply signed_le
    rintro ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp [D, t, Fin.exists_fin_succ, neg_sub]
  · let f : Fin 3 → Fin 3 × Fin 3 := ![(1, 0), (2, 0), (1, 2)]
    have he : t = D ∘ f := by funext i; fin_cases i <;> rfl
    rw [he]
    exact logHeight_comp_le f D

/-- In a chart with distinct first and second entries this is the height of (1,z,1−z). -/
theorem three_normalized (y : Fin 3 → K) (hy : y 1 ≠ y 0) :
    let z := (y 2 - y 0) / (y 1 - y 0)
    height y = logHeight ![1, z, 1 - z] := by
  intro z
  have hd := sub_ne_zero.mpr hy
  have he : ![y 1 - y 0, y 2 - y 0, y 1 - y 2] = (y 1 - y 0) • ![1, z, 1 - z] := by
    funext i
    fin_cases i <;> simp [z, mul_sub, mul_div_cancel₀ _ hd]
  rw [three, he, logHeight_smul_eq_logHeight _ hd]

end ArithmeticJets.DifferenceHeight
