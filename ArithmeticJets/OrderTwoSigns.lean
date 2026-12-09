-- ArithmeticJets/OrderTwoSigns.lean
module

public import ArithmeticJets.OrderTwoAlgorithm
public import ArithmeticJets.ParityRoots
public import ArithmeticJets.NonrealRoots

/-! # Correctness of the integer-only sign decisions -/

@[expose] public section
namespace ArithmeticJets.OrderTwo

open Filter

theorem surd_correct {D : ℤ} (hD : 0 ≤ D) (k u : ℤ) :
    surd D k u = true ↔ 0 ≤ (k : ℝ) + u * Real.sqrt D := by
  let z := (u : ℝ) * Real.sqrt D
  have hz : z ^ 2 = (D : ℝ) * u * u := by
    unfold z
    rw [mul_pow, Real.sq_sqrt (by exact_mod_cast hD)]
    ring
  have le : D * u * u ≤ k * k ↔ z ^ 2 ≤ (k : ℝ) ^ 2 := by
    rw [hz, sq]
    norm_cast
  have ge : k * k ≤ D * u * u ↔ (k : ℝ) ^ 2 ≤ z ^ 2 := by
    rw [hz, sq]
    norm_cast
  simp only [surd, Bool.or_eq_true, Bool.and_eq_true,
    ite_eq_left_iff, Bool.false_eq_true, imp_false, not_not, le, ge]
  change _ ↔ 0 ≤ (k : ℝ) + z
  by_cases hu : 0 ≤ u
  · have h : 0 ≤ z := mul_nonneg (by exact_mod_cast hu) (Real.sqrt_nonneg _)
    by_cases hk : 0 ≤ k
    · simp [hu, hk, add_nonneg (show 0 ≤ (k : ℝ) by exact_mod_cast hk) h]
    · have h' : (k : ℝ) < 0 := by exact_mod_cast lt_of_not_ge hk
      simp only [hu, hk, false_and, false_or, true_and]
      rw [← neg_sq (k : ℝ), sq_le_sq₀ (neg_nonneg.mpr h'.le) h]
      constructor <;> intro <;> linarith
  · have h : z ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (lt_of_not_ge hu).le) (Real.sqrt_nonneg _)
    by_cases hk : 0 ≤ k
    · have h' : 0 ≤ (k : ℝ) := by exact_mod_cast hk
      simp only [hu, hk, false_and, or_false, true_and, false_or]
      rw [← neg_sq z, sq_le_sq₀ (neg_nonneg.mpr h) h']
      constructor <;> intro <;> linarith
    · have h' : (k : ℝ) < 0 := by exact_mod_cast lt_of_not_ge hk
      simp [hu, hk, show ¬0 ≤ (k : ℝ) + z by linarith]

theorem lane_correct {D : ℤ} (hD : 0 ≤ D) (t u v : ℤ) :
    let w := (v : ℝ) - ((t : ℝ) - Real.sqrt D) / 2 * u
    (lane false t D u v = true ↔ 0 ≤ (u : ℝ) ∧ 0 ≤ w) ∧
    (lane true t D u v = true ↔ 0 < w ∨ (0 ≤ (u : ℝ) ∧ 0 ≤ w)) := by
  let k := 2 * v - t * u
  have he : (k : ℝ) + u * Real.sqrt D =
      2 * ((v : ℝ) - ((t : ℝ) - Real.sqrt D) / 2 * u) := by
    unfold k
    push_cast
    ring
  have he' : ((-k : ℤ) : ℝ) + ((-u : ℤ) : ℝ) * Real.sqrt D =
      -2 * ((v : ℝ) - ((t : ℝ) - Real.sqrt D) / 2 * u) := by
    push_cast
    linarith
  have hn := (surd_correct hD k u).trans (show _ ↔ _ from
    (show 0 ≤ (k : ℝ) + u * Real.sqrt D ↔
      0 ≤ (v : ℝ) - ((t : ℝ) - Real.sqrt D) / 2 * u by constructor <;> intro <;> linarith))
  have hp : surd D (-k) (-u) = false ↔
      0 < (v : ℝ) - ((t : ℝ) - Real.sqrt D) / 2 * u := by
    rw [← Bool.not_eq_true, surd_correct hD]
    rw [not_le]
    constructor <;> intro <;> linarith
  have hc : 0 ≤ u ↔ 0 ≤ (u : ℝ) := by norm_cast
  dsimp only [lane]
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.false_eq_true,
    ite_eq_left_iff, imp_false, not_not, hc, ← show k = 2 * v - t * u from rfl, hn, hp]
  tauto

end ArithmeticJets.OrderTwo
