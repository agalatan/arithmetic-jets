-- ArithmeticJets/SpectrumHeight.lean
module

public import ArithmeticJets.SkolemProblem
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic

/-! # Simultaneous height bound for real characteristic roots

Evaluation at the imaginary unit controls the product of the heights of all roots.
-/

@[expose] public section
namespace ArithmeticJets.RealSign

open ArithmeticJets.ExplicitBounds Polynomial

/-- Mapping the characteristic polynomial to the reals preserves its monic form. -/
theorem real_charpoly {k : ℕ} (a : Fin k → ℤ) :
    (recurrenceCharPoly a).map (Rat.castHom ℝ) =
      X ^ k - ∑ j : Fin k, C (a j : ℝ) * X ^ (j : ℕ) := by
  simp [recurrenceCharPoly, Polynomial.map_sum]

theorem real_charpoly_degree {k : ℕ} (a : Fin k → ℤ) :
    ((recurrenceCharPoly a).map (Rat.castHom ℝ)).natDegree = k := by
  rw [real_charpoly]
  apply natDegree_eq_of_degree_eq_some
  rw [degree_sub_eq_left_of_degree_lt, degree_X_pow]
  rw [degree_X_pow]
  exact degree_sum_fin_lt (fun i ↦ (a i : ℝ))

/-- Enumerate each characteristic root exactly once. -/
theorem real_enumeration {k H : ℕ} {a : Fin k → ℤ} {u : ℕ → ℤ}
    (h : IsSimpleRecurrence k H a u)
    (hs : ((recurrenceCharPoly a).map (Rat.castHom ℝ)).Splits) :
    ∃ b : Fin k → ℝ, Function.Injective b ∧
      ∀ i, b i ^ k = ∑ j : Fin k, (a j : ℝ) * b i ^ (j : ℕ) := by
  classical
  let p := (recurrenceCharPoly a).map (Rat.castHom ℝ)
  have hc : p.roots.toFinset.card = k := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots h.2.1.map),
      ← hs.natDegree_eq_card_roots, real_charpoly_degree]
  let e := (Finset.equivFinOfCardEq hc).symm
  refine ⟨fun i ↦ (e i).val, Subtype.val_injective.comp e.injective, fun i ↦ ?_⟩
  have hm : (e i).val ∈ p.roots := Multiset.mem_toFinset.mp (e i).property
  have eq (z : ℝ) (hi : p.IsRoot z) : z ^ k = ∑ j : Fin k, (a j : ℝ) * z ^ (j : ℕ) := by
    unfold p at hi
    rw [real_charpoly, Polynomial.IsRoot] at hi
    simpa only [eval_sub, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C,
      sub_eq_zero] using hi
  exact eq _ (mem_roots'.mp hm).2

/-- Distinct real roots exhaust the monic polynomial of degree k. -/
theorem real_factorization {k : ℕ} (a : Fin k → ℤ) (b : Fin k → ℝ)
    (hb : Function.Injective b)
    (hr : ∀ i, b i ^ k = ∑ j : Fin k, (a j : ℝ) * b i ^ (j : ℕ)) :
    (recurrenceCharPoly a).map (Rat.castHom ℝ) = ∏ i, (X - C (b i)) := by
  apply eq_of_monic_of_dvd_of_natDegree_le (monic_prod_X_sub_C b _)
  · rw [real_charpoly]
    exact monic_X_pow_sub (degree_sum_fin_lt (fun i ↦ (a i : ℝ)))
  · refine Finset.prod_dvd_of_coprime (fun i _ j _ h ↦ pairwise_coprime_X_sub_C hb h)
      (fun i _ ↦ dvd_iff_isRoot.mpr ?_)
    rw [real_charpoly, Polynomial.IsRoot]
    simp only [eval_sub, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C, sub_eq_zero]
    exact hr i
  · rw [real_charpoly_degree, natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ,
      Fintype.card_fin]

/-- At the imaginary unit, each root contributes at least its multiplicative height. -/
theorem spectrum_height {k H : ℕ} {a : Fin k → ℤ} {u : ℕ → ℤ}
    (h : IsSimpleRecurrence k H a u) (b : Fin k → ℝ) (hb : Function.Injective b)
    (hr : ∀ i, b i ^ k = ∑ j : Fin k, (a j : ℝ) * b i ^ (j : ℕ)) :
    (∀ i, b i ≠ 0) ∧ (∏ i, max 1 |b i|) ≤ ((1 + k * H : ℕ) : ℝ) ∧
    ∃ c : Fin k → ℝ, ∀ n : ℕ, (u n : ℝ) = ∑ i, c i * b i ^ n := by
  have hf := real_factorization a b hb hr
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    have hz : ((recurrenceCharPoly a).map (Rat.castHom ℝ)).coeff 0 = 0 := by
      rw [hf, coeff_zero_eq_eval_zero, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    rw [coeff_map] at hz
    exact h.2.2.1 ((Rat.castHom ℝ).injective (hz.trans (map_zero _).symm))
  · have he := congrArg (eval₂ Complex.ofRealHom Complex.I) hf
    rw [real_charpoly] at he
    simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_finsetSum, eval₂_mul, eval₂_C,
      eval₂_finsetProd, Complex.ofRealHom_eq_coe, Complex.ofReal_intCast] at he
    calc
      _ ≤ ∏ i, ‖Complex.I - (b i : ℂ)‖ := by
        refine Finset.prod_le_prod₀ (fun i _ ↦ le_trans zero_le_one (le_max_left _ _))
          (fun i _ ↦ max_le ?_ ?_)
        · simpa using Complex.abs_im_le_norm (Complex.I - (b i : ℂ))
        · simpa using Complex.abs_re_le_norm (Complex.I - (b i : ℂ))
      _ = ‖Complex.I ^ k - ∑ j : Fin k, (a j : ℂ) * Complex.I ^ (j : ℕ)‖ := by
        rw [he, norm_prod]
      _ ≤ ‖Complex.I ^ k‖ + ∑ j : Fin k, ‖(a j : ℂ) * Complex.I ^ (j : ℕ)‖ :=
        (norm_sub_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)
      _ ≤ 1 + ∑ _j : Fin k, (H : ℝ) := by
        simp only [norm_pow, Complex.norm_I, one_pow, norm_mul, Complex.norm_intCast, mul_one]
        exact add_le_add_right (Finset.sum_le_sum fun j _ ↦ by exact_mod_cast h.2.2.2.1 j) _
      _ = _ := by simp
  · have hv : IsUnit (Matrix.vandermonde b) := by
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
        Matrix.det_vandermonde_ne_zero_iff]
      exact hb
    obtain ⟨c, hc⟩ := Matrix.vecMul_surjective_iff_isUnit.mpr hv (fun j ↦ (u j : ℝ))
    refine ⟨c, ?_⟩
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hn : n < k
      · exact (congrFun hc ⟨n, hn⟩).symm
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (le_of_not_gt hn)
      rw [h.1 m]
      push_cast
      have prev (j : Fin k) : (u (m + j) : ℝ) = ∑ i, c i * b i ^ (m + j) :=
        ih (m + j) (Nat.add_lt_add_left j.isLt m)
      simp_rw [prev, pow_add, hr, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring

end ArithmeticJets.RealSign
