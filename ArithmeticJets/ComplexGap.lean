-- ArithmeticJets/ComplexGap.lean
module

public import ArithmeticJets.SpectrumProduct
public import ArithmeticJets.SpectrumGap
public import Mathlib.Analysis.Polynomial.MahlerMeasure

/-! # Relative separation of two distinct complex characteristic roots

The Kronecker difference of the integer companion with itself has all ordered gaps as
eigenvalues. Its nonzero trailing coefficient controls the product of nonzero gaps.
The Mahler measure bounds the product of the root heights simultaneously.
-/

@[expose] public section

namespace ArithmeticJets.SignGap

open Matrix Polynomial ArithmeticJets.RealSign
open scoped Kronecker

/-- All the factors of the complex root height fit inside one coefficient sum. -/
theorem complex_height {k H : ℕ} (a : Fin k → ℤ) (b : Fin k → ℂ)
    (ha : ∀ i, |a i| ≤ H) (hb : Function.Injective b)
    (hr : ∀ i, b i ^ k = ∑ j : Fin k, (a j : ℂ) * b i ^ (j : ℕ)) :
    ∏ i, max 1 ‖b i‖ ≤ ((1 + k * H : ℕ) : ℝ) := by
  let p : ℂ[X] := X ^ k - ∑ j : Fin k, C (a j : ℂ) * X ^ (j : ℕ)
  have hd := degree_sum_fin_lt (fun i : Fin k ↦ (a i : ℂ))
  have hm : p.Monic := monic_X_pow_sub hd
  have hp : p.natDegree = k := by
    unfold p
    apply natDegree_eq_of_degree_eq_some
    rw [degree_sub_eq_left_of_degree_lt, degree_X_pow]
    rwa [degree_X_pow]
  have hf : p = ∏ i, (X - C (b i)) := by
    apply eq_of_monic_of_dvd_of_natDegree_le (monic_prod_X_sub_C b _) hm
    · refine Finset.prod_dvd_of_coprime (fun i _ j _ h ↦ pairwise_coprime_X_sub_C hb h)
        (fun i _ ↦ dvd_iff_isRoot.mpr ?_)
      simp only [p, Polynomial.IsRoot, eval_sub, eval_pow, eval_X, eval_finsetSum, eval_mul,
        eval_C, sub_eq_zero]
      exact hr i
    · rw [hp, natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ, Fintype.card_fin]
  let M : ℂ[X] →* ℝ :=
    { toFun := mahlerMeasure
      map_one' := mahlerMeasure_one
      map_mul' := mahlerMeasure_mul }
  have he : p.mahlerMeasure = ∏ i, max 1 ‖b i‖ := by
    change M p = _
    rw [hf, map_prod]
    exact Finset.prod_congr rfl fun i _ ↦ mahlerMeasure_X_sub_C _
  rw [← he]
  refine p.mahlerMeasure_le_sum_norm_coeff.trans ?_
  have hc : p.coeff k = 1 := by rw [← hp]; exact hm
  rw [sum_over_range _ (fun _ ↦ norm_zero), hp, Finset.sum_range_succ, hc, norm_one]
  have hl (n : ℕ) (hn : n ∈ Finset.range k) : ‖p.coeff n‖ ≤ (H : ℝ) := by
    have h := Finset.mem_range.mp hn
    rw [show p.coeff n = -(a ⟨n, h⟩ : ℂ) from ?_, norm_neg, Complex.norm_intCast]
    · exact_mod_cast ha ⟨n, h⟩
    unfold p
    rw [coeff_sub, coeff_X_pow, ite_eq_right h.ne, zero_sub, finsetSum_coeff,
      Finset.sum_eq_single (⟨n, h⟩ : Fin k)]
    · simp
    · intro j _ hj
      rw [coeff_C_mul_X_pow, ite_eq_right (fun e ↦ hj (Fin.ext e.symm))]
    · simp
  refine (add_le_add_left (Finset.sum_le_sum hl) _).trans ?_
  simp [add_comm]

/-- Relative separation, uniform over the simple complex spectrum. -/
theorem complex_gap {k H : ℕ} (a : Fin k → ℤ) (b : Fin k → ℂ)
    (ha : ∀ i, |a i| ≤ H) (hb : Function.Injective b)
    (hr : ∀ i, b i ^ k = ∑ j : Fin k, (a j : ℂ) * b i ^ (j : ℕ))
    (i j : Fin k) (hne : b i ≠ b j) :
    ‖b i‖ ≤ (((2 ^ k * (1 + k * H)) ^ (k - 1) : ℕ) : ℝ) * ‖b i - b j‖ := by
  have hv := det_vandermonde_ne_zero_iff.mpr hb
  have hk : (vandermonde b ⊗ₖ vandermonde b).det ≠ 0 := by
    rw [det_kronecker]
    exact mul_ne_zero (pow_ne_zero _ hv) (pow_ne_zero _ hv)
  let g (x y : Fin k) := if b x = b y then 1 else ‖b x - b y‖
  let R (x : Fin k) := 2 * max 1 ‖b x‖
  have hg : 1 ≤ ∏ x, ∏ y, g x y := by
    simpa only [g, Fintype.prod_prod_type, sub_eq_zero] using
      nonzero_spectrum_product hk (root_action a b hr).difference
  have hR (x : Fin k) : 1 ≤ R x := by unfold R; linarith [le_max_left 1 ‖b x‖]
  have hnorm (x : Fin k) : 2 * ‖b x‖ ≤ R x :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
  have hub (x y : Fin k) : g x y ≤ if x = y then 1 else R x * R y := by
    by_cases h : x = y
    · simp [g, h]
    rw [ite_eq_right h, show g x y = ‖b x - b y‖ from ite_eq_right (hb.ne h)]
    have hx := (hnorm x).trans (le_mul_of_one_le_right (zero_le_one.trans (hR x)) (hR y))
    have hy := (hnorm y).trans (le_mul_of_one_le_left (zero_le_one.trans (hR y)) (hR x))
    linarith [norm_sub_le (b x) (b y)]
  have hs (x y : Fin k) : g x y = g y x := by
    simp only [g, eq_comm (a := b x) (b := b y), norm_sub_rev (b x) (b y)]
  have hnn (x y : Fin k) : 0 ≤ g x y := by unfold g; split <;> positivity
  have ht := relative_gap R g hR hg hnn hs hub i j (fun e ↦ hne (congrArg b e))
  have hprod : ∏ x, R x ≤ ((2 ^ k * (1 + k * H) : ℕ) : ℝ) := by
    unfold R
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (complex_height a b ha hb hr) (by positivity)
  have hbi : ‖b i‖ ≤ R i := by linarith [hnorm i, norm_nonneg (b i)]
  refine (hbi.trans (le_mul_of_one_le_right (zero_le_one.trans (hR i)) (hR j))).trans
    (ht.trans ?_)
  rw [show g i j = ‖b i - b j‖ from ite_eq_right hne, Nat.cast_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (Finset.prod_nonneg fun x _ ↦ zero_le_one.trans (hR x)) hprod _) (norm_nonneg _)

end ArithmeticJets.SignGap
