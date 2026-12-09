-- ArithmeticJets/RealSignParity.lean
module

public import ArithmeticJets.IntegerProjection
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section
namespace ArithmeticJets.RealSign

open ArithmeticJets.ExplicitBounds

/-! # Height bound for integer recurrence samples -/

/-- Each recurrence step costs at most a factor of `1 + k * H`. The bound includes
the empty recurrence and zero initial height. -/
theorem recurrence_height {k H : ℕ} {a : Fin k → ℤ} {u : ℕ → ℤ}
    (h : IsSimpleRecurrence k H a u) (n : ℕ) :
    (u n).natAbs ≤ H * (1 + k * H) ^ n := by
  obtain ⟨hr, _, _, ha, hu⟩ := h
  have toNat (z : ℤ) (hz : |z| ≤ H) : z.natAbs ≤ H := by
    rw [← Int.natCast_natAbs] at hz
    exact_mod_cast hz
  have hp : 0 < 1 + k * H := by omega
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < k
    · exact (toNat _ (hu _ hn)).trans (Nat.le_mul_of_pos_right _ (by positivity))
    have step : u n = ∑ i : Fin k, a i * u (n - k + i) := by
      simpa only [Nat.sub_add_cancel (Nat.le_of_not_gt hn)] using hr (n - k)
    rw [step]
    by_cases hk : k = 0
    · subst k
      simp
    calc
      _ ≤ ∑ i : Fin k, (a i * u (n - k + i)).natAbs := Int.natAbs_sum_le _ _
      _ ≤ ∑ _i : Fin k, H * (H * (1 + k * H) ^ (n - 1)) := by
        apply Finset.sum_le_sum
        intro i _
        have hi : n - k + i < n := by omega
        rw [Int.natAbs_mul]
        exact Nat.mul_le_mul (toNat _ (ha i)) ((ih _ hi).trans
          (Nat.mul_le_mul_left H (Nat.pow_le_pow_right hp (by omega))))
      _ = H * (1 + k * H) ^ (n - 1) * (k * H) := by simp; ring
      _ ≤ H * (1 + k * H) ^ (n - 1) * (1 + k * H) :=
        Nat.mul_le_mul_left _ (by omega)
      _ = H * (1 + k * H) ^ n := by
        rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]

/-! ## Bounding integral characteristic roots by the recurrence data -/

/-- At a nonzero integral root, every lower power is bounded by the penultimate one. -/
theorem integer_root_bound {k H : ℕ} {a : Fin k → ℤ} {u : ℕ → ℤ}
    (h : IsSimpleRecurrence k H a u) (b : ℤ)
    (hr : (b : ℝ) ^ k = ∑ j : Fin k, (a j : ℝ) * (b : ℝ) ^ (j : ℕ)) :
    b.natAbs < 1 + k * H := by
  have hk : 0 < k := by
    by_contra! h₀
    obtain rfl : k = 0 := by omega
    simp at hr
  by_cases hb : b = 0
  · simp [hb]
  have hb₁ : 1 ≤ |b| := (Int.add_one_le_of_lt (abs_pos.mpr hb))
  have he : b ^ k = ∑ j : Fin k, a j * b ^ (j : ℕ) := by exact_mod_cast hr
  have hp : |b| * |b| ^ (k - 1) ≤ (k : ℤ) * H * |b| ^ (k - 1) := by
    calc
      _ = |b ^ k| := by rw [abs_pow, ← pow_succ', Nat.sub_add_cancel hk]
      _ ≤ ∑ j : Fin k, |a j * b ^ (j : ℕ)| := by
        rw [he]
        exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin k, (H : ℤ) * |b| ^ (k - 1) := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul, abs_pow]
        exact mul_le_mul (h.2.2.2.1 j) (pow_le_pow_right₀ hb₁ (by omega))
          (by positivity) (by positivity)
      _ = _ := by simp [mul_assoc]
  have hle : |b| ≤ (k : ℤ) * H := le_of_mul_le_mul_right hp (by positivity)
  rw [← Int.natCast_natAbs] at hle
  have : b.natAbs ≤ k * H := by exact_mod_cast hle
  omega

/-! ## The product of two distinct integral roots divides the constant coefficient -/

open Polynomial

/-- Distinct integer roots give two successive monic factors over the integers.
The nonzero constant coefficient therefore bounds the product of their moduli. -/
theorem pair_root_bound {k H : ℕ} {a : Fin k → ℤ} {u : ℕ → ℤ}
    (h : IsSimpleRecurrence k H a u) {b c : ℤ}
    (hb : (recurrenceCharPoly a).IsRoot (b : ℚ))
    (hc : (recurrenceCharPoly a).IsRoot (c : ℚ)) (hne : b ≠ c) :
    b.natAbs * c.natAbs ≤ H := by
  have hk : 0 < k := by
    by_contra! h₀
    obtain rfl : k = 0 := by omega
    simp [recurrenceCharPoly, IsRoot.def] at hb
  let p : ℤ[X] := X ^ k - ∑ i : Fin k, C (a i) * X ^ (i : ℕ)
  have hm : p.map (Int.castRingHom ℚ) = recurrenceCharPoly a := by
    simp [p, recurrenceCharPoly, Polynomial.map_sum]
  have lift (z : ℤ) (hz : (recurrenceCharPoly a).IsRoot (z : ℚ)) : p.IsRoot z := by
    rw [← hm] at hz
    exact IsRoot.of_map (f := Int.castRingHom ℚ) hz Int.cast_injective
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr (lift b hb)
  have hqc := lift c hc
  rw [IsRoot.def, hq, eval_mul, eval_sub, eval_X, eval_C] at hqc
  obtain ⟨r, hr⟩ := dvd_iff_isRoot.mpr
    (show q.IsRoot c from (mul_eq_zero.mp hqc).resolve_left (sub_ne_zero.mpr hne.symm))
  have hd : b * c ∣ p.coeff 0 := by
    refine ⟨eval 0 r, ?_⟩
    rw [coeff_zero_eq_eval_zero, hq, hr]
    simp [mul_assoc]
  have hn : p.coeff 0 ≠ 0 := by
    intro he
    apply h.2.2.1
    rw [← hm, coeff_map, he, map_zero]
  let i₀ : Fin k := ⟨0, hk⟩
  have ha : p.coeff 0 = -a i₀ := by
    unfold p
    rw [coeff_sub, coeff_X_pow, ite_eq_right hk.ne, finsetSum_coeff,
      Finset.sum_eq_single i₀]
    · simp [i₀]
    · intro i _ hi
      rw [coeff_C_mul_X_pow, ite_eq_right (fun e ↦ hi (Fin.ext e.symm))]
    · simp
  have hl := Int.natAbs_le_of_dvd_ne_zero hd hn
  rw [Int.natAbs_mul, ha, Int.natAbs_neg] at hl
  have hi := h.2.2.2.1 i₀
  rw [← Int.natCast_natAbs] at hi
  exact hl.trans (by exact_mod_cast hi)

/-!
## Expansion of an integer recurrence with distinct integer roots

Right multiplication by the Vandermonde matrix matches an arbitrary initial row.
The characteristic equation then propagates the expansion to all indices.
-/

/-- Distinct integer characteristic roots give an exponential expansion over the reals. -/
theorem integer_expansion {k H : ℕ} {a : Fin k → ℤ} {u : ℕ → ℤ}
    (h : IsSimpleRecurrence k H a u) (b : Fin k → ℤ) (hb : Function.Injective b)
    (hr : ∀ i, (b i : ℝ) ^ k = ∑ j : Fin k, (a j : ℝ) * (b i : ℝ) ^ (j : ℕ)) :
    ∃ c : Fin k → ℝ, ∀ n : ℕ, (u n : ℝ) = ∑ i, c i * (b i : ℝ) ^ n := by
  have hv : IsUnit (Matrix.vandermonde fun i ↦ (b i : ℝ)) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
      Matrix.det_vandermonde_ne_zero_iff]
    intro i j hij
    exact hb (Int.cast_injective (α := ℝ) hij)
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
    have prev (j : Fin k) : (u (m + j) : ℝ) = ∑ i, c i * (b i : ℝ) ^ (m + j) :=
      ih (m + j) (Nat.add_lt_add_left j.isLt m)
    simp_rw [prev, pow_add, hr, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring

/-! ## From integer characteristic roots to two separated exponential sums -/

/-- The gap parameter only needs to bound magnitudes that have a larger competitor. -/
theorem integer_parities {k H L : ℕ} {a : Fin k → ℤ} {u : ℕ → ℤ}
    (h : IsSimpleRecurrence k H a u) (hk : 0 < k) (hH : 0 < H)
    (b : Fin k → ℤ) (hb : Function.Injective b)
    (hr : ∀ i, (recurrenceCharPoly a).IsRoot (b i : ℚ))
    (hl : ∀ i j, (b i).natAbs < (b j).natAbs → (b i).natAbs ≤ L) :
    ∀ r < 2, Separated (fun m ↦ u (2 * m + r)) k (1 + k * H) L := by
  let B := 1 + k * H
  have hB : 2 ≤ B := by
    have := Nat.mul_pos hk hH
    unfold B
    omega
  have eq (i : Fin k) : (b i : ℝ) ^ k = ∑ j : Fin k, (a j : ℝ) * (b i : ℝ) ^ (j : ℕ) := by
    have hi := hr i
    simp only [Polynomial.IsRoot, recurrenceCharPoly, Polynomial.eval_sub,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, sub_eq_zero] at hi
    exact_mod_cast hi
  have hp (i : Fin k) : 0 < (b i).natAbs := by
    refine Int.natAbs_pos.mpr fun hz ↦ h.2.2.1 ?_
    have hi := hr i
    rw [hz, Int.cast_zero, Polynomial.IsRoot, ← Polynomial.coeff_zero_eq_eval_zero] at hi
    exact hi
  obtain ⟨c, hc⟩ := integer_expansion h b hb eq
  intro r hr'
  refine collect_separated hB (fun i ↦ c i * (b i : ℝ) ^ r) (fun i ↦ (b i).natAbs)
    hp (fun i ↦ integer_root_bound h _ (eq i)) hl _ ?_ ?_
  · intro n
    rw [hc]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hs : ((b i).natAbs : ℝ) ^ 2 = (b i : ℝ) ^ 2 := by
      rw [← Int.cast_natCast (R := ℝ), Int.natCast_natAbs, Int.cast_abs, sq_abs]
    rw [hs, pow_add, pow_mul]
    ring
  · intro n hn
    have hle : H ≤ B := (Nat.le_mul_of_pos_left H hk).trans (by unfold B; omega)
    calc
      _ ≤ H * B ^ (2 * n + r) := recurrence_height h _
      _ ≤ B * B ^ (2 * n + r) := Nat.mul_le_mul_right _ hle
      _ = B ^ (2 * n + r + 1) := (pow_succ' _ _).symm
      _ ≤ B ^ (2 * k) := Nat.pow_le_pow_right (by omega) (by omega)

end ArithmeticJets.RealSign
