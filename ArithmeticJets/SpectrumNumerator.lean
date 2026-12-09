-- ArithmeticJets/SpectrumNumerator.lean
module

public import ArithmeticJets.SkolemProblem
public import Mathlib.Tactic

/-!
# An integral numerator for the coefficients of a simple recurrence

Apply the moment functional T^j ↦ u j to the divided difference of the
characteristic polynomial at T and X. At a root, every other component
vanishes, leaving its amplitude times the derivative. This only uses the
first k samples and gives a common height estimate for both polynomials.
-/

@[expose] public section
namespace ArithmeticJets.RealSign

open ArithmeticJets.ExplicitBounds Polynomial

/-- Apply the coefficients of the characteristic polynomial to a list of moments. -/
noncomputable def charMoment {k : ℕ} (a : Fin k → ℤ) (f : ℕ → ℝ) : ℝ :=
  f k - ∑ j : Fin k, (a j : ℝ) * f j

/-- The diagonal of the divided difference is the derivative. -/
theorem charMoment_derivative {k H : ℕ} {a : Fin k → ℤ} {u : ℕ → ℤ}
    (h : IsSimpleRecurrence k H a u) {x : ℝ}
    (hx : x ^ k = ∑ j : Fin k, (a j : ℝ) * x ^ (j : ℕ)) :
    charMoment a (fun m ↦ m * x ^ (m - 1)) ≠ 0 := by
  have hz : (recurrenceCharPoly a).eval₂ (Rat.castHom ℝ) x = 0 := by
    simp only [recurrenceCharPoly, eval₂_sub, eval₂_finsetSum, eval₂_mul, eval₂_C,
      eval₂_X_pow]
    simp only [map_intCast, hx, sub_self]
  have hd := h.2.1.eval₂_derivative_ne_zero (Rat.castHom ℝ) hz
  simp only [recurrenceCharPoly, map_sub, derivative_sum, derivative_C_mul, derivative_X_pow,
    eval₂_sub, eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_X_pow] at hd
  simpa only [map_intCast, map_natCast, charMoment] using hd

/-- Off the diagonal the divided difference vanishes at two characteristic roots. -/
theorem charMoment_vanish {k : ℕ} {a : Fin k → ℤ} {x y : ℝ}
    (hx : x ^ k = ∑ j : Fin k, (a j : ℝ) * x ^ (j : ℕ))
    (hy : y ^ k = ∑ j : Fin k, (a j : ℝ) * y ^ (j : ℕ)) (hne : x ≠ y) :
    charMoment a (fun m ↦ ∑ i ∈ Finset.range m, x ^ i * y ^ (m - 1 - i)) = 0 := by
  apply (mul_eq_zero.mp ?_).resolve_right (sub_ne_zero.mpr hne)
  unfold charMoment
  rw [sub_mul, geom_sum₂_mul, Finset.sum_mul, hx, hy, ← Finset.sum_sub_distrib]
  apply sub_eq_zero.mpr
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_assoc, geom_sum₂_mul, mul_sub]

/-- At each root the moment functional isolates precisely one amplitude. -/
theorem charMoment_project {k : ℕ} (a : Fin k → ℤ) (u : ℕ → ℤ) (b c : Fin k → ℝ)
    (hb : Function.Injective b)
    (hr : ∀ i, b i ^ k = ∑ j : Fin k, (a j : ℝ) * b i ^ (j : ℕ))
    (hc : ∀ n : ℕ, (u n : ℝ) = ∑ i, c i * b i ^ n) (i : Fin k) :
    charMoment a (fun m ↦ ∑ j ∈ Finset.range m, (u j : ℝ) * b i ^ (m - 1 - j)) =
      c i * charMoment a (fun m ↦ m * b i ^ (m - 1)) := by
  let f (l : Fin k) (m : ℕ) := ∑ j ∈ Finset.range m, b l ^ j * b i ^ (m - 1 - j)
  have he (m : ℕ) :
      ∑ j ∈ Finset.range m, (u j : ℝ) * b i ^ (m - 1 - j) = ∑ l, c l * f l m := by
    simp_rw [hc, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp only [f, Finset.mul_sum]
  have ht : charMoment a (fun m ↦ ∑ l, c l * f l m) = ∑ l, c l * charMoment a (f l) := by
    simp only [charMoment, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_left_comm _ _ _
  rw [funext he, ht, Finset.sum_eq_single i]
  · simp only [f, geom_sum₂_self]
  · intro l _ hli
    exact mul_eq_zero_of_right _ (charMoment_vanish (hr l) (hr i) (hb.ne hli))
  · simp

/-- The height loss from the characteristic polynomial is at most 1 + kH. -/
theorem charMoment_height {k H : ℕ} {a : Fin k → ℤ} {u : ℕ → ℤ}
    (h : IsSimpleRecurrence k H a u) {f : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ m ≤ k, |f m| ≤ (k : ℝ) * H * M) :
    |charMoment a f| ≤ ((1 + k * H : ℕ) : ℝ) ^ 2 * M := by
  let L : ℝ := k * (H : ℝ) * M
  calc
    _ ≤ |f k| + |∑ j : Fin k, (a j : ℝ) * f j| := abs_sub _ _
    _ ≤ L + ∑ j : Fin k, |(a j : ℝ) * f j| :=
      add_le_add (hf _ le_rfl) (Finset.abs_sum_le_sum_abs _ _)
    _ ≤ L + ∑ _j : Fin k, (H : ℝ) * L := by
      refine add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [abs_mul]
      exact mul_le_mul (by exact_mod_cast h.2.2.2.1 j) (hf _ j.isLt.le)
        (abs_nonneg _) (by positivity)
    _ = (1 + (k : ℝ) * H) * L := by simp; ring
    _ ≤ (1 + (k : ℝ) * H) * ((1 + (k : ℝ) * H) * M) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (by positivity)) hM) (by positivity)
    _ = _ := by push_cast; ring

/-- A common pair of integer polynomials represents every amplitude, with
uniform pointwise bounds even away from the roots. -/
theorem spectrum_numerator {k H : ℕ} {a : Fin k → ℤ} {u : ℕ → ℤ}
    (h : IsSimpleRecurrence k H a u) (hk : 0 < k) (hH : 0 < H) (b c : Fin k → ℝ)
    (hb : Function.Injective b)
    (hr : ∀ i, b i ^ k = ∑ j : Fin k, (a j : ℝ) * b i ^ (j : ℕ))
    (hc : ∀ n : ℕ, (u n : ℝ) = ∑ i, c i * b i ^ n) :
    ∃ N D : Polynomial ℤ, (∀ i, D.eval₂ (Int.castRingHom ℝ) (b i) ≠ 0 ∧
      N.eval₂ (Int.castRingHom ℝ) (b i) = c i * D.eval₂ (Int.castRingHom ℝ) (b i)) ∧
      ∀ x : ℝ, |N.eval₂ (Int.castRingHom ℝ) x| ≤
        ((1 + k * H : ℕ) : ℝ) ^ 2 * (max 1 |x|) ^ (k - 1) ∧
        |D.eval₂ (Int.castRingHom ℝ) x| ≤
        ((1 + k * H : ℕ) : ℝ) ^ 2 * (max 1 |x|) ^ (k - 1) := by
  let W (p : ℕ → Polynomial ℤ) := p k - ∑ j : Fin k, C (a j) * p j
  let N := W fun m ↦ ∑ j ∈ Finset.range m, C (u j) * X ^ (m - 1 - j)
  let D := W fun m ↦ C (m : ℤ) * X ^ (m - 1)
  have he (x : ℝ) : N.eval₂ (Int.castRingHom ℝ) x =
      charMoment a (fun m ↦ ∑ j ∈ Finset.range m, (u j : ℝ) * x ^ (m - 1 - j)) := by
    simp only [N, W, charMoment, eval₂_sub, eval₂_finsetSum, eval₂_mul,
      eval₂_C, eval₂_X_pow]
    rfl
  have hd (x : ℝ) : D.eval₂ (Int.castRingHom ℝ) x =
      charMoment a (fun m ↦ m * x ^ (m - 1)) := by
    simp only [D, W, charMoment, eval₂_sub, eval₂_finsetSum, eval₂_mul,
      eval₂_C, eval₂_X_pow]
    simp
  refine ⟨N, D, ?_, ?_⟩
  · intro i
    rw [he, hd]
    exact ⟨charMoment_derivative h (hr i), charMoment_project a u b c hb hr hc i⟩
  intro x
  rw [he, hd]
  let R := max 1 |x|
  have hR : 1 ≤ R := le_max_left _ _
  have hx (n : ℕ) (hn : n < k) : |x ^ n| ≤ R ^ (k - 1) := by
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) (le_max_right 1 |x|) _).trans
      (pow_le_pow_right₀ hR (by omega))
  constructor
  · apply charMoment_height h (by positivity)
    intro m hm
    calc
      _ ≤ ∑ j ∈ Finset.range m, |(u j : ℝ) * x ^ (m - 1 - j)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range m, (H : ℝ) * R ^ (k - 1) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hu := h.2.2.2.2 j ((Finset.mem_range.mp hj).trans_le hm)
        rw [abs_mul]
        exact mul_le_mul (by exact_mod_cast hu) (hx _ (by omega))
          (abs_nonneg _) (by positivity)
      _ = (m : ℝ) * (H * R ^ (k - 1)) := by simp
      _ ≤ _ := by
        rw [mul_assoc (k : ℝ)]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (by positivity)
  · apply charMoment_height h (by positivity)
    intro m hm
    rw [abs_mul, Nat.abs_cast]
    exact mul_le_mul (by exact_mod_cast hm.trans (Nat.le_mul_of_pos_right k hH))
      (hx _ (by omega)) (abs_nonneg _) (by positivity)

end ArithmeticJets.RealSign
