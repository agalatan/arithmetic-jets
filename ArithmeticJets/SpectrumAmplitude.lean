-- ArithmeticJets/SpectrumAmplitude.lean
module

public import ArithmeticJets.SpectrumCollect
public import ArithmeticJets.SpectrumCross
public import ArithmeticJets.SpectrumNorm

/-!
# Two-sided bounds after cancellation on a parity

For the upper bound we estimate the contributions separately. For the lower bound
we take the product over the spectrum only after putting the sum over a common
denominator. All power estimates use B = 1 + k H.
-/

@[expose] public section
namespace ArithmeticJets.RealSign

open Polynomial

/-- If a nonzero amplitude times a bounded denominator is an integer polynomial
value, its reciprocal is bounded without needing an explicit inverse. -/
theorem projected_lower {k B d e : ℕ} (hB : 2 ≤ B) (b : Fin k → ℝ)
    (hh : (∏ i, max 1 |b i|) ≤ (B : ℝ)) (P : ℤ[X])
    (hp : 1 ≤ ∏ i : Fin k, (if valueAt P (b i) = 0 then 1 else |valueAt P (b i)|))
    (hu : ∀ x : ℝ, |valueAt P x| ≤ (B : ℝ) ^ d * (max 1 |x|) ^ e)
    (hd : d * k + e ≤ 7 * k) (i : Fin k) {A t : ℝ} (ha : A ≠ 0) (ht : t ≠ 0)
    (ht' : |t| ≤ (B : ℝ) ^ (4 * k)) (he : valueAt P (b i) = A * t) :
    1 ≤ |A| * (B : ℝ) ^ (11 * k) := by
  have hn : valueAt P (b i) ≠ 0 := he.symm ▸ mul_ne_zero ha ht
  have h := (spectrum_norm hB b hh P hp hu i hn).1
  change 1 ≤ |valueAt P (b i)| * _ at h
  have h₁ : 1 ≤ (B : ℝ) := by exact_mod_cast (show 1 ≤ B by omega)
  rw [he, abs_mul, mul_assoc] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
  calc
    _ ≤ (B : ℝ) ^ (4 * k) * (B : ℝ) ^ (7 * k) :=
      mul_le_mul ht' (pow_le_pow_right₀ h₁ hd) (by positivity) (by positivity)
    _ = _ := by rw [← pow_add]; ring

/-- Bound every grouped amplitude from above and every active one from below. -/
theorem amplitude_bounds {k B : ℕ} (hk : 0 < k) (hB : 2 ≤ B) (b c : Fin k → ℝ)
    (hb : Function.Injective b) (hpos : ∀ i, b i ≠ 0)
    (hh : (∏ i, max 1 |b i|) ≤ (B : ℝ))
    (hp : ∀ P : ℤ[X], 1 ≤ ∏ i : Fin k,
      (if valueAt P (b i) = 0 then 1 else |valueAt P (b i)|))
    (N D : ℤ[X]) (he : ∀ i, valueAt D (b i) ≠ 0 ∧ valueAt N (b i) = c i * valueAt D (b i))
    (hu : ∀ x : ℝ, |valueAt N x| ≤ (B : ℝ) ^ 2 * (max 1 |x|) ^ (k - 1) ∧
      |valueAt D x| ≤ (B : ℝ) ^ 2 * (max 1 |x|) ^ (k - 1))
    (r : ℕ) (hr : r < 2) (i : Fin k) (hi : grouped b c r i ≠ 0) :
    |grouped b c r i| ≤ (B : ℝ) ^ (6 * k) ∧
    1 ≤ |grouped b c r i| * (B : ℝ) ^ (11 * k) := by
  have h₂ : 2 ≤ (B : ℝ) := by exact_mod_cast hB
  have h₁ : 1 ≤ (B : ℝ) := by linarith
  have num := parityNum_bound hk N hr (fun x ↦ (hu x).1)
  have den (j : Fin k) := spectrum_norm hB b hh D (hp D) (fun x ↦ (hu x).2) j (he j).1
  have hd (j : Fin k) : |valueAt D (b j)| ≤ (B : ℝ) ^ (2 * k) :=
    (den j).2.trans (pow_le_pow_right₀ h₁ (by omega))
  have eq (j : Fin k) : valueAt (parityNum N r) (b j) = c j * b j ^ r * valueAt D (b j) := by
    rw [parityNum_eval, (he j).2]
    ring
  have term (j : Fin k) : |c j * b j ^ r| ≤ (B : ℝ) ^ (5 * k) := by
    by_cases hz : valueAt (parityNum N r) (b j) = 0
    · have h := (mul_eq_zero.mp ((eq j).symm.trans hz)).resolve_right (he j).1
      rw [h, abs_zero]
      positivity
    have hu' := (spectrum_norm hB b hh (parityNum N r) (hp _) num j hz).2
    calc
      _ ≤ |c j * b j ^ r| * (|valueAt D (b j)| * (B : ℝ) ^ (2 * k + (k - 1))) :=
        le_mul_of_one_le_right (abs_nonneg _) (den j).1
      _ = |valueAt (parityNum N r) (b j)| * (B : ℝ) ^ (2 * k + (k - 1)) := by
        rw [← mul_assoc, ← abs_mul, eq]
      _ ≤ (B : ℝ) ^ (2 + k) * (B : ℝ) ^ (2 * k + (k - 1)) :=
        mul_le_mul_of_nonneg_right hu' (by positivity)
      _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ h₁ (by omega)
  rcases grouped_cases b c hb hpos r i with hs | ⟨j, _, hj, hs⟩
  · refine ⟨hs.symm ▸ (term i).trans (pow_le_pow_right₀ h₁ (by omega : 5 * k ≤ 6 * k)), ?_⟩
    refine projected_lower hB b hh (parityNum N r) (hp _) num (by omega) i hi (he i).1
      ((hd i).trans (pow_le_pow_right₀ h₁ (by omega))) ?_
    rw [hs, eq]
  constructor
  · rw [hs]
    calc
      _ ≤ _ := abs_add_le _ _
      _ ≤ (B : ℝ) ^ (5 * k) + (B : ℝ) ^ (5 * k) := add_le_add (term i) (term j)
      _ ≤ (B : ℝ) ^ (5 * k + 1) := by
        rw [← two_mul, pow_succ']
        exact mul_le_mul_of_nonneg_right h₂ (by positivity)
      _ ≤ _ := pow_le_pow_right₀ h₁ (by omega)
  · have hc := oppositeNum_bound hk hB N D hr (fun x ↦ (hu x).1) (fun x ↦ (hu x).2)
    refine projected_lower hB b hh (oppositeNum N D r) (hp _) hc (by omega) i hi
      (mul_ne_zero (he i).1 (he j).1) ?_ ?_
    · rw [abs_mul, show 4 * k = 2 * k + 2 * k by omega, pow_add]
      exact mul_le_mul (hd i) (hd j) (abs_nonneg _) (by positivity)
    · rw [oppositeNum_eval, ← hj, eq, eq, hs]
      ring

end ArithmeticJets.RealSign
