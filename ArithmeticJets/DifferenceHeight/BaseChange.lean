module

public import ArithmeticJets.DifferenceHeight
public import ArithmeticJets.DifferenceHeight.FinitePart
public import ArithmeticJets.DifferenceHeight.InfinitePart
public import ArithmeticJets.DifferenceHeight.IntegralCoordinates

/-!
# Projective and difference heights after a field extension

The unnormalized logarithmic height scales by the relative degree. Dividing by
the degree over a fixed ground field consequently gives the same answer in
every larger number field.
-/

@[expose] public section

set_option autoImplicit false

namespace ArithmeticJets.DifferenceHeight

open NumberField Height Module

variable {ι K L : Type} [Finite ι] [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L]

/-- Multiplicative projective height scales by the relative degree, even at the zero tuple. -/
theorem mulHeight_map (x : ι → K) :
    mulHeight (fun i ↦ algebraMap K L (x i)) = mulHeight x ^ finrank K L := by
  apply extend_integral_height
  intro z hz
  have hk : (fun i ↦ (z i : K)) ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
    exact Function.ne_iff.mpr ⟨i,
      (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr hi⟩
  have hl : (fun i ↦ algebraMap K L (z i)) ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hk
    exact Function.ne_iff.mpr ⟨i, (map_ne_zero_iff _ (algebraMap K L).injective).mpr hi⟩
  rw [NumberField.mulHeight_eq hl, NumberField.mulHeight_eq hk, mul_pow,
    infinite_part_map (L := L) (fun i ↦ (z i : K)), finite_part_map (L := L) z hz]

/-- Logarithmic projective height is multiplied by the relative degree. -/
theorem logHeight_map (x : ι → K) :
    logHeight (fun i ↦ algebraMap K L (x i)) = finrank K L * logHeight x := by
  rw [logHeight_eq_log_mulHeight, mulHeight_map, Real.log_pow, logHeight_eq_log_mulHeight]

variable (F : Type) [Field F] [NumberField F] [Algebra F K] [Algebra F L] [IsScalarTower F K L]

/-- Normalizing over the same ground field makes logarithmic height invariant. -/
theorem normalized_logHeight_map (x : ι → K) :
    logHeight (fun i ↦ algebraMap K L (x i)) / finrank F L = logHeight x / finrank F K := by
  have hd : (finrank K L : ℝ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := K) (M := L)).ne'
  rw [logHeight_map, ← Module.finrank_mul_finrank F K L, Nat.cast_mul,
    mul_comm (finrank F K : ℝ), mul_div_mul_left _ _ hd]

/-- The normalized height of all ordered differences is unchanged in a larger field. -/
theorem normalized_height_map (y : ι → K) :
    height (fun i ↦ algebraMap K L (y i)) / finrank F L = height y / finrank F K := by
  unfold height
  simpa only [map_sub] using
    normalized_logHeight_map (L := L) F (fun p : ι × ι ↦ y p.1 - y p.2)

end ArithmeticJets.DifferenceHeight
