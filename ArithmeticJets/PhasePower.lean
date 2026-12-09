-- ArithmeticJets/PhasePower.lean
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic

/-! # A bounded power in the closed left half-plane

Conjugate separation bounds the absolute argument from below. Take the first multiple
of this argument that reaches a quarter turn.
-/

@[expose] public section
namespace ArithmeticJets.SignGap

open Real

/-- A relative gap from the conjugate suffices, even at very small or large radii. -/
theorem phase_power {D : ℕ} (hD : 0 < D) (z : ℂ) (hz : z ≠ 0)
    (h : z.re ≤ 0 ∨ ‖z‖ ≤ (D : ℝ) * ‖z - star z‖) :
    ∃ n : ℕ, n ≤ 4 * D ∧ (z ^ n).re ≤ 0 := by
  rcases h with hr | hg
  · exact ⟨1, by omega, by simpa using hr⟩
  have he : z - star z = (2 * z.im : ℝ) * Complex.I := by
    apply Complex.ext <;> simp
    ring
  rw [he, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), ← Complex.norm_mul_sin_arg z,
    abs_mul, abs_of_nonneg (norm_nonneg z)] at hg
  have hl : 1 ≤ 2 * D * |z.arg| := by
    apply le_trans _ (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs
      (by positivity : 0 ≤ 2 * (D : ℝ)))
    apply (mul_le_mul_iff_right₀ (norm_pos_iff.mpr hz)).mp
    linarith
  have hp : 0 < |z.arg| := pos_of_mul_pos_right (zero_lt_one.trans_le hl) (by positivity)
  let n := ⌈π / 2 / |z.arg|⌉₊
  have hn : n ≤ 4 * D := by
    apply Nat.ceil_le.mpr
    rw [div_le_iff₀ hp]
    push_cast
    linarith [Real.pi_le_four]
  have h₁ : π / 2 ≤ n * |z.arg| := (div_le_iff₀ hp).mp (Nat.le_ceil _)
  have h₂ : (n : ℝ) * |z.arg| ≤ π + π / 2 := by
    have hu : (n : ℝ) < π / 2 / |z.arg| + 1 := Nat.ceil_lt_add_one (by positivity)
    have hm := mul_lt_mul_of_pos_right hu hp
    rw [add_mul, div_mul_cancel₀ _ hp.ne', one_mul] at hm
    linarith [Complex.abs_arg_le_pi z]
  refine ⟨n, hn, ?_⟩
  rw [← Complex.norm_mul_cos_arg]
  apply mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _)
  rw [← Real.Angle.cos_coe, Complex.arg_pow_coe_angle, ← Real.Angle.coe_nsmul,
    Real.Angle.cos_coe, nsmul_eq_mul, ← Real.cos_abs, abs_mul, Nat.abs_cast]
  exact Real.cos_nonpos_of_pi_div_two_le_of_le h₁ h₂

end ArithmeticJets.SignGap
