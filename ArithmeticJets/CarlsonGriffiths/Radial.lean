module

public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# The local Carlson–Griffiths pole threshold

We compute the full mass at the logarithmic endpoint and prove the exact integrability
criterion for a real radial exponent on a punctured chart of radius at most one.
-/

open Filter MeasureTheory Set Real
open scoped Topology

namespace ArithmeticJets.CG

public section

/-- The density of the weighted radial measure for exponent `s`. -/
noncomputable def radial (s x : ℝ) : ℝ := x ^ s / (1 - log x) ^ 2

/-- At exponent `-1` the logarithmic weight makes the puncture integrable.
The primitive extends to zero by zero, giving the exact mass. -/
theorem radial_endpoint {R : ℝ} (hR : 0 < R) (hR₁ : R ≤ 1) :
    IntegrableOn (radial (-1)) (Ioo 0 R) ∧
      (∫ x in Ioo 0 R, radial (-1) x) = (1 - log R)⁻¹ := by
  let F : ℝ → ℝ := fun x ↦ (1 - log x)⁻¹
  have hd : ∀ x ∈ Ioc 0 R, HasDerivAt F (radial (-1) x) x := by
    intro x hx
    have hu : 0 < 1 - log x := by linarith [log_nonpos hx.1.le (hx.2.trans hR₁)]
    convert ((hasDerivAt_log hx.1.ne').const_sub 1).inv hu.ne' using 1
    simp [radial, Real.rpow_neg_one]
  let G := Function.update F 0 0
  have hc : ContinuousOn G (Icc 0 R) := by
    unfold G
    rw [continuousOn_update_iff, Icc_sdiff_left]
    refine ⟨fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt, fun _ ↦ ?_⟩
    have ht : Tendsto (fun x ↦ 1 - log x) (𝓝[>] 0) atTop := by
      simpa only [sub_eq_add_neg] using
        tendsto_atTop_add_const_left _ 1 (tendsto_neg_atTop_iff.mpr tendsto_log_nhdsGT_zero)
    exact (tendsto_inv_atTop_zero.comp ht).mono_left (nhdsWithin_mono _ Ioc_subset_Ioi_self)
  have hg : ∀ x ∈ Ioo 0 R, HasDerivAt G (radial (-1) x) x := by
    intro x hx
    apply (hd x ⟨hx.1, hx.2.le⟩).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hx.1] with y hy using Function.update_of_ne (ne_of_gt hy) _ _
  have hi := intervalIntegral.integrableOn_deriv_of_nonneg hc hg (by
    intro x hx
    exact div_nonneg (Real.rpow_nonneg hx.1.le _) (sq_nonneg _))
  refine ⟨Iff.mp integrableOn_Ioc_iff_integrableOn_Ioo hi, ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.le hc hg
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mpr hi)]
  simp [G, F, hR.ne']

/-- The squared logarithmic denominator permits equality at the critical exponent. -/
theorem radial_integrable_iff {R s : ℝ} (hR : 0 < R) (hR₁ : R ≤ 1) :
    IntegrableOn (radial s) (Ioo 0 R) ↔ -1 ≤ s := by
  constructor
  · intro hi
    by_contra! hs
    -- Absorb the logarithmic square into a power small enough to preserve divergence.
    let d := min 1 ((-1 - s) / 2)
    have hd : 0 < d := lt_min zero_lt_one (by linarith)
    have hd₁ : d ≤ 1 := min_le_left _ _
    have hs' : s + d * 2 ≤ -1 := by linarith [show d ≤ (-1 - s) / 2 from min_le_right _ _]
    have hi' : IntegrableOn (fun x : ℝ ↦ x ^ (s + d * 2)) (Ioo 0 R) := by
      refine (hi.const_mul (d⁻¹ ^ 2)).mono' ?_ ?_
      · exact (measurable_id.pow measurable_const).aestronglyMeasurable
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hx₀ := hx.1
      have hx₁ := hx.2.le.trans hR₁
      have hu : 0 < 1 - log x := by linarith [log_nonpos hx₀.le hx₁]
      have hlog := log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx₀ (-d))
      rw [log_rpow hx₀] at hlog
      have hb : 1 - log x ≤ d⁻¹ * x ^ (-d) := by
        rw [← div_eq_inv_mul, le_div_iff₀ hd]
        linarith
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hx₀.le _)]
      unfold radial
      rw [← mul_div_assoc, le_div_iff₀ (sq_pos_of_pos hu)]
      calc
        _ ≤ x ^ (s + d * 2) * (d⁻¹ * x ^ (-d)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.le hb _) (Real.rpow_nonneg hx₀.le _)
        _ = d⁻¹ ^ 2 * x ^ s := by
          rw [mul_pow, mul_left_comm, ← Real.rpow_mul_natCast hx₀.le, ← Real.rpow_add hx₀]
          norm_num
    exact hs'.not_gt ((intervalIntegral.integrableOn_Ioo_rpow_iff hR).mp hi')
  · intro hs
    refine (radial_endpoint hR hR₁).1.mono' ?_ ?_
    · exact ((measurable_id.pow measurable_const).div
        ((measurable_const.sub measurable_id.log).pow measurable_const)).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    unfold radial
    rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hx.1.le _) (sq_nonneg _))]
    exact div_le_div_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge hx.1 (hx.2.le.trans hR₁) hs) (sq_nonneg _)

/-- The exponent `1 - 2a/m` from the polar-coordinate mass is integrable exactly for `a ≤ m`. -/
theorem radial_pole_iff {R a m : ℝ} (hR : 0 < R) (hR₁ : R ≤ 1) (hm : 0 < m) :
    IntegrableOn (radial (1 - 2 * a / m)) (Ioo 0 R) ↔ a ≤ m := by
  rw [radial_integrable_iff hR hR₁, le_sub_comm, div_le_iff₀ hm]
  constructor <;> intro h <;> linarith

end

end ArithmeticJets.CG
