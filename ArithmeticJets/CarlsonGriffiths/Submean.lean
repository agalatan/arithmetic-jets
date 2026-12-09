module

public import Mathlib.Analysis.Complex.JensenFormula
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Tactic.FieldSimp

/-!
# Circle submeans for pluricanonical evaluation

Jensen's formula gives a submean inequality for every positive real power of the
norm of a holomorphic function. Normalizing the logarithm accommodates boundary
zeros, including for exponents strictly between zero and one.
-/

@[expose] public section

namespace ArithmeticJets.CG

open Metric Real MeromorphicOn

/-- Jensen's formula bounds the logarithm at any nonzero central value. -/
theorem log_norm_le_circleAverage {f : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hf : AnalyticOnNhd ℂ f (closedBall c |R|)) (hc : f c ≠ 0) :
    Real.log ‖f c‖ ≤ circleAverage (fun z ↦ Real.log ‖f z‖) c R := by
  rw [hf.circleAverage_log_norm hc]
  refine le_add_of_nonneg_left (finsum_nonneg fun u ↦ ?_)
  by_cases hu : u ∈ closedBall c |R|
  · refine mul_nonneg (mod_cast hf.divisor_nonneg u) ?_
    by_cases he : c = u
    · simp [he]
    rw [← div_eq_mul_inv, ← Real.log_abs, abs_div, abs_norm]
    apply Real.log_nonneg
    apply (one_le_div (norm_pos_iff.mpr (sub_ne_zero.mpr he))).2
    simpa [mem_closedBall, dist_eq_norm'] using hu
  · simp [hu]

/-- At the scale exp(1/p), the tangent estimate remains true at zero. -/
theorem scaled_log_le_rpow {p x y : ℝ} (hp : 0 < p) (hx : 0 < x) (hy : 0 ≤ y) :
    x ^ p * p * Real.log (Real.exp (1 / p) * y / x) ≤ y ^ p := by
  rcases hy.eq_or_lt with h | h
  · simp [← h, Real.zero_rpow hp.ne']
  rw [Real.log_div (by positivity) hx.ne', Real.log_mul (by positivity) h.ne', Real.log_exp,
    mul_assoc, mul_comm (x ^ p), ← le_div_iff₀ (by positivity : 0 < x ^ p),
    Real.rpow_def_of_pos h, Real.rpow_def_of_pos hx, ← Real.exp_sub]
  convert Real.add_one_le_exp (Real.log y * p - Real.log x * p) using 1
  field_simp
  ring

/-- The submean inequality also holds for fractional powers, even with zeros on the circle. -/
theorem norm_rpow_le_circleAverage {f : ℂ → ℂ} {c : ℂ} {R p : ℝ}
    (hf : AnalyticOnNhd ℂ f (closedBall c |R|)) (hp : 0 < p) :
    ‖f c‖ ^ p ≤ circleAverage (fun z ↦ ‖f z‖ ^ p) c R := by
  by_cases hc : f c = 0
  · rw [hc, norm_zero, Real.zero_rpow hp.ne']
    exact circleAverage_nonneg_of_nonneg fun _ _ ↦ by positivity
  let g : ℂ → ℂ := fun z ↦ (Real.exp (1 / p) : ℂ) * f z / f c
  have hg : AnalyticOnNhd ℂ g (closedBall c |R|) :=
    (analyticOnNhd_const.mul hf).div_const
  have hgc : g c = (Real.exp (1 / p) : ℂ) := mul_div_cancel_right₀ _ hc
  have hne : g c ≠ 0 := by rw [hgc]; exact_mod_cast (Real.exp_pos _).ne'
  have hglog := (hg.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
  have hi : CircleIntegrable (fun z ↦ ‖f z‖ ^ p) c R :=
    ((hf.mono sphere_subset_closedBall).continuousOn.norm.rpow_const
      (fun _ _ ↦ Or.inr hp.le)).circleIntegrable'
  calc
    ‖f c‖ ^ p = (‖f c‖ ^ p * p) * Real.log ‖g c‖ := by
      rw [hgc, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.log_exp]
      field_simp
    _ ≤ (‖f c‖ ^ p * p) * circleAverage (fun z ↦ Real.log ‖g z‖) c R :=
      mul_le_mul_of_nonneg_left (log_norm_le_circleAverage hg hne) (by positivity)
    _ = circleAverage ((‖f c‖ ^ p * p) • fun z ↦ Real.log ‖g z‖) c R :=
      by rw [circleAverage_smul, smul_eq_mul]
    _ ≤ _ := by
      refine circleAverage_mono hglog.const_smul hi fun z _ ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul, g, norm_div, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact scaled_log_le_rpow hp (norm_pos_iff.mpr hc) (norm_nonneg _)

/-- A complex line through the evaluation point gives a simultaneous circle estimate
in any number of variables. In the sup norm, a ball is a polydisk. -/
theorem norm_rpow_le_lineAverage {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {x v : E} {s : Set E} {p : ℝ} (hf : AnalyticOnNhd ℂ f s)
    (hline : ∀ z : ℂ, ‖z‖ ≤ 1 → x + z • v ∈ s) (hp : 0 < p) :
    ‖f x‖ ^ p ≤ circleAverage (fun z : ℂ ↦ ‖f (x + z • v)‖ ^ p) 0 1 := by
  have ha : AnalyticOnNhd ℂ (fun z : ℂ ↦ x + z • v) (closedBall 0 |(1 : ℝ)|) :=
    analyticOnNhd_const.add (analyticOnNhd_id.smul analyticOnNhd_const)
  have hm : Set.MapsTo (fun z : ℂ ↦ x + z • v) (closedBall 0 |(1 : ℝ)|) s :=
    fun z hz ↦ hline z (by simpa [mem_closedBall] using hz)
  simpa [Function.comp_def] using norm_rpow_le_circleAverage (hf.comp ha hm) hp

section Polydisk

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Every point of the closed affine polydisk with center `x` and the listed directions
belongs to `s`. The usual coordinate polydisk takes directions `rᵢ eᵢ`. -/
def polydiskIn (s : Set E) : List E → E → Prop
  | [], x => x ∈ s
  | v :: vs, x => ∀ z : ℂ, ‖z‖ ≤ 1 → polydiskIn s vs (x + z • v)

/-- Independent angular averages, one for each direction of an affine polydisk. -/
noncomputable def torusAverage (u : E → ℝ) : List E → E → ℝ
  | [], x => u x
  | v :: vs, x => circleAverage (fun z : ℂ ↦ torusAverage u vs (x + z • v)) 0 1

/-- The center belongs to any set containing its closed polydisk. -/
theorem mem_of_polydiskIn {s : Set E} {vs : List E} {x : E} (h : polydiskIn s vs x) :
    x ∈ s := by
  induction vs generalizing x with
  | nil => exact h
  | cons v vs ih =>
    rw [polydiskIn] at h
    simpa using ih (h 0 (by simp))

/-- The torus mean depends continuously on any continuous family of admissible centers. -/
theorem continuous_torusAverage {s : Set E} {u : E → ℝ} {vs : List E}
    {X : Type} [TopologicalSpace X] {x : X → E} (hu : ContinuousOn u s)
    (hx : Continuous x) (h : ∀ a, polydiskIn s vs (x a)) :
    Continuous (fun a ↦ torusAverage u vs (x a)) := by
  induction vs generalizing X with
  | nil => exact hu.comp_continuous hx h
  | cons v vs ih =>
    simp only [torusAverage, circleAverage_def]
    let F (a : X) (t : ℝ) := torusAverage u vs (x a + circleMap 0 1 t • v)
    have hF : Continuous (Function.uncurry F) := by
      apply ih (x := fun a : X × ℝ ↦ x a.1 + circleMap 0 1 a.2 • v)
      · exact (hx.comp continuous_fst).add
          (((continuous_circleMap 0 1).comp continuous_snd).smul continuous_const)
      · intro a
        simp only [polydiskIn] at h
        exact h a.1 _ (by simp)
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := MeasureTheory.volume) hF 0 (2 * π)).const_smul (2 * π)⁻¹

/-- Average over the distinguished boundary of the parameter polydisk, then map
each parameter tuple to the affine space using the given directions. With dependent
directions this image can meet the interior of the affine image of the polydisk. -/
theorem norm_rpow_le_torusAverage {s : Set E} {f : E → ℂ} {vs : List E} {x : E} {p : ℝ}
    (hf : AnalyticOnNhd ℂ f s) (h : polydiskIn s vs x) (hp : 0 < p) :
    ‖f x‖ ^ p ≤ torusAverage (fun y ↦ ‖f y‖ ^ p) vs x := by
  have hu := hf.continuousOn.norm.rpow_const (p := p) (fun _ _ ↦ Or.inr hp.le)
  induction vs generalizing x with
  | nil => exact le_rfl
  | cons v vs ih =>
    rw [polydiskIn] at h
    have hc : Continuous (fun t : ℝ ↦ x + circleMap 0 1 t • v) :=
      continuous_const.add ((continuous_circleMap 0 1).smul continuous_const)
    have hm (t : ℝ) := h (circleMap 0 1 t) (by simp)
    refine (norm_rpow_le_lineAverage hf (v := v)
      (fun z hz ↦ mem_of_polydiskIn (h z hz)) hp).trans ?_
    rw [torusAverage]
    refine circleAverage_mono ?_ ?_ fun z hz ↦ ih (h z ?_)
    · exact (hu.comp_continuous hc fun t ↦ mem_of_polydiskIn (hm t)).intervalIntegrable _ _
    · exact (continuous_torusAverage hu hc hm).intervalIntegrable _ _
    · exact le_of_eq (by simpa [mem_sphere] using hz)

end Polydisk

end ArithmeticJets.CG
