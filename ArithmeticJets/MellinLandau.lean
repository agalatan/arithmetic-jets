/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ArithmeticJets
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# Mellin–Landau Positivity, Sparse Hölder-Strip Sampling, and Bohr Orthogonality

This module formalizes Theory Roadmap Pillar #4 (`README.md` §§5–6,
`ArithmeticJetTheory.tex` §§5–6):

1. **Exact Mellin–LCM Ramp Transform & Zeta Logarithmic-Derivative Link (`ramp_mellin_integral`,
   `ramp_mellin_vonMangoldt_eq_neg_logDeriv_zeta`):**
   Proves `∫_{t > a} (t^2 - a^2) t^(-s - 3) dt = (2 / (s (s + 2))) a^(-s)` for all `s > 0, a > 0`,
   and sums the weighted integrals against `ArithmeticFunction.vonMangoldt` for `s > 1` to recover
   `(2 / (s (s + 2))) * (-ζ'(s) / ζ(s))`.
2. **Landau Real-Axis Positivity (`mellin_antitone`, `mellin_midpoint_log_convex`,
   `mellin_offaxis_le`):**
   On the domain of convergence (`IntegrableOn`), proves monotonicity of nonnegative Mellin
   integrals supported on `[1, ∞)`, midpoint log-convexity `M((σ₁ + σ₂)/2)^2 ≤ M(σ₁) M(σ₂)` on
   `(0, ∞)`, and off-axis cosine domination `|∫ F(t) t^(-σ) cos(τ log t) dt| ≤ ∫ F(t) t^(-σ) dt`.
3. **Sparse Subsequence Hölder-Strip Sampling (`holder_strip_sampling`):**
   Along `x_k = (A / 2) log k` (`A > 0, k ≥ 1`), proves that local Hölder control
   `|Z(x + h) - Z(x)| ≤ C e^(b x) √h` on `x ≥ 0, 0 ≤ h ≤ A / 2` forces
   `|Z(x) - Z(x_k)| ≤ C √(A / 2) e^((b - 1 / A) x_k)` on `[x_k, x_{k+1}]` with strictly positive
   exponent gain `1 / A > 0`.
4. **Bohr Almost-Periodic Mean-Value Orthogonality (`bohr_mean_cos`,
   `bohr_trig_poly_freq_bound`):**
   Evaluates `(1 / (2T)) ∫_{-T}^T cos(δ x) dx` (`1` if `δ = 0`, `sin(δ T) / (δ T)` with absolute
   bound `≤ 1 / (T |δ|)` if `δ ≠ 0`) and bounds finite-window cross-talk in critical-line
   trigonometric polynomials to recover individual amplitudes as `T → +∞`.
-/

@[expose] public section

namespace ArithmeticJets.MellinLandau

open Finset Filter MeasureTheory

/-! ## Section 1: Exact Mellin–LCM Ramp Transform and Zeta Logarithmic Derivative -/

/-- Exact antiderivative `-t^(-s)/s + a^2 t^(-s-2)/(s+2)` of `(t^2 - a^2) t^(-s - 3)`. -/
noncomputable def rampMellinPrimitive (s a t : ℝ) : ℝ :=
  -t ^ (-s) / s + a ^ 2 * t ^ (-s - 2) / (s + 2)

/-- Derivative of `rampMellinPrimitive s a` on `(0, ∞)` for `s > 0`. -/
theorem rampMellinPrimitive_hasDerivAt {s a t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    HasDerivAt (rampMellinPrimitive s a) ((t ^ 2 - a ^ 2) * t ^ (-s - 3)) t := by
  have hs_ne : s ≠ 0 := hs.ne'
  have hs2_ne : s + 2 ≠ 0 := by linarith
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ (-s)) ((-s) * t ^ (-s - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  have h2 : HasDerivAt (fun x : ℝ ↦ x ^ (-s - 2)) ((-s - 2) * t ^ (-s - 2 - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  have hcomb : HasDerivAt (rampMellinPrimitive s a)
      (-((-s) * t ^ (-s - 1)) / s + a ^ 2 * ((-s - 2) * t ^ (-s - 2 - 1)) / (s + 2)) t := by
    unfold rampMellinPrimitive
    exact (h1.neg.div_const s).add ((h2.const_mul (a ^ 2)).div_const (s + 2))
  convert hcomb using 1
  have ht2 : t ^ 2 * t ^ (-s - 3) = t ^ (-s - 1) := by
    rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht]
    push_cast
    ring_nf
  have hexp : -s - 2 - 1 = -s - 3 := by ring
  rw [hexp]
  have hfirst : -(-s * t ^ (-s - 1)) / s = t ^ (-s - 1) := by
    field_simp
  have hsecond : a ^ 2 * ((-s - 2) * t ^ (-s - 3)) / (s + 2) = -(a ^ 2 * t ^ (-s - 3)) := by
    have hneg : (-s - 2) = -(s + 2) := by ring
    rw [hneg]
    field_simp
  rw [hfirst, hsecond, sub_mul, ht2, sub_eq_add_neg]

lemma rampMellinPrimitive_tendsto_zero {s : ℝ} (hs : 0 < s) (a : ℝ) :
    Tendsto (rampMellinPrimitive s a) atTop (nhds 0) := by
  have hs2 : 0 < s + 2 := by linarith
  have ht1 : Tendsto (fun t : ℝ ↦ t ^ (-s)) atTop (nhds 0) :=
    tendsto_rpow_neg_atTop hs
  have ht2' : Tendsto (fun t : ℝ ↦ t ^ (-(s + 2))) atTop (nhds 0) :=
    tendsto_rpow_neg_atTop hs2
  have ht2 : Tendsto (fun t : ℝ ↦ t ^ (-s - 2)) atTop (nhds 0) := by
    convert ht2' using 1
    funext t
    ring_nf
  have hcomb := ((ht1.neg.div_const s).add ((ht2.const_mul (a ^ 2)).div_const (s + 2)))
  unfold rampMellinPrimitive
  simpa using hcomb

/-- Integrability of `(t^2 - a^2) t^(-s - 3)` on `(a, ∞)` for `s > 0, a > 0`. -/
theorem ramp_mellin_integrableOn {s a : ℝ} (hs : 0 < s) (ha : 0 < a) :
    IntegrableOn (fun t : ℝ ↦ (t ^ 2 - a ^ 2) * t ^ (-s - 3)) (Set.Ioi a) volume := by
  refine integrableOn_Ioi_deriv_of_nonneg
    (rampMellinPrimitive_hasDerivAt hs ha).continuousAt.continuousWithinAt
    (fun t ht ↦ rampMellinPrimitive_hasDerivAt hs (lt_trans ha ht))
    (fun t ht ↦ ?_)
    (rampMellinPrimitive_tendsto_zero hs a)
  have ht_gt : a < t := ht
  have ht_pos : 0 < t := lt_trans ha ht_gt
  exact mul_nonneg (by nlinarith) (Real.rpow_nonneg ht_pos.le _)

/-- **Exact Mellin–LCM Ramp Transform:**
For every `s > 0` and `a > 0`,
`∫_{t > a} (t^2 - a^2) t^(-s - 3) dt = (2 / (s * (s + 2))) * a^(-s)`. -/
theorem ramp_mellin_integral {s a : ℝ} (hs : 0 < s) (ha : 0 < a) :
    (∫ t in Set.Ioi a, (t ^ 2 - a ^ 2) * t ^ (-s - 3)) =
      2 / (s * (s + 2)) * a ^ (-s) := by
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg
    (rampMellinPrimitive_hasDerivAt hs ha).continuousAt.continuousWithinAt
    (fun t ht ↦ rampMellinPrimitive_hasDerivAt hs (lt_trans ha ht))
    (fun t ht ↦ by
      have ht_gt : a < t := ht
      exact mul_nonneg (by nlinarith) (Real.rpow_nonneg (lt_trans ha ht_gt).le _))
    (rampMellinPrimitive_tendsto_zero hs a)
  rw [hint]
  unfold rampMellinPrimitive
  have ha2 : a ^ 2 * a ^ (-s - 2) = a ^ (-s) := by
    rw [← Real.rpow_natCast a 2, ← Real.rpow_add ha]
    push_cast
    ring_nf
  rw [ha2]
  have hs_ne : s ≠ 0 := hs.ne'
  have hs2_ne : s + 2 ≠ 0 := by linarith
  field_simp
  ring

/-- Natural-number specialization of `ramp_mellin_integral` for `n ≥ 1` and `s > 0`. -/
theorem ramp_mellin_integral_nat {s : ℝ} (hs : 0 < s) {n : ℕ} (hn : 0 < n) :
    (∫ t in Set.Ioi (n : ℝ), (t ^ 2 - (n : ℝ) ^ 2) * t ^ (-s - 3)) =
      2 / (s * (s + 2)) * (n : ℝ) ^ (-s) :=
  ramp_mellin_integral hs (Nat.cast_pos.mpr hn)

/-- **Von Mangoldt Mellin–LCM Dirichlet Series Identity (`s > 1`):**
For every real `s > 1`, summing `Λ(n) ∫_{t > n} (t^2 - n^2) t^(-s - 3) dt` over `n : ℕ` converges
and equals `(2 / (s (s + 2))) * (-ζ'(s) / ζ(s))` in `ℂ`. -/
theorem ramp_mellin_vonMangoldt_eq_neg_logDeriv_zeta {s : ℝ} (hs : 1 < s) :
    (∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n *
        ∫ t in Set.Ioi (n : ℝ), (t ^ 2 - (n : ℝ) ^ 2) * t ^ (-s - 3) : ℝ) : ℂ)) =
      ((2 / (s * (s + 2)) : ℝ) : ℂ) * (-deriv riemannZeta (s : ℂ) / riemannZeta (s : ℂ)) := by
  have hs0 : 0 < s := by linarith
  have hs_re : 1 < (s : ℂ).re := by simpa using hs
  have hterm : ∀ n : ℕ,
      ((ArithmeticFunction.vonMangoldt n *
          ∫ t in Set.Ioi (n : ℝ), (t ^ 2 - (n : ℝ) ^ 2) * t ^ (-s - 3) : ℝ) : ℂ) =
        ((2 / (s * (s + 2)) : ℝ) : ℂ) *
          LSeries.term (fun k ↦ (ArithmeticFunction.vonMangoldt k : ℂ)) (s : ℂ) n := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [LSeries.term]
    · rw [ramp_mellin_integral_nat hs0 hn]
      simp only [LSeries.term, hn.ne', ↓reduceIte]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hrpow : (((n : ℝ) ^ (-s) : ℝ) : ℂ) = ((n : ℂ) ^ (s : ℂ))⁻¹ := by
        rw [Real.rpow_neg hn_pos.le, Complex.ofReal_inv]
        congr 1
        have hcast := Complex.ofReal_cpow hn_pos.le s
        simpa using hcast
      push_cast
      rw [hrpow, div_eq_mul_inv]
      ring
  simp_rw [hterm, tsum_mul_left]
  congr 1
  change LSeries (fun k ↦ (ArithmeticFunction.vonMangoldt k : ℂ)) (s : ℂ) =
    -deriv riemannZeta (s : ℂ) / riemannZeta (s : ℂ)
  exact ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs_re

/-! ## Section 2: Landau Real-Axis Positivity, Monotonicity, Log-Convexity, & Off-Axis Bound -/

/-- Real-axis Mellin integral `∫_{t ≥ 1} F(t) t^(-σ) dt` supported on `[1, ∞)`. -/
noncomputable def mellinIciOne (F : ℝ → ℝ) (σ : ℝ) : ℝ :=
  ∫ t in Set.Ici (1 : ℝ), F t * t ^ (-σ)

/-- Full half-line Mellin integral `∫_{t > 0} F(t) t^(-σ) dt`. -/
noncomputable def mellinIoiZero (F : ℝ → ℝ) (σ : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), F t * t ^ (-σ)

/-- **Landau Monotonicity on `[1, ∞)` (Domain of Integrability):**
For any non-negative kernel `F ≥ 0` on `[1, ∞)` and `σ₁ ≤ σ₂` at which both Mellin integrals
converge (`IntegrableOn`), `mellinIciOne F σ₂ ≤ mellinIciOne F σ₁`. -/
theorem mellin_antitone {F : ℝ → ℝ} (hF : ∀ t ∈ Set.Ici (1 : ℝ), 0 ≤ F t)
    {σ₁ σ₂ : ℝ} (hσ : σ₁ ≤ σ₂)
    (hint₁ : IntegrableOn (fun t ↦ F t * t ^ (-σ₁)) (Set.Ici (1 : ℝ)) volume)
    (hint₂ : IntegrableOn (fun t ↦ F t * t ^ (-σ₂)) (Set.Ici (1 : ℝ)) volume) :
    mellinIciOne F σ₂ ≤ mellinIciOne F σ₁ := by
  unfold mellinIciOne
  refine setIntegral_mono_on hint₂ hint₁ measurableSet_Ici fun t ht ↦ ?_
  have ht1 : (1 : ℝ) ≤ t := ht
  have hrpow : t ^ (-σ₂) ≤ t ^ (-σ₁) :=
    Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
  exact mul_le_mul_of_nonneg_left hrpow (hF t ht)

/-- **Midpoint Log-Convexity of Convergent Non-Negative Mellin Integrals on `(0, ∞)`:**
For any `F ≥ 0` on `(0, ∞)` and `σ₁, σ₂` where `M(σ₁)`, `M(σ₂)`, and `M((σ₁ + σ₂)/2)` converge,
`M((σ₁ + σ₂)/2)^2 ≤ M(σ₁) * M(σ₂)`. -/
theorem mellin_midpoint_log_convex {F : ℝ → ℝ} (hF : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ F t)
    {σ₁ σ₂ : ℝ}
    (hint₁ : IntegrableOn (fun t ↦ F t * t ^ (-σ₁)) (Set.Ioi (0 : ℝ)) volume)
    (hint₂ : IntegrableOn (fun t ↦ F t * t ^ (-σ₂)) (Set.Ioi (0 : ℝ)) volume)
    (hint_mid : IntegrableOn (fun t ↦ F t * t ^ (-((σ₁ + σ₂) / 2))) (Set.Ioi (0 : ℝ)) volume) :
    mellinIoiZero F ((σ₁ + σ₂) / 2) ^ 2 ≤ mellinIoiZero F σ₁ * mellinIoiZero F σ₂ := by
  have hquad : ∀ u : ℝ,
      0 ≤ mellinIoiZero F σ₁ + 2 * u * mellinIoiZero F ((σ₁ + σ₂) / 2) +
        u ^ 2 * mellinIoiZero F σ₂ := by
    intro u
    have hnn : 0 ≤ ∫ t in Set.Ioi (0 : ℝ),
        (F t * t ^ (-σ₁) + (2 * u) * (F t * t ^ (-((σ₁ + σ₂) / 2))) +
          u ^ 2 * (F t * t ^ (-σ₂))) := by
      refine setIntegral_nonneg measurableSet_Ioi fun t ht ↦ ?_
      have ht0 : 0 < t := ht
      have hsq1 : (t ^ (-σ₁ / 2)) ^ 2 = t ^ (-σ₁) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ht0.le]
        push_cast
        ring_nf
      have hsq2 : (t ^ (-σ₂ / 2)) ^ 2 = t ^ (-σ₂) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ht0.le]
        push_cast
        ring_nf
      have hmid : t ^ (-σ₁ / 2) * t ^ (-σ₂ / 2) = t ^ (-((σ₁ + σ₂) / 2)) := by
        rw [← Real.rpow_add ht0]
        ring_nf
      have hfac : F t * t ^ (-σ₁) + (2 * u) * (F t * t ^ (-((σ₁ + σ₂) / 2))) +
          u ^ 2 * (F t * t ^ (-σ₂)) =
          F t * (t ^ (-σ₁ / 2) + u * t ^ (-σ₂ / 2)) ^ 2 := by
        rw [← hsq1, ← hsq2, ← hmid]
        ring
      rw [hfac]
      exact mul_nonneg (hF t ht) (sq_nonneg _)
    have hint_mid_u :
        IntegrableOn (fun t ↦ (2 * u) * (F t * t ^ (-((σ₁ + σ₂) / 2)))) (Set.Ioi 0) volume :=
      hint_mid.const_mul (2 * u)
    have hint₂_u :
        IntegrableOn (fun t ↦ u ^ 2 * (F t * t ^ (-σ₂))) (Set.Ioi 0) volume :=
      hint₂.const_mul (u ^ 2)
    have hint₁₂ : IntegrableOn
        (fun t ↦ F t * t ^ (-σ₁) + (2 * u) * (F t * t ^ (-((σ₁ + σ₂) / 2))))
        (Set.Ioi 0) volume := hint₁.add hint_mid_u
    rw [integral_add hint₁₂ hint₂_u, integral_add hint₁ hint_mid_u,
      integral_const_mul, integral_const_mul] at hnn
    simpa [mellinIoiZero, mul_assoc] using hnn
  have hM2_nn : 0 ≤ mellinIoiZero F σ₂ :=
    setIntegral_nonneg measurableSet_Ioi fun t ht ↦
      mul_nonneg (hF t ht) (Real.rpow_nonneg (le_of_lt ht) _)
  rcases eq_or_lt_of_le hM2_nn with hM2_zero | hM2_pos
  · rw [← hM2_zero, mul_zero]
    have hmid_zero : mellinIoiZero F ((σ₁ + σ₂) / 2) = 0 := by
      by_contra hne
      let u : ℝ := -(mellinIoiZero F σ₁ + 1) / (2 * mellinIoiZero F ((σ₁ + σ₂) / 2))
      have hq := hquad u
      rw [← hM2_zero, mul_zero, add_zero] at hq
      have hcancel : 2 * u * mellinIoiZero F ((σ₁ + σ₂) / 2) = -(mellinIoiZero F σ₁ + 1) := by
        dsimp [u]
        have h2ne : 2 * mellinIoiZero F ((σ₁ + σ₂) / 2) ≠ 0 := mul_ne_zero two_ne_zero hne
        field_simp
      linarith
    rw [hmid_zero]
    norm_num
  · let u : ℝ := -mellinIoiZero F ((σ₁ + σ₂) / 2) / mellinIoiZero F σ₂
    have hq := mul_nonneg (hquad u) hM2_pos.le
    have hsimp : (mellinIoiZero F σ₁ + 2 * u * mellinIoiZero F ((σ₁ + σ₂) / 2) +
        u ^ 2 * mellinIoiZero F σ₂) * mellinIoiZero F σ₂ =
        mellinIoiZero F σ₁ * mellinIoiZero F σ₂ - mellinIoiZero F ((σ₁ + σ₂) / 2) ^ 2 := by
      dsimp [u]
      field_simp [hM2_pos.ne']
      ring
    linarith

/-- **Landau Off-Axis Domination (Convergent Mellin Integrals):**
For any non-negative kernel `F ≥ 0` on `(0, ∞)`, `σ` in the domain of integrability, and any
vertical ordinate `τ ∈ ℝ`, `|∫_{t > 0} F(t) t^(-σ) cos(τ log t) dt| ≤ ∫_{t > 0} F(t) t^(-σ) dt`. -/
theorem mellin_offaxis_le {F : ℝ → ℝ} (hF : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ F t)
    (σ τ : ℝ)
    (hint : IntegrableOn (fun t ↦ F t * t ^ (-σ)) (Set.Ioi (0 : ℝ)) volume) :
    |∫ t in Set.Ioi (0 : ℝ), F t * t ^ (-σ) * Real.cos (τ * Real.log t)| ≤
      mellinIoiZero F σ := by
  have hcos_meas : AEStronglyMeasurable (fun t : ℝ ↦ Real.cos (τ * Real.log t))
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    have hcont : ContinuousOn (fun t : ℝ ↦ Real.cos (τ * Real.log t)) (Set.Ioi (0 : ℝ)) :=
      Real.continuous_cos.comp_continuousOn
        (continuousOn_const.mul (Real.continuousOn_log.mono fun t (ht : 0 < t) ↦ ht.ne'))
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  have hint_osc : IntegrableOn (fun t ↦ F t * t ^ (-σ) * Real.cos (τ * Real.log t))
      (Set.Ioi (0 : ℝ)) volume := by
    refine Integrable.mono' hint (hint.aestronglyMeasurable.mul hcos_meas) ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine Eventually.of_forall fun t ht ↦ ?_
    have ht0 : 0 < t := ht
    have hFt_nn : 0 ≤ F t * t ^ (-σ) := mul_nonneg (hF t ht) (Real.rpow_nonneg ht0.le _)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hFt_nn]
    exact mul_le_of_le_one_right hFt_nn (Real.abs_cos_le_one _)
  calc |∫ t in Set.Ioi (0 : ℝ), F t * t ^ (-σ) * Real.cos (τ * Real.log t)|
      = ‖∫ t in Set.Ioi (0 : ℝ), F t * t ^ (-σ) * Real.cos (τ * Real.log t)‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∫ t in Set.Ioi (0 : ℝ), ‖F t * t ^ (-σ) * Real.cos (τ * Real.log t)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ mellinIoiZero F σ := by
        unfold mellinIoiZero
        refine setIntegral_mono_on hint_osc.norm hint measurableSet_Ioi fun t ht ↦ ?_
        have ht0 : 0 < t := ht
        have hFt_nn : 0 ≤ F t * t ^ (-σ) := mul_nonneg (hF t ht) (Real.rpow_nonneg ht0.le _)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hFt_nn]
        exact mul_le_of_le_one_right hFt_nn (Real.abs_cos_le_one _)

/-! ## Section 3: Sparse Subsequence Hölder-Strip Zero Recovery Bound -/

/-- Logarithmic sampling grid `x_k = (A / 2) log k` corresponding to polynomial sparsity `k^A`. -/
noncomputable def sparseLogGrid (A : ℝ) (k : ℕ) : ℝ :=
  (A / 2) * Real.log k

/-- Exponentially decaying step width `x_{k+1} - x_k ≤ (A / 2) e^(-2 x_k / A)`
for `A > 0, k ≥ 1`. -/
theorem sparseLogGrid_step_le {A : ℝ} (hA : 0 < A) {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ sparseLogGrid A (k + 1) - sparseLogGrid A k ∧
      sparseLogGrid A (k + 1) - sparseLogGrid A k ≤
        (A / 2) * Real.exp (-2 * sparseLogGrid A k / A) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  unfold sparseLogGrid
  constructor
  · have hle : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
      Real.log_le_log hk_pos (by exact_mod_cast Nat.le_succ k)
    nlinarith
  · have hsub : (A / 2) * Real.log ((k + 1 : ℕ) : ℝ) - (A / 2) * Real.log (k : ℝ) =
        (A / 2) * Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) := by
      rw [← mul_sub, Real.log_div hk1_pos.ne' hk_pos.ne']
    rw [hsub]
    have hdiv_pos : 0 < ((k + 1 : ℕ) : ℝ) / (k : ℝ) := div_pos hk1_pos hk_pos
    have hlog_le : Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ≤ 1 / (k : ℝ) := by
      have h := Real.log_le_sub_one_of_pos hdiv_pos
      have hdiff : ((k + 1 : ℕ) : ℝ) / (k : ℝ) - 1 = 1 / (k : ℝ) := by
        push_cast
        field_simp
        ring
      rwa [hdiff] at h
    have hexp_eq : Real.exp (-2 * ((A / 2) * Real.log (k : ℝ)) / A) = 1 / (k : ℝ) := by
      have harg : -2 * ((A / 2) * Real.log (k : ℝ)) / A = -Real.log (k : ℝ) := by
        field_simp [hA.ne']
      rw [harg, Real.exp_neg, Real.exp_log hk_pos, one_div]
    rw [hexp_eq]
    exact mul_le_mul_of_nonneg_left hlog_le (by linarith)

/-- **Sparse Subsequence Hölder-Strip Sampling Bound:**
If `|Z(x + h) - Z(x)| ≤ C e^(b x) √h` holds locally on `x ≥ 0` and `0 ≤ h ≤ A / 2` (avoiding the
global `x → -∞` degeneracies that would force `Z` constant when `b > 0`), then for
`x_k = (A / 2) log k` (`A > 0, k ≥ 1`) and every `x ∈ [x_k, x_{k+1}]`,
`|Z(x) - Z(x_k)| ≤ C √(A / 2) e^((b - 1 / A) x_k)`, achieving strictly positive exponent gain
`1 / A > 0` over the `e^(b x_k)` envelope. -/
theorem holder_strip_sampling {Z : ℝ → ℝ} {C b A : ℝ}
    (hC : 0 ≤ C) (hA : 0 < A)
    (hholder : ∀ x h : ℝ, 0 ≤ x → 0 ≤ h → h ≤ A / 2 →
      |Z (x + h) - Z x| ≤ C * Real.exp (b * x) * Real.sqrt h)
    {k : ℕ} (hk : 1 ≤ k) {x : ℝ}
    (hx_lo : sparseLogGrid A k ≤ x) (hx_hi : x ≤ sparseLogGrid A (k + 1)) :
    |Z x - Z (sparseLogGrid A k)| ≤
      C * Real.sqrt (A / 2) * Real.exp ((b - 1 / A) * sparseLogGrid A k) ∧
      b - 1 / A < b := by
  refine ⟨?_, ?_⟩
  · let xk : ℝ := sparseLogGrid A k
    let h : ℝ := x - xk
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hxk_nn : 0 ≤ xk := by
      dsimp [xk, sparseLogGrid]
      exact mul_nonneg (by linarith) (Real.log_nonneg hk_ge1)
    have hh_nn : 0 ≤ h := sub_nonneg.mpr hx_lo
    have hh_le : h ≤ (A / 2) * Real.exp (-2 * xk / A) := by
      have hstep := (sparseLogGrid_step_le hA hk).2
      dsimp [h, xk]
      linarith
    have hh_cap : h ≤ A / 2 := by
      have hexp_le1 : Real.exp (-2 * xk / A) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have hnum_le : -2 * xk ≤ 0 := by linarith
        exact div_nonpos_of_nonpos_of_nonneg hnum_le hA.le
      exact le_trans hh_le (mul_le_of_le_one_right (by linarith) hexp_le1)
    have hx_eq : x = xk + h := by dsimp [h]; ring
    have h1 : |Z x - Z xk| ≤ C * Real.exp (b * xk) * Real.sqrt h := by
      rw [hx_eq]
      exact hholder xk h hxk_nn hh_nn hh_cap
    have hsqrt_le : Real.sqrt h ≤ Real.sqrt (A / 2) * Real.exp (-xk / A) := by
      have hsq := Real.sqrt_le_sqrt hh_le
      rw [Real.sqrt_mul (by linarith : 0 ≤ A / 2)] at hsq
      have hexp_sq : Real.exp (-2 * xk / A) = (Real.exp (-xk / A)) ^ 2 := by
        rw [sq, ← Real.exp_add]
        congr 1
        ring
      rw [hexp_sq, Real.sqrt_sq (Real.exp_pos _).le] at hsq
      exact hsq
    have hcoeff_nn : 0 ≤ C * Real.exp (b * xk) := mul_nonneg hC (Real.exp_pos _).le
    calc |Z x - Z xk|
        ≤ C * Real.exp (b * xk) * Real.sqrt h := h1
      _ ≤ C * Real.exp (b * xk) * (Real.sqrt (A / 2) * Real.exp (-xk / A)) :=
          mul_le_mul_of_nonneg_left hsqrt_le hcoeff_nn
      _ = C * Real.sqrt (A / 2) * (Real.exp (b * xk) * Real.exp (-xk / A)) := by ring
      _ = C * Real.sqrt (A / 2) * Real.exp ((b - 1 / A) * xk) := by
          rw [← Real.exp_add]
          congr 2
          ring
  · have hinv : 0 < 1 / A := one_div_pos.mpr hA
    linarith

/-! ## Section 4: Bohr Almost-Periodic Mean-Value Orthogonality -/

/-- Symmetric finite-window Bohr cosine mean `(1 / (2T)) ∫_{-T}^T cos(δ x) dx`. -/
noncomputable def bohrMean (δ T : ℝ) : ℝ :=
  (1 / (2 * T)) * ∫ x in (-T)..T, Real.cos (δ * x)

/-- **Bohr Cosine Mean-Value Identity and Off-Frequency `1 / (T |δ|)` Decay:**
For every `δ ∈ ℝ` and `T > 0`, `bohrMean δ T = 1` when `δ = 0`, and
`bohrMean δ T = sin(δ T) / (δ T)` with `|bohrMean δ T| ≤ 1 / (T |δ|)` when `δ ≠ 0`. -/
theorem bohr_mean_cos (δ : ℝ) {T : ℝ} (hT : 0 < T) :
    (δ = 0 → bohrMean δ T = 1) ∧
      (δ ≠ 0 → bohrMean δ T = Real.sin (δ * T) / (δ * T) ∧
        |bohrMean δ T| ≤ 1 / (T * |δ|)) := by
  constructor
  · rintro rfl
    unfold bohrMean
    simp only [zero_mul, Real.cos_zero, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    have h2T : 2 * T ≠ 0 := by linarith
    have hsub : T - -T = 2 * T := by ring
    rw [hsub]
    field_simp
  · intro hδ
    have hderiv : ∀ x ∈ Set.uIcc (-T) T,
        HasDerivAt (fun u : ℝ ↦ Real.sin (δ * u) / δ) (Real.cos (δ * x)) x := by
      intro x _
      have h1 : HasDerivAt (fun u : ℝ ↦ δ * u) (δ * 1) x := (hasDerivAt_id x).const_mul δ
      have h2 : HasDerivAt (fun u : ℝ ↦ Real.sin (δ * u) / δ)
          (Real.cos (δ * x) * (δ * 1) / δ) x := (h1.sin).div_const δ
      convert h2 using 1
      field_simp
    have hcont : ContinuousOn (fun x : ℝ ↦ Real.cos (δ * x)) (Set.uIcc (-T) T) :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn
    have hint_eq : (∫ x in (-T)..T, Real.cos (δ * x)) = 2 * Real.sin (δ * T) / δ := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
      have hneg : δ * (-T) = -(δ * T) := by ring
      rw [hneg, Real.sin_neg]
      ring
    have hbm : bohrMean δ T = Real.sin (δ * T) / (δ * T) := by
      unfold bohrMean
      rw [hint_eq]
      have hT_ne : T ≠ 0 := hT.ne'
      field_simp
    refine ⟨hbm, ?_⟩
    rw [hbm, abs_div, abs_mul, abs_of_pos hT, mul_comm |δ| T]
    have hden_pos : 0 < T * |δ| := mul_pos hT (abs_pos.mpr hδ)
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hden_pos.le

/-- Pointwise convergence `lim_{T → ∞} bohrMean (ω - ω') T = (if ω = ω' then 1 else 0)`. -/
theorem bohr_mean_tendsto (ω ω' : ℝ) :
    Tendsto (bohrMean (ω - ω')) atTop (nhds (if ω = ω' then (1 : ℝ) else 0)) := by
  by_cases heq : ω = ω'
  · simp only [heq, sub_self, ↓reduceIte]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    exact ((bohr_mean_cos 0 hT).1 rfl).symm
  · simp only [heq, ↓reduceIte]
    have hδ : ω - ω' ≠ 0 := sub_ne_zero.mpr heq
    have hδ_pos : 0 < |ω - ω'| := abs_pos.mpr hδ
    have hdecay : Tendsto (fun T : ℝ ↦ 1 / (T * |ω - ω'|)) atTop (nhds 0) := by
      have h1 : Tendsto (fun T : ℝ ↦ (T * |ω - ω'|)⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (Tendsto.atTop_mul_const hδ_pos tendsto_id)
      simpa [one_div] using h1
    rw [Metric.tendsto_nhds] at hdecay ⊢
    intro ε hε
    filter_upwards [eventually_gt_atTop (0 : ℝ), hdecay ε hε] with T hT hbound
    rw [Real.dist_eq, sub_zero] at hbound ⊢
    have hle := ((bohr_mean_cos (ω - ω') hT).2 hδ).2
    have hpos : 0 < 1 / (T * |ω - ω'|) := one_div_pos.mpr (mul_pos hT hδ_pos)
    rw [abs_of_pos hpos] at hbound
    exact lt_of_le_of_lt hle hbound

lemma intervalIntegral_finset_sum {ι : Type*} (S : Finset ι) (a b : ℝ) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ S, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ S, f i x) volume a b ∧
      (∫ x in a..b, ∑ i ∈ S, f i x) = ∑ i ∈ S, ∫ x in a..b, f i x := by
  induction S using Finset.cons_induction with
  | empty =>
    simp
  | cons c T hc ih =>
    have hc_int : IntervalIntegrable (f c) volume a b := hf c (mem_cons_self c T)
    obtain ⟨hT_int, hT_eq⟩ := ih fun i hi ↦ hf i (mem_cons.mpr (Or.inr hi))
    have hrew : (fun x ↦ ∑ i ∈ cons c T hc, f i x) =
        fun x ↦ f c x + ∑ i ∈ T, f i x := by
      funext x; exact sum_cons hc
    rw [hrew]
    exact ⟨hc_int.add hT_int,
      by rw [intervalIntegral.integral_add hc_int hT_int, sum_cons, hT_eq]⟩

/-- **Quantitative Bohr Amplitude Extraction from Critical-Line Trigonometric Polynomials:**
For a finite family `(S, a, ω)` of positive distinct frequencies (`0 < ω_i`, `InjOn ω S`) and
target index `i₀ ∈ S`, correlating `∑_{i ∈ S} a_i cos(ω_i x)` against `cos(ω_{i₀} x)` on `[-T, T]`
recovers `a_{i₀}` up to explicit `O(1 / T)` cross-talk error. -/
theorem bohr_trig_poly_amplitude_error {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (a ω : ι → ℝ) {i₀ : ι} (hi₀ : i₀ ∈ S)
    (hpos : ∀ i ∈ S, 0 < ω i) (hinj : Set.InjOn ω ↑S)
    {T : ℝ} (hT : 0 < T) :
    |((1 / T) * ∫ x in (-T)..T,
        (∑ i ∈ S, a i * Real.cos (ω i * x)) * Real.cos (ω i₀ * x)) - a i₀| ≤
      (1 / T) * (|a i₀| / (2 * ω i₀) +
        ∑ i ∈ S.erase i₀, |a i| * (1 / |ω i - ω i₀| + 1 / (ω i + ω i₀))) := by
  have hi₀_pos : 0 < ω i₀ := hpos i₀ hi₀
  -- Expand the sum inside the interval integral and apply `2 cos α cos β = cos((α-β)) + cos((α+β))`
  have hsum_int : ((1 / T) * ∫ x in (-T)..T,
      (∑ i ∈ S, a i * Real.cos (ω i * x)) * Real.cos (ω i₀ * x)) =
      ∑ i ∈ S, a i * (bohrMean (ω i - ω i₀) T + bohrMean (ω i + ω i₀) T) := by
    have hrew : (fun x : ℝ ↦ (∑ i ∈ S, a i * Real.cos (ω i * x)) * Real.cos (ω i₀ * x)) =
        fun x : ℝ ↦ ∑ i ∈ S, a i * ((Real.cos ((ω i - ω i₀) * x) +
          Real.cos ((ω i + ω i₀) * x)) / 2) := by
      funext x
      rw [sum_mul]
      refine sum_congr rfl fun i _ ↦ ?_
      have hprod := Real.two_mul_cos_mul_cos (ω i * x) (ω i₀ * x)
      have harg1 : ω i * x - ω i₀ * x = (ω i - ω i₀) * x := by ring
      have harg2 : ω i * x + ω i₀ * x = (ω i + ω i₀) * x := by ring
      rw [← harg1, ← harg2]
      linear_combination (a i / 2) * hprod
    have hf_int : ∀ i ∈ S, IntervalIntegrable
        (fun x : ℝ ↦ a i * ((Real.cos ((ω i - ω i₀) * x) +
          Real.cos ((ω i + ω i₀) * x)) / 2)) volume (-T) T := by
      intro i _
      have hc : Continuous (fun x : ℝ ↦ a i * ((Real.cos ((ω i - ω i₀) * x) +
          Real.cos ((ω i + ω i₀) * x)) / 2)) :=
        continuous_const.mul (((Real.continuous_cos.comp
          (continuous_const.mul continuous_id)).add
          (Real.continuous_cos.comp (continuous_const.mul continuous_id))).div_const 2)
      exact hc.continuousOn.intervalIntegrable
    rw [hrew, (intervalIntegral_finset_sum S (-T) T _ hf_int).2, mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    have hc1 : Continuous (fun x : ℝ ↦ Real.cos ((ω i - ω i₀) * x)) :=
      Real.continuous_cos.comp (continuous_const.mul continuous_id)
    have hc2 : Continuous (fun x : ℝ ↦ Real.cos ((ω i + ω i₀) * x)) :=
      Real.continuous_cos.comp (continuous_const.mul continuous_id)
    have hdiv_eq : (fun x : ℝ ↦ a i * ((Real.cos ((ω i - ω i₀) * x) +
        Real.cos ((ω i + ω i₀) * x)) / 2)) =
        fun x : ℝ ↦ (a i / 2) * (Real.cos ((ω i - ω i₀) * x) +
          Real.cos ((ω i + ω i₀) * x)) := by
      funext x; ring
    rw [hdiv_eq, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add hc1.continuousOn.intervalIntegrable
        hc2.continuousOn.intervalIntegrable]
    unfold bohrMean
    field_simp [hT.ne']
  rw [hsum_int, ← add_sum_erase S _ hi₀]
  have hdiag : bohrMean (ω i₀ - ω i₀) T = 1 := by
    rw [sub_self]
    exact (bohr_mean_cos 0 hT).1 rfl
  rw [hdiag]
  have hdiff : a i₀ * (1 + bohrMean (ω i₀ + ω i₀) T) +
      (∑ i ∈ S.erase i₀, a i * (bohrMean (ω i - ω i₀) T + bohrMean (ω i + ω i₀) T)) - a i₀ =
      a i₀ * bohrMean (2 * ω i₀) T +
        ∑ i ∈ S.erase i₀, a i * (bohrMean (ω i - ω i₀) T + bohrMean (ω i + ω i₀) T) := by
    rw [show ω i₀ + ω i₀ = 2 * ω i₀ by ring]
    ring
  rw [hdiff]
  refine le_trans (abs_add_le _ _) ?_
  have h2ω_pos : 0 < 2 * ω i₀ := by linarith
  have hterm0 : |a i₀ * bohrMean (2 * ω i₀) T| ≤ (1 / T) * (|a i₀| / (2 * ω i₀)) := by
    rw [abs_mul]
    have hb := ((bohr_mean_cos (2 * ω i₀) hT).2 h2ω_pos.ne').2
    rw [abs_of_pos h2ω_pos] at hb
    calc |a i₀| * |bohrMean (2 * ω i₀) T|
        ≤ |a i₀| * (1 / (T * (2 * ω i₀))) := mul_le_mul_of_nonneg_left hb (abs_nonneg _)
      _ = (1 / T) * (|a i₀| / (2 * ω i₀)) := by field_simp [hT.ne', h2ω_pos.ne']
  have hrest : |∑ i ∈ S.erase i₀, a i * (bohrMean (ω i - ω i₀) T + bohrMean (ω i + ω i₀) T)| ≤
      (1 / T) * ∑ i ∈ S.erase i₀, |a i| * (1 / |ω i - ω i₀| + 1 / (ω i + ω i₀)) := by
    refine le_trans (abs_sum_le_sum_abs _ _) ?_
    rw [mul_sum]
    refine sum_le_sum fun i hi ↦ ?_
    obtain ⟨hne, hiS⟩ := mem_erase.mp hi
    have hω_ne : ω i - ω i₀ ≠ 0 :=
      sub_ne_zero.mpr fun heq ↦ hne (hinj hiS hi₀ heq)
    have hω_sum_pos : 0 < ω i + ω i₀ := add_pos (hpos i hiS) hi₀_pos
    have hb1 := ((bohr_mean_cos (ω i - ω i₀) hT).2 hω_ne).2
    have hb2 := ((bohr_mean_cos (ω i + ω i₀) hT).2 hω_sum_pos.ne').2
    rw [abs_of_pos hω_sum_pos] at hb2
    rw [abs_mul]
    have hsum_b : |bohrMean (ω i - ω i₀) T + bohrMean (ω i + ω i₀) T| ≤
        (1 / T) * (1 / |ω i - ω i₀| + 1 / (ω i + ω i₀)) := by
      refine le_trans (abs_add_le _ _) ?_
      calc |bohrMean (ω i - ω i₀) T| + |bohrMean (ω i + ω i₀) T|
          ≤ 1 / (T * |ω i - ω i₀|) + 1 / (T * (ω i + ω i₀)) := add_le_add hb1 hb2
        _ = (1 / T) * (1 / |ω i - ω i₀| + 1 / (ω i + ω i₀)) := by
            field_simp [hT.ne', abs_ne_zero.mpr hω_ne, hω_sum_pos.ne']
    calc |a i| * |bohrMean (ω i - ω i₀) T + bohrMean (ω i + ω i₀) T|
        ≤ |a i| * ((1 / T) * (1 / |ω i - ω i₀| + 1 / (ω i + ω i₀))) :=
          mul_le_mul_of_nonneg_left hsum_b (abs_nonneg _)
      _ = (1 / T) * (|a i| * (1 / |ω i - ω i₀| + 1 / (ω i + ω i₀))) := by ring
  linarith

end ArithmeticJets.MellinLandau
