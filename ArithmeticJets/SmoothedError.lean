-- ArithmeticJets/SmoothedError.lean
module

public import ArithmeticJets
public import ArithmeticJets.SmoothedTrapezoid
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Analysis.SpecialFunctions.Log.Sum

/-! # Uniform remainder for quadratically weighted logarithms -/

@[expose] public section
namespace ArithmeticJets.Smoothed

open Finset intervalIntegral MeasureTheory

/-- The normalized summand in a single dilation. -/
noncomputable def shape (x u : ℝ) : ℝ := (1 - u ^ 2 / x ^ 2) * Real.log u

/-- Its derivative in the summation variable. -/
noncomputable def slope (x u : ℝ) : ℝ := 1 / u - u * (1 + 2 * Real.log u) / x ^ 2

theorem shape_deriv {x u : ℝ} (hu : 1 ≤ u) : HasDerivAt (shape x) (slope x u) u := by
  have hu0 := (zero_lt_one.trans_le hu).ne'
  convert (((hasDerivAt_pow 2 u).div_const (x ^ 2)).const_sub 1).mul
    (Real.hasDerivAt_log hu0) using 1
  · rfl
  unfold slope
  push_cast
  by_cases hx : x = 0
  · simp [hx]
  field_simp
  ring

theorem slope_antitone (x : ℝ) : AntitoneOn (slope x) (Set.Ici 1) := by
  intro u hu v _ huv
  have hu1 : 1 ≤ u := hu
  have hu0 := zero_lt_one.trans_le hu1
  unfold slope
  apply sub_le_sub (one_div_le_one_div_of_le hu0 huv)
  apply div_le_div_of_nonneg_right _ (sq_nonneg x)
  exact mul_le_mul huv (by linarith [Real.log_le_log hu0 huv])
    (by linarith [Real.log_nonneg hu1]) (hu0.le.trans huv)

theorem shape_nonneg {x u : ℝ} (hu : 1 ≤ u) (hux : u ≤ x) : 0 ≤ shape x u := by
  have hu0 := zero_lt_one.trans_le hu
  exact mul_nonneg (sub_nonneg.mpr ((div_le_one (sq_pos_of_pos (hu0.trans_le hux))).mpr
    (pow_le_pow_left₀ hu0.le hux 2))) (Real.log_nonneg hu)

theorem shape_one (x : ℝ) : shape x 1 = 0 := by simp [shape]

theorem shape_self {x : ℝ} (hx : 1 ≤ x) : shape x x = 0 := by
  simp [shape, (zero_lt_one.trans_le hx).ne']

theorem shape_floor {x : ℝ} (hx : 1 ≤ x) :
    shape x ⌊x⌋₊ ≤ 2 * (x - ↑⌊x⌋₊) * Real.log x / x := by
  have hx0 := zero_lt_one.trans_le hx
  have hn : 1 ≤ ⌊x⌋₊ := by simpa
  have hn0 : 0 < (⌊x⌋₊ : ℝ) := by exact_mod_cast hn
  have hnx := Nat.floor_le hx0.le
  have hr : 1 - (⌊x⌋₊ : ℝ) ^ 2 / x ^ 2 ≤ 2 * (x - ↑⌊x⌋₊) / x := by
    field_simp
    nlinarith [sq_nonneg (x - ↑⌊x⌋₊)]
  rw [← div_mul_eq_mul_div]
  exact mul_le_mul hr (Real.log_le_log hn0 hnx) (Real.log_nonneg (by exact_mod_cast hn))
    (div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hnx)) hx0.le)

theorem log_div_half {x : ℝ} (hx : 1 ≤ x) : Real.log x / x ≤ 1 / 2 := by
  have hx0 := zero_lt_one.trans_le hx
  have h := Real.log_le_sub_one_of_pos (half_pos hx0)
  rw [Real.log_div hx0.ne' (by norm_num)] at h
  apply (div_le_iff₀ hx0).mpr
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- The antiderivative of the quadratic log moment on a positive interval. -/
theorem integral_sq_log {x : ℝ} (hx : 1 ≤ x) :
    (∫ u in (1 : ℝ)..x, u ^ 2 * Real.log u) =
      x ^ 3 * (Real.log x / 3 - 1 / 9) + 1 / 9 := by
  have hp : ∀ u ∈ Set.uIcc (1 : ℝ) x, 0 < u := by
    rw [Set.uIcc_of_le hx]
    exact fun _ hu ↦ lt_of_lt_of_le zero_lt_one hu.1
  have hder : ∀ u ∈ Set.uIcc (1 : ℝ) x,
      HasDerivAt (fun y ↦ y ^ 3 * (Real.log y / 3 - 1 / 9)) (u ^ 2 * Real.log u) u := by
    intro u hu
    have hu0 := (hp u hu).ne'
    convert ((hasDerivAt_pow 3 u).mul
      (((Real.hasDerivAt_log hu0).div_const 3).sub_const (1 / 9))) using 1
    push_cast
    field_simp
    ring
  have hc : ContinuousOn (fun u ↦ u ^ 2 * Real.log u) (Set.uIcc (1 : ℝ) x) :=
    (continuousOn_id.pow 2).mul (continuousOn_id.log fun u hu ↦ (hp u hu).ne')
  rw [integral_eq_sub_of_hasDerivAt hder hc.intervalIntegrable, Real.log_one]
  ring

/-- The incomplete integral contributes a bounded correction to the main term. -/
theorem integral_shape {x : ℝ} (hx : 1 ≤ x) :
    (∫ u in (1 : ℝ)..x, shape x u) =
      x * (2 / 3 * Real.log x - 8 / 9) + 1 - 1 / (9 * x ^ 2) := by
  have hc : ContinuousOn Real.log (Set.uIcc (1 : ℝ) x) := by
    rw [Set.uIcc_of_le hx]
    exact continuousOn_id.log fun u hu ↦ (zero_lt_one.trans_le hu.1).ne'
  have hg : ContinuousOn (fun u ↦ u ^ 2 * Real.log u / x ^ 2) (Set.uIcc (1 : ℝ) x) :=
    ((continuousOn_id.pow 2).mul hc).div_const _
  have hid : shape x = fun u ↦ Real.log u - u ^ 2 * Real.log u / x ^ 2 := by
    funext u
    unfold shape
    ring
  rw [hid, integral_sub hc.intervalIntegrable hg.intervalIntegrable,
    intervalIntegral.integral_div, integral_sq_log hx, integral_log, Real.log_one]
  have hx0 := zero_lt_one.trans_le hx
  field_simp
  ring

/-- Two-sided bounds at a real endpoint, allowing a fractional final cell. -/
theorem shape_sum_error {x : ℝ} (hx : 1 ≤ x) :
    |(∑ m ∈ Icc 1 ⌊x⌋₊, shape x m) -
      (x * (2 / 3 * Real.log x - 8 / 9) + 15 / 16)| ≤ 3 / 16 := by
  have htrap := trapezoid_sum hx (shape_one x) (shape_self hx)
    (fun _ hu ↦ shape_nonneg hu.1 hu.2) (fun _ hu ↦ shape_deriv hu.1)
    ((slope_antitone x).mono Set.Icc_subset_Ici_self)
  have hfloor := shape_floor hx
  have hlog := log_div_half hx
  have hx0 := zero_lt_one.trans_le hx
  have hf : 0 ≤ x - ↑⌊x⌋₊ := sub_nonneg.mpr (Nat.floor_le hx0.le)
  have hg : 0 ≤ 1 - (x - ↑⌊x⌋₊) := by linarith [Nat.lt_floor_add_one x]
  have hdrop : slope x 1 - slope x x = 1 - 1 / x ^ 2 + 2 * (Real.log x / x) := by
    simp only [slope, Real.log_one]
    field_simp
    ring
  rw [integral_shape hx, hdrop] at htrap
  have hfrac : 1 / (9 * x ^ 2) = (1 / x ^ 2) / 9 := by ring
  rw [hfrac] at htrap
  have hinv : 0 ≤ 1 / x ^ 2 := by positivity
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith only [htrap.1, hinv, hlog]
  · have hsmall : shape x ⌊x⌋₊ ≤ x - ↑⌊x⌋₊ := by
      refine hfloor.trans ?_
      rw [mul_div_assoc]
      linarith only [mul_le_mul_of_nonneg_left hlog hf]
    have hquad : (1 - (x - ↑⌊x⌋₊)) * shape x ⌊x⌋₊ ≤ 1 / 4 := by
      refine (mul_le_mul_of_nonneg_left hsmall hg).trans ?_
      nlinarith only [sq_nonneg (x - ↑⌊x⌋₊ - 1 / 2)]
    linarith only [htrap.2, hinv, hquad]

/-- A constant error after division by the square of the endpoint. -/
theorem weighted_log_uniform {t d : ℕ} (hd : 0 < d) (hdt : d ≤ t) :
    |(∑ m ∈ Icc 1 (t / d), ((t : ℝ) ^ 2 - ((d : ℝ) * m) ^ 2) * Real.log m) -
      (t : ℝ) ^ 2 * (((t : ℝ) / d) * (2 / 3 * Real.log ((t : ℝ) / d) - 8 / 9) + 15 / 16)| ≤
        (t : ℝ) ^ 2 * (3 / 16) := by
  let x := (t : ℝ) / d
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast hd
  have ht0 : 0 < (t : ℝ) := by exact_mod_cast hd.trans_le hdt
  have hx : 1 ≤ x := (one_le_div hd0).mpr (by exact_mod_cast hdt)
  have he := mul_le_mul_of_nonneg_left (shape_sum_error hx) (sq_nonneg (t : ℝ))
  have hfloor : ⌊x⌋₊ = t / d := Nat.floor_div_eq_div (K := ℝ) t d
  have hid : (∑ m ∈ Icc 1 (t / d), ((t : ℝ) ^ 2 - ((d : ℝ) * m) ^ 2) * Real.log m) =
      (t : ℝ) ^ 2 * ∑ m ∈ Icc 1 ⌊x⌋₊, shape x m := by
    rw [hfloor, mul_sum]
    refine sum_congr rfl fun m _ ↦ ?_
    unfold shape x
    field_simp
  rw [hid, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg (t : ℝ))]
  exact he

end ArithmeticJets.Smoothed
