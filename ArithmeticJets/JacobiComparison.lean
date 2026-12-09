-- ArithmeticJets/JacobiComparison.lean
module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.Bounds
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Comparing two factors of a rectangular lattice theta function

We prove the refined convexity inequality of Faulhuber and Steinerberger
(arXiv:1601.02972, Theorem 2.3) using Poisson summation twice. Reflection
bounds the mean energy by 1/2 and transfers strict monotonicity below scale 1.
-/

@[expose] public section
noncomputable section

namespace ArithmeticJets.RadicalTheta

open Real Set Filter Topology

def term (k : ℕ) (n : ℤ) (x : ℝ) := ((n : ℝ)^2)^k * exp (-π * x * n^2)

def moment (k : ℕ) (x : ℝ) := ∑' n : ℤ, term k n x

abbrev theta := moment 0

lemma summable_term (k : ℕ) {x : ℝ} (hx : 0 < x) :
    Summable (fun n ↦ term k n x) := by
  refine (HurwitzKernelBounds.summable_f_int (2*k) 0 hx).congr fun n ↦ ?_
  simp only [term, HurwitzKernelBounds.f_int, add_zero, pow_mul, sq_abs]
  ring_nf

lemma moment_pos (k : ℕ) {x : ℝ} (hx : 0 < x) : 0 < moment k x :=
  (summable_term k hx).tsum_pos (fun n ↦ by unfold term; positivity) 1
    (by simp [term, exp_pos])

lemma second_ge_first {x : ℝ} (hx : 0 < x) : moment 1 x ≤ moment 2 x := by
  refine (summable_term 1 hx).tsum_le_tsum (fun n ↦ ?_) (summable_term 2 hx)
  unfold term
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  by_cases hn : n = 0
  · simp [hn]
  have h : (1:ℝ) ≤ (n:ℝ)^2 := by
    exact_mod_cast (show (1:ℤ) ≤ n^2 by have := sq_pos_of_ne_zero hn; omega)
  nlinarith

lemma moment_deriv (k : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (moment k) (-π * moment (k+1) x) x := by
  unfold moment
  rw [← tsum_mul_left]
  refine hasDerivAt_tsum_of_isPreconnected (g := term k)
    (g' := fun n y ↦ -π * term (k+1) n y) (t := Ioi (x/2)) (y₀ := x)
    ((summable_term (k+1) (half_pos hx)).mul_left π) isOpen_Ioi
    (convex_Ioi _).isPreconnected ?_ ?_ (half_lt_self hx) (summable_term k hx) (half_lt_self hx)
  · intro n y _
    unfold term
    convert (((hasDerivAt_id' y).const_mul (-π)).mul_const ((n : ℝ)^2)).exp.const_mul
      (((n : ℝ)^2)^k) using 1
    rw [pow_succ]; ring
  · intro n y hy
    change x/2 < y at hy
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos pi_pos,
      abs_of_nonneg (by unfold term; positivity : 0 ≤ term (k+1) n y)]
    unfold term
    apply mul_le_mul_of_nonneg_left _ pi_pos.le
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [exp_le_exp]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonpos_left hy.le (by linarith [pi_pos])) (sq_nonneg _)

def slope (x : ℝ) := -π * x * moment 1 x / theta x

def profile (u : ℝ) := log (theta (exp u))

lemma profile_deriv (u : ℝ) : HasDerivAt profile (slope (exp u)) u := by
  have h := ((moment_deriv 0 (exp_pos u)).log (moment_pos 0 (exp_pos u)).ne').comp u
    (hasDerivAt_exp u)
  convert h using 1
  · rfl
  unfold slope theta
  norm_num
  ring

lemma reflection (u : ℝ) : profile u = -u/2 + profile (-u) := by
  have eq : theta (exp u) = (1:ℝ) / exp u ^ (1/2 : ℝ) * theta (exp (-u)) := by
    simp only [theta, moment, term, pow_zero, one_mul, exp_neg, ← div_eq_mul_inv]
    exact Real.tsum_exp_neg_mul_int_sq (exp_pos u)
  unfold profile
  rw [eq, log_mul (by positivity) (moment_pos 0 (exp_pos _)).ne',
    log_div one_ne_zero (by positivity), log_one, log_rpow (exp_pos _), log_exp]
  ring

lemma slope_reflection (u : ℝ) : slope (exp u) = -1/2 - slope (exp (-u)) := by
  have h := (((hasDerivAt_id' u).neg.div_const 2).add
    ((profile_deriv (-u)).comp u (hasDerivAt_id' u).neg))
  have he : profile = (fun x : ℝ ↦ -x/2) + (profile ∘ fun x ↦ -x) := funext reflection
  have d := profile_deriv u
  rw [he] at d
  convert d.unique h using 1
  ring

lemma energy_lt_half {x : ℝ} (hx : 0 < x) : π * x * moment 1 x < theta x / 2 := by
  have h := slope_reflection (log x)
  rw [exp_log hx] at h
  have hn : slope (exp (-log x)) < 0 := by
    unfold slope
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (neg_lt_zero.mpr pi_pos) (exp_pos _)) (moment_pos _ (exp_pos _)))
      (moment_pos _ (exp_pos _))
  have hs : -(1/2:ℝ) < slope x := by linarith
  rw [slope, lt_div_iff₀ (moment_pos 0 hx)] at hs
  linarith

lemma slope_deriv_pos {x : ℝ} (hx : 1 ≤ x) : 0 < deriv slope x := by
  have hp : 0 < x := by linarith
  have h := ((((hasDerivAt_id' x).const_mul (-π)).mul (moment_deriv 1 hp)).div
    (moment_deriv 0 hp) (moment_pos 0 hp).ne')
  change HasDerivAt slope _ x at h
  rw [h.deriv]
  apply div_pos _ (pow_pos (moment_pos 0 hp) _)
  have he := energy_lt_half hp
  have hm := moment_pos 1 hp
  have ht := moment_pos 0 hp
  have h2 : 2 * moment 1 x < π * x * moment 2 x :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_right (by nlinarith [pi_gt_three] : 2 < π*x) hm)
      (mul_le_mul_of_nonneg_left (second_ge_first hp) (by positivity))
  change 0 < (-π * 1 * moment 1 x + -π * x * (-π * moment 2 x)) * moment 0 x -
    -π * x * moment 1 x * (-π * moment 1 x)
  unfold theta at he
  nlinarith only [mul_lt_mul_of_pos_right h2 (mul_pos pi_pos ht),
    mul_lt_mul_of_pos_right he (mul_pos pi_pos hm), mul_pos pi_pos (mul_pos ht hm)]

lemma strictly_increasing : StrictMono (fun u ↦ slope (exp u)) := by
  have hh : StrictMonoOn slope (Ici 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
    · intro x hx
      have hd := differentiableAt_of_deriv_ne_zero (slope_deriv_pos hx).ne'
      exact hd.continuousAt.continuousWithinAt
    · exact fun x hx ↦ slope_deriv_pos (interior_subset hx)
  have pos (u v : ℝ) (hu : 0 ≤ u) (hv : u < v) : slope (exp u) < slope (exp v) :=
    hh (one_le_exp_iff.mpr hu) (one_le_exp_iff.mpr (hu.trans hv.le)) (exp_lt_exp.mpr hv)
  have neg (u v : ℝ) (hv : v ≤ 0) (hu : u < v) : slope (exp u) < slope (exp v) := by
    rw [slope_reflection u, slope_reflection v]
    exact sub_lt_sub_left (pos _ _ (neg_nonneg.mpr hv) (neg_lt_neg hu)) _
  intro u v huv
  rcases le_or_gt 0 u with hu | hu
  · exact pos _ _ hu huv
  rcases le_or_gt v 0 with hv | hv
  · exact neg _ _ hv huv
  exact (neg _ 0 le_rfl hu).trans (pos 0 _ le_rfl hv)

lemma profile_increment {a : ℝ} (ha : 0 < a) :
    StrictMono (fun u ↦ profile (u+a) - profile u) := by
  have hd (u : ℝ) : HasDerivAt (fun v ↦ profile (v+a) - profile v)
      (slope (exp (u+a)) - slope (exp u)) u :=
    ((profile_deriv (u+a)).comp_of_eq u ((hasDerivAt_id' u).add_const a) rfl |>.sub
      (profile_deriv u)) |>.congr_deriv (by simp)
  apply strictMono_of_deriv_pos
  intro u
  rw [(hd u).deriv]
  exact sub_pos.mpr (strictly_increasing (lt_add_of_pos_right u ha))

/-- Moving a pair of positive weights strictly closer at fixed product lowers theta. -/
theorem theta_pair {a b c : ℝ} (ha : 0 < a) (hc : 1 < c) (hab : c*a < b) :
    theta (c*a) * theta (b/c) < theta a * theta b := by
  have cp := zero_lt_one.trans hc
  have bp := (mul_pos cp ha).trans hab
  have hr := profile_increment (log_pos hc)
    (log_lt_log ha ((lt_div_iff₀ cp).mpr (by rwa [mul_comm])))
  change profile (log a + log c) - profile (log a) <
    profile (log (b/c) + log c) - profile (log (b/c)) at hr
  rw [← log_mul ha.ne' cp.ne', ← log_mul (div_pos bp cp).ne' cp.ne',
    div_mul_cancel₀ _ cp.ne', mul_comm a c] at hr
  simp only [profile, exp_log ha, exp_log bp, exp_log (mul_pos cp ha),
    exp_log (div_pos bp cp)] at hr
  rw [← log_lt_log_iff (mul_pos (moment_pos 0 (mul_pos cp ha)) (moment_pos 0 (div_pos bp cp)))
    (mul_pos (moment_pos 0 ha) (moment_pos 0 bp)), log_mul (moment_pos 0 (mul_pos cp ha)).ne'
    (moment_pos 0 (div_pos bp cp)).ne', log_mul (moment_pos 0 ha).ne' (moment_pos 0 bp).ne']
  linarith

end ArithmeticJets.RadicalTheta

end
