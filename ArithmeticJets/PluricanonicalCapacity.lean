/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ArithmeticJets
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.NumberTheory.Height.NumberField

/-!
# SNC Polydisk and Adelic Carlson–Griffiths Pluricanonical Capacity

This module formalizes Theory Roadmap Pillar #3 (`README.md` §7, `ArithmeticJetTheory.tex` §7):

1. **SNC Polydisk Radial Primitives & Multi-Puncture Divergence (`cg_polydisk_bound`,
   `cg_polydisk_pos_iff`, `unweighted_polydisk_unbounded`):**
   Extends the 1D Carlson–Griffiths radial integral `∫_r^1 dt / (t (1 - log t)^2)` to arbitrary
   codimension-`s` simple-normal-crossings polydisks `(0, 1]^s`, proving `0 ≤ ∏ c(r_j) < 1` for
   all `s ≥ 1` with strict positivity `0 < ∏ c(r_j) ↔ ∀ j, r_j < 1`, while the unweighted product
   `∏ log(1 - log r_j)` diverges to `+∞` as any puncture radius `r_{j₀} → 0⁺` (with the remaining
   `r_j ∈ (0, 1)` held fixed).
2. **Compact Annulus Submean Uniformity (`cg_annulus_weight_bounds`,
   `cg_submean_annulus_eval_le`):**
   Certifies uniform lower and upper bounds on the multi-divisor Poincaré weight across any compact
   away-from-boundary annulus `[r_min, r_max]^s ⊂ (0, 1]^s`, bounding plurisubharmonic interior
   evaluations uniformly regardless of proximity to the boundary divisor.
3. **Adelic Product Formula Pluricanonical Capacity Height Recovery (`adelicLogCapacity_smul_eq`,
   `adelicLogCapacity_sub_logHeight_bounds`, `adelicLogCapacity_rat_puncture`):**
   Over any field `K` carrying an admissible product-formula family `[Height.AdmissibleAbsValues K]`
   (in particular `ℚ` and every `NumberField K`), proves projective scale-invariance of the adelic
   pluricanonical capacity and uniform `O(1)` deviation from `Height.logHeight` across arbitrarily
   small puncture distances.
-/

@[expose] public section

namespace ArithmeticJets.PluricanonicalCapacity

open Finset MeasureTheory

/-! ## Section 1: Single-Coordinate Radial Primitives and Exact Interval Integrals -/

/-- Carlson–Griffiths radial primitive `c(r) = 1 - 1 / (1 - log r)` on `r ∈ (0, 1]`. -/
noncomputable def cgRadial (r : ℝ) : ℝ :=
  1 - 1 / (1 - Real.log r)

/-- Unweighted logarithmic radial primitive `u(r) = log(1 - log r)` on `r ∈ (0, 1]`. -/
noncomputable def unweightedRadial (r : ℝ) : ℝ :=
  Real.log (1 - Real.log r)

@[simp]
theorem cgRadial_one : cgRadial 1 = 0 := by
  simp [cgRadial]

@[simp]
theorem unweightedRadial_one : unweightedRadial 1 = 0 := by
  simp [unweightedRadial]

/-- On `(0, 1]`, `cgRadial r` lies in `[0, 1)`. -/
theorem cgRadial_bounds {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    0 ≤ cgRadial r ∧ cgRadial r < 1 := by
  unfold cgRadial
  have hlog : Real.log r ≤ 0 := Real.log_nonpos hr0.le hr1
  have hden_ge : 1 ≤ 1 - Real.log r := by linarith
  have hden_pos : 0 < 1 - Real.log r := by linarith
  have hdiv_pos : 0 < 1 / (1 - Real.log r) := div_pos zero_lt_one hden_pos
  have hdiv_le : 1 / (1 - Real.log r) ≤ 1 := (div_le_one hden_pos).mpr hden_ge
  constructor <;> linarith

/-- On `(0, 1]`, `cgRadial r` is strictly positive if and only if `r < 1`. -/
theorem cgRadial_pos_iff {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    0 < cgRadial r ↔ r < 1 := by
  constructor
  · intro hpos
    by_contra hnot
    have hr_eq : r = 1 := le_antisymm hr1 (not_lt.mp hnot)
    rw [hr_eq, cgRadial_one] at hpos
    exact lt_irrefl 0 hpos
  · intro hlt
    unfold cgRadial
    have hlog : Real.log r < 0 := Real.log_neg hr0 hlt
    have hden_gt : 1 < 1 - Real.log r := by linarith
    have hden_pos : 0 < 1 - Real.log r := by linarith
    have hdiv_lt : 1 / (1 - Real.log r) < 1 := (div_lt_one hden_pos).mpr hden_gt
    linarith

/-- On `(0, 1]`, `unweightedRadial r ≥ 0`, with strict positivity if and only if `r < 1`. -/
theorem unweightedRadial_pos_iff {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    0 < unweightedRadial r ↔ r < 1 := by
  constructor
  · intro hpos
    by_contra hnot
    have hr_eq : r = 1 := le_antisymm hr1 (not_lt.mp hnot)
    rw [hr_eq, unweightedRadial_one] at hpos
    exact lt_irrefl 0 hpos
  · intro hlt
    unfold unweightedRadial
    have hlog : Real.log r < 0 := Real.log_neg hr0 hlt
    exact Real.log_pos (by linarith)

/-- Exact interval integral `∫_r^1 dt / (t (1 - log t)^2) = cgRadial r` for `r ∈ (0, 1]`. -/
theorem cgRadial_intervalIntegral {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    (∫ t in r..1, 1 / (t * (1 - Real.log t) ^ 2)) = cgRadial r := by
  have huIcc : Set.uIcc r 1 = Set.Icc r 1 := Set.uIcc_of_le hr1
  have hderiv : ∀ t ∈ Set.uIcc r 1,
      HasDerivAt (fun x ↦ (1 - Real.log x)⁻¹) (1 / (t * (1 - Real.log t) ^ 2)) t := by
    intro t ht
    rw [huIcc] at ht
    have ht0 : 0 < t := lt_of_lt_of_le hr0 ht.1
    have hlog : Real.log t ≤ 0 := Real.log_nonpos ht0.le ht.2
    have hden : 1 - Real.log t ≠ 0 := by linarith
    have h1 : HasDerivAt (fun x ↦ 1 - Real.log x) (0 - t⁻¹) t :=
      (hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_log ht0.ne')
    have h2 : HasDerivAt (fun x ↦ (1 - Real.log x)⁻¹) (-(0 - t⁻¹) / (1 - Real.log t) ^ 2) t :=
      h1.inv hden
    convert h2 using 1
    field_simp
    ring
  have hcont : ContinuousOn (fun t ↦ 1 / (t * (1 - Real.log t) ^ 2)) (Set.uIcc r 1) := by
    rw [huIcc]
    have hlog_c : ContinuousOn Real.log (Set.Icc r 1) :=
      Real.continuousOn_log.mono fun t ht ↦ (lt_of_lt_of_le hr0 ht.1).ne'
    have hden_c : ContinuousOn (fun t ↦ t * (1 - Real.log t) ^ 2) (Set.Icc r 1) :=
      continuousOn_id.mul ((continuousOn_const.sub hlog_c).pow 2)
    refine continuousOn_const.div hden_c fun t ht ↦ ?_
    have ht0 : 0 < t := lt_of_lt_of_le hr0 ht.1
    have hlog : Real.log t ≤ 0 := Real.log_nonpos ht0.le ht.2
    exact mul_ne_zero ht0.ne' (pow_ne_zero 2 (by linarith))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  unfold cgRadial
  simp [one_div]

/-- Exact interval integral `∫_r^1 dt / (t (1 - log t)) = unweightedRadial r` for `r ∈ (0, 1]`. -/
theorem unweightedRadial_intervalIntegral {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    (∫ t in r..1, 1 / (t * (1 - Real.log t))) = unweightedRadial r := by
  have huIcc : Set.uIcc r 1 = Set.Icc r 1 := Set.uIcc_of_le hr1
  have hderiv : ∀ t ∈ Set.uIcc r 1,
      HasDerivAt (fun x ↦ -Real.log (1 - Real.log x)) (1 / (t * (1 - Real.log t))) t := by
    intro t ht
    rw [huIcc] at ht
    have ht0 : 0 < t := lt_of_lt_of_le hr0 ht.1
    have hlog : Real.log t ≤ 0 := Real.log_nonpos ht0.le ht.2
    have hden : 1 - Real.log t ≠ 0 := by linarith
    have h1 : HasDerivAt (fun x ↦ 1 - Real.log x) (0 - t⁻¹) t :=
      (hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_log ht0.ne')
    have h2 : HasDerivAt (fun x ↦ -Real.log (1 - Real.log x))
        (-((0 - t⁻¹) / (1 - Real.log t))) t := (h1.log hden).neg
    convert h2 using 1
    field_simp
    ring
  have hcont : ContinuousOn (fun t ↦ 1 / (t * (1 - Real.log t))) (Set.uIcc r 1) := by
    rw [huIcc]
    have hlog_c : ContinuousOn Real.log (Set.Icc r 1) :=
      Real.continuousOn_log.mono fun t ht ↦ (lt_of_lt_of_le hr0 ht.1).ne'
    have hden_c : ContinuousOn (fun t ↦ t * (1 - Real.log t)) (Set.Icc r 1) :=
      continuousOn_id.mul (continuousOn_const.sub hlog_c)
    refine continuousOn_const.div hden_c fun t ht ↦ ?_
    have ht0 : 0 < t := lt_of_lt_of_le hr0 ht.1
    have hlog : Real.log t ≤ 0 := Real.log_nonpos ht0.le ht.2
    exact mul_ne_zero ht0.ne' (by linarith)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  unfold unweightedRadial
  simp

/-! ## Section 2: Arbitrary Codimension-`s` SNC Polydisk Uniformity vs Multi-Puncture Divergence -/

lemma prod_lt_one_of_nonneg_of_lt_one {α : Type*} {S : Finset α} (hS : S.Nonempty)
    {f : α → ℝ} (hf0 : ∀ i ∈ S, 0 ≤ f i) (hf1 : ∀ i ∈ S, f i < 1) :
    (∏ i ∈ S, f i) < 1 := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hf1 a (mem_singleton_self a)
  | cons a T ha hT ih =>
    rw [prod_cons]
    have ha0 : 0 ≤ f a := hf0 a (mem_cons_self a T)
    have ha1 : f a < 1 := hf1 a (mem_cons_self a T)
    have hT1 : (∏ i ∈ T, f i) < 1 :=
      ih (fun i hi ↦ hf0 i (mem_cons.mpr (Or.inr hi)))
        (fun i hi ↦ hf1 i (mem_cons.mpr (Or.inr hi)))
    exact lt_of_le_of_lt (mul_le_of_le_one_right ha0 hT1.le) ha1

/-- **Uniform SNC Polydisk Bound (`[0, 1)` Across All Codimensions `s ≥ 1`):**
For every `s ≥ 1` and every puncture radius tuple `r ∈ (0, 1]^s`, the `s`-fold Carlson–Griffiths
radial product lies uniformly in `[0, 1)`. -/
theorem cg_polydisk_bound {s : ℕ} (hs : 1 ≤ s) {r : Fin s → ℝ}
    (hr : ∀ j : Fin s, 0 < r j ∧ r j ≤ 1) :
    0 ≤ (∏ j : Fin s, cgRadial (r j)) ∧ (∏ j : Fin s, cgRadial (r j)) < 1 := by
  have hne : (univ : Finset (Fin s)).Nonempty :=
    ⟨⟨0, by omega⟩, mem_univ _⟩
  refine ⟨prod_nonneg fun j _ ↦ (cgRadial_bounds (hr j).1 (hr j).2).1, ?_⟩
  exact prod_lt_one_of_nonneg_of_lt_one hne
    (fun j _ ↦ (cgRadial_bounds (hr j).1 (hr j).2).1)
    (fun j _ ↦ (cgRadial_bounds (hr j).1 (hr j).2).2)

/-- **Strict Positivity Criterion on `(0, 1]^s`:**
Because `cgRadial 1 = 0`, `∏_{j=1}^s cgRadial (r_j) > 0` holds if and only if every coordinate
satisfies `r_j < 1`. -/
theorem cg_polydisk_pos_iff {s : ℕ} {r : Fin s → ℝ}
    (hr : ∀ j : Fin s, 0 < r j ∧ r j ≤ 1) :
    0 < (∏ j : Fin s, cgRadial (r j)) ↔ ∀ j : Fin s, r j < 1 := by
  constructor
  · intro hpos j
    rw [← cgRadial_pos_iff (hr j).1 (hr j).2]
    by_contra hnot
    have hle : cgRadial (r j) ≤ 0 := not_lt.mp hnot
    have hge : 0 ≤ cgRadial (r j) := (cgRadial_bounds (hr j).1 (hr j).2).1
    have hzero : cgRadial (r j) = 0 := le_antisymm hle hge
    have hpz : (∏ i : Fin s, cgRadial (r i)) = 0 :=
      prod_eq_zero (mem_univ j) hzero
    linarith
  · intro hall
    exact prod_pos fun j _ ↦ (cgRadial_pos_iff (hr j).1 (hr j).2).mpr (hall j)

/-- Exact evaluation of the `s`-fold product of 1D Carlson–Griffiths radial integrals on
`∏_j [r_j, 1]`. -/
theorem cg_polydisk_integral_product {s : ℕ} {r : Fin s → ℝ}
    (hr : ∀ j : Fin s, 0 < r j ∧ r j ≤ 1) :
    (∏ j : Fin s, ∫ t in (r j)..1, 1 / (t * (1 - Real.log t) ^ 2)) =
      ∏ j : Fin s, cgRadial (r j) := by
  refine prod_congr rfl fun j _ ↦ ?_
  exact cgRadial_intervalIntegral (hr j).1 (hr j).2

/-- **Unweighted Multi-Puncture Divergence:**
When the remaining coordinates `j ≠ j₀` are fixed in `(0, 1)`, sending `r_{j₀} → 0⁺` drives the
unweighted `s`-fold product `∏_{j=1}^s log(1 - log r_j)` above any prescribed real bound `M`. -/
theorem unweighted_polydisk_unbounded {s : ℕ} (j₀ : Fin s) {r : Fin s → ℝ}
    (hr : ∀ j : Fin s, j ≠ j₀ → 0 < r j ∧ r j < 1) (M : ℝ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
      M ≤ ∏ j : Fin s, unweightedRadial (Function.update r j₀ ρ j) := by
  let rest : ℝ := ∏ j ∈ univ.erase j₀, unweightedRadial (r j)
  have hrest_pos : 0 < rest := by
    refine prod_pos fun j hj ↦ ?_
    have hj_ne : j ≠ j₀ := (mem_erase.mp hj).1
    exact (unweightedRadial_pos_iff (hr j hj_ne).1 (hr j hj_ne).2.le).mpr (hr j hj_ne).2
  let B : ℝ := max (M / rest) 1
  have hB_ge : M / rest ≤ B := le_max_left _ _
  have hB_pos : 0 < Real.exp B := Real.exp_pos B
  let ρ : ℝ := Real.exp (-Real.exp B)
  have hρ0 : 0 < ρ := Real.exp_pos _
  have hρ1 : ρ < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  refine ⟨ρ, hρ0, hρ1, ?_⟩
  rw [← mul_prod_erase univ _ (mem_univ j₀), Function.update_self]
  have herase : (∏ j ∈ univ.erase j₀, unweightedRadial (Function.update r j₀ ρ j)) = rest := by
    refine prod_congr rfl fun j hj ↦ ?_
    rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [herase]
  have hunw : B ≤ unweightedRadial ρ := by
    unfold unweightedRadial
    dsimp [ρ]
    rw [Real.log_exp]
    have hle : Real.exp B ≤ 1 - -Real.exp B := by linarith
    have hlog := Real.log_le_log hB_pos hle
    rwa [Real.log_exp] at hlog
  have hM : M ≤ B * rest := (div_le_iff₀ hrest_pos).mp hB_ge
  exact le_trans hM (mul_le_mul_of_nonneg_right hunw hrest_pos.le)

/-! ## Section 3: Compact Away-from-Boundary Annulus Submean Uniformity -/

lemma finset_prod_le_prod {α : Type*} (S : Finset α) {f g : α → ℝ}
    (hf : ∀ i ∈ S, 0 ≤ f i) (hfg : ∀ i ∈ S, f i ≤ g i) :
    (∏ i ∈ S, f i) ≤ ∏ i ∈ S, g i := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a T ha ih =>
    rw [prod_cons, prod_cons]
    have ha0 : 0 ≤ f a := hf a (mem_cons_self a T)
    have hag : f a ≤ g a := hfg a (mem_cons_self a T)
    have hT0 : 0 ≤ ∏ i ∈ T, f i :=
      prod_nonneg fun i hi ↦ hf i (mem_cons.mpr (Or.inr hi))
    have hTg : (∏ i ∈ T, f i) ≤ ∏ i ∈ T, g i :=
      ih (fun i hi ↦ hf i (mem_cons.mpr (Or.inr hi)))
        (fun i hi ↦ hfg i (mem_cons.mpr (Or.inr hi)))
    exact mul_le_mul hag hTg hT0 (le_trans ha0 hag)

/-- On any compact away-from-boundary annulus `r_j ∈ [r_min, r_max] ⊂ (0, 1]`, the multi-divisor
Carlson–Griffiths Poincaré weight `∏_j (1 - log r_j)^(-2)` is uniformly bounded above and away from
zero. -/
theorem cg_annulus_weight_bounds {s : ℕ} {r_min r_max : ℝ}
    (hmin : 0 < r_min) (hmax : r_max ≤ 1) {r : Fin s → ℝ}
    (hr : ∀ j : Fin s, r_min ≤ r j ∧ r j ≤ r_max) :
    (1 / (1 - Real.log r_min) ^ 2) ^ s ≤ (∏ j : Fin s, 1 / (1 - Real.log (r j)) ^ 2) ∧
      (∏ j : Fin s, 1 / (1 - Real.log (r j)) ^ 2) ≤ (1 / (1 - Real.log r_max) ^ 2) ^ s := by
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · simp
  · have hmax_pos : 0 < r_max :=
      lt_of_lt_of_le hmin ((hr ⟨0, hs_pos⟩).1.trans (hr ⟨0, hs_pos⟩).2)
    constructor
    · calc (1 / (1 - Real.log r_min) ^ 2) ^ s
          = ∏ _j : Fin s, (1 / (1 - Real.log r_min) ^ 2) := by simp
        _ ≤ ∏ j : Fin s, 1 / (1 - Real.log (r j)) ^ 2 := by
          refine finset_prod_le_prod univ (fun _ _ ↦ by positivity) fun j _ ↦ ?_
          have hrj0 : 0 < r j := lt_of_lt_of_le hmin (hr j).1
          have hlog_le : Real.log r_min ≤ Real.log (r j) :=
            Real.log_le_log hmin (hr j).1
          have hlog_rj : Real.log (r j) ≤ 0 :=
            Real.log_nonpos hrj0.le ((hr j).2.trans hmax)
          have hden_pos : 0 < 1 - Real.log (r j) := by linarith
          have hden_le : 1 - Real.log (r j) ≤ 1 - Real.log r_min := by linarith
          have hsq_le : (1 - Real.log (r j)) ^ 2 ≤ (1 - Real.log r_min) ^ 2 :=
            pow_le_pow_left₀ hden_pos.le hden_le 2
          exact one_div_le_one_div_of_le (pow_pos hden_pos 2) hsq_le
    · refine le_trans (finset_prod_le_prod univ (g := fun _ ↦ 1 / (1 - Real.log r_max) ^ 2)
        (fun _ _ ↦ by positivity) fun j _ ↦ ?_) (by simp)
      have hrj0 : 0 < r j := lt_of_lt_of_le hmin (hr j).1
      have hlog_le : Real.log (r j) ≤ Real.log r_max :=
        Real.log_le_log hrj0 (hr j).2
      have hlog_max : Real.log r_max ≤ 0 := Real.log_nonpos hmax_pos.le hmax
      have hden_pos : 0 < 1 - Real.log r_max := by linarith
      have hden_le : 1 - Real.log r_max ≤ 1 - Real.log (r j) := by linarith
      have hsq_le : (1 - Real.log r_max) ^ 2 ≤ (1 - Real.log (r j)) ^ 2 :=
        pow_le_pow_left₀ hden_pos.le hden_le 2
      exact one_div_le_one_div_of_le (pow_pos hden_pos 2) hsq_le

/-- **Submean Annulus Upper Bound Independent of Puncture Distance:**
If an interior evaluation `u ≥ 0` satisfies the plurisubharmonic annulus average `u * volA ≤ massA`
over a fixed away-from-boundary annulus of volume `volA > 0` where the Poincaré-weighted mass is at
most `1` (`massA * ((1 - log r_min)^(-2))^s ≤ 1`), then `u ≤ (1 - log r_min)^(2s) / volA`. -/
theorem cg_submean_annulus_eval_le {s : ℕ} {r_min volA massA u : ℝ}
    (hr0 : 0 < r_min) (hr1 : r_min ≤ 1) (hvol : 0 < volA)
    (hsub : u * volA ≤ massA)
    (hcg : massA * (1 / (1 - Real.log r_min) ^ 2) ^ s ≤ 1) :
    u ≤ (1 - Real.log r_min) ^ (2 * s) / volA := by
  have hlog : Real.log r_min ≤ 0 := Real.log_nonpos hr0.le hr1
  have hbase : 0 < 1 - Real.log r_min := by linarith
  have hpow_pos : 0 < (1 - Real.log r_min) ^ (2 * s) := pow_pos hbase (2 * s)
  have hinv_eq : (1 / (1 - Real.log r_min) ^ 2) ^ s = ((1 - Real.log r_min) ^ (2 * s))⁻¹ := by
    rw [one_div, inv_pow, ← pow_mul]
  rw [hinv_eq] at hcg
  have hmass : massA ≤ (1 - Real.log r_min) ^ (2 * s) := by
    have := mul_le_mul_of_nonneg_right hcg hpow_pos.le
    rwa [mul_assoc, inv_mul_cancel₀ hpow_pos.ne', mul_one, one_mul] at this
  exact (le_div_iff₀ hvol).mpr (hsub.trans hmass)

/-! ## Section 4: Adelic Product Formula Pluricanonical Capacity & `Height.logHeight` Recovery -/

section AdelicCapacity

open Height Height.AdmissibleAbsValues

/-- Multiplicative adelic Carlson–Griffiths pluricanonical capacity of a tuple `x : ι → K`,
pairing archimedean local capacity evaluations `B_arch v x` with the non-archimedean logarithmic
sup-norm factors `⨆ i, v (x i)`. -/
noncomputable def adelicMulCapacity {K ι : Type*} [Field K] [AdmissibleAbsValues K]
    (B_arch : AbsoluteValue K ℝ → (ι → K) → ℝ) (x : ι → K) : ℝ :=
  have : Decidable (x = 0) := Classical.propDecidable _
  if x = 0 then 1
  else (archAbsVal.map fun v ↦ B_arch v x).prod * ∏ᶠ v : nonarchAbsVal, ⨆ i, v.val (x i)

/-- Logarithmic adelic Carlson–Griffiths pluricanonical capacity `log (adelicMulCapacity ...)`. -/
noncomputable def adelicLogCapacity {K ι : Type*} [Field K] [AdmissibleAbsValues K]
    (B_arch : AbsoluteValue K ℝ → (ι → K) → ℝ) (x : ι → K) : ℝ :=
  Real.log (adelicMulCapacity B_arch x)

lemma multiset_arch_sup_pos {K ι : Type*} [Field K] [Finite ι]
    (M : Multiset (AbsoluteValue K ℝ)) {x : ι → K} (hx : x ≠ 0) :
    0 < (M.map fun v ↦ ⨆ i, v (x i)).prod := by
  obtain ⟨i₀, hi₀⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
  induction M using Multiset.induction_on with
  | empty => simp
  | cons v N ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    have hv_pos : 0 < v (x i₀) := v.pos hi₀
    have hsup_pos : 0 < ⨆ i, v (x i) :=
      lt_of_lt_of_le hv_pos (Finite.le_ciSup (fun i ↦ v (x i)) i₀)
    exact mul_pos hsup_pos ih

lemma multiset_prod_arch_sandwich {K ι : Type*} [Field K] [Finite ι]
    (M : Multiset (AbsoluteValue K ℝ))
    {B_arch : AbsoluteValue K ℝ → (ι → K) → ℝ} {x : ι → K} (hx : x ≠ 0)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hlo : ∀ v ∈ M, c₁ * (⨆ i, v (x i)) ≤ B_arch v x)
    (hhi : ∀ v ∈ M, B_arch v x ≤ c₂ * (⨆ i, v (x i))) :
    c₁ ^ M.card * (M.map fun v ↦ ⨆ i, v (x i)).prod ≤ (M.map fun v ↦ B_arch v x).prod ∧
      (M.map fun v ↦ B_arch v x).prod ≤ c₂ ^ M.card * (M.map fun v ↦ ⨆ i, v (x i)).prod := by
  obtain ⟨i₀, hi₀⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
  induction M using Multiset.induction_on with
  | empty => simp
  | cons v N ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
    have hv_pos : 0 < ⨆ i, v (x i) :=
      lt_of_lt_of_le (v.pos hi₀) (Finite.le_ciSup (fun i ↦ v (x i)) i₀)
    have hN_pos : 0 < (N.map fun w ↦ ⨆ i, w (x i)).prod := multiset_arch_sup_pos N hx
    obtain ⟨ih_lo, ih_hi⟩ := ih
      (fun w hw ↦ hlo w (Multiset.mem_cons_of_mem hw))
      (fun w hw ↦ hhi w (Multiset.mem_cons_of_mem hw))
    have hv_lo : c₁ * (⨆ i, v (x i)) ≤ B_arch v x := hlo v (Multiset.mem_cons_self v N)
    have hv_hi : B_arch v x ≤ c₂ * (⨆ i, v (x i)) := hhi v (Multiset.mem_cons_self v N)
    have hB_nn : 0 ≤ B_arch v x := le_trans (mul_pos hc₁ hv_pos).le hv_lo
    have hBN_nn : 0 ≤ (N.map fun w ↦ B_arch w x).prod :=
      le_trans (mul_pos (pow_pos hc₁ _) hN_pos).le ih_lo
    constructor
    · calc c₁ * c₁ ^ N.card * ((⨆ i, v (x i)) * (N.map fun w ↦ ⨆ i, w (x i)).prod)
          = (c₁ * (⨆ i, v (x i))) * (c₁ ^ N.card * (N.map fun w ↦ ⨆ i, w (x i)).prod) := by ring
        _ ≤ B_arch v x * (N.map fun w ↦ B_arch w x).prod :=
          mul_le_mul hv_lo ih_lo (mul_pos (pow_pos hc₁ _) hN_pos).le hB_nn
    · calc B_arch v x * (N.map fun w ↦ B_arch w x).prod
          ≤ (c₂ * (⨆ i, v (x i))) * (c₂ ^ N.card * (N.map fun w ↦ ⨆ i, w (x i)).prod) :=
          mul_le_mul hv_hi ih_hi hBN_nn (mul_pos hc₂ hv_pos).le
        _ = c₂ * c₂ ^ N.card * ((⨆ i, v (x i)) * (N.map fun w ↦ ⨆ i, w (x i)).prod) := by ring

/-- **Projective Scale-Invariance of Adelic Pluricanonical Capacity via the Product Formula:**
For any homogeneous archimedean local capacity family `B_arch v (c • x) = v c * B_arch v x`,
scaling a tuple `x : ι → K` by `c ∈ K \ {0}` leaves `adelicMulCapacity` and `adelicLogCapacity`
invariant. -/
theorem adelicLogCapacity_smul_eq {K ι : Type*} [Field K] [AdmissibleAbsValues K] [Finite ι]
    {B_arch : AbsoluteValue K ℝ → (ι → K) → ℝ}
    (hhom : ∀ v ∈ archAbsVal, ∀ (c : K) (x : ι → K), c ≠ 0 → x ≠ 0 →
      B_arch v (c • x) = v c * B_arch v x)
    (x : ι → K) {c : K} (hc : c ≠ 0) :
    adelicMulCapacity B_arch (c • x) = adelicMulCapacity B_arch x ∧
      adelicLogCapacity B_arch (c • x) = adelicLogCapacity B_arch x := by
  suffices hmul : adelicMulCapacity B_arch (c • x) = adelicMulCapacity B_arch x by
    exact ⟨hmul, congrArg Real.log hmul⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp [smul_zero]
  · have hcx : c • x ≠ 0 := fun h ↦ hx ((smul_eq_zero.mp h).resolve_left hc)
    unfold adelicMulCapacity
    simp only [hx, hcx, ↓reduceIte]
    have hmap_B : (archAbsVal.map fun v ↦ B_arch v (c • x)) =
        archAbsVal.map fun v ↦ v c * B_arch v x :=
      Multiset.map_congr rfl fun v hv ↦ hhom v hv c x hc hx
    rw [hmap_B, Multiset.prod_map_mul]
    obtain ⟨i₀, hi₀⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
    have hmap_sup : (archAbsVal.map fun v ↦ ⨆ i, v ((c • x) i)) =
        archAbsVal.map fun v ↦ v c * (⨆ i, v (x i)) := by
      refine Multiset.map_congr rfl fun v _ ↦ ?_
      have : Nonempty ι := ⟨i₀⟩
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, ← Real.mul_iSup_of_nonneg (v.nonneg c)]
    have hmh := mulHeight_smul_eq_mulHeight x hc
    rw [mulHeight_eq hx, mulHeight_eq hcx, hmap_sup, Multiset.prod_map_mul] at hmh
    have harch_pos : 0 < (archAbsVal.map fun v ↦ ⨆ i, v (x i)).prod :=
      multiset_arch_sup_pos archAbsVal hx
    apply mul_left_cancel₀ harch_pos.ne'
    calc (archAbsVal.map fun v ↦ ⨆ i, v (x i)).prod *
          (((archAbsVal.map fun v ↦ v c).prod * (archAbsVal.map fun v ↦ B_arch v x).prod) *
            ∏ᶠ v : nonarchAbsVal, ⨆ i, v.val ((c • x) i))
        = (archAbsVal.map fun v ↦ B_arch v x).prod *
            (((archAbsVal.map fun v ↦ v c).prod *
              (archAbsVal.map fun v ↦ ⨆ i, v (x i)).prod) *
              ∏ᶠ v : nonarchAbsVal, ⨆ i, v.val ((c • x) i)) := by ring
      _ = (archAbsVal.map fun v ↦ B_arch v x).prod *
            ((archAbsVal.map fun v ↦ ⨆ i, v (x i)).prod *
              ∏ᶠ v : nonarchAbsVal, ⨆ i, v.val (x i)) := by rw [hmh]
      _ = (archAbsVal.map fun v ↦ ⨆ i, v (x i)).prod *
            ((archAbsVal.map fun v ↦ B_arch v x).prod *
              ∏ᶠ v : nonarchAbsVal, ⨆ i, v.val (x i)) := by ring

/-- **Uniform `O(1)` Deviation Between Adelic Carlson–Griffiths Capacity and `Height.logHeight`:**
Whenever the annulus-averaged archimedean capacity evaluations satisfy
`c₁ * (⨆ i, v (x i)) ≤ B_arch v x ≤ c₂ * (⨆ i, v (x i))` (`0 < c₁, c₂`),
`adelicLogCapacity B_arch x` deviates from `Height.logHeight x` by at most
`(#archAbsVal) * max |log c₁| |log c₂|`, uniformly across arbitrarily small puncture distances. -/
theorem adelicLogCapacity_sub_logHeight_bounds {K ι : Type*} [Field K] [AdmissibleAbsValues K]
    [Finite ι] {B_arch : AbsoluteValue K ℝ → (ι → K) → ℝ} {x : ι → K} (hx : x ≠ 0)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hlo : ∀ v ∈ archAbsVal, c₁ * (⨆ i, v (x i)) ≤ B_arch v x)
    (hhi : ∀ v ∈ archAbsVal, B_arch v x ≤ c₂ * (⨆ i, v (x i))) :
    ((archAbsVal (K := K)).card : ℝ) * Real.log c₁ ≤ adelicLogCapacity B_arch x - logHeight x ∧
      adelicLogCapacity B_arch x - logHeight x ≤
        ((archAbsVal (K := K)).card : ℝ) * Real.log c₂ := by
  let M : Multiset (AbsoluteValue K ℝ) := archAbsVal (K := K)
  obtain ⟨harch_lo, harch_hi⟩ :=
    multiset_prod_arch_sandwich M hx hc₁ hc₂ hlo hhi
  have hmh_pos : 0 < mulHeight x := mulHeight_pos x
  rw [mulHeight_eq hx] at hmh_pos
  have harch_pos : 0 < (M.map fun v ↦ ⨆ i, v (x i)).prod :=
    multiset_arch_sup_pos M hx
  have hfin_pos : 0 < ∏ᶠ v : nonarchAbsVal, ⨆ i, v.val (x i) :=
    pos_of_mul_pos_right hmh_pos harch_pos.le
  have hcap_eq : adelicMulCapacity B_arch x =
      (M.map fun v ↦ B_arch v x).prod * ∏ᶠ v : nonarchAbsVal, ⨆ i, v.val (x i) := by
    simp [adelicMulCapacity, hx, M]
  have hlo_mul : c₁ ^ M.card * mulHeight x ≤ adelicMulCapacity B_arch x := by
    rw [mulHeight_eq hx, hcap_eq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right harch_lo hfin_pos.le
  have hhi_mul : adelicMulCapacity B_arch x ≤ c₂ ^ M.card * mulHeight x := by
    rw [mulHeight_eq hx, hcap_eq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right harch_hi hfin_pos.le
  have hmh_pos' : 0 < mulHeight x := mulHeight_pos x
  have hlo_pos : 0 < c₁ ^ M.card * mulHeight x :=
    mul_pos (pow_pos hc₁ _) hmh_pos'
  have hcap_pos : 0 < adelicMulCapacity B_arch x := lt_of_lt_of_le hlo_pos hlo_mul
  unfold adelicLogCapacity
  rw [logHeight_eq_log_mulHeight]
  have hlog1 := Real.log_le_log hlo_pos hlo_mul
  have hlog2 := Real.log_le_log hcap_pos hhi_mul
  rw [Real.log_mul (pow_pos hc₁ _).ne' hmh_pos'.ne', Real.log_pow] at hlog1
  rw [Real.log_mul (pow_pos hc₂ _).ne' hmh_pos'.ne', Real.log_pow] at hlog2
  constructor <;> linarith

/-- Concrete `ℙ¹(ℚ) \ {0, 1, ∞}` specialization at `[1 : c]` (`c ≥ 1`): `Height.logHeight ![1, c]`
equals `Real.log c` and `adelicLogCapacity` stays within a uniform `O(1)` constant of `Real.log c`
for all `c ≥ 1`, eliminating the `-1/2 log(1 + log c)` unweighted puncture loss. -/
theorem adelicLogCapacity_rat_puncture {B_arch : AbsoluteValue ℚ ℝ → (Fin 2 → ℚ) → ℝ}
    {c : ℕ} (hc : 1 ≤ c) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hlo : ∀ v ∈ (archAbsVal (K := ℚ)),
      c₁ * (⨆ i, v (![1, (c : ℚ)] i)) ≤ B_arch v ![1, (c : ℚ)])
    (hhi : ∀ v ∈ (archAbsVal (K := ℚ)),
      B_arch v ![1, (c : ℚ)] ≤ c₂ * (⨆ i, v (![1, (c : ℚ)] i))) :
    logHeight ![1, (c : ℚ)] = Real.log c ∧
      (archAbsVal (K := ℚ)).card * Real.log c₁ ≤
        adelicLogCapacity B_arch ![1, (c : ℚ)] - Real.log c ∧
      adelicLogCapacity B_arch ![1, (c : ℚ)] - Real.log c ≤
        (archAbsVal (K := ℚ)).card * Real.log c₂ := by
  have : NeZero c := ⟨by omega⟩
  have hht : logHeight ![(1 : ℚ), (c : ℚ)] = Real.log c := by
    rw [logHeight_swap, ← logHeight₁_eq_logHeight, Rat.logHeight₁_natCast]
  have hne : ![(1 : ℚ), (c : ℚ)] ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    norm_num at h0
  obtain ⟨hb1, hb2⟩ := adelicLogCapacity_sub_logHeight_bounds hne hc₁ hc₂ hlo hhi
  rw [hht] at hb1 hb2
  exact ⟨hht, hb1, hb2⟩

end AdelicCapacity

end ArithmeticJets.PluricanonicalCapacity
