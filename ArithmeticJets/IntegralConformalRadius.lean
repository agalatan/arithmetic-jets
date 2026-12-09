/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ArithmeticJets.RationalAbc
public import Mathlib.Analysis.Complex.Basic

/-!
# Integral Conformal Radius, Continued-Fraction Univalence, and Diophantine Stabilization

This module formalizes the integral conformal radius `ρ(E)` of real subsets `E ⊆ ℝ` under univalent
monic integer Laurent expansions `G(t) = t⁻¹ + b₀ + ∑_{j=1}^M b_j t^j` on punctured disks
`0 < ‖t‖ < r` (`Arithmetic-disks` §1):

1. **Grönwall-Admissible Integral Laurent Maps, Joukowski Slit Univalence, & `r ≥ 1` Rigidity:**
   - Proves univalence (`joukowskiMap_injOn`), real-slit avoidance `[m - 2L, m + 2L]`
     (`joukowskiMap_avoids_slit`), and Grönwall area tightness at `r = 1 / L = 4 / (v - u)` for
     `J(m, L)(t) = t⁻¹ + m + L^2 t`.
   - Proves the algebraic Faber center bound `|x - b₀| ≤ 2 / r` unconditionally for all degree-`≤ 1`
     Laurent maps `t⁻¹ + b₀ + b₁ t` (`intSlitMap_avoids_imp_abs_sub_le`), linking the degree-`≤ 1`
     family `AdmissibleSlitRadius` (`slitConformalRadius`), the class-`Σ` Faber-admissible family
     `AdmissibleIntegralRadius` (`integralConformalRadius`, carrying Grönwall's area inequality on
     `G` and on the odd square-root transform `√(G(t^2) - x)`), and the pure Grönwall-sum family
     `AdmissibleGronwallRadius` (`gronwallConformalRadius`).
   - Proves the exact `r > 1` (`∀ j ≥ 1, b_j = 0`, avoiding `E` iff `∀ x ∈ E, |x - b₀| ≤ 1 / r`)
     and `r = 1` (`∀ j ≥ 2, b_j = 0` and `b₁ ∈ {-1, 0, 1}`, where `b₁ = -1` hits every
     `x ∈ ℝ \ {b₀}` inside `puncturedDisk 1`) rigidity classifications from Grönwall's sum alone,
     showing all three admissibility notions coincide identically on `{r ≥ 1}`.

2. **Continued-Fraction Convergent Univalence Theorem & Next-Quotient Dichotomy:**
   - For `x₀ = -s / c ∈ (-1, 0)` and `y = 1 / (c^2 (a / c - α)) - s / c`, proves
     `integralConformalRadius {x₀, y} ≤ 1 ↔ y ∉ (-2, 1)` (and likewise for `slitConformalRadius`
     and `gronwallConformalRadius`).
   - Proves exact convergent-frame formulas (`y = -(α_next + 1) < -2` for even convergents and
     `y = α_next > 1` for odd convergents), the converse convergent characterization
     `y ∉ [-2, 1] ↔ ∃ F : ConvergentFrame, ...`, and the sharp next-partial-quotient dichotomy
     (`A := ⌊α_next⌋₊`, `α_next ≠ 3`): `A ∈ {1, 2} ↔ ρ(E) = 1` and `3 ≤ A ↔ ρ(E) < 1`.

3. **Diophantine Stabilization `lim_{N → ∞} N · ρ(N · E) = 4 / diam(E)` & Roth / `abc` Bridges:**
   - Proves an explicit `O(1 / N)` two-sided stabilization sandwich and deduces
     `lim_{N → ∞} N · ρ₁(N · E) = lim_{N → ∞} N · ρ(N · E) = 4 / diam(E)` for every nonempty finite
     set `E : Finset ℝ` with `diam(E) > 0`.
   - Identifies the stabilized conformal capacities `4 c^2 |α - a / c|` for the Roth pair and
     `4 rad(a b c) / c` for minimal-Wronskian `abc` linear-form triples (bridged directly to
     `ArithmeticJets.integer_global_attainment` and `ArithmeticJets.RationalAbc.naturalRadical`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace ArithmeticJets.IntegralConformalRadius

open Filter Topology UniqueFactorizationMonoid

/-! ## Part I: Joukowski Univalence, Grönwall Rigidity (`r > 1`, `r = 1`), and Conformal Radii -/

/-- The punctured open disk `{t ∈ ℂ | t ≠ 0 ∧ ‖t‖ < r}` around the origin. -/
def puncturedDisk (r : ℝ) : Set ℂ :=
  {t : ℂ | t ≠ 0 ∧ ‖t‖ < r}

/-- Real-parameter Joukowski Laurent map `J(m, L)(t) = t⁻¹ + m + L^2 t`. -/
def joukowskiMap (m L : ℝ) (t : ℂ) : ℂ :=
  t⁻¹ + (m : ℂ) + ((L ^ 2 : ℝ) : ℂ) * t

/-- Degree-`≤ 1` integer Laurent slit map `G(t) = t⁻¹ + b₀ + b₁ t`. -/
def intSlitMap (b0 b1 : ℤ) (t : ℂ) : ℂ :=
  t⁻¹ + (b0 : ℂ) + (b1 : ℂ) * t

/-- General monic integer Laurent expansion `G(t) = t⁻¹ + b₀ + ∑_{j=1}^M b_j t^j`. -/
def intLaurentMap (M : ℕ) (b0 : ℤ) (b : ℕ → ℤ) (t : ℂ) : ℂ :=
  t⁻¹ + (b0 : ℂ) + ∑ j ∈ Finset.Icc 1 M, (b j : ℂ) * t ^ j

/-- The Grönwall area sum `∑_{j=1}^M j b_j^2 r^{2j}` on `puncturedDisk r`. -/
def gronwallAreaSum (M : ℕ) (b : ℕ → ℤ) (r : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 M, (j : ℝ) * (b j : ℝ) ^ 2 * r ^ (2 * j)

/-- Pure Grönwall-sum admissibility on `puncturedDisk r` across arbitrary Laurent degree `M`. -/
def AdmissibleGronwallRadius (E : Set ℝ) (r : ℝ) : Prop :=
  0 < r ∧ ∃ (M : ℕ) (b0 : ℤ) (b : ℕ → ℤ),
    Set.InjOn (intLaurentMap M b0 b) (puncturedDisk r) ∧
    gronwallAreaSum M b r ≤ (r ^ 2)⁻¹ ∧
    ∀ t ∈ puncturedDisk r, ∀ x ∈ E, intLaurentMap M b0 b t ≠ (x : ℂ)

/-- Degree-`≤ 1` integer slit-map admissibility on `puncturedDisk r`. -/
def AdmissibleSlitRadius (E : Set ℝ) (r : ℝ) : Prop :=
  0 < r ∧ ∃ b0 b1 : ℤ,
    Set.InjOn (intSlitMap b0 b1) (puncturedDisk r) ∧
    (b1 : ℝ) ^ 2 * r ^ 2 ≤ (r ^ 2)⁻¹ ∧
    ∀ t ∈ puncturedDisk r, ∀ x ∈ E, intSlitMap b0 b1 t ≠ (x : ℂ)

/-- Class-`Σ` integral conformal-radius admissibility on `puncturedDisk r`, pairing Grönwall's area
bound on `G` with the Faber–Bieberbach center bound `|x - b₀| ≤ 2 / r` (from Grönwall's area bound
on the odd square-root transform `√(G(t^2) - x)`). -/
def AdmissibleIntegralRadius (E : Set ℝ) (r : ℝ) : Prop :=
  0 < r ∧ ∃ (M : ℕ) (b0 : ℤ) (b : ℕ → ℤ),
    Set.InjOn (intLaurentMap M b0 b) (puncturedDisk r) ∧
    gronwallAreaSum M b r ≤ (r ^ 2)⁻¹ ∧
    (∀ x ∈ E, |x - (b0 : ℝ)| ≤ 2 / r) ∧
    ∀ t ∈ puncturedDisk r, ∀ x ∈ E, intLaurentMap M b0 b t ≠ (x : ℂ)

/-- Supremum of pure Grönwall-sum admissible radii omitting `E`. -/
def gronwallConformalRadius (E : Set ℝ) : ℝ :=
  sSup {r : ℝ | AdmissibleGronwallRadius E r}

/-- Supremum of degree-`≤ 1` integer slit-map admissible radii omitting `E`. -/
def slitConformalRadius (E : Set ℝ) : ℝ :=
  sSup {r : ℝ | AdmissibleSlitRadius E r}

/-- The integral conformal radius `ρ(E)` omitting `E`. -/
def integralConformalRadius (E : Set ℝ) : ℝ :=
  sSup {r : ℝ | AdmissibleIntegralRadius E r}

/-- Exact difference factorization for the Joukowski map at nonzero complex arguments. -/
theorem joukowskiMap_sub_factor (m L : ℝ) {t₁ t₂ : ℂ} (ht₁ : t₁ ≠ 0) (ht₂ : t₂ ≠ 0) :
    joukowskiMap m L t₁ - joukowskiMap m L t₂ =
      (t₁ - t₂) * (((L ^ 2 : ℝ) : ℂ) * t₁ * t₂ - 1) / (t₁ * t₂) := by
  unfold joukowskiMap
  field_simp [ht₁, ht₂]
  ring

/-- **Joukowski Univalence on `puncturedDisk r`:**
For `0 < L` and `0 < r ≤ 1 / L`, `joukowskiMap m L` is injective on `puncturedDisk r`. -/
theorem joukowskiMap_injOn (m : ℝ) {L r : ℝ} (hL : 0 < L) (hr : 0 < r) (hrL : r ≤ 1 / L) :
    Set.InjOn (joukowskiMap m L) (puncturedDisk r) := by
  intro t₁ ht₁ t₂ ht₂ heq
  rcases ht₁ with ⟨ht₁0, hnt₁⟩
  rcases ht₂ with ⟨ht₂0, hnt₂⟩
  have hsub : joukowskiMap m L t₁ - joukowskiMap m L t₂ = 0 := sub_eq_zero.mpr heq
  rw [joukowskiMap_sub_factor m L ht₁0 ht₂0] at hsub
  have hprod_ne : t₁ * t₂ ≠ 0 := mul_ne_zero ht₁0 ht₂0
  have hnum : (t₁ - t₂) * (((L ^ 2 : ℝ) : ℂ) * t₁ * t₂ - 1) = 0 :=
    (div_eq_zero_iff.mp hsub).resolve_right hprod_ne
  rcases mul_eq_zero.mp hnum with hdiff | hfac
  · exact sub_eq_zero.mp hdiff
  · exfalso
    have h1 : ((L ^ 2 : ℝ) : ℂ) * t₁ * t₂ = 1 := sub_eq_zero.mp hfac
    have hnorm1 : ‖((L ^ 2 : ℝ) : ℂ) * t₁ * t₂‖ = 1 := by rw [h1, norm_one]
    have hnorm_eq : ‖((L ^ 2 : ℝ) : ℂ) * t₁ * t₂‖ = L ^ 2 * (‖t₁‖ * ‖t₂‖) := by
      rw [mul_assoc, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (sq_pos_of_pos hL)]
    have hnt₂_pos : 0 < ‖t₂‖ := norm_pos_iff.mpr ht₂0
    have hprod_lt : ‖t₁‖ * ‖t₂‖ < r * r := by
      calc ‖t₁‖ * ‖t₂‖ < r * ‖t₂‖ := mul_lt_mul_of_pos_right hnt₁ hnt₂_pos
        _ < r * r := mul_lt_mul_of_pos_left hnt₂ hr
    have hrL_mul : r * L ≤ 1 := (le_div_iff₀ hL).mp hrL
    have hlt1 : L ^ 2 * (‖t₁‖ * ‖t₂‖) < 1 := by
      have hsq : L ^ 2 * (r * r) ≤ 1 := by
        have hnonneg : 0 ≤ r * L := by positivity
        nlinarith
      nlinarith [sq_pos_of_pos hL]
    linarith

/-- **Joukowski Real-Slit Avoidance:**
For `0 < L` and `0 < r ≤ 1 / L`, `joukowskiMap m L` omits the entire real interval
`[m - 2L, m + 2L]` on `puncturedDisk r`. -/
theorem joukowskiMap_avoids_slit (m : ℝ) {L r : ℝ} (hL : 0 < L) (_hr : 0 < r) (hrL : r ≤ 1 / L) :
    ∀ t ∈ puncturedDisk r, ∀ x ∈ Set.Icc (m - 2 * L) (m + 2 * L),
      joukowskiMap m L t ≠ (x : ℂ) := by
  rintro t ⟨ht0, hnt⟩ x ⟨hxl, hxu⟩ heq
  unfold joukowskiMap at heq
  set w : ℂ := (L : ℂ) * t
  set c : ℝ := (x - m) / (2 * L)
  have hc_le : c ^ 2 ≤ 1 := by
    have habs : |x - m| ≤ 2 * L := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    have hc_abs : |c| ≤ 1 := by
      unfold c
      rw [abs_div, abs_of_pos (by linarith : 0 < 2 * L)]
      exact (div_le_one (by linarith : 0 < 2 * L)).mpr habs
    rw [← sq_abs]
    nlinarith [abs_nonneg c]
  set s : ℝ := Real.sqrt (1 - c ^ 2)
  have hs_sq : c ^ 2 + s ^ 2 = 1 := by
    unfold s
    rw [Real.sq_sqrt (by linarith)]
    ring
  have hw_quad : (w - ((c : ℂ) + (s : ℂ) * Complex.I)) *
      (w - ((c : ℂ) - (s : ℂ) * Complex.I)) = 0 := by
    have hmul : t * (t⁻¹ + (m : ℂ) + ((L ^ 2 : ℝ) : ℂ) * t - (x : ℂ)) = 0 := by
      rw [sub_eq_zero.mpr heq, mul_zero]
    have hL0 : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
    have hc_def : ((x - m : ℝ) : ℂ) = 2 * (L : ℂ) * (c : ℂ) := by
      unfold c
      push_cast
      field_simp [hL0]
    have hs_cast : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast hs_sq
    have hpoly : w ^ 2 - 2 * (c : ℂ) * w + 1 = 0 := by
      have h2 : ((L ^ 2 : ℝ) : ℂ) = (L : ℂ) ^ 2 := by push_cast; ring
      have h3 : (x : ℂ) - (m : ℂ) = 2 * (L : ℂ) * (c : ℂ) := by
        rw [← Complex.ofReal_sub, hc_def]
      calc w ^ 2 - 2 * (c : ℂ) * w + 1
          = t * (t⁻¹ + (m : ℂ) + (L : ℂ) ^ 2 * t - (x : ℂ)) +
              (1 - t * t⁻¹) + t * ((x : ℂ) - (m : ℂ) - 2 * (L : ℂ) * (c : ℂ)) := by
            unfold w; ring
        _ = 0 := by rw [← h2, hmul, mul_inv_cancel₀ ht0, h3]; ring
    calc (w - ((c : ℂ) + (s : ℂ) * Complex.I)) * (w - ((c : ℂ) - (s : ℂ) * Complex.I))
        = w ^ 2 - 2 * (c : ℂ) * w + ((c : ℂ) ^ 2 + (s : ℂ) ^ 2) := by
          have hI : Complex.I ^ 2 = -1 := Complex.I_sq
          linear_combination -(s : ℂ) ^ 2 * hI
      _ = w ^ 2 - 2 * (c : ℂ) * w + 1 := by rw [hs_cast]
      _ = 0 := hpoly
  have hw_norm_lt : ‖w‖ < 1 := by
    unfold w
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL]
    have hrL_mul : L * r ≤ 1 := by
      have h := (le_div_iff₀ hL).mp hrL
      linarith
    nlinarith
  have hw_sq_lt : Complex.normSq w < 1 := by
    rw [← Complex.sq_norm]
    nlinarith [norm_nonneg w]
  rcases mul_eq_zero.mp hw_quad with hw1 | hw2
  · have hweq : w = (c : ℂ) + (s : ℂ) * Complex.I := sub_eq_zero.mp hw1
    have hns : Complex.normSq w = 1 := by
      rw [hweq, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
        Complex.mul_im, zero_add]
      nlinarith [hs_sq]
    linarith
  · have hweq : w = (c : ℂ) - (s : ℂ) * Complex.I := sub_eq_zero.mp hw2
    have hns : Complex.normSq w = 1 := by
      rw [hweq, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, Complex.sub_im, Complex.mul_im,
        zero_sub]
      nlinarith [hs_sq]
    linarith

/-- Grönwall area bound `(L^2)^2 * r^2 ≤ (r^2)⁻¹` for `J(m, L)` on `0 < r ≤ 1 / L`, with equality
at `r = 1 / L`. -/
theorem joukowski_gronwall_le_and_eq {L r : ℝ} (hL : 0 < L) (hr : 0 < r) (hrL : r ≤ 1 / L) :
    (L ^ 2) ^ 2 * r ^ 2 ≤ (r ^ 2)⁻¹ ∧ (r = 1 / L → (L ^ 2) ^ 2 * r ^ 2 = (r ^ 2)⁻¹) := by
  constructor
  · have hrL_mul : L * r ≤ 1 := by
      have h := (le_div_iff₀ hL).mp hrL
      linarith
    have hpow : (L * r) ^ 4 ≤ 1 := by
      have h0 : 0 ≤ L * r := by positivity
      have h2 : (L * r) ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg ((L * r) ^ 2)]
    rw [inv_eq_one_div, le_div_iff₀ (sq_pos_of_pos hr)]
    calc ((L ^ 2) ^ 2 * r ^ 2) * r ^ 2 = (L * r) ^ 4 := by ring
      _ ≤ 1 := hpow
  · intro hreq
    subst hreq
    field_simp [hL.ne']

/-- Choosing `m = (u + v) / 2` and `L = (v - u) / 4` matches `[m - 2L, m + 2L] = [u, v]` and yields
the extremal radius `1 / L = 4 / (v - u)`. -/
theorem joukowski_interval_extremal {u v : ℝ} (huv : u < v) :
    Set.Icc ((u + v) / 2 - 2 * ((v - u) / 4)) ((u + v) / 2 + 2 * ((v - u) / 4)) =
      Set.Icc u v ∧
    1 / ((v - u) / 4) = 4 / (v - u) := by
  constructor
  · congr 1 <;> ring
  · have hpos : v - u ≠ 0 := sub_ne_zero.mpr huv.ne'
    field_simp [hpos]

/-- `intSlitMap b0 b1` coincides with the degree-`1` `intLaurentMap`. -/
theorem intSlitMap_eq_intLaurentMap (b0 b1 : ℤ) :
    intSlitMap b0 b1 = intLaurentMap 1 b0 (fun _ ↦ b1) := by
  funext t
  simp [intSlitMap, intLaurentMap]

/-- **Unconditional Algebraic Faber Center Bound for `M ≤ 1` Slit Maps:**
Any `intSlitMap b0 b1` satisfying `(b1 : ℝ)^2 * r^2 ≤ (r^2)⁻¹` (`0 < r`) and omitting `(x : ℂ)` on
`puncturedDisk r` satisfies `|x - (b0 : ℝ)| ≤ 2 / r`. -/
theorem intSlitMap_avoids_imp_abs_sub_le (b0 b1 : ℤ) {r x : ℝ} (hr : 0 < r)
    (hgron : (b1 : ℝ) ^ 2 * r ^ 2 ≤ (r ^ 2)⁻¹)
    (havoid : ∀ t ∈ puncturedDisk r, intSlitMap b0 b1 t ≠ (x : ℂ)) :
    |x - (b0 : ℝ)| ≤ 2 / r := by
  by_contra hgt
  replace hgt := not_le.mp hgt
  set d : ℝ := x - (b0 : ℝ)
  have hb1_le : (b1 : ℝ) * r ^ 2 ≤ 1 := by
    have hsq : ((b1 : ℝ) * r ^ 2) ^ 2 ≤ 1 := by
      have hmul := mul_le_mul_of_nonneg_right hgron (sq_nonneg r)
      calc ((b1 : ℝ) * r ^ 2) ^ 2 = (b1 : ℝ) ^ 2 * r ^ 2 * r ^ 2 := by ring
        _ ≤ (r ^ 2)⁻¹ * r ^ 2 := hmul
        _ = 1 := inv_mul_cancel₀ (sq_pos_of_pos hr).ne'
    nlinarith
  have hd_gt : 2 / r < |d| := hgt
  have hdisc_pos : 0 < d ^ 2 - 4 * (b1 : ℝ) := by
    have hd_sq : (2 / r) ^ 2 < d ^ 2 := by
      have hpos : 0 < 2 / r := by positivity
      nlinarith [sq_abs d]
    have hb1_div : 4 * (b1 : ℝ) ≤ (2 / r) ^ 2 := by
      rw [div_pow]
      exact (le_div_iff₀ (sq_pos_of_pos hr)).mpr (by linarith)
    linarith
  set rad : ℝ := Real.sqrt (d ^ 2 - 4 * (b1 : ℝ))
  have hrad_pos : 0 < rad := Real.sqrt_pos.mpr hdisc_pos
  have hrad_sq : rad ^ 2 = d ^ 2 - 4 * (b1 : ℝ) := Real.sq_sqrt hdisc_pos.le
  set s : ℝ := if 0 ≤ d then rad else -rad
  have hs_sq : s ^ 2 = d ^ 2 - 4 * (b1 : ℝ) := by
    unfold s
    split_ifs <;> simp [hrad_sq]
  have hds_gt : 2 / r < |d + s| := by
    unfold s
    split_ifs with hd0
    · rw [abs_of_nonneg hd0] at hd_gt
      rw [abs_of_pos (by linarith)]
      linarith
    · replace hd0 := not_le.mp hd0
      rw [abs_of_neg hd0] at hd_gt
      rw [abs_of_neg (by linarith)]
      linarith
  have hds_ne : d + s ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hds_gt
    linarith [div_pos ( zero_lt_two' ℝ ) hr]
  set t_re : ℝ := 2 / (d + s)
  have ht_ne : (t_re : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (div_ne_zero two_ne_zero hds_ne)
  have ht_norm : ‖(t_re : ℂ)‖ < r := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    unfold t_re
    rw [abs_div, abs_of_pos zero_lt_two]
    have h2r_pos : 0 < 2 / r := by positivity
    have hlt := div_lt_div_of_pos_left zero_lt_two h2r_pos hds_gt
    have hsimp : 2 / (2 / r) = r := by field_simp [hr.ne']
    rwa [hsimp] at hlt
  have ht_mem : (t_re : ℂ) ∈ puncturedDisk r := ⟨ht_ne, ht_norm⟩
  have hhit_re : t_re⁻¹ + (b0 : ℝ) + (b1 : ℝ) * t_re = x := by
    have hprod : (d + s) * (d - s) = 4 * (b1 : ℝ) := by linear_combination -hs_sq
    have hinv : t_re⁻¹ = (d + s) / 2 := by
      unfold t_re
      rw [inv_div]
    have hmul : (b1 : ℝ) * t_re = (d - s) / 2 := by
      unfold t_re
      have h4 : 4 * (b1 : ℝ) / (2 * (d + s)) = (d - s) / 2 := by
        rw [← hprod]
        field_simp [hds_ne]
      calc (b1 : ℝ) * (2 / (d + s)) = 4 * (b1 : ℝ) / (2 * (d + s)) := by
            field_simp [hds_ne]; ring
        _ = (d - s) / 2 := h4
    rw [hinv, hmul]
    unfold d
    ring
  have hhit : intSlitMap b0 b1 (t_re : ℂ) = (x : ℂ) := by
    unfold intSlitMap
    exact_mod_cast hhit_re
  exact havoid (t_re : ℂ) ht_mem hhit

/-- Every degree-`≤ 1` slit-admissible radius is class-`Σ` integral-admissible. -/
theorem admissibleSlit_imp_admissibleIntegral {E : Set ℝ} {r : ℝ}
    (h : AdmissibleSlitRadius E r) : AdmissibleIntegralRadius E r := by
  rcases h with ⟨hr, b0, b1, hinj, hgron, havoid⟩
  refine ⟨hr, 1, b0, fun _ ↦ b1, ?_, ?_, ?_, ?_⟩
  · rwa [← intSlitMap_eq_intLaurentMap]
  · simpa [gronwallAreaSum] using hgron
  · exact fun x hx ↦ intSlitMap_avoids_imp_abs_sub_le b0 b1 hr hgron (fun t ht ↦ havoid t ht x hx)
  · rwa [← intSlitMap_eq_intLaurentMap]

/-- Every class-`Σ` integral-admissible radius is pure Grönwall-sum admissible. -/
theorem admissibleIntegral_imp_admissibleGronwall {E : Set ℝ} {r : ℝ}
    (h : AdmissibleIntegralRadius E r) : AdmissibleGronwallRadius E r := by
  rcases h with ⟨hr, M, b0, b, hinj, hgron, _, havoid⟩
  exact ⟨hr, M, b0, b, hinj, hgron, havoid⟩

lemma single_term_le_gronwallAreaSum {M j : ℕ} (b : ℕ → ℤ) (r : ℝ)
    (hj : j ∈ Finset.Icc 1 M) :
    (j : ℝ) * (b j : ℝ) ^ 2 * r ^ (2 * j) ≤ gronwallAreaSum M b r := by
  unfold gronwallAreaSum
  refine Finset.single_le_sum
    (f := fun i : ℕ ↦ (i : ℝ) * (b i : ℝ) ^ 2 * r ^ (2 * i)) (fun i _ ↦ ?_) hj
  have hpow : 0 ≤ r ^ (2 * i) := by
    rw [pow_mul]
    exact pow_nonneg (sq_nonneg r) i
  have hi_nonneg : 0 ≤ (i : ℝ) := Nat.cast_nonneg i
  exact mul_nonneg (mul_nonneg hi_nonneg (sq_nonneg _)) hpow

/-- **`r > 1` Grönwall Coefficient Collapse:**
If `1 < r` and `gronwallAreaSum M b r ≤ (r ^ 2)⁻¹`, then `b j = 0` for all `1 ≤ j ≤ M`. -/
theorem gronwall_coeff_eq_zero_of_one_lt {M : ℕ} {b : ℕ → ℤ} {r : ℝ}
    (hr : 1 < r) (hgron : gronwallAreaSum M b r ≤ (r ^ 2)⁻¹) :
    ∀ j ∈ Finset.Icc 1 M, b j = 0 := by
  intro j hj
  by_contra hne
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hbj_sq : (1 : ℝ) ≤ (b j : ℝ) ^ 2 := by
    have habs : (1 : ℤ) ≤ |b j| := Int.one_le_abs hne
    have habs_r : (1 : ℝ) ≤ |(b j : ℝ)| := by exact_mod_cast habs
    nlinarith [sq_abs (b j : ℝ)]
  have hj_r : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
  have hr_pow : 1 < r ^ (2 * j) := one_lt_pow₀ hr (by omega : 2 * j ≠ 0)
  have hterm : 1 < (j : ℝ) * (b j : ℝ) ^ 2 * r ^ (2 * j) := by
    have hprod1 : (1 : ℝ) ≤ (j : ℝ) * (b j : ℝ) ^ 2 := one_le_mul_of_one_le_of_one_le hj_r hbj_sq
    nlinarith
  have hinv_lt : (r ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ hr two_ne_zero)
  have hle := (single_term_le_gronwallAreaSum b r hj).trans hgron
  linarith

/-- The pure polar-shift map `t ↦ t⁻¹ + b₀` avoids `(x : ℂ)` on `puncturedDisk r` (`0 < r`) if and
only if `|x - b₀| ≤ 1 / r`. -/
theorem polarShift_avoids_iff (b0 : ℤ) {r x : ℝ} (hr : 0 < r) :
    (∀ t ∈ puncturedDisk r, t⁻¹ + (b0 : ℂ) ≠ (x : ℂ)) ↔ |x - (b0 : ℝ)| ≤ 1 / r := by
  constructor
  · intro havoid
    by_contra hgt
    replace hgt := not_le.mp hgt
    set d : ℝ := x - (b0 : ℝ)
    have hpos : 0 < 1 / r := by positivity
    have hd_abs_pos : 0 < |d| := lt_trans hpos hgt
    have hd_ne : d ≠ 0 := abs_pos.mp hd_abs_pos
    set t : ℂ := ((1 / d : ℝ) : ℂ)
    have ht0 : t ≠ 0 := Complex.ofReal_ne_zero.mpr (one_div_ne_zero hd_ne)
    have htnorm : ‖t‖ < r := by
      unfold t
      rw [Complex.norm_real, Real.norm_eq_abs, abs_one_div]
      have hlt := one_div_lt_one_div_of_lt hpos hgt
      have hsimp : 1 / (1 / r) = r := one_div_one_div r
      rwa [hsimp] at hlt
    have hhit : t⁻¹ + (b0 : ℂ) = (x : ℂ) := by
      unfold t
      have hre : (1 / d)⁻¹ + (b0 : ℝ) = x := by
        rw [one_div, inv_inv]
        unfold d
        ring
      exact_mod_cast hre
    exact havoid t ⟨ht0, htnorm⟩ hhit
  · rintro hle t ⟨ht0, htnorm⟩ hhit
    have hinv : t⁻¹ = ((x - (b0 : ℝ) : ℝ) : ℂ) := by
      calc t⁻¹ = t⁻¹ + (b0 : ℂ) - (b0 : ℂ) := by ring
        _ = (x : ℂ) - (b0 : ℂ) := by rw [hhit]
        _ = ((x - (b0 : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    have hnorm_inv : ‖t⁻¹‖ = |x - (b0 : ℝ)| := by
      rw [hinv, Complex.norm_real, Real.norm_eq_abs]
    rw [norm_inv] at hnorm_inv
    have ht_pos : 0 < ‖t‖ := norm_pos_iff.mpr ht0
    have hgt : 1 / r < ‖t‖⁻¹ := by
      rw [← inv_eq_one_div]
      exact inv_strictAnti₀ ht_pos htnorm
    linarith

/-- **Full `r > 1` Rigidity Classification:**
For `1 < r`, every integer Laurent map satisfying Grönwall's area inequality collapses to
`t ↦ t⁻¹ + b₀`, avoiding `E ⊆ ℝ` on `puncturedDisk r` iff `∀ x ∈ E, |x - b₀| ≤ 1 / r`. -/
theorem gronwall_rigidity_of_one_lt {M : ℕ} (b0 : ℤ) {b : ℕ → ℤ} {r : ℝ} {E : Set ℝ}
    (hr : 1 < r) (hgron : gronwallAreaSum M b r ≤ (r ^ 2)⁻¹) :
    intLaurentMap M b0 b = (fun t ↦ t⁻¹ + (b0 : ℂ)) ∧
      ((∀ t ∈ puncturedDisk r, ∀ x ∈ E, intLaurentMap M b0 b t ≠ (x : ℂ)) ↔
        ∀ x ∈ E, |x - (b0 : ℝ)| ≤ 1 / r) := by
  have hzero := gronwall_coeff_eq_zero_of_one_lt hr hgron
  have hfun : intLaurentMap M b0 b = fun t ↦ t⁻¹ + (b0 : ℂ) := by
    funext t
    unfold intLaurentMap
    have hsum : (∑ j ∈ Finset.Icc 1 M, (b j : ℂ) * t ^ j) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by simp [hzero j hj]
    rw [hsum, add_zero]
  refine ⟨hfun, ?_⟩
  rw [hfun]
  have hr0 : 0 < r := by linarith
  constructor
  · exact fun h x hx ↦ (polarShift_avoids_iff b0 hr0).mp fun t ht ↦ h t ht x hx
  · exact fun h t ht x hx ↦ (polarShift_avoids_iff b0 hr0).mpr (h x hx) t ht

/-- **`r = 1` Grönwall Coefficient Classification:**
At `r = 1`, `gronwallAreaSum M b 1 ≤ 1` forces `b j = 0` for all `2 ≤ j ≤ M`, `b 1 ∈ {-1, 0, 1}`
whenever `1 ≤ M`, and collapses `intLaurentMap M b0 b` to `intSlitMap b0 b1` for some
`b1 ∈ {-1, 0, 1}`. -/
theorem gronwall_coeff_classification_at_one {M : ℕ} (b0 : ℤ) {b : ℕ → ℤ}
    (hgron : gronwallAreaSum M b 1 ≤ 1) :
    (∀ j ∈ Finset.Icc 2 M, b j = 0) ∧
    (1 ≤ M → b 1 ∈ ({-1, 0, 1} : Set ℤ)) ∧
    ∃ b1 ∈ ({-1, 0, 1} : Set ℤ), intLaurentMap M b0 b = intSlitMap b0 b1 := by
  have hj2 : ∀ j ∈ Finset.Icc 2 M, b j = 0 := by
    intro j hj
    by_contra hne
    have hj_ge2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
    have hj_mem1 : j ∈ Finset.Icc 1 M :=
      Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hj).2⟩
    have hterm := (single_term_le_gronwallAreaSum b 1 hj_mem1).trans hgron
    simp only [one_pow, mul_one] at hterm
    have hbj_sq : (1 : ℝ) ≤ (b j : ℝ) ^ 2 := by
      have habs : (1 : ℤ) ≤ |b j| := Int.one_le_abs hne
      have habs_r : (1 : ℝ) ≤ |(b j : ℝ)| := by exact_mod_cast habs
      nlinarith [sq_abs (b j : ℝ)]
    have hj_r : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj_ge2
    nlinarith
  have hb1 : 1 ≤ M → b 1 ∈ ({-1, 0, 1} : Set ℤ) := by
    intro hM
    have h1 : 1 ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨le_rfl, hM⟩
    have hterm := (single_term_le_gronwallAreaSum b 1 h1).trans hgron
    simp only [Nat.cast_one, one_mul, one_pow, mul_one] at hterm
    have hsq_z : b 1 ^ 2 ≤ 1 := by exact_mod_cast hterm
    have hle1 : b 1 ≤ 1 := by nlinarith
    have hge1 : -1 ≤ b 1 := by nlinarith
    have hcases : b 1 = -1 ∨ b 1 = 0 ∨ b 1 = 1 := by omega
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hcases
  refine ⟨hj2, hb1, ?_⟩
  by_cases hM : 1 ≤ M
  · refine ⟨b 1, hb1 hM, ?_⟩
    funext t
    unfold intLaurentMap intSlitMap
    have hsplit : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have htail : (∑ j ∈ Finset.Icc 2 M, (b j : ℂ) * t ^ j) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by simp [hj2 j hj]
    rw [htail, add_zero, pow_one]
  · refine ⟨0, by simp, ?_⟩
    have hM0 : M = 0 := by omega
    subst hM0
    funext t
    simp [intLaurentMap, intSlitMap]

/-- At `r = 1` and `b₁ = 1`, `intSlitMap b0 1` avoids `(x : ℂ)` on `puncturedDisk 1` if and only if
`x ∈ [b₀ - 2, b₀ + 2]`. -/
theorem intSlitMap_one_avoids_iff (b0 : ℤ) (x : ℝ) :
    (∀ t ∈ puncturedDisk 1, intSlitMap b0 1 t ≠ (x : ℂ)) ↔
      x ∈ Set.Icc ((b0 : ℝ) - 2) ((b0 : ℝ) + 2) := by
  constructor
  · intro havoid
    have habs : |x - (b0 : ℝ)| ≤ 2 / 1 :=
      intSlitMap_avoids_imp_abs_sub_le b0 1 zero_lt_one (by norm_num) havoid
    rcases abs_sub_le_iff.mp (by simpa using habs) with ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · intro hx t ht
    have heq_map : intSlitMap b0 1 t = joukowskiMap (b0 : ℝ) 1 t := by
      simp [intSlitMap, joukowskiMap]
    rw [heq_map]
    exact joukowskiMap_avoids_slit (b0 : ℝ) zero_lt_one zero_lt_one (by norm_num) t ht x
      (by simpa using hx)

/-- At `r = 1` and `b₁ = -1`, `intSlitMap b0 (-1)` (`t ↦ t⁻¹ + b₀ - t`) hits **every** real value
`x ≠ b₀` inside `puncturedDisk 1`. -/
theorem intSlitMap_neg_one_hits_ne (b0 : ℤ) {x : ℝ} (hx : x ≠ (b0 : ℝ)) :
    ∃ t ∈ puncturedDisk 1, intSlitMap b0 (-1) t = (x : ℂ) := by
  set d : ℝ := x - (b0 : ℝ)
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr hx
  have hd_sq_pos : 0 < d ^ 2 := sq_pos_of_ne_zero hd_ne
  set rad : ℝ := Real.sqrt (d ^ 2 + 4)
  have hrad_sq : rad ^ 2 = d ^ 2 + 4 := Real.sq_sqrt (by linarith)
  have hrad_gt2 : 2 < rad := by
    have h4 : (2 : ℝ) ^ 2 < rad ^ 2 := by linarith
    have hrad_nonneg : 0 ≤ rad := Real.sqrt_nonneg _
    nlinarith
  set s : ℝ := if 0 ≤ d then rad else -rad
  have hs_sq : s ^ 2 = d ^ 2 + 4 := by
    unfold s
    split_ifs <;> simp [hrad_sq]
  have hds_gt2 : 2 < |d + s| := by
    unfold s
    split_ifs with hd0
    · rw [abs_of_pos (by linarith)]
      linarith
    · replace hd0 := not_le.mp hd0
      rw [abs_of_neg (by linarith)]
      linarith
  have hds_ne : d + s ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hds_gt2
    linarith
  set t_re : ℝ := 2 / (d + s)
  refine ⟨(t_re : ℂ), ⟨?_, ?_⟩, ?_⟩
  · exact Complex.ofReal_ne_zero.mpr (div_ne_zero two_ne_zero hds_ne)
  · rw [Complex.norm_real, Real.norm_eq_abs]
    unfold t_re
    rw [abs_div, abs_of_pos zero_lt_two]
    exact (div_lt_one (by linarith)).mpr hds_gt2
  · have hprod : (d + s) * (d - s) = -4 := by linear_combination -hs_sq
    have hre : t_re⁻¹ + (b0 : ℝ) - t_re = x := by
      have hinv : t_re⁻¹ = (d + s) / 2 := by
        unfold t_re
        rw [inv_div]
      have hneg : -t_re = (d - s) / 2 := by
        unfold t_re
        calc -(2 / (d + s)) = (-4) / (2 * (d + s)) := by field_simp [hds_ne]; ring
          _ = ((d + s) * (d - s)) / (2 * (d + s)) := by rw [hprod]
          _ = (d - s) / 2 := by field_simp [hds_ne]
      calc t_re⁻¹ + (b0 : ℝ) - t_re = t_re⁻¹ + (b0 : ℝ) + (-t_re) := by ring
        _ = (d + s) / 2 + (b0 : ℝ) + (d - s) / 2 := by rw [hinv, hneg]
        _ = x := by unfold d; ring
    unfold intSlitMap
    have hcast : ((t_re⁻¹ + (b0 : ℝ) - t_re : ℝ) : ℂ) = (x : ℂ) := by exact_mod_cast hre
    push_cast at hcast ⊢
    linear_combination hcast

/-- At `r = 1` and `b₁ = -1`, `intSlitMap b0 (-1)` cannot omit any real set `E` containing two
distinct points. -/
theorem intSlitMap_neg_one_not_avoids_two_points (b0 : ℤ) {E : Set ℝ} {u v : ℝ}
    (hu : u ∈ E) (hv : v ∈ E) (huv : u ≠ v) :
    ¬ ∀ t ∈ puncturedDisk 1, ∀ x ∈ E, intSlitMap b0 (-1) t ≠ (x : ℂ) := by
  intro havoid
  by_cases hub : u = (b0 : ℝ)
  · have hvb : v ≠ (b0 : ℝ) := fun h ↦ huv (hub.trans h.symm)
    obtain ⟨t, ht, hhit⟩ := intSlitMap_neg_one_hits_ne b0 hvb
    exact havoid t ht v hv hhit
  · obtain ⟨t, ht, hhit⟩ := intSlitMap_neg_one_hits_ne b0 hub
    exact havoid t ht u hu hhit

/-- On `{r ≥ 1}`, degree-`≤ 1` slit admissibility and arbitrary-degree Grönwall admissibility are
logically equivalent. -/
theorem admissibleSlit_iff_gronwall_of_one_le {E : Set ℝ} {r : ℝ}
    (hr1 : 1 ≤ r) :
    AdmissibleSlitRadius E r ↔ AdmissibleGronwallRadius E r := by
  constructor
  · exact fun h ↦ admissibleIntegral_imp_admissibleGronwall
      (admissibleSlit_imp_admissibleIntegral h)
  · rintro ⟨hr0, M, b0, b, hinj, hgron, havoid⟩
    rcases lt_or_eq_of_le hr1 with hgt | hreq
    · obtain ⟨hfun, _⟩ := gronwall_rigidity_of_one_lt (E := E) b0 hgt hgron
      have hslit : intSlitMap b0 0 = intLaurentMap M b0 b := by
        rw [hfun]
        funext t
        simp [intSlitMap]
      refine ⟨hr0, b0, 0, ?_, by simp only [Int.cast_zero]; norm_num; positivity, ?_⟩
      · rwa [hslit]
      · rwa [hslit]
    · subst hreq
      have hgron1 : gronwallAreaSum M b 1 ≤ 1 := by simpa using hgron
      obtain ⟨_, _, b1, hb1_mem, hfun⟩ := gronwall_coeff_classification_at_one b0 hgron1
      refine ⟨hr0, b0, b1, ?_, ?_, ?_⟩
      · rwa [← hfun]
      · rcases hb1_mem with rfl | rfl | rfl <;> norm_num
      · rwa [← hfun]

/-- On `{r ≥ 1}`, class-`Σ` integral admissibility and pure Grönwall admissibility are logically
equivalent. -/
theorem admissibleIntegral_iff_gronwall_of_one_le {E : Set ℝ} {r : ℝ}
    (hr1 : 1 ≤ r) :
    AdmissibleIntegralRadius E r ↔ AdmissibleGronwallRadius E r := by
  constructor
  · exact admissibleIntegral_imp_admissibleGronwall
  · intro h
    exact admissibleSlit_imp_admissibleIntegral
      ((admissibleSlit_iff_gronwall_of_one_le hr1).mpr h)

/-- Any set `E ⊆ ℝ` containing two distinct points `u ≠ v` has `AdmissibleGronwallRadius E`
unconditionally bounded above by `max 1 (2 / |v - u|)`. -/
theorem admissibleGronwallRadius_bddAbove_of_two_points {E : Set ℝ} {u v : ℝ}
    (hu : u ∈ E) (hv : v ∈ E) (huv : u ≠ v) :
    BddAbove {r : ℝ | AdmissibleGronwallRadius E r} := by
  refine ⟨max 1 (2 / |v - u|), fun r hr ↦ ?_⟩
  by_cases hr1 : r ≤ 1
  · exact hr1.trans (le_max_left _ _)
  · replace hr1 := not_le.mp hr1
    rcases hr with ⟨_, M, b0, b, _, hgron, havoid⟩
    have hbounds := (gronwall_rigidity_of_one_lt b0 hr1 hgron).2.mp havoid
    have hu_le := hbounds u hu
    have hv_le := hbounds v hv
    have hdiff : |v - u| ≤ 2 / r := by
      have htri : |v - u| ≤ |v - (b0 : ℝ)| + |u - (b0 : ℝ)| := by
        calc |v - u| = |(v - (b0 : ℝ)) - (u - (b0 : ℝ))| := by ring_nf
          _ ≤ |v - (b0 : ℝ)| + |u - (b0 : ℝ)| := abs_sub _ _
      calc |v - u| ≤ |v - (b0 : ℝ)| + |u - (b0 : ℝ)| := htri
        _ ≤ 1 / r + 1 / r := add_le_add hv_le hu_le
        _ = 2 / r := by ring
    have hvu_pos : 0 < |v - u| := abs_pos.mpr (sub_ne_zero.mpr huv.symm)
    have hr_pos : 0 < r := by linarith
    have hr_le : r ≤ 2 / |v - u| := by
      rw [le_div_iff₀ hvu_pos]
      have hmul := (le_div_iff₀ hr_pos).mp hdiff
      linarith
    exact hr_le.trans (le_max_right _ _)

/-- **Faber–Koebe Diameter Bound `r ≤ 4 / (v - u)`:**
For any `u, v ∈ E` with `u < v`, every `AdmissibleIntegralRadius E r` obeys `r ≤ 4 / (v - u)`. -/
theorem admissibleIntegralRadius_le_four_div_sub {E : Set ℝ} {u v r : ℝ}
    (hu : u ∈ E) (hv : v ∈ E) (huv : u < v) (h : AdmissibleIntegralRadius E r) :
    r ≤ 4 / (v - u) := by
  rcases h with ⟨hr, _, b0, _, _, _, hcenter, _⟩
  have hu_le := hcenter u hu
  have hv_le := hcenter v hv
  have hsub : v - u ≤ 4 / r := by
    have h1 : v - (b0 : ℝ) ≤ |v - (b0 : ℝ)| := le_abs_self _
    have h2 : (b0 : ℝ) - u ≤ |u - (b0 : ℝ)| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    calc v - u = (v - (b0 : ℝ)) + ((b0 : ℝ) - u) := by ring
      _ ≤ |v - (b0 : ℝ)| + |u - (b0 : ℝ)| := add_le_add h1 h2
      _ ≤ 2 / r + 2 / r := add_le_add hv_le hu_le
      _ = 4 / r := by ring
  rw [le_div_iff₀ (sub_pos.mpr huv)]
  have hmul := (le_div_iff₀ hr).mp hsub
  linarith

/-- Every bounded real set `E ⊆ [u, v]` admits a positive integer Joukowski slit radius. -/
lemma exists_admissibleSlitRadius_of_subset_Icc {E : Set ℝ} (u v : ℝ)
    (hsub : E ⊆ Set.Icc u v) :
    ∃ r : ℝ, AdmissibleSlitRadius E r := by
  set b0 : ℤ := ⌊(u + v) / 2⌋
  set K : ℕ := ⌈|v - u| / 4 + 1⌉₊ + 1
  have hK_pos : 0 < (K : ℝ) := by positivity
  have hK_ge : |v - u| / 4 + 1 ≤ (K : ℝ) := by
    unfold K
    push_cast
    linarith [Nat.le_ceil (|v - u| / 4 + 1)]
  refine ⟨1 / (K : ℝ), by positivity, b0, (K : ℤ) ^ 2, ?_, ?_, ?_⟩
  · have heq : intSlitMap b0 ((K : ℤ) ^ 2) = joukowskiMap (b0 : ℝ) (K : ℝ) := by
      funext t
      simp [intSlitMap, joukowskiMap]
    rw [heq]
    exact joukowskiMap_injOn (b0 : ℝ) hK_pos (by positivity) le_rfl
  · have hcast : (((K : ℤ) ^ 2 : ℤ) : ℝ) = (K : ℝ) ^ 2 := by push_cast; ring
    rw [hcast]
    exact (joukowski_gronwall_le_and_eq hK_pos (by positivity) le_rfl).1
  · intro t ht x hx
    have heq : intSlitMap b0 ((K : ℤ) ^ 2) = joukowskiMap (b0 : ℝ) (K : ℝ) := by
      funext t
      simp [intSlitMap, joukowskiMap]
    rw [heq]
    rcases hsub hx with ⟨hxu, hxv⟩
    have hb0_le : (b0 : ℝ) ≤ (u + v) / 2 := Int.floor_le _
    have hb0_gt : (u + v) / 2 - 1 < (b0 : ℝ) := by
      have h := Int.lt_floor_add_one ((u + v) / 2)
      linarith
    have hvu : v - u ≤ |v - u| := le_abs_self _
    have hx_mem : x ∈ Set.Icc ((b0 : ℝ) - 2 * (K : ℝ)) ((b0 : ℝ) + 2 * (K : ℝ)) :=
      ⟨by linarith, by linarith⟩
    exact joukowskiMap_avoids_slit (b0 : ℝ) hK_pos (by positivity) le_rfl t ht x hx_mem

/-- For any bounded set `E ⊆ [A, B]` containing two distinct points `u ≠ v`,
`slitConformalRadius E ≤ integralConformalRadius E ≤ gronwallConformalRadius E`. -/
theorem slitConformalRadius_le_integralConformalRadius {E : Set ℝ} {A B u v : ℝ}
    (hsub : E ⊆ Set.Icc A B) (hu : u ∈ E) (hv : v ∈ E) (huv : u ≠ v) :
    slitConformalRadius E ≤ integralConformalRadius E ∧
      integralConformalRadius E ≤ gronwallConformalRadius E := by
  have hb_gron := admissibleGronwallRadius_bddAbove_of_two_points hu hv huv
  have hb_int : BddAbove {r : ℝ | AdmissibleIntegralRadius E r} :=
    hb_gron.mono fun _ ↦ admissibleIntegral_imp_admissibleGronwall
  obtain ⟨r₀, hr₀⟩ := exists_admissibleSlitRadius_of_subset_Icc A B hsub
  have hne_slit : ({r : ℝ | AdmissibleSlitRadius E r}).Nonempty := ⟨r₀, hr₀⟩
  have hne_int : ({r : ℝ | AdmissibleIntegralRadius E r}).Nonempty :=
    ⟨r₀, admissibleSlit_imp_admissibleIntegral hr₀⟩
  exact ⟨csSup_le_csSup hb_int hne_slit fun _ ↦ admissibleSlit_imp_admissibleIntegral,
    csSup_le_csSup hb_gron hne_int fun _ ↦ admissibleIntegral_imp_admissibleGronwall⟩

/-! ## Part II: Continued-Fraction Convergent Univalence & Next-Quotient Dichotomy -/

/-- The second Diophantine test point `y = 1 / (c^2 (a / c - α)) - s / c`. -/
def cfSecondPoint (a c s : ℤ) (α : ℝ) : ℝ :=
  1 / ((c : ℝ) ^ 2 * ((a : ℝ) / (c : ℝ) - α)) - (s : ℝ) / (c : ℝ)

/-- The two-point Diophantine real test set `E = {-s / c, 1 / (c^2 (a / c - α)) - s / c}`. -/
def cfPairSet (a c s : ℤ) (α : ℝ) : Set ℝ :=
  {-(s : ℝ) / (c : ℝ), cfSecondPoint a c s α}

/-- A continued-fraction convergent frame `(p_{k-1}, q_{k-1}, p_k, q_k, α_{k+1})` with complete
quotient `1 < α_{k+1}` and determinant `p_{k-1} q_k - p_k q_{k-1} = ±1`. -/
structure ConvergentFrame where
  pPrev : ℤ
  qPrev : ℤ
  pCur : ℤ
  qCur : ℤ
  αNext : ℝ
  hqPrev : 0 < qPrev
  hqLt : qPrev < qCur
  hdet : pPrev * qCur - pCur * qPrev = 1 ∨ pPrev * qCur - pCur * qPrev = -1
  hαNext : 1 < αNext

/-- The real number `α = (α_{k+1} p_k + p_{k-1}) / (α_{k+1} q_k + q_{k-1})` represented by a
convergent frame. -/
def ConvergentFrame.alpha (F : ConvergentFrame) : ℝ :=
  (F.αNext * (F.pCur : ℝ) + (F.pPrev : ℝ)) / (F.αNext * (F.qCur : ℝ) + (F.qPrev : ℝ))

/-- The canonical modular inverse `s ∈ (0, q_k)` of `p_k` modulo `q_k` for a convergent frame. -/
def ConvergentFrame.modInv (F : ConvergentFrame) : ℤ :=
  if F.pPrev * F.qCur - F.pCur * F.qPrev = 1 then F.qCur - F.qPrev else F.qPrev

lemma polarShift_admissibleSlitRadius (b0 : ℤ) {E : Set ℝ} {r : ℝ} (hr : 0 < r)
    (hdist : ∀ x ∈ E, |x - (b0 : ℝ)| ≤ 1 / r) :
    AdmissibleSlitRadius E r := by
  refine ⟨hr, b0, 0, ?_, by simp; positivity, ?_⟩
  · intro t₁ _ t₂ _ heq
    simp only [intSlitMap, Int.cast_zero, zero_mul, add_zero] at heq
    exact inv_inj.mp (add_right_cancel heq)
  · intro t ht x hx
    simpa [intSlitMap] using (polarShift_avoids_iff b0 hr).mpr (hdist x hx) t ht

/-- **Two-Point `ρ ≤ 1` Criterion for `x₀ ∈ (-1, 0)`:**
For any `x₀ ∈ (-1, 0)` and `y ∈ ℝ` with `y ≠ x₀`, all three conformal radii of `{x₀, y}` are `≤ 1`
if and only if `y ∉ (-2, 1)`. -/
theorem twoPoint_conformalRadius_le_one_iff {x₀ y : ℝ}
    (hx₀_gt : -1 < x₀) (hx₀_lt : x₀ < 0) (hyx : y ≠ x₀) :
    (integralConformalRadius ({x₀, y} : Set ℝ) ≤ 1 ↔ y ∉ Set.Ioo (-2 : ℝ) 1) ∧
    (slitConformalRadius ({x₀, y} : Set ℝ) ≤ 1 ↔ y ∉ Set.Ioo (-2 : ℝ) 1) ∧
    (gronwallConformalRadius ({x₀, y} : Set ℝ) ≤ 1 ↔ y ∉ Set.Ioo (-2 : ℝ) 1) := by
  set E : Set ℝ := {x₀, y}
  have hu : x₀ ∈ E := Set.mem_insert _ _
  have hv : y ∈ E := Set.mem_insert_of_mem _ (Set.mem_singleton _)
  have hsub : E ⊆ Set.Icc (min x₀ y) (max x₀ y) := by
    intro z hz
    rcases hz with rfl | rfl
    · exact ⟨min_le_left _ _, le_max_left _ _⟩
    · exact ⟨min_le_right _ _, le_max_right _ _⟩
  obtain ⟨hle1, hle2⟩ := slitConformalRadius_le_integralConformalRadius hsub hu hv hyx.symm
  have hb_gron := admissibleGronwallRadius_bddAbove_of_two_points hu hv hyx.symm
  have hb_slit : BddAbove {r : ℝ | AdmissibleSlitRadius E r} :=
    hb_gron.mono fun _ h ↦ admissibleIntegral_imp_admissibleGronwall
      (admissibleSlit_imp_admissibleIntegral h)
  obtain ⟨r₀, hr₀⟩ := exists_admissibleSlitRadius_of_subset_Icc (min x₀ y) (max x₀ y) hsub
  have hne_gron : ({r : ℝ | AdmissibleGronwallRadius E r}).Nonempty :=
    ⟨r₀, admissibleIntegral_imp_admissibleGronwall
      (admissibleSlit_imp_admissibleIntegral hr₀)⟩
  have hfwd : slitConformalRadius E ≤ 1 → y ∉ Set.Ioo (-2 : ℝ) 1 := by
    rintro hslit ⟨hy_gt, hy_lt⟩
    by_cases hy1 : -1 < y
    · set δ : ℝ := max |x₀| |y|
      have hδ_pos : 0 < δ := lt_of_lt_of_le (abs_pos.mpr hx₀_lt.ne) (le_max_left _ _)
      have hδ_lt1 : δ < 1 :=
        max_lt (abs_lt.mpr ⟨hx₀_gt, by linarith⟩) (abs_lt.mpr ⟨hy1, hy_lt⟩)
      have hadm : AdmissibleSlitRadius E (1 / δ) := by
        refine polarShift_admissibleSlitRadius 0 (by positivity) ?_
        intro z hz
        rw [Int.cast_zero, sub_zero, one_div_one_div]
        rcases hz with rfl | rfl
        · exact le_max_left _ _
        · exact le_max_right _ _
      have h1lt : 1 < 1 / δ := (one_lt_div hδ_pos).mpr hδ_lt1
      have hle_sup : 1 / δ ≤ slitConformalRadius E := le_csSup hb_slit hadm
      linarith
    · replace hy1 := not_lt.mp hy1
      set δ : ℝ := max |x₀ - (-1 : ℝ)| |y - (-1 : ℝ)|
      have hx₀_pos : 0 < x₀ + 1 := by linarith
      have hδ_pos : 0 < δ := by
        refine lt_of_lt_of_le ?_ (le_max_left _ _)
        exact abs_pos.mpr (by linarith)
      have hδ_lt1 : δ < 1 :=
        max_lt (abs_lt.mpr ⟨by linarith, by linarith⟩) (abs_lt.mpr ⟨by linarith, by linarith⟩)
      have hadm : AdmissibleSlitRadius E (1 / δ) := by
        refine polarShift_admissibleSlitRadius (-1) (by positivity) ?_
        intro z hz
        rw [Int.cast_neg, Int.cast_one, one_div_one_div]
        rcases hz with rfl | rfl
        · exact le_max_left _ _
        · exact le_max_right _ _
      have h1lt : 1 < 1 / δ := (one_lt_div hδ_pos).mpr hδ_lt1
      have hle_sup : 1 / δ ≤ slitConformalRadius E := le_csSup hb_slit hadm
      linarith
  have hrev : y ∉ Set.Ioo (-2 : ℝ) 1 → gronwallConformalRadius E ≤ 1 := by
    intro hnot
    refine csSup_le hne_gron fun r hr ↦ ?_
    by_contra hr1
    replace hr1 := not_le.mp hr1
    rcases hr with ⟨_, M, b0, b, _, hgron, havoid⟩
    have hbounds := (gronwall_rigidity_of_one_lt b0 hr1 hgron).2.mp havoid
    have h1r_lt : 1 / r < 1 := (div_lt_one (by linarith)).mpr hr1
    have hx_lt : |x₀ - (b0 : ℝ)| < 1 := (hbounds x₀ hu).trans_lt h1r_lt
    have hy_lt : |y - (b0 : ℝ)| < 1 := (hbounds y hv).trans_lt h1r_lt
    rcases abs_lt.mp hx_lt with ⟨hx1, hx2⟩
    rcases abs_lt.mp hy_lt with ⟨hy1, hy2⟩
    have hb0_gt : (-2 : ℝ) < (b0 : ℝ) := by linarith
    have hb0_lt : (b0 : ℝ) < (1 : ℝ) := by linarith
    have hb0_z_gt : -2 < b0 := by exact_mod_cast hb0_gt
    have hb0_z_lt : b0 < 1 := by exact_mod_cast hb0_lt
    have hb0_cases : b0 = -1 ∨ b0 = 0 := by omega
    rcases hb0_cases with rfl | rfl
    · simp only [Int.cast_neg, Int.cast_one] at hy1 hy2
      exact hnot ⟨by linarith, by linarith⟩
    · simp only [Int.cast_zero, sub_zero] at hy1 hy2
      exact hnot ⟨by linarith, by linarith⟩
  refine ⟨⟨fun h ↦ hfwd (hle1.trans h), fun h ↦ hle2.trans (hrev h)⟩,
    ⟨hfwd, fun h ↦ (hle1.trans hle2).trans (hrev h)⟩,
    ⟨fun h ↦ hfwd ((hle1.trans hle2).trans h), hrev⟩⟩

/-- **Diophantine Pair `ρ(E) ≤ 1` Criterion:**
For `0 < s < c` and `α ≠ a / c`, `integralConformalRadius (cfPairSet a c s α) ≤ 1` holds if and
only if `cfSecondPoint a c s α ∉ (-2, 1)`. -/
theorem cfPair_conformalRadius_le_one_iff (a : ℤ) {c s : ℤ} {α : ℝ}
    (hs_pos : 0 < s) (hs_lt : s < c) (hα : α ≠ (a : ℝ) / (c : ℝ)) :
    integralConformalRadius (cfPairSet a c s α) ≤ 1 ↔
      cfSecondPoint a c s α ∉ Set.Ioo (-2 : ℝ) 1 := by
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (lt_trans hs_pos hs_lt)
  have hs_pos_r : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
  have hs_lt_r : (s : ℝ) < (c : ℝ) := by exact_mod_cast hs_lt
  have hx₀_gt : -1 < -(s : ℝ) / (c : ℝ) := by
    rw [lt_div_iff₀ hc_pos]
    linarith
  have hx₀_lt : -(s : ℝ) / (c : ℝ) < 0 := div_neg_of_neg_of_pos (by linarith) hc_pos
  have hyx : cfSecondPoint a c s α ≠ -(s : ℝ) / (c : ℝ) := by
    unfold cfSecondPoint
    intro heq
    rw [neg_div] at heq
    have h1 : 1 / ((c : ℝ) ^ 2 * ((a : ℝ) / (c : ℝ) - α)) = 0 := by linarith
    have hsub_ne : (a : ℝ) / (c : ℝ) - α ≠ 0 := sub_ne_zero.mpr hα.symm
    exact one_div_ne_zero (mul_ne_zero (sq_pos_of_pos hc_pos).ne' hsub_ne) h1
  exact (twoPoint_conformalRadius_le_one_iff hx₀_gt hx₀_lt hyx).1

/-- For any `ConvergentFrame`, the unique `s ∈ (0, q_k)` with `q_k ∣ p_k s - 1` is `F.modInv`
(`q_k - q_{k-1}` when `det = 1`, `q_{k-1}` when `det = -1`). -/
theorem convergent_modInv_eq (F : ConvergentFrame) :
    0 < F.modInv ∧ F.modInv < F.qCur ∧ F.qCur ∣ F.pCur * F.modInv - 1 ∧
      ∀ s : ℤ, 0 < s → s < F.qCur → F.qCur ∣ F.pCur * s - 1 → s = F.modInv := by
  have h1 : 0 < F.modInv ∧ F.modInv < F.qCur ∧ F.qCur ∣ F.pCur * F.modInv - 1 := by
    unfold ConvergentFrame.modInv
    rcases F.hdet with hdet1 | hdet_neg1
    · simp only [hdet1, ↓reduceIte]
      refine ⟨by linarith [F.hqLt], by linarith [F.hqPrev], F.pCur - F.pPrev, ?_⟩
      linear_combination hdet1
    · have hne1 : F.pPrev * F.qCur - F.pCur * F.qPrev ≠ 1 := by omega
      simp only [hne1, ↓reduceIte]
      refine ⟨F.hqPrev, F.hqLt, F.pPrev, ?_⟩
      linear_combination -hdet_neg1
  refine ⟨h1.1, h1.2.1, h1.2.2, ?_⟩
  intro s hs_pos hs_lt hsdvd
  have hdiff_dvd : F.qCur ∣ F.pCur * (s - F.modInv) := by
    have hsub := dvd_sub hsdvd h1.2.2
    convert hsub using 1
    ring
  have hs_dvd : F.qCur ∣ s - F.modInv := by
    rcases h1.2.2 with ⟨k, hk⟩
    rcases hdiff_dvd with ⟨m, hm⟩
    refine ⟨F.modInv * m - k * (s - F.modInv), ?_⟩
    linear_combination F.modInv * hm - (s - F.modInv) * hk
  rcases hs_dvd with ⟨t, ht⟩
  have hq_pos : 0 < F.qCur := lt_trans F.hqPrev F.hqLt
  have ht0 : t = 0 := by nlinarith [h1.1, h1.2.1]
  rw [ht0, mul_zero] at ht
  linarith

lemma convergent_alpha_ne_rat (F : ConvergentFrame) :
    F.alpha ≠ (F.pCur : ℝ) / (F.qCur : ℝ) ∧
      (F.pCur : ℝ) / (F.qCur : ℝ) - F.alpha =
        -((F.pPrev * F.qCur - F.pCur * F.qPrev : ℤ) : ℝ) /
          ((F.qCur : ℝ) * (F.αNext * (F.qCur : ℝ) + (F.qPrev : ℝ))) := by
  have hq_pos : (0 : ℝ) < (F.qCur : ℝ) := by exact_mod_cast (lt_trans F.hqPrev F.hqLt)
  have hqp_pos : (0 : ℝ) < (F.qPrev : ℝ) := by exact_mod_cast F.hqPrev
  have hα_pos : 0 < F.αNext := by linarith [F.hαNext]
  have hden_pos : 0 < F.αNext * (F.qCur : ℝ) + (F.qPrev : ℝ) := by nlinarith
  have hid : (F.pCur : ℝ) / (F.qCur : ℝ) - F.alpha =
      -((F.pPrev * F.qCur - F.pCur * F.qPrev : ℤ) : ℝ) /
        ((F.qCur : ℝ) * (F.αNext * (F.qCur : ℝ) + (F.qPrev : ℝ))) := by
    unfold ConvergentFrame.alpha
    push_cast
    field_simp [hq_pos.ne', hden_pos.ne']
    ring
  refine ⟨?_, hid⟩
  intro heq
  have hsub0 : (F.pCur : ℝ) / (F.qCur : ℝ) - F.alpha = 0 := sub_eq_zero.mpr heq.symm
  rw [hid] at hsub0
  have hnum0 : ((F.pPrev * F.qCur - F.pCur * F.qPrev : ℤ) : ℝ) = 0 := by
    have h := (div_eq_zero_iff.mp hsub0).resolve_right (mul_ne_zero hq_pos.ne' hden_pos.ne')
    linarith
  have hdet0 : F.pPrev * F.qCur - F.pCur * F.qPrev = 0 := by exact_mod_cast hnum0
  rcases F.hdet with h1 | h2 <;> omega

/-- **Convergent Evaluation & Unconditional `ρ(E) ≤ 1`:**
For any `ConvergentFrame`, `cfSecondPoint F.pCur F.qCur F.modInv F.alpha` equals `-(F.αNext + 1)`
when `det = 1` and `F.αNext` when `det = -1`; in both cases `y ∉ [-2, 1]` and
`integralConformalRadius (cfPairSet F.pCur F.qCur F.modInv F.alpha) ≤ 1`. -/
theorem convergent_cfSecondPoint_eq (F : ConvergentFrame) :
    cfSecondPoint F.pCur F.qCur F.modInv F.alpha =
      (if F.pPrev * F.qCur - F.pCur * F.qPrev = 1 then -(F.αNext + 1) else F.αNext) ∧
    cfSecondPoint F.pCur F.qCur F.modInv F.alpha ∉ Set.Icc (-2 : ℝ) 1 ∧
    integralConformalRadius (cfPairSet F.pCur F.qCur F.modInv F.alpha) ≤ 1 := by
  obtain ⟨hα_ne, hid⟩ := convergent_alpha_ne_rat F
  obtain ⟨hs_pos, hs_lt, _, _⟩ := convergent_modInv_eq F
  have hq_pos : (0 : ℝ) < (F.qCur : ℝ) := by exact_mod_cast (lt_trans F.hqPrev F.hqLt)
  have hqp_pos : (0 : ℝ) < (F.qPrev : ℝ) := by exact_mod_cast F.hqPrev
  have hα_pos : 0 < F.αNext := by linarith [F.hαNext]
  have hden_pos : 0 < F.αNext * (F.qCur : ℝ) + (F.qPrev : ℝ) := by nlinarith
  have hy_eq : cfSecondPoint F.pCur F.qCur F.modInv F.alpha =
      if F.pPrev * F.qCur - F.pCur * F.qPrev = 1 then -(F.αNext + 1) else F.αNext := by
    unfold cfSecondPoint ConvergentFrame.modInv
    rw [hid]
    rcases F.hdet with hdet1 | hdet_neg1
    · simp only [hdet1, ↓reduceIte]
      push_cast
      field_simp [hq_pos.ne', hden_pos.ne']
      ring
    · rw [hdet_neg1]
      norm_num
      field_simp [hq_pos.ne', hden_pos.ne']
      ring
  have hnot_icc : cfSecondPoint F.pCur F.qCur F.modInv F.alpha ∉ Set.Icc (-2 : ℝ) 1 := by
    rw [hy_eq]
    split_ifs <;> rintro ⟨h1, h2⟩ <;> linarith [F.hαNext]
  have hnot_ioo : cfSecondPoint F.pCur F.qCur F.modInv F.alpha ∉ Set.Ioo (-2 : ℝ) 1 :=
    fun h ↦ hnot_icc ⟨h.1.le, h.2.le⟩
  exact ⟨hy_eq, hnot_icc, (cfPair_conformalRadius_le_one_iff F.pCur hs_pos hs_lt hα_ne).mpr
    hnot_ioo⟩

/-- **Converse Convergent Characterization:**
For `0 < s < c` with `c ∣ a * s - 1` and `α ≠ a / c`, `cfSecondPoint a c s α ∉ [-2, 1]` holds if
and only if `(a, c)` arises as `(F.pCur, F.qCur)` for a `ConvergentFrame` representing `α`. -/
theorem exists_convergentFrame_iff_not_mem_Icc (a : ℤ) {c s : ℤ} {α : ℝ}
    (hs_pos : 0 < s) (hs_lt : s < c) (hdvd : c ∣ a * s - 1) (hα : α ≠ (a : ℝ) / (c : ℝ)) :
    cfSecondPoint a c s α ∉ Set.Icc (-2 : ℝ) 1 ↔
      ∃ F : ConvergentFrame, F.pCur = a ∧ F.qCur = c ∧ F.alpha = α := by
  constructor
  · intro hnot
    rcases hdvd with ⟨k, hk⟩
    have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (lt_trans hs_pos hs_lt)
    have hsub_ne : (a : ℝ) / (c : ℝ) - α ≠ 0 := sub_ne_zero.mpr hα.symm
    have hac_ne : (a : ℝ) - (c : ℝ) * α ≠ 0 := by
      intro h0
      apply hsub_ne
      field_simp [hc_pos.ne']
      linarith
    set y : ℝ := cfSecondPoint a c s α
    have hy_cases : y < -2 ∨ 1 < y := by
      by_contra h
      rw [not_or, not_lt, not_lt] at h
      exact hnot ⟨h.1, h.2⟩
    have hk_cast : (a : ℝ) * (s : ℝ) - 1 = (c : ℝ) * (k : ℝ) := by exact_mod_cast hk
    have hy_plus : y + (s : ℝ) / (c : ℝ) = 1 / ((c : ℝ) ^ 2 * ((a : ℝ) / (c : ℝ) - α)) := by
      unfold y cfSecondPoint
      ring
    rcases hy_cases with hy_lt | hy_gt
    · refine ⟨⟨a - k, c - s, a, c, -y - 1, by omega, by omega, Or.inl ?_, by linarith⟩,
        rfl, rfl, ?_⟩
      · linear_combination hk
      · unfold ConvergentFrame.alpha
        dsimp only []
        have hden : (-y - 1) * (c : ℝ) + ((c - s : ℤ) : ℝ) =
            -1 / ((c : ℝ) * ((a : ℝ) / (c : ℝ) - α)) := by
          push_cast
          calc (-y - 1) * (c : ℝ) + ((c : ℝ) - (s : ℝ))
              = -(c : ℝ) * (y + (s : ℝ) / (c : ℝ)) := by field_simp [hc_pos.ne']; ring
            _ = -1 / ((c : ℝ) * ((a : ℝ) / (c : ℝ) - α)) := by
              rw [hy_plus]
              field_simp [hc_pos.ne', hsub_ne]
        have hnum : (-y - 1) * (a : ℝ) + ((a - k : ℤ) : ℝ) =
            -(a : ℝ) * (y + (s : ℝ) / (c : ℝ)) + 1 / (c : ℝ) := by
          push_cast
          have h1 : (k : ℝ) = ((a : ℝ) * (s : ℝ) - 1) / (c : ℝ) := by
            field_simp [hc_pos.ne']
            linarith
          rw [h1]
          field_simp [hc_pos.ne']
          ring
        rw [hnum, hy_plus, hden]
        field_simp [hc_pos.ne', hsub_ne, hac_ne]
        ring
    · refine ⟨⟨k, s, a, c, y, hs_pos, hs_lt, Or.inr ?_, hy_gt⟩, rfl, rfl, ?_⟩
      · linear_combination -hk
      · unfold ConvergentFrame.alpha
        dsimp only []
        have hden : y * (c : ℝ) + (s : ℝ) = 1 / ((c : ℝ) * ((a : ℝ) / (c : ℝ) - α)) := by
          calc y * (c : ℝ) + (s : ℝ) = (c : ℝ) * (y + (s : ℝ) / (c : ℝ)) := by
                field_simp [hc_pos.ne']
            _ = 1 / ((c : ℝ) * ((a : ℝ) / (c : ℝ) - α)) := by
              rw [hy_plus]
              field_simp [hc_pos.ne', hsub_ne]
        have hnum : y * (a : ℝ) + (k : ℝ) =
            (a : ℝ) * (y + (s : ℝ) / (c : ℝ)) - 1 / (c : ℝ) := by
          have h1 : (k : ℝ) = ((a : ℝ) * (s : ℝ) - 1) / (c : ℝ) := by
            field_simp [hc_pos.ne']
            linarith
          rw [h1]
          field_simp [hc_pos.ne']
          ring
        rw [hnum, hy_plus, hden]
        field_simp [hc_pos.ne', hsub_ne, hac_ne]
        ring
  · rintro ⟨F, rfl, rfl, rfl⟩
    have hs_eq : s = F.modInv := (convergent_modInv_eq F).2.2.2 s hs_pos hs_lt hdvd
    rw [hs_eq]
    exact (convergent_cfSecondPoint_eq F).2.1

lemma convergent_admissibleSlit_one_of_lt_three (F : ConvergentFrame) (h3 : F.αNext < 3) :
    AdmissibleSlitRadius (cfPairSet F.pCur F.qCur F.modInv F.alpha) 1 := by
  obtain ⟨hs_pos, hs_lt, _, _⟩ := convergent_modInv_eq F
  obtain ⟨hy_eq, _, _⟩ := convergent_cfSecondPoint_eq F
  have hq_pos : (0 : ℝ) < (F.qCur : ℝ) := by exact_mod_cast (lt_trans F.hqPrev F.hqLt)
  have hs_pos_r : (0 : ℝ) < (F.modInv : ℝ) := by exact_mod_cast hs_pos
  have hs_lt_r : (F.modInv : ℝ) < (F.qCur : ℝ) := by exact_mod_cast hs_lt
  have hx₀_gt : -1 < -(F.modInv : ℝ) / (F.qCur : ℝ) := by
    rw [lt_div_iff₀ hq_pos]; linarith
  have hx₀_lt : -(F.modInv : ℝ) / (F.qCur : ℝ) < 0 :=
    div_neg_of_neg_of_pos (by linarith) hq_pos
  by_cases hdet1 : F.pPrev * F.qCur - F.pCur * F.qPrev = 1
  · refine ⟨zero_lt_one, -2, 1, ?_, by norm_num, ?_⟩
    · have heq : intSlitMap (-2) 1 = joukowskiMap (-2 : ℝ) 1 := by
        funext t; simp [intSlitMap, joukowskiMap]
      rw [heq]
      exact joukowskiMap_injOn (-2 : ℝ) zero_lt_one zero_lt_one (by norm_num)
    · intro t ht x hx
      refine (intSlitMap_one_avoids_iff (-2) x).mpr ?_ t ht
      simp only [Int.cast_neg, Int.cast_ofNat]
      rcases hx with rfl | rfl
      · exact ⟨by linarith, by linarith⟩
      · rw [hy_eq]
        simp only [hdet1, ↓reduceIte]
        exact ⟨by linarith, by linarith [F.hαNext]⟩
  · refine ⟨zero_lt_one, 1, 1, ?_, by norm_num, ?_⟩
    · have heq : intSlitMap 1 1 = joukowskiMap (1 : ℝ) 1 := by
        funext t; simp [intSlitMap, joukowskiMap]
      rw [heq]
      exact joukowskiMap_injOn (1 : ℝ) zero_lt_one zero_lt_one (by norm_num)
    · intro t ht x hx
      refine (intSlitMap_one_avoids_iff 1 x).mpr ?_ t ht
      simp only [Int.cast_one]
      rcases hx with rfl | rfl
      · exact ⟨by linarith, by linarith⟩
      · rw [hy_eq]
        simp only [hdet1, ↓reduceIte]
        exact ⟨by linarith [F.hαNext], by linarith⟩

lemma convergent_conformalRadius_lt_one_of_three_lt (F : ConvergentFrame)
    (h3 : 3 < F.αNext) :
    integralConformalRadius (cfPairSet F.pCur F.qCur F.modInv F.alpha) < 1 := by
  set E : Set ℝ := cfPairSet F.pCur F.qCur F.modInv F.alpha
  set x₀ : ℝ := -(F.modInv : ℝ) / (F.qCur : ℝ)
  set y : ℝ := cfSecondPoint F.pCur F.qCur F.modInv F.alpha
  obtain ⟨hs_pos, hs_lt, _, _⟩ := convergent_modInv_eq F
  obtain ⟨hy_eq, _, _⟩ := convergent_cfSecondPoint_eq F
  have hq_pos : (0 : ℝ) < (F.qCur : ℝ) := by exact_mod_cast (lt_trans F.hqPrev F.hqLt)
  have hs_pos_r : (0 : ℝ) < (F.modInv : ℝ) := by exact_mod_cast hs_pos
  have hs_lt_r : (F.modInv : ℝ) < (F.qCur : ℝ) := by exact_mod_cast hs_lt
  have hx₀_gt : -1 < x₀ := by
    unfold x₀; rw [lt_div_iff₀ hq_pos]; linarith
  have hx₀_lt : x₀ < 0 := by
    unfold x₀; exact div_neg_of_neg_of_pos (by linarith) hq_pos
  have hu : x₀ ∈ E := Set.mem_insert _ _
  have hv : y ∈ E := Set.mem_insert_of_mem _ (Set.mem_singleton _)
  have hsub : E ⊆ Set.Icc (min x₀ y) (max x₀ y) := by
    intro z hz
    rcases hz with rfl | rfl
    · exact ⟨min_le_left _ _, le_max_left _ _⟩
    · exact ⟨min_le_right _ _, le_max_right _ _⟩
  obtain ⟨r₀, hr₀⟩ := exists_admissibleSlitRadius_of_subset_Icc (min x₀ y) (max x₀ y) hsub
  have hne : ({r : ℝ | AdmissibleIntegralRadius E r}).Nonempty :=
    ⟨r₀, admissibleSlit_imp_admissibleIntegral hr₀⟩
  by_cases hdet1 : F.pPrev * F.qCur - F.pCur * F.qPrev = 1
  · have hy_lt4 : y < -4 := by
      unfold y
      rw [hy_eq]
      simp only [hdet1, ↓reduceIte]
      linarith
    set U : ℝ := max (2 / (-2 - y)) (2 / (3 + x₀))
    have hU_lt1 : U < 1 := by
      refine max_lt ?_ ?_
      · exact (div_lt_one (by linarith)).mpr (by linarith)
      · exact (div_lt_one (by linarith)).mpr (by linarith)
    refine lt_of_le_of_lt (csSup_le hne fun r hr ↦ ?_) hU_lt1
    rcases hr with ⟨hr0, _, b0, _, _, _, hcenter, _⟩
    by_cases hb0 : -2 ≤ b0
    · have hb0_r : (-2 : ℝ) ≤ (b0 : ℝ) := by exact_mod_cast hb0
      have hy_le := hcenter y hv
      have hdist : -2 - y ≤ |y - (b0 : ℝ)| := by
        have h1 : (b0 : ℝ) - y ≤ |y - (b0 : ℝ)| := by rw [abs_sub_comm]; exact le_abs_self _
        linarith
      have hr_le : r ≤ 2 / (-2 - y) := by
        rw [le_div_iff₀ (by linarith)]
        have hmul := (le_div_iff₀ hr0).mp (hdist.trans hy_le)
        linarith
      exact hr_le.trans (le_max_left _ _)
    · have hb0_le : b0 ≤ -3 := by omega
      have hb0_r : (b0 : ℝ) ≤ (-3 : ℝ) := by exact_mod_cast hb0_le
      have hx_le := hcenter x₀ hu
      have hdist : 3 + x₀ ≤ |x₀ - (b0 : ℝ)| := by
        have h1 : x₀ - (b0 : ℝ) ≤ |x₀ - (b0 : ℝ)| := le_abs_self _
        linarith
      have hr_le : r ≤ 2 / (3 + x₀) := by
        rw [le_div_iff₀ (by linarith)]
        have hmul := (le_div_iff₀ hr0).mp (hdist.trans hx_le)
        linarith
      exact hr_le.trans (le_max_right _ _)
  · have hy_gt3 : 3 < y := by
      unfold y
      rw [hy_eq]
      simp only [hdet1, ↓reduceIte]
      linarith
    set U : ℝ := max (2 / (y - 1)) (2 / (2 - x₀))
    have hU_lt1 : U < 1 := by
      refine max_lt ?_ ?_
      · exact (div_lt_one (by linarith)).mpr (by linarith)
      · exact (div_lt_one (by linarith)).mpr (by linarith)
    refine lt_of_le_of_lt (csSup_le hne fun r hr ↦ ?_) hU_lt1
    rcases hr with ⟨hr0, _, b0, _, _, _, hcenter, _⟩
    by_cases hb0 : b0 ≤ 1
    · have hb0_r : (b0 : ℝ) ≤ 1 := by exact_mod_cast hb0
      have hy_le := hcenter y hv
      have hdist : y - 1 ≤ |y - (b0 : ℝ)| := by
        have h1 : y - (b0 : ℝ) ≤ |y - (b0 : ℝ)| := le_abs_self _
        linarith
      have hr_le : r ≤ 2 / (y - 1) := by
        rw [le_div_iff₀ (by linarith)]
        have hmul := (le_div_iff₀ hr0).mp (hdist.trans hy_le)
        linarith
      exact hr_le.trans (le_max_left _ _)
    · have hb0_ge : 2 ≤ b0 := by omega
      have hb0_r : (2 : ℝ) ≤ (b0 : ℝ) := by exact_mod_cast hb0_ge
      have hx_le := hcenter x₀ hu
      have hdist : 2 - x₀ ≤ |x₀ - (b0 : ℝ)| := by
        have h1 : (b0 : ℝ) - x₀ ≤ |x₀ - (b0 : ℝ)| := by rw [abs_sub_comm]; exact le_abs_self _
        linarith
      have hr_le : r ≤ 2 / (2 - x₀) := by
        rw [le_div_iff₀ (by linarith)]
        have hmul := (le_div_iff₀ hr0).mp (hdist.trans hx_le)
        linarith
      exact hr_le.trans (le_max_right _ _)

/-- **Sharp Next-Partial-Quotient Dichotomy (`A ∈ {1, 2} ↔ ρ(E) = 1`):**
For a `ConvergentFrame` with `F.αNext ≠ 3`, `⌊F.αNext⌋₊ ∈ {1, 2}` holds if and only if
`integralConformalRadius (cfPairSet F.pCur F.qCur F.modInv F.alpha) = 1` (and likewise for
`slitConformalRadius`). -/
theorem convergent_nextQuotient_eq_one_iff (F : ConvergentFrame) (h3 : F.αNext ≠ 3) :
    (⌊F.αNext⌋₊ ∈ ({1, 2} : Set ℕ) ↔
      integralConformalRadius (cfPairSet F.pCur F.qCur F.modInv F.alpha) = 1) ∧
    (⌊F.αNext⌋₊ ∈ ({1, 2} : Set ℕ) ↔
      slitConformalRadius (cfPairSet F.pCur F.qCur F.modInv F.alpha) = 1) := by
  set E : Set ℝ := cfPairSet F.pCur F.qCur F.modInv F.alpha
  obtain ⟨hα_ne, _⟩ := convergent_alpha_ne_rat F
  obtain ⟨hs_pos, hs_lt, _, _⟩ := convergent_modInv_eq F
  have hq_pos : (0 : ℝ) < (F.qCur : ℝ) := by exact_mod_cast (lt_trans F.hqPrev F.hqLt)
  have hu : -(F.modInv : ℝ) / (F.qCur : ℝ) ∈ E := Set.mem_insert _ _
  have hv : cfSecondPoint F.pCur F.qCur F.modInv F.alpha ∈ E :=
    Set.mem_insert_of_mem _ (Set.mem_singleton _)
  have huv : -(F.modInv : ℝ) / (F.qCur : ℝ) ≠ cfSecondPoint F.pCur F.qCur F.modInv F.alpha := by
    unfold cfSecondPoint
    intro heq
    rw [neg_div] at heq
    have h1 : 1 / ((F.qCur : ℝ) ^ 2 * ((F.pCur : ℝ) / (F.qCur : ℝ) - F.alpha)) = 0 := by linarith
    exact one_div_ne_zero (mul_ne_zero (sq_pos_of_pos hq_pos).ne'
      (sub_ne_zero.mpr hα_ne.symm)) h1
  have hsub : E ⊆ Set.Icc (min (-(F.modInv : ℝ) / (F.qCur : ℝ))
      (cfSecondPoint F.pCur F.qCur F.modInv F.alpha))
      (max (-(F.modInv : ℝ) / (F.qCur : ℝ))
      (cfSecondPoint F.pCur F.qCur F.modInv F.alpha)) := by
    intro z hz
    rcases hz with rfl | rfl
    · exact ⟨min_le_left _ _, le_max_left _ _⟩
    · exact ⟨min_le_right _ _, le_max_right _ _⟩
  obtain ⟨hle_slit_int, _⟩ := slitConformalRadius_le_integralConformalRadius hsub hu hv huv
  have hup_int : integralConformalRadius E ≤ 1 := (convergent_cfSecondPoint_eq F).2.2
  have hb_gron := admissibleGronwallRadius_bddAbove_of_two_points hu hv huv
  have hb_slit : BddAbove {r : ℝ | AdmissibleSlitRadius E r} :=
    hb_gron.mono fun _ h ↦ admissibleIntegral_imp_admissibleGronwall
      (admissibleSlit_imp_admissibleIntegral h)
  have hfloor_iff : ⌊F.αNext⌋₊ ∈ ({1, 2} : Set ℕ) ↔ F.αNext < 3 := by
    constructor
    · intro hmem
      have hle2 : ⌊F.αNext⌋₊ ≤ 2 := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
        omega
      have hlt := Nat.lt_floor_add_one F.αNext
      have hcast : (⌊F.αNext⌋₊ : ℝ) ≤ 2 := by exact_mod_cast hle2
      linarith
    · intro hlt3
      have hpos : 0 ≤ F.αNext := by linarith [F.hαNext]
      have hge1 : 1 ≤ ⌊F.αNext⌋₊ := (Nat.one_le_floor_iff F.αNext).mpr F.hαNext.le
      have hlt3_n : ⌊F.αNext⌋₊ < 3 := (Nat.floor_lt hpos).mpr (by norm_num; exact hlt3)
      have hcases : ⌊F.αNext⌋₊ = 1 ∨ ⌊F.αNext⌋₊ = 2 := by omega
      simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hcases
  have heq_of_lt3 : F.αNext < 3 → slitConformalRadius E = 1 ∧ integralConformalRadius E = 1 := by
    intro hlt3
    have hadm1 := convergent_admissibleSlit_one_of_lt_three F hlt3
    have hge1 : 1 ≤ slitConformalRadius E := le_csSup hb_slit hadm1
    exact ⟨by linarith, by linarith⟩
  have hlt_of_ge3 : ¬ F.αNext < 3 → integralConformalRadius E < 1 := by
    intro hnot
    replace hnot := not_lt.mp hnot
    have hgt3 : 3 < F.αNext := lt_of_le_of_ne hnot h3.symm
    exact convergent_conformalRadius_lt_one_of_three_lt F hgt3
  rw [hfloor_iff]
  refine ⟨⟨fun h ↦ (heq_of_lt3 h).2, fun h ↦ ?_⟩, ⟨fun h ↦ (heq_of_lt3 h).1, fun h ↦ ?_⟩⟩
  · by_contra hnot
    have hlt := hlt_of_ge3 hnot
    linarith
  · by_contra hnot
    have hlt := hlt_of_ge3 hnot
    linarith

/-- **Sharp Next-Partial-Quotient Dichotomy (`3 ≤ A ↔ ρ(E) < 1`):**
For a `ConvergentFrame` with `F.αNext ≠ 3`, `3 ≤ ⌊F.αNext⌋₊` holds if and only if
`integralConformalRadius (cfPairSet F.pCur F.qCur F.modInv F.alpha) < 1` (and likewise for
`slitConformalRadius`). -/
theorem convergent_nextQuotient_lt_one_iff (F : ConvergentFrame) (h3 : F.αNext ≠ 3) :
    (3 ≤ ⌊F.αNext⌋₊ ↔
      integralConformalRadius (cfPairSet F.pCur F.qCur F.modInv F.alpha) < 1) ∧
    (3 ≤ ⌊F.αNext⌋₊ ↔
      slitConformalRadius (cfPairSet F.pCur F.qCur F.modInv F.alpha) < 1) := by
  obtain ⟨hiff_int, hiff_slit⟩ := convergent_nextQuotient_eq_one_iff F h3
  set E : Set ℝ := cfPairSet F.pCur F.qCur F.modInv F.alpha
  obtain ⟨hα_ne, _⟩ := convergent_alpha_ne_rat F
  have hq_pos : (0 : ℝ) < (F.qCur : ℝ) := by exact_mod_cast (lt_trans F.hqPrev F.hqLt)
  have hu : -(F.modInv : ℝ) / (F.qCur : ℝ) ∈ E := Set.mem_insert _ _
  have hv : cfSecondPoint F.pCur F.qCur F.modInv F.alpha ∈ E :=
    Set.mem_insert_of_mem _ (Set.mem_singleton _)
  have huv : -(F.modInv : ℝ) / (F.qCur : ℝ) ≠ cfSecondPoint F.pCur F.qCur F.modInv F.alpha := by
    unfold cfSecondPoint
    intro heq
    rw [neg_div] at heq
    have h1 : 1 / ((F.qCur : ℝ) ^ 2 * ((F.pCur : ℝ) / (F.qCur : ℝ) - F.alpha)) = 0 := by linarith
    exact one_div_ne_zero (mul_ne_zero (sq_pos_of_pos hq_pos).ne'
      (sub_ne_zero.mpr hα_ne.symm)) h1
  have hsub : E ⊆ Set.Icc (min (-(F.modInv : ℝ) / (F.qCur : ℝ))
      (cfSecondPoint F.pCur F.qCur F.modInv F.alpha))
      (max (-(F.modInv : ℝ) / (F.qCur : ℝ))
      (cfSecondPoint F.pCur F.qCur F.modInv F.alpha)) := by
    intro z hz
    rcases hz with rfl | rfl
    · exact ⟨min_le_left _ _, le_max_left _ _⟩
    · exact ⟨min_le_right _ _, le_max_right _ _⟩
  obtain ⟨hle_slit_int, _⟩ := slitConformalRadius_le_integralConformalRadius hsub hu hv huv
  have hup_int : integralConformalRadius E ≤ 1 := (convergent_cfSecondPoint_eq F).2.2
  have hup_slit : slitConformalRadius E ≤ 1 := hle_slit_int.trans hup_int
  have hge1 : 1 ≤ ⌊F.αNext⌋₊ := (Nat.one_le_floor_iff F.αNext).mpr F.hαNext.le
  have hnot_mem_iff : 3 ≤ ⌊F.αNext⌋₊ ↔ ⌊F.αNext⌋₊ ∉ ({1, 2} : Set ℕ) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  rw [hnot_mem_iff]
  exact ⟨⟨fun h ↦ lt_of_le_of_ne hup_int (mt hiff_int.mpr h),
      fun h ↦ mt hiff_int.mp h.ne⟩,
    ⟨fun h ↦ lt_of_le_of_ne hup_slit (mt hiff_slit.mpr h),
      fun h ↦ mt hiff_slit.mp h.ne⟩⟩

/-! ## Part III: Diophantine Stabilization `lim_{N → ∞} N · ρ(N · E) = 4 / diam(E)` & Bridges -/

/-- Multiplicative dilation `k · E = {k * x | x ∈ E}` of a real subset. -/
def scaleRealSet (k : ℝ) (E : Set ℝ) : Set ℝ :=
  (fun x ↦ k * x) '' E

/-- Diameter `max(E) - min(E)` of a nonempty finite subset `E : Finset ℝ`. -/
def finsetDiam (E : Finset ℝ) (hE : E.Nonempty) : ℝ :=
  E.max' hE - E.min' hE

/-- The three-point linear-form configuration `{-v_a / a, -v_b / b, -(v_a + v_b) / c}` attached to
an `abc` triple `a + b = c` and tangent vector `(v_a, v_b)`. -/
def abcTripleFinset (a b c : ℕ) (va vb : ℝ) : Finset ℝ :=
  {-va / (a : ℝ), -vb / (b : ℝ), -(va + vb) / (c : ℝ)}

/-- **Quantitative `O(1 / N)` Two-Sided Stabilization Sandwich:**
For every nonempty `E : Finset ℝ` with `E.min' hE < E.max' hE` and every `N ≥ 1`, both
`(N : ℝ) * slitConformalRadius (scaleRealSet N E)` and
`(N : ℝ) * integralConformalRadius (scaleRealSet N E)` lie in
`[4 / diam(E) - 24 / (N · diam(E)^2), 4 / diam(E)]`. -/
theorem stabilization_rate_sandwich (E : Finset ℝ) (hE : E.Nonempty)
    (hdiam : E.min' hE < E.max' hE) {N : ℕ} (hN : 1 ≤ N) :
    4 / finsetDiam E hE - 24 / ((N : ℝ) * (finsetDiam E hE) ^ 2) ≤
        (N : ℝ) * slitConformalRadius (scaleRealSet (N : ℝ) (E : Set ℝ)) ∧
      (N : ℝ) * slitConformalRadius (scaleRealSet (N : ℝ) (E : Set ℝ)) ≤
        (N : ℝ) * integralConformalRadius (scaleRealSet (N : ℝ) (E : Set ℝ)) ∧
      (N : ℝ) * integralConformalRadius (scaleRealSet (N : ℝ) (E : Set ℝ)) ≤
        4 / finsetDiam E hE := by
  set u : ℝ := E.min' hE
  set v : ℝ := E.max' hE
  set D : ℝ := finsetDiam E hE
  have hD_eq : D = v - u := rfl
  have hD_pos : 0 < D := sub_pos.mpr hdiam
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hN)
  set EN : Set ℝ := scaleRealSet (N : ℝ) (E : Set ℝ)
  have huN : (N : ℝ) * u ∈ EN := ⟨u, E.min'_mem hE, rfl⟩
  have hvN : (N : ℝ) * v ∈ EN := ⟨v, E.max'_mem hE, rfl⟩
  have huvN : (N : ℝ) * u < (N : ℝ) * v := mul_lt_mul_of_pos_left hdiam hN_pos
  have hsubN : EN ⊆ Set.Icc ((N : ℝ) * u) ((N : ℝ) * v) := by
    rintro y ⟨x, hxE, rfl⟩
    have hxu : u ≤ x := E.min'_le x hxE
    have hxv : x ≤ v := E.le_max' x hxE
    exact ⟨mul_le_mul_of_nonneg_left hxu hN_pos.le, mul_le_mul_of_nonneg_left hxv hN_pos.le⟩
  obtain ⟨hle_slit_int, _⟩ :=
    slitConformalRadius_le_integralConformalRadius hsubN huN hvN huvN.ne
  -- Explicit integer Joukowski lower witness at K = ⌈N * D / 4 + 1 / 2⌉₊
  set b0 : ℤ := ⌊((N : ℝ) * u + (N : ℝ) * v) / 2⌋
  set K : ℕ := ⌈(N : ℝ) * D / 4 + 1 / 2⌉₊
  have hK_ge : (N : ℝ) * D / 4 + 1 / 2 ≤ (K : ℝ) := Nat.le_ceil _
  have hK_pos : 0 < (K : ℝ) := by nlinarith
  have hK_lt : (K : ℝ) < (N : ℝ) * D / 4 + 3 / 2 := by
    have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ (N : ℝ) * D / 4 + 1 / 2)
    linarith
  have hadmK : AdmissibleSlitRadius EN (1 / (K : ℝ)) := by
    refine ⟨by positivity, b0, (K : ℤ) ^ 2, ?_, ?_, ?_⟩
    · have heq : intSlitMap b0 ((K : ℤ) ^ 2) = joukowskiMap (b0 : ℝ) (K : ℝ) := by
        funext t; simp [intSlitMap, joukowskiMap]
      rw [heq]
      exact joukowskiMap_injOn (b0 : ℝ) hK_pos (by positivity) le_rfl
    · have hcast : (((K : ℤ) ^ 2 : ℤ) : ℝ) = (K : ℝ) ^ 2 := by push_cast; ring
      rw [hcast]
      exact (joukowski_gronwall_le_and_eq hK_pos (by positivity) le_rfl).1
    · intro t ht y hy
      have heq : intSlitMap b0 ((K : ℤ) ^ 2) = joukowskiMap (b0 : ℝ) (K : ℝ) := by
        funext t; simp [intSlitMap, joukowskiMap]
      rw [heq]
      rcases hsubN hy with ⟨hyu, hyv⟩
      have hb0_le : (b0 : ℝ) ≤ ((N : ℝ) * u + (N : ℝ) * v) / 2 := Int.floor_le _
      have hb0_gt : ((N : ℝ) * u + (N : ℝ) * v) / 2 - 1 < (b0 : ℝ) := by
        have h := Int.lt_floor_add_one (((N : ℝ) * u + (N : ℝ) * v) / 2)
        linarith
      have hy_mem : y ∈ Set.Icc ((b0 : ℝ) - 2 * (K : ℝ)) ((b0 : ℝ) + 2 * (K : ℝ)) :=
        ⟨by nlinarith [hD_eq], by nlinarith [hD_eq]⟩
      exact joukowskiMap_avoids_slit (b0 : ℝ) hK_pos (by positivity) le_rfl t ht y hy_mem
  have hb_int : BddAbove {r : ℝ | AdmissibleIntegralRadius EN r} :=
    ⟨4 / ((N : ℝ) * v - (N : ℝ) * u),
      fun _ hr ↦ admissibleIntegralRadius_le_four_div_sub huN hvN huvN hr⟩
  have hb_slit : BddAbove {r : ℝ | AdmissibleSlitRadius EN r} :=
    hb_int.mono fun _ ↦ admissibleSlit_imp_admissibleIntegral
  have hne_int : ({r : ℝ | AdmissibleIntegralRadius EN r}).Nonempty :=
    ⟨1 / (K : ℝ), admissibleSlit_imp_admissibleIntegral hadmK⟩
  have hsup_up : integralConformalRadius EN ≤ 4 / ((N : ℝ) * D) := by
    have h := csSup_le hne_int fun _ hr ↦
      admissibleIntegralRadius_le_four_div_sub huN hvN huvN hr
    have hdiff : (N : ℝ) * v - (N : ℝ) * u = (N : ℝ) * D := by rw [hD_eq]; ring
    rwa [hdiff] at h
  have hsup_low : 1 / (K : ℝ) ≤ slitConformalRadius EN := le_csSup hb_slit hadmK
  refine ⟨?_, mul_le_mul_of_nonneg_left hle_slit_int hN_pos.le, ?_⟩
  · have hNK : (N : ℝ) / ((N : ℝ) * D / 4 + 3 / 2) ≤ (N : ℝ) * (1 / (K : ℝ)) := by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_left hN_pos.le hK_pos hK_lt.le
    have hrat : 4 / D - 24 / ((N : ℝ) * D ^ 2) ≤ (N : ℝ) / ((N : ℝ) * D / 4 + 3 / 2) := by
      have hden1 : 0 < (N : ℝ) * D ^ 2 := by positivity
      have hden2 : 0 < (N : ℝ) * D / 4 + 3 / 2 := by positivity
      have hdiff_eq : 4 / D - (N : ℝ) / ((N : ℝ) * D / 4 + 3 / 2) =
          6 / (D * ((N : ℝ) * D / 4 + 3 / 2)) := by
        field_simp [hD_pos.ne', hden2.ne']
        ring
      have hbound : 6 / (D * ((N : ℝ) * D / 4 + 3 / 2)) ≤ 24 / ((N : ℝ) * D ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) hden1]
        nlinarith
      linarith
    exact hrat.trans (hNK.trans (mul_le_mul_of_nonneg_left hsup_low hN_pos.le))
  · calc (N : ℝ) * integralConformalRadius EN
        ≤ (N : ℝ) * (4 / ((N : ℝ) * D)) := mul_le_mul_of_nonneg_left hsup_up hN_pos.le
      _ = 4 / D := by field_simp [hN_pos.ne', hD_pos.ne']

/-- **Slit Conformal-Radius Stabilization (`lim_{N → ∞} N · ρ₁(N · E) = 4 / diam(E)`):**
For any nonempty `E : Finset ℝ` with `E.min' hE < E.max' hE`, `(N : ℝ) * ρ₁(N · E)` converges to
`4 / finsetDiam E hE`. -/
theorem tendsto_scaled_slitConformalRadius (E : Finset ℝ) (hE : E.Nonempty)
    (hdiam : E.min' hE < E.max' hE) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) * slitConformalRadius (scaleRealSet (N : ℝ) (E : Set ℝ)))
      atTop (nhds (4 / finsetDiam E hE)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set D : ℝ := finsetDiam E hE
  have hD_pos : 0 < D := sub_pos.mpr hdiam
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (24 / (ε * D ^ 2))
  refine ⟨max 1 N₀, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := (le_max_left 1 N₀).trans hN
  have hNN₀ : N₀ ≤ N := (le_max_right 1 N₀).trans hN
  obtain ⟨hlow, _, hup_int⟩ := stabilization_rate_sandwich E hE hdiam hN1
  obtain ⟨_, hmid, _⟩ := stabilization_rate_sandwich E hE hdiam hN1
  have hup : (N : ℝ) * slitConformalRadius (scaleRealSet (N : ℝ) (E : Set ℝ)) ≤ 4 / D :=
    hmid.trans hup_int
  have hN_gt : 24 / (ε * D ^ 2) < (N : ℝ) :=
    lt_of_lt_of_le hN₀ (by exact_mod_cast hNN₀)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hN1)
  have herr_lt : 24 / ((N : ℝ) * D ^ 2) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    have h := (div_lt_iff₀ (by positivity : 0 < ε * D ^ 2)).mp hN_gt
    linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- **Integral Conformal-Radius Stabilization (`lim_{N → ∞} N · ρ(N · E) = 4 / diam(E)`):**
For any nonempty `E : Finset ℝ` with `E.min' hE < E.max' hE`, `(N : ℝ) * ρ(N · E)` converges to
`4 / finsetDiam E hE`. -/
theorem tendsto_scaled_integralConformalRadius (E : Finset ℝ) (hE : E.Nonempty)
    (hdiam : E.min' hE < E.max' hE) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) * integralConformalRadius (scaleRealSet (N : ℝ) (E : Set ℝ)))
      atTop (nhds (4 / finsetDiam E hE)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set D : ℝ := finsetDiam E hE
  have hD_pos : 0 < D := sub_pos.mpr hdiam
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (24 / (ε * D ^ 2))
  refine ⟨max 1 N₀, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := (le_max_left 1 N₀).trans hN
  have hNN₀ : N₀ ≤ N := (le_max_right 1 N₀).trans hN
  obtain ⟨hlow_slit, hmid, hup⟩ := stabilization_rate_sandwich E hE hdiam hN1
  have hlow : 4 / D - 24 / ((N : ℝ) * D ^ 2) ≤
      (N : ℝ) * integralConformalRadius (scaleRealSet (N : ℝ) (E : Set ℝ)) :=
    hlow_slit.trans hmid
  have hN_gt : 24 / (ε * D ^ 2) < (N : ℝ) :=
    lt_of_lt_of_le hN₀ (by exact_mod_cast hNN₀)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hN1)
  have herr_lt : 24 / ((N : ℝ) * D ^ 2) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    have h := (div_lt_iff₀ (by positivity : 0 < ε * D ^ 2)).mp hN_gt
    linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- The finite two-point Roth test set `{-s / c, cfSecondPoint a c s α}`. -/
def rothPairFinset (a c s : ℤ) (α : ℝ) : Finset ℝ :=
  {-(s : ℝ) / (c : ℝ), cfSecondPoint a c s α}

lemma rothPairFinset_nonempty (a c s : ℤ) (α : ℝ) :
    (rothPairFinset a c s α).Nonempty :=
  Finset.insert_nonempty _ _

lemma abcTripleFinset_nonempty (a b c : ℕ) (va vb : ℝ) :
    (abcTripleFinset a b c va vb).Nonempty :=
  Finset.insert_nonempty _ _

/-- **Roth Pair Stabilized Capacity Identity (`4 c^2 |α - a / c|`):**
For `c ≠ 0` and `α ≠ a / c`, `rothPairFinset a c s α` has stabilized conformal capacity
`4 / diam(E_Roth) = 4 * c^2 * |α - a / c|`. -/
theorem rothPair_stabilizedCapacity_eq (a c s : ℤ) {α : ℝ}
    (hc : c ≠ 0) (hα : α ≠ (a : ℝ) / (c : ℝ)) :
    4 / finsetDiam (rothPairFinset a c s α) (rothPairFinset_nonempty a c s α) =
        4 * (c : ℝ) ^ 2 * |α - (a : ℝ) / (c : ℝ)| ∧
      Tendsto (fun N : ℕ ↦ (N : ℝ) * integralConformalRadius
        (scaleRealSet (N : ℝ) ((rothPairFinset a c s α) : Set ℝ)))
        atTop (nhds (4 * (c : ℝ) ^ 2 * |α - (a : ℝ) / (c : ℝ)|)) := by
  set x₀ : ℝ := -(s : ℝ) / (c : ℝ)
  set y : ℝ := cfSecondPoint a c s α
  set E : Finset ℝ := rothPairFinset a c s α
  have hE : E.Nonempty := rothPairFinset_nonempty a c s α
  have hc_r : (c : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc
  have hsub_ne : (a : ℝ) / (c : ℝ) - α ≠ 0 := sub_ne_zero.mpr hα.symm
  have hy_sub_x₀ : y - x₀ = 1 / ((c : ℝ) ^ 2 * ((a : ℝ) / (c : ℝ) - α)) := by
    unfold y x₀ cfSecondPoint
    ring
  have hyx : y ≠ x₀ := by
    intro heq
    have h0 : y - x₀ = 0 := sub_eq_zero.mpr heq
    rw [hy_sub_x₀] at h0
    exact one_div_ne_zero (mul_ne_zero (pow_ne_zero 2 hc_r) hsub_ne) h0
  have hdiam_eq : finsetDiam E hE = |y - x₀| := by
    unfold finsetDiam
    have hmax : E.max' hE = max x₀ y := by
      apply le_antisymm
      · refine E.max'_le hE (max x₀ y) fun z hz ↦ ?_
        simp only [E, rothPairFinset, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact le_max_left _ _
        · exact le_max_right _ _
      · exact max_le (E.le_max' x₀ (by simp [E, rothPairFinset, x₀]))
          (E.le_max' y (by simp [E, rothPairFinset, y]))
    have hmin : E.min' hE = min x₀ y := by
      apply le_antisymm
      · exact le_min (E.min'_le x₀ (by simp [E, rothPairFinset, x₀]))
          (E.min'_le y (by simp [E, rothPairFinset, y]))
      · refine E.le_min' hE (min x₀ y) fun z hz ↦ ?_
        simp only [E, rothPairFinset, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact min_le_left _ _
        · exact min_le_right _ _
    rw [hmax, hmin]
    rcases le_total x₀ y with hle | hle
    · rw [max_eq_right hle, min_eq_left hle, abs_of_nonneg (sub_nonneg.mpr hle)]
    · rw [max_eq_left hle, min_eq_right hle, abs_of_nonpos (sub_nonpos.mpr hle)]
      ring
  have hdiam_pos : E.min' hE < E.max' hE := by
    have hpos : 0 < finsetDiam E hE := by
      rw [hdiam_eq]
      exact abs_pos.mpr (sub_ne_zero.mpr hyx)
    unfold finsetDiam at hpos
    linarith
  have hcap : 4 / finsetDiam E hE = 4 * (c : ℝ) ^ 2 * |α - (a : ℝ) / (c : ℝ)| := by
    rw [hdiam_eq, hy_sub_x₀, abs_one_div, abs_mul, abs_sq, abs_sub_comm]
    have habs_pos : |α - (a : ℝ) / (c : ℝ)| ≠ 0 :=
      abs_ne_zero.mpr (sub_ne_zero.mpr hα)
    field_simp [hc_r, habs_pos]
  refine ⟨hcap, ?_⟩
  rw [← hcap]
  exact tendsto_scaled_integralConformalRadius E hE hdiam_pos

/-- **`abc` Linear-Form Convexity & Exact Wronskian Diameter:**
For `0 < a`, `0 < b`, `a + b = c`, and `W = a v_b - b v_a ≠ 0`, the third point `-(v_a + v_b) / c`
is a convex combination of `-v_a / a` and `-v_b / b`, and `abcTripleFinset a b c va vb` has exact
diameter `|a v_b - b v_a| / (a b)`. -/
theorem abcTriple_convex_and_diam_eq {a b c : ℕ} {va vb : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hs : a + b = c) (hW : (a : ℝ) * vb - (b : ℝ) * va ≠ 0) :
    -(va + vb) / (c : ℝ) =
        ((a : ℝ) / (c : ℝ)) * (-va / (a : ℝ)) + ((b : ℝ) / (c : ℝ)) * (-vb / (b : ℝ)) ∧
      finsetDiam (abcTripleFinset a b c va vb) (abcTripleFinset_nonempty a b c va vb) =
        |(a : ℝ) * vb - (b : ℝ) * va| / ((a : ℝ) * (b : ℝ)) ∧
      (abcTripleFinset a b c va vb).min' (abcTripleFinset_nonempty a b c va vb) <
        (abcTripleFinset a b c va vb).max' (abcTripleFinset_nonempty a b c va vb) := by
  have hc : 0 < c := by omega
  have ha_r : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hb_r : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hc_r : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hs_r : (a : ℝ) + (b : ℝ) = (c : ℝ) := by exact_mod_cast hs
  set pa : ℝ := -va / (a : ℝ)
  set pb : ℝ := -vb / (b : ℝ)
  set pc : ℝ := -(va + vb) / (c : ℝ)
  have hconv : pc = ((a : ℝ) / (c : ℝ)) * pa + ((b : ℝ) / (c : ℝ)) * pb := by
    unfold pa pb pc
    field_simp [ha_r.ne', hb_r.ne', hc_r.ne']
    ring
  have hweights_sum : (a : ℝ) / (c : ℝ) + (b : ℝ) / (c : ℝ) = 1 := by
    rw [← add_div, hs_r, div_self hc_r.ne']
  have hpc_ge : min pa pb ≤ pc := by
    rw [hconv]
    calc min pa pb = ((a : ℝ) / (c : ℝ) + (b : ℝ) / (c : ℝ)) * min pa pb := by
          rw [hweights_sum, one_mul]
      _ = ((a : ℝ) / (c : ℝ)) * min pa pb + ((b : ℝ) / (c : ℝ)) * min pa pb := by ring
      _ ≤ ((a : ℝ) / (c : ℝ)) * pa + ((b : ℝ) / (c : ℝ)) * pb :=
        add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))
          (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
  have hpc_le : pc ≤ max pa pb := by
    rw [hconv]
    calc ((a : ℝ) / (c : ℝ)) * pa + ((b : ℝ) / (c : ℝ)) * pb
        ≤ ((a : ℝ) / (c : ℝ)) * max pa pb + ((b : ℝ) / (c : ℝ)) * max pa pb :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
            (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
      _ = ((a : ℝ) / (c : ℝ) + (b : ℝ) / (c : ℝ)) * max pa pb := by ring
      _ = max pa pb := by rw [hweights_sum, one_mul]
  set E : Finset ℝ := abcTripleFinset a b c va vb
  have hE : E.Nonempty := abcTripleFinset_nonempty a b c va vb
  have hmax : E.max' hE = max pa pb := by
    apply le_antisymm
    · refine E.max'_le hE (max pa pb) fun z hz ↦ ?_
      simp only [E, abcTripleFinset, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
      · exact hpc_le
    · exact max_le (E.le_max' pa (by simp [E, abcTripleFinset, pa]))
        (E.le_max' pb (by simp [E, abcTripleFinset, pb]))
  have hmin : E.min' hE = min pa pb := by
    apply le_antisymm
    · exact le_min (E.min'_le pa (by simp [E, abcTripleFinset, pa]))
        (E.min'_le pb (by simp [E, abcTripleFinset, pb]))
    · refine E.le_min' hE (min pa pb) fun z hz ↦ ?_
      simp only [E, abcTripleFinset, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact min_le_left _ _
      · exact min_le_right _ _
      · exact hpc_ge
  have hdiff_ab : pa - pb = ((a : ℝ) * vb - (b : ℝ) * va) / ((a : ℝ) * (b : ℝ)) := by
    unfold pa pb
    field_simp [ha_r.ne', hb_r.ne']
    ring
  have hdiam_eq : finsetDiam E hE = |(a : ℝ) * vb - (b : ℝ) * va| / ((a : ℝ) * (b : ℝ)) := by
    unfold finsetDiam
    rw [hmax, hmin]
    have hmax_min : max pa pb - min pa pb = |pa - pb| := by
      rcases le_total pa pb with hle | hle
      · rw [max_eq_right hle, min_eq_left hle, abs_of_nonpos (sub_nonpos.mpr hle)]
        ring
      · rw [max_eq_left hle, min_eq_right hle, abs_of_nonneg (sub_nonneg.mpr hle)]
    rw [hmax_min, hdiff_ab, abs_div, abs_of_pos (mul_pos ha_r hb_r)]
  have hdiam_pos : E.min' hE < E.max' hE := by
    have hpos : 0 < finsetDiam E hE := by
      rw [hdiam_eq]
      exact div_pos (abs_pos.mpr hW) (mul_pos ha_r hb_r)
    unfold finsetDiam at hpos
    linarith
  exact ⟨hconv, hdiam_eq, hdiam_pos⟩

/-- **Minimal-Wronskian `abc` Stabilized Capacity Identity (`4 rad(a b c) / c`):**
Whenever `|a v_b - b v_a| = a b c / rad(a b c)`, the stabilized conformal capacity of
`abcTripleFinset a b c va vb` equals `4 * rad(a b c) / c` exactly. -/
theorem abcMinimalWronskian_stabilizedCapacity_eq {a b c : ℕ} {va vb : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hs : a + b = c)
    (hW_min : |(a : ℝ) * vb - (b : ℝ) * va| =
      ((a * b * c : ℕ) : ℝ) / (RationalAbc.naturalRadical (a * b * c) : ℝ)) :
    4 / finsetDiam (abcTripleFinset a b c va vb) (abcTripleFinset_nonempty a b c va vb) =
        4 * (RationalAbc.naturalRadical (a * b * c) : ℝ) / (c : ℝ) ∧
      Tendsto (fun N : ℕ ↦ (N : ℝ) * integralConformalRadius
        (scaleRealSet (N : ℝ) ((abcTripleFinset a b c va vb) : Set ℝ)))
        atTop (nhds (4 * (RationalAbc.naturalRadical (a * b * c) : ℝ) / (c : ℝ))) := by
  have hc : 0 < c := by omega
  have ha_r : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hb_r : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hc_r : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hrad_pos : (0 : ℝ) < (RationalAbc.naturalRadical (a * b * c) : ℝ) := by
    rw [RationalAbc.naturalRadical, ← Nat.radical_eq_prod_primeFactors]
    exact_mod_cast Nat.radical_pos (a * b * c)
  have hW_ne : (a : ℝ) * vb - (b : ℝ) * va ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hW_min
    have hpos : 0 < ((a * b * c : ℕ) : ℝ) / (RationalAbc.naturalRadical (a * b * c) : ℝ) := by
      push_cast
      positivity
    linarith
  set E : Finset ℝ := abcTripleFinset a b c va vb
  have hE : E.Nonempty := abcTripleFinset_nonempty a b c va vb
  obtain ⟨_, hdiam_eq, hdiam_pos⟩ := abcTriple_convex_and_diam_eq ha hb hs hW_ne
  have hcap : 4 / finsetDiam E hE =
      4 * (RationalAbc.naturalRadical (a * b * c) : ℝ) / (c : ℝ) := by
    rw [hdiam_eq, hW_min]
    push_cast
    field_simp [ha_r.ne', hb_r.ne', hc_r.ne', hrad_pos.ne']
  refine ⟨hcap, ?_⟩
  rw [← hcap]
  exact tendsto_scaled_integralConformalRadius E hE hdiam_pos

open EuclideanDomain in
/-- **Global Jet Attainment Bridge to `4 rad(a b c) / c` Conformal Stabilization:**
Every primitive positive integer triple `a + b = c` (`a.Coprime b`) unconditionally admits a global
`divRadical`-admissible arithmetic jet `D : ℤ → ℤ` whose linear-form triple
`abcTripleFinset a b c (D a) (D c - D a)` stabilizes to `4 * rad(a b c) / c`. -/
theorem exists_globalJet_abcStabilizedCapacity {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (hs : a + b = c) :
    ∃ D : ℤ → ℤ, IsJet divRadical D ∧
      Tendsto (fun N : ℕ ↦ (N : ℝ) * integralConformalRadius
        (scaleRealSet (N : ℝ)
          ((abcTripleFinset a b c (D a : ℝ) ((D c - D a : ℤ) : ℝ)) : Set ℝ)))
        atTop (nhds (4 * (RationalAbc.naturalRadical (a * b * c) : ℝ) / (c : ℝ))) := by
  have hs_z : (a : ℤ) + (b : ℤ) = (c : ℤ) := by exact_mod_cast hs
  obtain ⟨D, hD, hw⟩ := integer_global_attainment hs_z hab.isCoprime
  refine ⟨D, hD, ?_⟩
  have hrad_pos : (0 : ℝ) < (RationalAbc.naturalRadical (a * b * c) : ℝ) := by
    rw [RationalAbc.naturalRadical, ← Nat.radical_eq_prod_primeFactors]
    exact_mod_cast Nat.radical_pos (a * b * c)
  have hid : ((divRadical ((a : ℤ) * b * c) : ℤ) : ℝ) *
      (RationalAbc.naturalRadical (a * b * c) : ℝ) = ((a * b * c : ℕ) : ℝ) := by
    rw [RationalAbc.naturalRadical, ← Nat.radical_eq_prod_primeFactors]
    have h := divRadical_mul_radical (a := ((a * b * c : ℕ) : ℤ))
    rw [Int.radical_natCast] at h
    push_cast at h ⊢
    exact_mod_cast h
  have hdiv_pos : 0 < ((divRadical ((a : ℤ) * b * c) : ℤ) : ℝ) := by
    have hc : 0 < c := by omega
    have hprod_pos : (0 : ℝ) < ((a * b * c : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (Nat.mul_pos ha hb) hc
    nlinarith
  have hW_eq : (a : ℝ) * ((D c - D a : ℤ) : ℝ) - (b : ℝ) * (D a : ℝ) =
      -((wronskian D (a : ℤ) (c : ℤ) : ℤ) : ℝ) := by
    unfold wronskian
    have hs_r : (a : ℝ) + (b : ℝ) = (c : ℝ) := by exact_mod_cast hs
    push_cast
    linear_combination -D (a : ℤ) * hs_r
  have hW_min : |(a : ℝ) * ((D c - D a : ℤ) : ℝ) - (b : ℝ) * (D a : ℝ)| =
      ((a * b * c : ℕ) : ℝ) / (RationalAbc.naturalRadical (a * b * c) : ℝ) := by
    rw [hW_eq, hw, abs_neg, abs_of_pos hdiv_pos]
    exact (eq_div_iff hrad_pos.ne').mpr hid
  exact (abcMinimalWronskian_stabilizedCapacity_eq ha hb hs hW_min).2

end ArithmeticJets.IntegralConformalRadius
