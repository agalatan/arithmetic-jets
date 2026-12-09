module

public import ArithmeticJets.DedekindPhase
public import ArithmeticJets.DedekindQuotient
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Nonvanishing of the regularized Dedekind zeta function on the line Re(s) = 1

Assume only that an entire function agrees with the prescribed regularization
in the open half-plane of absolute convergence.
-/

@[expose] public section

namespace ArithmeticJets.DedekindEuler

open NumberField Complex Filter Topology IsDedekindDomain

variable (K : Type*) [Field K] [NumberField K]

/-- Passing the prime-by-prime lower bound through the three Euler products. -/
theorem three_point_bound {x : ℝ} (hx : 1 < x) (t : ℝ) :
    1 ≤ ‖dedekindZeta K x ^ 3 * dedekindZeta K (x + I * t) ^ 4 *
      dedekindZeta K (x + 2 * I * t)‖ := by
  have h₀ := dedekind_hasProd K (s := x) hx
  have h₁ := dedekind_hasProd K (s := x + I * t) (by simpa using hx)
  have h₂ := dedekind_hasProd K (s := x + 2 * I * t) (by simpa using hx)
  have h := ((h₀.pow 3).mul (h₁.pow 4)).mul h₂
  unfold HasProd at h
  refine ge_of_tendsto h.norm (Eventually.of_forall fun S ↦ ?_)
  rw [norm_prod]
  refine Finset.one_le_prod₀ fun v _ ↦ norm_factor_bound ?_ hx t
  have hp : 0 < v.asIdeal.absNorm :=
    Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot)
  exact lt_of_le_of_ne hp (Ne.symm (mt Ideal.absNorm_eq_one_iff.mp v.isPrime.ne_top))

/-- Clear factors at the pole, keeping a single vanishing factor and a difference quotient. -/
theorem shifted_bound {Z : ℂ → ℂ}
    (he : ∀ s : ℂ, 1 < s.re → Z s = (s - 1) * dedekindZeta K s)
    {u : ℝ} (hu : 0 < u) (t : ℝ) :
    ‖((u : ℂ) + I * t) ^ 4 * (u + 2 * I * t)‖ ≤
      ‖(u : ℂ) * Z (1 + u) ^ 3 * ((u : ℂ)⁻¹ * Z (1 + I * t + u)) ^ 4 *
        Z (1 + 2 * I * t + u)‖ := by
  have hn : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr hu.ne'
  have h := three_point_bound K (x := 1 + u) (by linarith) t
  rw [Complex.ofReal_add, Complex.ofReal_one] at h
  have h' := mul_le_mul_of_nonneg_left h (norm_nonneg
    (((u : ℂ) + I * t) ^ 4 * (u + 2 * I * t)))
  rw [mul_one, ← norm_mul] at h'
  refine h'.trans_eq (congrArg norm ?_)
  rw [add_right_comm (1 : ℂ) (I * t) u, add_right_comm (1 : ℂ) (2 * I * t) u,
    he _ (by simp [hu]), he _ (by simp [hu]), he _ (by simp [hu])]
  field_simp
  ring

/-- A zero at a nonzero height contradicts the three-point bound in the limit from the right. -/
theorem boundary_ne_zero {Z : ℂ → ℂ} (hd : Differentiable ℂ Z)
    (he : ∀ s : ℂ, 1 < s.re → Z s = (s - 1) * dedekindZeta K s) (t : ℝ) :
    Z (1 + I * t) ≠ 0 := by
  by_cases ht : t = 0
  · subst t
    rw [ofReal_zero, mul_zero, add_zero, regularized_at_one K hd.continuous.continuousAt he]
    exact ofReal_ne_zero.mpr (dedekindZeta_residue_ne_zero K)
  intro hz
  have hu : Tendsto (fun u : ℝ ↦ (u : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuous_ofReal.continuousWithinAt
      (x := 0) (s := Set.Ioi 0)).tendsto
  have hu' : Tendsto (fun u : ℝ ↦ (u : ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hu, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with u hu₀
    exact ofReal_ne_zero.mpr (ne_of_gt (show 0 < u from hu₀))
  have hs := ((hd (1 + I * t)).hasDerivAt.tendsto_slope_zero).comp hu'
  simp only [Function.comp_def, hz, sub_zero, smul_eq_mul] at hs
  have hc (z : ℂ) : Tendsto (fun u : ℝ ↦ Z (z + u)) (𝓝[>] 0) (𝓝 (Z z)) := by
    simpa [Function.comp_def] using (hd.continuous.tendsto (z + 0)).comp (hu.const_add z)
  have hr := (((hu.mul ((hc 1).pow 3)).mul (hs.pow 4)).mul (hc (1 + 2 * I * t))).norm
  have hl := (((hu.add_const (I * t)).pow 4).mul (hu.add_const (2 * I * t))).norm
  have hle := le_of_tendsto_of_tendsto hl hr
    (eventually_mem_nhdsWithin.mono fun _ h ↦ shifted_bound K he h t)
  have hn : (I * t) ^ 4 * (2 * I * t) ≠ 0 := by
    have := ofReal_ne_zero.mpr ht
    exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero I_ne_zero this))
      (mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) this)
  simp only [zero_add, zero_mul, norm_zero] at hle
  exact (norm_pos_iff.mpr hn).not_ge hle

/-- The zero condition for an entire regularization reduces to the open critical strip. -/
theorem erh_open_strip_iff {Z : ℂ → ℂ} (hd : Differentiable ℂ Z)
    (he : ∀ s : ℂ, 1 < s.re → Z s = (s - 1) * dedekindZeta K s) :
    (∀ s : ℂ, 0 < s.re → Z s = 0 → s.re = 1 / 2) ↔
      ∀ s : ℂ, 0 < s.re → s.re < 1 → Z s = 0 → s.re = 1 / 2 := by
  refine ⟨fun h s hs _ ↦ h s hs, fun h s hs hz ↦ h s hs ?_ hz⟩
  refine lt_of_le_of_ne (regularized_zero K hd.continuous.continuousAt he hz).1 fun h₁ ↦ ?_
  have hrepr : 1 + I * s.im = s := by
    rw [mul_comm I, ← ofReal_one, ← h₁, re_add_im]
  apply boundary_ne_zero K hd he s.im
  rwa [hrepr]

/-- With the quantifiers of the extended Riemann hypothesis, the same witnesses
suffice when testing only the open strip. Both sides still require entire continuation. -/
theorem erh_statement_iff :
    (∀ (F : Type) [Field F] [NumberField F],
      ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧
        (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * dedekindZeta F s) ∧
        (∀ s : ℂ, 0 < s.re → Z s = 0 → s.re = 1 / 2)) ↔
    ∀ (F : Type) [Field F] [NumberField F],
      ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧
        (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * dedekindZeta F s) ∧
        (∀ s : ℂ, 0 < s.re → s.re < 1 → Z s = 0 → s.re = 1 / 2) := by
  constructor
  · intro h F _ _
    obtain ⟨Z, hd, he, hz⟩ := h F
    exact ⟨Z, hd, he, (erh_open_strip_iff F hd he).mp hz⟩
  · intro h F _ _
    obtain ⟨Z, hd, he, hz⟩ := h F
    exact ⟨Z, hd, he, (erh_open_strip_iff F hd he).mpr hz⟩

end ArithmeticJets.DedekindEuler
