module

public import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# The regularization of Riemann zeta and its zero test

The residue at one fills the removable singularity. Agreement on Re(s) > 1
determines an entire function uniquely, and the trivial zeros lie outside
the region in which the regularized function is tested.
-/

@[expose] public section

namespace ArithmeticJets.RationalERH

open Complex Filter Topology

/-- Fill the removable singularity with the residue of Riemann zeta. -/
noncomputable def regularized : ℂ → ℂ :=
  Function.update (fun s : ℂ ↦ (s - 1) * riemannZeta s) 1 1

theorem regularized_one : regularized 1 = 1 := Function.update_self ..

theorem regularized_eq {s : ℂ} (hs : s ≠ 1) :
    regularized s = (s - 1) * riemannZeta s :=
  Function.update_of_ne hs ..

theorem regularized_entire : Differentiable ℂ regularized := by
  have hoff {s : ℂ} (hs : s ≠ 1) : DifferentiableAt ℂ regularized s := by
    refine DifferentiableAt.congr_of_eventuallyEq
      ((differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hs)) ?_
    filter_upwards [eventually_ne_nhds hs] with t ht using regularized_eq ht
  intro s
  rcases ne_or_eq s 1 with hs | rfl
  · exact hoff hs
  refine (analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_).differentiableAt
  · filter_upwards [self_mem_nhdsWithin] with t ht using hoff ht
  · simpa only [regularized, continuousAt_update_same] using riemannZeta_residue_one

/-- It suffices to compare two entire functions on the defining half-plane. -/
theorem entire_eq {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (he : ∀ s : ℂ, 1 < s.re → f s = g s) : f = g := by
  rw [← analyticOnNhd_univ_iff_differentiable] at hf hg
  refine hf.eq_of_eventuallyEq hg (z₀ := 2) ?_
  have h : (1 : ℝ) < (2 : ℂ).re := by norm_num
  filter_upwards [continuous_re.continuousAt.eventually (lt_mem_nhds h)] with s hs
  exact he s hs

/-- Precisely Mathlib's RH, with the trivial zeros and the pole accounted for. -/
theorem regularized_zeros_iff :
    (∀ s : ℂ, 0 < s.re → regularized s = 0 → s.re = 1 / 2) ↔ RiemannHypothesis := by
  constructor
  · intro h s hz hn hs
    have hpos : 0 < s.re := lt_of_not_ge fun hle ↦
      hn ((riemannZeta_eq_zero_iff_of_re_nonpos hle).mp hz)
    exact h s hpos (by rw [regularized_eq hs, hz, mul_zero])
  · intro h s hpos hz
    have hs : s ≠ 1 := by
      rintro rfl
      exact one_ne_zero (regularized_one.symm.trans hz)
    rw [regularized_eq hs] at hz
    refine h s ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hs)) ?_ hs
    rintro ⟨n, rfl⟩
    simp at hpos
    linarith [Nat.cast_nonneg (α := ℝ) n]

end ArithmeticJets.RationalERH
