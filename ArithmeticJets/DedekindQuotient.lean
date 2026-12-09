module

public import ArithmeticJets.DedekindEuler
public import Mathlib.NumberTheory.LSeries.Deriv

/-!
# Dedekind zeta quotients and the value of the regularization at one

The quotient and compositum equations determine holomorphic functions on the
original half-plane. Entire continuation beyond that half-plane is still required.
-/

@[expose] public section

namespace ArithmeticJets.DedekindEuler

open NumberField Filter Topology

variable (K k M L : Type*) [Field K] [NumberField K] [Field k] [NumberField k]
  [Field M] [NumberField M] [Field L] [NumberField L]

/-- Holomorphy follows from absolute convergence of the series grouped by norm. -/
theorem dedekind_differentiableOn :
    DifferentiableOn ℂ (dedekindZeta K) {s | 1 < s.re} := by
  unfold dedekindZeta
  refine (LSeries_differentiableOn _).mono fun s hs ↦ ?_
  exact lt_of_le_of_lt (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
    (x := 1) fun _ hx ↦ ArtinFactors.dedekind_summable K hx)
    (by exact_mod_cast (show 1 < s.re from hs))

/-- The extension is required to agree only where the defining series converges absolutely. -/
def Extends (f : ℂ → ℂ) : Prop :=
  ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ Set.EqOn g f {s | 1 < s.re}

theorem extension_iff {D N : ℂ → ℂ} (hne : ∀ s : ℂ, 1 < s.re → D s ≠ 0) :
    (∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ s : ℂ, 1 < s.re → g s * D s = N s) ↔
      Extends (fun s ↦ N s / D s) := by
  constructor
  · rintro ⟨g, hg, he⟩
    exact ⟨g, hg, fun {s} hs ↦ (eq_div_iff (hne s hs)).mpr (he s hs)⟩
  · rintro ⟨g, hg, he⟩
    exact ⟨g, hg, fun s hs ↦ (eq_div_iff (hne s hs)).mp (he hs)⟩

theorem quotient_differentiableOn :
    DifferentiableOn ℂ (fun s ↦ dedekindZeta K s / dedekindZeta k s) {s | 1 < s.re} :=
  (dedekind_differentiableOn K).div (dedekind_differentiableOn k)
    (fun _ hs ↦ dedekind_ne_zero k hs)

theorem compositum_differentiableOn :
    DifferentiableOn ℂ (fun s ↦ (dedekindZeta L s * dedekindZeta k s) /
      (dedekindZeta K s * dedekindZeta M s)) {s | 1 < s.re} :=
  ((dedekind_differentiableOn L).mul (dedekind_differentiableOn k)).div
    ((dedekind_differentiableOn K).mul (dedekind_differentiableOn M))
    (fun _ hs ↦ mul_ne_zero (dedekind_ne_zero K hs) (dedekind_ne_zero M hs))

/-- The quotient equation for each pair, in particular whenever K extends k. -/
theorem quotient_iff :
    (∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      ∀ s : ℂ, 1 < s.re → g s * dedekindZeta k s = dedekindZeta K s) ↔
      Extends (fun s ↦ dedekindZeta K s / dedekindZeta k s) :=
  extension_iff (D := dedekindZeta k) (N := dedekindZeta K)
    (fun _ hs ↦ dedekind_ne_zero k hs)

/-- Take L to be the compositum of K and M, and k their intersection. -/
theorem compositum_iff :
    (∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ s : ℂ, 1 < s.re →
      g s * (dedekindZeta K s * dedekindZeta M s) = dedekindZeta L s * dedekindZeta k s) ↔
      Extends (fun s ↦ (dedekindZeta L s * dedekindZeta k s) /
        (dedekindZeta K s * dedekindZeta M s)) :=
  extension_iff (D := fun s ↦ dedekindZeta K s * dedekindZeta M s)
    (N := fun s ↦ dedekindZeta L s * dedekindZeta k s)
    (fun _ hs ↦ mul_ne_zero (dedekind_ne_zero K hs) (dedekind_ne_zero M hs))

/-- The regularized function in the extended Riemann hypothesis has a prescribed
nonzero value at one, even assuming only continuity there. -/
theorem regularized_at_one {Z : ℂ → ℂ} (hZ : ContinuousAt Z 1)
    (he : ∀ s : ℂ, 1 < s.re → Z s = (s - 1) * dedekindZeta K s) :
    Z 1 = dedekindZeta_residue K := by
  have ht : Tendsto (fun x : ℝ ↦ Z x) (𝓝[>] 1) (𝓝 (Z 1)) := by
    have hc : ContinuousAt (fun x : ℝ ↦ Z x) 1 :=
      (show ContinuousAt Z ((1 : ℝ) : ℂ) by simpa using hZ).comp
        Complex.continuous_ofReal.continuousAt
    simpa using hc.continuousWithinAt (s := Set.Ioi 1) |>.tendsto
  refine tendsto_nhds_unique ht ((tendsto_sub_one_mul_dedekindZeta_nhdsGT K).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (he x hx).symm

/-- Every zero lies to the left of or on the line Re(s) = 1,
and cannot equal one. This does not exclude other points of that line. -/
theorem regularized_zero {Z : ℂ → ℂ} (hZ : ContinuousAt Z 1)
    (he : ∀ s : ℂ, 1 < s.re → Z s = (s - 1) * dedekindZeta K s)
    {s : ℂ} (hz : Z s = 0) : s.re ≤ 1 ∧ s ≠ 1 := by
  have hn : s ≠ 1 := by
    rintro rfl
    exact Complex.ofReal_ne_zero.mpr (dedekindZeta_residue_ne_zero K)
      ((regularized_at_one K hZ he).symm.trans hz)
  refine ⟨le_of_not_gt fun hs ↦ ?_, hn⟩
  exact mul_ne_zero (sub_ne_zero.mpr hn) (dedekind_ne_zero K hs) ((he s hs).symm.trans hz)

/-- In the zero assertion of ERH it suffices to test the remaining half-open strip. -/
theorem erh_zeros_iff {Z : ℂ → ℂ} (hZ : ContinuousAt Z 1)
    (he : ∀ s : ℂ, 1 < s.re → Z s = (s - 1) * dedekindZeta K s) :
    (∀ s : ℂ, 0 < s.re → Z s = 0 → s.re = 1 / 2) ↔
      ∀ s : ℂ, 0 < s.re → s.re ≤ 1 → s ≠ 1 → Z s = 0 → s.re = 1 / 2 := by
  refine ⟨fun h s hs _ _ ↦ h s hs, fun h s hs hz ↦ ?_⟩
  obtain ⟨hle, hne⟩ := regularized_zero K hZ he hz
  exact h s hs hle hne hz

end ArithmeticJets.DedekindEuler
