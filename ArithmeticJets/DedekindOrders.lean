module

public import ArithmeticJets.DedekindBoundary
public import Mathlib.Analysis.Meromorphic.NormalForm
public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Multiplicities in Dedekind zeta quotients

Given entire regularizations, the two extension questions are equivalent to
order inequalities strictly left of the line of absolute convergence.
-/

@[expose] public section

namespace ArithmeticJets.DedekindEuler

open NumberField Complex Filter Topology

/-- Cancel a common regularizing factor on the defining half-plane. Off that
half-plane the denominator can only vanish where the orders are compared. -/
theorem regularized_division_iff {D N R g f : ℂ → ℂ}
    (hg : Differentiable ℂ g) (hf : Differentiable ℂ f)
    (hd : ∀ s : ℂ, 1 < s.re → g s = R s * D s)
    (hn : ∀ s : ℂ, 1 < s.re → f s = R s * N s)
    (hzero : ∀ s : ℂ, g s = 0 → s.re < 1) :
    (∃ h : ℂ → ℂ, Differentiable ℂ h ∧ ∀ s : ℂ, 1 < s.re → h s * D s = N s) ↔
      ∀ s : ℂ, s.re < 1 → meromorphicOrderAt g s ≤ meromorphicOrderAt f s := by
  constructor
  · rintro ⟨h, hh, he⟩ s _
    have eq : h * g = f := by
      have ha := analyticOnNhd_univ_iff_differentiable.mpr (hh.mul hg)
      refine ha.eq_of_eventuallyEq (analyticOnNhd_univ_iff_differentiable.mpr hf) (z₀ := 2) ?_
      have ht : (1 : ℝ) < (2 : ℂ).re := by norm_num
      filter_upwards [continuous_re.continuousAt.eventually (lt_mem_nhds ht)] with z hz
      rw [Pi.mul_apply, hd z hz, hn z hz, mul_left_comm, he z hz]
    rw [← eq, meromorphicOrderAt_mul (hh.analyticAt s).meromorphicAt
      (hg.analyticAt s).meromorphicAt]
    exact le_add_of_nonneg_left (hh.analyticAt s).meromorphicOrderAt_nonneg
  intro ho
  have hm : MeromorphicOn (f / g) Set.univ :=
    fun z _ ↦ (hf.analyticAt z).meromorphicAt.div (hg.analyticAt z).meromorphicAt
  refine ⟨toMeromorphicNFOn (f / g) Set.univ, fun z ↦ ?_, fun z hz ↦ ?_⟩
  · have hle : meromorphicOrderAt g z ≤ meromorphicOrderAt f z := by
      by_cases h : g z = 0
      · exact ho z (hzero z h)
      rw [(hg.analyticAt z).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr h]
      exact (hf.analyticAt z).meromorphicOrderAt_nonneg
    apply AnalyticAt.differentiableAt
    apply (meromorphicNFOn_toMeromorphicNFOn _ _
      (Set.mem_univ z)).meromorphicOrderAt_nonneg_iff_analyticAt.mp
    rw [meromorphicOrderAt_toMeromorphicNFOn hm (Set.mem_univ z),
      meromorphicOrderAt_div (hf.analyticAt z).meromorphicAt (hg.analyticAt z).meromorphicAt]
    exact LinearOrderedAddCommGroupWithTop.sub_self_nonneg.trans
      (by rw [sub_eq_add_neg, sub_eq_add_neg]; exact add_le_add_left hle _)
  · have hgz : g z ≠ 0 := fun h ↦ (hzero z h).not_gt hz
    have hr : R z ≠ 0 := left_ne_zero_of_mul (by rwa [← hd z hz])
    rw [toMeromorphicNFOn_eq_toMeromorphicNFAt hm (Set.mem_univ z),
      toMeromorphicNFAt_eq_self.mpr ((hf.analyticAt z).div (hg.analyticAt z) hgz).meromorphicNFAt,
      Pi.div_apply]
    apply mul_left_cancel₀ hr
    rw [← hn z hz, mul_left_comm, ← hd z hz, div_mul_cancel₀ _ hgz]

variable (K : Type*) [Field K] [NumberField K]

/-- Bundle just the continuation data, with no hypothesis on the zeros. -/
structure Regularization where
  Z : ℂ → ℂ
  entire : Differentiable ℂ Z
  agrees : ∀ s : ℂ, 1 < s.re → Z s = (s - 1) * dedekindZeta K s

variable {K} {k M L : Type*} [Field k] [NumberField k] [Field M] [NumberField M]
  [Field L] [NumberField L]

theorem Regularization.zero_left (A : Regularization K) (s : ℂ) (hz : A.Z s = 0) :
    s.re < 1 := by
  refine lt_of_le_of_ne (regularized_zero K A.entire.continuous.continuousAt A.agrees hz).1
    fun h ↦ ?_
  have hrepr : 1 + I * s.im = s := by rw [mul_comm I, ← ofReal_one, ← h, re_add_im]
  apply boundary_ne_zero K A.entire A.agrees s.im
  rwa [hrepr]

/-- The order inequality includes multiplicity, even when both zeta functions vanish. -/
theorem quotient_orders_iff (A : Regularization k) (B : Regularization K) :
    (∃ h : ℂ → ℂ, Differentiable ℂ h ∧
      ∀ s : ℂ, 1 < s.re → h s * dedekindZeta k s = dedekindZeta K s) ↔
      ∀ s : ℂ, s.re < 1 → meromorphicOrderAt A.Z s ≤ meromorphicOrderAt B.Z s :=
  regularized_division_iff (R := fun s ↦ s - 1) A.entire B.entire A.agrees B.agrees A.zero_left

/-- Take L to be the compositum and k the intersection. Orders add on each side. -/
theorem compositum_orders_iff (A : Regularization K) (B : Regularization M)
    (C : Regularization L) (E : Regularization k) :
    (∃ h : ℂ → ℂ, Differentiable ℂ h ∧ ∀ s : ℂ, 1 < s.re →
      h s * (dedekindZeta K s * dedekindZeta M s) = dedekindZeta L s * dedekindZeta k s) ↔
      ∀ s : ℂ, s.re < 1 →
        meromorphicOrderAt A.Z s + meromorphicOrderAt B.Z s ≤
        meromorphicOrderAt C.Z s + meromorphicOrderAt E.Z s := by
  refine (regularized_division_iff (R := fun s ↦ (s - 1) ^ 2)
    (D := fun s ↦ dedekindZeta K s * dedekindZeta M s)
    (N := fun s ↦ dedekindZeta L s * dedekindZeta k s)
    (A.entire.mul B.entire) (C.entire.mul E.entire) ?_ ?_ ?_).trans ?_
  · intro s hs
    rw [Pi.mul_apply, A.agrees s hs, B.agrees s hs, sq, mul_mul_mul_comm]
  · intro s hs
    rw [Pi.mul_apply, C.agrees s hs, E.agrees s hs, sq, mul_mul_mul_comm]
  · intro s hs
    exact (mul_eq_zero.mp hs).elim (A.zero_left s) (B.zero_left s)
  · apply forall_congr'
    intro s
    rw [meromorphicOrderAt_mul (A.entire.analyticAt s).meromorphicAt
      (B.entire.analyticAt s).meromorphicAt, meromorphicOrderAt_mul
      (C.entire.analyticAt s).meromorphicAt (E.entire.analyticAt s).meromorphicAt]

end ArithmeticJets.DedekindEuler
