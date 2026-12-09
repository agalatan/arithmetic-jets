module

public import ArithmeticJets.ArtinFactors
public import ArithmeticJets.ArtinDeterminant
public import ArithmeticJets.PrimeIdealWeights
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.Topology.Algebra.InfiniteSum.Group

/-!
# The Artin product in its half-plane of absolute convergence

A restricted Frobenius still has finite order. Its determinant differs from one
by a summable quantity, uniformly in the choice of local factor at each prime.
This constructs a nonzero product for every finite-dimensional representation.
-/

@[expose] public section

namespace ArithmeticJets.ArtinFactors

open NumberField IsDedekindDomain Module

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  {V : Type} [AddCommGroup V] [Module ℂ V]

omit [NumberField K] [NumberField L] in
theorem restricted_pow_eq_one (ρ : Representation ℂ (L ≃ₐ[K] L) V) (σ : L ≃ₐ[K] L)
    {W : Submodule ℂ V} (A : End ℂ W) (hA : ∀ x : W, (A x : V) = ρ σ x) :
    A ^ orderOf σ = 1 := by
  have hp (n : ℕ) (x : W) : ((A ^ n) x : V) = ρ (σ ^ n) x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ', map_mul, mul_apply_eq_comp, mul_apply_eq_comp]
      exact (hA _).trans (congrArg (ρ σ) ih)
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rw [hp, pow_orderOf_eq_one, map_one]
  rfl

variable [FiniteDimensional ℂ V] {ρ : Representation ℂ (L ≃ₐ[K] L) V}

theorem IsEulerFactor.estimate {v : HeightOneSpectrum (𝓞 K)} {P : ℂ → ℂ}
    (h : IsEulerFactor ρ v P) {z : ℂ} (hz : ‖z‖ < 1) :
    P z ≠ 0 ∧ ‖P z - 1‖ ≤ (2 ^ finrank ℂ V - 1) * ‖z‖ := by
  obtain ⟨Q, _, _, σ, _, A, hA, hP⟩ := h
  rw [hP]
  have hpow := restricted_pow_eq_one ρ σ A hA
  obtain ⟨hne, hb⟩ := det_estimate_of_pow_eq_one A (orderOf_pos σ).ne' hpow hz
  refine ⟨hne, hb.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
  exact sub_le_sub (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
    (inertiaInvariants ρ Q).finrank_le) le_rfl

variable {P : HeightOneSpectrum (𝓞 K) → ℂ → ℂ} {s : ℂ}

theorem summable_factor_sub_one (hP : ∀ v, IsEulerFactor ρ v (P v)) (hs : 1 < s.re) :
    Summable fun v ↦ ‖P v ((v.asIdeal.absNorm : ℂ) ^ (-s)) - 1‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) ?_
    ((prime_cpow_norm K hs).mul_left (2 ^ finrank ℂ V - 1))
  exact fun v ↦ ((hP v).estimate (prime_cpow_lt_one K hs v)).2

/-- The reciprocal local factors have a nonzero product on the whole half-plane. -/
theorem hasProd_artin (hP : ∀ v, IsEulerFactor ρ v (P v)) (hs : 1 < s.re) :
    ∃ z : ℂ, z ≠ 0 ∧ HasProd (fun v ↦ (P v ((v.asIdeal.absNorm : ℂ) ^ (-s)))⁻¹) z := by
  let F (v : HeightOneSpectrum (𝓞 K)) := P v ((v.asIdeal.absNorm : ℂ) ^ (-s))
  have hf : Summable fun v ↦ ‖F v - 1‖ := summable_factor_sub_one hP hs
  have he (v) : 1 + (F v - 1) = F v := by rw [add_comm, sub_add_cancel]
  have hm : Multipliable F := by
    simpa only [he] using multipliable_one_add_of_summable (f := fun v ↦ F v - 1) hf
  have hn : (∏' v, F v) ≠ 0 := by
    have hu (v) : 1 + (F v - 1) ≠ 0 := by
      rw [he]
      exact ((hP v).estimate (prime_cpow_lt_one K hs v)).1
    simpa only [he] using tprod_one_add_ne_zero_of_summable (f := fun v ↦ F v - 1) hu hf
  exact ⟨_, inv_ne_zero hn, hm.hasProd.inv₀ hn⟩

noncomputable def artinProduct (P : HeightOneSpectrum (𝓞 K) → ℂ → ℂ) (s : ℂ) : ℂ :=
  ∏' v, (P v ((v.asIdeal.absNorm : ℂ) ^ (-s)))⁻¹

/-- For any candidate entire function, the remaining condition is equality on Re(s) > 1. -/
theorem artin_hasProd_iff (hP : ∀ v, IsEulerFactor ρ v (P v)) (hs : 1 < s.re) (z : ℂ) :
    HasProd (fun v ↦ (P v ((v.asIdeal.absNorm : ℂ) ^ (-s)))⁻¹) z ↔ artinProduct P s = z := by
  obtain ⟨w, _, hw⟩ := hasProd_artin hP hs
  refine ⟨fun h ↦ h.tprod_eq, fun h ↦ ?_⟩
  rw [← h]
  exact hw.multipliable.hasProd

end ArithmeticJets.ArtinFactors
