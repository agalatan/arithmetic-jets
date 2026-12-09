module

public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith

/-!
# Determinant estimates for finite-order actions

A finite-order endomorphism has unit-modulus eigenvalues. Factoring its determinant
over the characteristic roots, counted with multiplicity, gives a bound depending only
on the dimension. The empty product includes the zero-dimensional case.
-/

@[expose] public section

namespace ArithmeticJets.ArtinFactors

open Module

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem det_one_sub_smul_eq_prod (A : End ℂ V) (z : ℂ) :
    LinearMap.det (1 - z • A) = (A.charpoly.roots.map fun μ ↦ 1 - z * μ).prod := by
  by_cases hz : z = 0
  · simp [hz]
  have hs := IsAlgClosed.splits A.charpoly
  have he : 1 - z • A = z • (algebraMap ℂ (End ℂ V) z⁻¹ - A) := by
    rw [smul_sub, Algebra.algebraMap_eq_smul_one, smul_inv_smul₀ hz]
  rw [he, LinearMap.det_smul, ← LinearMap.eval_charpoly,
    hs.eval_eq_prod_roots_of_monic A.charpoly_monic, ← A.charpoly_natDegree,
    hs.natDegree_eq_card_roots]
  have hu (μ : ℂ) : 1 - z * μ = z * (z⁻¹ - μ) := by rw [mul_sub, mul_inv_cancel₀ hz]
  simp_rw [hu]
  rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate]

theorem norm_charpoly_root (A : End ℂ V) {n : ℕ} (hn : n ≠ 0) (hA : A ^ n = 1) {μ : ℂ}
    (hμ : μ ∈ A.charpoly.roots) : ‖μ‖ = 1 := by
  obtain ⟨v, hv⟩ := End.hasEigenvalue_iff_isRoot_charpoly .. |>.2
    (Polynomial.isRoot_of_mem_roots hμ) |>.exists_hasEigenvector
  apply Complex.norm_eq_one_of_pow_eq_one _ hn
  exact smul_left_injective (R := ℂ) hv.2 (by simp [← hv.pow_apply, hA])

theorem norm_prod_sub_one_le (s : Multiset ℂ) (z : ℂ) (hz : ‖z‖ ≤ 1)
    (hs : ∀ μ ∈ s, ‖μ‖ = 1) :
    ‖(s.map fun μ ↦ 1 - z * μ).prod - 1‖ ≤ (2 ^ s.card - 1) * ‖z‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons μ s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    have hm : ‖z * μ‖ = ‖z‖ := by rw [norm_mul, hs μ (by simp), mul_one]
    have hb : ‖1 - z * μ‖ ≤ 2 := by
      apply (norm_sub_le _ _).trans
      rw [norm_one, hm]
      linarith
    have ht := ih (fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx))
    let P := (s.map fun x ↦ 1 - z * x).prod
    rw [show (1 - z * μ) * P - 1 = (1 - z * μ) * (P - 1) - z * μ by ring]
    apply (norm_sub_le _ _).trans
    rw [norm_mul, hm]
    apply (add_le_add_left (mul_le_mul hb ht (norm_nonneg _) (by norm_num)) _).trans
    rw [pow_succ]
    exact le_of_eq (by ring)

/-- Nonvanishing and uniform control on the open unit disc. -/
theorem det_estimate_of_pow_eq_one (A : End ℂ V) {n : ℕ} (hn : n ≠ 0) (hA : A ^ n = 1)
    {z : ℂ} (hz : ‖z‖ < 1) :
    LinearMap.det (1 - z • A) ≠ 0 ∧
      ‖LinearMap.det (1 - z • A) - 1‖ ≤ (2 ^ finrank ℂ V - 1) * ‖z‖ := by
  have hu : ∀ μ ∈ A.charpoly.roots, ‖μ‖ = 1 := fun _ ↦ norm_charpoly_root A hn hA
  rw [det_one_sub_smul_eq_prod]
  constructor
  · apply Multiset.prod_ne_zero
    intro h
    obtain ⟨μ, hμ, he⟩ := Multiset.mem_map.mp h
    have heq := congrArg norm (sub_eq_zero.mp he)
    rw [norm_one, norm_mul, hu μ hμ, mul_one] at heq
    exact hz.ne' heq
  · have hb := norm_prod_sub_one_le _ z hz.le hu
    rwa [← (IsAlgClosed.splits A.charpoly).natDegree_eq_card_roots, A.charpoly_natDegree] at hb

end ArithmeticJets.ArtinFactors
