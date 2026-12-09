-- ArithmeticJets/SkolemHankel.lean
module

public import ArithmeticJets.SkolemRank
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import ArithmeticJets.SkolemClasses

/-! # Recover the multiplicity sum from integer Hankel determinants -/

@[expose] public section
noncomputable section
namespace ArithmeticJets.Skolem
open Module

def hankel (x : SeqC) (d : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j ↦ x (i.val + j.val)

def takeTerms (x : SeqC) (d : ℕ) : shiftSpan x →ₗ[ℂ] (Fin d → ℂ) where
  toFun y i := y.val i.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem shift_apply (x : SeqC) (j n : ℕ) : (shift ^ j) x n = x (n + j) := by
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp]
    change (shift ^ j) x (n + 1) = _
    rw [ih, Nat.add_right_comm, Nat.add_assoc]

/-- Every Hankel matrix-vector product extends to a sequence in the shift span. -/
theorem extend_product (x : SeqC) {d : ℕ} (v : Fin d → ℂ) :
    ∃ y : shiftSpan x, takeTerms x d y = (hankel x d).mulVec v ∧
      ∀ n : ℕ, y.val n = ∑ j : Fin d, x (n + j.val) * v j := by
  let y := ∑ j : Fin d, v j • (shift ^ j.val) x
  have hy : y ∈ shiftSpan x := (shiftSpan x).sum_mem fun j _ ↦
    (shiftSpan x).smul_mem _ (Submodule.subset_span ⟨j.val, rfl⟩)
  have he (n : ℕ) : y n = ∑ j : Fin d, x (n + j.val) * v j := by
    simp only [y, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, shift_apply, mul_comm]
  exact ⟨⟨y, hy⟩, funext fun i ↦ he i.val, he⟩

/-- No larger leading block is invertible. Smaller blocks can be singular. -/
theorem hankel_bound (x : SeqC) [FiniteDimensional ℂ (shiftSpan x)] {d : ℕ}
    (hd : (hankel x d).det ≠ 0) : d ≤ finrank ℂ (shiftSpan x) := by
  have hs : Function.Surjective (takeTerms x d) := by
    intro w
    have hu := (Matrix.isUnit_iff_isUnit_det (hankel x d)).mpr (isUnit_iff_ne_zero.mpr hd)
    obtain ⟨v, rfl⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hu w
    obtain ⟨y, hy, _⟩ := extend_product x v
    exact ⟨y, hy⟩
  simpa using LinearMap.finrank_le_finrank_of_surjective hs

theorem hankel_nonsingular (x : SeqC) [FiniteDimensional ℂ (shiftSpan x)] {d : ℕ}
    (hd : finrank ℂ (shiftSpan x) = d) :
    (hankel x d).det ≠ 0 := by
  have hi : Function.Injective (takeTerms x d) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro y hy
    exact Subtype.ext (zero_of_initial_window _ (shiftSpan_stable x) _ y.property
      fun n hn ↦ congrFun hy ⟨n, hd ▸ hn⟩)
  have hs : Function.Surjective (takeTerms x d) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simpa using hd)).mp hi
  intro hz
  obtain ⟨v, hv, he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  obtain ⟨y, hy, hval⟩ := extend_product x v
  have hy0 : y = 0 := hi (by rw [hy, he, map_zero])
  let F : SeqC →ₗ[ℂ] ℂ := ∑ j : Fin d, v j • LinearMap.proj j.val
  have hF (w : SeqC) : F w = ∑ j : Fin d, w j.val * v j := by
    simp only [F, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
      smul_eq_mul, mul_comm]
  have hker : shiftSpan x ≤ LinearMap.ker F := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, hF]
    simp only [shift_apply, Nat.add_comm _ j, ← hval, hy0, Submodule.coe_zero, Pi.zero_apply]
  apply hv
  funext i
  obtain ⟨w, hw⟩ := hs (Pi.single i 1)
  have hf : F w.val = 0 := hker w.property
  rw [hF] at hf
  change ∑ j : Fin d, takeTerms x d w j * v j = 0 at hf
  simpa [hw, Pi.single_apply] using hf

end ArithmeticJets.Skolem

namespace SkolemPositivity.Arithmetic.Roth.Positivity

open SkolemPositivity.Arithmetic.Roth.Subspace ArithmeticJets.Skolem Polynomial Module

/-- This uses only samples with indices between 0 and `2*d - 2` in the progression. -/
def classDet (u : ℕ → ℤ) (L r d : ℕ) : ℤ :=
  (Matrix.of fun i j : Fin d ↦ u (L * (i.val + j.val) + r)).det

/-- One can recover the multiplicity sum without knowing the roots.
The determinant of size zero is one, covering identically zero progressions. -/
theorem classFormHankel {k : ℕ} (a : Fin k → ℤ) (u : ℕ → ℤ)
    (h : IsLinearRecurrence a u) (ha : (recurrenceCharPoly a).coeff 0 ≠ 0)
    {L r s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]} (hf : IsClassForm u L r β Q) :
    IsGreatest {d : ℕ | d ≤ k ∧ classDet u L r d ≠ 0} (∑ i, ((Q i).natDegree + 1)) := by
  let x : SeqC := fun m ↦ (u (L * m + r) : ℂ)
  have he : x = ∑ i, wave (β i) (Q i) := by
    funext m
    simpa only [x, Finset.sum_apply, wave, expPolySum] using hf.2.2.2 m
  obtain ⟨hfd, hd⟩ := shiftSpan_rank β Q hf.1 hf.2.1 hf.2.2.1 he
  have hc (d : ℕ) : (classDet u L r d : ℂ) = (hankel x d).det := by
    unfold classDet
    rw [Int.cast_det]
    rfl
  refine ⟨⟨classFormCount_of_linear a u h ha hf, ?_⟩, ?_⟩
  · intro hz
    exact hankel_nonsingular x hd (by rw [← hc, hz, Int.cast_zero])
  · rintro d ⟨_, hn⟩
    rw [← hd]
    apply hankel_bound
    rw [← hc]
    exact_mod_cast hn

end SkolemPositivity.Arithmetic.Roth.Positivity
