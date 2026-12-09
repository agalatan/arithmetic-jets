-- ArithmeticJets/SkolemSimple.lean
module

public import ArithmeticJets.SkolemClasses
public import Mathlib.LinearAlgebra.Eigenspace.Semisimple

/-! # Separable recurrences have only constant coefficient polynomials -/

@[expose] public section
noncomputable section
namespace ArithmeticJets.Skolem
open Polynomial Module SkolemPositivity.Arithmetic.Roth.Subspace

/-- Evaluation at the restricted shift recovers the recurrence at every index. -/
theorem annihilate {k : ℕ} (a : Fin k → ℤ) :
    Polynomial.aeval (shift.restrict (shift_solution a) : Module.End ℂ (solutions a))
      ((recurrenceCharPoly a).map (algebraMap ℚ ℂ)) = 0 := by
  let T : End ℂ (solutions a) := shift.restrict (shift_solution a)
  have iter (n : ℕ) (x : solutions a) (m : ℕ) : ((T ^ n) x).val m = x.val (m + n) := by
    induction n generalizing m with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp]
      change ((T ^ n) x).val (m + 1) = _
      rw [ih, show m + 1 + n = m + (n + 1) by omega]
  change aeval T _ = 0
  simp only [recurrenceCharPoly, Polynomial.map_sub, Polynomial.map_pow, map_X,
    Polynomial.map_sum, Polynomial.map_mul, map_C, map_sub, map_pow, aeval_X, map_sum,
    map_mul, aeval_C, sub_eq_zero]
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  funext m
  rw [iter, LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply]
  simp only [mul_apply_eq_comp, Module.algebraMap_end_apply, Submodule.coe_smul_of_tower,
    Pi.smul_apply, smul_eq_mul, iter, map_intCast (algebraMap ℚ ℂ)]
  exact x.property m

end ArithmeticJets.Skolem

namespace ArithmeticJets.Skolem

open SkolemPositivity.Arithmetic.Roth.Subspace

/-- Separability survives extension to ℂ, making the shift on the solution space semisimple. -/
theorem simple_solutions {k : ℕ} (a : Fin k → ℤ) (hs : (recurrenceCharPoly a).Separable) :
    (⨆ b : ℂ, Module.End.eigenspace (shift.restrict (shift_solution a)) b) = ⊤ := by
  let : FiniteDimensional ℂ (solutions a) := (solutions_finite a).1
  exact (Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    hs.map.squarefree (annihilate a)).iSup_eigenspace_eq_top

end ArithmeticJets.Skolem

namespace ArithmeticJets.Skolem

open SkolemPositivity.Arithmetic.Roth.Subspace

/-- Sampling sends each eigenvalue `b` to `b ^ L`, even when multiple eigenvalues coalesce. -/
theorem simple_space {k : ℕ} (a : Fin k → ℤ) (u : ℕ → ℤ) (h : IsLinearRecurrence a u)
    (hs : (recurrenceCharPoly a).Separable) (L r : ℕ) :
    (fun m ↦ (u (L * m + r) : ℂ)) ∈ ⨆ b : ℂ, shift.eigenspace b := by
  let sample : solutions a →ₗ[ℂ] SeqC :=
    { toFun := fun x m ↦ x.val (L * m + r)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hle : (⨆ b : ℂ, Module.End.eigenspace (shift.restrict (shift_solution a)) b) ≤
      (⨆ b : ℂ, shift.eigenspace b).comap sample := by
    refine iSup_le fun b x hx ↦ ?_
    have he (m : ℕ) : x.val (m + 1) = b * x.val m :=
      congrFun (congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hx)) m
    have hpow (m n : ℕ) : x.val (m + n) = b ^ n * x.val m := by
      induction n with
      | zero => simp
      | succ n ih => rw [← Nat.add_assoc, he, ih, pow_succ', mul_assoc]
    apply Submodule.mem_iSup_of_mem (b ^ L)
    rw [Module.End.mem_eigenspace_iff]
    funext m
    change x.val (L * (m + 1) + r) = b ^ L * x.val (L * m + r)
    rw [Nat.mul_add, Nat.mul_one, Nat.add_right_comm, hpow]
  have hu : (fun m ↦ (u m : ℂ)) ∈ solutions a := by
    intro m
    simpa using congrArg (Int.cast : ℤ → ℂ) (h m)
  rw [simple_solutions a hs] at hle
  exact hle (Submodule.mem_top (x := (⟨_, hu⟩ : solutions a)))

end ArithmeticJets.Skolem

namespace ArithmeticJets.Skolem

open Module Polynomial

theorem pure_stable : ∀ x ∈ ⨆ b : ℂ, shift.eigenspace b, shift x ∈
    ⨆ b : ℂ, shift.eigenspace b := by
  let V := ⨆ b : ℂ, shift.eigenspace b
  suffices h : V ≤ V.comap shift from fun _ hx ↦ h hx
  refine iSup_le fun b x hx ↦ ?_
  change shift x ∈ V
  rw [End.mem_eigenspace_iff.mp hx]
  exact V.smul_mem b (Submodule.mem_iSup_of_mem b hx)

/-- In the span of eigenvectors, each generalized eigenvector is already an eigenvector. -/
theorem pure_eigen {x : SeqC} {b : ℂ} (hx : x ∈ ⨆ a : ℂ, shift.eigenspace a)
    (hb : x ∈ shift.maxGenEigenspace b) : x ∈ shift.eigenspace b := by
  classical
  obtain ⟨f, hf, he⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp hx
  change ∑ i ∈ f.support, f i = x at he
  let S := insert b f.support
  have he' : ∑ i ∈ S, f i = x := by
    by_cases h : b ∈ f.support
    · simpa [S, h] using he
    · simp [S, h, Finsupp.notMem_support_iff.mp h, he]
  have hrest : ∑ i ∈ S.erase b, f i = x - f b :=
    eq_sub_of_add_eq ((Finset.sum_erase_add _ _ (Finset.mem_insert_self b f.support)).trans he')
  have hz : x - f b = 0 := by
    apply Submodule.disjoint_def.mp (shift.independent_maxGenEigenspace b)
    · exact (shift.maxGenEigenspace b).sub_mem hb (End.eigenspace_le_maxGenEigenspace (hf b))
    · rw [← hrest]
      refine Submodule.sum_mem _ fun i hi ↦ ?_
      exact Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem (Finset.mem_erase.mp hi).1
        (End.eigenspace_le_maxGenEigenspace (hf i)))
  rw [sub_eq_zero.mp hz]
  exact hf b

/-- Distinct nonzero frequencies cannot conceal polynomial factors in a pure sum. -/
theorem pure_degree {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X])
    (hinj : Function.Injective β) (hb : ∀ i, β i ≠ 0) (hp : ∀ i, Q i ≠ 0)
    (hs : ∑ i, wave (β i) (Q i) ∈ ⨆ a : ℂ, shift.eigenspace a) :
    ∀ i, (Q i).natDegree = 0 := by
  have hw (i : Fin s) : wave (β i) (Q i) ∈ shift.maxGenEigenspace (β i) :=
    (shift.mem_maxGenEigenspace _ _).mpr ⟨_, (wave_order (hb i) (hp i)).1⟩
  intro i
  have hi := pure_eigen (separate _ pure_stable β hinj _ hw hs i) (hw i)
  by_contra h
  have hz := End.eigenspace_le_genEigenspace (Nat.pos_of_ne_zero h) hi
  exact (wave_order (hb i) (hp i)).2 (End.mem_genEigenspace_nat.mp hz)

end ArithmeticJets.Skolem
