module

public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.GroupTheory.Index

/-!
# Rank loss modulo a prime

The integral cokernel maps onto the cokernel modulo p. Comparing their orders gives
a lower bound on the p-adic valuation of the determinant.
-/

@[expose] public section

namespace ClassGroupsAndFields.CountingFields

open Module Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime]

/-- Every missing dimension modulo p contributes a factor of p to the determinant. -/
theorem pow_corank_dvd_det (A : Matrix ι ι ℤ) :
    p ^ (Fintype.card ι - (A.map (Int.castRingHom (ZMod p))).rank) ∣ A.det.natAbs := by
  by_cases h : A.det = 0
  · rw [h, Int.natAbs_zero]
    exact dvd_zero _
  let B := A.map (Int.castRingHom (ZMod p))
  let N := LinearMap.range A.mulVecLin
  let W := LinearMap.range B.mulVecLin
  let red : (ι → ℤ) →ₗ[ℤ] (ι → ZMod p) :=
    LinearMap.pi fun i ↦ (Int.castRingHom (ZMod p)).toAddMonoidHom.toIntLinearMap.comp
      (LinearMap.proj i)
  have hred : Function.Surjective red := by
    intro y
    choose x hx using fun i ↦ ZMod.intCast_surjective (y i)
    exact ⟨x, funext hx⟩
  let f := (W.mkQ.restrictScalars ℤ).comp red
  have hn : N ≤ LinearMap.ker f := by
    rintro _ ⟨x, rfl⟩
    change W.mkQ (red (A *ᵥ x)) = 0
    apply (Submodule.Quotient.mk_eq_zero W).mpr
    exact ⟨red x, funext fun i ↦ (RingHom.map_mulVec (Int.castRingHom (ZMod p)) A x i).symm⟩
  have hs : Function.Surjective (N.liftQ f hn) := by
    intro y
    obtain ⟨v, rfl⟩ := W.mkQ_surjective y
    obtain ⟨x, rfl⟩ := hred v
    exact ⟨N.mkQ x, rfl⟩
  have hdvd := AddSubgroup.card_dvd_of_surjective (f := (N.liftQ f hn).toAddMonoidHom) hs
  have hcard : A.det.natAbs = Nat.card ((ι → ℤ) ⧸ N) := by
    let e := LinearEquiv.ofInjective A.mulVecLin (Matrix.mulVec_injective_of_det_ne_zero h)
    rw [← LinearMap.det_toLin', Matrix.toLin'_apply']
    exact Submodule.natAbs_det_equiv N e
  have hdim := W.finrank_quotient_add_finrank
  rw [Module.finrank_pi] at hdim
  rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod] at hdvd
  change p ^ (Fintype.card ι - finrank (ZMod p) W) ∣ A.det.natAbs
  rw [hcard, ← hdim, Nat.add_sub_cancel]
  exact hdvd

end ClassGroupsAndFields.CountingFields
