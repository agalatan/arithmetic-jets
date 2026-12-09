module

public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.Complex.Basic

/-!
# Permutation determinants for Artin Euler factors

For an action on functions by inverse substitution, each orbit contributes a factor
of one minus the variable raised to the orbit size. Singleton orbits are included.
-/

@[expose] public section

namespace ArithmeticJets.ArtinFactors

open Equiv Finset

/-- A single permutation orbit contributes one determinant factor, also for a fixed point. -/
theorem det_single {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] (σ : Equiv.Perm α)
    (h : ∀ i j, σ.SameCycle i j) (z : ℂ) :
    (Matrix.of fun i j : α ↦ (if i = j then (1 : ℂ) else 0) -
      z * (if i = σ j then 1 else 0)).det = 1 - z ^ Fintype.card α := by
  classical
  obtain ⟨x⟩ := ‹Nonempty α›
  rcases subsingleton_or_nontrivial α with hsub | hnt
  · let : Unique α := ⟨⟨x⟩, fun i ↦ hsub.elim i x⟩
    rw [Matrix.det_eq_elem_of_subsingleton _ x, Fintype.card_unique, pow_one]
    rw [Matrix.of_apply, ite_eq_left rfl, ite_eq_left (hsub.elim x (σ x)), mul_one]
  have hm (i : α) : σ i ≠ i := by
    obtain ⟨j, hj⟩ := exists_ne i
    exact fun hi ↦ hj ((h i j).eq_of_left hi).symm
  have hc : σ.IsCycle := ⟨x, hm x, fun y _ ↦ h x y⟩
  have hs : σ.support = univ := by ext i; simp [hm i]
  have force (τ : Perm α) (ht : ∀ i, τ i = i ∨ τ i = σ i) : τ = 1 ∨ τ = σ := by
    by_cases he : ∀ i, τ i = i
    · exact Or.inl (Equiv.ext he)
    obtain ⟨i, hi⟩ := not_forall.mp he
    have move (n : ℕ) : τ ((σ ^ n) i) ≠ (σ ^ n) i := by
      induction n with
      | zero => simpa
      | succ n ih =>
        rw [pow_succ', Perm.mul_apply]
        intro heq
        have hnext := (ht _).resolve_left ih
        exact hm _ (τ.injective (heq.trans hnext.symm))
    right
    ext j
    obtain ⟨n, rfl⟩ := (h i j).exists_nat_pow_eq
    exact (ht _).resolve_left (move n)
  let A := Matrix.of fun i j : α ↦ (if i = j then (1 : ℂ) else 0) -
    z * (if i = σ j then 1 else 0)
  change A.det = _
  rw [Matrix.det_apply', ← sum_subset (subset_univ ({1, σ} : Finset (Perm α)))]
  · rw [sum_pair hc.ne_one.symm, hc.sign, hs, card_univ]
    have hdiag (i : α) : A ((1 : Perm α) i) i = 1 := by simp [A, (hm i).symm]
    have hshift (i : α) : A (σ i) i = -z := by simp [A, hm i]
    simp only [hdiag, hshift, prod_const, card_univ, map_one, Units.val_one, Int.cast_one,
      one_pow, mul_one, Units.val_neg, Units.val_pow_eq_pow_val, Int.cast_neg, Int.cast_pow]
    rw [neg_mul, ← mul_pow, neg_mul_neg, one_mul, sub_eq_add_neg]
  · intro τ _ hτ
    apply mul_eq_zero_of_right
    by_contra hp
    apply hτ
    simp only [mem_insert, mem_singleton]
    apply force
    intro i
    by_contra! hi
    exact hp (prod_eq_zero (mem_univ i) (by simp [A, hi.1, hi.2]))


/-- Orbit labels can be any indexing set, for example primes above a given place. -/
theorem det_by_orbits {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    (σ : Perm α) (b : α → β) (hb : Function.Surjective b)
    (horb : ∀ i j, b i = b j ↔ σ.SameCycle i j) (z : ℂ) :
    (Matrix.of fun i j : α ↦ (if i = j then (1 : ℂ) else 0) -
      z * (if i = σ j then 1 else 0)).det =
      ∏ k : β, (1 - z ^ Nat.card {i // b i = k}) := by
  classical
  let : LinearOrder β := LinearOrder.lift' (Fintype.equivFin β) (Fintype.equivFin β).injective
  let A := Matrix.of fun i j : α ↦ (if i = j then (1 : ℂ) else 0) -
    z * (if i = σ j then 1 else 0)
  have he (j : α) : b (σ j) = b j := (horb _ _).mpr (Perm.SameCycle.rfl.apply_left)
  have ht : A.BlockTriangular b := by
    intro i j h
    have hij : i ≠ j := fun e ↦ h.ne (congrArg b e.symm)
    have his : i ≠ σ j := fun e ↦ h.ne ((he j).symm.trans (congrArg b e.symm))
    simp [A, hij, his]
  rw [ht.det_fintype]
  apply prod_congr rfl
  intro k _
  obtain ⟨i, hi⟩ := hb k
  let : Nonempty {i // b i = k} := ⟨⟨i, hi⟩⟩
  let τ : Perm {i // b i = k} := σ.subtypePerm (fun j ↦ by rw [he j])
  have hc : ∀ i j, τ.SameCycle i j := fun i j ↦
    Perm.sameCycle_subtypePerm.mpr ((horb _ _).mp (i.property.trans j.property.symm))
  rw [Nat.card_eq_fintype_card, ← det_single τ hc z]
  congr 1
  ext u v
  simp [A, Matrix.toSquareBlock, Matrix.toSquareBlockProp, τ, Subtype.ext_iff]

/-- A permutation action on functions has one Euler factor per orbit, including fixed points. -/
theorem det_perm_action {α β : Type*} [Fintype α] [Fintype β]
    (σ : Perm α) (A : Module.End ℂ (α → ℂ)) (hA : ∀ f i, A f (σ i) = f i)
    (b : α → β) (hb : Function.Surjective b) (horb : ∀ i j, b i = b j ↔ σ.SameCycle i j)
    (z : ℂ) : LinearMap.det (1 - z • A) =
      ∏ k : β, (1 - z ^ Nat.card {i // b i = k}) := by
  classical
  rw [← LinearMap.det_toMatrix', ← det_by_orbits σ b hb horb z]
  congr 1
  ext i j
  obtain ⟨k, rfl⟩ := σ.surjective i
  simp [LinearMap.toMatrix'_apply, Pi.single_apply, hA]

/-- Canonical version with cycles indexed by the quotient by the same-cycle relation. -/
theorem det_cycle_product {α : Type*} [Finite α]
    (σ : Perm α) (A : Module.End ℂ (α → ℂ)) (hA : ∀ f i, A f (σ i) = f i)
    (z : ℂ) : LinearMap.det (1 - z • A) =
      ∏ᶠ k : Quotient (Perm.SameCycle.setoid σ),
        (1 - z ^ Nat.card {i // Quotient.mk (Perm.SameCycle.setoid σ) i = k}) := by
  classical
  let := Fintype.ofFinite α
  let := Fintype.ofFinite (Quotient (Perm.SameCycle.setoid σ))
  rw [finprod_eq_prod_of_fintype]
  exact det_perm_action σ A hA _ Quotient.mk_surjective (fun _ _ ↦ Quotient.eq) z

end ArithmeticJets.ArtinFactors
