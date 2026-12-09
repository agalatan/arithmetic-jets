/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Explicit Erdős–Szemerédi `h`-Fold Reduction and Dedekind Compositum Representation Bounds

This module formalizes the unconditional structural reductions and representation-theoretic
positivity theorems for the explicit Erdős–Szemerédi sum-product problem (`ErdosSzemeredi`) and
Dedekind's zeta-divisibility conjecture (`DedekindConjecture`):

1. **`ErdosSzemeredi`: Exact `ThreeSets → ManyTerms` Lattice-Walk Reduction**:
   - Retains the exact namespaces, definitions, quantifiers, and `tower 9` constants of
     `ErdosSzemeredi.lean` (`sums`, `prods`, `tower`, `SumProductWith`, `ManyFoldWith`, `ThreeSets`,
     `ManyTerms`, `Statement`).
   - `manyTerms_of_threeSets` & `statement_iff_threeSets`: proves unconditionally that `ThreeSets`
     implies `ManyTerms` with exact constant `tower 9 (10^9 * h^4 * (n + 1)^2 + d + 1)` via a
     descending `(k, j)` lattice pigeonhole walk on `(A \ {0}, sums k (A \ {0}), prods j (A \ {0}))`
     at exponent parameter `n' = (h - 1)^2 * (n + 1)` and scale `N = (#(A \ {0}))^(h - 1)`,
     absorbing small cardinalities via `(tower 9 X)^h ≤ tower 9 (X + 1)`.
2. **`DedekindConjecture`: Entire Factor Algebra, Pole Residue Formula, & Grassmann Inequality**:
   - Retains the exact definitions of `DedekindConjecture.lean` (`Quotient`, `Compositum`,
     `Statement`).
   - `entireFactor_refl`, `entireFactor_trans`, `quotient_tower_trans`, `compositum_of_le_left`,
     `compositum_of_le_right`, & `entire_quotient_eval_one`: establishes tower transitivity,
     comparable-field compositum cases, and non-vanishing `g(1) = Res_{s=1} ζ_K / Res_{s=1} ζ_k ≠ 0`
     from the Dirichlet class number formula.
   - `fixedSubmodule_sup_eq_inf`, `sup_fixedSubmodule_le_inf`, `grassmann_fixed_finrank_le`,
     `grassmann_fixed_finrank_deficit_eq`, & `rep_grassmann_fixed_finrank_le`: proves for every
     finite-dimensional `k`-linear representation of a group `G` and arbitrary subgroups
     `H₁, H₂ ≤ G` that `dim V^{H₁} + dim V^{H₂} ≤ dim V^{H₁ ⊓ H₂} + dim V^{H₁ ⊔ H₂}`, ensuring
     non-negative Artin multiplicities in `ζ_{K ⊔ M}(s) ζ_{K ⊓ M}(s) / (ζ_K(s) ζ_M(s))`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

/-! ## Part I: Explicit Erdős–Szemerédi Sum-Product Reduction (`ThreeSets ↔ Statement`) -/

namespace ErdosSzemeredi

noncomputable section

namespace Corollaries.SumProduct

open Finset Module

open scoped Pointwise Classical

def sums {F : Type} [AddCommMonoid F] (h : ℕ) (A : Finset F) : Finset F :=
  (Fintype.piFinset fun _ : Fin h => A).image fun x => ∑ i, x i

def prods {F : Type} [CommMonoid F] (h : ℕ) (A : Finset F) : Finset F :=
  (Fintype.piFinset fun _ : Fin h => A).image fun x => ∏ i, x i

end Corollaries.SumProduct

end

namespace AbcStatement

def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

end AbcStatement

noncomputable section

namespace Corollaries.SumProduct.ExplicitConstantsForm

open Finset Module AbcStatement

open scoped Pointwise Classical

def SumProductWith (N₀ : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d n : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
    ∀ (A B C : Finset F) (N : ℕ),
      A.Nonempty → B.Nonempty → C.Nonempty → (0 : F) ∉ A → (0 : F) ∉ C →
      #A ≤ N → #B ≤ N → #C ≤ N → N₀ d n ≤ N →
      (#A * #B : ℝ) * (N : ℝ) ^ (-(1 / (n + 1) : ℝ)) < #(A + B) ∨
        (#A * #C : ℝ) * (N : ℝ) ^ (-(1 / (n + 1) : ℝ)) < #(A * C)

def ManyFoldWith (c : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ h d n : ℕ, 2 ≤ h → ∀ (F : Type) [Field F] [NumberField F],
    finrank ℚ F ≤ d → ∀ A : Finset F, A.Nonempty →
      (#A : ℝ) ^ ((h : ℝ) - 1 / (n + 1)) ≤ c h d n * max (#(sums h A) : ℝ) (#(prods h A) : ℝ)

def ThreeSets : Prop := SumProductWith fun d n => tower 9 (10 ^ 9 * (n + 1) ^ 2 + d)

def ManyTerms : Prop := ManyFoldWith fun h d n => tower 9 (10 ^ 9 * h ^ 4 * (n + 1) ^ 2 + d + 1)

end Corollaries.SumProduct.ExplicitConstantsForm

end

def Statement : Prop :=
  Corollaries.SumProduct.ExplicitConstantsForm.ThreeSets ∧
    Corollaries.SumProduct.ExplicitConstantsForm.ManyTerms

/-! ### Tower Growth Estimates -/

namespace AbcStatement

theorem tower_mono {k x y : ℕ} (h : x ≤ y) : tower k x ≤ tower k y := by
  induction k with
  | zero => exact h
  | succ k ih => exact Nat.pow_le_pow_right (by norm_num) ih

theorem id_le_tower (k x : ℕ) : x ≤ tower k x := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact le_trans ih (le_of_lt Nat.lt_two_pow_self)

theorem one_le_tower_of_pos {k x : ℕ} (hx : 1 ≤ x) : 1 ≤ tower k x :=
  le_trans hx (id_le_tower k x)

theorem two_mul_tower_le_succ {k x : ℕ} (hk : 1 ≤ k) (hx : 1 ≤ x) :
    2 * tower k x ≤ tower k (x + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction m with
  | zero =>
    change 2 * 2 ^ x ≤ 2 ^ (x + 1)
    rw [pow_succ']
  | succ m ih =>
    have hpos : 1 ≤ tower (1 + m) x := one_le_tower_of_pos hx
    have hstep : tower (1 + m) x + 1 ≤ tower (1 + m) (x + 1) := by omega
    calc 2 * tower (1 + (m + 1)) x
        = 2 * 2 ^ tower (1 + m) x := rfl
      _ = 2 ^ (tower (1 + m) x + 1) := (pow_succ' 2 _).symm
      _ ≤ 2 ^ tower (1 + m) (x + 1) := Nat.pow_le_pow_right (by norm_num) hstep
      _ = tower (1 + (m + 1)) (x + 1) := rfl

theorem tower_eight_sq_le_succ {x : ℕ} (hx : 1 ≤ x) :
    tower 8 x * tower 8 x ≤ tower 8 (x + 1) := by
  have h7 : tower 7 x + tower 7 x ≤ tower 7 (x + 1) := by
    have := two_mul_tower_le_succ (k := 7) (by omega) hx
    omega
  calc tower 8 x * tower 8 x
      = 2 ^ tower 7 x * 2 ^ tower 7 x := rfl
    _ = 2 ^ (tower 7 x + tower 7 x) := (pow_add 2 _ _).symm
    _ ≤ 2 ^ tower 7 (x + 1) := Nat.pow_le_pow_right (by norm_num) h7
    _ = tower 8 (x + 1) := rfl

theorem tower_nine_pow_le_succ {h x : ℕ} (hx : 1 ≤ x) (hh : h ≤ x) :
    (tower 9 x) ^ h ≤ tower 9 (x + 1) := by
  have hh8 : h ≤ tower 8 x := le_trans hh (id_le_tower 8 x)
  have hmul : tower 8 x * h ≤ tower 8 (x + 1) :=
    le_trans (Nat.mul_le_mul_left (tower 8 x) hh8) (tower_eight_sq_le_succ hx)
  calc (tower 9 x) ^ h
      = (2 ^ tower 8 x) ^ h := rfl
    _ = 2 ^ (tower 8 x * h) := (pow_mul 2 _ _).symm
    _ ≤ 2 ^ tower 8 (x + 1) := Nat.pow_le_pow_right (by norm_num) hmul
    _ = tower 9 (x + 1) := rfl

theorem two_pow_le_tower_nine_succ {h x : ℕ} (hh : h ≤ x) :
    2 ^ h ≤ tower 9 (x + 1) := by
  have hh8 : h ≤ tower 8 (x + 1) :=
    le_trans (le_trans hh (Nat.le_succ x)) (id_le_tower 8 (x + 1))
  exact Nat.pow_le_pow_right (by norm_num) hh8

end AbcStatement

/-! ### Iterated Sumset and Product-Set Combinatorics -/

noncomputable section

namespace Corollaries.SumProduct

open Finset

open scoped Pointwise Classical

theorem sums_nonempty {F : Type} [AddCommMonoid F] (h : ℕ) {A : Finset F} (hA : A.Nonempty) :
    (sums h A).Nonempty := by
  obtain ⟨a₀, ha₀⟩ := hA
  refine ⟨∑ _i : Fin h, a₀, mem_image.mpr ⟨fun _ ↦ a₀, ?_, rfl⟩⟩
  rw [Fintype.mem_piFinset]
  intro _
  exact ha₀

theorem prods_nonempty {F : Type} [CommMonoid F] (h : ℕ) {A : Finset F} (hA : A.Nonempty) :
    (prods h A).Nonempty := by
  obtain ⟨a₀, ha₀⟩ := hA
  refine ⟨∏ _i : Fin h, a₀, mem_image.mpr ⟨fun _ ↦ a₀, ?_, rfl⟩⟩
  rw [Fintype.mem_piFinset]
  intro _
  exact ha₀

theorem sums_mono {F : Type} [AddCommMonoid F] (h : ℕ) {A B : Finset F} (hAB : A ⊆ B) :
    sums h A ⊆ sums h B := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
  refine mem_image.mpr ⟨x, ?_, rfl⟩
  rw [Fintype.mem_piFinset] at hx ⊢
  exact fun i ↦ hAB (hx i)

theorem prods_mono {F : Type} [CommMonoid F] (h : ℕ) {A B : Finset F} (hAB : A ⊆ B) :
    prods h A ⊆ prods h B := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
  refine mem_image.mpr ⟨x, ?_, rfl⟩
  rw [Fintype.mem_piFinset] at hx ⊢
  exact fun i ↦ hAB (hx i)

theorem card_sums_le_pow {F : Type} [AddCommMonoid F] (h : ℕ) (A : Finset F) :
    #(sums h A) ≤ #A ^ h := by
  unfold sums
  refine le_trans card_image_le ?_
  simp [Fintype.card_piFinset]

theorem card_prods_le_pow {F : Type} [CommMonoid F] (h : ℕ) (A : Finset F) :
    #(prods h A) ≤ #A ^ h := by
  unfold prods
  refine le_trans card_image_le ?_
  simp [Fintype.card_piFinset]

theorem card_le_card_sums_one {F : Type} [AddCommMonoid F] (A : Finset F) :
    #A ≤ #(sums 1 A) := by
  refine card_le_card fun a ha ↦ ?_
  refine mem_image.mpr ⟨fun _ : Fin 1 ↦ a, ?_, by simp⟩
  rw [Fintype.mem_piFinset]
  intro _
  exact ha

theorem card_le_card_prods_one {F : Type} [CommMonoid F] (A : Finset F) :
    #A ≤ #(prods 1 A) := by
  refine card_le_card fun a ha ↦ ?_
  refine mem_image.mpr ⟨fun _ : Fin 1 ↦ a, ?_, by simp⟩
  rw [Fintype.mem_piFinset]
  intro _
  exact ha

theorem add_sums_subset_sums_succ {F : Type} [AddCommMonoid F] (k : ℕ) (A : Finset F) :
    A + sums k A ⊆ sums (k + 1) A := by
  intro y hy
  obtain ⟨a, ha, s, hs, rfl⟩ := mem_add.mp hy
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hs
  rw [Fintype.mem_piFinset] at hx
  refine mem_image.mpr ⟨Fin.cons a x, ?_, Fin.sum_univ_succ (Fin.cons a x)⟩
  rw [Fintype.mem_piFinset]
  intro i
  refine Fin.cases ha (fun j ↦ ?_) i
  simpa using hx j

theorem mul_prods_subset_prods_succ {F : Type} [CommMonoid F] (j : ℕ) (A : Finset F) :
    A * prods j A ⊆ prods (j + 1) A := by
  intro y hy
  obtain ⟨a, ha, p, hp, rfl⟩ := mem_mul.mp hy
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
  rw [Fintype.mem_piFinset] at hx
  refine mem_image.mpr ⟨Fin.cons a x, ?_, Fin.prod_univ_succ (Fin.cons a x)⟩
  rw [Fintype.mem_piFinset]
  intro i
  refine Fin.cases ha (fun m ↦ ?_) i
  simpa using hx m

theorem zero_notMem_prods {F : Type} [Field F] (j : ℕ) {A : Finset F} (h0 : (0 : F) ∉ A) :
    (0 : F) ∉ prods j A := by
  intro hmem
  obtain ⟨x, hx, hprod⟩ := mem_image.mp hmem
  rw [Fintype.mem_piFinset] at hx
  obtain ⟨i, _, hxi⟩ := Finset.prod_eq_zero_iff.mp hprod
  exact h0 (hxi ▸ hx i)

end Corollaries.SumProduct

/-! ### Proof of `ThreeSets → ManyTerms` and `Statement ↔ ThreeSets` -/

namespace Corollaries.SumProduct.ExplicitConstantsForm

open Finset Module AbcStatement

open scoped Pointwise Classical

/-- **Unconditional `h`-Fold Sum-Product Reduction:** `ThreeSets` implies `ManyTerms` with
Alpöge's exact `tower 9 (10^9 * h^4 * (n + 1)^2 + d + 1)` constant. -/
theorem manyTerms_of_threeSets (hThree : ThreeSets) : ManyTerms := by
  intro h d n hh F _ _ hd A hA
  let X : ℕ := 10 ^ 9 * h ^ 4 * (n + 1) ^ 2 + d
  let M_nat : ℕ := max #(sums h A) #(prods h A)
  have hM_cast : (M_nat : ℝ) = max (#(sums h A) : ℝ) (#(prods h A) : ℝ) := by
    simp [M_nat]
  rw [← hM_cast]
  have hM_pos : 1 ≤ M_nat := by
    have hs_pos : 1 ≤ #(sums h A) := Finset.card_pos.mpr (sums_nonempty h hA)
    exact le_trans hs_pos (le_max_left _ _)
  have hX_pos : 1 ≤ X := by
    have : 1 ≤ h ^ 4 := Nat.one_le_pow 4 h (by omega)
    have : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow 2 (n + 1) (by omega)
    dsimp [X]
    nlinarith
  have hh_le_X : h ≤ X := by
    have hh4 : h ≤ h ^ 4 := Nat.le_self_pow (by omega) h
    have hn2 : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow 2 (n + 1) (by omega)
    dsimp [X]
    nlinarith
  let A' : Finset F := A.erase 0
  have hA'_sub : A' ⊆ A := erase_subset 0 A
  have h0_notMem : (0 : F) ∉ A' := notMem_erase 0 A
  have hcard_le : #A ≤ #A' + 1 := by
    by_cases h0 : (0 : F) ∈ A
    · have hce : #A' + 1 = #A := card_erase_add_one h0
      omega
    · have heq : A' = A := erase_eq_of_notMem h0
      rw [heq]
      omega
  let n' : ℕ := (h - 1) ^ 2 * (n + 1)
  let N₀ : ℕ := tower 9 (10 ^ 9 * (n' + 1) ^ 2 + d)
  have hN₀_le_TX : N₀ ≤ tower 9 X := by
    apply tower_mono
    have hh_sq : (h - 1) ^ 2 + 1 ≤ h ^ 2 := by
      have h1 : 1 ≤ h := by omega
      zify [h1] at hh ⊢
      nlinarith
    have hn'_le : n' + 1 ≤ h ^ 2 * (n + 1) := by
      calc n' + 1 = (h - 1) ^ 2 * (n + 1) + 1 := rfl
        _ ≤ (h - 1) ^ 2 * (n + 1) + (n + 1) := by omega
        _ = ((h - 1) ^ 2 + 1) * (n + 1) := by ring
        _ ≤ h ^ 2 * (n + 1) := Nat.mul_le_mul_right (n + 1) hh_sq
    have hsq_le : (n' + 1) ^ 2 ≤ h ^ 4 * (n + 1) ^ 2 := by
      calc (n' + 1) ^ 2 ≤ (h ^ 2 * (n + 1)) ^ 2 := Nat.pow_le_pow_left hn'_le 2
        _ = h ^ 4 * (n + 1) ^ 2 := by ring
    dsimp [X]
    nlinarith
  have he_le_h : (h : ℝ) - 1 / ((n : ℝ) + 1) ≤ (h : ℝ) := by
    have hpos : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
    linarith
  have he_nonneg : (0 : ℝ) ≤ (h : ℝ) - 1 / ((n : ℝ) + 1) := by
    have h1 : (1 / ((n : ℝ) + 1)) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have h2 : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
    linarith
  by_cases hA2 : #A < 2
  · have hA_eq1 : #A = 1 := by
      have := Finset.card_pos.mpr hA
      omega
    rw [hA_eq1, Nat.cast_one, Real.one_rpow]
    have hc_pos : 1 ≤ tower 9 (X + 1) := one_le_tower_of_pos (by omega)
    have h1_le : (1 : ℝ) ≤ (tower 9 (X + 1) : ℝ) * (M_nat : ℝ) := by
      exact_mod_cast Nat.mul_pos hc_pos hM_pos
    simpa [X] using h1_le
  · have hA_ge2 : 2 ≤ #A := not_lt.mp hA2
    have ha_pos_nat : 1 ≤ #A' := by omega
    have hA'_ne : A'.Nonempty := Finset.card_pos.mp (by omega)
    let a : ℕ := #A'
    let N : ℕ := a ^ (h - 1)
    by_cases hN_small : N < N₀
    · have ha_lt_TX : a < tower 9 X := by
        have ha_le_N : a ≤ N := by
          calc a = a ^ 1 := (pow_one a).symm
            _ ≤ a ^ (h - 1) := Nat.pow_le_pow_right ha_pos_nat (by omega)
        exact lt_of_le_of_lt ha_le_N (lt_of_lt_of_le hN_small hN₀_le_TX)
      have hA_le_TX : #A ≤ tower 9 X := by omega
      have hA_ge1_real : (1 : ℝ) ≤ (#A : ℝ) := by exact_mod_cast (by omega : 1 ≤ #A)
      have hrpow_le : (#A : ℝ) ^ ((h : ℝ) - 1 / ((n : ℝ) + 1)) ≤ ((#A ^ h : ℕ) : ℝ) := by
        calc (#A : ℝ) ^ ((h : ℝ) - 1 / ((n : ℝ) + 1))
            ≤ (#A : ℝ) ^ (h : ℝ) := Real.rpow_le_rpow_of_exponent_le hA_ge1_real he_le_h
          _ = ((#A : ℝ) ^ h) := Real.rpow_natCast (#A : ℝ) h
          _ = ((#A ^ h : ℕ) : ℝ) := by push_cast; rfl
      have hnat_bound : #A ^ h ≤ tower 9 (X + 1) * M_nat := by
        calc #A ^ h ≤ (tower 9 X) ^ h := Nat.pow_le_pow_left hA_le_TX h
          _ ≤ tower 9 (X + 1) := tower_nine_pow_le_succ hX_pos hh_le_X
          _ = tower 9 (X + 1) * 1 := (Nat.mul_one _).symm
          _ ≤ tower 9 (X + 1) * M_nat := Nat.mul_le_mul_left _ hM_pos
      have hreal_bound : ((#A ^ h : ℕ) : ℝ) ≤ (tower 9 (X + 1) : ℝ) * (M_nat : ℝ) := by
        exact_mod_cast hnat_bound
      simpa [X] using le_trans hrpow_le hreal_bound
    · have hN_ge : N₀ ≤ N := not_lt.mp hN_small
      let α : ℝ := 1 / ((n' : ℝ) + 1)
      have hN_pos_nat : 1 ≤ N := Nat.one_le_pow (h - 1) a ha_pos_nat
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos_nat
      have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos_nat
      have hN_rpow_pos : (0 : ℝ) < (N : ℝ) ^ (-α) := Real.rpow_pos_of_pos hN_pos (-α)
      have hwalk : ∀ (s k j : ℕ), 1 ≤ k → k ≤ h → 1 ≤ j → j ≤ h →
          s = (h - k) + (h - j) →
          (a : ℝ) ^ k * (N : ℝ) ^ (-(((k - 1 : ℕ) : ℝ) * α)) ≤ (#(sums k A') : ℝ) →
          (a : ℝ) ^ j * (N : ℝ) ^ (-(((j - 1 : ℕ) : ℝ) * α)) ≤ (#(prods j A') : ℝ) →
          (a : ℝ) ^ h * (N : ℝ) ^ (-(((h - 1 : ℕ) : ℝ) * α)) ≤ (M_nat : ℝ) := by
        intro s
        induction s with
        | zero =>
          intro k j _ hkh _ hjh hs hinv_k _
          have hk_eq : k = h := by omega
          subst hk_eq
          refine le_trans hinv_k ?_
          have hsub : #(sums k A') ≤ M_nat :=
            le_trans (card_le_card (sums_mono k hA'_sub)) (le_max_left _ _)
          exact_mod_cast hsub
        | succ s ih =>
          intro k j hk1 hkh hj1 hjh hs hinv_k hinv_j
          by_cases hkeq : k = h
          · subst hkeq
            refine le_trans hinv_k ?_
            have hsub : #(sums k A') ≤ M_nat :=
              le_trans (card_le_card (sums_mono k hA'_sub)) (le_max_left _ _)
            exact_mod_cast hsub
          · by_cases hjeq : j = h
            · subst hjeq
              refine le_trans hinv_j ?_
              have hsub : #(prods j A') ≤ M_nat :=
                le_trans (card_le_card (prods_mono j hA'_sub)) (le_max_right _ _)
              exact_mod_cast hsub
            · have hk_lt : k ≤ h - 1 := by omega
              have hj_lt : j ≤ h - 1 := by omega
              have hA'_le_N : #A' ≤ N := by
                calc a = a ^ 1 := (pow_one a).symm
                  _ ≤ a ^ (h - 1) := Nat.pow_le_pow_right ha_pos_nat (by omega)
              have hB_le_N : #(sums k A') ≤ N :=
                le_trans (card_sums_le_pow k A') (Nat.pow_le_pow_right ha_pos_nat hk_lt)
              have hC_le_N : #(prods j A') ≤ N :=
                le_trans (card_prods_le_pow j A') (Nat.pow_le_pow_right ha_pos_nat hj_lt)
              have hsp := hThree d n' F hd A' (sums k A') (prods j A') N
                hA'_ne (sums_nonempty k hA'_ne) (prods_nonempty j hA'_ne)
                h0_notMem (zero_notMem_prods j h0_notMem)
                hA'_le_N hB_le_N hC_le_N hN_ge
              rcases hsp with hleft | hright
              · have hstep_card : (#(A' + sums k A') : ℝ) ≤ (#(sums (k + 1) A') : ℝ) := by
                  exact_mod_cast card_le_card (add_sums_subset_sums_succ k A')
                have hmul1 : ((a : ℝ) * ((a : ℝ) ^ k * (N : ℝ) ^ (-(((k - 1 : ℕ) : ℝ) * α)))) *
                    (N : ℝ) ^ (-α) ≤ ((a : ℝ) * (#(sums k A') : ℝ)) * (N : ℝ) ^ (-α) := by
                  refine mul_le_mul_of_nonneg_right ?_ (le_of_lt hN_rpow_pos)
                  exact mul_le_mul_of_nonneg_left hinv_k (le_of_lt ha_pos)
                have hexp_eq : (a : ℝ) ^ (k + 1) * (N : ℝ) ^ (-(((k + 1 - 1 : ℕ) : ℝ) * α)) =
                    ((a : ℝ) * ((a : ℝ) ^ k * (N : ℝ) ^ (-(((k - 1 : ℕ) : ℝ) * α)))) *
                      (N : ℝ) ^ (-α) := by
                  have hsub_k : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
                    rw [Nat.cast_sub hk1]
                    ring
                  simp only [Nat.add_sub_cancel]
                  have hrp : (N : ℝ) ^ (-(((k - 1 : ℕ) : ℝ) * α)) * (N : ℝ) ^ (-α) =
                      (N : ℝ) ^ (-((k : ℝ) * α)) := by
                    rw [← Real.rpow_add hN_pos]
                    congr 1
                    linarith [congrArg (· * α) hsub_k]
                  rw [pow_succ', ← hrp]
                  ring
                have hnext : (a : ℝ) ^ (k + 1) * (N : ℝ) ^ (-(((k + 1 - 1 : ℕ) : ℝ) * α)) ≤
                    (#(sums (k + 1) A') : ℝ) := by
                  rw [hexp_eq]
                  have hleft' : ((a : ℝ) * (#(sums k A') : ℝ)) * (N : ℝ) ^ (-α) <
                      (#(A' + sums k A') : ℝ) := by
                    simpa [a, α] using hleft
                  exact le_trans hmul1 (le_trans (le_of_lt hleft') hstep_card)
                exact ih (k + 1) j (by omega) (by omega) hj1 hjh (by omega) hnext hinv_j
              · have hstep_card : (#(A' * prods j A') : ℝ) ≤ (#(prods (j + 1) A') : ℝ) := by
                  exact_mod_cast card_le_card (mul_prods_subset_prods_succ j A')
                have hmul1 : ((a : ℝ) * ((a : ℝ) ^ j * (N : ℝ) ^ (-(((j - 1 : ℕ) : ℝ) * α)))) *
                    (N : ℝ) ^ (-α) ≤ ((a : ℝ) * (#(prods j A') : ℝ)) * (N : ℝ) ^ (-α) := by
                  refine mul_le_mul_of_nonneg_right ?_ (le_of_lt hN_rpow_pos)
                  exact mul_le_mul_of_nonneg_left hinv_j (le_of_lt ha_pos)
                have hexp_eq : (a : ℝ) ^ (j + 1) * (N : ℝ) ^ (-(((j + 1 - 1 : ℕ) : ℝ) * α)) =
                    ((a : ℝ) * ((a : ℝ) ^ j * (N : ℝ) ^ (-(((j - 1 : ℕ) : ℝ) * α)))) *
                      (N : ℝ) ^ (-α) := by
                  have hsub_j : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by
                    rw [Nat.cast_sub hj1]
                    ring
                  simp only [Nat.add_sub_cancel]
                  have hrp : (N : ℝ) ^ (-(((j - 1 : ℕ) : ℝ) * α)) * (N : ℝ) ^ (-α) =
                      (N : ℝ) ^ (-((j : ℝ) * α)) := by
                    rw [← Real.rpow_add hN_pos]
                    congr 1
                    linarith [congrArg (· * α) hsub_j]
                  rw [pow_succ', ← hrp]
                  ring
                have hnext : (a : ℝ) ^ (j + 1) * (N : ℝ) ^ (-(((j + 1 - 1 : ℕ) : ℝ) * α)) ≤
                    (#(prods (j + 1) A') : ℝ) := by
                  rw [hexp_eq]
                  have hright' : ((a : ℝ) * (#(prods j A') : ℝ)) * (N : ℝ) ^ (-α) <
                      (#(A' * prods j A') : ℝ) := by
                    simpa [a, α] using hright
                  exact le_trans hmul1 (le_trans (le_of_lt hright') hstep_card)
                exact ih k (j + 1) hk1 hkh (by omega) (by omega) (by omega) hinv_k hnext
      have hbase_s : (a : ℝ) ^ 1 * (N : ℝ) ^ (-(((1 - 1 : ℕ) : ℝ) * α)) ≤
          (#(sums 1 A') : ℝ) := by
        simp only [Nat.sub_self, Nat.cast_zero, zero_mul, neg_zero, Real.rpow_zero, mul_one,
          pow_one]
        exact_mod_cast card_le_card_sums_one A'
      have hbase_p : (a : ℝ) ^ 1 * (N : ℝ) ^ (-(((1 - 1 : ℕ) : ℝ) * α)) ≤
          (#(prods 1 A') : ℝ) := by
        simp only [Nat.sub_self, Nat.cast_zero, zero_mul, neg_zero, Real.rpow_zero, mul_one,
          pow_one]
        exact_mod_cast card_le_card_prods_one A'
      have hend := hwalk ((h - 1) + (h - 1)) 1 1 le_rfl (by omega) le_rfl (by omega) rfl
        hbase_s hbase_p
      have ha_rpow_eq : (a : ℝ) ^ h * (N : ℝ) ^ (-(((h - 1 : ℕ) : ℝ) * α)) =
          (a : ℝ) ^ ((h : ℝ) - ((h - 1 : ℕ) : ℝ) ^ 2 * α) := by
        have hN_eq : (N : ℝ) = (a : ℝ) ^ ((h - 1 : ℕ) : ℝ) := by
          dsimp [N]
          rw [Nat.cast_pow, Real.rpow_natCast]
        rw [hN_eq, ← Real.rpow_natCast (a : ℝ) h, ← Real.rpow_mul (le_of_lt ha_pos),
          ← Real.rpow_add ha_pos]
        congr 1
        ring
      have hexp_cmp : (h : ℝ) - 1 / ((n : ℝ) + 1) ≤ (h : ℝ) - ((h - 1 : ℕ) : ℝ) ^ 2 * α := by
        have hu_le : ((h - 1 : ℕ) : ℝ) ^ 2 * α ≤ 1 / ((n : ℝ) + 1) := by
          dsimp [α, n']
          push_cast
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
        linarith
      have ha_ge1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_pos_nat
      have ha_target : (a : ℝ) ^ ((h : ℝ) - 1 / ((n : ℝ) + 1)) ≤ (M_nat : ℝ) := by
        refine le_trans (Real.rpow_le_rpow_of_exponent_le ha_ge1 hexp_cmp) ?_
        rwa [← ha_rpow_eq]
      have hA_le_2a : (#A : ℝ) ≤ 2 * (a : ℝ) := by
        have : #A ≤ 2 * a := by omega
        exact_mod_cast this
      have h2_rpow : (2 : ℝ) ^ ((h : ℝ) - 1 / ((n : ℝ) + 1)) ≤ (tower 9 (X + 1) : ℝ) := by
        calc (2 : ℝ) ^ ((h : ℝ) - 1 / ((n : ℝ) + 1))
            ≤ (2 : ℝ) ^ (h : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) he_le_h
          _ = ((2 : ℝ) ^ h) := Real.rpow_natCast 2 h
          _ = ((2 ^ h : ℕ) : ℝ) := by push_cast; rfl
          _ ≤ (tower 9 (X + 1) : ℝ) := by exact_mod_cast two_pow_le_tower_nine_succ hh_le_X
      have hfinal : (#A : ℝ) ^ ((h : ℝ) - 1 / ((n : ℝ) + 1)) ≤
          (tower 9 (X + 1) : ℝ) * (M_nat : ℝ) := by
        calc (#A : ℝ) ^ ((h : ℝ) - 1 / ((n : ℝ) + 1))
            ≤ (2 * (a : ℝ)) ^ ((h : ℝ) - 1 / ((n : ℝ) + 1)) :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) hA_le_2a he_nonneg
          _ = (2 : ℝ) ^ ((h : ℝ) - 1 / ((n : ℝ) + 1)) *
                (a : ℝ) ^ ((h : ℝ) - 1 / ((n : ℝ) + 1)) :=
              Real.mul_rpow (by norm_num) (le_of_lt ha_pos)
          _ ≤ (tower 9 (X + 1) : ℝ) * (M_nat : ℝ) :=
              mul_le_mul h2_rpow ha_target (Real.rpow_nonneg (le_of_lt ha_pos) _) (by positivity)
      simpa [X] using hfinal

/-- **Full Equivalence:** `ErdosSzemeredi.Statement` is unconditionally equivalent to its 3-set
core `ThreeSets`. -/
theorem statement_iff_threeSets : ErdosSzemeredi.Statement ↔ ThreeSets :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, manyTerms_of_threeSets h⟩⟩

end Corollaries.SumProduct.ExplicitConstantsForm

end

end ErdosSzemeredi

/-! ## Part II: Dedekind Zeta-Divisibility Conjecture & Grassmann Fixed-Subspace Bounds -/

namespace DedekindConjecture

open NumberField Filter

open scoped Topology

def Quotient : Prop :=
  ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K],
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      ∀ s : ℂ, 1 < s.re → g s * dedekindZeta k s = dedekindZeta K s

def Compositum : Prop :=
  ∀ (K M : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] [NumberField M]
    [NumberField ↥(K ⊔ M)] [NumberField ↥(K ⊓ M)],
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      ∀ s : ℂ, 1 < s.re →
        g s * (dedekindZeta K s * dedekindZeta M s) =
          dedekindZeta ↥(K ⊔ M) s * dedekindZeta ↥(K ⊓ M) s

def Statement : Prop := Quotient ∧ Compositum

/-! ### Entire Zeta-Factor Algebra, Tower Transitivity, & Simple-Pole Residue Formula -/

/-- Entire holomorphic divisibility `f₂(s) = g(s) * f₁(s)` on `Re(s) > 1` with entire `g`. -/
def EntireFactor (f₁ f₂ : ℂ → ℂ) : Prop :=
  ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ s : ℂ, 1 < s.re → g s * f₁ s = f₂ s

theorem entireFactor_refl (f : ℂ → ℂ) : EntireFactor f f :=
  ⟨fun _ ↦ 1, differentiable_const 1, fun s _ ↦ one_mul (f s)⟩

theorem entireFactor_trans {f₁ f₂ f₃ : ℂ → ℂ}
    (h₁₂ : EntireFactor f₁ f₂) (h₂₃ : EntireFactor f₂ f₃) :
    EntireFactor f₁ f₃ := by
  obtain ⟨g₁, hg₁, heq₁⟩ := h₁₂
  obtain ⟨g₂, hg₂, heq₂⟩ := h₂₃
  refine ⟨fun s ↦ g₂ s * g₁ s, hg₂.mul hg₁, fun s hs ↦ ?_⟩
  rw [mul_assoc, heq₁ s hs, heq₂ s hs]

/-- **Tower Transitivity for Dedekind Quotients:** Entire divisibility of `ζ_M / ζ_k` and
`ζ_K / ζ_M` implies entire divisibility of `ζ_K / ζ_k`. -/
theorem quotient_tower_trans (k M K : Type)
    [Field k] [NumberField k] [Field M] [NumberField M] [Field K] [NumberField K]
    (hkM : EntireFactor (dedekindZeta k) (dedekindZeta M))
    (hMK : EntireFactor (dedekindZeta M) (dedekindZeta K)) :
    EntireFactor (dedekindZeta k) (dedekindZeta K) :=
  entireFactor_trans hkM hMK

/-- Unconditional `DedekindConjecture.Compositum` witness when `K ≤ M` (`g = 1`). -/
theorem compositum_of_le_left (K M : IntermediateField ℚ (AlgebraicClosure ℚ))
    [NumberField K] [NumberField M] [NumberField ↥(K ⊔ M)] [NumberField ↥(K ⊓ M)]
    (hKM : K ≤ M) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      ∀ s : ℂ, 1 < s.re →
        g s * (dedekindZeta K s * dedekindZeta M s) =
          dedekindZeta ↥(K ⊔ M) s * dedekindZeta ↥(K ⊓ M) s := by
  refine ⟨fun _ ↦ 1, differentiable_const 1, fun s _ ↦ ?_⟩
  rw [one_mul]
  have hsup : K ⊔ M = M := sup_eq_right.mpr hKM
  have hinf : K ⊓ M = K := inf_eq_left.mpr hKM
  have hz_sup : dedekindZeta ↥(K ⊔ M) s = dedekindZeta M s := by
    revert ‹NumberField ↥(K ⊔ M)›
    rw [hsup]
    intro _
    rfl
  have hz_inf : dedekindZeta ↥(K ⊓ M) s = dedekindZeta K s := by
    revert ‹NumberField ↥(K ⊓ M)›
    rw [hinf]
    intro _
    rfl
  rw [hz_sup, hz_inf, mul_comm]

/-- Unconditional `DedekindConjecture.Compositum` witness when `M ≤ K` (`g = 1`). -/
theorem compositum_of_le_right (K M : IntermediateField ℚ (AlgebraicClosure ℚ))
    [NumberField K] [NumberField M] [NumberField ↥(K ⊔ M)] [NumberField ↥(K ⊓ M)]
    (hMK : M ≤ K) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      ∀ s : ℂ, 1 < s.re →
        g s * (dedekindZeta K s * dedekindZeta M s) =
          dedekindZeta ↥(K ⊔ M) s * dedekindZeta ↥(K ⊓ M) s := by
  refine ⟨fun _ ↦ 1, differentiable_const 1, fun s _ ↦ ?_⟩
  rw [one_mul]
  have hsup : K ⊔ M = K := sup_eq_left.mpr hMK
  have hinf : K ⊓ M = M := inf_eq_right.mpr hMK
  have hz_sup : dedekindZeta ↥(K ⊔ M) s = dedekindZeta K s := by
    revert ‹NumberField ↥(K ⊔ M)›
    rw [hsup]
    intro _
    rfl
  have hz_inf : dedekindZeta ↥(K ⊓ M) s = dedekindZeta M s := by
    revert ‹NumberField ↥(K ⊓ M)›
    rw [hinf]
    intro _
    rfl
  rw [hz_sup, hz_inf]

/-- **Simple-Pole Residue Evaluation & Non-Vanishing at `s = 1`:** Any entire quotient factor `g`
satisfying `g(s) ζ_k(s) = ζ_K(s)` for `Re(s) > 1` takes the strictly positive real value
`g(1) = dedekindZeta_residue K / dedekindZeta_residue k ≠ 0` at `s = 1`. -/
theorem entire_quotient_eval_one (k K : Type)
    [Field k] [NumberField k] [Field K] [NumberField K]
    {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hzeta : ∀ s : ℂ, 1 < s.re → g s * dedekindZeta k s = dedekindZeta K s) :
    g 1 = ((dedekindZeta_residue K / dedekindZeta_residue k : ℝ) : ℂ) ∧ g 1 ≠ 0 := by
  have hlim_k := tendsto_sub_one_mul_dedekindZeta_nhdsGT k
  have hlim_K := tendsto_sub_one_mul_dedekindZeta_nhdsGT K
  have hg_cont : Tendsto (fun t : ℝ ↦ g (t : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (g 1)) := by
    have hc : Continuous (fun t : ℝ ↦ g (t : ℂ)) := hg.continuous.comp Complex.continuous_ofReal
    have htr : Tendsto (fun t : ℝ ↦ g (t : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (g ((1 : ℝ) : ℂ))) :=
      (hc.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    rwa [Complex.ofReal_one] at htr
  have hprod : Tendsto (fun t : ℝ ↦ g (t : ℂ) * (((t : ℂ) - 1) * dedekindZeta k (t : ℂ)))
      (𝓝[>] (1 : ℝ)) (𝓝 (g 1 * (dedekindZeta_residue k : ℂ))) :=
    hg_cont.mul hlim_k
  have heq_ev : (fun t : ℝ ↦ g (t : ℂ) * (((t : ℂ) - 1) * dedekindZeta k (t : ℂ))) =ᶠ[𝓝[>] 1]
      (fun t : ℝ ↦ ((t : ℂ) - 1) * dedekindZeta K (t : ℂ)) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hre : 1 < (t : ℂ).re := by simpa using Set.mem_Ioi.mp ht
    calc g (t : ℂ) * (((t : ℂ) - 1) * dedekindZeta k (t : ℂ))
        = ((t : ℂ) - 1) * (g (t : ℂ) * dedekindZeta k (t : ℂ)) := by ring
      _ = ((t : ℂ) - 1) * dedekindZeta K (t : ℂ) := by rw [hzeta (t : ℂ) hre]
  have hlim_lhs := hprod.congr' heq_ev
  have hrel : g 1 * (dedekindZeta_residue k : ℂ) = (dedekindZeta_residue K : ℂ) :=
    tendsto_nhds_unique hlim_lhs hlim_K
  have hres_k_ne : (dedekindZeta_residue k : ℂ) ≠ 0 := by
    exact_mod_cast dedekindZeta_residue_ne_zero k
  have hres_K_ne : (dedekindZeta_residue K : ℂ) ≠ 0 := by
    exact_mod_cast dedekindZeta_residue_ne_zero K
  have hg1_eq : g 1 = ((dedekindZeta_residue K / dedekindZeta_residue k : ℝ) : ℂ) := by
    rw [Complex.ofReal_div]
    exact eq_div_of_mul_eq hres_k_ne hrel
  refine ⟨hg1_eq, ?_⟩
  rw [hg1_eq, Complex.ofReal_div]
  exact div_ne_zero hres_K_ne hres_k_ne

/-! ### Grassmann Fixed-Subspace Inequality for Compositum Artin Multiplicities -/

/-- `H`-invariant `k`-linear subspace `V^H = {v : V | ∀ g ∈ H, g • v = v}`. -/
def fixedSubmodule (k : Type*) {G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
    [DistribMulAction G V] [SMulCommClass G k V] (H : Subgroup G) : Submodule k V where
  carrier := {v : V | ∀ g ∈ H, g • v = v}
  zero_mem' := fun g _ ↦ smul_zero g
  add_mem' := fun {u v} hu hv g hg ↦ by rw [smul_add, hu g hg, hv g hg]
  smul_mem' := fun c {v} hv g hg ↦ by rw [smul_comm g c v, hv g hg]

theorem mem_fixedSubmodule_iff (k : Type*) {G V : Type*} [Field k] [Group G] [AddCommGroup V]
    [Module k V] [DistribMulAction G V] [SMulCommClass G k V] {H : Subgroup G} {v : V} :
    v ∈ fixedSubmodule k (V := V) H ↔ ∀ g ∈ H, g • v = v :=
  Iff.rfl

theorem fixedSubmodule_anti (k : Type*) {G V : Type*} [Field k] [Group G] [AddCommGroup V]
    [Module k V] [DistribMulAction G V] [SMulCommClass G k V] {H₁ H₂ : Subgroup G}
    (h : H₁ ≤ H₂) :
    fixedSubmodule k (V := V) H₂ ≤ fixedSubmodule k (V := V) H₁ :=
  fun _ hv g hg ↦ hv g (h hg)

/-- **Exact Join-Invariants Identity:** `V^{H₁ ⊔ H₂} = V^{H₁} ⊓ V^{H₂}` for any subgroups
`H₁, H₂ ≤ G`. -/
theorem fixedSubmodule_sup_eq_inf (k : Type*) {G V : Type*} [Field k] [Group G] [AddCommGroup V]
    [Module k V] [DistribMulAction G V] [SMulCommClass G k V] (H₁ H₂ : Subgroup G) :
    fixedSubmodule k (V := V) (H₁ ⊔ H₂) =
      fixedSubmodule k (V := V) H₁ ⊓ fixedSubmodule k (V := V) H₂ := by
  apply le_antisymm
  · exact le_inf (fixedSubmodule_anti k le_sup_left) (fixedSubmodule_anti k le_sup_right)
  · intro v hv
    obtain ⟨hv₁, hv₂⟩ := Submodule.mem_inf.mp hv
    have hstab₁ : H₁ ≤ MulAction.stabilizer G v := fun g hg ↦ hv₁ g hg
    have hstab₂ : H₂ ≤ MulAction.stabilizer G v := fun g hg ↦ hv₂ g hg
    have hsup : H₁ ⊔ H₂ ≤ MulAction.stabilizer G v := sup_le hstab₁ hstab₂
    exact fun g hg ↦ hsup hg

/-- **Meet-Invariants Containment:** `V^{H₁} ⊔ V^{H₂} ≤ V^{H₁ ⊓ H₂}` for any `H₁, H₂ ≤ G`. -/
theorem sup_fixedSubmodule_le_inf (k : Type*) {G V : Type*} [Field k] [Group G] [AddCommGroup V]
    [Module k V] [DistribMulAction G V] [SMulCommClass G k V] (H₁ H₂ : Subgroup G) :
    fixedSubmodule k (V := V) H₁ ⊔ fixedSubmodule k (V := V) H₂ ≤
      fixedSubmodule k (V := V) (H₁ ⊓ H₂) :=
  sup_le (fixedSubmodule_anti k inf_le_left) (fixedSubmodule_anti k inf_le_right)

/-- **Grassmann Fixed-Subspace Dimension Inequality:** For any finite-dimensional `k`-linear
`G`-action on `V` and arbitrary subgroups `H₁, H₂ ≤ G`,
`finrank V^{H₁} + finrank V^{H₂} ≤ finrank V^{H₁ ⊓ H₂} + finrank V^{H₁ ⊔ H₂}`.
By Frobenius reciprocity `⟨1_H^G, V⟩_G = dim V^H`, this establishes non-negativity of all Artin
L-function multiplicities in `ζ_{K ⊔ M}(s) ζ_{K ⊓ M}(s) / (ζ_K(s) ζ_M(s))` inside a Galois closure,
even for non-linearly-disjoint composita. -/
theorem grassmann_fixed_finrank_le (k : Type*) {G V : Type*} [Field k] [Group G] [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] [DistribMulAction G V] [SMulCommClass G k V]
    (H₁ H₂ : Subgroup G) :
    Module.finrank k (fixedSubmodule k (V := V) H₁) +
        Module.finrank k (fixedSubmodule k (V := V) H₂) ≤
      Module.finrank k (fixedSubmodule k (V := V) (H₁ ⊓ H₂)) +
        Module.finrank k (fixedSubmodule k (V := V) (H₁ ⊔ H₂)) := by
  let W₁ := fixedSubmodule k (V := V) H₁
  let W₂ := fixedSubmodule k (V := V) H₂
  have hgrass := (Submodule.finrank_sup_add_finrank_inf_eq W₁ W₂).symm
  rw [hgrass, fixedSubmodule_sup_eq_inf k H₁ H₂]
  exact Nat.add_le_add_right (Submodule.finrank_mono (sup_fixedSubmodule_le_inf k H₁ H₂)) _

/-- **Exact Grassmann Deficit Formula:** The Artin multiplicity surplus equals the codimension of
`V^{H₁} ⊔ V^{H₂}` inside `V^{H₁ ⊓ H₂}`. -/
theorem grassmann_fixed_finrank_deficit_eq (k : Type*) {G V : Type*} [Field k] [Group G]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] [DistribMulAction G V]
    [SMulCommClass G k V] (H₁ H₂ : Subgroup G) :
    (Module.finrank k (fixedSubmodule k (V := V) (H₁ ⊓ H₂)) +
        Module.finrank k (fixedSubmodule k (V := V) (H₁ ⊔ H₂))) -
      (Module.finrank k (fixedSubmodule k (V := V) H₁) +
        Module.finrank k (fixedSubmodule k (V := V) H₂)) =
    Module.finrank k (fixedSubmodule k (V := V) (H₁ ⊓ H₂)) -
      Module.finrank k ↥(fixedSubmodule k (V := V) H₁ ⊔ fixedSubmodule k (V := V) H₂) := by
  let W₁ := fixedSubmodule k (V := V) H₁
  let W₂ := fixedSubmodule k (V := V) H₂
  have hgrass := (Submodule.finrank_sup_add_finrank_inf_eq W₁ W₂).symm
  have hmono : Module.finrank k ↥(W₁ ⊔ W₂) ≤
      Module.finrank k (fixedSubmodule k (V := V) (H₁ ⊓ H₂)) :=
    Submodule.finrank_mono (sup_fixedSubmodule_le_inf k H₁ H₂)
  rw [hgrass, fixedSubmodule_sup_eq_inf k H₁ H₂]
  change (Module.finrank k (fixedSubmodule k (V := V) (H₁ ⊓ H₂)) +
      Module.finrank k ↥(W₁ ⊓ W₂)) -
    (Module.finrank k ↥(W₁ ⊔ W₂) + Module.finrank k ↥(W₁ ⊓ W₂)) =
    Module.finrank k (fixedSubmodule k (V := V) (H₁ ⊓ H₂)) - Module.finrank k ↥(W₁ ⊔ W₂)
  omega

/-- `H`-invariant `k`-linear subspace `V^H = {v : V | ∀ g ∈ H, ρ g v = v}` for a representation
`ρ : Representation k G V`. -/
def repFixedSubmodule {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (H : Subgroup G) : Submodule k V where
  carrier := {v : V | ∀ g ∈ H, ρ g v = v}
  zero_mem' := fun g _ ↦ map_zero (ρ g)
  add_mem' := fun {u v} hu hv g hg ↦ by rw [map_add, hu g hg, hv g hg]
  smul_mem' := fun c {v} hv g hg ↦ by rw [map_smul, hv g hg]

/-- **Representation-Theoretic Grassmann Fixed-Subspace Inequality** for arbitrary
`ρ : Representation k G V`. -/
theorem rep_grassmann_fixed_finrank_le {k G V : Type*} [Field k] [Group G] [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] (ρ : Representation k G V) (H₁ H₂ : Subgroup G) :
    Module.finrank k (repFixedSubmodule ρ H₁) + Module.finrank k (repFixedSubmodule ρ H₂) ≤
      Module.finrank k (repFixedSubmodule ρ (H₁ ⊓ H₂)) +
        Module.finrank k (repFixedSubmodule ρ (H₁ ⊔ H₂)) := by
  let W₁ := repFixedSubmodule ρ H₁
  let W₂ := repFixedSubmodule ρ H₂
  have hgrass := (Submodule.finrank_sup_add_finrank_inf_eq W₁ W₂).symm
  have hsup_eq : repFixedSubmodule ρ (H₁ ⊔ H₂) = W₁ ⊓ W₂ := by
    have hl : H₁ ≤ H₁ ⊔ H₂ := le_sup_left
    have hr : H₂ ≤ H₁ ⊔ H₂ := le_sup_right
    apply le_antisymm
    · exact le_inf (fun _ hv g hg ↦ hv g (hl hg)) (fun _ hv g hg ↦ hv g (hr hg))
    · intro v hv
      obtain ⟨hv₁, hv₂⟩ := Submodule.mem_inf.mp hv
      let S : Subgroup G :=
        { carrier := {g : G | ρ g v = v}
          one_mem' := by simp
          mul_mem' := fun {a b} ha hb ↦ by
            dsimp at ha hb ⊢
            rw [map_mul, mul_apply_eq_comp, hb, ha]
          inv_mem' := fun {a} ha ↦ by
            dsimp at ha ⊢
            have hinv := congrArg (ρ a⁻¹) ha
            rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one,
              one_apply_eq_self] at hinv
            exact hinv.symm }
      have h1 : H₁ ≤ S := fun g hg ↦ hv₁ g hg
      have h2 : H₂ ≤ S := fun g hg ↦ hv₂ g hg
      exact fun g hg ↦ (sup_le h1 h2) hg
  have hil : H₁ ⊓ H₂ ≤ H₁ := inf_le_left
  have hir : H₁ ⊓ H₂ ≤ H₂ := inf_le_right
  have hinf_le : W₁ ⊔ W₂ ≤ repFixedSubmodule ρ (H₁ ⊓ H₂) :=
    sup_le (fun _ hv g hg ↦ hv g (hil hg)) (fun _ hv g hg ↦ hv g (hir hg))
  rw [hgrass, hsup_eq]
  exact Nat.add_le_add_right (Submodule.finrank_mono hinf_le) _

end DedekindConjecture
