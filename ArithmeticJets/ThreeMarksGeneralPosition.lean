/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Arbitrary-Dimension Three-Mark Edge-Form General Position (Closing the Global Determinant Gap)

This module gives a complete, graph-free algebraic proof in Lean 4 of Lemma 3.2 and Theorem 3.1 of
`docs/ThreeMarks.pdf` (`Jet-frontiers.tex` §3) across **every dimension `n ≥ 1`**, closing the
global determinant formalization gap noted in `docs/ThreeMarks.pdf`:

1. **Rectangular Cauchy–Binet & Bidiagonal Minor Theorem (`det_mul_rect`, `bidiag_minor_det`)**:
   Proves rectangular Cauchy–Binet for `(m × n) · (n × m)` matrices over any commutative ring and
   evaluates every maximal minor of `(1 + X)`-multiplication `T_{r, u} = 1_{u ∈ {r - 1, r}}`
   to `0` or `1` via a 4-line `omega` contradiction at the least moved index.
2. **Universal Total Nonnegativity & Strict Positivity (`edgeSubmatrix_det_nonneg`,
   `edgeSubmatrix_det_pos`)**:
   Proves by 1-step `(1 + X)` degree induction (`n - 1 → n`) that every `m × m` Type-`B`/Type-`C`
   binomial submatrix has `det ≥ 0` universally, and `det ≥ 1` whenever the `X, Y, Z` contact-count
   bounds hold.
3. **Full `(n + 1) × (n + 1)` Edge-Form Independence & Odd-Dimensional `2^r` Radical Arrangements
   (`edgeFormMatrix_det_ne_zero`, `odd_radical_arrangement_det_ne_zero`)**:
   Eliminates pure-monomial columns by cofactor expansion to prove `det ≠ 0` (over `ℤ` and `ℚ`)
   for any `n + 1` distinct degree-`n` edge forms satisfying `# {F : W^t ∣ F} ≤ n + 1 - t`, and
   deduces that **all `2^r` three-mark radical hyperplane arrangements of `q = 3r + 3` hyperplanes
   in `ℙ^(2r + 1)` are in general position for every `r : ℕ`**.
-/

@[expose] public section

namespace ArithmeticJets.ThreeMarksGeneralPosition

open scoped BigOperators Polynomial

/-! ## Section 1: Rectangular Cauchy–Binet & Lower-Bidiagonal Minor Evaluation -/

/-- Single-nonzero-entry column cofactor lemma: if column `j₀` of `A` equals `1` at `i₀` and `0`
elsewhere, then `A.det = (-1)^(i₀ + j₀) * (A.submatrix i₀.succAbove j₀.succAbove).det`. -/
theorem det_single_one_col {R : Type*} [CommRing R] {k : ℕ}
    (A : Matrix (Fin (k + 1)) (Fin (k + 1)) R) (i₀ j₀ : Fin (k + 1))
    (h1 : A i₀ j₀ = 1) (h0 : ∀ i : Fin (k + 1), i ≠ i₀ → A i j₀ = 0) :
    A.det = (-1 : R) ^ ((i₀ : ℕ) + (j₀ : ℕ)) *
      (A.submatrix i₀.succAbove j₀.succAbove).det := by
  rw [Matrix.det_succ_column A j₀, Finset.sum_eq_single i₀]
  · rw [h1, mul_one]
  · intro i _ hne
    rw [h0 i hne, mul_zero, zero_mul]
  · intro hnotmem
    exact False.elim (hnotmem (Finset.mem_univ i₀))

lemma det_mul_noninjective_zero {R : Type*} [CommRing R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin n) (Fin m) R)
    {p : Fin m → Fin n} (hp : ¬ Function.Injective p) :
    (∑ σ : Equiv.Perm (Fin m),
      (Equiv.Perm.sign σ : R) * ∏ i : Fin m, A (σ i) (p i) * B (p i) i) = 0 := by
  unfold Function.Injective at hp
  push Not at hp
  obtain ⟨i, j, hpij, hij⟩ := hp
  refine Finset.sum_involution (fun σ _ ↦ σ * Equiv.swap i j) ?_ ?_ ?_ ?_
  · intro σ _
    have hprod : (∏ x : Fin m, A (σ x) (p x)) =
        ∏ x : Fin m, A ((σ * Equiv.swap i j) x) (p x) :=
      Fintype.prod_equiv (Equiv.swap i j) _ _ fun x ↦ by
        simp [Equiv.Perm.mul_apply, Equiv.apply_swap_eq_self hpij]
    simp only [Finset.prod_mul_distrib]
    rw [← hprod, map_mul, Equiv.Perm.sign_swap hij]
    push_cast
    ring
  · intro σ _ _ hmul
    exact hij (Equiv.swap_eq_refl_iff.mp (mul_left_cancel (hmul.trans (mul_one σ).symm)))
  · intro _ _
    exact Finset.mem_univ _
  · intro σ _
    ext x
    simp

/-- **Rectangular Cauchy–Binet Formula:** For `A : Matrix (Fin m) (Fin n) R` and
`B : Matrix (Fin n) (Fin m) R`, `(A * B).det` is the sum over all `m`-subsets `S ⊆ Fin n` of
`(A.submatrix id e_S).det * (B.submatrix e_S id).det`. -/
theorem det_mul_rect {R : Type*} [CommRing R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin n) (Fin m) R) :
    (A * B).det =
      ∑ S ∈ ((Finset.univ : Finset (Fin n)).powersetCard m).attach,
        (A.submatrix id (S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2)).det *
          (B.submatrix (S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2) id).det := by
  classical
  have hexpand : (A * B).det =
      ∑ p : Fin m → Fin n, ∑ σ : Equiv.Perm (Fin m),
        (Equiv.Perm.sign σ : R) * ∏ i : Fin m, A (σ i) (p i) * B (p i) i := by
    simp only [Matrix.det_apply', Matrix.mul_apply, Finset.prod_univ_sum, Finset.mul_sum,
      Fintype.piFinset_univ]
    rw [Finset.sum_comm]
  rw [hexpand]
  let injSet : Finset (Fin m → Fin n) :=
    Finset.univ.filter fun p : Fin m → Fin n ↦ Function.Injective p
  have hfilter : (∑ p : Fin m → Fin n, ∑ σ : Equiv.Perm (Fin m),
        (Equiv.Perm.sign σ : R) * ∏ i : Fin m, A (σ i) (p i) * B (p i) i) =
      ∑ p ∈ injSet, ∑ σ : Equiv.Perm (Fin m),
        (Equiv.Perm.sign σ : R) * ∏ i : Fin m, A (σ i) (p i) * B (p i) i := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun p _ hnot ↦ ?_
    have hp : ¬ Function.Injective p := by
      simpa [injSet] using hnot
    exact det_mul_noninjective_zero A B hp
  rw [hfilter]
  have hpart : (∑ p ∈ injSet, ∑ σ : Equiv.Perm (Fin m),
        (Equiv.Perm.sign σ : R) * ∏ i : Fin m, A (σ i) (p i) * B (p i) i) =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
        ∑ p ∈ injSet with Finset.univ.image p = S,
          ∑ σ : Equiv.Perm (Fin m),
            (Equiv.Perm.sign σ : R) * ∏ i : Fin m, A (σ i) (p i) * B (p i) i := by
    symm
    refine Finset.sum_fiberwise_of_maps_to (fun p hp ↦ ?_) _
    have hinj : Function.Injective p := (Finset.mem_filter.mp hp).2
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, by rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]⟩
  rw [hpart, ← Finset.sum_attach ((Finset.univ : Finset (Fin n)).powersetCard m)]
  refine Finset.sum_congr rfl fun ⟨S, hS⟩ _ ↦ ?_
  have hcard : S.card = m := (Finset.mem_powersetCard.mp hS).2
  let e : Fin m ↪o Fin n := S.orderEmbOfFin hcard
  have he_range : Finset.univ.image e = S := by
    ext x
    simp [e]
  have hbij : (∑ p ∈ injSet with Finset.univ.image p = S,
        ∑ σ : Equiv.Perm (Fin m),
          (Equiv.Perm.sign σ : R) * ∏ i : Fin m, A (σ i) (p i) * B (p i) i) =
      ∑ τ : Equiv.Perm (Fin m),
        ∑ σ : Equiv.Perm (Fin m),
          (Equiv.Perm.sign σ : R) * ∏ i : Fin m, A (σ i) (e (τ i)) * B (e (τ i)) i := by
    symm
    refine Finset.sum_bij (fun (τ : Equiv.Perm (Fin m)) _ ↦ fun i ↦ e (τ i)) ?_ ?_ ?_ ?_
    · intro τ _
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.injective.comp τ.injective⟩, ?_⟩
      have himg : (Finset.univ.image fun i ↦ e (τ i)) = Finset.univ.image e := by
        ext z
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨i, hi⟩ ↦ ⟨τ i, hi⟩, fun ⟨j, hj⟩ ↦ ⟨τ.symm j, by simp [hj]⟩⟩
      exact himg.trans he_range
    · intro τ₁ _ τ₂ _ hfun
      exact Equiv.ext fun i ↦ e.injective (congrFun hfun i)
    · intro p hp
      obtain ⟨hp_inj0, hp_img⟩ := Finset.mem_filter.mp hp
      have hp_inj : Function.Injective p := (Finset.mem_filter.mp hp_inj0).2
      have hmem_e : ∀ i : Fin m, ∃ j : Fin m, e j = p i := by
        intro i
        have hpi : p i ∈ Finset.univ.image e := by
          rw [he_range, ← hp_img]
          exact Finset.mem_image_of_mem p (Finset.mem_univ i)
        simpa using hpi
      choose g hg using hmem_e
      have hg_inj : Function.Injective g := fun i₁ i₂ hgi ↦
        hp_inj (by rw [← hg i₁, ← hg i₂, hgi])
      let τ : Equiv.Perm (Fin m) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
      refine ⟨τ, Finset.mem_univ _, ?_⟩
      funext i
      exact hg i
    · intro _ _
      rfl
  rw [hbij]
  have hdetAB :
      (A.submatrix id e).det * (B.submatrix e id).det =
        ∑ τ : Equiv.Perm (Fin m), ∑ ρ : Equiv.Perm (Fin m),
          ((Equiv.Perm.sign ρ : R) * ∏ j : Fin m, A (ρ j) (e j)) *
            ((Equiv.Perm.sign τ : R) * ∏ i : Fin m, B (e (τ i)) i) := by
    simp only [Matrix.det_apply', Matrix.submatrix_apply, id_eq, Finset.sum_mul, Finset.mul_sum]
  change _ = (A.submatrix id e).det * (B.submatrix e id).det
  rw [hdetAB]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  refine (Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun ρ ↦ ?_).symm
  have hprodA : (∏ i : Fin m, A ((ρ * τ) i) (e (τ i))) = ∏ j : Fin m, A (ρ j) (e j) := by
    simp only [Equiv.Perm.mul_apply]
    exact Equiv.prod_comp τ fun j ↦ A (ρ j) (e j)
  simp only [Equiv.coe_mulRight, Finset.prod_mul_distrib, hprodA, map_mul, Units.val_mul,
    Int.cast_mul]
  ring

/-- **Bidiagonal Minor Theorem:** For strictly increasing row indices `y : Fin m → ℕ` and column
indices `u : Fin m → ℕ`, the `m × m` minor of `T_{r, s} = 1_{s ∈ {r - 1, r}}` equals `1` if
`u k ≤ y k ≤ u k + 1` for all `k`, and `0` otherwise. -/
theorem bidiag_minor_det {m : ℕ} (y u : Fin m → ℕ)
    (hy : StrictMono y) (hu : StrictMono u) :
    (Matrix.of fun r k : Fin m ↦
      if u k = y r ∨ u k + 1 = y r then (1 : ℤ) else 0).det =
      if ∀ k : Fin m, u k ≤ y k ∧ y k ≤ u k + 1 then 1 else 0 := by
  rw [Matrix.det_apply', Finset.sum_eq_single (1 : Equiv.Perm (Fin m))]
  · simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.coe_one,
      id_eq, Matrix.of_apply]
    split_ifs with hall
    · apply Finset.prod_eq_one
      intro k _
      have hk := hall k
      have hor : u k = y k ∨ u k + 1 = y k := by omega
      simp only [hor, ↓reduceIte]
    · push Not at hall
      obtain ⟨k₀, hk₀⟩ := hall
      refine Finset.prod_eq_zero (Finset.mem_univ k₀) ?_
      have hnor : ¬ (u k₀ = y k₀ ∨ u k₀ + 1 = y k₀) := by omega
      simp only [hnor, ↓reduceIte]
  · intro σ _ hσ1
    have hnonempty : (Finset.univ.filter fun k : Fin m ↦ σ k ≠ k).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hσ1
      refine Equiv.ext fun k ↦ ?_
      by_contra hne
      have : k ∈ (∅ : Finset (Fin m)) := by
        rw [← hempty]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩
      simp at this
    let moved := Finset.univ.filter fun k : Fin m ↦ σ k ≠ k
    let k := moved.min' hnonempty
    have hk_moved : σ k ≠ k := (Finset.mem_filter.mp (Finset.min'_mem moved hnonempty)).2
    have hk_min : ∀ j : Fin m, j < k → σ j = j := by
      intro j hj
      by_contra hne
      have hj_mem : j ∈ moved := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
      exact not_le_of_gt hj (Finset.min'_le moved j hj_mem)
    have hk_lt_σk : k < σ k := by
      rcases lt_trichotomy k (σ k) with hlt | heq | hgt
      · exact hlt
      · exact False.elim (hk_moved heq.symm)
      · exact False.elim (hk_moved (σ.injective (hk_min (σ k) hgt)))
    let k' := σ.symm k
    have hσk' : σ k' = k := Equiv.apply_symm_apply σ k
    have hk_lt_k' : k < k' := by
      rcases lt_trichotomy k k' with hlt | heq | hgt
      · exact hlt
      · exact False.elim (hk_moved (heq ▸ hσk'))
      · have hfix : σ k' = k' := hk_min k' hgt
        have hkk' : k = k' := hσk'.symm.trans hfix
        exact False.elim (hk_moved (hkk' ▸ hσk'))
    have hy_lt : y k < y (σ k) := hy hk_lt_σk
    have hu_lt : u k < u k' := hu hk_lt_k'
    suffices hzero : (∏ i : Fin m,
        (if u i = y (σ i) ∨ u i + 1 = y (σ i) then (1 : ℤ) else 0)) = 0 by
      simp only [Matrix.of_apply, hzero, mul_zero]
    by_cases hcondk : u k = y (σ k) ∨ u k + 1 = y (σ k)
    · refine Finset.prod_eq_zero (Finset.mem_univ k') ?_
      have hnor : ¬ (u k' = y (σ k') ∨ u k' + 1 = y (σ k')) := by
        rw [hσk']
        omega
      simp only [hnor, ↓reduceIte]
    · refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
      simp only [hcondk, ↓reduceIte]
  · intro hnotmem
    exact False.elim (hnotmem (Finset.mem_univ 1))

/-! ## Section 2: 1-Step Degree Induction for Total Nonnegativity & Strict Positivity -/

/-- Monomial coefficient `[X^r] (X^a (1 + X)^c) = binom(c, r - a)` for `a ≤ r`, else `0`. -/
def edgeCoeff (a c r : ℕ) : ℤ :=
  if a ≤ r then (c.choose (r - a) : ℤ) else 0

lemma edgeCoeff_succ_c (a c r : ℕ) :
    edgeCoeff a (c + 1) r =
      edgeCoeff a c r + if 1 ≤ r then edgeCoeff a c (r - 1) else 0 := by
  unfold edgeCoeff
  rcases r with _ | r'
  · simp
  · simp only [show 1 ≤ r' + 1 by omega, ↓reduceIte, Nat.add_sub_cancel]
    by_cases ha : a ≤ r'
    · have ha1 : a ≤ r' + 1 := by omega
      have hsub : r' + 1 - a = (r' - a) + 1 := by omega
      simp only [ha1, ha, ↓reduceIte, hsub, Nat.choose_succ_succ]
      push_cast
      ring
    · by_cases ha1 : a ≤ r' + 1
      · have heq : a = r' + 1 := by omega
        subst heq
        simp [ha]
      · simp [ha1, ha]

lemma edgeCoeff_eq_zero_of_gt {a c r : ℕ} (hr : a + c < r) :
    edgeCoeff a c r = 0 := by
  unfold edgeCoeff
  by_cases ha : a ≤ r
  · have hch : c.choose (r - a) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp only [ha, ↓reduceIte, hch, Nat.cast_zero]
  · simp only [ha, ↓reduceIte]

/-- Type-`B` / Type-`C` reduced `m × m` coefficient submatrix `M_n(y; s, h)`:
columns `0 ≤ i < b` represent `(1 + X)^(s_i)` and columns `b ≤ b + j < b + c` represent
`X^(h_j) (1 + X)^(n - h_j)`, evaluated at rows `y_0, ..., y_{m - 1}`. -/
def edgeSubmatrix (n : ℕ) {b c : ℕ}
    (y : Fin (b + c) → ℕ) (s : Fin b → ℕ) (h : Fin c → ℕ) :
    Matrix (Fin (b + c)) (Fin (b + c)) ℤ :=
  Matrix.of fun r l ↦
    if hl : (l : ℕ) < b then
      edgeCoeff 0 (s ⟨l, hl⟩) (y r)
    else
      have hj : (l : ℕ) - b < c := by omega
      edgeCoeff (h ⟨(l : ℕ) - b, hj⟩) (n - h ⟨(l : ℕ) - b, hj⟩) (y r)

/-- Degree-`(n - 1)` divided matrix obtained after factoring `(1 + X)` from every column of
`edgeSubmatrix n y s h`. -/
def dividedMatrix (n : ℕ) {b c : ℕ}
    (s : Fin b → ℕ) (h : Fin c → ℕ) :
    Matrix (Fin n) (Fin (b + c)) ℤ :=
  Matrix.of fun u l ↦
    if hl : (l : ℕ) < b then
      edgeCoeff 0 (s ⟨l, hl⟩ - 1) u
    else
      have hj : (l : ℕ) - b < c := by omega
      edgeCoeff (h ⟨(l : ℕ) - b, hj⟩) (n - 1 - h ⟨(l : ℕ) - b, hj⟩) u

/-- Bidiagonal `(1 + X)`-multiplication factor `T[y, {0, ..., n - 1}]`. -/
def rowBidiag (n : ℕ) {m : ℕ} (y : Fin m → ℕ) :
    Matrix (Fin m) (Fin n) ℤ :=
  Matrix.of fun r u ↦
    if (u : ℕ) = y r ∨ (u : ℕ) + 1 = y r then 1 else 0

/-- **1-Step Bidiagonal Factorization:** When `1 ≤ s_i ≤ n` and `h_j < n`, factoring `(1 + X)` from
every column decomposes `edgeSubmatrix n y s h = rowBidiag n y * dividedMatrix n s h`. -/
theorem edgeSubmatrix_eq_mul_divided {n b c : ℕ}
    (y : Fin (b + c) → ℕ) (hy_le : ∀ r, y r ≤ n)
    (s : Fin b → ℕ) (hs : ∀ i, 1 ≤ s i ∧ s i ≤ n)
    (h : Fin c → ℕ) (hh : ∀ j, h j < n) :
    edgeSubmatrix n y s h = rowBidiag n y * dividedMatrix n s h := by
  ext r l
  simp only [edgeSubmatrix, Matrix.mul_apply, rowBidiag, dividedMatrix, Matrix.of_apply]
  have hyr : y r ≤ n := hy_le r
  have hsum_pair : ∀ (a c' : ℕ), a + c' < n →
      edgeCoeff a (c' + 1) (y r) =
        ∑ u : Fin n,
          (if (u : ℕ) = y r ∨ (u : ℕ) + 1 = y r then (1 : ℤ) else 0) *
            edgeCoeff a c' u := by
    intro a c' hac
    rw [edgeCoeff_succ_c]
    rcases eq_or_lt_of_le hyr with hy_eq_n | hy_lt_n
    · rw [hy_eq_n, edgeCoeff_eq_zero_of_gt hac, zero_add]
      cases n with
      | zero => omega
      | succ n' =>
        simp only [show 1 ≤ n' + 1 by omega, ↓reduceIte, Nat.add_sub_cancel]
        rw [Finset.sum_eq_single ⟨n', Nat.lt_succ_self n'⟩]
        · simp
        · intro u _ hne
          have hu_lt : (u : ℕ) < n' := by
            have := u.isLt
            have : (u : ℕ) ≠ n' := fun hval ↦ hne (Fin.ext hval)
            omega
          have hnor : ¬ ((u : ℕ) = n' + 1 ∨ (u : ℕ) + 1 = n' + 1) := by omega
          simp only [hnor, ↓reduceIte, zero_mul]
        · intro hnotmem
          exact False.elim (hnotmem (Finset.mem_univ _))
    · rcases eq_zero_or_pos (y r) with hy0 | hy_pos
      · rw [hy0]
        simp only [show ¬ (1 ≤ 0) by omega, ↓reduceIte, add_zero]
        rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · simp
        · intro u _ hne
          have hu_pos : 0 < (u : ℕ) := by
            have : (u : ℕ) ≠ 0 := fun hval ↦ hne (Fin.ext hval)
            omega
          have hnor : ¬ ((u : ℕ) = 0 ∨ (u : ℕ) + 1 = 0) := by omega
          simp only [hnor, ↓reduceIte, zero_mul]
        · intro hnotmem
          exact False.elim (hnotmem (Finset.mem_univ _))
      · simp only [show 1 ≤ y r by omega, ↓reduceIte]
        let u₁ : Fin n := ⟨y r, hy_lt_n⟩
        let u₂ : Fin n := ⟨y r - 1, by omega⟩
        have hne12 : u₁ ≠ u₂ := by
          intro heq
          have : y r = y r - 1 := congrArg Fin.val heq
          omega
        have hrest : ∀ u : Fin n, u ≠ u₁ → u ≠ u₂ →
            (if (u : ℕ) = y r ∨ (u : ℕ) + 1 = y r then (1 : ℤ) else 0) *
              edgeCoeff a c' u = 0 := by
          intro u hu1 hu2
          have hv1 : (u : ℕ) ≠ y r := fun hv ↦ hu1 (Fin.ext hv)
          have hv2 : (u : ℕ) ≠ y r - 1 := fun hv ↦ hu2 (Fin.ext hv)
          have hnor : ¬ ((u : ℕ) = y r ∨ (u : ℕ) + 1 = y r) := by omega
          simp only [hnor, ↓reduceIte, zero_mul]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u₁),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne12.symm, Finset.mem_univ u₂⟩)]
        have hzero : (∑ x ∈ (Finset.univ.erase u₁).erase u₂,
            (if (x : ℕ) = y r ∨ (x : ℕ) + 1 = y r then (1 : ℤ) else 0) *
              edgeCoeff a c' x) = 0 := by
          apply Finset.sum_eq_zero
          intro x hx
          have hx2 : x ≠ u₂ := (Finset.mem_erase.mp hx).1
          have hx1 : x ≠ u₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
          exact hrest x hx1 hx2
        rw [hzero, add_zero]
        dsimp [u₁, u₂]
        have h2 : y r - 1 + 1 = y r := by omega
        simp [h2]
  by_cases hl : (l : ℕ) < b
  · simp only [hl, ↓reduceDIte]
    have hsi := hs ⟨l, hl⟩
    have hsucc : s ⟨l, hl⟩ = (s ⟨l, hl⟩ - 1) + 1 := by omega
    conv_lhs => rw [hsucc]
    exact hsum_pair 0 (s ⟨l, hl⟩ - 1) (by omega)
  · simp only [hl, ↓reduceDIte]
    have hj : (l : ℕ) - b < c := by omega
    have hhj := hh ⟨(l : ℕ) - b, hj⟩
    have hsucc : n - h ⟨(l : ℕ) - b, hj⟩ = (n - 1 - h ⟨(l : ℕ) - b, hj⟩) + 1 := by omega
    conv_lhs => rw [hsucc]
    exact hsum_pair (h ⟨(l : ℕ) - b, hj⟩) (n - 1 - h ⟨(l : ℕ) - b, hj⟩) (by omega)

lemma dividedSub_peel_left {n b' c : ℕ}
    (u : Fin (b' + 1 + c) → Fin n) (hu : StrictMono u)
    (s : Fin (b' + 1) → ℕ) (hs0 : s 0 = 1)
    (h : Fin c → ℕ) :
    ((dividedMatrix n s h).submatrix u id).det =
      if (u 0 : ℕ) = 0 then
        ((dividedMatrix n (fun i : Fin b' ↦ s i.succ) h).submatrix
          (fun r : Fin (b' + c) ↦ u ⟨(r : ℕ) + 1, by omega⟩) id).det
      else 0 := by
  let eCol : Fin ((b' + c) + 1) ≃ Fin (b' + 1 + c) :=
    finCongr (by omega)
  let A : Matrix (Fin ((b' + c) + 1)) (Fin ((b' + c) + 1)) ℤ :=
    ((dividedMatrix n s h).submatrix u id).submatrix eCol eCol
  have hAdet : ((dividedMatrix n s h).submatrix u id).det = A.det :=
    (Matrix.det_reindex_self eCol.symm ((dividedMatrix n s h).submatrix u id)).symm
  rw [hAdet]
  have hcol0 : ∀ r : Fin ((b' + c) + 1),
      A r 0 = if (u (eCol r) : ℕ) = 0 then 1 else 0 := by
    intro r
    dsimp [A, dividedMatrix]
    have hlt : ((eCol 0 : Fin (b' + 1 + c)) : ℕ) < b' + 1 := by
      simp [eCol]
    simp only [hlt, ↓reduceDIte]
    have hs0' : s ⟨(eCol 0 : ℕ), hlt⟩ = 1 := by
      have h0_eq : (⟨(eCol 0 : ℕ), hlt⟩ : Fin (b' + 1)) = 0 := by
        ext; simp [eCol]
      exact h0_eq ▸ hs0
    rw [hs0', Nat.sub_self]
    unfold edgeCoeff
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
    rcases eq_zero_or_pos (u (eCol r) : ℕ) with hz | hpos
    · rw [hz]; simp
    · have hne0 : (u (eCol r) : ℕ) ≠ 0 := hpos.ne'
      have hch : (0 : ℕ).choose (u (eCol r) : ℕ) = 0 := Nat.choose_eq_zero_of_lt hpos
      simp only [hne0, ↓reduceIte, hch, Nat.cast_zero]
  by_cases hu0 : (u 0 : ℕ) = 0
  · simp only [hu0, ↓reduceIte]
    have h1 : A 0 0 = 1 := by
      rw [hcol0 0]
      have he0 : eCol 0 = 0 := by ext; simp [eCol]
      rw [he0]
      simp only [hu0, ↓reduceIte]
    have h0 : ∀ r : Fin ((b' + c) + 1), r ≠ 0 → A r 0 = 0 := by
      intro r hr
      rw [hcol0 r]
      have hr_pos : 0 < (r : ℕ) := Nat.pos_of_ne_zero fun hv ↦ hr (Fin.ext hv)
      have he_lt : (0 : Fin (b' + 1 + c)) < eCol r := by
        rw [Fin.lt_def]
        simpa [eCol] using hr_pos
      have hu_gt : (u 0 : ℕ) < (u (eCol r) : ℕ) := hu he_lt
      have hne0 : (u (eCol r) : ℕ) ≠ 0 := by omega
      simp only [hne0, ↓reduceIte]
    rw [det_single_one_col A 0 0 h1 h0]
    simp only [Fin.val_zero, add_zero, pow_zero, one_mul, Fin.succAbove_zero]
    congr 1
    ext r l
    dsimp [A, dividedMatrix, eCol]
    have hr_idx : finCongr (by omega : (b' + c) + 1 = b' + 1 + c) r.succ =
        ⟨(r : ℕ) + 1, by omega⟩ := by
      ext; simp
    rw [hr_idx]
    by_cases hl : (l : ℕ) < b'
    · have hl1 : (l : ℕ) + 1 < b' + 1 := by omega
      simp only [hl, hl1, ↓reduceDIte]
    · have hl1 : ¬ ((l : ℕ) + 1 < b' + 1) := by omega
      simp only [hl, hl1, ↓reduceDIte]
      have hidx : (⟨(l : ℕ) + 1 - (b' + 1), by omega⟩ : Fin c) =
          ⟨(l : ℕ) - b', by omega⟩ := by
        ext; dsimp; omega
      rw [hidx]
  · simp only [hu0, ↓reduceIte]
    have hall0 : ∀ r : Fin ((b' + c) + 1), A r 0 = 0 := by
      intro r
      rw [hcol0 r]
      have hge : (u 0 : ℕ) ≤ (u (eCol r) : ℕ) :=
        hu.monotone (Fin.zero_le _)
      have hne0 : (u (eCol r) : ℕ) ≠ 0 := by omega
      simp only [hne0, ↓reduceIte]
    rw [Matrix.det_succ_column_zero]
    apply Finset.sum_eq_zero
    intro r _
    rw [hall0 r, mul_zero, zero_mul]

lemma dividedSub_peel_right {n b c' : ℕ}
    (u : Fin (b + (c' + 1)) → Fin n) (hu : StrictMono u)
    (s : Fin b → ℕ)
    (h : Fin (c' + 1) → ℕ) (hh_last : h (Fin.last c') = n - 1) :
    ((dividedMatrix n s h).submatrix u id).det =
      if (u ⟨b + c', by omega⟩ : ℕ) = n - 1 then
        ((dividedMatrix n s (fun j : Fin c' ↦ h j.castSucc)).submatrix
          (fun r : Fin (b + c') ↦ u ⟨r, by omega⟩) id).det
      else 0 := by
  let eCol : Fin ((b + c') + 1) ≃ Fin (b + (c' + 1)) :=
    finCongr (by omega)
  let A : Matrix (Fin ((b + c') + 1)) (Fin ((b + c') + 1)) ℤ :=
    ((dividedMatrix n s h).submatrix u id).submatrix eCol eCol
  have hAdet : ((dividedMatrix n s h).submatrix u id).det = A.det :=
    (Matrix.det_reindex_self eCol.symm ((dividedMatrix n s h).submatrix u id)).symm
  rw [hAdet]
  let lastIdx : Fin ((b + c') + 1) := Fin.last (b + c')
  have hcol_last : ∀ r : Fin ((b + c') + 1),
      A r lastIdx = if (u (eCol r) : ℕ) = n - 1 then 1 else 0 := by
    intro r
    dsimp [A, dividedMatrix, lastIdx]
    have hnlt : ¬ (((eCol (Fin.last (b + c')) : Fin (b + (c' + 1))) : ℕ) < b) := by
      simp [eCol]
    simp only [hnlt, ↓reduceDIte]
    have hj_eq : (⟨(eCol (Fin.last (b + c')) : ℕ) - b, by simp [eCol]⟩ : Fin (c' + 1)) =
        Fin.last c' := by
      ext
      simp [eCol]
    rw [hj_eq, hh_last, Nat.sub_self]
    unfold edgeCoeff
    have hu_le : (u (eCol r) : ℕ) ≤ n - 1 := by
      have := (u (eCol r)).isLt
      omega
    by_cases heq : (u (eCol r) : ℕ) = n - 1
    · simp [heq]
    · have hnge : ¬ (n - 1 ≤ (u (eCol r) : ℕ)) := by omega
      simp only [heq, hnge, ↓reduceIte]
  have heLast : eCol lastIdx = ⟨b + c', by omega⟩ := by
    ext; simp [eCol, lastIdx]
  by_cases hu_last : (u ⟨b + c', by omega⟩ : ℕ) = n - 1
  · simp only [hu_last, ↓reduceIte]
    have h1 : A lastIdx lastIdx = 1 := by
      rw [hcol_last lastIdx, heLast]
      simp only [hu_last, ↓reduceIte]
    have h0 : ∀ r : Fin ((b + c') + 1), r ≠ lastIdx → A r lastIdx = 0 := by
      intro r hr
      rw [hcol_last r]
      have hlt : eCol r < eCol lastIdx := by
        rw [Fin.lt_def]
        have : (r : ℕ) ≠ b + c' := fun hv ↦ hr (Fin.ext hv)
        have := r.isLt
        simp [eCol, lastIdx]
        omega
      have hu_lt : (u (eCol r) : ℕ) < (u (eCol lastIdx) : ℕ) := hu hlt
      rw [heLast, hu_last] at hu_lt
      simp only [hu_lt.ne, ↓reduceIte]
    rw [det_single_one_col A lastIdx lastIdx h1 h0]
    have hsign : (-1 : ℤ) ^ ((lastIdx : ℕ) + (lastIdx : ℕ)) = 1 := by
      rw [← two_mul, pow_mul]
      norm_num
    rw [hsign, one_mul]
    congr 1
    ext r l
    dsimp [A, dividedMatrix, eCol, lastIdx]
    have hr_idx : finCongr (by omega : (b + c') + 1 = b + (c' + 1))
        ((Fin.last (b + c')).succAbove r) = ⟨(r : ℕ), by omega⟩ := by
      ext; simp [Fin.succAbove_last]
    have hl_val : (((Fin.last (b + c')).succAbove l : Fin ((b + c') + 1)) : ℕ) = (l : ℕ) := by
      simp [Fin.succAbove_last]
    rw [hr_idx]
    by_cases hl : (l : ℕ) < b
    · have hl' : (((Fin.last (b + c')).succAbove l : Fin ((b + c') + 1)) : ℕ) < b := by
        rwa [hl_val]
      simp only [hl, hl', ↓reduceDIte]
      have hs_idx :
          (⟨(((Fin.last (b + c')).succAbove l : Fin ((b + c') + 1)) : ℕ), hl'⟩ : Fin b) =
            ⟨(l : ℕ), hl⟩ := by
        ext; exact hl_val
      rw [hs_idx]
    · have hl' : ¬ ((((Fin.last (b + c')).succAbove l : Fin ((b + c') + 1)) : ℕ) < b) := by
        rwa [hl_val]
      simp only [hl, hl', ↓reduceDIte]
      have hc_idx :
          (⟨(((Fin.last (b + c')).succAbove l : Fin ((b + c') + 1)) : ℕ) - b,
            by omega⟩ : Fin (c' + 1)) = (⟨(l : ℕ) - b, by omega⟩ : Fin c').castSucc := by
        ext; dsimp; rw [hl_val]
      rw [hc_idx]
      dsimp [Fin.castSucc]
  · simp only [hu_last, ↓reduceIte]
    have hall0 : ∀ r : Fin ((b + c') + 1), A r lastIdx = 0 := by
      intro r
      rw [hcol_last r]
      have hle : (u (eCol r) : ℕ) ≤ (u (eCol lastIdx) : ℕ) :=
        hu.monotone (by rw [Fin.le_def]; simp [eCol, lastIdx]; omega)
      have hlt_n : (u (eCol lastIdx) : ℕ) < n := (u (eCol lastIdx)).isLt
      rw [heLast] at hle hlt_n
      have hne : (u (eCol r) : ℕ) ≠ n - 1 := by omega
      simp only [hne, ↓reduceIte]
    rw [Matrix.det_succ_column A lastIdx]
    apply Finset.sum_eq_zero
    intro r _
    rw [hall0 r, mul_zero, zero_mul]

/-- **Universal Total Nonnegativity of `edgeSubmatrix`:** Every Type-`B` / Type-`C` edge-form
minor has `0 ≤ det`, even without contact-count hypotheses. -/
theorem edgeSubmatrix_det_nonneg :
    ∀ (n : ℕ) {b c : ℕ} (y : Fin (b + c) → ℕ) (_ : StrictMono y) (_ : ∀ r, y r ≤ n)
      (s : Fin b → ℕ) (_ : StrictMono s) (_ : ∀ i, 1 ≤ s i ∧ s i ≤ n)
      (h : Fin c → ℕ) (_ : StrictMono h) (_ : ∀ j, 1 ≤ h j ∧ h j < n),
      0 ≤ (edgeSubmatrix n y s h).det := by
  intro n
  induction n with
  | zero =>
    intro b c y _ _ s _ hs h _ hh
    have hb0 : b = 0 := by
      by_contra hne
      have := hs ⟨0, Nat.pos_of_ne_zero hne⟩
      omega
    have hc0 : c = 0 := by
      by_contra hne
      have := hh ⟨0, Nat.pos_of_ne_zero hne⟩
      omega
    subst hb0; subst hc0
    simp [Matrix.det_isEmpty]
  | succ n' ih =>
    intro b c y hy hy_le s hs_mono hs h hh_mono hh
    rw [edgeSubmatrix_eq_mul_divided y hy_le s hs h (fun j ↦ (hh j).2), det_mul_rect]
    apply Finset.sum_nonneg
    intro ⟨S, hS⟩ _
    let e : Fin (b + c) ↪o Fin (n' + 1) := S.orderEmbOfFin (Finset.mem_powersetCard.mp hS).2
    have hbidiag_nn : 0 ≤ ((rowBidiag (n' + 1) y).submatrix id e).det := by
      have hconv : (rowBidiag (n' + 1) y).submatrix id e =
          Matrix.of fun r k : Fin (b + c) ↦
            if (e k : ℕ) = y r ∨ (e k : ℕ) + 1 = y r then (1 : ℤ) else 0 := by
        ext r k
        rfl
      rw [hconv, bidiag_minor_det y (fun k ↦ (e k : ℕ)) hy
        (fun i j hij ↦ Fin.lt_def.mp (e.lt_iff_lt.mpr hij))]
      split_ifs <;> omega
    refine mul_nonneg hbidiag_nn ?_
    have he_mono : StrictMono (e : Fin (b + c) → Fin (n' + 1)) := fun _ _ hlt ↦
      e.lt_iff_lt.mpr hlt
    -- Peel `s 0 = 1` (if `b > 0` and `s 0 = 1`) and `h (last) = n'` (if `c > 0` and `h last = n'`):
    have hdiv_nn : ∀ {b₀ c₀ : ℕ} (u : Fin (b₀ + c₀) → Fin (n' + 1)) (_ : StrictMono u)
        (s₀ : Fin b₀ → ℕ) (_ : StrictMono s₀) (_ : ∀ i, 1 ≤ s₀ i ∧ s₀ i ≤ n' + 1)
        (h₀ : Fin c₀ → ℕ) (_ : StrictMono h₀) (_ : ∀ j, 1 ≤ h₀ j ∧ h₀ j < n' + 1),
        0 ≤ ((dividedMatrix (n' + 1) s₀ h₀).submatrix u id).det := by
      intro b₀ c₀ u hu s₀ hs₀_mono hs₀ h₀ hh₀_mono hh₀
      have hleft_red : ∀ {b₁ : ℕ} (u₁ : Fin (b₁ + c₀) → Fin (n' + 1)) (_ : StrictMono u₁)
          (s₁ : Fin b₁ → ℕ) (_ : StrictMono s₁) (_ : ∀ i, 2 ≤ s₁ i ∧ s₁ i ≤ n' + 1),
          0 ≤ ((dividedMatrix (n' + 1) s₁ h₀).submatrix u₁ id).det := by
        intro b₁ u₁ hu₁ s₁ hs₁_mono hs₁
        cases c₀ with
        | zero =>
          have heq : (dividedMatrix (n' + 1) s₁ h₀).submatrix u₁ id =
              edgeSubmatrix n' (fun r ↦ (u₁ r : ℕ)) (fun i ↦ s₁ i - 1) h₀ := by
            ext r l
            dsimp [dividedMatrix, edgeSubmatrix]
          rw [heq]
          exact ih (b := b₁) (c := 0) (fun r ↦ (u₁ r : ℕ))
            (fun _ _ hlt ↦ Fin.lt_def.mp (hu₁ hlt))
            (fun r ↦ Nat.lt_succ_iff.mp (u₁ r).isLt)
            (fun i ↦ s₁ i - 1)
            (fun i₁ i₂ hlt ↦ by dsimp only; have := hs₁_mono hlt; have := hs₁ i₁; omega)
            (fun i ↦ ⟨by have := hs₁ i; omega, by have := hs₁ i; omega⟩)
            h₀ hh₀_mono (fun j ↦ Fin.elim0 j)
        | succ c' =>
          by_cases hh_top : h₀ (Fin.last c') = n'
          · rw [dividedSub_peel_right u₁ hu₁ s₁ h₀ hh_top]
            split_ifs with hhit
            · have heq : (dividedMatrix (n' + 1) s₁ (fun j : Fin c' ↦ h₀ j.castSucc)).submatrix
                  (fun r : Fin (b₁ + c') ↦ u₁ ⟨r, by omega⟩) id =
                edgeSubmatrix n' (fun r : Fin (b₁ + c') ↦ (u₁ ⟨r, by omega⟩ : ℕ))
                  (fun i ↦ s₁ i - 1) (fun j : Fin c' ↦ h₀ j.castSucc) := by
                ext r l
                dsimp [dividedMatrix, edgeSubmatrix]
              rw [heq]
              exact ih (b := b₁) (c := c') _
                (fun _ _ hlt ↦ Fin.lt_def.mp (hu₁ (Fin.lt_def.mpr hlt)))
                (fun r ↦ Nat.lt_succ_iff.mp (u₁ _).isLt)
                (fun i ↦ s₁ i - 1)
                (fun i₁ i₂ hlt ↦ by dsimp only; have := hs₁_mono hlt; have := hs₁ i₁; omega)
                (fun i ↦ ⟨by have := hs₁ i; omega, by have := hs₁ i; omega⟩)
                (fun j : Fin c' ↦ h₀ j.castSucc)
                (fun _ _ hlt ↦ hh₀_mono (Fin.castSucc_lt_castSucc_iff.mpr hlt))
                (fun j ↦ ⟨(hh₀ j.castSucc).1, by
                  have hlt_last : h₀ j.castSucc < h₀ (Fin.last c') :=
                    hh₀_mono (Fin.castSucc_lt_last j)
                  omega⟩)
            · exact le_refl 0
          · have heq : (dividedMatrix (n' + 1) s₁ h₀).submatrix u₁ id =
                edgeSubmatrix n' (fun r ↦ (u₁ r : ℕ)) (fun i ↦ s₁ i - 1) h₀ := by
              ext r l
              dsimp [dividedMatrix, edgeSubmatrix]
            rw [heq]
            exact ih (b := b₁) (c := c' + 1) _
              (fun _ _ hlt ↦ Fin.lt_def.mp (hu₁ hlt))
              (fun r ↦ Nat.lt_succ_iff.mp (u₁ r).isLt)
              (fun i ↦ s₁ i - 1)
              (fun i₁ i₂ hlt ↦ by dsimp only; have := hs₁_mono hlt; have := hs₁ i₁; omega)
              (fun i ↦ ⟨by have := hs₁ i; omega, by have := hs₁ i; omega⟩)
              h₀ hh₀_mono
              (fun j ↦ ⟨(hh₀ j).1, by
                have hle_last : h₀ j ≤ h₀ (Fin.last c') :=
                  hh₀_mono.monotone (Fin.le_last j)
                have hlt_succ := (hh₀ (Fin.last c')).2
                omega⟩)
      cases b₀ with
      | zero =>
        exact hleft_red u hu s₀ hs₀_mono (fun i ↦ Fin.elim0 i)
      | succ b' =>
        by_cases hs0_one : s₀ 0 = 1
        · rw [dividedSub_peel_left u hu s₀ hs0_one h₀]
          split_ifs with hhit
          · exact hleft_red (fun r : Fin (b' + c₀) ↦ u ⟨(r : ℕ) + 1, by omega⟩)
              (fun _ _ hlt ↦ hu (Fin.lt_def.mpr (Nat.add_lt_add_right (Fin.lt_def.mp hlt) 1)))
              (fun i : Fin b' ↦ s₀ i.succ)
              (fun _ _ hlt ↦ hs₀_mono (Fin.succ_lt_succ_iff.mpr hlt))
              (fun i ↦ ⟨by
                have hgt : s₀ 0 < s₀ i.succ := hs₀_mono (Fin.succ_pos i)
                omega, (hs₀ i.succ).2⟩)
          · exact le_refl 0
        · exact hleft_red u hu s₀ hs₀_mono
            (fun i ↦ ⟨by
              have hge : s₀ 0 ≤ s₀ i := hs₀_mono.monotone (Fin.zero_le i)
              have h1 := (hs₀ 0).1
              omega, (hs₀ i).2⟩)
    exact hdiv_nn e he_mono s hs_mono hs h hh_mono hh

/-- **Strict Positivity (`det ≥ 1`) of `edgeSubmatrix` Under `X, Y, Z` Contact Bounds:**
Whenever `(y, s, h)` satisfies the `Y`-bound `y_i ≤ s_i`, the `X`-bound `h_j ≤ y_{b + j}`, and the
`Z`-bound `b + c ≤ n` with `# {s_i ≥ t} + # {n - h_j ≥ t} ≤ n + 1 - t` (`1 ≤ t ≤ n`),
`1 ≤ (edgeSubmatrix n y s h).det`. -/
theorem edgeSubmatrix_det_pos :
    ∀ (n : ℕ) {b c : ℕ} (_ : b + c ≤ n)
      (y : Fin (b + c) → ℕ) (_ : StrictMono y) (_ : ∀ r, y r ≤ n)
      (s : Fin b → ℕ) (_ : StrictMono s) (_ : ∀ i, 1 ≤ s i ∧ s i ≤ n)
      (h : Fin c → ℕ) (_ : StrictMono h) (_ : ∀ j, 1 ≤ h j ∧ h j < n)
      (_ : ∀ i : Fin b, y ⟨i, by omega⟩ ≤ s i)
      (_ : ∀ j : Fin c, h j ≤ y ⟨b + j, by omega⟩)
      (_ : ∀ t : ℕ, 1 ≤ t → t ≤ n →
        (Finset.univ.filter fun i : Fin b ↦ t ≤ s i).card +
          (Finset.univ.filter fun j : Fin c ↦ t ≤ n - h j).card ≤ n + 1 - t),
      1 ≤ (edgeSubmatrix n y s h).det := by
  intro n
  induction n with
  | zero =>
    intro b c hbc y _ _ s _ _ h _ _ _ _ _
    have hb0 : b = 0 := by omega
    have hc0 : c = 0 := by omega
    subst hb0; subst hc0
    simp [Matrix.det_isEmpty]
  | succ n' ih =>
    intro b c hbc y hy hy_le s hs_mono hs h hh_mono hh hY hX hZ
    rw [edgeSubmatrix_eq_mul_divided y hy_le s hs h (fun j ↦ (hh j).2), det_mul_rect]
    -- Construct the explicit `u = -1` slice `y' : Fin (b + c) → Fin (n' + 1)`:
    let y'Nat : Fin (b + c) → ℕ := fun k ↦
      if hk : (k : ℕ) < b then
        max (k : ℕ) (y k - 1)
      else
        max (h ⟨(k : ℕ) - b, by omega⟩) (max (k : ℕ) (y k - 1))
    have hy'_lt : ∀ k : Fin (b + c), y'Nat k < n' + 1 := by
      intro k
      have hyk := hy_le k
      have hk_lt := k.isLt
      dsimp [y'Nat]
      split_ifs with hk
      · omega
      · have hhj := (hh ⟨(k : ℕ) - b, by omega⟩).2
        omega
    let y' : Fin (b + c) → Fin (n' + 1) := fun k ↦ ⟨y'Nat k, hy'_lt k⟩
    have hy'_mono : StrictMono y' := by
      intro k₁ k₂ hk12
      rw [Fin.lt_def]
      have hy12 : y k₁ < y k₂ := hy hk12
      have hk12_val : (k₁ : ℕ) < (k₂ : ℕ) := Fin.lt_def.mp hk12
      dsimp [y', y'Nat]
      split_ifs with h1 h2 h2
      · omega
      · have hh_pos := (hh ⟨(k₂ : ℕ) - b, by omega⟩).1
        omega
      · omega
      · have hh12 : h ⟨(k₁ : ℕ) - b, by omega⟩ < h ⟨(k₂ : ℕ) - b, by omega⟩ :=
          hh_mono (Fin.lt_def.mpr (by dsimp; omega))
        omega
    have hy'_step : ∀ k : Fin (b + c), (y' k : ℕ) ≤ y k ∧ y k ≤ (y' k : ℕ) + 1 := by
      have hid_all : ∀ (m : ℕ) (hm : m < b + c), m ≤ y ⟨m, hm⟩ := by
        intro m
        induction m with
        | zero => intro _; omega
        | succ m' ihm =>
          intro hm
          have hprev := ihm (Nat.lt_of_succ_lt hm)
          have hstep : y ⟨m', Nat.lt_of_succ_lt hm⟩ < y ⟨m' + 1, hm⟩ :=
            hy (Fin.lt_def.mpr (Nat.lt_succ_self m'))
          omega
      intro k
      have hid_le : (k : ℕ) ≤ y k := hid_all k.val k.isLt
      dsimp [y', y'Nat]
      split_ifs with hk
      · omega
      · have hX_k := hX ⟨(k : ℕ) - b, by omega⟩
        have hk_eq : (⟨b + ((k : ℕ) - b), by omega⟩ : Fin (b + c)) = k := by
          ext; dsimp; omega
        rw [hk_eq] at hX_k
        omega
    let S₁ : Finset (Fin (n' + 1)) := Finset.univ.image y'
    have hS₁_card : S₁.card = b + c := by
      rw [Finset.card_image_of_injective _ hy'_mono.injective, Finset.card_fin]
    have hS₁_mem : S₁ ∈ (Finset.univ : Finset (Fin (n' + 1))).powersetCard (b + c) :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS₁_card⟩
    let S₁Sub : {S // S ∈ (Finset.univ : Finset (Fin (n' + 1))).powersetCard (b + c)} :=
      ⟨S₁, hS₁_mem⟩
    have hS₁Sub_mem :
        S₁Sub ∈ ((Finset.univ : Finset (Fin (n' + 1))).powersetCard (b + c)).attach :=
      Finset.mem_attach _ S₁Sub
    -- All terms in Cauchy–Binet are nonnegative (same peeling as in `edgeSubmatrix_det_nonneg`):
    have hterm_nn :
        ∀ S ∈ ((Finset.univ : Finset (Fin (n' + 1))).powersetCard (b + c)).attach,
          0 ≤ ((rowBidiag (n' + 1) y).submatrix id
                (S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2)).det *
              ((dividedMatrix (n' + 1) s h).submatrix
                (S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2) id).det := by
      intro ⟨S, hS⟩ _
      let e := S.orderEmbOfFin (Finset.mem_powersetCard.mp hS).2
      have h1 : 0 ≤ ((rowBidiag (n' + 1) y).submatrix id e).det := by
        have hconv : (rowBidiag (n' + 1) y).submatrix id e =
            Matrix.of fun r k : Fin (b + c) ↦
              if (e k : ℕ) = y r ∨ (e k : ℕ) + 1 = y r then (1 : ℤ) else 0 := by
          ext; rfl
        rw [hconv, bidiag_minor_det y (fun k ↦ (e k : ℕ)) hy
          (fun _ _ hlt ↦ Fin.lt_def.mp (e.lt_iff_lt.mpr hlt))]
        split_ifs <;> omega
      refine mul_nonneg h1 ?_
      have he_mono : StrictMono (e : Fin (b + c) → Fin (n' + 1)) :=
        fun _ _ hlt ↦ e.lt_iff_lt.mpr hlt
      -- Reuse `edgeSubmatrix_det_nonneg` on the peeled submatrix:
      have hleft : ∀ {b₁ : ℕ} (u₁ : Fin (b₁ + c) → Fin (n' + 1)) (_ : StrictMono u₁)
          (s₁ : Fin b₁ → ℕ) (_ : StrictMono s₁) (_ : ∀ i, 2 ≤ s₁ i ∧ s₁ i ≤ n' + 1),
          0 ≤ ((dividedMatrix (n' + 1) s₁ h).submatrix u₁ id).det := by
        intro b₁ u₁ hu₁ s₁ hs₁_mono hs₁
        cases c with
        | zero =>
          have heq : (dividedMatrix (n' + 1) s₁ h).submatrix u₁ id =
              edgeSubmatrix n' (fun r ↦ (u₁ r : ℕ)) (fun i ↦ s₁ i - 1) h := by
            ext r l; dsimp [dividedMatrix, edgeSubmatrix]
          rw [heq]
          exact edgeSubmatrix_det_nonneg n' (b := b₁) (c := 0) _
            (fun _ _ hlt ↦ Fin.lt_def.mp (hu₁ hlt))
            (fun r ↦ Nat.lt_succ_iff.mp (u₁ r).isLt) _
            (fun i₁ i₂ hlt ↦ by have := hs₁_mono hlt; have := hs₁ i₁; omega)
            (fun i ↦ ⟨by have := hs₁ i; omega, by have := hs₁ i; omega⟩)
            h hh_mono (fun j ↦ Fin.elim0 j)
        | succ c' =>
          by_cases hh_top : h (Fin.last c') = n'
          · rw [dividedSub_peel_right u₁ hu₁ s₁ h hh_top]
            split_ifs
            · have heq : (dividedMatrix (n' + 1) s₁ (fun j : Fin c' ↦ h j.castSucc)).submatrix
                  (fun r : Fin (b₁ + c') ↦ u₁ ⟨r, by omega⟩) id =
                edgeSubmatrix n' (fun r : Fin (b₁ + c') ↦ (u₁ ⟨r, by omega⟩ : ℕ))
                  (fun i ↦ s₁ i - 1) (fun j : Fin c' ↦ h j.castSucc) := by
                ext; dsimp [dividedMatrix, edgeSubmatrix]
              rw [heq]
              exact edgeSubmatrix_det_nonneg n' (b := b₁) (c := c') _
                (fun _ _ hlt ↦ Fin.lt_def.mp (hu₁ (Fin.lt_def.mpr hlt)))
                (fun r ↦ Nat.lt_succ_iff.mp (u₁ _).isLt) _
                (fun i₁ i₂ hlt ↦ by have := hs₁_mono hlt; have := hs₁ i₁; omega)
                (fun i ↦ ⟨by have := hs₁ i; omega, by have := hs₁ i; omega⟩) _
                (fun _ _ hlt ↦ hh_mono (Fin.castSucc_lt_castSucc_iff.mpr hlt))
                (fun j ↦ ⟨(hh j.castSucc).1, by
                  have := hh_mono (Fin.castSucc_lt_last j); omega⟩)
            · exact le_refl 0
          · have heq : (dividedMatrix (n' + 1) s₁ h).submatrix u₁ id =
                edgeSubmatrix n' (fun r ↦ (u₁ r : ℕ)) (fun i ↦ s₁ i - 1) h := by
              ext; dsimp [dividedMatrix, edgeSubmatrix]
            rw [heq]
            exact edgeSubmatrix_det_nonneg n' (b := b₁) (c := c' + 1) _
              (fun _ _ hlt ↦ Fin.lt_def.mp (hu₁ hlt))
              (fun r ↦ Nat.lt_succ_iff.mp (u₁ r).isLt) _
              (fun i₁ i₂ hlt ↦ by have := hs₁_mono hlt; have := hs₁ i₁; omega)
              (fun i ↦ ⟨by have := hs₁ i; omega, by have := hs₁ i; omega⟩)
              h hh_mono (fun j ↦ ⟨(hh j).1, by
                have := hh_mono.monotone (Fin.le_last j); have := (hh (Fin.last c')).2; omega⟩)
      cases b with
      | zero => exact hleft e he_mono s hs_mono (fun i ↦ Fin.elim0 i)
      | succ b' =>
        by_cases hs0_one : s 0 = 1
        · rw [dividedSub_peel_left e he_mono s hs0_one h]
          split_ifs
          · exact hleft _
              (fun _ _ hlt ↦ he_mono (Fin.lt_def.mpr (Nat.add_lt_add_right (Fin.lt_def.mp hlt) 1)))
              _ (fun _ _ hlt ↦ hs_mono (Fin.succ_lt_succ_iff.mpr hlt))
              (fun i ↦ ⟨by have := hs_mono (Fin.succ_pos i); omega, (hs i.succ).2⟩)
          · exact le_refl 0
        · exact hleft e he_mono s hs_mono (fun i ↦ ⟨by
            have := hs_mono.monotone (Fin.zero_le i); have := (hs 0).1; omega, (hs i).2⟩)
    refine le_trans ?_ (Finset.single_le_sum hterm_nn hS₁Sub_mem)
    dsimp only [S₁Sub]
    -- Show `S₁.orderEmbOfFin hS₁_card = y'`:
    let e₁ := S₁.orderEmbOfFin (Finset.mem_powersetCard.mp hS₁_mem).2
    have he₁_eq : (e₁ : Fin (b + c) → Fin (n' + 1)) = y' := by
      let y'Emb : Fin (b + c) ↪o Fin (n' + 1) := OrderEmbedding.ofStrictMono y' hy'_mono
      have hrange : Set.range e₁ = Set.range y'Emb := by
        rw [Finset.range_orderEmbOfFin]
        ext x
        simp [S₁, y'Emb]
      have h := OrderEmbedding.eq_of_range_eq hrange
      funext k
      exact congrArg (fun f : Fin (b + c) ↪o Fin (n' + 1) ↦ f k) h
    have hbidiag_one : ((rowBidiag (n' + 1) y).submatrix id e₁).det = 1 := by
      have hconv : (rowBidiag (n' + 1) y).submatrix id e₁ =
          Matrix.of fun r k : Fin (b + c) ↦
            if (y' k : ℕ) = y r ∨ (y' k : ℕ) + 1 = y r then (1 : ℤ) else 0 := by
        ext r k
        simp [rowBidiag, he₁_eq]
      rw [hconv, bidiag_minor_det y (fun k ↦ (y' k : ℕ)) hy
        (fun _ _ hlt ↦ Fin.lt_def.mp (hy'_mono hlt))]
      split_ifs; rfl
    rw [hbidiag_one, one_mul, he₁_eq]
    -- Now prove `1 ≤ ((dividedMatrix (n' + 1) s h).submatrix y' id).det` via `ih`:
    have hpeel_pos : ∀ {b₁ : ℕ}
        (u₁ : Fin (b₁ + c) → Fin (n' + 1)) (hu₁ : StrictMono u₁)
        (s₁ : Fin b₁ → ℕ) (hs₁_mono : StrictMono s₁) (hs₁ : ∀ i, 2 ≤ s₁ i ∧ s₁ i ≤ n' + 1)
        (hY₁ : ∀ i : Fin b₁, (u₁ ⟨i, by omega⟩ : ℕ) ≤ s₁ i - 1)
        (hX₁ : ∀ j : Fin c, h j ≤ (u₁ ⟨b₁ + j, by omega⟩ : ℕ))
        (hX_top : ∀ hc : 0 < c, h ⟨c - 1, by omega⟩ = n' →
          (u₁ ⟨b₁ + (c - 1), by omega⟩ : ℕ) = n')
        (hZ₁_B : ∀ t : ℕ, 1 ≤ t → t ≤ n' →
          (Finset.univ.filter fun i : Fin b₁ ↦ t ≤ s₁ i - 1).card ≤
            (Finset.univ.filter fun i : Fin b ↦ t + 1 ≤ s i).card),
        1 ≤ ((dividedMatrix (n' + 1) s₁ h).submatrix u₁ id).det := by
      intro b₁ u₁ hu₁ s₁ hs₁_mono hs₁ hY₁ hX₁ hX_top hZ₁_B
      cases c with
      | zero =>
        have heq : (dividedMatrix (n' + 1) s₁ h).submatrix u₁ id =
            edgeSubmatrix n' (fun r ↦ (u₁ r : ℕ)) (fun i ↦ s₁ i - 1) h := by
          ext r l; dsimp [dividedMatrix, edgeSubmatrix]
        rw [heq]
        have hb₁_le : b₁ + 0 ≤ n' := by
          rcases eq_zero_or_pos n' with rfl | hn'_pos
          · cases b₁ with
            | zero => omega
            | succ b'' => have := hs₁ 0; omega
          · have h1 := hZ₁_B 1 (le_refl 1) hn'_pos
            have hall : (Finset.univ.filter fun i : Fin b₁ ↦ 1 ≤ s₁ i - 1).card = b₁ := by
              rw [Finset.filter_true_of_mem (fun i _ ↦ by have := hs₁ i; omega), Finset.card_fin]
            have hz2 := hZ (1 + 1) (by omega) (by omega)
            have hc0 : (Finset.univ.filter fun j : Fin 0 ↦ 1 + 1 ≤ n' + 1 - h j).card = 0 := by
              simp
            omega
        exact ih (b := b₁) (c := 0) hb₁_le _ (fun _ _ hlt ↦ Fin.lt_def.mp (hu₁ hlt))
          (fun r ↦ Nat.lt_succ_iff.mp (u₁ r).isLt) _
          (fun i₁ i₂ hlt ↦ by have := hs₁_mono hlt; have := hs₁ i₁; omega)
          (fun i ↦ ⟨by have := hs₁ i; omega, by have := hs₁ i; omega⟩)
          h hh_mono (fun j ↦ Fin.elim0 j) hY₁ (fun j ↦ Fin.elim0 j)
          (fun t ht1 htn' ↦ by
            have hb := hZ₁_B t ht1 htn'
            have hz := hZ (t + 1) (by omega) (by omega)
            have hc0 : (Finset.univ.filter fun j : Fin 0 ↦ t ≤ n' - h j).card = 0 := by simp
            rw [hc0]
            omega)
      | succ c' =>
        by_cases hh_top : h (Fin.last c') = n'
        · have htop_eq : (u₁ ⟨b₁ + c', by omega⟩ : ℕ) = n' := by
            simpa [Fin.last] using hX_top (Nat.succ_pos c') hh_top
          rw [dividedSub_peel_right u₁ hu₁ s₁ h hh_top]
          simp only [Nat.add_sub_cancel, htop_eq, ↓reduceIte]
          have heq : (dividedMatrix (n' + 1) s₁ (fun j : Fin c' ↦ h j.castSucc)).submatrix
                (fun r : Fin (b₁ + c') ↦ u₁ ⟨r, by omega⟩) id =
              edgeSubmatrix n' (fun r : Fin (b₁ + c') ↦ (u₁ ⟨r, by omega⟩ : ℕ))
                (fun i ↦ s₁ i - 1) (fun j : Fin c' ↦ h j.castSucc) := by
            ext; dsimp [dividedMatrix, edgeSubmatrix]
          rw [heq]
          have hC_le : ∀ t : ℕ, 1 ≤ t →
              (Finset.univ.filter fun j : Fin c' ↦ t ≤ n' - h j.castSucc).card ≤
                (Finset.univ.filter fun j : Fin (c' + 1) ↦ t + 1 ≤ n' + 1 - h j).card := by
            intro t _
            refine Finset.card_le_card_of_injOn Fin.castSucc
              (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ Fin.castSucc_injective c' h)
            have hjt : t ≤ n' - h j.castSucc := (Finset.mem_filter.mp hj).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
          have hbc'_le : b₁ + c' ≤ n' := by
            rcases eq_zero_or_pos n' with rfl | hn'_pos
            · have := (hh (Fin.last c')).1; omega
            · have hb := hZ₁_B 1 (le_refl 1) hn'_pos
              have hc1 := hC_le 1 (le_refl 1)
              have hallB : (Finset.univ.filter fun i : Fin b₁ ↦ 1 ≤ s₁ i - 1).card = b₁ := by
                rw [Finset.filter_true_of_mem (fun i _ ↦ by have := hs₁ i; omega), Finset.card_fin]
              have hallC : (Finset.univ.filter fun j : Fin c' ↦
                  1 ≤ n' - h j.castSucc).card = c' := by
                rw [Finset.filter_true_of_mem (fun j _ ↦ by
                  have := hh_mono (Fin.castSucc_lt_last j); omega), Finset.card_fin]
              have hz := hZ (1 + 1) (by omega) (by omega)
              omega
          exact ih (b := b₁) (c := c') hbc'_le _
            (fun _ _ hlt ↦ Fin.lt_def.mp (hu₁ (Fin.lt_def.mpr hlt)))
            (fun r ↦ Nat.lt_succ_iff.mp (u₁ _).isLt) _
            (fun i₁ i₂ hlt ↦ by have := hs₁_mono hlt; have := hs₁ i₁; omega)
            (fun i ↦ ⟨by have := hs₁ i; omega, by have := hs₁ i; omega⟩) _
            (fun _ _ hlt ↦ hh_mono (Fin.castSucc_lt_castSucc_iff.mpr hlt))
            (fun j ↦ ⟨(hh j.castSucc).1, by
              have := hh_mono (Fin.castSucc_lt_last j); omega⟩)
            (fun i ↦ hY₁ i)
            (fun j ↦ hX₁ j.castSucc)
            (fun t ht1 htn' ↦ by
              have hb := hZ₁_B t ht1 htn'
              have hc1 := hC_le t ht1
              have hz := hZ (t + 1) (by omega) (by omega)
              omega)
        · have heq : (dividedMatrix (n' + 1) s₁ h).submatrix u₁ id =
              edgeSubmatrix n' (fun r ↦ (u₁ r : ℕ)) (fun i ↦ s₁ i - 1) h := by
            ext; dsimp [dividedMatrix, edgeSubmatrix]
          rw [heq]
          have hC_le : ∀ t : ℕ, 1 ≤ t →
              (Finset.univ.filter fun j : Fin (c' + 1) ↦ t ≤ n' - h j).card ≤
                (Finset.univ.filter fun j : Fin (c' + 1) ↦ t + 1 ≤ n' + 1 - h j).card := by
            intro t _
            apply Finset.card_le_card
            intro j hj
            have hjt : t ≤ n' - h j := (Finset.mem_filter.mp hj).2
            have hlt_n' : h j < n' := by
              have := hh_mono.monotone (Fin.le_last j)
              have := (hh (Fin.last c')).2
              omega
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
          have hbc'_le : b₁ + (c' + 1) ≤ n' := by
            rcases eq_zero_or_pos n' with rfl | hn'_pos
            · have := (hh 0).1; have := (hh 0).2; omega
            · have hb := hZ₁_B 1 (le_refl 1) hn'_pos
              have hc1 := hC_le 1 (le_refl 1)
              have hallB : (Finset.univ.filter fun i : Fin b₁ ↦ 1 ≤ s₁ i - 1).card = b₁ := by
                rw [Finset.filter_true_of_mem (fun i _ ↦ by have := hs₁ i; omega), Finset.card_fin]
              have hallC : (Finset.univ.filter fun j : Fin (c' + 1) ↦
                  1 ≤ n' - h j).card = c' + 1 := by
                rw [Finset.filter_true_of_mem (fun j _ ↦ by
                  have := hh_mono.monotone (Fin.le_last j)
                  have := (hh (Fin.last c')).2
                  omega), Finset.card_fin]
              have hz := hZ (1 + 1) (by omega) (by omega)
              omega
          exact ih (b := b₁) (c := c' + 1) hbc'_le _
            (fun _ _ hlt ↦ Fin.lt_def.mp (hu₁ hlt))
            (fun r ↦ Nat.lt_succ_iff.mp (u₁ r).isLt) _
            (fun i₁ i₂ hlt ↦ by have := hs₁_mono hlt; have := hs₁ i₁; omega)
            (fun i ↦ ⟨by have := hs₁ i; omega, by have := hs₁ i; omega⟩)
            h hh_mono
            (fun j ↦ ⟨(hh j).1, by
              have := hh_mono.monotone (Fin.le_last j)
              have := (hh (Fin.last c')).2
              omega⟩)
            hY₁ hX₁
            (fun t ht1 htn' ↦ by
              have hb := hZ₁_B t ht1 htn'
              have hc1 := hC_le t ht1
              have hz := hZ (t + 1) (by omega) (by omega)
              omega)
    cases b with
    | zero =>
      refine hpeel_pos y' hy'_mono s hs_mono (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i) ?_ ?_ ?_
      · intro j
        dsimp [y', y'Nat]
        have hidx : (⟨0 + (j : ℕ), by omega⟩ : Fin c) = j := by ext; simp
        rw [hidx]
        exact le_max_left _ _
      · intro hc hh_last
        have hlt_top := hy'_lt ⟨0 + (c - 1), by omega⟩
        dsimp [y', y'Nat] at hlt_top ⊢
        have hidx : (⟨0 + (c - 1), by omega⟩ : Fin c) = ⟨c - 1, by omega⟩ := by ext; simp
        rw [hidx, hh_last] at hlt_top ⊢
        omega
      · intro _ _ _; simp
    | succ b' =>
      by_cases hs0_one : s 0 = 1
      · have hy'0 : (y' 0 : ℕ) = 0 := by
          have hy0 : y 0 ≤ 1 := by
            have := hY 0
            simpa [hs0_one] using this
          dsimp [y', y'Nat]
          omega
        rw [dividedSub_peel_left y' hy'_mono s hs0_one h]
        simp only [hy'0, ↓reduceIte]
        refine hpeel_pos (fun r : Fin (b' + c) ↦ y' ⟨(r : ℕ) + 1, by omega⟩)
          (fun _ _ hlt ↦ hy'_mono (Fin.lt_def.mpr (Nat.add_lt_add_right (Fin.lt_def.mp hlt) 1)))
          (fun i : Fin b' ↦ s i.succ)
          (fun _ _ hlt ↦ hs_mono (Fin.succ_lt_succ_iff.mpr hlt))
          (fun i ↦ ⟨by have := hs_mono (Fin.succ_pos i); omega, (hs i.succ).2⟩) ?_ ?_ ?_ ?_
        · intro i
          have hsi_ge : (i : ℕ) + 2 ≤ s i.succ := by
            have hrec : ∀ k (hk : k < b' + 1), s 0 + k ≤ s ⟨k, hk⟩ := by
              intro k
              induction k with
              | zero => intro _; simp
              | succ m ihm =>
                intro hm
                have hprev := ihm (by omega)
                have hlt : s ⟨m, by omega⟩ < s ⟨m + 1, hm⟩ :=
                  hs_mono (Fin.lt_def.mpr (Nat.lt_succ_self m))
                omega
            have h1 := hrec (i.val + 1) i.succ.isLt
            have heq_i : (⟨i.val + 1, i.succ.isLt⟩ : Fin (b' + 1)) = i.succ := rfl
            rw [heq_i] at h1
            omega
          have hy_i := hY i.succ
          dsimp [y', y'Nat]
          have hlt : (i : ℕ) + 1 < b' + 1 := by omega
          simp only [hlt, ↓reduceDIte]
          have hidx : (⟨(i : ℕ) + 1, by omega⟩ : Fin (b' + 1 + c)) =
              ⟨(i.succ : ℕ), by omega⟩ := rfl
          rw [← hidx] at hy_i
          omega
        · intro j
          dsimp [y', y'Nat]
          have hnlt : ¬ ((b' + (j : ℕ)) + 1 < b' + 1) := by omega
          simp only [hnlt, ↓reduceDIte]
          have hidx : (⟨(b' + (j : ℕ) + 1) - (b' + 1), by omega⟩ : Fin c) = j := by
            ext; dsimp; omega
          rw [hidx]
          exact le_max_left _ _
        · intro hc hh_last
          dsimp [y', y'Nat]
          have hnlt : ¬ ((b' + (c - 1)) + 1 < b' + 1) := by omega
          simp only [hnlt, ↓reduceDIte]
          have hidx : (⟨(b' + (c - 1) + 1) - (b' + 1), by omega⟩ : Fin c) =
              ⟨c - 1, by omega⟩ := by
            ext; dsimp; omega
          have hlt_top := hy'_lt ⟨(b' + (c - 1)) + 1, by omega⟩
          dsimp [y'Nat] at hlt_top
          simp only [hnlt, ↓reduceDIte, hidx, hh_last] at hlt_top ⊢
          omega
        · intro t _ _
          refine Finset.card_le_card_of_injOn Fin.succ
            (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.succ_injective b' h)
          have hit : t ≤ s i.succ - 1 := (Finset.mem_filter.mp hi).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      · refine hpeel_pos y' hy'_mono s hs_mono
          (fun i ↦ ⟨by
            have := hs_mono.monotone (Fin.zero_le i); have := (hs 0).1; omega, (hs i).2⟩)
          ?_ ?_ ?_ ?_
        · intro i
          have hs0_ge2 : 2 ≤ s 0 := by have := (hs 0).1; omega
          have hrec : ∀ k (hk : k < b' + 1), s 0 + k ≤ s ⟨k, hk⟩ := by
            intro k
            induction k with
            | zero => intro _; simp
            | succ m ihm =>
              intro hm
              have hprev := ihm (by omega)
              have hlt : s ⟨m, by omega⟩ < s ⟨m + 1, hm⟩ :=
                hs_mono (Fin.lt_def.mpr (Nat.lt_succ_self m))
              omega
          have hsi_ge : (i : ℕ) + 2 ≤ s i := by
            have h1 := hrec i.val i.isLt
            have heq_i : (⟨i.val, i.isLt⟩ : Fin (b' + 1)) = i := rfl
            rw [heq_i] at h1
            omega
          have hy_i := hY i
          dsimp [y', y'Nat]
          simp only [i.isLt, ↓reduceDIte]
          omega
        · intro j
          dsimp [y', y'Nat]
          have hnlt : ¬ (b' + 1 + (j : ℕ) < b' + 1) := by omega
          simp only [hnlt, ↓reduceDIte]
          have hidx : (⟨(b' + 1 + (j : ℕ)) - (b' + 1), by omega⟩ : Fin c) = j := by
            ext; dsimp; omega
          rw [hidx]
          exact le_max_left _ _
        · intro hc hh_last
          dsimp [y', y'Nat]
          have hnlt : ¬ (b' + 1 + (c - 1) < b' + 1) := by omega
          simp only [hnlt, ↓reduceDIte]
          have hidx : (⟨(b' + 1 + (c - 1)) - (b' + 1), by omega⟩ : Fin c) =
              ⟨c - 1, by omega⟩ := by
            ext; dsimp; omega
          have hlt_top := hy'_lt ⟨b' + 1 + (c - 1), by omega⟩
          dsimp [y'Nat] at hlt_top
          simp only [hnlt, ↓reduceDIte, hidx, hh_last] at hlt_top ⊢
          omega
        · intro t _ _
          apply Finset.card_le_card
          intro i hi
          have hit : t ≤ s i - 1 := (Finset.mem_filter.mp hi).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩

/-! ## Section 3: Full `(n + 1) × (n + 1)` Edge-Form Independence & Odd-Dimensional Arrangements -/

/-- Degree-`n` three-mark edge form `X^expX * Y^expY * (X + Y)^expZ` (`expX * expY * expZ = 0`). -/
structure EdgeForm (n : ℕ) where
  expX : ℕ
  expY : ℕ
  expZ : ℕ
  sum_eq : expX + expY + expZ = n
  is_edge : expX = 0 ∨ expY = 0 ∨ expZ = 0
  deriving DecidableEq

lemma EdgeForm.ext {n : ℕ} {e₁ e₂ : EdgeForm n}
    (hx : e₁.expX = e₂.expX) (hy : e₁.expY = e₂.expY) (hz : e₁.expZ = e₂.expZ) :
    e₁ = e₂ := by
  cases e₁; cases e₂
  simp only [EdgeForm.mk.injEq] at hx hy hz ⊢
  exact ⟨hx, hy, hz⟩

/-- Full `(n + 1) × (n + 1)` monomial-coefficient evaluation matrix `[X^r] F_l(X, 1)` of an
`(n + 1)`-tuple of degree-`n` edge forms. -/
def edgeFormMatrix {n : ℕ} (F : Fin (n + 1) → EdgeForm n) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  Matrix.of fun r l ↦ edgeCoeff (F l).expX (F l).expZ r

/-- **Full Arbitrary-Dimension Edge-Form General-Position Theorem (Lemma 3.2 of `ThreeMarks.pdf`):**
For *every* dimension `n` and *every* `(n + 1)`-tuple `F` of pairwise distinct degree-`n` edge forms
satisfying the three mark-multiplicity bounds `# {l : t ≤ expW (F l)} ≤ n + 1 - t` (`W ∈ {X, Y, Z}`,
`1 ≤ t ≤ n`), the `(n + 1) × (n + 1)` evaluation matrix `edgeFormMatrix F` has non-zero determinant
over `ℤ` (and hence over `ℚ`). -/
theorem edgeFormMatrix_det_ne_zero {n : ℕ} (F : Fin (n + 1) → EdgeForm n)
    (hinj : Function.Injective F)
    (hX : ∀ t : ℕ, 1 ≤ t → t ≤ n →
      (Finset.univ.filter fun l : Fin (n + 1) ↦ t ≤ (F l).expX).card ≤ n + 1 - t)
    (hY : ∀ t : ℕ, 1 ≤ t → t ≤ n →
      (Finset.univ.filter fun l : Fin (n + 1) ↦ t ≤ (F l).expY).card ≤ n + 1 - t)
    (hZ : ∀ t : ℕ, 1 ≤ t → t ≤ n →
      (Finset.univ.filter fun l : Fin (n + 1) ↦ t ≤ (F l).expZ).card ≤ n + 1 - t) :
    (edgeFormMatrix F).det ≠ 0 := by
  classical
  rcases eq_zero_or_pos n with rfl | hn_pos
  · have h0 : (F 0).expX = 0 ∧ (F 0).expZ = 0 := by
      have := (F 0).sum_eq; omega
    rw [Matrix.det_fin_one]
    dsimp [edgeFormMatrix, edgeCoeff]
    rw [h0.1, h0.2]
    norm_num
  · -- Partition `Fin (n + 1)` into pure monomials (`expZ = 0`), Type-`B` (`expZ > 0 ∧ expX = 0`),
    -- and Type-`C` (`expZ > 0 ∧ expX > 0`, where `is_edge` forces `expY = 0` and `expX < n`):
    let monoCols : Finset (Fin (n + 1)) :=
      Finset.univ.filter fun l ↦ (F l).expZ = 0
    let typeBCols : Finset (Fin (n + 1)) :=
      Finset.univ.filter fun l ↦ 0 < (F l).expZ ∧ (F l).expX = 0
    let typeCCols : Finset (Fin (n + 1)) :=
      Finset.univ.filter fun l ↦ 0 < (F l).expZ ∧ 0 < (F l).expX
    have htypeC_Y0 : ∀ l ∈ typeCCols, (F l).expY = 0 ∧ (F l).expX < n := by
      intro l hl
      obtain ⟨hz, hx⟩ := (Finset.mem_filter.mp hl).2
      have hedge := (F l).is_edge
      have hsum := (F l).sum_eq
      rcases hedge with hx0 | hy0 | hz0 <;> omega
    have hmono_inj : Set.InjOn
        (fun l ↦ (⟨(F l).expX, by have := (F l).sum_eq; omega⟩ : Fin (n + 1)))
        (monoCols : Set (Fin (n + 1))) := by
      intro l₁ hl₁ l₂ hl₂ heq
      have hx_eq : (F l₁).expX = (F l₂).expX := congrArg Fin.val heq
      have hz1 : (F l₁).expZ = 0 := (Finset.mem_filter.mp (Finset.mem_coe.mp hl₁)).2
      have hz2 : (F l₂).expZ = 0 := (Finset.mem_filter.mp (Finset.mem_coe.mp hl₂)).2
      have hy_eq : (F l₁).expY = (F l₂).expY := by
        have := (F l₁).sum_eq; have := (F l₂).sum_eq; omega
      exact hinj (EdgeForm.ext hx_eq hy_eq (hz1.trans hz2.symm))
    have hB_inj : Set.InjOn (fun l ↦ (F l).expZ) (typeBCols : Set (Fin (n + 1))) := by
      intro l₁ hl₁ l₂ hl₂ hz_eq
      dsimp only at hz_eq
      obtain ⟨_, hx1⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp hl₁)).2
      obtain ⟨_, hx2⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp hl₂)).2
      have hy_eq : (F l₁).expY = (F l₂).expY := by
        have := (F l₁).sum_eq; have := (F l₂).sum_eq; omega
      exact hinj (EdgeForm.ext (hx1.trans hx2.symm) hy_eq hz_eq)
    have hC_inj : Set.InjOn (fun l ↦ (F l).expX) (typeCCols : Set (Fin (n + 1))) := by
      intro l₁ hl₁ l₂ hl₂ hx_eq
      dsimp only at hx_eq
      have hy1 := (htypeC_Y0 l₁ (Finset.mem_coe.mp hl₁)).1
      have hy2 := (htypeC_Y0 l₂ (Finset.mem_coe.mp hl₂)).1
      have hz_eq : (F l₁).expZ = (F l₂).expZ := by
        have := (F l₁).sum_eq; have := (F l₂).sum_eq; omega
      exact hinj (EdgeForm.ext hx_eq (hy1.trans hy2.symm) hz_eq)
    let monoRows : Finset (Fin (n + 1)) :=
      monoCols.image fun l ↦ ⟨(F l).expX, by have := (F l).sum_eq; omega⟩
    let remRows : Finset (Fin (n + 1)) := Finset.univ \ monoRows
    let sSet : Finset ℕ := typeBCols.image fun l ↦ (F l).expZ
    let hSet : Finset ℕ := typeCCols.image fun l ↦ (F l).expX
    let b := sSet.card
    let c := hSet.card
    have hb_card : typeBCols.card = b := (Finset.card_image_of_injOn hB_inj).symm
    have hc_card : typeCCols.card = c := (Finset.card_image_of_injOn hC_inj).symm
    have hpart_card : monoCols.card + (b + c) = n + 1 := by
      rw [← hb_card, ← hc_card]
      have hunion1 : Disjoint monoCols (typeBCols ∪ typeCCols) := by
        rw [Finset.disjoint_left]
        intro l hm hbc
        have hz0 := (Finset.mem_filter.mp hm).2
        rcases Finset.mem_union.mp hbc with hb1 | hc1
        · have := (Finset.mem_filter.mp hb1).2.1; omega
        · have := (Finset.mem_filter.mp hc1).2.1; omega
      have hunion2 : Disjoint typeBCols typeCCols := by
        rw [Finset.disjoint_left]
        intro l hb1 hc1
        have := (Finset.mem_filter.mp hb1).2.2
        have := (Finset.mem_filter.mp hc1).2.2
        omega
      have hall : monoCols ∪ (typeBCols ∪ typeCCols) = Finset.univ := by
        ext l
        simp only [monoCols, typeBCols, typeCCols, Finset.mem_union, Finset.mem_filter,
          Finset.mem_univ, true_and, iff_true]
        omega
      have := congrArg Finset.card hall
      rw [Finset.card_union_of_disjoint hunion1, Finset.card_union_of_disjoint hunion2,
        Finset.card_fin] at this
      exact this
    have hrem_card : remRows.card = b + c := by
      have hm_rows : monoRows.card = monoCols.card := Finset.card_image_of_injOn hmono_inj
      have hsd : remRows.card =
          (Finset.univ : Finset (Fin (n + 1))).card - (monoRows ∩ Finset.univ).card :=
        Finset.card_sdiff
      simp only [Finset.inter_univ, Finset.card_fin, hm_rows] at hsd
      omega
    let yEmb : Fin (b + c) ↪o Fin (n + 1) := remRows.orderEmbOfFin hrem_card
    let sEmb : Fin b ↪o ℕ := sSet.orderEmbOfFin rfl
    let hEmb : Fin c ↪o ℕ := hSet.orderEmbOfFin rfl
    have hbc_le : b + c ≤ n := by
      have hz1 := hZ 1 (le_refl 1) hn_pos
      have hfilterZ1 : (Finset.univ.filter fun l : Fin (n + 1) ↦ 1 ≤ (F l).expZ) =
          typeBCols ∪ typeCCols := by
        ext l
        simp only [typeBCols, typeCCols, Finset.mem_filter, Finset.mem_union, Finset.mem_univ,
          true_and]
        omega
      have hdisjBC : Disjoint typeBCols typeCCols := by
        rw [Finset.disjoint_left]
        intro l hb1 hc1
        have := (Finset.mem_filter.mp hb1).2.2
        have := (Finset.mem_filter.mp hc1).2.2
        omega
      rw [hfilterZ1, Finset.card_union_of_disjoint hdisjBC, hb_card, hc_card] at hz1
      omega
    have hs_bounds : ∀ i : Fin b, 1 ≤ sEmb i ∧ sEmb i ≤ n := by
      intro i
      have hmem : sEmb i ∈ sSet := Finset.orderEmbOfFin_mem sSet rfl i
      obtain ⟨l, hl, hl_eq⟩ := Finset.mem_image.mp hmem
      rw [← hl_eq]
      have hz := (Finset.mem_filter.mp hl).2.1
      have hsum := (F l).sum_eq
      omega
    have hh_bounds : ∀ j : Fin c, 1 ≤ hEmb j ∧ hEmb j < n := by
      intro j
      have hmem : hEmb j ∈ hSet := Finset.orderEmbOfFin_mem hSet rfl j
      obtain ⟨l, hl, hl_eq⟩ := Finset.mem_image.mp hmem
      rw [← hl_eq]
      exact ⟨(Finset.mem_filter.mp hl).2.2, (htypeC_Y0 l hl).2⟩
    -- Verify the reduced `Y`, `X`, and `Z` hypotheses for `edgeSubmatrix_det_pos`:
    have hY_red : ∀ i : Fin b, (yEmb ⟨i, by omega⟩ : ℕ) ≤ sEmb i := by
      intro i
      by_cases hsi_n : sEmb i = n
      · rw [hsi_n]; exact Nat.lt_succ_iff.mp (yEmb _).isLt
      · have hsi_lt : sEmb i < n := by have := (hs_bounds i).2; omega
        let t := n - sEmb i
        have hy_t := hY t (by omega) (by omega)
        -- Forms with `t ≤ expY`: pure monomials with `expX ≤ sEmb i` (`monoRows ∩ [0, sEmb i]`)
        -- plus Type-`B` forms with `expZ ≤ sEmb i` (at least `i + 1` forms: `0..i`!):
        let lowRows : Finset (Fin (n + 1)) :=
          Finset.univ.filter fun r : Fin (n + 1) ↦ (r : ℕ) ≤ sEmb i
        have hlow_card : lowRows.card = sEmb i + 1 := by
          have hbij : lowRows.card = (Finset.range (sEmb i + 1)).card := by
            refine Finset.card_bij (fun r _ ↦ (r : ℕ))
              (fun r hr ↦ Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hr).2; omega))
              (fun _ _ _ _ h ↦ Fin.ext h)
              (fun m hm ↦ ⟨⟨m, by have := Finset.mem_range.mp hm; omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)⟩, rfl⟩)
          rw [hbij, Finset.card_range]
        let monoLow := monoRows ∩ lowRows
        let remLow := remRows ∩ lowRows
        have hpartLow : monoLow.card + remLow.card = sEmb i + 1 := by
          have hunion : monoLow ∪ remLow = lowRows := by
            ext r; simp [monoLow, remLow, remRows]; tauto
          have hdisj : Disjoint monoLow remLow := by
            rw [Finset.disjoint_left]; intro r h1 h2; simp [monoLow, remLow, remRows] at h1 h2
            exact h2.1 h1.1
          rw [← Finset.card_union_of_disjoint hdisj, hunion, hlow_card]
        have hcountY : monoLow.card + ((i : ℕ) + 1) ≤
            (Finset.univ.filter fun l : Fin (n + 1) ↦ t ≤ (F l).expY).card := by
          let mSub := monoCols.filter fun l ↦ (F l).expX ≤ sEmb i
          let bSub := typeBCols.filter fun l ↦ (F l).expZ ≤ sEmb i
          have hdisj : Disjoint mSub bSub := by
            rw [Finset.disjoint_left]; intro l hm hb1
            have := (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2
            have := (Finset.mem_filter.mp (Finset.mem_filter.mp hb1).1).2.1
            omega
          have hsub : mSub ∪ bSub ⊆ Finset.univ.filter fun l : Fin (n + 1) ↦ t ≤ (F l).expY := by
            intro l hl
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            rcases Finset.mem_union.mp hl with hm | hb1
            · obtain ⟨hm0, hle⟩ := Finset.mem_filter.mp hm
              have hz0 := (Finset.mem_filter.mp hm0).2
              have hsum := (F l).sum_eq
              omega
            · obtain ⟨hb0, hle⟩ := Finset.mem_filter.mp hb1
              have hx0 := (Finset.mem_filter.mp hb0).2.2
              have hsum := (F l).sum_eq
              omega
          have hm_eq : mSub.card = monoLow.card := by
            refine Finset.card_bij (fun l _ ↦ ⟨(F l).expX, by have := (F l).sum_eq; omega⟩)
              (fun l hl ↦ ?_) (fun l₁ hl₁ l₂ hl₂ h ↦
                hmono_inj (Finset.mem_filter.mp hl₁).1 (Finset.mem_filter.mp hl₂).1 h)
              (fun r hr ↦ ?_)
            · obtain ⟨hm0, hle⟩ := Finset.mem_filter.mp hl
              exact Finset.mem_inter.mpr
                ⟨Finset.mem_image_of_mem _ hm0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩⟩
            · obtain ⟨hr_img, hr_low⟩ := Finset.mem_inter.mp hr
              obtain ⟨l, hl, hrl⟩ := Finset.mem_image.mp hr_img
              refine ⟨l, Finset.mem_filter.mpr ⟨hl, ?_⟩, hrl⟩
              have := (Finset.mem_filter.mp hr_low).2
              rw [← hrl] at this
              exact this
          have hb_ge : (i : ℕ) + 1 ≤ bSub.card := by
            have himg_eq : bSub.card = (sSet.filter fun z ↦ z ≤ sEmb i).card := by
              refine Finset.card_bij (fun l _ ↦ (F l).expZ)
                (fun l hl ↦ Finset.mem_filter.mpr
                  ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mp hl).1,
                    (Finset.mem_filter.mp hl).2⟩)
                (fun l₁ hl₁ l₂ hl₂ h ↦
                  hB_inj (Finset.mem_filter.mp hl₁).1 (Finset.mem_filter.mp hl₂).1 h)
                (fun z hz ↦ by
                  obtain ⟨hz_img, hle⟩ := Finset.mem_filter.mp hz
                  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hz_img
                  exact ⟨l, Finset.mem_filter.mpr ⟨hl, hle⟩, rfl⟩)
            rw [himg_eq]
            have hle_card : (Finset.univ.filter fun i' : Fin b ↦ i' ≤ i).card ≤
                (sSet.filter fun z ↦ z ≤ sEmb i).card :=
              Finset.card_le_card_of_injOn sEmb
                (fun i' hi' ↦ Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem sSet rfl i',
                  sEmb.monotone (Finset.mem_filter.mp hi').2⟩)
                (fun _ _ _ _ h ↦ sEmb.injective h)
            have hfin_card : (Finset.univ.filter fun i' : Fin b ↦ i' ≤ i).card = (i : ℕ) + 1 := by
              have hbij2 : (Finset.univ.filter fun i' : Fin b ↦ i' ≤ i).card =
                  (Finset.range ((i : ℕ) + 1)).card :=
                Finset.card_bij (fun i' _ ↦ (i' : ℕ))
                  (fun i' hi' ↦ Finset.mem_range.mpr
                    (Nat.lt_succ_of_le (Fin.le_def.mp (Finset.mem_filter.mp hi').2)))
                  (fun _ _ _ _ h ↦ Fin.ext h)
                  (fun m hm ↦ ⟨⟨m, by have := Finset.mem_range.mp hm; omega⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                      Fin.le_def.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))⟩, rfl⟩)
              rw [hbij2, Finset.card_range]
            omega
          have hcard_u := Finset.card_le_card hsub
          rw [Finset.card_union_of_disjoint hdisj, hm_eq] at hcard_u
          omega
        have hremLow_ge : (i : ℕ) + 1 ≤ remLow.card := by omega
        by_contra hgt
        push Not at hgt
        have hsub_rem : remLow ⊆ Finset.univ.image
            (fun k : {k : Fin (b + c) // (k : ℕ) < (i : ℕ)} ↦ yEmb k.1) := by
          intro r hr
          obtain ⟨hr_rem, hr_low⟩ := Finset.mem_inter.mp hr
          have hr_le : (r : ℕ) ≤ sEmb i := (Finset.mem_filter.mp hr_low).2
          have hr_range : r ∈ Set.range yEmb := by
            rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe.mpr hr_rem
          obtain ⟨k, rfl⟩ := hr_range
          have hk_lt : (k : ℕ) < (i : ℕ) := by
            by_contra hge
            push Not at hge
            have hy_ge : (yEmb ⟨i, by omega⟩ : ℕ) ≤ (yEmb k : ℕ) :=
              Fin.le_def.mp (yEmb.monotone (Fin.le_def.mpr hge))
            omega
          exact Finset.mem_image.mpr ⟨⟨k, hk_lt⟩, Finset.mem_univ _, rfl⟩
        have hcard_lt : (Finset.univ.image
            (fun k : {k : Fin (b + c) // (k : ℕ) < (i : ℕ)} ↦ yEmb k.1)).card ≤ (i : ℕ) := by
          refine le_trans Finset.card_image_le ?_
          rw [Finset.card_univ, Fintype.card_subtype]
          have hbij3 : (Finset.univ.filter fun k : Fin (b + c) ↦ (k : ℕ) < (i : ℕ)).card =
              (Finset.range (i : ℕ)).card :=
            Finset.card_bij (fun k _ ↦ (k : ℕ))
              (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hk).2)
              (fun _ _ _ _ h ↦ Fin.ext h)
              (fun m hm ↦ ⟨⟨m, by have := Finset.mem_range.mp hm; omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
          rw [hbij3, Finset.card_range]
        have := le_trans hremLow_ge (le_trans (Finset.card_le_card hsub_rem) hcard_lt)
        omega
    have hX_red : ∀ j : Fin c, hEmb j ≤ (yEmb ⟨b + j, by omega⟩ : ℕ) := by
      intro j
      let t := hEmb j
      have ht_bounds := hh_bounds j
      have hx_t := hX t ht_bounds.1 ht_bounds.2.le
      let highRows : Finset (Fin (n + 1)) :=
        Finset.univ.filter fun r : Fin (n + 1) ↦ t ≤ (r : ℕ)
      have hhigh_card : highRows.card = n + 1 - t := by
        have hbij : highRows.card = (Finset.Ico t (n + 1)).card :=
          Finset.card_bij (fun r _ ↦ (r : ℕ))
            (fun r hr ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hr).2, r.isLt⟩)
            (fun _ _ _ _ h ↦ Fin.ext h)
            (fun m hm ↦ ⟨⟨m, (Finset.mem_Ico.mp hm).2⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hm).1⟩, rfl⟩)
        rw [hbij, Nat.card_Ico]
      let monoHigh := monoRows ∩ highRows
      let remHigh := remRows ∩ highRows
      have hpartHigh : monoHigh.card + remHigh.card = n + 1 - t := by
        have hunion : monoHigh ∪ remHigh = highRows := by
          ext r; simp [monoHigh, remHigh, remRows]; tauto
        have hdisj : Disjoint monoHigh remHigh := by
          rw [Finset.disjoint_left]; intro r h1 h2; simp [monoHigh, remHigh, remRows] at h1 h2
          exact h2.1 h1.1
        rw [← Finset.card_union_of_disjoint hdisj, hunion, hhigh_card]
      have hcountX : monoHigh.card + (c - (j : ℕ)) ≤
          (Finset.univ.filter fun l : Fin (n + 1) ↦ t ≤ (F l).expX).card := by
        let mSub := monoCols.filter fun l ↦ t ≤ (F l).expX
        let cSub := typeCCols.filter fun l ↦ t ≤ (F l).expX
        have hdisj : Disjoint mSub cSub := by
          rw [Finset.disjoint_left]; intro l hm hc1
          have := (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2
          have := (Finset.mem_filter.mp (Finset.mem_filter.mp hc1).1).2.1
          omega
        have hsub : mSub ∪ cSub ⊆ Finset.univ.filter fun l : Fin (n + 1) ↦ t ≤ (F l).expX := by
          intro l hl
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          rcases Finset.mem_union.mp hl with hm | hc1
          · exact (Finset.mem_filter.mp hm).2
          · exact (Finset.mem_filter.mp hc1).2
        have hm_eq : mSub.card = monoHigh.card := by
          refine Finset.card_bij (fun l _ ↦ ⟨(F l).expX, by have := (F l).sum_eq; omega⟩)
            (fun l hl ↦ ?_) (fun l₁ hl₁ l₂ hl₂ h ↦
              hmono_inj (Finset.mem_filter.mp hl₁).1 (Finset.mem_filter.mp hl₂).1 h)
            (fun r hr ↦ ?_)
          · obtain ⟨hm0, hge⟩ := Finset.mem_filter.mp hl
            exact Finset.mem_inter.mpr
              ⟨Finset.mem_image_of_mem _ hm0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩⟩
          · obtain ⟨hr_img, hr_high⟩ := Finset.mem_inter.mp hr
            obtain ⟨l, hl, hrl⟩ := Finset.mem_image.mp hr_img
            refine ⟨l, Finset.mem_filter.mpr ⟨hl, ?_⟩, hrl⟩
            have := (Finset.mem_filter.mp hr_high).2
            rw [← hrl] at this
            exact this
        have hc_ge : c - (j : ℕ) ≤ cSub.card := by
          have himg_eq : cSub.card = (hSet.filter fun z ↦ t ≤ z).card :=
            Finset.card_bij (fun l _ ↦ (F l).expX)
              (fun l hl ↦ Finset.mem_filter.mpr
                ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mp hl).1,
                  (Finset.mem_filter.mp hl).2⟩)
              (fun l₁ hl₁ l₂ hl₂ h ↦
                hC_inj (Finset.mem_filter.mp hl₁).1 (Finset.mem_filter.mp hl₂).1 h)
              (fun z hz ↦ by
                obtain ⟨hz_img, hge⟩ := Finset.mem_filter.mp hz
                obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hz_img
                exact ⟨l, Finset.mem_filter.mpr ⟨hl, hge⟩, rfl⟩)
          rw [himg_eq]
          have hle_card : (Finset.univ.filter fun j' : Fin c ↦ j ≤ j').card ≤
              (hSet.filter fun z ↦ t ≤ z).card :=
            Finset.card_le_card_of_injOn hEmb
              (fun j' hj' ↦ Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem hSet rfl j',
                hEmb.monotone (Finset.mem_filter.mp hj').2⟩)
              (fun _ _ _ _ h ↦ hEmb.injective h)
          have hfin_card : (Finset.univ.filter fun j' : Fin c ↦ j ≤ j').card = c - (j : ℕ) := by
            have hbij2 : (Finset.univ.filter fun j' : Fin c ↦ j ≤ j').card =
                (Finset.Ico (j : ℕ) c).card :=
              Finset.card_bij (fun j' _ ↦ (j' : ℕ))
                (fun j' hj' ↦ Finset.mem_Ico.mpr
                  ⟨Fin.le_def.mp (Finset.mem_filter.mp hj').2, j'.isLt⟩)
                (fun _ _ _ _ h ↦ Fin.ext h)
                (fun m hm ↦ ⟨⟨m, (Finset.mem_Ico.mp hm).2⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    Fin.le_def.mpr (Finset.mem_Ico.mp hm).1⟩, rfl⟩)
            rw [hbij2, Nat.card_Ico]
          omega
        have hcard_u := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisj, hm_eq] at hcard_u
        omega
      have hremHigh_ge : c - (j : ℕ) ≤ remHigh.card := by omega
      by_contra hlt
      push Not at hlt
      have hsub_rem : remHigh ⊆ Finset.univ.image
          (fun k : {k : Fin (b + c) // b + (j : ℕ) < (k : ℕ)} ↦ yEmb k.1) := by
        intro r hr
        obtain ⟨hr_rem, hr_high⟩ := Finset.mem_inter.mp hr
        have hr_ge : t ≤ (r : ℕ) := (Finset.mem_filter.mp hr_high).2
        have hr_range : r ∈ Set.range yEmb := by
          rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe.mpr hr_rem
        obtain ⟨k, rfl⟩ := hr_range
        have hk_gt : b + (j : ℕ) < (k : ℕ) := by
          by_contra hle
          push Not at hle
          have hy_le : (yEmb k : ℕ) ≤ (yEmb ⟨b + j, by omega⟩ : ℕ) :=
            Fin.le_def.mp (yEmb.monotone (Fin.le_def.mpr hle))
          omega
        exact Finset.mem_image.mpr ⟨⟨k, hk_gt⟩, Finset.mem_univ _, rfl⟩
      have hcard_lt : (Finset.univ.image
          (fun k : {k : Fin (b + c) // b + (j : ℕ) < (k : ℕ)} ↦ yEmb k.1)).card ≤
            c - (j : ℕ) - 1 := by
        refine le_trans Finset.card_image_le ?_
        rw [Finset.card_univ, Fintype.card_subtype]
        have hbij3 : (Finset.univ.filter fun k : Fin (b + c) ↦ b + (j : ℕ) < (k : ℕ)).card =
            (Finset.Ico (b + (j : ℕ) + 1) (b + c)).card :=
          Finset.card_bij (fun k _ ↦ (k : ℕ))
            (fun k hk ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hk).2, k.isLt⟩)
            (fun _ _ _ _ h ↦ Fin.ext h)
            (fun m hm ↦ ⟨⟨m, (Finset.mem_Ico.mp hm).2⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hm).1⟩, rfl⟩)
        rw [hbij3, Nat.card_Ico]
        omega
      have := le_trans hremHigh_ge (le_trans (Finset.card_le_card hsub_rem) hcard_lt)
      have := j.isLt
      omega
    have hZ_red : ∀ t : ℕ, 1 ≤ t → t ≤ n →
        (Finset.univ.filter fun i : Fin b ↦ t ≤ sEmb i).card +
          (Finset.univ.filter fun j : Fin c ↦ t ≤ n - hEmb j).card ≤ n + 1 - t := by
      intro t ht1 htn
      have hzt := hZ t ht1 htn
      let bSub := typeBCols.filter fun l ↦ t ≤ (F l).expZ
      let cSub := typeCCols.filter fun l ↦ t ≤ (F l).expZ
      have hdisj : Disjoint bSub cSub := by
        rw [Finset.disjoint_left]; intro l hb1 hc1
        have := (Finset.mem_filter.mp (Finset.mem_filter.mp hb1).1).2.2
        have := (Finset.mem_filter.mp (Finset.mem_filter.mp hc1).1).2.2
        omega
      have hsub : bSub ∪ cSub ⊆ Finset.univ.filter fun l : Fin (n + 1) ↦ t ≤ (F l).expZ := by
        intro l hl
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rcases Finset.mem_union.mp hl with hb1 | hc1
        · exact (Finset.mem_filter.mp hb1).2
        · exact (Finset.mem_filter.mp hc1).2
      have hb_eq : (Finset.univ.filter fun i : Fin b ↦ t ≤ sEmb i).card = bSub.card := by
        refine Finset.card_bij (fun i _ ↦ ?_) ?_ ?_ ?_
        · have hmem := Finset.orderEmbOfFin_mem sSet rfl i
          exact (Finset.mem_image.mp hmem).choose
        · intro i hi
          have hmem := Finset.orderEmbOfFin_mem sSet rfl i
          have hspec := (Finset.mem_image.mp hmem).choose_spec
          exact Finset.mem_filter.mpr ⟨hspec.1, by rw [hspec.2]; exact (Finset.mem_filter.mp hi).2⟩
        · intro i₁ _ i₂ _ heq
          have hspec1 := (Finset.mem_image.mp (Finset.orderEmbOfFin_mem sSet rfl i₁)).choose_spec
          have hspec2 := (Finset.mem_image.mp (Finset.orderEmbOfFin_mem sSet rfl i₂)).choose_spec
          apply sEmb.injective
          rw [← hspec1.2, ← hspec2.2, heq]
        · intro l hl
          obtain ⟨hl0, hle⟩ := Finset.mem_filter.mp hl
          have himg : (F l).expZ ∈ Set.range sEmb := by
            rw [Finset.range_orderEmbOfFin]
            exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hl0)
          obtain ⟨i, hi⟩ := himg
          refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hi]; exact hle⟩, ?_⟩
          have hspec := (Finset.mem_image.mp (Finset.orderEmbOfFin_mem sSet rfl i)).choose_spec
          exact hB_inj hspec.1 hl0 (hspec.2.trans hi)
      have hc_eq : (Finset.univ.filter fun j : Fin c ↦ t ≤ n - hEmb j).card = cSub.card := by
        refine Finset.card_bij
          (fun j _ ↦ (Finset.mem_image.mp (Finset.orderEmbOfFin_mem hSet rfl j)).choose) ?_ ?_ ?_
        · intro j hj
          have hspec :=
            (Finset.mem_image.mp (Finset.orderEmbOfFin_mem hSet rfl j)).choose_spec
          have hx_eq :
              (F (Finset.mem_image.mp (Finset.orderEmbOfFin_mem hSet rfl j)).choose).expX =
                hEmb j :=
            hspec.2
          have hy0 :=
            (htypeC_Y0 (Finset.mem_image.mp (Finset.orderEmbOfFin_mem hSet rfl j)).choose hspec.1).1
          have hsum :=
            (F (Finset.mem_image.mp (Finset.orderEmbOfFin_mem hSet rfl j)).choose).sum_eq
          have hle := (Finset.mem_filter.mp hj).2
          refine Finset.mem_filter.mpr ⟨hspec.1, ?_⟩
          omega
        · intro j₁ _ j₂ _ heq
          have hspec1 := (Finset.mem_image.mp (Finset.orderEmbOfFin_mem hSet rfl j₁)).choose_spec
          have hspec2 := (Finset.mem_image.mp (Finset.orderEmbOfFin_mem hSet rfl j₂)).choose_spec
          apply hEmb.injective
          rw [← hspec1.2, ← hspec2.2, heq]
        · intro l hl
          obtain ⟨hl0, hle⟩ := Finset.mem_filter.mp hl
          have himg : (F l).expX ∈ Set.range hEmb := by
            rw [Finset.range_orderEmbOfFin]
            exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hl0)
          obtain ⟨j, hj⟩ := himg
          have hy0 := (htypeC_Y0 l hl0).1
          have hsum := (F l).sum_eq
          refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, ?_⟩
          have hspec := (Finset.mem_image.mp (Finset.orderEmbOfFin_mem hSet rfl j)).choose_spec
          exact hC_inj hspec.1 hl0 (hspec.2.trans hj)
      have hcard_u := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, ← hb_eq, ← hc_eq] at hcard_u
      exact le_trans hcard_u hzt
    have hpos_sub : 1 ≤ (edgeSubmatrix n (fun r ↦ (yEmb r : ℕ)) sEmb hEmb).det :=
      edgeSubmatrix_det_pos n hbc_le _
        (fun _ _ hlt ↦ Fin.lt_def.mp (yEmb.lt_iff_lt.mpr hlt))
        (fun r ↦ Nat.lt_succ_iff.mp (yEmb r).isLt)
        sEmb (fun _ _ hlt ↦ sEmb.lt_iff_lt.mpr hlt) hs_bounds
        hEmb (fun _ _ hlt ↦ hEmb.lt_iff_lt.mpr hlt) hh_bounds
        hY_red hX_red hZ_red
    -- Peel all `monoCols.card` pure-monomial columns from `edgeFormMatrix F`:
    -- Reindex rows by `monoRows ⊕ remRows` and columns by `monoCols ⊕ (typeB ⊕ typeC)`:
    let mCard := monoCols.card
    let monoColEmb : Fin mCard ↪o Fin (n + 1) := monoCols.orderEmbOfFin rfl
    have hbc_exists : ∃ bcCol : Fin (b + c) → Fin (n + 1),
        Function.Injective bcCol ∧
        (∀ l : Fin (b + c), 0 < (F (bcCol l)).expZ) ∧
        (∀ (l : Fin (b + c)) (hl : (l : ℕ) < b),
          (F (bcCol l)).expX = 0 ∧ (F (bcCol l)).expZ = sEmb ⟨l, hl⟩) ∧
        (∀ (l : Fin (b + c)) (_ : ¬ (l : ℕ) < b),
          (F (bcCol l)).expX = hEmb ⟨(l : ℕ) - b, by omega⟩ ∧
          (F (bcCol l)).expZ = n - hEmb ⟨(l : ℕ) - b, by omega⟩) := by
      let f : Fin (b + c) → Fin (n + 1) := fun l ↦
        if hl : (l : ℕ) < b then
          (Finset.mem_image.mp (Finset.orderEmbOfFin_mem sSet rfl ⟨l, hl⟩)).choose
        else
          (Finset.mem_image.mp
            (Finset.orderEmbOfFin_mem hSet rfl ⟨(l : ℕ) - b, by omega⟩)).choose
      have hfB : ∀ (l : Fin (b + c)) (hl : (l : ℕ) < b),
          f l ∈ typeBCols ∧ (F (f l)).expZ = sEmb ⟨l, hl⟩ := by
        intro l hl
        dsimp [f]
        simp only [hl, ↓reduceDIte]
        exact (Finset.mem_image.mp (Finset.orderEmbOfFin_mem sSet rfl ⟨l, hl⟩)).choose_spec
      have hfC : ∀ (l : Fin (b + c)) (hl : ¬ (l : ℕ) < b),
          f l ∈ typeCCols ∧ (F (f l)).expX = hEmb ⟨(l : ℕ) - b, by omega⟩ := by
        intro l hl
        dsimp [f]
        simp only [hl, ↓reduceDIte]
        exact (Finset.mem_image.mp
          (Finset.orderEmbOfFin_mem hSet rfl ⟨(l : ℕ) - b, by omega⟩)).choose_spec
      refine ⟨f, ?_, ?_, ?_, ?_⟩
      · intro l₁ l₂ heq
        by_cases h1 : (l₁ : ℕ) < b <;> by_cases h2 : (l₂ : ℕ) < b
        · have hs1 := hfB l₁ h1
          have hs2 := hfB l₂ h2
          have hinj_s := sEmb.injective
            (hs1.2.symm.trans ((congrArg (fun x ↦ (F x).expZ) heq).trans hs2.2))
          exact Fin.ext (by simpa using congrArg (fun x : Fin b ↦ (x : ℕ)) hinj_s)
        · have hx1 := (Finset.mem_filter.mp (hfB l₁ h1).1).2.2
          have hx2 := (Finset.mem_filter.mp (hfC l₂ h2).1).2.2
          rw [heq] at hx1; omega
        · have hx1 := (Finset.mem_filter.mp (hfC l₁ h1).1).2.2
          have hx2 := (Finset.mem_filter.mp (hfB l₂ h2).1).2.2
          rw [heq] at hx1; omega
        · have hc1 := hfC l₁ h1
          have hc2 := hfC l₂ h2
          have hinj_h := hEmb.injective
            (hc1.2.symm.trans ((congrArg (fun x ↦ (F x).expX) heq).trans hc2.2))
          have hval := congrArg Fin.val hinj_h
          dsimp at hval
          exact Fin.ext (by omega)
      · intro l
        by_cases hl : (l : ℕ) < b
        · exact (Finset.mem_filter.mp (hfB l hl).1).2.1
        · exact (Finset.mem_filter.mp (hfC l hl).1).2.1
      · intro l hl
        exact ⟨(Finset.mem_filter.mp (hfB l hl).1).2.2, (hfB l hl).2⟩
      · intro l hl
        have hc := hfC l hl
        have hy0 := (htypeC_Y0 (f l) hc.1).1
        have hsum := (F (f l)).sum_eq
        exact ⟨hc.2, by omega⟩
    obtain ⟨bcColFun, hbcCol_inj, hbcCol_Zpos, hbcCol_B, hbcCol_C⟩ := hbc_exists
    let colFun : Fin (mCard + (b + c)) → Fin (n + 1) := fun k ↦
      if hk : (k : ℕ) < mCard then monoColEmb ⟨k, hk⟩ else bcColFun ⟨(k : ℕ) - mCard, by omega⟩
    have hcolFun_inj : Function.Injective colFun := by
      intro k₁ k₂ heq
      dsimp [colFun] at heq
      split_ifs at heq with h1 h2 h2
      · have h_eq := monoColEmb.injective heq
        exact Fin.ext (by simpa using congrArg (fun x : Fin mCard ↦ (x : ℕ)) h_eq)
      · have hm1 : monoColEmb ⟨k₁, h1⟩ ∈ monoCols := Finset.orderEmbOfFin_mem monoCols rfl ⟨k₁, h1⟩
        have hz0 := (Finset.mem_filter.mp hm1).2
        have hzpos := hbcCol_Zpos ⟨(k₂ : ℕ) - mCard, by omega⟩
        rw [← heq] at hzpos; omega
      · have hm2 : monoColEmb ⟨k₂, h2⟩ ∈ monoCols := Finset.orderEmbOfFin_mem monoCols rfl ⟨k₂, h2⟩
        have hz0 := (Finset.mem_filter.mp hm2).2
        have hzpos := hbcCol_Zpos ⟨(k₁ : ℕ) - mCard, by omega⟩
        rw [heq] at hzpos; omega
      · have := congrArg Fin.val (hbcCol_inj heq)
        dsimp at this
        exact Fin.ext (by omega)
    let rowFun : Fin (mCard + (b + c)) → Fin (n + 1) := fun k ↦
      if hk : (k : ℕ) < mCard then
        ⟨(F (monoColEmb ⟨k, hk⟩)).expX, by have := (F (monoColEmb ⟨k, hk⟩)).sum_eq; omega⟩
      else
        yEmb ⟨(k : ℕ) - mCard, by omega⟩
    have hrowFun_inj : Function.Injective rowFun := by
      intro k₁ k₂ heq
      dsimp [rowFun] at heq
      split_ifs at heq with h1 h2 h2
      · have hm1 : monoColEmb ⟨k₁, h1⟩ ∈ monoCols := Finset.orderEmbOfFin_mem monoCols rfl ⟨k₁, h1⟩
        have hm2 : monoColEmb ⟨k₂, h2⟩ ∈ monoCols := Finset.orderEmbOfFin_mem monoCols rfl ⟨k₂, h2⟩
        have h_eq := monoColEmb.injective (hmono_inj hm1 hm2 heq)
        exact Fin.ext (by simpa using congrArg (fun x : Fin mCard ↦ (x : ℕ)) h_eq)
      · have hm1 := Finset.orderEmbOfFin_mem monoCols rfl ⟨k₁, h1⟩
        have hmem_mono : (⟨(F (monoColEmb ⟨k₁, h1⟩)).expX,
            by have := (F (monoColEmb ⟨k₁, h1⟩)).sum_eq; omega⟩ : Fin (n + 1)) ∈ monoRows :=
          Finset.mem_image_of_mem _ hm1
        have hmem_rem : yEmb ⟨(k₂ : ℕ) - mCard, by omega⟩ ∈ remRows :=
          Finset.orderEmbOfFin_mem remRows hrem_card _
        rw [← heq] at hmem_rem
        exact False.elim ((Finset.mem_sdiff.mp hmem_rem).2 hmem_mono)
      · have hm2 := Finset.orderEmbOfFin_mem monoCols rfl ⟨k₂, h2⟩
        have hmem_mono : (⟨(F (monoColEmb ⟨k₂, h2⟩)).expX,
            by have := (F (monoColEmb ⟨k₂, h2⟩)).sum_eq; omega⟩ : Fin (n + 1)) ∈ monoRows :=
          Finset.mem_image_of_mem _ hm2
        have hmem_rem : yEmb ⟨(k₁ : ℕ) - mCard, by omega⟩ ∈ remRows :=
          Finset.orderEmbOfFin_mem remRows hrem_card _
        rw [heq] at hmem_rem
        exact False.elim ((Finset.mem_sdiff.mp hmem_rem).2 hmem_mono)
      · have := congrArg Fin.val (yEmb.injective heq)
        dsimp at this
        exact Fin.ext (by omega)
    let eCard : Fin (mCard + (b + c)) ≃ Fin (n + 1) := finCongr hpart_card
    let rowEquiv : Fin (mCard + (b + c)) ≃ Fin (n + 1) :=
      (Equiv.ofBijective (eCard.symm ∘ rowFun)
        (Finite.injective_iff_bijective.mp (eCard.symm.injective.comp hrowFun_inj))).trans eCard
    let colEquiv : Fin (mCard + (b + c)) ≃ Fin (n + 1) :=
      (Equiv.ofBijective (eCard.symm ∘ colFun)
        (Finite.injective_iff_bijective.mp (eCard.symm.injective.comp hcolFun_inj))).trans eCard
    have hrow_apply : ∀ k, rowEquiv k = rowFun k := fun k ↦ by
      dsimp [rowEquiv]; exact eCard.apply_symm_apply (rowFun k)
    have hcol_apply : ∀ k, colEquiv k = colFun k := fun k ↦ by
      dsimp [colEquiv]; exact eCard.apply_symm_apply (colFun k)
    let Bmat : Matrix (Fin (mCard + (b + c))) (Fin (mCard + (b + c))) ℤ :=
      (edgeFormMatrix F).submatrix rowFun colFun
    have hBdet_ne : Bmat.det ≠ 0 → (edgeFormMatrix F).det ≠ 0 := by
      intro hBne hF0
      apply hBne
      have hsub_eq : Bmat = (edgeFormMatrix F).submatrix rowEquiv colEquiv := by
        ext r l; simp [Bmat, hrow_apply, hcol_apply]
      rw [hsub_eq]
      let σ : Equiv.Perm (Fin (n + 1)) := colEquiv.symm.trans rowEquiv
      have hconv : (edgeFormMatrix F).submatrix rowEquiv colEquiv =
          ((edgeFormMatrix F).submatrix σ id).reindex colEquiv.symm colEquiv.symm := by
        ext r l; simp [σ]
      rw [hconv, Matrix.det_reindex_self, Matrix.det_permute, hF0, mul_zero]
    apply hBdet_ne
    -- Peel the first `mCard` identity-like columns of `Bmat` by induction on `m`:
    have hblock_det : ∀ (m : ℕ) (R : Fin (m + (b + c)) → Fin (n + 1))
        (C : Fin m → Fin (n + 1)) (hR_inj : Function.Injective R)
        (hRC : ∀ i : Fin m, (F (C i)).expZ = 0 ∧
          R ⟨i, by omega⟩ = ⟨(F (C i)).expX, by have := (F (C i)).sum_eq; omega⟩)
        (hrem : ∀ k : Fin (b + c), R ⟨m + k, by omega⟩ = yEmb k),
        (Matrix.of fun r l : Fin (m + (b + c)) ↦
          edgeCoeff
            (F (if hl : (l : ℕ) < m then C ⟨l, hl⟩ else bcColFun ⟨(l : ℕ) - m, by omega⟩)).expX
            (F (if hl : (l : ℕ) < m then C ⟨l, hl⟩ else bcColFun ⟨(l : ℕ) - m, by omega⟩)).expZ
            (R r)).det =
          (edgeSubmatrix n (fun r ↦ (yEmb r : ℕ)) sEmb hEmb).det := by
      intro m
      induction m with
      | zero =>
        intro R C _ _ hrem
        let e0 : Fin (b + c) ≃ Fin (0 + (b + c)) := finCongr (Nat.zero_add (b + c)).symm
        let Mz := Matrix.of fun r l : Fin (0 + (b + c)) ↦
          edgeCoeff
            (F (if hl : (l : ℕ) < 0 then C ⟨l, hl⟩ else bcColFun ⟨(l : ℕ) - 0, by omega⟩)).expX
            (F (if hl : (l : ℕ) < 0 then C ⟨l, hl⟩ else bcColFun ⟨(l : ℕ) - 0, by omega⟩)).expZ
            (R r)
        change Mz.det = _
        rw [← Matrix.det_reindex_self e0.symm Mz]
        congr 1
        ext r l
        dsimp [Mz, e0, edgeSubmatrix]
        have hr_eq : R ⟨0 + (r : ℕ), by omega⟩ = yEmb r := hrem r
        have hrr : finCongr (Nat.zero_add (b + c)).symm r = ⟨0 + (r : ℕ), by omega⟩ := by
          ext; simp
        rw [hrr, hr_eq]
        by_cases hlb : (l : ℕ) < b
        · simp only [hlb, ↓reduceDIte]
          rw [(hbcCol_B l hlb).1, (hbcCol_B l hlb).2]
        · simp only [hlb, ↓reduceDIte]
          rw [(hbcCol_C l hlb).1, (hbcCol_C l hlb).2]
      | succ m' ihm =>
        intro R C hR_inj hRC hrem
        let eFin : Fin ((m' + (b + c)) + 1) ≃ Fin (m' + 1 + (b + c)) := finCongr (by omega)
        let M0 := Matrix.of fun r l : Fin (m' + 1 + (b + c)) ↦
          edgeCoeff
            (F (if hl : (l : ℕ) < m' + 1 then C ⟨l, hl⟩
                else bcColFun ⟨(l : ℕ) - (m' + 1), by omega⟩)).expX
            (F (if hl : (l : ℕ) < m' + 1 then C ⟨l, hl⟩
                else bcColFun ⟨(l : ℕ) - (m' + 1), by omega⟩)).expZ
            (R r)
        change M0.det = _
        let M1 := M0.submatrix eFin eFin
        have hM1 : M0.det = M1.det := (Matrix.det_reindex_self eFin.symm M0).symm
        rw [hM1]
        have h1 : M1 0 0 = 1 := by
          dsimp [M1, M0, eFin]
          obtain ⟨hz0, hr0⟩ := hRC 0
          have hidx0 :
              finCongr (by omega : (m' + (b + c)) + 1 = m' + 1 + (b + c)) 0 =
                ⟨(0 : Fin (m' + 1)).val, by omega⟩ := by
            ext; simp
          rw [hidx0, hr0]
          dsimp only
          rw [hz0]
          unfold edgeCoeff
          simp
        have h0 : ∀ r : Fin ((m' + (b + c)) + 1), r ≠ 0 → M1 r 0 = 0 := by
          intro r hr
          have he0_lt : ((eFin 0 : Fin (m' + 1 + (b + c))) : ℕ) < m' + 1 := by
            simp [eFin]
          have he0_idx : (⟨(eFin 0 : ℕ), he0_lt⟩ : Fin (m' + 1)) = 0 := by
            ext; simp [eFin]
          change edgeCoeff (F (if hl : (eFin 0 : ℕ) < m' + 1 then C ⟨(eFin 0 : ℕ), hl⟩ else _)).expX
            (F (if hl : (eFin 0 : ℕ) < m' + 1 then C ⟨(eFin 0 : ℕ), hl⟩ else _)).expZ
            (R (eFin r)) = 0
          simp only [he0_lt, ↓reduceDIte, he0_idx]
          obtain ⟨hz0, hr0⟩ := hRC 0
          rw [hz0]
          unfold edgeCoeff
          have hne_val : (R (eFin r) : ℕ) ≠ (F (C 0)).expX := by
            intro heq
            have hR_eq : R (eFin r) = R ⟨(0 : Fin (m' + 1)).val, by omega⟩ := by
              rw [hr0]; ext; exact heq
            have h_eq := hR_inj hR_eq
            apply hr
            ext
            exact congrArg (fun x : Fin (m' + 1 + (b + c)) ↦ (x : ℕ)) h_eq
          by_cases hle : (F (C 0)).expX ≤ (R (eFin r) : ℕ)
          · have hch0 : (0 : ℕ).choose ((R (eFin r) : ℕ) - (F (C 0)).expX) = 0 :=
              Nat.choose_eq_zero_of_lt (by omega)
            simp only [hle, ↓reduceIte, hch0, Nat.cast_zero]
          · simp only [hle, ↓reduceIte]
        rw [det_single_one_col M1 0 0 h1 h0]
        simp only [Fin.val_zero, add_zero, pow_zero, one_mul, Fin.succAbove_zero]
        let R' : Fin (m' + (b + c)) → Fin (n + 1) := fun r ↦ R (eFin r.succ)
        let C' : Fin m' → Fin (n + 1) := fun i ↦ C i.succ
        have hsub_eq : M1.submatrix Fin.succ Fin.succ =
            Matrix.of fun r l : Fin (m' + (b + c)) ↦
              edgeCoeff
                (F (if hl : (l : ℕ) < m' then C' ⟨l, hl⟩
                    else bcColFun ⟨(l : ℕ) - m', by omega⟩)).expX
                (F (if hl : (l : ℕ) < m' then C' ⟨l, hl⟩
                    else bcColFun ⟨(l : ℕ) - m', by omega⟩)).expZ
                (R' r) := by
          ext r l
          dsimp [M1, M0, eFin, R', C']
          by_cases hl : (l : ℕ) < m'
          · have hl1 : (l : ℕ) + 1 < m' + 1 := by omega
            simp only [hl, hl1, ↓reduceDIte]
          · have hl1 : ¬ ((l : ℕ) + 1 < m' + 1) := by omega
            simp only [hl, hl1, ↓reduceDIte]
            have hidx : (⟨(l : ℕ) + 1 - (m' + 1), by omega⟩ : Fin (b + c)) =
                ⟨(l : ℕ) - m', by omega⟩ := by
              ext; dsimp; omega
            rw [hidx]
        rw [hsub_eq]
        exact ihm R' C' (hR_inj.comp (eFin.injective.comp (Fin.succ_injective _)))
          (fun i ↦ by
            obtain ⟨hz, hr⟩ := hRC i.succ
            refine ⟨hz, ?_⟩
            dsimp [R', C', eFin]
            simpa using hr)
          (fun k ↦ by
            dsimp [R', eFin]
            have hidx : (⟨(m' + (k : ℕ)) + 1, by omega⟩ : Fin (m' + 1 + (b + c))) =
                ⟨(m' + 1) + (k : ℕ), by omega⟩ := by ext; dsimp; omega
            simpa [hidx] using hrem k)
    have hB_eq : Bmat.det = (edgeSubmatrix n (fun r ↦ (yEmb r : ℕ)) sEmb hEmb).det :=
      hblock_det mCard rowFun monoColEmb hrowFun_inj
        (fun i ↦ ⟨(Finset.mem_filter.mp (Finset.orderEmbOfFin_mem monoCols rfl i)).2, by
          dsimp [rowFun]; simp [i.isLt]⟩)
        (fun k ↦ by
          dsimp [rowFun]
          have hnlt : ¬ (mCard + (k : ℕ) < mCard) := by omega
          simp only [hnlt, ↓reduceDIte]
          congr 1; ext; dsimp; omega)
    rw [hB_eq]
    omega

/-- `X`-exponent of the `m`-th hyperplane in the `choice`-selected odd-dimensional radical
arrangement in `ℙ^(2r + 1)`. -/
def oddRadicalExpX (r : ℕ) (choice : Fin r → Bool) (m : Fin (3 * r + 3)) : ℕ :=
  let n := 2 * r + 1
  if hm : (m : ℕ) < 3 then
    if (m : ℕ) = 0 then n else 0
  else
    let j : Fin r := ⟨((m : ℕ) - 3) / 3, by have := m.isLt; omega⟩
    let d := (j : ℕ) + 1
    if ((m : ℕ) - 3) % 3 = 0 then
      if choice j then d else n - d
    else if ((m : ℕ) - 3) % 3 = 1 then
      0
    else
      if choice j then n - d else d

/-- `Y`-exponent of the `m`-th hyperplane in the `choice`-selected odd-dimensional radical
arrangement in `ℙ^(2r + 1)`. -/
def oddRadicalExpY (r : ℕ) (choice : Fin r → Bool) (m : Fin (3 * r + 3)) : ℕ :=
  let n := 2 * r + 1
  if hm : (m : ℕ) < 3 then
    if (m : ℕ) = 0 then 0 else if (m : ℕ) = 1 then n else 0
  else
    let j : Fin r := ⟨((m : ℕ) - 3) / 3, by have := m.isLt; omega⟩
    let d := (j : ℕ) + 1
    if ((m : ℕ) - 3) % 3 = 0 then
      if choice j then n - d else d
    else if ((m : ℕ) - 3) % 3 = 1 then
      if choice j then d else n - d
    else
      0

/-- `Z`-exponent of the `m`-th hyperplane in the `choice`-selected odd-dimensional radical
arrangement in `ℙ^(2r + 1)`. -/
def oddRadicalExpZ (r : ℕ) (choice : Fin r → Bool) (m : Fin (3 * r + 3)) : ℕ :=
  let n := 2 * r + 1
  if hm : (m : ℕ) < 3 then
    if (m : ℕ) = 0 then 0 else if (m : ℕ) = 1 then 0 else n
  else
    let j : Fin r := ⟨((m : ℕ) - 3) / 3, by have := m.isLt; omega⟩
    let d := (j : ℕ) + 1
    if ((m : ℕ) - 3) % 3 = 0 then
      0
    else if ((m : ℕ) - 3) % 3 = 1 then
      if choice j then n - d else d
    else
      if choice j then d else n - d

/-- The `3r + 3` hyperplanes of the `choice`-selected odd-dimensional three-mark radical
arrangement in `ℙ^(2r + 1)` (`Theorem 3.1` of `ThreeMarks.pdf`, `2^r` arrangements). -/
def oddRadicalForm (r : ℕ) (choice : Fin r → Bool) (m : Fin (3 * r + 3)) :
    EdgeForm (2 * r + 1) where
  expX := oddRadicalExpX r choice m
  expY := oddRadicalExpY r choice m
  expZ := oddRadicalExpZ r choice m
  sum_eq := by
    dsimp [oddRadicalExpX, oddRadicalExpY, oddRadicalExpZ]
    have := m.isLt
    split_ifs <;> omega
  is_edge := by
    dsimp [oddRadicalExpX, oddRadicalExpY, oddRadicalExpZ]
    split_ifs <;> simp

lemma oddRadicalForm_injective (r : ℕ) (choice : Fin r → Bool) :
    Function.Injective (oddRadicalForm r choice) := by
  intro m₁ m₂ heq
  have hx : oddRadicalExpX r choice m₁ = oddRadicalExpX r choice m₂ :=
    congrArg EdgeForm.expX heq
  have hy : oddRadicalExpY r choice m₁ = oddRadicalExpY r choice m₂ :=
    congrArg EdgeForm.expY heq
  have hz : oddRadicalExpZ r choice m₁ = oddRadicalExpZ r choice m₂ :=
    congrArg EdgeForm.expZ heq
  dsimp [oddRadicalExpX, oddRadicalExpY, oddRadicalExpZ] at hx hy hz
  have hm1_lt := m₁.isLt
  have hm2_lt := m₂.isLt
  by_cases h1 : (m₁ : ℕ) < 3 <;> by_cases h2 : (m₂ : ℕ) < 3
  · simp only [h1, h2, ↓reduceDIte] at hx hy hz
    split_ifs at hx hy hz <;> (apply Fin.ext; omega)
  · simp only [h1, h2, ↓reduceDIte] at hx hy hz
    split_ifs at hx hy hz <;> omega
  · simp only [h1, h2, ↓reduceDIte] at hx hy hz
    split_ifs at hx hy hz <;> omega
  · simp only [h1, h2, ↓reduceDIte] at hx hy hz
    have hc_eq : ((m₁ : ℕ) - 3) % 3 = ((m₂ : ℕ) - 3) % 3 := by
      split_ifs at hx hy hz <;> omega
    have hj_eq : ((m₁ : ℕ) - 3) / 3 = ((m₂ : ℕ) - 3) / 3 := by
      split_ifs at hx hy hz <;> omega
    apply Fin.ext
    omega

lemma oddRadicalForm_mark_count (r : ℕ) (choice : Fin r → Bool)
    {t : ℕ} (ht1 : 1 ≤ t) (_htn : t ≤ 2 * r + 1) :
    (Finset.univ.filter fun m : Fin (3 * r + 3) ↦
        t ≤ (oddRadicalForm r choice m).expX).card ≤ (2 * r + 1) + 1 - t ∧
      (Finset.univ.filter fun m : Fin (3 * r + 3) ↦
        t ≤ (oddRadicalForm r choice m).expY).card ≤ (2 * r + 1) + 1 - t ∧
      (Finset.univ.filter fun m : Fin (3 * r + 3) ↦
        t ≤ (oddRadicalForm r choice m).expZ).card ≤ (2 * r + 1) + 1 - t := by
  let n := 2 * r + 1
  have hinj_bound : ∀ (proj : EdgeForm n → ℕ),
      (∀ m₁ m₂ : Fin (3 * r + 3), 0 < proj (oddRadicalForm r choice m₁) →
        proj (oddRadicalForm r choice m₁) = proj (oddRadicalForm r choice m₂) → m₁ = m₂) →
      (∀ m : Fin (3 * r + 3), proj (oddRadicalForm r choice m) ≤ n) →
      (Finset.univ.filter fun m : Fin (3 * r + 3) ↦
        t ≤ proj (oddRadicalForm r choice m)).card ≤ n + 1 - t := by
    intro proj hinj_pos hle_n
    have hle_ico : (Finset.univ.filter fun m : Fin (3 * r + 3) ↦
          t ≤ proj (oddRadicalForm r choice m)).card ≤
        (Finset.Ico t (n + 1)).card :=
      Finset.card_le_card_of_injOn (fun m ↦ proj (oddRadicalForm r choice m))
        (fun m hm ↦ Finset.mem_Ico.mpr
          ⟨(Finset.mem_filter.mp hm).2, Nat.lt_succ_of_le (hle_n m)⟩)
        (fun m₁ hm₁ m₂ _ heq ↦
          hinj_pos m₁ m₂ (lt_of_lt_of_le (by omega) (Finset.mem_filter.mp hm₁).2) heq)
    rwa [Nat.card_Ico] at hle_ico
  have hboundX : ∀ m, (oddRadicalForm r choice m).expX ≤ n := fun m ↦ by
    have := (oddRadicalForm r choice m).sum_eq; omega
  have hboundY : ∀ m, (oddRadicalForm r choice m).expY ≤ n := fun m ↦ by
    have := (oddRadicalForm r choice m).sum_eq; omega
  have hboundZ : ∀ m, (oddRadicalForm r choice m).expZ ≤ n := fun m ↦ by
    have := (oddRadicalForm r choice m).sum_eq; omega
  refine ⟨hinj_bound EdgeForm.expX ?_ hboundX,
    hinj_bound EdgeForm.expY ?_ hboundY,
    hinj_bound EdgeForm.expZ ?_ hboundZ⟩
  · intro m₁ m₂ hpos heq
    apply Fin.ext
    change 0 < oddRadicalExpX r choice m₁ at hpos
    change oddRadicalExpX r choice m₁ = oddRadicalExpX r choice m₂ at heq
    dsimp [oddRadicalExpX] at hpos heq
    have hm1_lt := m₁.isLt
    have hm2_lt := m₂.isLt
    by_cases h1 : (m₁ : ℕ) < 3 <;> by_cases h2 : (m₂ : ℕ) < 3
    · simp only [h1, h2, ↓reduceDIte] at hpos heq
      split_ifs at hpos heq <;> omega
    · simp only [h1, h2, ↓reduceDIte] at hpos heq
      split_ifs at hpos heq <;> omega
    · simp only [h1, h2, ↓reduceDIte] at hpos heq
      split_ifs at hpos heq <;> omega
    · simp only [h1, h2, ↓reduceDIte] at hpos heq
      by_cases hj_eq : ((m₁ : ℕ) - 3) / 3 = ((m₂ : ℕ) - 3) / 3
      · have hch : choice ⟨((m₁ : ℕ) - 3) / 3, by omega⟩ =
            choice ⟨((m₂ : ℕ) - 3) / 3, by omega⟩ := by
          congr 1; ext; exact hj_eq
        rw [hch] at hpos heq
        split_ifs at hpos heq <;> omega
      · split_ifs at hpos heq <;> omega
  · intro m₁ m₂ hpos heq
    apply Fin.ext
    change 0 < oddRadicalExpY r choice m₁ at hpos
    change oddRadicalExpY r choice m₁ = oddRadicalExpY r choice m₂ at heq
    dsimp [oddRadicalExpY] at hpos heq
    have hm1_lt := m₁.isLt
    have hm2_lt := m₂.isLt
    by_cases h1 : (m₁ : ℕ) < 3 <;> by_cases h2 : (m₂ : ℕ) < 3
    · simp only [h1, h2, ↓reduceDIte] at hpos heq
      split_ifs at hpos heq <;> omega
    · simp only [h1, h2, ↓reduceDIte] at hpos heq
      split_ifs at hpos heq <;> omega
    · simp only [h1, h2, ↓reduceDIte] at hpos heq
      split_ifs at hpos heq <;> omega
    · simp only [h1, h2, ↓reduceDIte] at hpos heq
      by_cases hj_eq : ((m₁ : ℕ) - 3) / 3 = ((m₂ : ℕ) - 3) / 3
      · have hch : choice ⟨((m₁ : ℕ) - 3) / 3, by omega⟩ =
            choice ⟨((m₂ : ℕ) - 3) / 3, by omega⟩ := by
          congr 1; ext; exact hj_eq
        rw [hch] at hpos heq
        split_ifs at hpos heq <;> omega
      · split_ifs at hpos heq <;> omega
  · intro m₁ m₂ hpos heq
    apply Fin.ext
    change 0 < oddRadicalExpZ r choice m₁ at hpos
    change oddRadicalExpZ r choice m₁ = oddRadicalExpZ r choice m₂ at heq
    dsimp [oddRadicalExpZ] at hpos heq
    have hm1_lt := m₁.isLt
    have hm2_lt := m₂.isLt
    by_cases h1 : (m₁ : ℕ) < 3 <;> by_cases h2 : (m₂ : ℕ) < 3
    · simp only [h1, h2, ↓reduceDIte] at hpos heq
      split_ifs at hpos heq <;> omega
    · simp only [h1, h2, ↓reduceDIte] at hpos heq
      split_ifs at hpos heq <;> omega
    · simp only [h1, h2, ↓reduceDIte] at hpos heq
      split_ifs at hpos heq <;> omega
    · simp only [h1, h2, ↓reduceDIte] at hpos heq
      by_cases hj_eq : ((m₁ : ℕ) - 3) / 3 = ((m₂ : ℕ) - 3) / 3
      · have hch : choice ⟨((m₁ : ℕ) - 3) / 3, by omega⟩ =
            choice ⟨((m₂ : ℕ) - 3) / 3, by omega⟩ := by
          congr 1; ext; exact hj_eq
        rw [hch] at hpos heq
        split_ifs at hpos heq <;> omega
      · split_ifs at hpos heq <;> omega

/-- **Theorem 3.1 (`ThreeMarks.pdf` — Arbitrary Odd-Dimensional `2^r` Radical Arrangements Are in
General Position):** For *every* `r : ℕ` (`n = 2r + 1`), *every* choice `choice : Fin r → Bool`
among the `2^r` odd-dimensional three-mark radical arrangements of `q = 3r + 3` hyperplanes in
`ℙ^(2r + 1)`, and *every* `(2r + 2)`-element subset `ι : Fin (2r + 2) ↪ Fin (3r + 3)`, the selected
`(2r + 2)` hyperplanes have non-vanishing monomial-coefficient determinant over `ℤ` (and `ℚ`). -/
theorem odd_radical_arrangement_det_ne_zero (r : ℕ) (choice : Fin r → Bool)
    (ι : Fin ((2 * r + 1) + 1) ↪ Fin (3 * r + 3)) :
    (edgeFormMatrix (fun l ↦ oddRadicalForm r choice (ι l))).det ≠ 0 := by
  apply edgeFormMatrix_det_ne_zero
  · exact (oddRadicalForm_injective r choice).comp ι.injective
  · intro t ht1 htn
    refine le_trans (Finset.card_le_card_of_injOn ι (fun l hl ↦ ?_)
      (fun _ _ _ _ h ↦ ι.injective h)) (oddRadicalForm_mark_count r choice ht1 htn).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hl).2⟩
  · intro t ht1 htn
    refine le_trans (Finset.card_le_card_of_injOn ι (fun l hl ↦ ?_)
      (fun _ _ _ _ h ↦ ι.injective h)) (oddRadicalForm_mark_count r choice ht1 htn).2.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hl).2⟩
  · intro t ht1 htn
    refine le_trans (Finset.card_le_card_of_injOn ι (fun l hl ↦ ?_)
      (fun _ _ _ _ h ↦ ι.injective h)) (oddRadicalForm_mark_count r choice ht1 htn).2.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hl).2⟩

/-- Rational general-position corollary: every `(2r + 2)`-subset of any of the `2^r` odd-dimensional
three-mark radical hyperplane arrangements has non-zero determinant over `ℚ`. -/
theorem odd_radical_arrangement_rat_det_ne_zero (r : ℕ) (choice : Fin r → Bool)
    (ι : Fin ((2 * r + 1) + 1) ↪ Fin (3 * r + 3)) :
    ((edgeFormMatrix (fun l ↦ oddRadicalForm r choice (ι l))).map (Int.castRingHom ℚ)).det ≠ 0 := by
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
  simpa using odd_radical_arrangement_det_ne_zero r choice ι

end ArithmeticJets.ThreeMarksGeneralPosition
