/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Minkowski Theta Profiles, Laplace Uniqueness, & `GL_n(ℤ)` Spectrum Invariance

This module formalizes Theory Roadmap Pillar #2 (`README.md`, `ArithmeticJetTheory.tex` §6.1):

1. **Laplace / Dirichlet Uniqueness of Gaussian Theta Profiles (`theta_profile_unique`)**:
   For finite real-weighted Gaussian profiles `Θ(t) = ∑_{ℓ ∈ S} w(ℓ) exp(-π t ℓ)`, agreement on any
   unbounded ray `t ≥ T₀` uniquely determines both the nonzero-weighted squared-length support `S`
   and every multiplicity weight `w(ℓ)`.
2. **Effective Asymptotic Separation & Nonrational Witness (`theta_eventually_ne_of_ne`,
   `theta_separation_witness`)**:
   Any two profiles with distinct nonzero-weighted spectra differ strictly at every `t` above an
   explicit real threshold `T_sep`, illustrated unconditionally on the nonrational squared
   lengths `{1, √2}` vs. `{1, √3}`.
3. **Unimodular `GL_n(ℤ)` Basis-Invariance (`sq_length_spectrum_gl_invariant`,
   `trunc_theta_gl_invariant`)**:
   Right-multiplying a lattice generator matrix `G` by `U ∈ GL_n(ℤ)` induces a bijection on `ℤ^n`
   preserving Euclidean squared lengths, sublevel shells, and every truncated Gaussian theta sum
   (contrasting with the `10×` `ℓ^∞` basis jump of `ℚ(√101)`).
4. **Arakelov Covolume–Slope Coupling (`arakelov_theta_covolume_step`,
   `arakelov_cumul_covolume_step`)**:
   Connects both the single-level ratio `(M_j / V_j^n) / (M_{j-1} / V_{j-1}^n)` (with its explicit
   `- (1 / n) log M_{j-1}` shift) and the cumulative norm-product covolume ratio
   `((∏_{m=1}^j M_m) / V_j^n) / ((∏_{m=1}^{j-1} M_m) / V_{j-1}^n)` (with exact equality `log T_j`)
   to the Arakelov Bost–Harder–Narasimhan transition height `T_j = M_j^(1/n) * (V_{j-1} / V_j)`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ArithmeticJets.MinkowskiTheta

open Finset

/-! ## Section 1: Weighted Gaussian Theta Profiles & Effective Laplace Uniqueness -/

/-- Finite weighted Gaussian theta profile `Θ_{S, w}(t) = ∑_{ℓ ∈ S} w(ℓ) exp(-π t ℓ)`. -/
noncomputable def thetaProfile (S : Finset ℝ) (w : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ ℓ ∈ S, w ℓ * Real.exp (-Real.pi * t * ℓ)

lemma thetaProfile_sub_eq_filtered (S₁ S₂ : Finset ℝ) (w₁ w₂ : ℝ → ℝ) (t : ℝ) :
    let d : ℝ → ℝ := fun ℓ ↦ (if ℓ ∈ S₁ then w₁ ℓ else 0) - (if ℓ ∈ S₂ then w₂ ℓ else 0)
    thetaProfile S₁ w₁ t - thetaProfile S₂ w₂ t =
      thetaProfile ((S₁ ∪ S₂).filter fun ℓ ↦ d ℓ ≠ 0) d t := by
  classical
  intro d
  unfold thetaProfile
  have h1 : ∑ ℓ ∈ S₁, w₁ ℓ * Real.exp (-Real.pi * t * ℓ) =
      ∑ ℓ ∈ S₁ ∪ S₂, (if ℓ ∈ S₁ then w₁ ℓ else 0) * Real.exp (-Real.pi * t * ℓ) := by
    rw [← sum_subset subset_union_left (fun ℓ _ hnot ↦ by simp [hnot])]
    apply sum_congr rfl
    intro ℓ hℓ
    simp [hℓ]
  have h2 : ∑ ℓ ∈ S₂, w₂ ℓ * Real.exp (-Real.pi * t * ℓ) =
      ∑ ℓ ∈ S₁ ∪ S₂, (if ℓ ∈ S₂ then w₂ ℓ else 0) * Real.exp (-Real.pi * t * ℓ) := by
    rw [← sum_subset subset_union_right (fun ℓ _ hnot ↦ by simp [hnot])]
    apply sum_congr rfl
    intro ℓ hℓ
    simp [hℓ]
  rw [h1, h2, ← sum_sub_distrib]
  have hdiff :
      ∑ ℓ ∈ S₁ ∪ S₂,
        ((if ℓ ∈ S₁ then w₁ ℓ else 0) * Real.exp (-Real.pi * t * ℓ) -
          (if ℓ ∈ S₂ then w₂ ℓ else 0) * Real.exp (-Real.pi * t * ℓ)) =
      ∑ ℓ ∈ S₁ ∪ S₂, d ℓ * Real.exp (-Real.pi * t * ℓ) := by
    apply sum_congr rfl
    intro ℓ _
    dsimp [d]
    ring
  rw [hdiff]
  symm
  apply sum_subset (filter_subset _ _)
  intro ℓ hmem hnot
  have hd0 : d ℓ = 0 := by
    by_contra hne
    exact hnot (mem_filter.mpr ⟨hmem, hne⟩)
  rw [hd0, zero_mul]

/-- Explicit effective nonvanishing threshold: any nonempty finite Gaussian profile with nonzero
weights is strictly nonzero for every `t` above an explicit real cutoff. -/
theorem thetaProfile_ne_zero_of_nonempty {U : Finset ℝ} (hU : U.Nonempty) {g : ℝ → ℝ}
    (hg : ∀ ℓ ∈ U, g ℓ ≠ 0) :
    ∃ T_sep : ℝ, ∀ t ≥ T_sep, thetaProfile U g t ≠ 0 := by
  classical
  let ℓ₀ : ℝ := U.min' hU
  have hℓ₀_mem : ℓ₀ ∈ U := min'_mem U hU
  have hg₀_pos : 0 < |g ℓ₀| := abs_pos.mpr (hg ℓ₀ hℓ₀_mem)
  let U' : Finset ℝ := U.erase ℓ₀
  by_cases hU' : U'.Nonempty
  · let δ : ℝ := U'.inf' hU' (fun ℓ ↦ ℓ - ℓ₀)
    have hδ_pos : 0 < δ := by
      rw [lt_inf'_iff]
      intro ℓ hℓ
      have hne : ℓ ≠ ℓ₀ := (mem_erase.mp hℓ).1
      have hle : ℓ₀ ≤ ℓ := min'_le U ℓ (mem_erase.mp hℓ).2
      linarith [lt_of_le_of_ne hle hne.symm]
    let M : ℝ := ∑ ℓ ∈ U', |g ℓ|
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hden_pos : 0 < Real.pi * δ * |g ℓ₀| := by positivity
    let T_sep : ℝ := max 0 (M / (Real.pi * δ * |g ℓ₀|) + 1)
    refine ⟨T_sep, fun t ht hzero ↦ ?_⟩
    have ht_nonneg : 0 ≤ t := le_trans (le_max_left _ _) ht
    have ht_large : M / (Real.pi * δ * |g ℓ₀|) + 1 ≤ t := le_trans (le_max_right _ _) ht
    have hscaled : Real.exp (Real.pi * t * ℓ₀) * thetaProfile U g t = 0 := by
      rw [hzero, mul_zero]
    unfold thetaProfile at hscaled
    rw [mul_sum, ← insert_erase hℓ₀_mem, sum_insert (notMem_erase ℓ₀ U)] at hscaled
    have hlead :
        Real.exp (Real.pi * t * ℓ₀) * (g ℓ₀ * Real.exp (-Real.pi * t * ℓ₀)) = g ℓ₀ := by
      calc Real.exp (Real.pi * t * ℓ₀) * (g ℓ₀ * Real.exp (-Real.pi * t * ℓ₀))
          = g ℓ₀ * (Real.exp (Real.pi * t * ℓ₀) * Real.exp (-Real.pi * t * ℓ₀)) := by ring
        _ = g ℓ₀ * Real.exp (Real.pi * t * ℓ₀ + (-Real.pi * t * ℓ₀)) := by
          rw [← Real.exp_add]
        _ = g ℓ₀ := by simp
    rw [hlead] at hscaled
    have heq_neg :
        g ℓ₀ = -∑ ℓ ∈ U', Real.exp (Real.pi * t * ℓ₀) * (g ℓ * Real.exp (-Real.pi * t * ℓ)) := by
      dsimp [U']
      linarith
    have habs_le :
        |g ℓ₀| ≤ ∑ ℓ ∈ U', |g ℓ| * Real.exp (-Real.pi * t * δ) := by
      rw [heq_neg, abs_neg]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      apply sum_le_sum
      intro ℓ hℓ
      have hterm :
          Real.exp (Real.pi * t * ℓ₀) * (g ℓ * Real.exp (-Real.pi * t * ℓ)) =
            g ℓ * Real.exp (-Real.pi * t * (ℓ - ℓ₀)) := by
        calc Real.exp (Real.pi * t * ℓ₀) * (g ℓ * Real.exp (-Real.pi * t * ℓ))
            = g ℓ * (Real.exp (Real.pi * t * ℓ₀) * Real.exp (-Real.pi * t * ℓ)) := by ring
          _ = g ℓ * Real.exp (Real.pi * t * ℓ₀ + (-Real.pi * t * ℓ)) := by rw [← Real.exp_add]
          _ = g ℓ * Real.exp (-Real.pi * t * (ℓ - ℓ₀)) := by ring_nf
      rw [hterm, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hδ_le : δ ≤ ℓ - ℓ₀ := inf'_le _ hℓ
      have hexp_le : Real.exp (-Real.pi * t * (ℓ - ℓ₀)) ≤ Real.exp (-Real.pi * t * δ) := by
        apply Real.exp_le_exp.mpr
        have hpt : 0 ≤ Real.pi * t := mul_nonneg hpi_pos.le ht_nonneg
        have hmul : (Real.pi * t) * δ ≤ (Real.pi * t) * (ℓ - ℓ₀) :=
          mul_le_mul_of_nonneg_left hδ_le hpt
        linarith
      exact mul_le_mul_of_nonneg_left hexp_le (abs_nonneg _)
    rw [← sum_mul] at habs_le
    have hM_nonneg : 0 ≤ M := sum_nonneg fun _ _ ↦ abs_nonneg _
    have hexp_pos : 0 < Real.exp (Real.pi * t * δ) := Real.exp_pos _
    have hmul_exp : |g ℓ₀| * Real.exp (Real.pi * t * δ) ≤ M := by
      have h1 := mul_le_mul_of_nonneg_right habs_le hexp_pos.le
      have h2 : M * Real.exp (-Real.pi * t * δ) * Real.exp (Real.pi * t * δ) = M := by
        rw [mul_assoc, ← Real.exp_add]
        simp
      linarith
    have hlin_exp : 1 + Real.pi * t * δ ≤ Real.exp (Real.pi * t * δ) := by
      linarith [Real.add_one_le_exp (Real.pi * t * δ)]
    have h1 : |g ℓ₀| * (1 + Real.pi * t * δ) ≤ M :=
      (mul_le_mul_of_nonneg_left hlin_exp hg₀_pos.le).trans hmul_exp
    have h2 : M < |g ℓ₀| * (1 + Real.pi * t * δ) := by
      have h3 : M / (Real.pi * δ * |g ℓ₀|) * (Real.pi * δ * |g ℓ₀|) = M :=
        div_mul_cancel₀ M hden_pos.ne'
      have h4 : (M / (Real.pi * δ * |g ℓ₀|) + 1) * (Real.pi * δ * |g ℓ₀|) ≤
          t * (Real.pi * δ * |g ℓ₀|) :=
        mul_le_mul_of_nonneg_right ht_large hden_pos.le
      nlinarith
    linarith
  · rw [not_nonempty_iff_eq_empty] at hU'
    refine ⟨0, fun t _ hzero ↦ ?_⟩
    unfold thetaProfile at hzero
    rw [← insert_erase hℓ₀_mem, show U.erase ℓ₀ = ∅ from hU'] at hzero
    simp only [sum_insert (notMem_empty ℓ₀), sum_empty, add_zero] at hzero
    rcases mul_eq_zero.mp hzero with hg0 | hexp0
    · exact hg ℓ₀ hℓ₀_mem hg0
    · exact (Real.exp_pos _).ne' hexp0

/-- **Laplace / Dirichlet Asymptotic Uniqueness for Gaussian Theta Profiles (Roadmap #2,
Prop. 2.1):**
If two finite Gaussian profiles with nonzero weights agree for all sufficiently large `t ≥ T₀`,
then their squared-length support sets and multiplicity weights coincide identically. -/
theorem theta_profile_unique {S₁ S₂ : Finset ℝ} {w₁ w₂ : ℝ → ℝ}
    (hw₁ : ∀ ℓ ∈ S₁, w₁ ℓ ≠ 0) (hw₂ : ∀ ℓ ∈ S₂, w₂ ℓ ≠ 0)
    (heq : ∃ T₀ : ℝ, ∀ t ≥ T₀, thetaProfile S₁ w₁ t = thetaProfile S₂ w₂ t) :
    S₁ = S₂ ∧ ∀ ℓ ∈ S₁, w₁ ℓ = w₂ ℓ := by
  classical
  obtain ⟨T₀, hT₀⟩ := heq
  let d : ℝ → ℝ := fun ℓ ↦ (if ℓ ∈ S₁ then w₁ ℓ else 0) - (if ℓ ∈ S₂ then w₂ ℓ else 0)
  let U : Finset ℝ := (S₁ ∪ S₂).filter fun ℓ ↦ d ℓ ≠ 0
  have hU_empty : U = ∅ := by
    by_contra hne
    have hnonempty : U.Nonempty := nonempty_iff_ne_empty.mpr hne
    have hd_ne : ∀ ℓ ∈ U, d ℓ ≠ 0 := fun ℓ hℓ ↦ (mem_filter.mp hℓ).2
    obtain ⟨T_sep, hsep⟩ := thetaProfile_ne_zero_of_nonempty hnonempty hd_ne
    let t := max T₀ T_sep
    have hzero : thetaProfile U d t = 0 := by
      have hsub := thetaProfile_sub_eq_filtered S₁ S₂ w₁ w₂ t
      dsimp [d] at hsub
      rw [← hsub, hT₀ t (le_max_left _ _), sub_self]
    exact hsep t (le_max_right _ _) hzero
  have hd_zero : ∀ ℓ ∈ S₁ ∪ S₂, d ℓ = 0 := by
    intro ℓ hℓ
    by_contra hne
    have hmem : ℓ ∈ U := mem_filter.mpr ⟨hℓ, hne⟩
    rw [hU_empty] at hmem
    exact notMem_empty ℓ hmem
  have hS_eq : S₁ = S₂ := by
    ext ℓ
    constructor
    · intro h1
      have h0 := hd_zero ℓ (mem_union_left S₂ h1)
      by_contra h2
      simp only [d, h1, h2, ↓reduceIte, sub_zero] at h0
      exact hw₁ ℓ h1 h0
    · intro h2
      have h0 := hd_zero ℓ (mem_union_right S₁ h2)
      by_contra h1
      simp only [d, h1, h2, ↓reduceIte, zero_sub, neg_eq_zero] at h0
      exact hw₂ ℓ h2 h0
  refine ⟨hS_eq, fun ℓ h1 ↦ ?_⟩
  have h2 : ℓ ∈ S₂ := hS_eq ▸ h1
  have h0 := hd_zero ℓ (mem_union_left S₂ h1)
  simp only [d, h1, h2, ↓reduceIte, sub_eq_zero] at h0
  exact h0

/-- Effective contrapositive: distinct Minkowski spectra force `Θ₁(t) ≠ Θ₂(t)` for all
sufficiently large `t ≥ T_sep`. -/
theorem theta_eventually_ne_of_ne {S₁ S₂ : Finset ℝ} {w₁ w₂ : ℝ → ℝ}
    (hw₁ : ∀ ℓ ∈ S₁, w₁ ℓ ≠ 0) (hw₂ : ∀ ℓ ∈ S₂, w₂ ℓ ≠ 0)
    (hne : ¬ (S₁ = S₂ ∧ ∀ ℓ ∈ S₁, w₁ ℓ = w₂ ℓ)) :
    ∃ T_sep : ℝ, ∀ t ≥ T_sep, thetaProfile S₁ w₁ t ≠ thetaProfile S₂ w₂ t := by
  classical
  let d : ℝ → ℝ := fun ℓ ↦ (if ℓ ∈ S₁ then w₁ ℓ else 0) - (if ℓ ∈ S₂ then w₂ ℓ else 0)
  let U : Finset ℝ := (S₁ ∪ S₂).filter fun ℓ ↦ d ℓ ≠ 0
  have hU : U.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro hemp
    apply hne
    apply theta_profile_unique hw₁ hw₂
    refine ⟨0, fun t _ ↦ ?_⟩
    have hsub := thetaProfile_sub_eq_filtered S₁ S₂ w₁ w₂ t
    dsimp [d] at hsub
    have h0 : thetaProfile U d t = 0 := by
      rw [hemp]
      simp [thetaProfile]
    change thetaProfile S₁ w₁ t - thetaProfile S₂ w₂ t = thetaProfile U d t at hsub
    linarith
  obtain ⟨T_sep, hsep⟩ := thetaProfile_ne_zero_of_nonempty hU (fun ℓ hℓ ↦ (mem_filter.mp hℓ).2)
  refine ⟨T_sep, fun t ht heq ↦ hsep t ht ?_⟩
  have hsub := thetaProfile_sub_eq_filtered S₁ S₂ w₁ w₂ t
  change thetaProfile S₁ w₁ t - thetaProfile S₂ w₂ t = thetaProfile U d t at hsub
  linarith

/-- Explicit nonrational squared-length separation witness: the profiles supported on
`{1, √2}` and `{1, √3}` with positive weights `(1, 2)` differ strictly for all sufficiently large
`t ≥ T_sep`. -/
theorem theta_separation_witness :
    ∃ T_sep : ℝ, ∀ t ≥ T_sep,
      thetaProfile ({1, Real.sqrt 2} : Finset ℝ) (fun ℓ ↦ if ℓ = 1 then 1 else 2) t ≠
        thetaProfile ({1, Real.sqrt 3} : Finset ℝ) (fun ℓ ↦ if ℓ = 1 then 1 else 2) t := by
  have h1_ne_s2 : (1 : ℝ) ≠ Real.sqrt 2 := by
    intro h
    have hsq := congrArg (fun x : ℝ ↦ x ^ 2) h
    rw [one_pow, Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq
  have h1_ne_s3 : (1 : ℝ) ≠ Real.sqrt 3 := by
    intro h
    have hsq := congrArg (fun x : ℝ ↦ x ^ 2) h
    rw [one_pow, Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq
  have hs2_ne_s3 : Real.sqrt 2 ≠ Real.sqrt 3 := by
    intro h
    have hsq := congrArg (fun x : ℝ ↦ x ^ 2) h
    rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq
  apply theta_eventually_ne_of_ne
  · intro ℓ hℓ
    rcases mem_insert.mp hℓ with rfl | hmem
    · norm_num
    · rw [mem_singleton.mp hmem]
      simp [h1_ne_s2.symm]
  · intro ℓ hℓ
    rcases mem_insert.mp hℓ with rfl | hmem
    · norm_num
    · rw [mem_singleton.mp hmem]
      simp [h1_ne_s3.symm]
  · intro ⟨hset, _⟩
    have hmem : Real.sqrt 2 ∈ ({1, Real.sqrt 3} : Finset ℝ) := by
      rw [← hset]
      exact mem_insert_of_mem (mem_singleton_self _)
    rcases mem_insert.mp hmem with h1 | h3
    · exact h1_ne_s2 h1.symm
    · exact hs2_ne_s3 (mem_singleton.mp h3)

/-! ## Section 2: Unimodular `GL_n(ℤ)` Basis-Invariance of Euclidean Squared-Length Spectra -/

/-- Cast a unimodular integer matrix `U ∈ GL_n(ℤ)` to a real `n × n` matrix. -/
def glIntToReal {n : ℕ} (U : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ ((U.1 i j : ℤ) : ℝ)

/-- Canonical `ℤ^n` bijection `v ↦ U v` induced by `U ∈ GL_n(ℤ)`. -/
def glVecEquiv {n : ℕ} (U : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    (Fin n → ℤ) ≃ (Fin n → ℤ) where
  toFun v := (U.1).mulVec v
  invFun v := ((U⁻¹).1).mulVec v
  left_inv v := by
    dsimp only
    rw [Matrix.mulVec_mulVec]
    have hinv : (U⁻¹).1 * U.1 = (1 : Matrix (Fin n) (Fin n) ℤ) := U.inv_val
    rw [hinv, Matrix.one_mulVec]
  right_inv v := by
    dsimp only
    rw [Matrix.mulVec_mulVec]
    have hinv : U.1 * (U⁻¹).1 = (1 : Matrix (Fin n) (Fin n) ℤ) := U.val_inv
    rw [hinv, Matrix.one_mulVec]

lemma glVecEquiv_apply {n : ℕ} (U : Matrix.GeneralLinearGroup (Fin n) ℤ) (v : Fin n → ℤ) :
    glVecEquiv U v = (U.1).mulVec v := rfl

/-- Euclidean squared length `‖G v‖₂² = ∑_i ((G v)_i)²` of a lattice coordinate vector `v ∈ ℤ^n`. -/
def euclidSqNorm {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℤ) : ℝ :=
  ∑ i : Fin n, (G.mulVec (fun j ↦ (v j : ℝ)) i) ^ 2

lemma mulVec_glIntToReal {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (U : Matrix.GeneralLinearGroup (Fin n) ℤ) (v : Fin n → ℤ) :
    (G * glIntToReal U).mulVec (fun j ↦ (v j : ℝ)) =
      G.mulVec (fun j ↦ (glVecEquiv U v j : ℝ)) := by
  rw [← Matrix.mulVec_mulVec]
  congr 1
  ext i
  rw [glVecEquiv_apply]
  unfold glIntToReal Matrix.mulVec dotProduct
  push_cast
  rfl

/-- **Unimodular `GL_n(ℤ)` Invariance of Euclidean Squared-Length Spectra (Roadmap #2,
Prop. 2.2):**
Right-multiplying a lattice generator matrix `G` by `U ∈ GL_n(ℤ)` preserves the lattice point set
`G ℤ^n` and pulls back `euclidSqNorm G` along the bijection `glVecEquiv U : ℤ^n ≃ ℤ^n`, leaving
every sublevel shell `{v ∈ ℤ^n : ‖(G U) v‖₂² ≤ R}` bijectively norm-isomorphic to
`{v ∈ ℤ^n : ‖G v‖₂² ≤ R}`. -/
theorem sq_length_spectrum_gl_invariant {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (U : Matrix.GeneralLinearGroup (Fin n) ℤ) (R : ℝ) :
    (∀ v : Fin n → ℤ, euclidSqNorm (G * glIntToReal U) v = euclidSqNorm G (glVecEquiv U v)) ∧
      Set.range (fun v : Fin n → ℤ ↦ (G * glIntToReal U).mulVec (fun j ↦ (v j : ℝ))) =
        Set.range (fun v : Fin n → ℤ ↦ G.mulVec (fun j ↦ (v j : ℝ))) ∧
      (glVecEquiv U) '' {v : Fin n → ℤ | euclidSqNorm (G * glIntToReal U) v ≤ R} =
        {w : Fin n → ℤ | euclidSqNorm G w ≤ R} := by
  have hnorm :
      ∀ v : Fin n → ℤ, euclidSqNorm (G * glIntToReal U) v = euclidSqNorm G (glVecEquiv U v) := by
    intro v
    unfold euclidSqNorm
    rw [mulVec_glIntToReal]
  refine ⟨hnorm, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨glVecEquiv U v, (mulVec_glIntToReal G U v).symm⟩
    · rintro ⟨w, rfl⟩
      refine ⟨(glVecEquiv U).symm w, ?_⟩
      dsimp only
      rw [mulVec_glIntToReal, Equiv.apply_symm_apply]
  · ext w
    simp only [Set.mem_image]
    constructor
    · rintro ⟨v, hv, rfl⟩
      change euclidSqNorm G (glVecEquiv U v) ≤ R
      rwa [← hnorm v]
    · intro hw
      refine ⟨(glVecEquiv U).symm w, ?_, Equiv.apply_symm_apply _ _⟩
      change euclidSqNorm (G * glIntToReal U) ((glVecEquiv U).symm w) ≤ R
      rw [hnorm, Equiv.apply_symm_apply]
      exact hw

/-- Unimodular `GL_n(ℤ)` invariance of truncated Gaussian theta sums over any finite lattice
shell. -/
theorem trunc_theta_gl_invariant {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (U : Matrix.GeneralLinearGroup (Fin n) ℤ) (F : Finset (Fin n → ℤ)) (t : ℝ) :
    ∑ v ∈ F.map (glVecEquiv U).symm.toEmbedding,
        Real.exp (-Real.pi * t * euclidSqNorm (G * glIntToReal U) v) =
      ∑ w ∈ F, Real.exp (-Real.pi * t * euclidSqNorm G w) := by
  rw [sum_map]
  apply sum_congr rfl
  intro w _
  have hnorm := (sq_length_spectrum_gl_invariant G U 0).1 ((glVecEquiv U).symm w)
  simp only [Equiv.toEmbedding_apply]
  rw [hnorm, Equiv.apply_symm_apply]

/-! ## Section 3: Coupling Poisson-Theta Covolume Ratios to Arakelov Bost–HN Slopes -/

/-- Single-level lattice covolume `C_j = M_j / V_j^n` combining a single modulus `M_j` with the
`n`-dimensional archimedean volume `V_j^n`. -/
noncomputable def arakelovCovolume (n : ℕ) (V M : ℕ → ℝ) (j : ℕ) : ℝ :=
  M j / (V j) ^ n

/-- **Single-Level Covolume Step Identity:**
For `n > 0` and positive volumes/norms, `(1 / n) * log (C_j / C_{j-1})` equals the logarithmic
transition height `log (M_j^(1/n) * (V_{j-1} / V_j))` minus the single-modulus shift
`(1 / n) * log M_{j-1}`. -/
theorem arakelov_theta_covolume_step {n j : ℕ} {V M : ℕ → ℝ} (hn : 0 < n)
    (hVj1 : 0 < V (j - 1)) (hVj : 0 < V j) (hMj1 : 0 < M (j - 1)) (hMj : 0 < M j) :
    (1 / (n : ℝ)) * Real.log (arakelovCovolume n V M j / arakelovCovolume n V M (j - 1)) =
      Real.log ((M j) ^ (1 / (n : ℝ)) * (V (j - 1) / V j)) -
        (1 / (n : ℝ)) * Real.log (M (j - 1)) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  unfold arakelovCovolume
  have hVj_pow : 0 < (V j) ^ n := pow_pos hVj n
  have hVj1_pow : 0 < (V (j - 1)) ^ n := pow_pos hVj1 n
  have hC_j : 0 < M j / (V j) ^ n := div_pos hMj hVj_pow
  have hC_j1 : 0 < M (j - 1) / (V (j - 1)) ^ n := div_pos hMj1 hVj1_pow
  have hrpow : 0 < (M j) ^ (1 / (n : ℝ)) := Real.rpow_pos_of_pos hMj _
  have hVdiv : 0 < V (j - 1) / V j := div_pos hVj1 hVj
  rw [Real.log_div hC_j.ne' hC_j1.ne', Real.log_div hMj.ne' hVj_pow.ne',
    Real.log_div hMj1.ne' hVj1_pow.ne', Real.log_pow, Real.log_pow,
    Real.log_mul hrpow.ne' hVdiv.ne', Real.log_rpow hMj, Real.log_div hVj1.ne' hVj.ne']
  field_simp
  ring

/-- Cumulative Arakelov filtered-bundle covolume `C_j = (∏_{m=1}^j M_m) / V_j^n` matching
`Achievements.arakelovDegree` (`deg_Ar(P_≤j) = n log V_j - ∑_{m=1}^j log M_m = -log C_j`). -/
noncomputable def arakelovCumulCovolume (n : ℕ) (V M : ℕ → ℝ) (j : ℕ) : ℝ :=
  (∏ m ∈ Icc 1 j, M m) / (V j) ^ n

/-- **Exact Cumulative Arakelov Covolume–Slope Identity:**
Using the cumulative product of finite-place ideal norms `∏_{m=1}^j M_m`, the normalized log-ratio
`(1 / n) * log (C_j / C_{j-1})` equals `log T_j = log (M_j^(1/n) * (V_{j-1} / V_j))` identically. -/
theorem arakelov_cumul_covolume_step {n j : ℕ} {V M : ℕ → ℝ} (hn : 0 < n) (hj : 0 < j)
    (hVj1 : 0 < V (j - 1)) (hVj : 0 < V j) (hM : ∀ m ∈ Icc 1 j, 0 < M m) :
    (1 / (n : ℝ)) *
        Real.log (arakelovCumulCovolume n V M j / arakelovCumulCovolume n V M (j - 1)) =
      Real.log ((M j) ^ (1 / (n : ℝ)) * (V (j - 1) / V j)) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  cases j with
  | zero => omega
  | succ k =>
    simp only [Nat.add_sub_cancel] at hVj1 ⊢
    unfold arakelovCumulCovolume
    have hIcc : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
      ext m
      simp only [mem_Icc, mem_insert]
      omega
    have hnot : k + 1 ∉ Icc 1 k := by simp
    have hMk1 : 0 < M (k + 1) := hM (k + 1) (mem_Icc.mpr ⟨by omega, le_refl _⟩)
    have hprod_k : 0 < ∏ m ∈ Icc 1 k, M m :=
      prod_pos fun m hm ↦ hM m (mem_Icc.mpr ⟨(mem_Icc.mp hm).1, (mem_Icc.mp hm).2.trans (by omega)⟩)
    have hprod_k1 : 0 < ∏ m ∈ Icc 1 (k + 1), M m := prod_pos hM
    have hVk_pow : 0 < (V k) ^ n := pow_pos hVj1 n
    have hVk1_pow : 0 < (V (k + 1)) ^ n := pow_pos hVj n
    have hC1 : 0 < (∏ m ∈ Icc 1 (k + 1), M m) / (V (k + 1)) ^ n := div_pos hprod_k1 hVk1_pow
    have hC0 : 0 < (∏ m ∈ Icc 1 k, M m) / (V k) ^ n := div_pos hprod_k hVk_pow
    have hrpow : 0 < (M (k + 1)) ^ (1 / (n : ℝ)) := Real.rpow_pos_of_pos hMk1 _
    have hVdiv : 0 < V k / V (k + 1) := div_pos hVj1 hVj
    rw [Real.log_div hC1.ne' hC0.ne', Real.log_div hprod_k1.ne' hVk1_pow.ne',
      Real.log_div hprod_k.ne' hVk_pow.ne', hIcc, prod_insert hnot,
      Real.log_mul hMk1.ne' hprod_k.ne', Real.log_pow, Real.log_pow,
      Real.log_mul hrpow.ne' hVdiv.ne', Real.log_rpow hMk1, Real.log_div hVj1.ne' hVj.ne']
    field_simp
    ring

end ArithmeticJets.MinkowskiTheta
