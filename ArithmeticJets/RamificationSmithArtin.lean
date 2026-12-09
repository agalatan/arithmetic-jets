/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Ramification Smith Exponents, Inverse Reconstruction, and Plancherel Artin Conductors

This module formalizes the local-ramification Smith-exponent / Plancherel normalized
Artin-conductor reconstruction theorem and its group-forgetting inverse formula
(`Arithmetic-disks` §3 & §6):

1. **Subgroup-Chain Bhargava Ordering, Smith Exponents, & Exact Inverse Reconstruction:**
   - Packages a finite decreasing ramification filtration `RamificationChain G`
     (`G ≥ G_0 ≥ G_1 ≥ ⋯ ≥ G_L = ⊥`) and constructs by coset-interleaving induction an ordering
     `σ : Fin (Fintype.card G) ≃ G` (`exists_cosetBalanced_ordering`) satisfying
     `#{j < k | (σ j)⁻¹ * σ k ∈ G_i} = k / [G : G_i]` for every `i < L` and `k < |G|`.
   - Proves the Smith exponent valuation sum (`smithExp_eq_ultrametric_sum`), Hilbert's
     discriminant sum `2 * ∑_{k < |G|} s_k = |G| * ∑_{i < L} (|G_i| - 1)`
     (`two_mul_sum_smithExp_eq_hilbert`), the exact step difference
     `s_k - s_{k-1} = #{i < L | [G : G_i] ∣ k}` (`smithExp_sub_pred_eq_card_dvd`), and the
     group-forgetting inverse reconstruction formula
     `|G_m| = 1 + #{1 ≤ k < |G| | m + 1 ≤ s_k - s_{k-1}}` for every `m : ℕ`
     (`card_sub_eq_inverse_smithExp`).
   - Proves unimodular (`det = 1`, `IsUnit E`) row diagonalization `E * M = Matrix.diagonal d` over
     any `CommRing R` for lower-triangular Newton evaluation matrices whose column-`j` entries are
     multiples of the diagonal `u_j * π^{s_j}` (`exists_unimodular_row_diag`,
     `exists_unimodular_newton_diag`).

2. **Normal-Subgroup Fixed-Space Dichotomy, Herbrand–Artin Quantization, Plancherel Conductors, &
   Non-Isomorphic `D_4` vs `Q_8` Isospectrality:**
   - For any normal subgroup `N ◁ G` and `ρ : Representation k G V`, proves `fixedSubspace ρ N` is
     `G`-invariant (`fixedSubspace_invariant_of_normal`), proves `IsIrreducibleRep ρ` is equivalent
     to `IsSimpleModule (MonoidAlgebra k G) ρ.asModule` (`isIrreducibleRep_iff_isSimpleModule`),
     and proves the fixed-space dimension dichotomy (`irred_fixedSubspace_finrank_eq`), yielding
     exact Herbrand–Artin quantization `a(ρ) / dim ρ = herbrandSlope C (conductorJump C ρ)`
     (`artinConductor_div_dim_eq_herbrandSlope`).
   - Under Wedderburn–Plancherel quotient dimension-square completeness (`PlancherelCatalog G k`),
     proves cumulative Plancherel mass `1 / |G_m|` (`plancherel_cdf_at_herbrandSlope`), jump atom
     probabilities `1 / |G_m| - 1 / |G_{m-1}|` (`plancherel_pmf_at_herbrandSlope`), Hilbert's
     regular-representation mean (`plancherel_hilbert_mean`), and bijective reconstruction of the
     entire Plancherel `CDF` and `PMF` of `a(ρ) / dim ρ` from `(|G|, smithExp)` alone
     (`plancherel_dist_eq_of_smithExp_eq`).
   - Constructively instantiates `PlancherelCatalog (DihedralGroup 4) ℂ` and
     `PlancherelCatalog (QuaternionGroup 2) ℂ`, proves `¬ Nonempty (DihedralGroup 4 ≃*
     QuaternionGroup 2)` (`not_nonempty_dihedral4_mulEquiv_quaternion2`), and proves their normal
     center filtrations share identical Smith exponents `(0, 1, 2, 3, 5, 6, 7, 8)` and identical
     Plancherel normalized Artin-conductor distributions (`d4_q8_isospectral_smith_and_plancherel`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace ArithmeticJets.RamificationSmithArtin

/-! ## Part I: Subgroup-Chain Bhargava Ordering, Smith Exponents, & Inverse Reconstruction -/

/-- A decreasing ramification chain `G ≥ sub 0 ≥ sub 1 ≥ ⋯ ≥ sub L = ⊥` of length `L` in a group
`G` (allowing `sub 0` to be any inertia subgroup `G_0 ≤ G`, with `sub 0 = ⊤` in the totally
ramified case). -/
structure RamificationChain (G : Type*) [Group G] where
  L : ℕ
  sub : ℕ → Subgroup G
  antitone : Antitone sub
  terminal : sub L = ⊥

/-- The `k`-th ramification Smith exponent `s_k = ∑_{i < L} ⌊k / [G : G_i]⌋`. -/
def smithExp {G : Type*} [Group G] (C : RamificationChain G) (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range C.L, k / (C.sub i).index

/-- Ultrametric ramification depth `#{i < L | g ∈ G_i}` of an element `g : G`. -/
def ultrametricDepth {G : Type*} [Group G] (C : RamificationChain G) (g : G) : ℕ := by
  classical
  exact ((Finset.range C.L).filter fun i ↦ g ∈ C.sub i).card

lemma subgroup_index_mul_natCard {G : Type*} [Group G] [Fintype G] (H : Subgroup G) :
    H.index * Nat.card ↥H = Fintype.card G := by
  simpa [Nat.card_eq_fintype_card] using Subgroup.index_mul_card H

lemma subgroup_index_pos {G : Type*} [Group G] [Fintype G] (H : Subgroup G) :
    0 < H.index := by
  have hmul : H.index * Nat.card ↥H = Fintype.card G := subgroup_index_mul_natCard H
  have hG : 0 < Fintype.card G := Fintype.card_pos
  by_contra h0
  have hz : H.index = 0 := by omega
  rw [hz, zero_mul] at hmul
  omega

lemma index_mul_subgroupOf_index {G : Type*} [Group G] [Fintype G]
    {H K : Subgroup G} (hKH : K ≤ H) :
    H.index * (K.subgroupOf H).index = K.index := by
  have h1 := subgroup_index_mul_natCard H
  have h2 := Subgroup.index_mul_card (K.subgroupOf H)
  have h3 := subgroup_index_mul_natCard K
  have hcard_eq : Nat.card ↥(K.subgroupOf H) = Nat.card ↥K :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hKH).toEquiv
  rw [hcard_eq] at h2
  have hK_pos : 0 < Nat.card ↥K := Nat.card_pos
  apply Nat.eq_of_mul_eq_mul_right hK_pos
  calc H.index * (K.subgroupOf H).index * Nat.card ↥K
      = H.index * ((K.subgroupOf H).index * Nat.card ↥K) := by ring
    _ = H.index * Nat.card ↥H := by rw [h2]
    _ = Fintype.card G := h1
    _ = K.index * Nat.card ↥K := h3.symm

/-- Along any `RamificationChain`, `[G : G_i] ∣ [G : G_m]` whenever `i ≤ m`. -/
theorem chain_index_dvd_of_le {G : Type*} [Group G] [Fintype G]
    (C : RamificationChain G) {i m : ℕ} (him : i ≤ m) :
    (C.sub i).index ∣ (C.sub m).index :=
  ⟨((C.sub m).subgroupOf (C.sub i)).index,
    (index_mul_subgroupOf_index (C.antitone him)).symm⟩

/-- Auxiliary interleaving equivalence `Fin (d * h) ≃ Fin d × Fin h` (`k ↦ (k % d, k / d)`). -/
def finInterleaveEquiv {d h : ℕ} (hd : 0 < d) : Fin (d * h) ≃ Fin d × Fin h where
  toFun k := (⟨k.1 % d, Nat.mod_lt k.1 hd⟩,
    ⟨k.1 / d, Nat.div_lt_of_lt_mul (by linarith [k.2])⟩)
  invFun p := ⟨d * p.2.1 + p.1.1, by
    have hp1 : p.1.1 < d := p.1.2
    have hp2 : p.2.1 + 1 ≤ h := p.2.2
    calc d * p.2.1 + p.1.1 < d * p.2.1 + d := by omega
      _ = d * (p.2.1 + 1) := by ring
      _ ≤ d * h := Nat.mul_le_mul_left d hp2⟩
  left_inv k := by
    ext
    exact Nat.div_add_mod k.1 d
  right_inv p := by
    rcases p with ⟨r, q⟩
    ext
    · dsimp only []
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]
    · dsimp only []
      rw [Nat.mul_add_div hd, Nat.div_eq_of_lt r.2, add_zero]

lemma exists_cosetBalanced_aux :
    ∀ (m : ℕ) {G : Type*} [Group G] [Fintype G] (sub : ℕ → Subgroup G),
      Antitone sub →
      ∃ σ : Fin (Fintype.card G) ≃ G, ∀ i < m, ∀ k : Fin (Fintype.card G),
        (by classical exact (Finset.univ.filter fun j : Fin (Fintype.card G) ↦
          j.1 < k.1 ∧ (σ j)⁻¹ * σ k ∈ sub i).card) = k.1 / (sub i).index
  | 0, G, _, _, _, _ => ⟨(Fintype.equivFin G).symm, fun _ hi ↦ by omega⟩
  | m + 1, G, _, _, sub, hanti => by
    classical
    set H : Subgroup G := sub 0
    set d : ℕ := H.index
    set h : ℕ := Fintype.card ↥H
    have hd_pos : 0 < d := subgroup_index_pos H
    have hdh : d * h = Fintype.card G := by
      simpa [d, h, Nat.card_eq_fintype_card] using Subgroup.index_mul_card H
    set subH : ℕ → Subgroup ↥H := fun i ↦ (sub (i + 1)).subgroupOf H
    have hantiH : Antitone subH := fun i₁ i₂ hle ↦ by
      intro x hx
      exact hanti (Nat.add_le_add_right hle 1) hx
    obtain ⟨τ, hτ⟩ := exists_cosetBalanced_aux m subH hantiH
    let instFinQuot : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
    have hcard_quot : Fintype.card (G ⧸ H) = d := by
      unfold d
      rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
    let eQuot : Fin d ≃ (G ⧸ H) :=
      (Fintype.equivFinOfCardEq hcard_quot).symm
    let rep : Fin d → G := fun r ↦ Quotient.out (eQuot r)
    have hrep_mk : ∀ r : Fin d, (rep r : G ⧸ H) = eQuot r :=
      fun r ↦ Quotient.out_eq (eQuot r)
    let Φ : Fin d × Fin h → G := fun p ↦ rep p.1 * (τ p.2 : G)
    have hΦ_inj : Function.Injective Φ := by
      rintro ⟨r₁, q₁⟩ ⟨r₂, q₂⟩ heq
      dsimp only [Φ] at heq
      have hcoset : ((rep r₁)⁻¹ * rep r₂) ∈ H := by
        have hmul : (rep r₁)⁻¹ * rep r₂ = (τ q₁ : G) * ((τ q₂ : G))⁻¹ := by
          calc (rep r₁)⁻¹ * rep r₂
              = (rep r₁)⁻¹ * (rep r₂ * (τ q₂ : G)) * ((τ q₂ : G))⁻¹ := by group
            _ = (rep r₁)⁻¹ * (rep r₁ * (τ q₁ : G)) * ((τ q₂ : G))⁻¹ := by rw [← heq]
            _ = (τ q₁ : G) * ((τ q₂ : G))⁻¹ := by group
        rw [hmul]
        exact H.mul_mem (τ q₁).2 (H.inv_mem (τ q₂).2)
      have hmk_eq : (rep r₁ : G ⧸ H) = (rep r₂ : G ⧸ H) :=
        QuotientGroup.eq.mpr hcoset
      rw [hrep_mk r₁, hrep_mk r₂] at hmk_eq
      have hr : r₁ = r₂ := eQuot.injective hmk_eq
      subst hr
      have hτ_eq : (τ q₁ : G) = (τ q₂ : G) := mul_left_cancel heq
      have hq : q₁ = q₂ := τ.injective (Subtype.ext hτ_eq)
      rw [hq]
    have hcard_prod : Fintype.card (Fin d × Fin h) = Fintype.card G := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hdh]
    let eProd : Fin d × Fin h ≃ G :=
      Equiv.ofBijective Φ ((Fintype.bijective_iff_injective_and_card Φ).mpr ⟨hΦ_inj, hcard_prod⟩)
    let eFin : Fin (Fintype.card G) ≃ Fin (d * h) := finCongr hdh.symm
    let σ : Fin (Fintype.card G) ≃ G := (eFin.trans (finInterleaveEquiv hd_pos)).trans eProd
    refine ⟨σ, ?_⟩
    intro i hi k
    set r : Fin d := ⟨k.1 % d, Nat.mod_lt k.1 hd_pos⟩
    set q : Fin h := ⟨k.1 / d, Nat.div_lt_of_lt_mul (by linarith [k.2, hdh])⟩
    have hσ_apply : ∀ j : Fin (Fintype.card G),
        σ j = rep ⟨j.1 % d, Nat.mod_lt j.1 hd_pos⟩ *
          (τ ⟨j.1 / d, Nat.div_lt_of_lt_mul (by linarith [j.2, hdh])⟩ : G) :=
      fun _ ↦ rfl
    have hmem_H_iff : ∀ j : Fin (Fintype.card G),
        (σ j)⁻¹ * σ k ∈ H ↔ j.1 % d = k.1 % d := by
      intro j
      set r' : Fin d := ⟨j.1 % d, Nat.mod_lt j.1 hd_pos⟩
      set q' : Fin h := ⟨j.1 / d, Nat.div_lt_of_lt_mul (by linarith [j.2, hdh])⟩
      change (rep r' * (τ q' : G))⁻¹ * (rep r * (τ q : G)) ∈ H ↔ r'.1 = r.1
      have hconj : (rep r' * (τ q' : G))⁻¹ * (rep r * (τ q : G)) =
          ((τ q' : G))⁻¹ * ((rep r')⁻¹ * rep r) * (τ q : G) := by group
      rw [hconj]
      have hiff1 : ((τ q' : G))⁻¹ * ((rep r')⁻¹ * rep r) * (τ q : G) ∈ H ↔
          (rep r')⁻¹ * rep r ∈ H := by
        constructor
        · intro hmem
          have h1 := H.mul_mem (H.mul_mem (τ q').2 hmem) (H.inv_mem (τ q).2)
          have hsimp : (τ q' : G) * (((τ q' : G))⁻¹ * ((rep r')⁻¹ * rep r) * (τ q : G)) *
              ((τ q : G))⁻¹ = (rep r')⁻¹ * rep r := by group
          rwa [hsimp] at h1
        · intro hmem
          exact H.mul_mem (H.mul_mem (H.inv_mem (τ q').2) hmem) (τ q).2
      rw [hiff1, ← QuotientGroup.eq, hrep_mk r', hrep_mk r]
      exact ⟨fun heq ↦ congrArg Fin.val (eQuot.injective heq),
        fun hv ↦ congrArg eQuot (Fin.ext hv)⟩
    have hlt_same_mod : ∀ (j : Fin (Fintype.card G)),
        j.1 % d = k.1 % d → (j.1 < k.1 ↔ j.1 / d < k.1 / d) := by
      intro j hmod
      have hj_eq : d * (j.1 / d) + j.1 % d = j.1 := Nat.div_add_mod j.1 d
      have hk_eq : d * (k.1 / d) + k.1 % d = k.1 := Nat.div_add_mod k.1 d
      rw [hmod] at hj_eq
      constructor
      · intro hlt
        have hmul_lt : d * (j.1 / d) < d * (k.1 / d) := by omega
        exact (Nat.mul_lt_mul_left hd_pos).mp hmul_lt
      · intro hdiv_lt
        have hmul_lt : d * (j.1 / d) < d * (k.1 / d) := (Nat.mul_lt_mul_left hd_pos).mpr hdiv_lt
        omega
    let liftIdx : Fin h → Fin (Fintype.card G) := fun q' ↦
      ⟨d * q'.1 + r.1, by
        have h1 : r.1 < d := r.2
        have h2 : q'.1 + 1 ≤ h := q'.2
        calc d * q'.1 + r.1 < d * q'.1 + d := by omega
          _ = d * (q'.1 + 1) := by ring
          _ ≤ d * h := Nat.mul_le_mul_left d h2
          _ = Fintype.card G := hdh⟩
    have hlift_mod : ∀ q' : Fin h, (liftIdx q').1 % d = k.1 % d := by
      intro q'
      dsimp only [liftIdx, r]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.mod_lt k.1 hd_pos)]
    have hlift_div : ∀ q' : Fin h, (liftIdx q').1 / d = q'.1 := by
      intro q'
      dsimp only [liftIdx, r]
      rw [Nat.mul_add_div hd_pos, Nat.div_eq_of_lt (Nat.mod_lt k.1 hd_pos), add_zero]
    cases i with
    | zero =>
      have hbij : (Finset.univ.filter fun j : Fin (Fintype.card G) ↦
          j.1 < k.1 ∧ (σ j)⁻¹ * σ k ∈ sub 0) =
          (Finset.univ.filter fun q' : Fin h ↦ q'.1 < q.1).image liftIdx := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · rintro ⟨hjlt, hjmem⟩
          have hmod : j.1 % d = k.1 % d := (hmem_H_iff j).mp hjmem
          have hdiv_lt : j.1 / d < k.1 / d := (hlt_same_mod j hmod).mp hjlt
          let q' : Fin h := ⟨j.1 / d, lt_trans hdiv_lt q.2⟩
          refine ⟨q', hdiv_lt, ?_⟩
          ext
          dsimp only [liftIdx, q', r]
          rw [← hmod]
          exact Nat.div_add_mod j.1 d
        · rintro ⟨q', hq'lt, rfl⟩
          have hmod := hlift_mod q'
          have hdiv := hlift_div q'
          refine ⟨(hlt_same_mod (liftIdx q') hmod).mpr (by rw [hdiv]; exact hq'lt),
            (hmem_H_iff (liftIdx q')).mpr hmod⟩
      have hinj : Function.Injective liftIdx := by
        intro q₁ q₂ heq
        ext
        have h1 := hlift_div q₁
        have h2 := hlift_div q₂
        rw [heq] at h1
        omega
      rw [hbij, Finset.card_image_of_injective _ hinj]
      have hcard_fin : (Finset.univ.filter fun q' : Fin h ↦ q'.1 < q.1).card = q.1 := by
        have heq_set : (Finset.univ.filter fun q' : Fin h ↦ q'.1 < q.1).image Fin.val =
            Finset.range q.1 := by
          ext x
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_range]
          exact ⟨fun ⟨q', hlt, hx⟩ ↦ hx ▸ hlt,
            fun hlt ↦ ⟨⟨x, lt_trans hlt q.2⟩, hlt, rfl⟩⟩
        have hval_inj : Function.Injective (Fin.val : Fin h → ℕ) := Fin.val_injective
        rw [← Finset.card_image_of_injective _ hval_inj, heq_set, Finset.card_range]
      exact hcard_fin
    | succ i' =>
      have hi' : i' < m := Nat.lt_of_succ_lt_succ hi
      have hsub_le : sub (i' + 1) ≤ H := hanti (Nat.zero_le (i' + 1))
      have hbij : (Finset.univ.filter fun j : Fin (Fintype.card G) ↦
          j.1 < k.1 ∧ (σ j)⁻¹ * σ k ∈ sub (i' + 1)) =
          (Finset.univ.filter fun q' : Fin h ↦
            q'.1 < q.1 ∧ (τ q')⁻¹ * τ q ∈ subH i').image liftIdx := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · rintro ⟨hjlt, hjmem⟩
          have hjH : (σ j)⁻¹ * σ k ∈ H := hsub_le hjmem
          have hmod : j.1 % d = k.1 % d := (hmem_H_iff j).mp hjH
          have hdiv_lt : j.1 / d < k.1 / d := (hlt_same_mod j hmod).mp hjlt
          let q' : Fin h := ⟨j.1 / d, lt_trans hdiv_lt q.2⟩
          refine ⟨q', ⟨hdiv_lt, ?_⟩, ?_⟩
          · rw [Subgroup.mem_subgroupOf]
            have hσj : σ j = rep r * (τ q' : G) := by
              rw [hσ_apply j]
              have hr_eq : (⟨j.1 % d, Nat.mod_lt j.1 hd_pos⟩ : Fin d) = r := Fin.ext hmod
              rw [hr_eq]
            have hσk : σ k = rep r * (τ q : G) := rfl
            have hprod : ((τ q' : G))⁻¹ * (τ q : G) = (σ j)⁻¹ * σ k := by
              rw [hσj, hσk]
              group
            change ((τ q' : G))⁻¹ * (τ q : G) ∈ sub (i' + 1)
            rwa [hprod]
          · ext
            dsimp only [liftIdx, q', r]
            rw [← hmod]
            exact Nat.div_add_mod j.1 d
        · rintro ⟨q', ⟨hq'lt, hq'mem⟩, rfl⟩
          have hmod := hlift_mod q'
          have hdiv := hlift_div q'
          refine ⟨(hlt_same_mod (liftIdx q') hmod).mpr (by rw [hdiv]; exact hq'lt), ?_⟩
          have hσl : σ (liftIdx q') = rep r * (τ q' : G) := by
            rw [hσ_apply (liftIdx q')]
            have hr_eq : (⟨(liftIdx q').1 % d, Nat.mod_lt _ hd_pos⟩ : Fin d) = r := Fin.ext hmod
            have hq_eq : (⟨(liftIdx q').1 / d,
                Nat.div_lt_of_lt_mul (by linarith [(liftIdx q').2, hdh])⟩ : Fin h) = q' :=
              Fin.ext hdiv
            rw [hr_eq, hq_eq]
          have hσk : σ k = rep r * (τ q : G) := rfl
          have hprod : (σ (liftIdx q'))⁻¹ * σ k = ((τ q' : G))⁻¹ * (τ q : G) := by
            rw [hσl, hσk]
            group
          rw [hprod]
          exact Subgroup.mem_subgroupOf.mp hq'mem
      have hinj : Function.Injective liftIdx := by
        intro q₁ q₂ heq
        ext
        have h1 := hlift_div q₁
        have h2 := hlift_div q₂
        rw [heq] at h1
        omega
      rw [hbij, Finset.card_image_of_injective _ hinj, hτ i' hi' q]
      dsimp only [q]
      rw [Nat.div_div_eq_div_mul, index_mul_subgroupOf_index hsub_le]

/-- **Coset-Balanced Bhargava Ordering Theorem:**
Every finite group `G` and `C : RamificationChain G` admits an ordering
`σ : Fin (Fintype.card G) ≃ G` such that for every `i < C.L` and `k : Fin (Fintype.card G)`,
`#{j < k | (σ j)⁻¹ * σ k ∈ C.sub i} = k / [G : C.sub i]`. -/
theorem exists_cosetBalanced_ordering {G : Type*} [Group G] [Fintype G]
    (C : RamificationChain G) :
    ∃ σ : Fin (Fintype.card G) ≃ G, ∀ i < C.L, ∀ k : Fin (Fintype.card G),
      (by classical exact (Finset.univ.filter fun j : Fin (Fintype.card G) ↦
        j.1 < k.1 ∧ (σ j)⁻¹ * σ k ∈ C.sub i).card) = k.1 / (C.sub i).index :=
  exists_cosetBalanced_aux C.L C.sub C.antitone

/-- **Smith Exponent Valuation Sum in a Coset-Balanced Ordering:**
In any coset-balanced ordering `σ`, the `k`-th ultrametric valuation sum
`∑_{j < k} ultrametricDepth C ((σ j)⁻¹ * σ k)` equals `smithExp C k`. -/
theorem smithExp_eq_ultrametric_sum {G : Type*} [Group G] [Fintype G]
    (C : RamificationChain G) (σ : Fin (Fintype.card G) ≃ G)
    (hσ : ∀ i < C.L, ∀ k : Fin (Fintype.card G),
      (by classical exact (Finset.univ.filter fun j : Fin (Fintype.card G) ↦
        j.1 < k.1 ∧ (σ j)⁻¹ * σ k ∈ C.sub i).card) = k.1 / (C.sub i).index)
    (k : Fin (Fintype.card G)) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card G) ↦ j.1 < k.1),
      ultrametricDepth C ((σ j)⁻¹ * σ k)) = smithExp C k.1 := by
  classical
  unfold ultrametricDepth smithExp
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hiL : i < C.L := Finset.mem_range.mp hi
  rw [← hσ i hiL k, Finset.card_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hjk : j.1 < k.1 <;> simp [hjk]

lemma two_mul_sum_div_range (h d : ℕ) (hd : 0 < d) :
    2 * (∑ k ∈ Finset.range (h * d), k / d) = (h * d) * (h - 1) := by
  induction h with
  | zero => simp
  | succ m ih =>
    have hsplit : (m + 1) * d = m * d + d := by ring
    rw [hsplit, Finset.sum_range_add, mul_add, ih]
    have hblock : (∑ r ∈ Finset.range d, (m * d + r) / d) = d * m := by
      have hterm : ∀ r ∈ Finset.range d, (m * d + r) / d = m := by
        intro r hr
        have hr_lt : r < d := Finset.mem_range.mp hr
        rw [add_comm, Nat.add_mul_div_right r m hd, Nat.div_eq_of_lt hr_lt, zero_add]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul]
    rw [hblock]
    cases m with
    | zero => simp
    | succ m' =>
      simp only [Nat.add_sub_cancel]
      ring

/-- **Hilbert's Discriminant Sum from Smith Exponents:**
`2 * ∑_{k < |G|} smithExp C k = |G| * ∑_{i < L} (|G_i| - 1)`. -/
theorem two_mul_sum_smithExp_eq_hilbert {G : Type*} [Group G] [Fintype G]
    (C : RamificationChain G) :
    2 * (∑ k ∈ Finset.range (Fintype.card G), smithExp C k) =
      Fintype.card G * ∑ i ∈ Finset.range C.L, (Nat.card (C.sub i) - 1) := by
  unfold smithExp
  rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  set d : ℕ := (C.sub i).index
  set h : ℕ := Nat.card (C.sub i)
  have hd_pos : 0 < d := subgroup_index_pos (C.sub i)
  have hn : Fintype.card G = h * d := by
    rw [mul_comm]
    exact (subgroup_index_mul_natCard (C.sub i)).symm
  rw [hn, two_mul_sum_div_range h d hd_pos]

lemma div_sub_pred_div {d k : ℕ} (hd : 0 < d) (hk : 1 ≤ k) :
    k / d - (k - 1) / d = if d ∣ k then 1 else 0 := by
  set q : ℕ := (k - 1) / d
  set r : ℕ := (k - 1) % d
  have hdiv_mod : d * q + r = k - 1 := Nat.div_add_mod (k - 1) d
  have hr_lt : r < d := Nat.mod_lt (k - 1) hd
  by_cases hrd : r + 1 = d
  · have hk_eq : k = d * (q + 1) := by
      have hmul : d * (q + 1) = d * q + d := by ring
      omega
    have hdvd : d ∣ k := ⟨q + 1, hk_eq⟩
    simp only [hdvd, ↓reduceIte]
    have hq_next : k / d = q + 1 := by
      rw [hk_eq, mul_comm, Nat.mul_div_cancel _ hd]
    rw [hq_next]
    omega
  · have hr1_lt : r + 1 < d := by omega
    have hk_eq : k = r + 1 + q * d := by
      have h1 : d * q = q * d := mul_comm d q
      omega
    have hq_same : k / d = q := by
      rw [hk_eq, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt hr1_lt, zero_add]
    have hmod_ne : k % d ≠ 0 := by
      rw [hk_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr1_lt]
      omega
    have hndvd : ¬ (d ∣ k) := fun h ↦ hmod_ne (Nat.mod_eq_zero_of_dvd h)
    simp only [hndvd, ↓reduceIte]
    rw [hq_same]
    omega

lemma sum_sub_sum_of_le {ι : Type*} (s : Finset ι) (f g : ι → ℕ)
    (hle : ∀ i ∈ s, g i ≤ f i) :
    (∑ i ∈ s, f i) - (∑ i ∈ s, g i) = ∑ i ∈ s, (f i - g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    have hle_a : g a ≤ f a := hle a (Finset.mem_insert_self a s)
    have hle_s : (∑ i ∈ s, g i) ≤ ∑ i ∈ s, f i :=
      Finset.sum_le_sum fun i hi ↦ hle i (Finset.mem_insert_of_mem hi)
    rw [← ih (fun i hi ↦ hle i (Finset.mem_insert_of_mem hi))]
    omega

/-- **Exact Smith-Exponent First-Difference Formula:**
For every `k ≥ 1`, `smithExp C k - smithExp C (k - 1) = #{i < L | [G : G_i] ∣ k}`. -/
theorem smithExp_sub_pred_eq_card_dvd {G : Type*} [Group G] [Fintype G]
    (C : RamificationChain G) {k : ℕ} (hk : 1 ≤ k) :
    smithExp C k - smithExp C (k - 1) =
      ((Finset.range C.L).filter fun i ↦ (C.sub i).index ∣ k).card := by
  unfold smithExp
  rw [sum_sub_sum_of_le _ _ _ (fun i _ ↦ Nat.div_le_div_right (by omega))]
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact div_sub_pred_div (subgroup_index_pos (C.sub i)) hk

/-- For `m < C.L` and `k ≥ 1`, `m + 1 ≤ smithExp C k - smithExp C (k - 1)` holds if and only if
`[G : C.sub m] ∣ k`. -/
theorem le_smithExp_diff_iff_index_dvd {G : Type*} [Group G] [Fintype G]
    (C : RamificationChain G) {m k : ℕ} (hm : m < C.L) (hk : 1 ≤ k) :
    m + 1 ≤ smithExp C k - smithExp C (k - 1) ↔ (C.sub m).index ∣ k := by
  rw [smithExp_sub_pred_eq_card_dvd C hk]
  constructor
  · intro hcard
    by_contra hndvd
    have hsub : ((Finset.range C.L).filter fun i ↦ (C.sub i).index ∣ k) ⊆ Finset.range m := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
      by_contra hge
      have hmi : m ≤ i := by omega
      exact hndvd (dvd_trans (chain_index_dvd_of_le C hmi) hi.2)
    have hle : ((Finset.range C.L).filter fun i ↦ (C.sub i).index ∣ k).card ≤ m := by
      simpa using Finset.card_le_card hsub
    omega
  · intro hdvd
    have hsub : Finset.range (m + 1) ⊆
        ((Finset.range C.L).filter fun i ↦ (C.sub i).index ∣ k) := by
      intro i hi
      have him : i ≤ m := by simp only [Finset.mem_range] at hi; omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        dvd_trans (chain_index_dvd_of_le C him) hdvd⟩
    simpa using Finset.card_le_card hsub

/-- **Exact Group-Forgetting Inverse Reconstruction Theorem (`Arithmetic-disks` §6):**
For every `m : ℕ` (both `m < C.L` and `m ≥ C.L`), the subgroup order `|C.sub m|` is uniquely
recovered from the Smith-exponent step differences via
`Nat.card (C.sub m) = 1 + #{1 ≤ k < |G| | m + 1 ≤ s_k - s_{k-1}}`. -/
theorem card_sub_eq_inverse_smithExp {G : Type*} [Group G] [Fintype G]
    (C : RamificationChain G) (m : ℕ) :
    Nat.card (C.sub m) =
      1 + ((Finset.Ico 1 (Fintype.card G)).filter fun k ↦
        m + 1 ≤ smithExp C k - smithExp C (k - 1)).card := by
  by_cases hm : m < C.L
  · set d : ℕ := (C.sub m).index
    set h : ℕ := Nat.card (C.sub m)
    have hd_pos : 0 < d := subgroup_index_pos (C.sub m)
    have hh_pos : 1 ≤ h := Nat.card_pos
    have hdh : d * h = Fintype.card G := subgroup_index_mul_natCard (C.sub m)
    have hfilter_eq : ((Finset.Ico 1 (Fintype.card G)).filter fun k ↦
        m + 1 ≤ smithExp C k - smithExp C (k - 1)) =
        (Finset.range (h - 1)).image (fun q ↦ d * (q + 1)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨⟨hk1, hkn⟩, hstep⟩
        have hdvd : d ∣ k := (le_smithExp_diff_iff_index_dvd C hm hk1).mp hstep
        rcases hdvd with ⟨t, rfl⟩
        have ht_pos : 1 ≤ t := by
          by_contra ht0
          have hz : t = 0 := by omega
          rw [hz, mul_zero] at hk1
          omega
        have ht_lt : t < h := (Nat.mul_lt_mul_left hd_pos).mp (by omega)
        exact ⟨t - 1, by omega, by congr 1; omega⟩
      · rintro ⟨q, hq, rfl⟩
        have hk1 : 1 ≤ d * (q + 1) := Nat.mul_pos hd_pos (by omega)
        have hkn : d * (q + 1) < Fintype.card G := by
          rw [← hdh]
          exact (Nat.mul_lt_mul_left hd_pos).mpr (by omega)
        refine ⟨⟨hk1, hkn⟩, (le_smithExp_diff_iff_index_dvd C hm hk1).mpr ⟨q + 1, rfl⟩⟩
    have hinj : Function.Injective (fun q : ℕ ↦ d * (q + 1)) := by
      intro q₁ q₂ heq
      have h1 := Nat.eq_of_mul_eq_mul_left hd_pos heq
      omega
    rw [hfilter_eq, Finset.card_image_of_injective _ hinj, Finset.card_range]
    omega
  · have hge : C.L ≤ m := by omega
    have hbot : C.sub m = ⊥ :=
      le_bot_iff.mp ((C.antitone hge).trans (le_of_eq C.terminal))
    have hcard1 : Nat.card (C.sub m) = 1 := by
      rw [hbot]
      exact Subgroup.card_bot
    have hempty : ((Finset.Ico 1 (Fintype.card G)).filter fun k ↦
        m + 1 ≤ smithExp C k - smithExp C (k - 1)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro k hk hle
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      rw [smithExp_sub_pred_eq_card_dvd C hk1] at hle
      have hmax : ((Finset.range C.L).filter fun i ↦ (C.sub i).index ∣ k).card ≤ C.L := by
        calc ((Finset.range C.L).filter fun i ↦ (C.sub i).index ∣ k).card
            ≤ (Finset.range C.L).card := Finset.card_filter_le _ _
          _ = C.L := Finset.card_range C.L
      omega
    rw [hcard1, hempty, Finset.card_empty]

/-! ### Unimodular Row Diagonalization of Lower-Triangular Newton Evaluation Matrices -/

/-- **Unimodular Lower-Triangular Row Diagonalization over Any `CommRing R`:**
If `M : Matrix (Fin n) (Fin n) R` is lower-triangular (`i < j → M i j = 0`), has diagonal
`M j j = d j`, and has below-diagonal entries `M i j = q i j * d j` (`j < i`), then there exists a
lower-unitriangular matrix `E` with `E.det = 1` and `IsUnit E` such that
`E * M = Matrix.diagonal d`. -/
theorem exists_unimodular_row_diag {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (d : Fin n → R) (q : Fin n → Fin n → R)
    (hupper : ∀ i j : Fin n, i < j → M i j = 0)
    (hdiag : ∀ j : Fin n, M j j = d j)
    (hlower : ∀ i j : Fin n, j < i → M i j = q i j * d j) :
    ∃ E : Matrix (Fin n) (Fin n) R,
      E.det = 1 ∧ IsUnit E ∧ E * M = Matrix.diagonal d := by
  let L : Matrix (Fin n) (Fin n) R := fun i j ↦
    if i = j then 1 else if j < i then q i j else 0
  have hL_lower : L.IsLowerTriangular := by
    intro i j hij
    have hne : i ≠ j := ne_of_lt hij
    have hnlt : ¬ (j < i) := not_lt_of_gt hij
    simp [L, hne, hnlt]
  have hL_det : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L hL_lower]
    exact Finset.prod_eq_one fun i _ ↦ by simp [L]
  have hL_unit_det : IsUnit L.det := hL_det ▸ isUnit_one
  have hM_fac : M = L * Matrix.diagonal d := by
    ext i j
    rw [Matrix.mul_diagonal]
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hne : i ≠ j := ne_of_lt hij
      have hnlt : ¬ (j < i) := not_lt_of_gt hij
      simp [L, hne, hnlt, hupper i j hij]
    · simp [L, hdiag i]
    · have hne : i ≠ j := ne_of_gt hji
      simp [L, hne, hji, hlower i j hji]
  refine ⟨L⁻¹, ?_, ?_, ?_⟩
  · have hmul := Matrix.det_nonsing_inv_mul_det L hL_unit_det
    rwa [hL_det, mul_one] at hmul
  · exact (Matrix.isUnit_iff_isUnit_det L⁻¹).mpr (by
      have hmul := Matrix.det_nonsing_inv_mul_det L hL_unit_det
      rw [hL_det, mul_one] at hmul
      exact hmul ▸ isUnit_one)
  · rw [hM_fac, Matrix.nonsing_inv_mul_cancel_left L (Matrix.diagonal d) hL_unit_det]

/-- **Unimodular Newton Evaluation Diagonalization (`u_j * π^{s_j}`):**
If `M` is lower-triangular with diagonal `M j j = ↑(u j) * π ^ (s j)` (`u j : Rˣ`) and every
below-diagonal entry in column `j` (`j < i`) is divisible by `π ^ (s j)`, then there exists
`E : Matrix (Fin n) (Fin n) R` with `E.det = 1` and `IsUnit E` such that
`E * M = Matrix.diagonal (fun j ↦ ↑(u j) * π ^ (s j))`. -/
theorem exists_unimodular_newton_diag {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (π : R) (u : Fin n → Rˣ) (s : Fin n → ℕ)
    (hupper : ∀ i j : Fin n, i < j → M i j = 0)
    (hdiag : ∀ j : Fin n, M j j = ↑(u j) * π ^ (s j))
    (hdvd : ∀ i j : Fin n, j < i → π ^ (s j) ∣ M i j) :
    ∃ E : Matrix (Fin n) (Fin n) R,
      E.det = 1 ∧ IsUnit E ∧ E * M = Matrix.diagonal (fun j ↦ ↑(u j) * π ^ (s j)) := by
  classical
  let q : Fin n → Fin n → R := fun i j ↦
    if h : j < i then Classical.choose (hdvd i j h) * ↑((u j)⁻¹) else 0
  refine exists_unimodular_row_diag M (fun j ↦ ↑(u j) * π ^ (s j)) q hupper hdiag ?_
  intro i j hji
  have hq_eq : q i j = Classical.choose (hdvd i j hji) * ↑((u j)⁻¹) := by
    simp only [q, hji, ↓reduceDIte]
  set c : R := Classical.choose (hdvd i j hji)
  have hspec : M i j = π ^ (s j) * c :=
    Classical.choose_spec (hdvd i j hji)
  have hu : (↑((u j)⁻¹) : R) * ↑(u j) = 1 := Units.inv_mul (u j)
  rw [hq_eq, hspec]
  calc π ^ (s j) * c = π ^ (s j) * c * 1 := (mul_one _).symm
    _ = π ^ (s j) * c * ((↑((u j)⁻¹) : R) * ↑(u j)) := by rw [hu]
    _ = (c * ↑((u j)⁻¹)) * (↑(u j) * π ^ (s j)) := by ring

/-! ## Part II: Normal Fixed-Space Dichotomy, Herbrand Quantization, & Plancherel Reconstruction -/

/-- The `H`-fixed `k`-subspace `V^H = {v ∈ V | ∀ h ∈ H, ρ h v = v}` of a representation `ρ`. -/
def fixedSubspace {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (H : Subgroup G) : Submodule k V where
  carrier := {v : V | ∀ h ∈ H, ρ h v = v}
  zero_mem' := fun h _ ↦ map_zero (ρ h)
  add_mem' := fun {x y} hx hy h hh ↦ by rw [map_add, hx h hh, hy h hh]
  smul_mem' := fun c {x} hx h hh ↦ by rw [map_smul, hx h hh]

/-- `ρ` acts trivially on a subgroup `H` (`∀ h ∈ H, ρ h = LinearMap.id`). -/
def TrivialOn {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (H : Subgroup G) : Prop :=
  ∀ h ∈ H, ρ h = LinearMap.id

/-- Irreducibility of a finite-dimensional `k`-representation `ρ`: `0 < finrank k V` and every
`G`-invariant `k`-subspace is `⊥` or `⊤`. -/
def IsIrreducibleRep {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) : Prop :=
  0 < Module.finrank k V ∧
    ∀ W : Submodule k V, (∀ g : G, ∀ w ∈ W, ρ g w ∈ W) → W = ⊥ ∨ W = ⊤

/-- **Normal-Subgroup Fixed-Space Invariance:**
Whenever `N ◁ G` is normal, `fixedSubspace ρ N` is `G`-invariant. -/
theorem fixedSubspace_invariant_of_normal {k G V : Type*} [Field k] [Group G]
    [AddCommGroup V] [Module k V] (ρ : Representation k G V)
    (N : Subgroup G) [hN : N.Normal] (g : G) {v : V} (hv : v ∈ fixedSubspace ρ N) :
    ρ g v ∈ fixedSubspace ρ N := by
  intro h hh
  have hconj : g⁻¹ * h * g ∈ N := by
    simpa [inv_inv] using hN.conj_mem h hh g⁻¹
  have hfix : ρ (g⁻¹ * h * g) v = v := hv (g⁻¹ * h * g) hconj
  calc ρ h (ρ g v) = (ρ h * ρ g) v := rfl
    _ = ρ (h * g) v := by rw [← map_mul]
    _ = ρ (g * (g⁻¹ * h * g)) v := by congr 2; group
    _ = ρ g (ρ (g⁻¹ * h * g) v) := by rw [map_mul]; rfl
    _ = ρ g v := by rw [hfix]

/-- **`IsIrreducibleRep` Equivalence with `IsSimpleModule (MonoidAlgebra k G) ρ.asModule`:**
For any finite-dimensional `k`-representation `ρ`, `IsIrreducibleRep ρ` is equivalent to
`IsSimpleModule (MonoidAlgebra k G) ρ.asModule`. -/
theorem isIrreducibleRep_iff_isSimpleModule {k G V : Type*} [Field k] [Group G]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] (ρ : Representation k G V) :
    IsIrreducibleRep ρ ↔ IsSimpleModule (MonoidAlgebra k G) ρ.asModule := by
  rw [isSimpleModule_iff]
  constructor
  · rintro ⟨hpos, hirr⟩
    have hnt_V : Nontrivial V := Module.nontrivial_of_finrank_pos hpos
    have hnt_M : Nontrivial (Submodule (MonoidAlgebra k G) ρ.asModule) := by
      obtain ⟨v, hv⟩ := exists_ne (0 : V)
      refine ⟨⟨⊥, ⊤, fun hbt ↦ hv ?_⟩⟩
      have hmem : ρ.asModuleEquiv.symm v ∈ (⊤ : Submodule (MonoidAlgebra k G) ρ.asModule) :=
        Submodule.mem_top
      rw [← hbt, Submodule.mem_bot] at hmem
      simpa using congrArg ρ.asModuleEquiv hmem
    refine { exists_pair_ne := hnt_M.exists_pair_ne, eq_bot_or_eq_top := fun M ↦ ?_ }
    let W : Submodule k V :=
      { carrier := {v : V | ρ.asModuleEquiv.symm v ∈ M}
        zero_mem' := by simp [M.zero_mem]
        add_mem' := fun {a b} ha hb ↦ by
          change ρ.asModuleEquiv.symm (a + b) ∈ M
          rw [map_add]
          exact M.add_mem ha hb
        smul_mem' := fun c {a} ha ↦ by
          change ρ.asModuleEquiv.symm (c • a) ∈ M
          rw [Representation.asModuleEquiv_symm_map_smul]
          exact M.smul_mem (algebraMap k (MonoidAlgebra k G) c) ha }
    have hWinv : ∀ g : G, ∀ w ∈ W, ρ g w ∈ W := by
      intro g w hw
      change ρ.asModuleEquiv.symm (ρ g w) ∈ M
      rw [Representation.asModuleEquiv_symm_map_rho]
      exact M.smul_mem (MonoidAlgebra.of k G g) hw
    rcases hirr W hWinv with hWbot | hWtop
    · left
      ext x
      simp only [Submodule.mem_bot]
      constructor
      · intro hx
        have hmemW : ρ.asModuleEquiv x ∈ W := by simpa [W] using hx
        rw [hWbot, Submodule.mem_bot] at hmemW
        exact ρ.asModuleEquiv.injective (by simpa using hmemW)
      · rintro rfl
        exact M.zero_mem
    · right
      ext x
      simp only [Submodule.mem_top, iff_true]
      have hmemW : ρ.asModuleEquiv x ∈ W := by rw [hWtop]; exact Submodule.mem_top
      simpa [W] using hmemW
  · intro hsimple
    have hnt_M : Nontrivial ρ.asModule := by
      by_contra hnot
      rw [not_nontrivial_iff_subsingleton] at hnot
      have hbt : (⊥ : Submodule (MonoidAlgebra k G) ρ.asModule) = ⊤ := by
        ext x
        simp [Subsingleton.elim x 0]
      exact bot_ne_top hbt
    have hnt_V : Nontrivial V := ρ.asModuleEquiv.symm.toEquiv.nontrivial
    refine ⟨Module.finrank_pos, fun W hWinv ↦ ?_⟩
    have halg_mem : ∀ (r : MonoidAlgebra k G), ∀ w ∈ W, ρ.asAlgebraHom r w ∈ W := by
      intro r
      refine MonoidAlgebra.induction_linear r ?_ ?_ ?_
      · intro w _
        simp [W.zero_mem]
      · intro r₁ r₂ hr₁ hr₂ w hw
        rw [map_add, LinearMap.add_apply]
        exact W.add_mem (hr₁ w hw) (hr₂ w hw)
      · intro g c w hw
        have hsingle : ρ.asAlgebraHom (MonoidAlgebra.single g c) w = c • ρ g w := by
          change (MonoidAlgebra.lift k (V →ₗ[k] V) G ρ) (MonoidAlgebra.single g c) w = c • ρ g w
          simp
        rw [hsingle]
        exact W.smul_mem c (hWinv g w hw)
    let M : Submodule (MonoidAlgebra k G) ρ.asModule :=
      { carrier := {x : ρ.asModule | ρ.asModuleEquiv x ∈ W}
        zero_mem' := by simp [W.zero_mem]
        add_mem' := fun {a b} ha hb ↦ by
          change ρ.asModuleEquiv (a + b) ∈ W
          rw [map_add]
          exact W.add_mem ha hb
        smul_mem' := fun r {a} ha ↦ by
          change ρ.asModuleEquiv (r • a) ∈ W
          rw [Representation.asModuleEquiv_map_smul]
          exact halg_mem r (ρ.asModuleEquiv a) ha }
    rcases hsimple.eq_bot_or_eq_top M with hMbot | hMtop
    · left
      ext v
      simp only [Submodule.mem_bot]
      constructor
      · intro hv
        have hmemM : ρ.asModuleEquiv.symm v ∈ M := by simpa [M] using hv
        rw [hMbot, Submodule.mem_bot] at hmemM
        simpa using congrArg ρ.asModuleEquiv hmemM
      · rintro rfl
        exact W.zero_mem
    · right
      ext v
      simp only [Submodule.mem_top, iff_true]
      have hmemM : ρ.asModuleEquiv.symm v ∈ M := by rw [hMtop]; exact Submodule.mem_top
      simpa [M] using hmemM

open Classical in
/-- **Irreducible Fixed-Space Dimension Dichotomy:**
For any irreducible `ρ` and normal subgroup `N ◁ G`, `finrank k (fixedSubspace ρ N)` equals
`finrank k V` if `TrivialOn ρ N` and `0` otherwise. -/
theorem irred_fixedSubspace_finrank_eq {k G V : Type*} [Field k] [Group G]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] {ρ : Representation k G V}
    (hirr : IsIrreducibleRep ρ) (N : Subgroup G) [N.Normal] :
    Module.finrank k (fixedSubspace ρ N) =
      if TrivialOn ρ N then Module.finrank k V else 0 := by
  have hinv : ∀ g : G, ∀ w ∈ fixedSubspace ρ N, ρ g w ∈ fixedSubspace ρ N :=
    fun g _ hw ↦ fixedSubspace_invariant_of_normal ρ N g hw
  by_cases htriv : TrivialOn ρ N
  · simp only [htriv, ↓reduceIte]
    have htop : fixedSubspace ρ N = ⊤ := by
      ext v
      simp only [Submodule.mem_top, iff_true]
      intro h hh
      rw [htriv h hh, LinearMap.id_apply]
    rw [htop]
    exact finrank_top k V
  · simp only [htriv, ↓reduceIte]
    rcases hirr.2 (fixedSubspace ρ N) hinv with hbot | htop
    · rw [hbot]
      exact finrank_bot k V
    · exfalso
      apply htriv
      intro h hh
      ext v
      have hv : v ∈ fixedSubspace ρ N := by rw [htop]; exact Submodule.mem_top
      exact hv h hh

/-- The local Artin conductor `a(ρ) = ∑_{i < L} (|G_i| / |G_0|) (dim V - dim V^{G_i})`. -/
def artinConductor {k G V : Type*} [Field k] [Group G] [Fintype G]
    [AddCommGroup V] [Module k V] (C : RamificationChain G) (ρ : Representation k G V) : ℚ :=
  ∑ i ∈ Finset.range C.L,
    (Nat.card (C.sub i) : ℚ) / (Nat.card (C.sub 0) : ℚ) *
      ((Module.finrank k V - Module.finrank k (fixedSubspace ρ (C.sub i)) : ℕ) : ℚ)

/-- The Herbrand upper-numbering slope `φ(m) = ∑_{i < m} |G_i| / |G_0|`. -/
def herbrandSlope {G : Type*} [Group G] [Fintype G] (C : RamificationChain G) (m : ℕ) : ℚ :=
  ∑ i ∈ Finset.range m, (Nat.card (C.sub i) : ℚ) / (Nat.card (C.sub 0) : ℚ)

/-- The conductor jump index `c(ρ) = #{i < L | ¬ TrivialOn ρ (C.sub i)}`. -/
def conductorJump {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (C : RamificationChain G) (ρ : Representation k G V) : ℕ := by
  classical
  exact ((Finset.range C.L).filter fun i ↦ ¬ TrivialOn ρ (C.sub i)).card

/-- `conductorJump C ρ` is the unique threshold `c ≤ C.L` such that `TrivialOn ρ (C.sub i)` holds
iff `c ≤ i` across `0 ≤ i ≤ C.L`. -/
theorem conductorJump_le_and_trivial_iff {k G V : Type*} [Field k] [Group G]
    [AddCommGroup V] [Module k V] (C : RamificationChain G) (ρ : Representation k G V) :
    conductorJump C ρ ≤ C.L ∧
      TrivialOn ρ (C.sub (conductorJump C ρ)) ∧
      ∀ i ≤ C.L, (TrivialOn ρ (C.sub i) ↔ conductorJump C ρ ≤ i) := by
  classical
  have htriv_mono : ∀ {i j : ℕ}, i ≤ j → TrivialOn ρ (C.sub i) → TrivialOn ρ (C.sub j) :=
    fun hij ht h hh ↦ ht h (C.antitone hij hh)
  have htriv_L : TrivialOn ρ (C.sub C.L) := by
    rw [C.terminal]
    intro h hh
    rw [Subgroup.mem_bot.mp hh, map_one]
    rfl
  set S := (Finset.range C.L).filter fun i ↦ ¬ TrivialOn ρ (C.sub i)
  have hS_eq : S = Finset.range (conductorJump C ρ) := by
    have hdown : ∀ j ∈ S, ∀ i < j, i ∈ S := by
      intro j hj i hij
      simp only [S, Finset.mem_filter, Finset.mem_range] at hj ⊢
      exact ⟨by omega, fun hti ↦ hj.2 (htriv_mono (le_of_lt hij) hti)⟩
    apply Finset.eq_of_subset_of_card_le
    · intro j hj
      rw [Finset.mem_range]
      have hsub : Finset.range (j + 1) ⊆ S := by
        intro i hi
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) with hlt | rfl
        · exact hdown j hj i hlt
        · exact hj
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_range] at hcard
      change j < S.card
      omega
    · rw [Finset.card_range]
      rfl
  have hc_le : conductorJump C ρ ≤ C.L := by
    calc conductorJump C ρ = S.card := rfl
      _ ≤ (Finset.range C.L).card := Finset.card_filter_le _ _
      _ = C.L := Finset.card_range C.L
  have hiff : ∀ i ≤ C.L, TrivialOn ρ (C.sub i) ↔ conductorJump C ρ ≤ i := by
    intro i hi
    rcases lt_or_eq_of_le hi with hi_lt | rfl
    · have hnot_iff : ¬ TrivialOn ρ (C.sub i) ↔ i < conductorJump C ρ := by
        have hmem : i ∈ S ↔ i ∈ Finset.range (conductorJump C ρ) := by rw [hS_eq]
        simpa [S, hi_lt] using hmem
      constructor
      · intro ht
        by_contra hlt
        exact (hnot_iff.mpr (by omega)) ht
      · intro hge
        by_contra hnt
        have hlt := hnot_iff.mp hnt
        omega
    · exact ⟨fun _ ↦ hc_le, fun _ ↦ htriv_L⟩
  exact ⟨hc_le, (hiff (conductorJump C ρ) hc_le).mpr le_rfl, hiff⟩

/-- `herbrandSlope C` is strictly increasing across all natural indices. -/
theorem herbrandSlope_strictMono {G : Type*} [Group G] [Fintype G] (C : RamificationChain G) :
    StrictMono (herbrandSlope C) := by
  refine strictMono_nat_of_lt_succ fun m ↦ ?_
  unfold herbrandSlope
  rw [Finset.sum_range_succ]
  have hnum : (0 : ℚ) < (Nat.card (C.sub m) : ℚ) := by exact_mod_cast Nat.card_pos
  have hden : (0 : ℚ) < (Nat.card (C.sub 0) : ℚ) := by exact_mod_cast Nat.card_pos
  linarith [div_pos hnum hden]

/-- **Exact Herbrand–Artin Quantization:**
For any normal ramification chain `C` and irreducible representation `ρ`,
`artinConductor C ρ / dim ρ = herbrandSlope C (conductorJump C ρ)`. -/
theorem artinConductor_div_dim_eq_herbrandSlope {k G V : Type*} [Field k] [Group G]
    [Fintype G] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (C : RamificationChain G) (hnorm : ∀ i, (C.sub i).Normal)
    {ρ : Representation k G V} (hirr : IsIrreducibleRep ρ) :
    artinConductor C ρ / (Module.finrank k V : ℚ) = herbrandSlope C (conductorJump C ρ) := by
  obtain ⟨hc_le, _, hiff⟩ := conductorJump_le_and_trivial_iff C ρ
  have hdim_pos : (0 : ℚ) < (Module.finrank k V : ℚ) := by exact_mod_cast hirr.1
  suffices hmul : artinConductor C ρ =
      herbrandSlope C (conductorJump C ρ) * (Module.finrank k V : ℚ) by
    rw [hmul, mul_div_cancel_right₀ _ hdim_pos.ne']
  unfold artinConductor herbrandSlope
  rw [Finset.sum_mul]
  have hsplit : C.L = conductorJump C ρ + (C.L - conductorJump C ρ) := by omega
  rw [hsplit, Finset.sum_range_add]
  have htail : (∑ x ∈ Finset.range (C.L - conductorJump C ρ),
      (Nat.card (C.sub (conductorJump C ρ + x)) : ℚ) / (Nat.card (C.sub 0) : ℚ) *
        ((Module.finrank k V -
          Module.finrank k (fixedSubspace ρ (C.sub (conductorJump C ρ + x))) : ℕ) : ℚ)) = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hx_le : conductorJump C ρ + x ≤ C.L := by
      have hlt := Finset.mem_range.mp hx
      omega
    have htriv : TrivialOn ρ (C.sub (conductorJump C ρ + x)) :=
      (hiff _ hx_le).mpr (Nat.le_add_right _ _)
    have : (C.sub (conductorJump C ρ + x)).Normal := hnorm _
    have hfin := irred_fixedSubspace_finrank_eq hirr (C.sub (conductorJump C ρ + x))
    rw [hfin]
    simp [htriv]
  rw [htail, add_zero]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_lt : i < conductorJump C ρ := Finset.mem_range.mp hi
  have hi_le : i ≤ C.L := le_trans (le_of_lt hi_lt) hc_le
  have hntriv : ¬ TrivialOn ρ (C.sub i) := fun ht ↦ by
    have hge := (hiff i hi_le).mp ht
    omega
  have : (C.sub i).Normal := hnorm i
  have hfin := irred_fixedSubspace_finrank_eq hirr (C.sub i)
  rw [hfin]
  simp [hntriv]

/-! ### Wedderburn–Plancherel Catalog & Conductor Distribution Reconstruction -/

/-- A finite Wedderburn–Plancherel catalog of irreducible `k`-representations of `G` satisfying
quotient dimension-square completeness `∑_{N ≤ ker ρ_a} (dim ρ_a)^2 = [G : N]` for every normal
subgroup `N ◁ G`. -/
structure PlancherelCatalog (G : Type*) [Group G] [Fintype G] (k : Type*) [Field k] where
  ι : Type
  fintypeIdx : Fintype ι
  Space : ι → Type*
  addCommGroup : ∀ a, AddCommGroup (Space a)
  module : ∀ a, Module k (Space a)
  finiteDim : ∀ a, FiniteDimensional k (Space a)
  rep : ∀ a, @Representation k G (Space a) _ _ (addCommGroup a).toAddCommMonoid (module a)
  irred : ∀ a, @IsIrreducibleRep k G (Space a) _ _ (addCommGroup a) (module a) (rep a)
  quotient_sq_sum : ∀ (N : Subgroup G), N.Normal →
    (by
      classical
      letI := fintypeIdx
      exact ∑ a ∈ Finset.univ.filter (fun a : ι ↦
        @TrivialOn k G (Space a) _ _ (addCommGroup a) (module a) (rep a) N),
        (@Module.finrank k (Space a) _ (addCommGroup a).toAddCommMonoid (module a)) ^ 2) = N.index

attribute [instance] PlancherelCatalog.fintypeIdx PlancherelCatalog.addCommGroup
  PlancherelCatalog.module PlancherelCatalog.finiteDim

/-- Dimension of the `a`-th irreducible representation in a `PlancherelCatalog`. -/
def PlancherelCatalog.dim {G k : Type*} [Group G] [Fintype G] [Field k]
    (P : PlancherelCatalog G k) (a : P.ι) : ℕ :=
  Module.finrank k (P.Space a)

/-- Normalized Artin conductor `a(ρ_a) / dim ρ_a` in a `PlancherelCatalog`. -/
def PlancherelCatalog.normConductor {G k : Type*} [Group G] [Fintype G] [Field k]
    (P : PlancherelCatalog G k) (C : RamificationChain G) (a : P.ι) : ℚ :=
  artinConductor C (P.rep a) / (P.dim a : ℚ)

/-- Plancherel cumulative distribution `∑_{a(ρ)/dim ρ ≤ x} (dim ρ)^2 / |G|`. -/
def plancherelCDF {G k : Type*} [Group G] [Fintype G] [Field k]
    (P : PlancherelCatalog G k) (C : RamificationChain G) (x : ℚ) : ℚ := by
  classical
  exact (∑ a ∈ Finset.univ.filter (fun a : P.ι ↦ P.normConductor C a ≤ x),
    (P.dim a : ℚ) ^ 2) / (Fintype.card G : ℚ)

/-- Plancherel probability mass function `∑_{a(ρ)/dim ρ = x} (dim ρ)^2 / |G|`. -/
def plancherelPMF {G k : Type*} [Group G] [Fintype G] [Field k]
    (P : PlancherelCatalog G k) (C : RamificationChain G) (x : ℚ) : ℚ := by
  classical
  exact (∑ a ∈ Finset.univ.filter (fun a : P.ι ↦ P.normConductor C a = x),
    (P.dim a : ℚ) ^ 2) / (Fintype.card G : ℚ)

/-- Total dimension-square Plancherel identity `∑_a (dim ρ_a)^2 = |G|` (specializing at `N = ⊥`). -/
theorem plancherel_total_sq_sum {G k : Type*} [Group G] [Fintype G] [Field k]
    (P : PlancherelCatalog G k) :
    (∑ a : P.ι, (P.dim a) ^ 2) = Fintype.card G := by
  classical
  have hbot := P.quotient_sq_sum ⊥ inferInstance
  have hfilter : (Finset.univ.filter fun a : P.ι ↦ TrivialOn (P.rep a) ⊥) = Finset.univ := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    intro h hh
    rw [Subgroup.mem_bot.mp hh, map_one]
    rfl
  rw [hfilter] at hbot
  have hidx : (⊥ : Subgroup G).index = Fintype.card G := by
    rw [Subgroup.index_bot, Nat.card_eq_fintype_card]
  rw [hidx] at hbot
  exact hbot

/-- **Cumulative Plancherel Mass at Herbrand Slopes (`1 / |G_m|`):**
For every normal ramification chain `C` and every `m ≤ C.L`,
`plancherelCDF P C (herbrandSlope C m) = 1 / |C.sub m|`. -/
theorem plancherel_cdf_at_herbrandSlope {G k : Type*} [Group G] [Fintype G] [Field k]
    (P : PlancherelCatalog G k) (C : RamificationChain G) (hnorm : ∀ i, (C.sub i).Normal)
    {m : ℕ} (hm : m ≤ C.L) :
    plancherelCDF P C (herbrandSlope C m) = 1 / (Nat.card (C.sub m) : ℚ) := by
  classical
  unfold plancherelCDF
  have hfilter : (Finset.univ.filter fun a : P.ι ↦ P.normConductor C a ≤ herbrandSlope C m) =
      Finset.univ.filter (fun a : P.ι ↦ TrivialOn (P.rep a) (C.sub m)) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    dsimp only [PlancherelCatalog.normConductor, PlancherelCatalog.dim]
    rw [artinConductor_div_dim_eq_herbrandSlope C hnorm (P.irred a),
      (herbrandSlope_strictMono C).le_iff_le,
      ← (conductorJump_le_and_trivial_iff C (P.rep a)).2.2 m hm]
  rw [hfilter]
  have hq := P.quotient_sq_sum (C.sub m) (hnorm m)
  have hq_rat : (∑ a ∈ Finset.univ.filter (fun a : P.ι ↦ TrivialOn (P.rep a) (C.sub m)),
      (P.dim a : ℚ) ^ 2) = ((C.sub m).index : ℚ) := by
    unfold PlancherelCatalog.dim
    exact_mod_cast hq
  rw [hq_rat]
  have hmul : ((C.sub m).index : ℚ) * (Nat.card (C.sub m) : ℚ) = (Fintype.card G : ℚ) := by
    exact_mod_cast subgroup_index_mul_natCard (C.sub m)
  have hidx_ne : ((C.sub m).index : ℚ) ≠ 0 := by
    exact_mod_cast (subgroup_index_pos (C.sub m)).ne'
  have hcard_ne : (Nat.card (C.sub m) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := ↥(C.sub m))).ne'
  have hG_ne : (Fintype.card G : ℚ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := G)).ne'
  rw [← hmul]
  field_simp [hcard_ne, hG_ne, hidx_ne]

/-- **Exact Plancherel Jump Atom Probabilities (`1 / |G_m| - 1 / |G_{m-1}|`):**
At `m = 0`, `plancherelPMF P C 0 = 1 / |C.sub 0|`, and for `1 ≤ m ≤ C.L`,
`plancherelPMF P C (herbrandSlope C m) = 1 / |C.sub m| - 1 / |C.sub (m - 1)|`. -/
theorem plancherel_pmf_at_herbrandSlope {G k : Type*} [Group G] [Fintype G] [Field k]
    (P : PlancherelCatalog G k) (C : RamificationChain G) (hnorm : ∀ i, (C.sub i).Normal) :
    plancherelPMF P C (herbrandSlope C 0) = 1 / (Nat.card (C.sub 0) : ℚ) ∧
      ∀ m : ℕ, 1 ≤ m → m ≤ C.L →
        plancherelPMF P C (herbrandSlope C m) =
          1 / (Nat.card (C.sub m) : ℚ) - 1 / (Nat.card (C.sub (m - 1)) : ℚ) := by
  classical
  constructor
  · have hcdf0 := plancherel_cdf_at_herbrandSlope P C hnorm (Nat.zero_le C.L)
    rw [← hcdf0]
    unfold plancherelPMF plancherelCDF
    congr 1
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext a
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    dsimp only [PlancherelCatalog.normConductor, PlancherelCatalog.dim]
    rw [artinConductor_div_dim_eq_herbrandSlope C hnorm (P.irred a),
      (herbrandSlope_strictMono C).injective.eq_iff,
      (herbrandSlope_strictMono C).le_iff_le]
    omega
  · intro m hm1 hmL
    have hcdf_m := plancherel_cdf_at_herbrandSlope P C hnorm hmL
    have hcdf_prev := plancherel_cdf_at_herbrandSlope P C hnorm (by omega : m - 1 ≤ C.L)
    rw [← hcdf_m, ← hcdf_prev]
    unfold plancherelPMF plancherelCDF
    rw [← sub_div]
    congr 1
    set Sm := Finset.univ.filter (fun a : P.ι ↦ P.normConductor C a ≤ herbrandSlope C m)
    set Sp := Finset.univ.filter (fun a : P.ι ↦ P.normConductor C a ≤ herbrandSlope C (m - 1))
    set Se := Finset.univ.filter (fun a : P.ι ↦ P.normConductor C a = herbrandSlope C m)
    have hsub : Sp ⊆ Sm := by
      intro a ha
      simp only [Sp, Sm, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      exact ha.trans ((herbrandSlope_strictMono C).monotone (by omega))
    have hsdiff : Sm \ Sp = Se := by
      ext a
      rw [Finset.mem_sdiff]
      simp only [Sm, Sp, Se, Finset.mem_filter, Finset.mem_univ, true_and]
      dsimp only [PlancherelCatalog.normConductor, PlancherelCatalog.dim]
      rw [artinConductor_div_dim_eq_herbrandSlope C hnorm (P.irred a),
        (herbrandSlope_strictMono C).le_iff_le,
        (herbrandSlope_strictMono C).le_iff_le,
        (herbrandSlope_strictMono C).injective.eq_iff]
      omega
    have hsum_union : (∑ a ∈ Sm \ Sp, (P.dim a : ℚ) ^ 2) + (∑ a ∈ Sp, (P.dim a : ℚ) ^ 2) =
        ∑ a ∈ Sm, (P.dim a : ℚ) ^ 2 := Finset.sum_sdiff hsub
    rw [← hsdiff]
    linarith

/-- **Hilbert's Regular-Representation Mean Identity:**
`∑_a (dim ρ_a) * artinConductor C (ρ_a) = (|G| / |G_0|) * ∑_{i < L} (|G_i| - 1)` and equals
`(2 / |G_0|) * ∑_{k < |G|} smithExp C k`. -/
theorem plancherel_hilbert_mean {G k : Type*} [Group G] [Fintype G] [Field k]
    (P : PlancherelCatalog G k) (C : RamificationChain G) (hnorm : ∀ i, (C.sub i).Normal) :
    (∑ a : P.ι, (P.dim a : ℚ) * artinConductor C (P.rep a)) =
      ((Fintype.card G : ℚ) / (Nat.card (C.sub 0) : ℚ)) *
        (∑ i ∈ Finset.range C.L, ((Nat.card (C.sub i) : ℚ) - 1)) ∧
    (∑ a : P.ι, (P.dim a : ℚ) * artinConductor C (P.rep a)) =
      (2 / (Nat.card (C.sub 0) : ℚ)) *
        (∑ k ∈ Finset.range (Fintype.card G), (smithExp C k : ℚ)) := by
  classical
  have h1 : (∑ a : P.ι, (P.dim a : ℚ) * artinConductor C (P.rep a)) =
      ((Fintype.card G : ℚ) / (Nat.card (C.sub 0) : ℚ)) *
        (∑ i ∈ Finset.range C.L, ((Nat.card (C.sub i) : ℚ) - 1)) := by
    unfold artinConductor
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have : (C.sub i).Normal := hnorm i
    have hterm : ∀ a : P.ι,
        (P.dim a : ℚ) * ((Nat.card (C.sub i) : ℚ) / (Nat.card (C.sub 0) : ℚ) *
          ((Module.finrank k (P.Space a) -
            Module.finrank k (fixedSubspace (P.rep a) (C.sub i)) : ℕ) : ℚ)) =
        ((Nat.card (C.sub i) : ℚ) / (Nat.card (C.sub 0) : ℚ)) *
          (if TrivialOn (P.rep a) (C.sub i) then 0 else (P.dim a : ℚ) ^ 2) := by
      intro a
      have hfin := irred_fixedSubspace_finrank_eq (P.irred a) (C.sub i)
      rw [hfin]
      unfold PlancherelCatalog.dim
      by_cases ht : TrivialOn (P.rep a) (C.sub i)
      · simp [ht]
      · simp only [ht, ↓reduceIte, Nat.sub_zero]
        ring
    simp_rw [hterm, ← Finset.mul_sum]
    have hsplit_sum : (∑ a : P.ι,
        (if TrivialOn (P.rep a) (C.sub i) then (0 : ℚ) else (P.dim a : ℚ) ^ 2)) =
        (Fintype.card G : ℚ) - ((C.sub i).index : ℚ) := by
      have htot : (∑ a : P.ι, (P.dim a : ℚ) ^ 2) = (Fintype.card G : ℚ) := by
        exact_mod_cast plancherel_total_sq_sum P
      have htriv_sum : (∑ a : P.ι,
          (if TrivialOn (P.rep a) (C.sub i) then (P.dim a : ℚ) ^ 2 else 0)) =
          ((C.sub i).index : ℚ) := by
        rw [← Finset.sum_filter]
        unfold PlancherelCatalog.dim
        exact_mod_cast P.quotient_sq_sum (C.sub i) (hnorm i)
      have hadd : (∑ a : P.ι,
          (if TrivialOn (P.rep a) (C.sub i) then (0 : ℚ) else (P.dim a : ℚ) ^ 2)) +
          (∑ a : P.ι,
          (if TrivialOn (P.rep a) (C.sub i) then (P.dim a : ℚ) ^ 2 else 0)) =
          ∑ a : P.ι, (P.dim a : ℚ) ^ 2 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        by_cases ht : TrivialOn (P.rep a) (C.sub i) <;> simp [ht]
      linarith
    rw [hsplit_sum]
    have hmul : ((C.sub i).index : ℚ) * (Nat.card (C.sub i) : ℚ) = (Fintype.card G : ℚ) := by
      exact_mod_cast subgroup_index_mul_natCard (C.sub i)
    have he_ne : (Nat.card (C.sub 0) : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.card_pos (α := ↥(C.sub 0))).ne'
    rw [← hmul]
    field_simp [he_ne]
  refine ⟨h1, ?_⟩
  rw [h1]
  have hhilb : (2 : ℚ) * (∑ k ∈ Finset.range (Fintype.card G), (smithExp C k : ℚ)) =
      (Fintype.card G : ℚ) *
        (∑ i ∈ Finset.range C.L, ((Nat.card (C.sub i) : ℚ) - 1)) := by
    have hnat := two_mul_sum_smithExp_eq_hilbert C
    have hcast : ((2 * ∑ k ∈ Finset.range (Fintype.card G), smithExp C k : ℕ) : ℚ) =
        ((Fintype.card G * ∑ i ∈ Finset.range C.L, (Nat.card (C.sub i) - 1) : ℕ) : ℚ) := by
      exact_mod_cast hnat
    push_cast at hcast
    rw [hcast]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hpos : 1 ≤ Nat.card (C.sub i) := Nat.card_pos
    exact Nat.cast_sub hpos
  have he_ne : (Nat.card (C.sub 0) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := ↥(C.sub 0))).ne'
  field_simp [he_ne]
  linarith

open Classical in
/-- Expresses `plancherelCDF P C x` for arbitrary `x : ℚ` solely in terms of the sequence
`m ↦ Nat.card (C.sub m)`. -/
lemma plancherelCDF_eq_from_sub_cards {G k : Type*} [Group G] [Fintype G] [Field k]
    (P : PlancherelCatalog G k) (C : RamificationChain G) (hnorm : ∀ i, (C.sub i).Normal)
    (x : ℚ) :
    plancherelCDF P C x =
      if x < 0 then 0
      else if herbrandSlope C C.L ≤ x then 1
      else 1 / (Nat.card (C.sub
        (((Finset.range (C.L + 1)).filter fun m ↦ herbrandSlope C m ≤ x).sup id)) : ℚ) := by
  by_cases hx0 : x < 0
  · simp only [hx0, ↓reduceIte]
    unfold plancherelCDF
    have hempty : (Finset.univ.filter fun a : P.ι ↦ P.normConductor C a ≤ x) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro a _ hle
      unfold PlancherelCatalog.normConductor PlancherelCatalog.dim at hle
      rw [artinConductor_div_dim_eq_herbrandSlope C hnorm (P.irred a)] at hle
      have hge0 : 0 ≤ herbrandSlope C (conductorJump C (P.rep a)) := by
        have h := (herbrandSlope_strictMono C).monotone
          (Nat.zero_le (conductorJump C (P.rep a)))
        simpa [herbrandSlope] using h
      linarith
    rw [hempty, Finset.sum_empty, zero_div]
  · simp only [hx0, ↓reduceIte]
    have hx_nonneg : 0 ≤ x := not_lt.mp hx0
    by_cases hxL : herbrandSlope C C.L ≤ x
    · simp only [hxL, ↓reduceIte]
      have hcdfL := plancherel_cdf_at_herbrandSlope P C hnorm le_rfl
      have hcardL : Nat.card (C.sub C.L) = 1 := by
        rw [C.terminal]
        exact Subgroup.card_bot
      rw [hcardL, Nat.cast_one, div_one] at hcdfL
      rw [← hcdfL]
      unfold plancherelCDF
      congr 1
      refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have ha_le : P.normConductor C a ≤ herbrandSlope C C.L := by
        unfold PlancherelCatalog.normConductor PlancherelCatalog.dim
        rw [artinConductor_div_dim_eq_herbrandSlope C hnorm (P.irred a)]
        exact (herbrandSlope_strictMono C).monotone
          (conductorJump_le_and_trivial_iff C (P.rep a)).1
      exact ⟨fun _ ↦ ha_le, fun _ ↦ ha_le.trans hxL⟩
    · simp only [hxL, ↓reduceIte]
      set S := (Finset.range (C.L + 1)).filter fun m ↦ herbrandSlope C m ≤ x
      have hS_ne : S.Nonempty :=
        ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simpa [herbrandSlope]⟩⟩
      set m₀ : ℕ := S.sup id
      have hm₀_eq_max : m₀ = S.max' hS_ne :=
        le_antisymm (Finset.sup_le fun m hm ↦ Finset.le_max' S m hm)
          (Finset.le_sup (f := id) (Finset.max'_mem S hS_ne))
      have hm₀_mem : m₀ ∈ S := hm₀_eq_max ▸ Finset.max'_mem S hS_ne
      have hm₀_le_L : m₀ ≤ C.L := by
        have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hm₀_mem).1
        omega
      have hm₀_slope : herbrandSlope C m₀ ≤ x := (Finset.mem_filter.mp hm₀_mem).2
      rw [← plancherel_cdf_at_herbrandSlope P C hnorm hm₀_le_L]
      unfold plancherelCDF
      congr 1
      refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hle
        have hc_le : conductorJump C (P.rep a) ≤ C.L :=
          (conductorJump_le_and_trivial_iff C (P.rep a)).1
        have hslope_eq : P.normConductor C a = herbrandSlope C (conductorJump C (P.rep a)) := by
          unfold PlancherelCatalog.normConductor PlancherelCatalog.dim
          exact artinConductor_div_dim_eq_herbrandSlope C hnorm (P.irred a)
        have hmemS : conductorJump C (P.rep a) ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hslope_eq ▸ hle⟩
        have hle_m₀ : conductorJump C (P.rep a) ≤ m₀ := Finset.le_sup (f := id) hmemS
        rw [hslope_eq]
        exact (herbrandSlope_strictMono C).monotone hle_m₀
      · exact fun hle ↦ hle.trans hm₀_slope

lemma artinConductor_extend_length {G k V : Type*} [Group G] [Fintype G] [Field k]
    [AddCommGroup V] [Module k V] (C : RamificationChain G) (M : ℕ) (hLM : C.L ≤ M)
    (ρ : Representation k G V) :
    artinConductor ⟨M, C.sub, C.antitone,
      le_bot_iff.mp ((C.antitone hLM).trans (le_of_eq C.terminal))⟩ ρ =
      artinConductor C ρ := by
  let C_ext : RamificationChain G :=
    ⟨M, C.sub, C.antitone, le_bot_iff.mp ((C.antitone hLM).trans (le_of_eq C.terminal))⟩
  show artinConductor C_ext ρ = artinConductor C ρ
  unfold artinConductor
  change (∑ i ∈ Finset.range M,
      (Nat.card (C.sub i) : ℚ) / (Nat.card (C.sub 0) : ℚ) *
        ((Module.finrank k V - Module.finrank k (fixedSubspace ρ (C.sub i)) : ℕ) : ℚ)) =
    ∑ i ∈ Finset.range C.L,
      (Nat.card (C.sub i) : ℚ) / (Nat.card (C.sub 0) : ℚ) *
        ((Module.finrank k V - Module.finrank k (fixedSubspace ρ (C.sub i)) : ℕ) : ℚ)
  have hsp : M = C.L + (M - C.L) := by omega
  rw [hsp, Finset.sum_range_add]
  have hzero : (∑ j ∈ Finset.range (M - C.L),
      (Nat.card (C.sub (C.L + j)) : ℚ) / (Nat.card (C.sub 0) : ℚ) *
        ((Module.finrank k V -
          Module.finrank k (fixedSubspace ρ (C.sub (C.L + j))) : ℕ) : ℚ)) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hbot : C.sub (C.L + j) = ⊥ :=
      le_bot_iff.mp ((C.antitone (Nat.le_add_right _ _)).trans (le_of_eq C.terminal))
    have htop : fixedSubspace ρ (C.sub (C.L + j)) = ⊤ := by
      rw [hbot]
      ext v
      simp only [Submodule.mem_top, iff_true]
      intro h hh
      rw [Subgroup.mem_bot.mp hh, map_one]
      rfl
    rw [htop, finrank_top, Nat.sub_self, Nat.cast_zero, mul_zero]
  rw [hzero, add_zero]

lemma plancherelPMF_eq_cdf_sub {G k : Type*} [Group G] [Fintype G] [Field k]
    (P : PlancherelCatalog G k) (C : RamificationChain G)
    (vals : Finset ℚ) (x : ℚ)
    (hbel : (vals.filter (· < x)).Nonempty)
    (hvals : ∀ a : P.ι, P.normConductor C a ∈ vals) :
    plancherelPMF P C x =
      plancherelCDF P C x - plancherelCDF P C ((vals.filter (· < x)).max' hbel) := by
  classical
  set below : Finset ℚ := vals.filter (· < x)
  set y : ℚ := below.max' hbel
  have hy_lt : y < x := (Finset.mem_filter.mp (Finset.max'_mem below hbel)).2
  unfold plancherelPMF plancherelCDF
  rw [← sub_div]
  congr 1
  set Sx := Finset.univ.filter (fun a : P.ι ↦ P.normConductor C a ≤ x)
  set Sy := Finset.univ.filter (fun a : P.ι ↦ P.normConductor C a ≤ y)
  set Se := Finset.univ.filter (fun a : P.ι ↦ P.normConductor C a = x)
  have hsub : Sy ⊆ Sx := fun a ha ↦ by
    simp only [Sy, Sx, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    linarith
  have hsdiff : Sx \ Sy = Se := by
    ext a
    simp only [Sx, Sy, Se, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hle, hnle⟩
      rcases lt_or_eq_of_le hle with hlt | heq
      · exfalso
        have hmem_b : P.normConductor C a ∈ below := Finset.mem_filter.mpr ⟨hvals a, hlt⟩
        exact hnle (Finset.le_max' below _ hmem_b)
      · exact heq
    · rintro heq
      rw [heq]
      exact ⟨le_rfl, by linarith⟩
  have hsum := Finset.sum_sdiff (f := fun a : P.ι ↦ (P.dim a : ℚ) ^ 2) hsub
  rw [← hsdiff]
  linarith

lemma plancherelPMF_eq_cdf_of_no_below {G k : Type*} [Group G] [Fintype G] [Field k]
    (P : PlancherelCatalog G k) (C : RamificationChain G)
    (vals : Finset ℚ) (x : ℚ)
    (hnbel : ¬ (vals.filter (· < x)).Nonempty)
    (hvals : ∀ a : P.ι, P.normConductor C a ∈ vals) :
    plancherelPMF P C x = plancherelCDF P C x := by
  classical
  unfold plancherelPMF plancherelCDF
  congr 1
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext a
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  constructor
  · exact le_of_eq
  · intro hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · exfalso
      exact hnbel ⟨P.normConductor C a, Finset.mem_filter.mpr ⟨hvals a, hlt⟩⟩
    · exact heq

/-- **Unifying Plancherel Reconstruction Theorem (`Arithmetic-disks` §6):**
Any two normal ramification chains `(G₁, C₁, P₁)` and `(G₂, C₂, P₂)` of equal group order whose
Smith exponents coincide on `0 ≤ k < |G₁|` have **identical** Plancherel cumulative distribution
functions `plancherelCDF` and probability mass functions `plancherelPMF` across **all** `x : ℚ`
(even if `C₁.L ≠ C₂.L` or `G₁` and `G₂` are non-isomorphic). -/
theorem plancherel_dist_eq_of_smithExp_eq
    {G₁ G₂ k₁ k₂ : Type*} [Group G₁] [Fintype G₁] [Group G₂] [Fintype G₂]
    [Field k₁] [Field k₂]
    (P₁ : PlancherelCatalog G₁ k₁) (C₁ : RamificationChain G₁) (hn₁ : ∀ i, (C₁.sub i).Normal)
    (P₂ : PlancherelCatalog G₂ k₂) (C₂ : RamificationChain G₂) (hn₂ : ∀ i, (C₂.sub i).Normal)
    (hcardG : Fintype.card G₁ = Fintype.card G₂)
    (hsmith : ∀ k < Fintype.card G₁, smithExp C₁ k = smithExp C₂ k) :
    (∀ m : ℕ, Nat.card (C₁.sub m) = Nat.card (C₂.sub m)) ∧
    (∀ m : ℕ, herbrandSlope C₁ m = herbrandSlope C₂ m) ∧
    (∀ x : ℚ, plancherelCDF P₁ C₁ x = plancherelCDF P₂ C₂ x) ∧
    (∀ x : ℚ, plancherelPMF P₁ C₁ x = plancherelPMF P₂ C₂ x) := by
  have hsub_cards : ∀ m : ℕ, Nat.card (C₁.sub m) = Nat.card (C₂.sub m) := by
    intro m
    rw [card_sub_eq_inverse_smithExp C₁ m, card_sub_eq_inverse_smithExp C₂ m, ← hcardG]
    congr 1
    congr 1
    refine Finset.filter_congr fun k hk ↦ ?_
    rcases Finset.mem_Ico.mp hk with ⟨hk1, hkn⟩
    rw [hsmith k hkn, hsmith (k - 1) (by omega)]
  have hslopes : ∀ m : ℕ, herbrandSlope C₁ m = herbrandSlope C₂ m := by
    intro m
    unfold herbrandSlope
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hsub_cards i, hsub_cards 0]
  have hcdf : ∀ x : ℚ, plancherelCDF P₁ C₁ x = plancherelCDF P₂ C₂ x := by
    classical
    intro x
    set Lmax : ℕ := max C₁.L C₂.L
    let C₁' : RamificationChain G₁ :=
      ⟨Lmax, C₁.sub, C₁.antitone, le_bot_iff.mp ((C₁.antitone (le_max_left _ _)).trans
        (le_of_eq C₁.terminal))⟩
    let C₂' : RamificationChain G₂ :=
      ⟨Lmax, C₂.sub, C₂.antitone, le_bot_iff.mp ((C₂.antitone (le_max_right _ _)).trans
        (le_of_eq C₂.terminal))⟩
    have hcdf₁_eq : plancherelCDF P₁ C₁ x = plancherelCDF P₁ C₁' x := by
      unfold plancherelCDF
      congr 1
      refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext a
      rw [Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]
      dsimp only [PlancherelCatalog.normConductor, C₁']
      rw [artinConductor_extend_length C₁ Lmax (le_max_left _ _) (P₁.rep a)]
    have hcdf₂_eq : plancherelCDF P₂ C₂ x = plancherelCDF P₂ C₂' x := by
      unfold plancherelCDF
      congr 1
      refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext a
      rw [Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]
      dsimp only [PlancherelCatalog.normConductor, C₂']
      rw [artinConductor_extend_length C₂ Lmax (le_max_right _ _) (P₂.rep a)]
    rw [hcdf₁_eq, hcdf₂_eq,
      plancherelCDF_eq_from_sub_cards P₁ C₁' hn₁ x,
      plancherelCDF_eq_from_sub_cards P₂ C₂' hn₂ x]
    have hslope_ext₁ : ∀ m, herbrandSlope C₁' m = herbrandSlope C₁ m := fun _ ↦ rfl
    have hslope_ext₂ : ∀ m, herbrandSlope C₂' m = herbrandSlope C₂ m := fun _ ↦ rfl
    have hL₁ : C₁'.L = Lmax := rfl
    have hL₂ : C₂'.L = Lmax := rfl
    have hsub₁ : C₁'.sub = C₁.sub := rfl
    have hsub₂ : C₂'.sub = C₂.sub := rfl
    simp_rw [hL₁, hL₂, hsub₁, hsub₂, hslope_ext₁, hslope_ext₂, hslopes, hsub_cards]
  have hpmf : ∀ x : ℚ, plancherelPMF P₁ C₁ x = plancherelPMF P₂ C₂ x := by
    classical
    intro x
    set vals : Finset ℚ :=
      (Finset.range (C₁.L + 1)).image (herbrandSlope C₁) ∪
      (Finset.range (C₂.L + 1)).image (herbrandSlope C₂)
    have hv₁ : ∀ a : P₁.ι, P₁.normConductor C₁ a ∈ vals := fun a ↦
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨conductorJump C₁ (P₁.rep a),
        Finset.mem_range.mpr (Nat.lt_succ_of_le
          (conductorJump_le_and_trivial_iff C₁ (P₁.rep a)).1),
        (artinConductor_div_dim_eq_herbrandSlope C₁ hn₁ (P₁.irred a)).symm⟩)
    have hv₂ : ∀ a : P₂.ι, P₂.normConductor C₂ a ∈ vals := fun a ↦
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨conductorJump C₂ (P₂.rep a),
        Finset.mem_range.mpr (Nat.lt_succ_of_le
          (conductorJump_le_and_trivial_iff C₂ (P₂.rep a)).1),
        (artinConductor_div_dim_eq_herbrandSlope C₂ hn₂ (P₂.irred a)).symm⟩)
    by_cases hmem : x ∈ vals
    · by_cases hbel : (vals.filter (· < x)).Nonempty
      · rw [plancherelPMF_eq_cdf_sub P₁ C₁ vals x hbel hv₁,
          plancherelPMF_eq_cdf_sub P₂ C₂ vals x hbel hv₂, hcdf x, hcdf _]
      · rw [plancherelPMF_eq_cdf_of_no_below P₁ C₁ vals x hbel hv₁,
          plancherelPMF_eq_cdf_of_no_below P₂ C₂ vals x hbel hv₂, hcdf x]
    · have hzero₁ : plancherelPMF P₁ C₁ x = 0 := by
        unfold plancherelPMF
        have hemp : (Finset.univ.filter fun a : P₁.ι ↦ P₁.normConductor C₁ a = x) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro a _ heq
          exact hmem (heq ▸ hv₁ a)
        rw [hemp, Finset.sum_empty, zero_div]
      have hzero₂ : plancherelPMF P₂ C₂ x = 0 := by
        unfold plancherelPMF
        have hemp : (Finset.univ.filter fun a : P₂.ι ↦ P₂.normConductor C₂ a = x) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro a _ heq
          exact hmem (heq ▸ hv₂ a)
        rw [hemp, Finset.sum_empty, zero_div]
      rw [hzero₁, hzero₂]
  exact ⟨hsub_cards, hslopes, hcdf, hpmf⟩

/-! ## Part III: Non-Isomorphic `D_4` vs `Q_8` Isospectral Smith & Plancherel Realization -/

lemma zmod4_cases (i : ZMod 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  have hlt : i.val < 4 := ZMod.val_lt i
  have hval : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
  have hcast : ((i.val : ℕ) : ZMod 4) = i := ZMod.natCast_zmod_val i
  rcases hval with h | h | h | h
  · left; rw [← hcast, h]; rfl
  · right; left; rw [← hcast, h]; rfl
  · right; right; left; rw [← hcast, h]; rfl
  · right; right; right; rw [← hcast, h]; rfl

lemma quaternion2_sq_eq_one_iff (g : QuaternionGroup 2) :
    g * g = 1 ↔ g = QuaternionGroup.a 0 ∨ g = QuaternionGroup.a 2 := by
  cases g with
  | a i =>
    rcases zmod4_cases i with rfl | rfl | rfl | rfl
    · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ rfl⟩
    · refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · exfalso
        have hinj : (1 + 1 : ZMod 4) = 0 := by
          have h1 : QuaternionGroup.a (1 + 1) = QuaternionGroup.a 0 := h
          exact QuaternionGroup.a.inj h1
        have hval : ((1 + 1 : ZMod 4)).val = (0 : ZMod 4).val := congrArg ZMod.val hinj
        change 2 = 0 at hval
        omega
      · rcases h with h0 | h2
        · have hv := congrArg ZMod.val (QuaternionGroup.a.inj h0); change 1 = 0 at hv; omega
        · have hv := congrArg ZMod.val (QuaternionGroup.a.inj h2); change 1 = 2 at hv; omega
    · exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ rfl⟩
    · refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · exfalso
        have hinj : (3 + 3 : ZMod 4) = 0 := QuaternionGroup.a.inj h
        have hval : ((3 + 3 : ZMod 4)).val = (0 : ZMod 4).val := congrArg ZMod.val hinj
        change 2 = 0 at hval
        omega
      · rcases h with h0 | h2
        · have hv := congrArg ZMod.val (QuaternionGroup.a.inj h0); change 3 = 0 at hv; omega
        · have hv := congrArg ZMod.val (QuaternionGroup.a.inj h2); change 3 = 2 at hv; omega
  | xa i =>
    refine ⟨fun h ↦ ?_, fun h ↦ nomatch h⟩
    exfalso
    have hprod : QuaternionGroup.xa i * QuaternionGroup.xa i = QuaternionGroup.a 2 := by
      rcases zmod4_cases i with rfl | rfl | rfl | rfl <;> rfl
    rw [hprod] at h
    have hv := congrArg ZMod.val (QuaternionGroup.a.inj h)
    change 2 = 0 at hv
    omega

/-- **`DihedralGroup 4` and `QuaternionGroup 2` Are Non-Isomorphic:**
`DihedralGroup 4` has three distinct solutions `r 0, r 2, sr 0` to `g * g = 1`, whereas
`QuaternionGroup 2` has only two (`a 0, a 2`). -/
theorem not_nonempty_dihedral4_mulEquiv_quaternion2 :
    ¬ Nonempty (DihedralGroup 4 ≃* QuaternionGroup 2) := by
  rintro ⟨φ⟩
  have h1 : φ (DihedralGroup.r 0) * φ (DihedralGroup.r 0) = 1 := by
    rw [← map_mul]; exact map_one φ
  have h2 : φ (DihedralGroup.r 2) * φ (DihedralGroup.r 2) = 1 := by
    rw [← map_mul]
    have hr2 : DihedralGroup.r (2 : ZMod 4) * DihedralGroup.r 2 = 1 := rfl
    rw [hr2, map_one]
  have h3 : φ (DihedralGroup.sr 0) * φ (DihedralGroup.sr 0) = 1 := by
    rw [← map_mul]
    have hsr0 : DihedralGroup.sr (0 : ZMod 4) * DihedralGroup.sr 0 = 1 := rfl
    rw [hsr0, map_one]
  have hc1 := (quaternion2_sq_eq_one_iff _).mp h1
  have hc2 := (quaternion2_sq_eq_one_iff _).mp h2
  have hc3 := (quaternion2_sq_eq_one_iff _).mp h3
  have hne12 : DihedralGroup.r (0 : ZMod 4) ≠ DihedralGroup.r 2 := by
    intro h
    have hv := congrArg ZMod.val (DihedralGroup.r.inj h)
    change 0 = 2 at hv
    omega
  have hne13 : DihedralGroup.r (0 : ZMod 4) ≠ DihedralGroup.sr 0 := fun h ↦ nomatch h
  have hne23 : DihedralGroup.r (2 : ZMod 4) ≠ DihedralGroup.sr 0 := fun h ↦ nomatch h
  rcases hc1 with e1 | e1 <;> rcases hc2 with e2 | e2 <;> rcases hc3 with e3 | e3
  · exact hne12 (φ.injective (e1.trans e2.symm))
  · exact hne12 (φ.injective (e1.trans e2.symm))
  · exact hne13 (φ.injective (e1.trans e3.symm))
  · exact hne23 (φ.injective (e2.trans e3.symm))
  · exact hne23 (φ.injective (e2.trans e3.symm))
  · exact hne13 (φ.injective (e1.trans e3.symm))
  · exact hne12 (φ.injective (e1.trans e2.symm))
  · exact hne12 (φ.injective (e1.trans e2.symm))

/-- The normal center subgroup `{r 0, r 2}` of `DihedralGroup 4`. -/
def d4Center : Subgroup (DihedralGroup 4) where
  carrier := {g | g = DihedralGroup.r 0 ∨ g = DihedralGroup.r 2}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro a b (rfl | rfl) (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  inv_mem' := by
    rintro a (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr rfl

lemma d4Center_normal : d4Center.Normal := by
  constructor
  rintro n (rfl | rfl) g
  · change g * 1 * g⁻¹ ∈ d4Center
    rw [mul_one, mul_inv_cancel]
    exact d4Center.one_mem
  · right
    cases g with
    | r j =>
      change DihedralGroup.r (j + 2 + -j) = DihedralGroup.r 2
      congr 1; ring
    | sr j =>
      change DihedralGroup.r (j - (j + 2)) = DihedralGroup.r 2
      have hneg2 : (-2 : ZMod 4) = 2 := rfl
      have hring : j - (j + (2 : ZMod 4)) = -2 := by ring
      rw [hring, hneg2]

/-- The normal center subgroup `{a 0, a 2}` of `QuaternionGroup 2`. -/
def q8Center : Subgroup (QuaternionGroup 2) where
  carrier := {g | g = QuaternionGroup.a 0 ∨ g = QuaternionGroup.a 2}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro a b (rfl | rfl) (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  inv_mem' := by
    rintro a (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr rfl

lemma q8Center_normal : q8Center.Normal := by
  constructor
  rintro n (rfl | rfl) g
  · change g * 1 * g⁻¹ ∈ q8Center
    rw [mul_one, mul_inv_cancel]
    exact q8Center.one_mem
  · right
    cases g with
    | a j =>
      change QuaternionGroup.a (j + 2 + -j) = QuaternionGroup.a 2
      congr 1; ring
    | xa j =>
      rcases zmod4_cases j with rfl | rfl | rfl | rfl <;> rfl

/-- Normal center ramification chain `D_4 ≥ Z(D_4) ≥ ⊥` of length `2`. -/
def d4Chain : RamificationChain (DihedralGroup 4) where
  L := 2
  sub
    | 0 => ⊤
    | 1 => d4Center
    | _ + 2 => ⊥
  antitone := by
    intro i j hij
    rcases i with _ | _ | i <;> rcases j with _ | _ | j
    · exact le_rfl
    · exact le_top
    · exact le_top
    · omega
    · exact le_rfl
    · exact bot_le
    · omega
    · omega
    · exact le_rfl
  terminal := rfl

/-- Normal center ramification chain `Q_8 ≥ Z(Q_8) ≥ ⊥` of length `2`. -/
def q8Chain : RamificationChain (QuaternionGroup 2) where
  L := 2
  sub
    | 0 => ⊤
    | 1 => q8Center
    | _ + 2 => ⊥
  antitone := by
    intro i j hij
    rcases i with _ | _ | i <;> rcases j with _ | _ | j
    · exact le_rfl
    · exact le_top
    · exact le_top
    · omega
    · exact le_rfl
    · exact bot_le
    · omega
    · omega
    · exact le_rfl
  terminal := rfl

lemma d4Chain_normal (i : ℕ) : (d4Chain.sub i).Normal := by
  rcases i with _ | _ | i
  · dsimp only [d4Chain]; infer_instance
  · exact d4Center_normal
  · dsimp only [d4Chain]; infer_instance

lemma q8Chain_normal (i : ℕ) : (q8Chain.sub i).Normal := by
  rcases i with _ | _ | i
  · dsimp only [q8Chain]; infer_instance
  · exact q8Center_normal
  · dsimp only [q8Chain]; infer_instance

lemma card_d4Center : Nat.card ↥d4Center = 2 ∧ d4Center.index = 4 := by
  have hequiv : Bool ≃ ↥d4Center :=
    { toFun := fun b ↦ if b then ⟨DihedralGroup.r 2, Or.inr rfl⟩
        else ⟨DihedralGroup.r 0, Or.inl rfl⟩
      invFun := fun x ↦ x.1.rec (fun i ↦ i.val == 2) (fun _ ↦ false)
      left_inv := fun b ↦ by cases b <;> rfl
      right_inv := by
        rintro ⟨g, rfl | rfl⟩ <;> rfl }
  have hcard : Nat.card ↥d4Center = 2 := by
    rw [← Nat.card_congr hequiv, Nat.card_eq_fintype_card, Fintype.card_bool]
  have hmul := subgroup_index_mul_natCard d4Center
  rw [hcard, DihedralGroup.card] at hmul
  exact ⟨hcard, by omega⟩

lemma card_q8Center : Nat.card ↥q8Center = 2 ∧ q8Center.index = 4 := by
  have hequiv : Bool ≃ ↥q8Center :=
    { toFun := fun b ↦ if b then ⟨QuaternionGroup.a 2, Or.inr rfl⟩
        else ⟨QuaternionGroup.a 0, Or.inl rfl⟩
      invFun := fun x ↦ x.1.rec (fun i ↦ i.val == 2) (fun _ ↦ false)
      left_inv := fun b ↦ by cases b <;> rfl
      right_inv := by
        rintro ⟨g, rfl | rfl⟩ <;> rfl }
  have hcard : Nat.card ↥q8Center = 2 := by
    rw [← Nat.card_congr hequiv, Nat.card_eq_fintype_card, Fintype.card_bool]
  have hmul := subgroup_index_mul_natCard q8Center
  rw [hcard, QuaternionGroup.card] at hmul
  exact ⟨hcard, by omega⟩

/-! ### Constructive `PlancherelCatalog`s over `ℂ` for `DihedralGroup 4` and `QuaternionGroup 2` -/

/-- Parity bit on `ZMod 4` (`false` on `0, 2`; `true` on `1, 3`). -/
def oddZMod4 (i : ZMod 4) : Bool :=
  i.val % 2 == 1

lemma oddZMod4_add (i j : ZMod 4) : oddZMod4 (i + j) = xor (oddZMod4 i) (oddZMod4 j) := by
  rcases zmod4_cases i with rfl | rfl | rfl | rfl <;>
    rcases zmod4_cases j with rfl | rfl | rfl | rfl <;> rfl

lemma oddZMod4_sub (i j : ZMod 4) : oddZMod4 (j - i) = xor (oddZMod4 i) (oddZMod4 j) := by
  rcases zmod4_cases i with rfl | rfl | rfl | rfl <;>
    rcases zmod4_cases j with rfl | rfl | rfl | rfl <;> rfl

lemma oddZMod4_two_add_sub (i j : ZMod 4) :
    oddZMod4 (2 + j - i) = xor (oddZMod4 i) (oddZMod4 j) := by
  rcases zmod4_cases i with rfl | rfl | rfl | rfl <;>
    rcases zmod4_cases j with rfl | rfl | rfl | rfl <;> rfl

/-- Walsh–Hadamard sign character `(±1 : ℂ)` associated to one of the four characters `Fin 4` of
`Bool × Bool`. -/
def kleinCharSign (a : Fin 4) (p : Bool × Bool) : ℂ :=
  let bit : Bool :=
    match a.1 with
    | 0 => false
    | 1 => p.1
    | 2 => p.2
    | _ => xor p.1 p.2
  if bit then -1 else 1

lemma kleinCharSign_xor (a : Fin 4) (p q : Bool × Bool) :
    kleinCharSign a (xor p.1 q.1, xor p.2 q.2) = kleinCharSign a p * kleinCharSign a q := by
  have ha : a.1 = 0 ∨ a.1 = 1 ∨ a.1 = 2 ∨ a.1 = 3 := by have := a.2; omega
  rcases p with ⟨p1, p2⟩
  rcases q with ⟨q1, q2⟩
  rcases ha with h | h | h | h <;>
    simp only [kleinCharSign, h] <;>
    cases p1 <;> cases p2 <;> cases q1 <;> cases q2 <;> norm_num

/-- 1D representation on `ℂ` attached to any group projection `π : G → Bool × Bool` satisfying the
`xor` law. -/
def kleinOneDimRep {G : Type*} [Group G] (π : G → Bool × Bool)
    (h1 : π 1 = (false, false))
    (hmul : ∀ g₁ g₂ : G, π (g₁ * g₂) = (xor (π g₁).1 (π g₂).1, xor (π g₁).2 (π g₂).2))
    (a : Fin 4) : Representation ℂ G ℂ where
  toFun g := kleinCharSign a (π g) • LinearMap.id
  map_one' := by
    ext
    have h0 : kleinCharSign a (false, false) = 1 := by
      have ha : a.1 = 0 ∨ a.1 = 1 ∨ a.1 = 2 ∨ a.1 = 3 := by have := a.2; omega
      rcases ha with h | h | h | h <;> simp [kleinCharSign, h]
    simp [h1, h0]
  map_mul' g₁ g₂ := by
    ext
    simp [hmul g₁ g₂, kleinCharSign_xor, mul_comm]

lemma oneDim_isIrreducibleRep {G : Type*} [Group G] (ρ : Representation ℂ G ℂ) :
    IsIrreducibleRep ρ := by
  refine ⟨by simp, fun W _ ↦ ?_⟩
  by_cases hW : W = ⊥
  · exact Or.inl hW
  · right
    obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
    ext z
    simp only [Submodule.mem_top, iff_true]
    have h1 : (1 : ℂ) ∈ W := by
      simpa [inv_mul_cancel₀ hv0] using W.smul_mem v⁻¹ hvW
    simpa using W.smul_mem z h1

lemma fin2_cases (k : Fin 2) : k = 0 ∨ k = 1 := by
  have hk : k.1 = 0 ∨ k.1 = 1 := by have := k.2; omega
  rcases hk with h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Fin.ext h)

/-- Shared 2D irreducibility criterion over `ℂ`: any representation on `Fin 2 → ℂ` containing a
diagonal reflection/rotation `diag(c, -c)` (`c ≠ 0`) and the quarter-turn `(v₀, v₁) ↦ (-v₁, v₀)`
is irreducible. -/
lemma twoDim_isIrreducibleRep_of_diag_and_swap {G : Type*} [Group G]
    (ρ : Representation ℂ G (Fin 2 → ℂ))
    (g_diag g_swap : G) (c : ℂ) (hc : c ≠ 0)
    (hdiag : ∀ v : Fin 2 → ℂ, ρ g_diag v 0 = c * v 0 ∧ ρ g_diag v 1 = -c * v 1)
    (hswap : ∀ v : Fin 2 → ℂ, ρ g_swap v 0 = -v 1 ∧ ρ g_swap v 1 = v 0) :
    IsIrreducibleRep ρ := by
  refine ⟨by rw [Module.finrank_fin_fun]; omega, fun W hWinv ↦ ?_⟩
  by_cases hW : W = ⊥
  · exact Or.inl hW
  · right
    obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
    let e₀ : Fin 2 → ℂ := fun k ↦ if k = 0 then 1 else 0
    let e₁ : Fin 2 → ℂ := fun k ↦ if k = 0 then 0 else 1
    have he₀_of_nz : ∀ w ∈ W, w 0 ≠ 0 → e₀ ∈ W ∧ e₁ ∈ W := by
      intro w hw hw0
      have hproj_mem : c • w + ρ g_diag w ∈ W :=
        W.add_mem (W.smul_mem c hw) (hWinv g_diag w hw)
      have hproj_eq : c • w + ρ g_diag w = ((2 * c) * w 0) • e₀ := by
        ext k
        fin_cases k
        · change c * w 0 + ρ g_diag w 0 = (2 * c * w 0) * e₀ 0
          rw [(hdiag w).1]
          simp only [e₀, ↓reduceIte]
          ring
        · change c * w 1 + ρ g_diag w 1 = (2 * c * w 0) * e₀ 1
          rw [(hdiag w).2]
          have h10 : (1 : Fin 2) ≠ 0 := by omega
          simp only [e₀, h10, ↓reduceIte]
          ring
      rw [hproj_eq] at hproj_mem
      have h2c : (2 : ℂ) * c * w 0 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) hc) hw0
      have he₀W : e₀ ∈ W := by
        have hsm := W.smul_mem ((2 * c * w 0)⁻¹) hproj_mem
        rwa [smul_smul, inv_mul_cancel₀ h2c, one_smul] at hsm
      have hswap_e₀ : ρ g_swap e₀ = e₁ := by
        ext k
        rcases fin2_cases k with rfl | rfl
        · rw [(hswap e₀).1]
          have h10 : (1 : Fin 2) ≠ 0 := by omega
          simp [e₀, e₁, h10]
        · rw [(hswap e₀).2]
          have h10 : (1 : Fin 2) ≠ 0 := by omega
          simp [e₀, e₁, h10]
      have he₁W : e₁ ∈ W := hswap_e₀ ▸ hWinv g_swap e₀ he₀W
      exact ⟨he₀W, he₁W⟩
    have hbasis : e₀ ∈ W ∧ e₁ ∈ W := by
      by_cases hv00 : v 0 ≠ 0
      · exact he₀_of_nz v hvW hv00
      · push Not at hv00
        have hv1 : v 1 ≠ 0 := by
          intro hv10
          apply hv0
          ext k
          fin_cases k
          · exact hv00
          · exact hv10
        have hsw_mem : ρ g_swap v ∈ W := hWinv g_swap v hvW
        have hsw0 : ρ g_swap v 0 ≠ 0 := by
          rw [(hswap v).1]
          exact neg_ne_zero.mpr hv1
        exact he₀_of_nz (ρ g_swap v) hsw_mem hsw0
    ext u
    simp only [Submodule.mem_top, iff_true]
    have hu_eq : u = u 0 • e₀ + u 1 • e₁ := by
      ext k
      fin_cases k
      · simp [e₀, e₁]
      · have h10 : (1 : Fin 2) ≠ 0 := by omega
        simp [e₀, e₁, h10]
    rw [hu_eq]
    exact W.add_mem (W.smul_mem (u 0) hbasis.1) (W.smul_mem (u 1) hbasis.2)

/-- Representation space family `Fin 4 ⊕ Unit → Type` for order-8 groups with Klein-four quotient
(four 1D complex spaces `ℂ` and one 2D space `Fin 2 → ℂ`). -/
abbrev order8Space : Fin 4 ⊕ Unit → Type
  | Sum.inl _ => ℂ
  | Sum.inr _ => Fin 2 → ℂ

/-- `AddCommGroup` structure on `order8Space j`. -/
@[instance_reducible]
def order8AddCommGroup : ∀ j, AddCommGroup (order8Space j)
  | Sum.inl _ => (inferInstance : AddCommGroup ℂ)
  | Sum.inr _ => (inferInstance : AddCommGroup (Fin 2 → ℂ))

attribute [local instance] order8AddCommGroup

/-- `Module ℂ` structure on `order8Space j`. -/
@[instance_reducible]
def order8Module : ∀ j, Module ℂ (order8Space j)
  | Sum.inl _ => (inferInstance : Module ℂ ℂ)
  | Sum.inr _ => (inferInstance : Module ℂ (Fin 2 → ℂ))

attribute [local instance] order8Module

/-- `FiniteDimensional ℂ` structure on `order8Space j`. -/
theorem order8FiniteDim : ∀ j, FiniteDimensional ℂ (order8Space j)
  | Sum.inl _ => (inferInstance : FiniteDimensional ℂ ℂ)
  | Sum.inr _ => (inferInstance : FiniteDimensional ℂ (Fin 2 → ℂ))

attribute [local instance] order8FiniteDim

/-- Shared Wedderburn–Plancherel catalog constructor for any order-8 group `G` with central
involution `z ≠ 1`, Klein-four quotient `π : G → Bool × Bool`, and one 2D irreducible complex
representation `ρ₂` acting nontrivially at `z`. -/
def mkOrder8PlancherelCatalog {G : Type*} [Group G] [Fintype G]
    (hcardG : Fintype.card G = 8)
    (z : G) (hz_ne1 : z ≠ 1)
    (π : G → Bool × Bool)
    (h1 : π 1 = (false, false))
    (hπ_z : π z = (false, false))
    (hmul : ∀ g₁ g₂ : G, π (g₁ * g₂) = (xor (π g₁).1 (π g₂).1, xor (π g₁).2 (π g₂).2))
    (lift : Bool × Bool → G)
    (hlift_π : ∀ p, π (lift p) = p)
    (hfib : ∀ g : G, g = lift (π g) ∨ g = lift (π g) * z)
    (hbot_of_not_z : ∀ (N : Subgroup G), N.Normal → z ∉ N → N = ⊥)
    (ρ₂ : Representation ℂ G (Fin 2 → ℂ))
    (hρ₂_irred : IsIrreducibleRep ρ₂)
    (hρ₂_z : ρ₂ z ≠ LinearMap.id) :
    PlancherelCatalog G ℂ where
  ι := Fin 4 ⊕ Unit
  fintypeIdx := inferInstance
  Space := order8Space
  addCommGroup := order8AddCommGroup
  module := order8Module
  finiteDim := order8FiniteDim
  rep
    | Sum.inl a => kleinOneDimRep π h1 hmul a
    | Sum.inr () => ρ₂
  irred
    | Sum.inl a => oneDim_isIrreducibleRep (kleinOneDimRep π h1 hmul a)
    | Sum.inr () => hρ₂_irred
  quotient_sq_sum := by
    intro N hN
    classical
    rw [Finset.sum_filter]
    rw [Fintype.sum_sum_type, Fin.sum_univ_four, Fintype.sum_unique]
    have hdim1 : Module.finrank ℂ ℂ = 1 := Module.finrank_self ℂ
    have hdim2 : Module.finrank ℂ (Fin 2 → ℂ) = 2 := Module.finrank_fin_fun ℂ
    dsimp only [order8Space, order8AddCommGroup, order8Module]
    rw [hdim1, hdim2]
    norm_num only [one_pow]
    by_cases hz : z ∈ N
    · have hnot_ρ₂ : ¬ TrivialOn ρ₂ N := fun ht ↦ hρ₂_z (ht z hz)
      simp only [hnot_ρ₂, ↓reduceIte, add_zero]
      have hmem_iff : ∀ g : G, g ∈ N ↔ lift (π g) ∈ N := by
        intro g
        rcases hfib g with h | h
        · exact ⟨fun hg ↦ h ▸ hg, fun hl ↦ h.symm ▸ hl⟩
        · constructor
          · intro hg
            have hgz : (lift (π g) * z) * z⁻¹ ∈ N := N.mul_mem (h ▸ hg) (N.inv_mem hz)
            simpa using hgz
          · intro hl
            rw [h]
            exact N.mul_mem hl hz
      have htriv_char : ∀ a : Fin 4,
          TrivialOn (kleinOneDimRep π h1 hmul a) N ↔
            ∀ p : Bool × Bool, lift p ∈ N → kleinCharSign a p = 1 := by
        intro a
        constructor
        · intro ht p hp
          have hlin := LinearMap.congr_fun (ht (lift p) hp) (1 : ℂ)
          simpa [kleinOneDimRep, hlift_π p] using hlin
        · intro hall g hg
          have hc : kleinCharSign a (π g) = 1 := hall (π g) ((hmem_iff g).mp hg)
          ext
          simp [kleinOneDimRep, hc]
      simp_rw [htriv_char]
      obtain ⟨B1, hB1_iff⟩ : ∃ B1 : Bool, lift (true, false) ∈ N ↔ B1 = true :=
        ⟨if lift (true, false) ∈ N then true else false, by split_ifs with h <;> simp [h]⟩
      obtain ⟨B2, hB2_iff⟩ : ∃ B2 : Bool, lift (false, true) ∈ N ↔ B2 = true :=
        ⟨if lift (false, true) ∈ N then true else false, by split_ifs with h <;> simp [h]⟩
      obtain ⟨B3, hB3_iff⟩ : ∃ B3 : Bool, lift (true, true) ∈ N ↔ B3 = true :=
        ⟨if lift (true, true) ∈ N then true else false, by split_ifs with h <;> simp [h]⟩
      have hB0 : lift (false, false) ∈ N := by
        have h0 := (hmem_iff 1).mp N.one_mem
        rwa [h1] at h0
      have hxor_closed : ∀ p q : Bool × Bool,
          lift p ∈ N → lift q ∈ N → lift (xor p.1 q.1, xor p.2 q.2) ∈ N := by
        intro p q hp hq
        have hprod : lift p * lift q ∈ N := N.mul_mem hp hq
        have hπ_prod : π (lift p * lift q) = (xor p.1 q.1, xor p.2 q.2) := by
          rw [hmul, hlift_π, hlift_π]
        have h := (hmem_iff (lift p * lift q)).mp hprod
        rwa [hπ_prod] at h
      have h12_3 : B1 = true → B2 = true → B3 = true := fun h1t h2t ↦
        hB3_iff.mp (hxor_closed (true, false) (false, true) (hB1_iff.mpr h1t) (hB2_iff.mpr h2t))
      have h13_2 : B1 = true → B3 = true → B2 = true := fun h1t h3t ↦
        hB2_iff.mp (hxor_closed (true, false) (true, true) (hB1_iff.mpr h1t) (hB3_iff.mpr h3t))
      have h23_1 : B2 = true → B3 = true → B1 = true := fun h2t h3t ↦
        hB1_iff.mp (hxor_closed (false, true) (true, true) (hB2_iff.mpr h2t) (hB3_iff.mpr h3t))
      have hneq_mul_z : ∀ p : Bool × Bool, lift p * z ≠ lift p := by
        intro p heq
        apply hz_ne1
        exact mul_left_cancel (heq.trans (mul_one (lift p)).symm)
      have hπ_mul_z : ∀ p : Bool × Bool, π (lift p * z) = p := by
        intro p
        rw [hmul, hlift_π, hπ_z]
        rcases p with ⟨b1, b2⟩
        cases b1 <;> cases b2 <;> rfl
      have hcardN : Fintype.card ↥N =
          ((if B3 then 1 else 0) + (if B1 then 1 else 0) +
            ((if B2 then 1 else 0) + 1)) * 2 := by
        let eN : ({p : Bool × Bool // lift p ∈ N} × Bool) ≃ ↥N :=
          { toFun := fun pb ↦
              ⟨match pb.2 with
                | false => lift pb.1.1
                | true => lift pb.1.1 * z, by
                rcases pb with ⟨⟨p, hp⟩, b⟩
                cases b
                · exact hp
                · exact N.mul_mem hp hz⟩
            invFun := fun g ↦
              (⟨π g.1, (hmem_iff g.1).mp g.2⟩,
                if g.1 = lift (π g.1) then false else true)
            left_inv := by
              rintro ⟨⟨p, hp⟩, b⟩
              cases b
              · apply Prod.ext
                · exact Subtype.ext (hlift_π p)
                · dsimp only []
                  split_ifs with h
                  · rfl
                  · exact False.elim (h (by rw [hlift_π p]))
              · apply Prod.ext
                · exact Subtype.ext (hπ_mul_z p)
                · dsimp only []
                  split_ifs with h
                  · rw [hπ_mul_z p] at h
                    exact False.elim (hneq_mul_z p h)
                  · rfl
            right_inv := by
              rintro ⟨g, hg⟩
              ext
              dsimp only []
              split_ifs with hgl
              · exact hgl.symm
              · rcases hfib g with h1f | h2f
                · exact False.elim (hgl h1f)
                · exact h2f.symm }
        rw [← Fintype.card_congr eN, Fintype.card_prod, Fintype.card_bool, Fintype.card_subtype,
          Finset.card_filter, Fintype.sum_prod_type]
        simp_rw [Fintype.sum_bool]
        simp only [hB0, hB1_iff, hB2_iff, hB3_iff, ↓reduceIte]
      have hmul_idx : N.index *
          (((if B3 then 1 else 0) + (if B1 then 1 else 0) +
            ((if B2 then 1 else 0) + 1)) * 2) = 8 := by
        rw [← hcardN]
        simpa [Nat.card_eq_fintype_card, hcardG] using Subgroup.index_mul_card N
      have hall_iff : ∀ a : Fin 4,
          (∀ p : Bool × Bool, lift p ∈ N → kleinCharSign a p = 1) ↔
            (B1 = true → kleinCharSign a (true, false) = 1) ∧
            (B2 = true → kleinCharSign a (false, true) = 1) ∧
            (B3 = true → kleinCharSign a (true, true) = 1) := by
        intro a
        have h00 : kleinCharSign a (false, false) = 1 := by
          have ha : a.1 = 0 ∨ a.1 = 1 ∨ a.1 = 2 ∨ a.1 = 3 := by have := a.2; omega
          rcases ha with h | h | h | h <;> simp [kleinCharSign, h]
        constructor
        · intro hall
          exact ⟨fun h1t ↦ hall (true, false) (hB1_iff.mpr h1t),
            fun h2t ↦ hall (false, true) (hB2_iff.mpr h2t),
            fun h3t ↦ hall (true, true) (hB3_iff.mpr h3t)⟩
        · rintro ⟨hc1, hc2, hc3⟩ ⟨b1, b2⟩ hp
          cases b1 <;> cases b2
          · exact h00
          · exact hc2 (hB2_iff.mp hp)
          · exact hc1 (hB1_iff.mp hp)
          · exact hc3 (hB3_iff.mp hp)
      simp_rw [hall_iff]
      have hm1 : (-1 : ℂ) ≠ 1 := by norm_num
      cases B1 <;> cases B2 <;> cases B3
      · simp [kleinCharSign] at hmul_idx ⊢; omega
      · simp [kleinCharSign, hm1] at hmul_idx ⊢; omega
      · simp [kleinCharSign, hm1] at hmul_idx ⊢; omega
      · exact False.elim (Bool.false_ne_true (h23_1 rfl rfl))
      · simp [kleinCharSign, hm1] at hmul_idx ⊢; omega
      · exact False.elim (Bool.false_ne_true (h13_2 rfl rfl))
      · exact False.elim (Bool.false_ne_true (h12_3 rfl rfl))
      · simp [kleinCharSign, hm1] at hmul_idx ⊢
        rw [hmul_idx, Subgroup.index_top]
    · have hbot : N = ⊥ := hbot_of_not_z N hN hz
      subst hbot
      have htriv1 : ∀ a : Fin 4, TrivialOn (kleinOneDimRep π h1 hmul a) ⊥ := by
        intro a g hg
        rw [Subgroup.mem_bot.mp hg, map_one]
        rfl
      have htriv2 : TrivialOn ρ₂ ⊥ := by
        intro g hg
        rw [Subgroup.mem_bot.mp hg, map_one]
        rfl
      simp only [htriv1, htriv2, ↓reduceIte]
      have hidx : (⊥ : Subgroup G).index = 8 := by
        rw [Subgroup.index_bot, Nat.card_eq_fintype_card, hcardG]
      omega

/-! ### Order-4 Monoid Power Algebra & Faithful 2D Representations of `D_4` and `Q_8` -/

lemma pow_eq_pow_mod4 {E : Type*} [Monoid E] {A : E} (hA4 : A ^ 4 = 1) (n : ℕ) :
    A ^ n = A ^ (n % 4) := by
  conv_lhs => rw [← Nat.div_add_mod n 4]
  rw [pow_add, pow_mul, hA4, one_pow, one_mul]

lemma pow_zmod4_add {E : Type*} [Monoid E] {A : E} (hA4 : A ^ 4 = 1) (i j : ZMod 4) :
    A ^ (i + j).val = A ^ i.val * A ^ j.val := by
  rw [ZMod.val_add, ← pow_eq_pow_mod4 hA4 (i.val + j.val), pow_add]

lemma mul_pow_zmod4_neg {E : Type*} [Monoid E] {A B : E}
    (hA4 : A ^ 4 = 1) (hBA : B * A = A ^ 3 * B) (i : ZMod 4) :
    B * A ^ i.val = A ^ (-i).val * B := by
  have hpow : ∀ n : ℕ, B * A ^ n = A ^ (3 * n) * B := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      calc B * A ^ (m + 1) = (B * A ^ m) * A := by rw [pow_succ, ← mul_assoc]
        _ = (A ^ (3 * m) * B) * A := by rw [ih]
        _ = A ^ (3 * m) * (B * A) := by rw [mul_assoc]
        _ = A ^ (3 * m) * (A ^ 3 * B) := by rw [hBA]
        _ = (A ^ (3 * m) * A ^ 3) * B := by rw [← mul_assoc]
        _ = A ^ (3 * (m + 1)) * B := by rw [← pow_add]; congr 2
  have hmod : (3 * i.val) % 4 = (-i).val := by
    rcases zmod4_cases i with rfl | rfl | rfl | rfl <;> rfl
  rw [hpow i.val, pow_eq_pow_mod4 hA4 (3 * i.val), hmod]

/-- Quarter-turn linear map `(v₀, v₁) ↦ (-v₁, v₀)` on `Fin 2 → ℂ`. -/
def planarQuarterTurn : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) where
  toFun v k := if k = 0 then -v 1 else v 0
  map_add' u v := by
    ext k
    rcases fin2_cases k with rfl | rfl
    · simp only [Pi.add_apply, ↓reduceIte]; ring
    · have h10 : (1 : Fin 2) ≠ 0 := by omega
      simp only [Pi.add_apply, h10, ↓reduceIte]
  map_smul' c v := by
    ext k
    rcases fin2_cases k with rfl | rfl
    · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ↓reduceIte]; ring
    · have h10 : (1 : Fin 2) ≠ 0 := by omega
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, h10, ↓reduceIte]

/-- Reflection linear map `(v₀, v₁) ↦ (v₀, -v₁)` on `Fin 2 → ℂ`. -/
def planarRefl : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) where
  toFun v k := if k = 0 then v 0 else -v 1
  map_add' u v := by
    ext k
    rcases fin2_cases k with rfl | rfl
    · simp only [Pi.add_apply, ↓reduceIte]
    · have h10 : (1 : Fin 2) ≠ 0 := by omega
      simp only [Pi.add_apply, h10, ↓reduceIte]; ring
  map_smul' c v := by
    ext k
    rcases fin2_cases k with rfl | rfl
    · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ↓reduceIte]
    · have h10 : (1 : Fin 2) ≠ 0 := by omega
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, h10, ↓reduceIte]; ring

lemma planarQuarterTurn_sq : planarQuarterTurn ^ 2 = -1 := by
  apply LinearMap.ext
  intro v
  funext k
  have h10 : (1 : Fin 2) ≠ 0 := by omega
  rcases fin2_cases k with rfl | rfl
  · change planarQuarterTurn (planarQuarterTurn v) 0 = -v 0
    simp [planarQuarterTurn, h10]
  · change planarQuarterTurn (planarQuarterTurn v) 1 = -v 1
    simp [planarQuarterTurn, h10]

lemma planarQuarterTurn_pow4 : planarQuarterTurn ^ 4 = 1 := by
  calc planarQuarterTurn ^ 4 = planarQuarterTurn ^ 2 * planarQuarterTurn ^ 2 := by
        rw [← pow_add]
    _ = (-1) * (-1) := by rw [planarQuarterTurn_sq]
    _ = 1 := by apply LinearMap.ext; intro v; exact neg_neg v

lemma planarRefl_mul_self : planarRefl * planarRefl = 1 := by
  apply LinearMap.ext
  intro v
  funext k
  have h10 : (1 : Fin 2) ≠ 0 := by omega
  rcases fin2_cases k with rfl | rfl
  · change planarRefl (planarRefl v) 0 = v 0
    simp [planarRefl]
  · change planarRefl (planarRefl v) 1 = v 1
    simp [planarRefl, h10]

lemma planarRefl_mul_quarterTurn :
    planarRefl * planarQuarterTurn = planarQuarterTurn ^ 3 * planarRefl := by
  have h3 : planarQuarterTurn ^ 3 = -planarQuarterTurn := by
    calc planarQuarterTurn ^ 3 = planarQuarterTurn ^ 2 * planarQuarterTurn := by
          rw [pow_succ, pow_two]
      _ = (-1) * planarQuarterTurn := by rw [planarQuarterTurn_sq]
      _ = -planarQuarterTurn := by apply LinearMap.ext; intro v; rfl
  rw [h3]
  apply LinearMap.ext
  intro v
  funext k
  have h10 : (1 : Fin 2) ≠ 0 := by omega
  rcases fin2_cases k with rfl | rfl
  · change planarRefl (planarQuarterTurn v) 0 = -(planarQuarterTurn (planarRefl v) 0)
    simp [planarRefl, planarQuarterTurn, h10]
  · change planarRefl (planarQuarterTurn v) 1 = -(planarQuarterTurn (planarRefl v) 1)
    simp [planarRefl, planarQuarterTurn, h10]

/-- Rotation powers `R^i` (`i : ZMod 4`) on `Fin 2 → ℂ`. -/
def d4RotPow (i : ZMod 4) : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) :=
  planarQuarterTurn ^ i.val

lemma d4RotPow_add (i j : ZMod 4) : d4RotPow (i + j) = d4RotPow i * d4RotPow j :=
  pow_zmod4_add planarQuarterTurn_pow4 i j

lemma planarRefl_mul_d4RotPow (i : ZMod 4) :
    planarRefl * d4RotPow i = d4RotPow (-i) * planarRefl :=
  mul_pow_zmod4_neg planarQuarterTurn_pow4 planarRefl_mul_quarterTurn i

/-- The faithful 2-dimensional complex irreducible representation of `DihedralGroup 4`. -/
def d4TwoDimRep : Representation ℂ (DihedralGroup 4) (Fin 2 → ℂ) where
  toFun
    | DihedralGroup.r i => d4RotPow i
    | DihedralGroup.sr i => planarRefl * d4RotPow i
  map_one' := rfl
  map_mul' := by
    rintro (i | i) (j | j)
    · exact d4RotPow_add i j
    · change planarRefl * d4RotPow (j - i) = d4RotPow i * (planarRefl * d4RotPow j)
      have hsub : j - i = -i + j := by ring
      rw [hsub, d4RotPow_add, ← mul_assoc, planarRefl_mul_d4RotPow (-i), neg_neg, mul_assoc]
    · change planarRefl * d4RotPow (i + j) = (planarRefl * d4RotPow i) * d4RotPow j
      rw [d4RotPow_add, mul_assoc]
    · change d4RotPow (j - i) = (planarRefl * d4RotPow i) * (planarRefl * d4RotPow j)
      calc d4RotPow (j - i)
          = 1 * d4RotPow (-i + j) := by rw [one_mul]; congr 1; ring
        _ = (planarRefl * planarRefl) * (d4RotPow (-i) * d4RotPow j) := by
            rw [planarRefl_mul_self, d4RotPow_add]
        _ = planarRefl * (planarRefl * d4RotPow (-i)) * d4RotPow j := by
            simp only [mul_assoc]
        _ = planarRefl * (d4RotPow i * planarRefl) * d4RotPow j := by
            rw [planarRefl_mul_d4RotPow (-i), neg_neg]
        _ = (planarRefl * d4RotPow i) * (planarRefl * d4RotPow j) := by
            simp only [mul_assoc]

theorem d4TwoDimRep_irred : IsIrreducibleRep d4TwoDimRep := by
  refine twoDim_isIrreducibleRep_of_diag_and_swap d4TwoDimRep
    (DihedralGroup.sr 0) (DihedralGroup.r 1) 1 one_ne_zero ?_ ?_
  · intro v
    have hsr0 : d4TwoDimRep (DihedralGroup.sr 0) = planarRefl := by
      change planarRefl * planarQuarterTurn ^ (0 : ℕ) = planarRefl
      simp
    rw [hsr0]
    have h10 : (1 : Fin 2) ≠ 0 := by omega
    simp [planarRefl, h10]
  · intro v
    have hr1 : d4TwoDimRep (DihedralGroup.r 1) = planarQuarterTurn := by
      change planarQuarterTurn ^ (1 : ℕ) = planarQuarterTurn
      exact pow_one _
    rw [hr1]
    have h10 : (1 : Fin 2) ≠ 0 := by omega
    simp [planarQuarterTurn, h10]

lemma d4Normal_bot_of_r2_not_mem (N : Subgroup (DihedralGroup 4))
    (hN : N.Normal) (hz : DihedralGroup.r 2 ∉ N) : N = ⊥ := by
  ext g
  simp only [Subgroup.mem_bot]
  refine ⟨fun hg ↦ ?_, fun h ↦ h ▸ N.one_mem⟩
  cases g with
  | r i =>
    rcases zmod4_cases i with rfl | rfl | rfl | rfl
    · rfl
    · exfalso; exact hz (N.mul_mem hg hg)
    · exfalso; exact hz hg
    · exfalso; exact hz (N.mul_mem hg hg)
  | sr i =>
    exfalso
    have hconj : DihedralGroup.r 1 * DihedralGroup.sr i * (DihedralGroup.r 1)⁻¹ ∈ N :=
      hN.conj_mem _ hg (DihedralGroup.r 1)
    have hcomm : (DihedralGroup.r 1 * DihedralGroup.sr i * (DihedralGroup.r 1)⁻¹) *
        DihedralGroup.sr i ∈ N := N.mul_mem hconj hg
    have heq : (DihedralGroup.r 1 * DihedralGroup.sr i * (DihedralGroup.r 1)⁻¹) *
        DihedralGroup.sr i = DihedralGroup.r 2 := by
      rcases zmod4_cases i with rfl | rfl | rfl | rfl <;> rfl
    exact hz (heq ▸ hcomm)

/-- Klein-four projection `DihedralGroup 4 → Bool × Bool`. -/
def d4Pi : DihedralGroup 4 → Bool × Bool
  | DihedralGroup.r i => (oddZMod4 i, false)
  | DihedralGroup.sr i => (oddZMod4 i, true)

/-- Section `Bool × Bool → DihedralGroup 4` of `d4Pi`. -/
def d4Lift : Bool × Bool → DihedralGroup 4
  | (false, false) => DihedralGroup.r 0
  | (true, false) => DihedralGroup.r 1
  | (false, true) => DihedralGroup.sr 0
  | (true, true) => DihedralGroup.sr 1

/-- Constructive `PlancherelCatalog (DihedralGroup 4) ℂ` consisting of the four 1D Klein characters
and `d4TwoDimRep` (`4 · 1² + 2² = 8`). -/
def d4PlancherelCatalog : PlancherelCatalog (DihedralGroup 4) ℂ :=
  mkOrder8PlancherelCatalog
    (by simpa using DihedralGroup.card (n := 4))
    (DihedralGroup.r 2)
    (fun h ↦ by
      have hv := congrArg ZMod.val (DihedralGroup.r.inj h)
      change 2 = 0 at hv
      omega)
    d4Pi rfl rfl
    (by
      rintro (i | i) (j | j)
      · simp [d4Pi, oddZMod4_add]
      · simp [d4Pi, oddZMod4_sub]
      · simp [d4Pi, oddZMod4_add]
      · simp [d4Pi, oddZMod4_sub])
    d4Lift
    (by rintro ⟨b1, b2⟩; cases b1 <;> cases b2 <;> rfl)
    (by
      rintro (i | i) <;>
        (rcases zmod4_cases i with rfl | rfl | rfl | rfl
         · exact Or.inl rfl
         · exact Or.inl rfl
         · exact Or.inr rfl
         · exact Or.inr rfl))
    d4Normal_bot_of_r2_not_mem
    d4TwoDimRep
    d4TwoDimRep_irred
    (fun h ↦ by
      have hr2 : d4TwoDimRep (DihedralGroup.r 2) = -1 := planarQuarterTurn_sq
      rw [hr2] at h
      let e₀ : Fin 2 → ℂ := fun k ↦ if k = 0 then 1 else 0
      have h0 := congrFun (LinearMap.congr_fun h e₀) 0
      change (-1 : ℂ) = 1 at h0
      norm_num at h0)

/-! ### `QuaternionGroup 2`: Faithful 2D Representation and `PlancherelCatalog` -/

/-- Pauli diagonal generator `(v₀, v₁) ↦ (i v₀, -i v₁)` of order `4` on `Fin 2 → ℂ`. -/
def pauliDiagI : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) where
  toFun v k := if k = 0 then Complex.I * v 0 else -Complex.I * v 1
  map_add' u v := by
    ext k
    rcases fin2_cases k with rfl | rfl
    · simp only [Pi.add_apply, ↓reduceIte]; ring
    · have h10 : (1 : Fin 2) ≠ 0 := by omega
      simp only [Pi.add_apply, h10, ↓reduceIte]; ring
  map_smul' c v := by
    ext k
    rcases fin2_cases k with rfl | rfl
    · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ↓reduceIte]; ring
    · have h10 : (1 : Fin 2) ≠ 0 := by omega
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, h10, ↓reduceIte]; ring

lemma pauliDiagI_sq : pauliDiagI ^ 2 = -1 := by
  apply LinearMap.ext
  intro v
  funext k
  have h10 : (1 : Fin 2) ≠ 0 := by omega
  rcases fin2_cases k with rfl | rfl
  · change pauliDiagI (pauliDiagI v) 0 = -v 0
    simp only [pauliDiagI, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte]
    ring_nf; simp only [Complex.I_sq]; ring
  · change pauliDiagI (pauliDiagI v) 1 = -v 1
    simp only [pauliDiagI, LinearMap.coe_mk, AddHom.coe_mk, h10, ↓reduceIte]
    ring_nf; simp only [Complex.I_sq]; ring

lemma pauliDiagI_pow4 : pauliDiagI ^ 4 = 1 := by
  calc pauliDiagI ^ 4 = pauliDiagI ^ 2 * pauliDiagI ^ 2 := by rw [← pow_add]
    _ = (-1) * (-1) := by rw [pauliDiagI_sq]
    _ = 1 := by apply LinearMap.ext; intro v; exact neg_neg v

lemma quarterTurn_mul_pauliDiagI :
    planarQuarterTurn * pauliDiagI = pauliDiagI ^ 3 * planarQuarterTurn := by
  have h3 : pauliDiagI ^ 3 = -pauliDiagI := by
    calc pauliDiagI ^ 3 = pauliDiagI ^ 2 * pauliDiagI := by rw [pow_succ, pow_two]
      _ = (-1) * pauliDiagI := by rw [pauliDiagI_sq]
      _ = -pauliDiagI := by apply LinearMap.ext; intro v; rfl
  rw [h3]
  apply LinearMap.ext
  intro v
  funext k
  have h10 : (1 : Fin 2) ≠ 0 := by omega
  rcases fin2_cases k with rfl | rfl
  · change planarQuarterTurn (pauliDiagI v) 0 = -(pauliDiagI (planarQuarterTurn v) 0)
    simp only [planarQuarterTurn, pauliDiagI, LinearMap.coe_mk, AddHom.coe_mk, h10, ↓reduceIte]
    ring
  · change planarQuarterTurn (pauliDiagI v) 1 = -(pauliDiagI (planarQuarterTurn v) 1)
    simp only [planarQuarterTurn, pauliDiagI, LinearMap.coe_mk, AddHom.coe_mk, h10, ↓reduceIte]
    ring

/-- Cyclic powers `A^i` (`i : ZMod 4`) of `pauliDiagI` on `Fin 2 → ℂ`. -/
def q8RotPow (i : ZMod 4) : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) :=
  pauliDiagI ^ i.val

lemma q8RotPow_add (i j : ZMod 4) : q8RotPow (i + j) = q8RotPow i * q8RotPow j :=
  pow_zmod4_add pauliDiagI_pow4 i j

lemma quarterTurn_mul_q8RotPow (i : ZMod 4) :
    planarQuarterTurn * q8RotPow i = q8RotPow (-i) * planarQuarterTurn :=
  mul_pow_zmod4_neg pauliDiagI_pow4 quarterTurn_mul_pauliDiagI i

lemma planarQuarterTurn_mul_self : planarQuarterTurn * planarQuarterTurn = q8RotPow 2 := by
  calc planarQuarterTurn * planarQuarterTurn = planarQuarterTurn ^ 2 := (pow_two _).symm
    _ = -1 := planarQuarterTurn_sq
    _ = pauliDiagI ^ 2 := pauliDiagI_sq.symm
    _ = q8RotPow 2 := rfl

/-- The faithful 2-dimensional complex irreducible Pauli/SU(2) representation of
`QuaternionGroup 2`. -/
def q8TwoDimRep : Representation ℂ (QuaternionGroup 2) (Fin 2 → ℂ) where
  toFun
    | QuaternionGroup.a i => q8RotPow i
    | QuaternionGroup.xa i => planarQuarterTurn * q8RotPow i
  map_one' := rfl
  map_mul' := by
    rintro (i | i) (j | j)
    · exact q8RotPow_add i j
    · change planarQuarterTurn * q8RotPow (j - i) =
        q8RotPow i * (planarQuarterTurn * q8RotPow j)
      have hsub : j - i = -i + j := by ring
      rw [hsub, q8RotPow_add, ← mul_assoc, quarterTurn_mul_q8RotPow (-i), neg_neg, mul_assoc]
    · change planarQuarterTurn * q8RotPow (i + j) =
        (planarQuarterTurn * q8RotPow i) * q8RotPow j
      rw [q8RotPow_add, mul_assoc]
    · change q8RotPow (2 + j - i) =
        (planarQuarterTurn * q8RotPow i) * (planarQuarterTurn * q8RotPow j)
      calc q8RotPow (2 + j - i)
          = q8RotPow 2 * q8RotPow (-i + j) := by
            rw [← q8RotPow_add]; congr 1; ring
        _ = (planarQuarterTurn * planarQuarterTurn) * (q8RotPow (-i) * q8RotPow j) := by
            rw [planarQuarterTurn_mul_self, q8RotPow_add]
        _ = planarQuarterTurn * (planarQuarterTurn * q8RotPow (-i)) * q8RotPow j := by
            simp only [mul_assoc]
        _ = planarQuarterTurn * (q8RotPow i * planarQuarterTurn) * q8RotPow j := by
            rw [quarterTurn_mul_q8RotPow (-i), neg_neg]
        _ = (planarQuarterTurn * q8RotPow i) * (planarQuarterTurn * q8RotPow j) := by
            simp only [mul_assoc]

theorem q8TwoDimRep_irred : IsIrreducibleRep q8TwoDimRep := by
  refine twoDim_isIrreducibleRep_of_diag_and_swap q8TwoDimRep
    (QuaternionGroup.a 1) (QuaternionGroup.xa 0) Complex.I Complex.I_ne_zero ?_ ?_
  · intro v
    have ha1 : q8TwoDimRep (QuaternionGroup.a 1) = pauliDiagI := by
      change pauliDiagI ^ (1 : ℕ) = pauliDiagI
      exact pow_one _
    rw [ha1]
    have h10 : (1 : Fin 2) ≠ 0 := by omega
    simp [pauliDiagI, h10]
  · intro v
    have hxa0 : q8TwoDimRep (QuaternionGroup.xa 0) = planarQuarterTurn := by
      change planarQuarterTurn * pauliDiagI ^ (0 : ℕ) = planarQuarterTurn
      simp
    rw [hxa0]
    have h10 : (1 : Fin 2) ≠ 0 := by omega
    simp [planarQuarterTurn, h10]

lemma q8Normal_bot_of_a2_not_mem (N : Subgroup (QuaternionGroup 2))
    (_ : N.Normal) (hz : QuaternionGroup.a 2 ∉ N) : N = ⊥ := by
  ext g
  simp only [Subgroup.mem_bot]
  refine ⟨fun hg ↦ ?_, fun h ↦ h ▸ N.one_mem⟩
  cases g with
  | a i =>
    rcases zmod4_cases i with rfl | rfl | rfl | rfl
    · rfl
    · exfalso; exact hz (N.mul_mem hg hg)
    · exfalso; exact hz hg
    · exfalso; exact hz (N.mul_mem hg hg)
  | xa i =>
    exfalso
    have hsq : QuaternionGroup.xa i * QuaternionGroup.xa i = QuaternionGroup.a 2 := by
      rcases zmod4_cases i with rfl | rfl | rfl | rfl <;> rfl
    exact hz (hsq ▸ N.mul_mem hg hg)

/-- Klein-four projection `QuaternionGroup 2 → Bool × Bool`. -/
def q8Pi : QuaternionGroup 2 → Bool × Bool
  | QuaternionGroup.a i => (oddZMod4 i, false)
  | QuaternionGroup.xa i => (oddZMod4 i, true)

/-- Section `Bool × Bool → QuaternionGroup 2` of `q8Pi`. -/
def q8Lift : Bool × Bool → QuaternionGroup 2
  | (false, false) => QuaternionGroup.a 0
  | (true, false) => QuaternionGroup.a 1
  | (false, true) => QuaternionGroup.xa 0
  | (true, true) => QuaternionGroup.xa 1

/-- Constructive `PlancherelCatalog (QuaternionGroup 2) ℂ` consisting of the four 1D Klein
characters and `q8TwoDimRep` (`4 · 1² + 2² = 8`). -/
def q8PlancherelCatalog : PlancherelCatalog (QuaternionGroup 2) ℂ :=
  mkOrder8PlancherelCatalog
    (by simpa using QuaternionGroup.card (n := 2))
    (QuaternionGroup.a 2)
    (fun h ↦ by
      have hv := congrArg ZMod.val (QuaternionGroup.a.inj h)
      change 2 = 0 at hv
      omega)
    q8Pi rfl rfl
    (by
      rintro (i | i) (j | j)
      · simp [q8Pi, oddZMod4_add]
      · simp [q8Pi, oddZMod4_sub]
      · simp [q8Pi, oddZMod4_add]
      · simp [q8Pi, oddZMod4_two_add_sub])
    q8Lift
    (by rintro ⟨b1, b2⟩; cases b1 <;> cases b2 <;> rfl)
    (by
      rintro (i | i) <;>
        (rcases zmod4_cases i with rfl | rfl | rfl | rfl
         · exact Or.inl rfl
         · exact Or.inl rfl
         · exact Or.inr rfl
         · exact Or.inr rfl))
    q8Normal_bot_of_a2_not_mem
    q8TwoDimRep
    q8TwoDimRep_irred
    (fun h ↦ by
      have ha2 : q8TwoDimRep (QuaternionGroup.a 2) = -1 := pauliDiagI_sq
      rw [ha2] at h
      let e₀ : Fin 2 → ℂ := fun k ↦ if k = 0 then 1 else 0
      have h0 := congrFun (LinearMap.congr_fun h e₀) 0
      change (-1 : ℂ) = 1 at h0
      norm_num at h0)

/-! ### Explicit Smith-Exponent Lists & Non-Isomorphic `D_4` vs `Q_8` Isospectrality -/

lemma smithExp_d4Chain_formula (k : ℕ) : smithExp d4Chain k = k + k / 4 := by
  unfold smithExp
  change ∑ i ∈ Finset.range 2, k / (d4Chain.sub i).index = k + k / 4
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  have h0 : (d4Chain.sub 0).index = 1 := Subgroup.index_top
  have h1 : (d4Chain.sub 1).index = 4 := card_d4Center.2
  rw [h0, h1, Nat.div_one]

lemma smithExp_q8Chain_formula (k : ℕ) : smithExp q8Chain k = k + k / 4 := by
  unfold smithExp
  change ∑ i ∈ Finset.range 2, k / (q8Chain.sub i).index = k + k / 4
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  have h0 : (q8Chain.sub 0).index = 1 := Subgroup.index_top
  have h1 : (q8Chain.sub 1).index = 4 := card_q8Center.2
  rw [h0, h1, Nat.div_one]

/-- Explicit Smith-exponent tuple `[0, 1, 2, 3, 5, 6, 7, 8]` for `d4Chain`. -/
theorem smithExp_d4Chain_list :
    (List.range 8).map (smithExp d4Chain) = [0, 1, 2, 3, 5, 6, 7, 8] := by
  simp [List.range_succ, smithExp_d4Chain_formula]

/-- Explicit Smith-exponent tuple `[0, 1, 2, 3, 5, 6, 7, 8]` for `q8Chain`. -/
theorem smithExp_q8Chain_list :
    (List.range 8).map (smithExp q8Chain) = [0, 1, 2, 3, 5, 6, 7, 8] := by
  simp [List.range_succ, smithExp_q8Chain_formula]

/-- **Non-Isomorphic `D_4` vs `Q_8` Isospectral Smith-Exponent & Plancherel Conductor Theorem
(`Arithmetic-disks` §6):**
Although `DihedralGroup 4` and `QuaternionGroup 2` are non-isomorphic finite groups of order `8`,
their normal center filtrations `d4Chain` and `q8Chain` share the exact same Smith exponents
`[0, 1, 2, 3, 5, 6, 7, 8]`, identical Herbrand upper-numbering slopes `(0, 1, 5/4)`, and identical
Plancherel normalized Artin-conductor `CDF` and `PMF` across all `x : ℚ` (with exact Plancherel
atoms `1/8` at `0`, `3/8` at `1`, and `1/2` at `5/4`). -/
theorem d4_q8_isospectral_smith_and_plancherel :
    ¬ Nonempty (DihedralGroup 4 ≃* QuaternionGroup 2) ∧
    (List.range 8).map (smithExp d4Chain) = [0, 1, 2, 3, 5, 6, 7, 8] ∧
    (List.range 8).map (smithExp q8Chain) = [0, 1, 2, 3, 5, 6, 7, 8] ∧
    (∀ m : ℕ, herbrandSlope d4Chain m = herbrandSlope q8Chain m) ∧
    (∀ x : ℚ, plancherelCDF d4PlancherelCatalog d4Chain x =
      plancherelCDF q8PlancherelCatalog q8Chain x) ∧
    (∀ x : ℚ, plancherelPMF d4PlancherelCatalog d4Chain x =
      plancherelPMF q8PlancherelCatalog q8Chain x) ∧
    plancherelPMF d4PlancherelCatalog d4Chain 0 = 1 / 8 ∧
    plancherelPMF d4PlancherelCatalog d4Chain 1 = 3 / 8 ∧
    plancherelPMF d4PlancherelCatalog d4Chain (5 / 4) = 1 / 2 := by
  have hcard_d4 : Fintype.card (DihedralGroup 4) = 8 := by
    simpa using DihedralGroup.card (n := 4)
  have hcard_q8 : Fintype.card (QuaternionGroup 2) = 8 := by
    simpa using QuaternionGroup.card (n := 2)
  have hsmith_eq : ∀ k < Fintype.card (DihedralGroup 4),
      smithExp d4Chain k = smithExp q8Chain k := by
    intro k _
    rw [smithExp_d4Chain_formula, smithExp_q8Chain_formula]
  obtain ⟨_, hslopes, hcdf, hpmf⟩ :=
    plancherel_dist_eq_of_smithExp_eq
      d4PlancherelCatalog d4Chain d4Chain_normal
      q8PlancherelCatalog q8Chain q8Chain_normal
      (hcard_d4.trans hcard_q8.symm) hsmith_eq
  have hcard0 : Nat.card ↥(d4Chain.sub 0) = 8 := by
    change Nat.card ↥(⊤ : Subgroup (DihedralGroup 4)) = 8
    rw [Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card, hcard_d4]
  have hcard1 : Nat.card ↥(d4Chain.sub 1) = 2 := card_d4Center.1
  have hcard2 : Nat.card ↥(d4Chain.sub 2) = 1 := Subgroup.card_bot
  have hslope0 : herbrandSlope d4Chain 0 = 0 := by simp [herbrandSlope]
  have hslope1 : herbrandSlope d4Chain 1 = 1 := by
    unfold herbrandSlope
    rw [Finset.sum_range_one, hcard0]
    norm_num
  have hslope2 : herbrandSlope d4Chain 2 = 5 / 4 := by
    unfold herbrandSlope
    rw [Finset.sum_range_succ, Finset.sum_range_one, hcard0, hcard1]
    norm_num
  obtain ⟨hpmf0, hpmf_step⟩ :=
    plancherel_pmf_at_herbrandSlope d4PlancherelCatalog d4Chain d4Chain_normal
  have hatom0 : plancherelPMF d4PlancherelCatalog d4Chain 0 = 1 / 8 := by
    rw [← hslope0, hpmf0, hcard0]
    norm_num
  have hatom1 : plancherelPMF d4PlancherelCatalog d4Chain 1 = 3 / 8 := by
    have h := hpmf_step 1 le_rfl (by change 1 ≤ 2; omega)
    rw [hslope1, hcard1, hcard0] at h
    norm_num at h
    exact h
  have hatom2 : plancherelPMF d4PlancherelCatalog d4Chain (5 / 4) = 1 / 2 := by
    have h := hpmf_step 2 (by omega) le_rfl
    rw [hslope2, hcard2, hcard1] at h
    norm_num at h
    exact h
  exact ⟨not_nonempty_dihedral4_mulEquiv_quaternion2, smithExp_d4Chain_list,
    smithExp_q8Chain_list, hslopes, hcdf, hpmf, hatom0, hatom1, hatom2⟩

end ArithmeticJets.RamificationSmithArtin

end
