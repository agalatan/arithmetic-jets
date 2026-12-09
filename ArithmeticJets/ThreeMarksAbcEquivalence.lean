/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ArithmeticJets.Flags
public import ArithmeticJets.RationalAbc
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Data.Nat.Factorization.Basic

/-!
# Arbitrary-Dimension Three-Mark Flag Counts & Rational `abc` Equivalence

This module formalizes Theorem 1.3 (`\label{abc}`, §1.2) of `docs/ThreeMarks.tex` (`README.md`,
"Three-point configurations") across **every `r : ℕ`** (`n = 2 * r + 1`, `q = 3 * r + 3`,
`C_n = binom(n + 1, 2)`) and **every `choice : Fin r → Bool`** among the `2^r` odd-dimensional
three-mark hyperplane arrangements on the Veronese curve
`ι_n([a : b]) = (a^(n - k) * b^k)_{0 ≤ k ≤ n}`:

1. **Veronese Hyperplane Realization & Primitivity (`veronese_hyperplane_eval_eq`,
   `veronesePoint_primitive`)**:
   Each binary form `X^(e_X) Y^(e_Y) (X + Y)^(e_Z)` evaluates on coprime `(a, b)` via an explicit
   integer linear form in the primitive Veronese coordinates `veronesePoint (2 * r + 1) a b`.
2. **Exact Local & Global Flag-Truncated Counting Identity (`localFlagCost_eq`,
   `flagCount_eq_choose_mul_log_radical`)**:
   Sorting the `q = 3 * r + 3` `p`-adic valuations in decreasing order yields local flag cost
   `binom(2 * r + 2, 2)` at every prime `p ∣ a * b * (a + b)` (matching `Flags.weight_multiples`
   independently of the exponent `e = v_p(a * b * (a + b))`) and `0` elsewhere, giving
   `flagCount r choice a b = binom(2 * r + 2, 2) * log rad(a * b * (a + b))`.
3. **Projective Veronese Height & Exact Rational `abc` Equivalence
   (`veroneseHeight_eq_choose_mul_log_max`, `threeMarks_flag_ineq_iff_abc`,
   `threeMarks_all_arrangements_uniform`)**:
   Proves `(q - n - 1) * h(P) = binom(2 * r + 2, 2) * log max(a, b)`, links `log max(a, b)` and
   `log (a + b)` within `log 2`, and cancels `binom(2 * r + 2, 2) > 0` to prove that for *every*
   `r : ℕ` and *every* `choice : Fin r → Bool`, the arithmetic Vojta flag inequality on the
   Veronese locus of that arrangement is **equivalent to the rational `abc` conjecture**.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ArithmeticJets.ThreeMarksAbcEquivalence

open Finset

/-! ## Section 1: The `2^r` Three-Mark Arrangements & Veronese Hyperplane Realization -/

/-- `X`-exponent of the `m`-th form in the `choice`-selected odd-dimensional three-mark
arrangement in `ℙ^(2r + 1)` (`docs/ThreeMarks.tex`, Theorem 1.1). -/
def threeMarkExpX (r : ℕ) (choice : Fin r → Bool) (m : Fin (3 * r + 3)) : ℕ :=
  let n := 2 * r + 1
  if _hm : (m : ℕ) < 3 then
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

/-- `Y`-exponent of the `m`-th form in the `choice`-selected odd-dimensional three-mark
arrangement in `ℙ^(2r + 1)`. -/
def threeMarkExpY (r : ℕ) (choice : Fin r → Bool) (m : Fin (3 * r + 3)) : ℕ :=
  let n := 2 * r + 1
  if _hm : (m : ℕ) < 3 then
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

/-- `Z`-exponent (`Z = X + Y`) of the `m`-th form in the `choice`-selected odd-dimensional
three-mark arrangement in `ℙ^(2r + 1)`. -/
def threeMarkExpZ (r : ℕ) (choice : Fin r → Bool) (m : Fin (3 * r + 3)) : ℕ :=
  let n := 2 * r + 1
  if _hm : (m : ℕ) < 3 then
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

lemma threeMarkExp_sum (r : ℕ) (choice : Fin r → Bool) (m : Fin (3 * r + 3)) :
    threeMarkExpX r choice m + threeMarkExpY r choice m + threeMarkExpZ r choice m = 2 * r + 1 := by
  dsimp [threeMarkExpX, threeMarkExpY, threeMarkExpZ]
  have := m.isLt
  split_ifs <;> omega

/-- Rational normal curve (Veronese) point `ι_n([a : b])_k = a^(n - k) * b^k` in `ℙ^n`. -/
def veronesePoint (n a b : ℕ) (k : Fin (n + 1)) : ℕ :=
  a ^ (n - (k : ℕ)) * b ^ (k : ℕ)

/-- Binomial hyperplane coefficient of `X^(e_X) Y^(e_Y) (X + Y)^(e_Z)` in the Veronese coordinates
`a^(n - k) b^k`. -/
def threeMarkHyperplaneCoeff (r : ℕ) (choice : Fin r → Bool) (m : Fin (3 * r + 3))
    (k : Fin ((2 * r + 1) + 1)) : ℕ :=
  if (k : ℕ) < threeMarkExpY r choice m then 0
  else (threeMarkExpZ r choice m).choose ((k : ℕ) - threeMarkExpY r choice m)

/-- Value of the `m`-th three-mark form at `(a, b)` with `Z = a + b`. -/
def evalThreeMarkForm (r : ℕ) (choice : Fin r → Bool) (m : Fin (3 * r + 3)) (a b : ℕ) : ℕ :=
  a ^ (threeMarkExpX r choice m) * b ^ (threeMarkExpY r choice m) *
    (a + b) ^ (threeMarkExpZ r choice m)

/-- Every three-mark binary form evaluation equals an integer linear hyperplane form on the
Veronese point `veronesePoint (2 * r + 1) a b`. -/
theorem veronese_hyperplane_eval_eq (r : ℕ) (choice : Fin r → Bool) (m : Fin (3 * r + 3))
    (a b : ℕ) :
    (∑ k : Fin ((2 * r + 1) + 1),
        threeMarkHyperplaneCoeff r choice m k * veronesePoint (2 * r + 1) a b k) =
      evalThreeMarkForm r choice m a b := by
  let n := 2 * r + 1
  let eX := threeMarkExpX r choice m
  let eY := threeMarkExpY r choice m
  let eZ := threeMarkExpZ r choice m
  have hsum : eX + eY + eZ = n := threeMarkExp_sum r choice m
  unfold evalThreeMarkForm threeMarkHyperplaneCoeff veronesePoint
  change (∑ k : Fin (n + 1),
      (if (k : ℕ) < eY then 0 else eZ.choose ((k : ℕ) - eY)) *
        (a ^ (n - (k : ℕ)) * b ^ (k : ℕ))) =
    a ^ eX * b ^ eY * (a + b) ^ eZ
  rw [Fin.sum_univ_eq_sum_range
    (fun k ↦ (if k < eY then 0 else eZ.choose (k - eY)) * (a ^ (n - k) * b ^ k)) (n + 1)]
  have hsub : Icc eY (eY + eZ) ⊆ range (n + 1) := by
    intro k hk
    have hk_hi : k ≤ eY + eZ := (mem_Icc.mp hk).2
    exact mem_range.mpr (by omega)
  have hrestrict : (∑ k ∈ range (n + 1),
        (if k < eY then 0 else eZ.choose (k - eY)) * (a ^ (n - k) * b ^ k)) =
      ∑ k ∈ Icc eY (eY + eZ),
        (if k < eY then 0 else eZ.choose (k - eY)) * (a ^ (n - k) * b ^ k) := by
    symm
    refine sum_subset hsub fun k _ hnot ↦ ?_
    by_cases hlt : k < eY
    · simp [hlt]
    · have hgt : eZ < k - eY := by
        rw [mem_Icc, not_and_or] at hnot
        omega
      simp [hlt, Nat.choose_eq_zero_of_lt hgt]
  rw [hrestrict, Nat.add_comm a b, add_pow b a eZ, mul_sum]
  symm
  refine sum_bij (fun j _ ↦ eY + j) ?_ ?_ ?_ ?_
  · intro j hj
    have hj_le : j ≤ eZ := by simp at hj; omega
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  · intro j₁ _ j₂ _ heq
    omega
  · intro k hk
    obtain ⟨hk1, hk2⟩ := mem_Icc.mp hk
    exact ⟨k - eY, mem_range.mpr (by omega), by omega⟩
  · intro j hj
    have hj_le : j ≤ eZ := by simp at hj; omega
    have hnlt : ¬ (eY + j < eY) := by omega
    have hsub1 : eY + j - eY = j := by omega
    have hsub2 : n - (eY + j) = eX + (eZ - j) := by omega
    simp only [hnlt, ↓reduceIte, hsub1, hsub2, Nat.cast_id]
    rw [pow_add a eX (eZ - j), pow_add b eY j]
    ring

/-- The integer coordinates of `veronesePoint n a b` are primitive whenever `Nat.Coprime a b`. -/
theorem veronesePoint_primitive (n : ℕ) {a b : ℕ} (hab : a.Coprime b)
    {d : ℕ} (hd : ∀ k : Fin (n + 1), d ∣ veronesePoint n a b k) :
    d = 1 := by
  have h0 : d ∣ a ^ n := by
    simpa [veronesePoint] using hd 0
  have hn : d ∣ b ^ n := by
    simpa [veronesePoint] using hd (Fin.last n)
  exact Nat.eq_one_of_dvd_coprimes (hab.pow n n) h0 hn

/-! ## Section 2: Mark Exponent Multisets, Decreasing Valuation Sort, & Local Flag Cost -/

lemma exp_multiset_eq (r : ℕ) (expF : Fin (3 * r + 3) → ℕ)
    (hle : ∀ m, expF m ≤ 2 * r + 1)
    (hinj_pos : ∀ m₁ m₂, 0 < expF m₁ → expF m₁ = expF m₂ → m₁ = m₂)
    (zFun : Fin (r + 2) → Fin (3 * r + 3))
    (hz_inj : Function.Injective zFun)
    (hzeros : ∀ i, expF (zFun i) = 0)
    (hzero_only : ∀ m, expF m = 0 → ∃ i, zFun i = m) :
    (univ : Finset (Fin (3 * r + 3))).val.map expF =
      (Icc 1 (2 * r + 1)).val + Multiset.replicate (r + 2) 0 := by
  let posSet : Finset (Fin (3 * r + 3)) := univ.filter fun m ↦ 0 < expF m
  let zeroSet : Finset (Fin (3 * r + 3)) := univ.filter fun m ↦ ¬ 0 < expF m
  have hdisj : Disjoint posSet zeroSet :=
    disjoint_filter.mpr fun _ _ hpos hnot ↦ hnot hpos
  have hunion : posSet.disjUnion zeroSet hdisj = univ := by
    rw [disjUnion_eq_union]
    exact filter_union_filter_not_eq _ univ
  have hcard_sum : posSet.card + zeroSet.card = 3 * r + 3 := by
    have h1 := card_disjUnion posSet zeroSet hdisj
    rw [hunion, card_fin] at h1
    exact h1.symm
  have hzero_ge : r + 2 ≤ zeroSet.card := by
    have hcard_fin : (univ : Finset (Fin (r + 2))).card = r + 2 := card_fin (r + 2)
    rw [← hcard_fin]
    refine card_le_card_of_injOn zFun (fun i _ ↦ ?_) (fun _ _ _ _ h ↦ hz_inj h)
    simp only [mem_coe, zeroSet, mem_filter, mem_univ, true_and]
    rw [hzeros i]
    omega
  have hzero_sub : zeroSet ⊆ (univ : Finset (Fin (r + 2))).image zFun := by
    intro m hm
    have hm0 : expF m = 0 := by
      have hnot : ¬ 0 < expF m := (mem_filter.mp hm).2
      omega
    obtain ⟨i, rfl⟩ := hzero_only m hm0
    exact mem_image_of_mem zFun (mem_univ i)
  have hzero_le : zeroSet.card ≤ r + 2 := by
    calc zeroSet.card ≤ ((univ : Finset (Fin (r + 2))).image zFun).card := card_le_card hzero_sub
      _ ≤ (univ : Finset (Fin (r + 2))).card := card_image_le
      _ = r + 2 := card_fin (r + 2)
  have hinjOn : Set.InjOn expF posSet := fun m₁ hm₁ m₂ _ heq ↦
    hinj_pos m₁ m₂ (mem_filter.mp hm₁).2 heq
  have himg_sub : posSet.image expF ⊆ Icc 1 (2 * r + 1) := by
    intro v hv
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hv
    exact mem_Icc.mpr ⟨(mem_filter.mp hm).2, hle m⟩
  have hzero_card : zeroSet.card = r + 2 := le_antisymm hzero_le hzero_ge
  have hpos_card : posSet.card = 2 * r + 1 := by
    rw [hzero_card] at hcard_sum
    omega
  have himg_eq : posSet.image expF = Icc 1 (2 * r + 1) := by
    refine eq_of_subset_of_card_le himg_sub ?_
    rw [card_image_of_injOn hinjOn, hpos_card]
    simp [Nat.card_Icc]
  have hval_split : (univ : Finset (Fin (3 * r + 3))).val = posSet.val + zeroSet.val := by
    rw [← hunion, disjUnion_val]
  rw [hval_split, Multiset.map_add]
  congr 1
  · rw [← image_val_of_injOn hinjOn, himg_eq]
  · have hconst : zeroSet.val.map expF = zeroSet.val.map (fun _ ↦ 0) := by
      refine Multiset.map_congr rfl fun m hm ↦ ?_
      have hnot : ¬ 0 < expF m := (mem_filter.mp (mem_def.mpr hm)).2
      omega
    rw [hconst, Multiset.map_const']
    change Multiset.replicate zeroSet.card 0 = Multiset.replicate (r + 2) 0
    rw [hzero_card]

lemma threeMarkExpX_multiset (r : ℕ) (choice : Fin r → Bool) :
    (univ : Finset (Fin (3 * r + 3))).val.map (threeMarkExpX r choice) =
      (Icc 1 (2 * r + 1)).val + Multiset.replicate (r + 2) 0 := by
  let zVal : ℕ → ℕ := fun k ↦ if k = 0 then 1 else if k = 1 then 2 else 3 + 3 * (k - 2) + 1
  let zFun : Fin (r + 2) → Fin (3 * r + 3) := fun i ↦
    ⟨zVal (i : ℕ), by dsimp [zVal]; have := i.isLt; split_ifs <;> omega⟩
  have hz_inj : Function.Injective zFun := by
    intro i₁ i₂ heq
    have hv : zVal (i₁ : ℕ) = zVal (i₂ : ℕ) := congrArg Fin.val heq
    dsimp [zVal] at hv
    split_ifs at hv <;> (apply Fin.ext; omega)
  refine exp_multiset_eq r (threeMarkExpX r choice)
    (fun m ↦ by have := threeMarkExp_sum r choice m; omega) ?_ zFun hz_inj ?_ ?_
  · intro m₁ m₂ hpos heq
    apply Fin.ext
    dsimp [threeMarkExpX] at hpos heq
    have hm1 := m₁.isLt
    have hm2 := m₂.isLt
    by_cases h1 : (m₁ : ℕ) < 3 <;> by_cases h2 : (m₂ : ℕ) < 3
    · simp only [h1, h2, ↓reduceDIte] at hpos heq
      split_ifs at hpos heq <;> omega
    · simp only [h1, h2, ↓reduceDIte] at hpos heq
      split_ifs at hpos heq <;> omega
    · simp only [h1, h2, ↓reduceDIte] at hpos heq
      split_ifs at hpos heq <;> omega
    · simp only [h1, h2, ↓reduceDIte] at hpos heq
      by_cases hj : ((m₁ : ℕ) - 3) / 3 = ((m₂ : ℕ) - 3) / 3
      · have hch : choice ⟨((m₁ : ℕ) - 3) / 3, by omega⟩ =
            choice ⟨((m₂ : ℕ) - 3) / 3, by omega⟩ := by
          congr 1; ext; exact hj
        rw [hch] at hpos heq
        split_ifs at hpos heq <;> omega
      · split_ifs at hpos heq <;> omega
  · intro i
    have hi := i.isLt
    by_cases h0 : (i : ℕ) = 0
    · have hzf : zFun i = ⟨1, by omega⟩ := by
        rw [Fin.ext_iff]; dsimp only [zFun, zVal]; simp only [h0, ↓reduceIte]
      rw [hzf]; rfl
    · by_cases h1 : (i : ℕ) = 1
      · have hzf : zFun i = ⟨2, by omega⟩ := by
          rw [Fin.ext_iff]; dsimp only [zFun, zVal]; simp only [h1, ↓reduceIte]; rfl
        rw [hzf]; rfl
      · have hzf : zFun i = ⟨3 + 3 * ((i : ℕ) - 2) + 1, by omega⟩ := by
          rw [Fin.ext_iff]; dsimp only [zFun, zVal]; simp only [h0, h1, ↓reduceIte]
        rw [hzf]
        dsimp [threeMarkExpX]
        split_ifs <;> omega
  · intro m hm0
    have hlt := m.isLt
    by_cases h1 : (m : ℕ) = 1
    · refine ⟨⟨0, by omega⟩, ?_⟩
      rw [Fin.ext_iff]; dsimp only [zFun, zVal]; simp only [↓reduceIte]; exact h1.symm
    · by_cases h2 : (m : ℕ) = 2
      · refine ⟨⟨1, by omega⟩, ?_⟩
        rw [Fin.ext_iff]; dsimp only [zFun, zVal]; simp only [↓reduceIte]; exact h2.symm
      · obtain ⟨hge3, hmod⟩ : 3 ≤ (m : ℕ) ∧ ((m : ℕ) - 3) % 3 = 1 := by
          dsimp [threeMarkExpX] at hm0; split_ifs at hm0 <;> omega
        let q := ((m : ℕ) - 3) / 3
        have hqm : 3 + 3 * q + 1 = (m : ℕ) := by dsimp only [q]; omega
        refine ⟨⟨q + 2, by dsimp only [q]; omega⟩, ?_⟩
        rw [Fin.ext_iff]
        change zVal (q + 2) = (m : ℕ)
        dsimp only [zVal]
        have hq0 : q + 2 ≠ 0 := by omega
        have hq1 : q + 2 ≠ 1 := by omega
        simp only [hq0, hq1, ↓reduceIte]
        omega

lemma threeMarkExpY_multiset (r : ℕ) (choice : Fin r → Bool) :
    (univ : Finset (Fin (3 * r + 3))).val.map (threeMarkExpY r choice) =
      (Icc 1 (2 * r + 1)).val + Multiset.replicate (r + 2) 0 := by
  let zVal : ℕ → ℕ := fun k ↦ if k = 0 then 0 else if k = 1 then 2 else 3 + 3 * (k - 2) + 2
  let zFun : Fin (r + 2) → Fin (3 * r + 3) := fun i ↦
    ⟨zVal (i : ℕ), by dsimp [zVal]; have := i.isLt; split_ifs <;> omega⟩
  have hz_inj : Function.Injective zFun := by
    intro i₁ i₂ heq
    have hv : zVal (i₁ : ℕ) = zVal (i₂ : ℕ) := congrArg Fin.val heq
    dsimp [zVal] at hv
    split_ifs at hv <;> (apply Fin.ext; omega)
  refine exp_multiset_eq r (threeMarkExpY r choice)
    (fun m ↦ by have := threeMarkExp_sum r choice m; omega) ?_ zFun hz_inj ?_ ?_
  · intro m₁ m₂ hpos heq
    apply Fin.ext
    dsimp [threeMarkExpY] at hpos heq
    have hm1 := m₁.isLt
    have hm2 := m₂.isLt
    by_cases h1 : (m₁ : ℕ) < 3 <;> by_cases h2 : (m₂ : ℕ) < 3
    · simp only [h1, h2, ↓reduceDIte] at hpos heq
      split_ifs at hpos heq <;> omega
    · simp only [h1, h2, ↓reduceDIte] at hpos heq
      split_ifs at hpos heq <;> omega
    · simp only [h1, h2, ↓reduceDIte] at hpos heq
      split_ifs at hpos heq <;> omega
    · simp only [h1, h2, ↓reduceDIte] at hpos heq
      by_cases hj : ((m₁ : ℕ) - 3) / 3 = ((m₂ : ℕ) - 3) / 3
      · have hch : choice ⟨((m₁ : ℕ) - 3) / 3, by omega⟩ =
            choice ⟨((m₂ : ℕ) - 3) / 3, by omega⟩ := by
          congr 1; ext; exact hj
        rw [hch] at hpos heq
        split_ifs at hpos heq <;> omega
      · split_ifs at hpos heq <;> omega
  · intro i
    have hi := i.isLt
    by_cases h0 : (i : ℕ) = 0
    · have hzf : zFun i = ⟨0, by omega⟩ := by
        rw [Fin.ext_iff]; dsimp only [zFun, zVal]; simp only [h0, ↓reduceIte]
      rw [hzf]; rfl
    · by_cases h1 : (i : ℕ) = 1
      · have hzf : zFun i = ⟨2, by omega⟩ := by
          rw [Fin.ext_iff]; dsimp only [zFun, zVal]; simp only [h1, ↓reduceIte]; rfl
        rw [hzf]; rfl
      · have hzf : zFun i = ⟨3 + 3 * ((i : ℕ) - 2) + 2, by omega⟩ := by
          rw [Fin.ext_iff]; dsimp only [zFun, zVal]; simp only [h0, h1, ↓reduceIte]
        rw [hzf]
        dsimp [threeMarkExpY]
        split_ifs <;> omega
  · intro m hm0
    have hlt := m.isLt
    by_cases h0 : (m : ℕ) = 0
    · refine ⟨⟨0, by omega⟩, ?_⟩
      rw [Fin.ext_iff]; dsimp only [zFun, zVal]; simp only [↓reduceIte]; exact h0.symm
    · by_cases h2 : (m : ℕ) = 2
      · refine ⟨⟨1, by omega⟩, ?_⟩
        rw [Fin.ext_iff]; dsimp only [zFun, zVal]; simp only [↓reduceIte]; exact h2.symm
      · obtain ⟨hge3, hmod⟩ : 3 ≤ (m : ℕ) ∧ ((m : ℕ) - 3) % 3 = 2 := by
          dsimp [threeMarkExpY] at hm0; split_ifs at hm0 <;> omega
        let q := ((m : ℕ) - 3) / 3
        have hqm : 3 + 3 * q + 2 = (m : ℕ) := by dsimp only [q]; omega
        refine ⟨⟨q + 2, by dsimp only [q]; omega⟩, ?_⟩
        rw [Fin.ext_iff]
        change zVal (q + 2) = (m : ℕ)
        dsimp only [zVal]
        have hq0 : q + 2 ≠ 0 := by omega
        have hq1 : q + 2 ≠ 1 := by omega
        simp only [hq0, hq1, ↓reduceIte]
        omega

lemma threeMarkExpZ_multiset (r : ℕ) (choice : Fin r → Bool) :
    (univ : Finset (Fin (3 * r + 3))).val.map (threeMarkExpZ r choice) =
      (Icc 1 (2 * r + 1)).val + Multiset.replicate (r + 2) 0 := by
  let zVal : ℕ → ℕ := fun k ↦ if k = 0 then 0 else if k = 1 then 1 else 3 + 3 * (k - 2)
  let zFun : Fin (r + 2) → Fin (3 * r + 3) := fun i ↦
    ⟨zVal (i : ℕ), by dsimp [zVal]; have := i.isLt; split_ifs <;> omega⟩
  have hz_inj : Function.Injective zFun := by
    intro i₁ i₂ heq
    have hv : zVal (i₁ : ℕ) = zVal (i₂ : ℕ) := congrArg Fin.val heq
    dsimp [zVal] at hv
    split_ifs at hv <;> (apply Fin.ext; omega)
  refine exp_multiset_eq r (threeMarkExpZ r choice)
    (fun m ↦ by have := threeMarkExp_sum r choice m; omega) ?_ zFun hz_inj ?_ ?_
  · intro m₁ m₂ hpos heq
    apply Fin.ext
    dsimp [threeMarkExpZ] at hpos heq
    have hm1 := m₁.isLt
    have hm2 := m₂.isLt
    by_cases h1 : (m₁ : ℕ) < 3 <;> by_cases h2 : (m₂ : ℕ) < 3
    · simp only [h1, h2, ↓reduceDIte] at hpos heq
      split_ifs at hpos heq <;> omega
    · simp only [h1, h2, ↓reduceDIte] at hpos heq
      split_ifs at hpos heq <;> omega
    · simp only [h1, h2, ↓reduceDIte] at hpos heq
      split_ifs at hpos heq <;> omega
    · simp only [h1, h2, ↓reduceDIte] at hpos heq
      by_cases hj : ((m₁ : ℕ) - 3) / 3 = ((m₂ : ℕ) - 3) / 3
      · have hch : choice ⟨((m₁ : ℕ) - 3) / 3, by omega⟩ =
            choice ⟨((m₂ : ℕ) - 3) / 3, by omega⟩ := by
          congr 1; ext; exact hj
        rw [hch] at hpos heq
        split_ifs at hpos heq <;> omega
      · split_ifs at hpos heq <;> omega
  · intro i
    have hi := i.isLt
    by_cases h0 : (i : ℕ) = 0
    · have hzf : zFun i = ⟨0, by omega⟩ := by
        rw [Fin.ext_iff]; dsimp only [zFun, zVal]; simp only [h0, ↓reduceIte]
      rw [hzf]; rfl
    · by_cases h1 : (i : ℕ) = 1
      · have hzf : zFun i = ⟨1, by omega⟩ := by
          rw [Fin.ext_iff]; dsimp only [zFun, zVal]; simp only [h1, ↓reduceIte]; rfl
        rw [hzf]; rfl
      · have hzf : zFun i = ⟨3 + 3 * ((i : ℕ) - 2), by omega⟩ := by
          rw [Fin.ext_iff]; dsimp only [zFun, zVal]; simp only [h0, h1, ↓reduceIte]
        rw [hzf]
        dsimp [threeMarkExpZ]
        split_ifs <;> omega
  · intro m hm0
    have hlt := m.isLt
    by_cases h0 : (m : ℕ) = 0
    · refine ⟨⟨0, by omega⟩, ?_⟩
      rw [Fin.ext_iff]; dsimp only [zFun, zVal]; simp only [↓reduceIte]; exact h0.symm
    · by_cases h1 : (m : ℕ) = 1
      · refine ⟨⟨1, by omega⟩, ?_⟩
        rw [Fin.ext_iff]; dsimp only [zFun, zVal]; simp only [↓reduceIte]; exact h1.symm
      · obtain ⟨hge3, hmod⟩ : 3 ≤ (m : ℕ) ∧ ((m : ℕ) - 3) % 3 = 0 := by
          dsimp [threeMarkExpZ] at hm0; split_ifs at hm0 <;> omega
        let q := ((m : ℕ) - 3) / 3
        have hqm : 3 + 3 * q = (m : ℕ) := by dsimp only [q]; omega
        refine ⟨⟨q + 2, by dsimp only [q]; omega⟩, ?_⟩
        rw [Fin.ext_iff]
        change zVal (q + 2) = (m : ℕ)
        dsimp only [zVal]
        have hq0 : q + 2 ≠ 0 := by omega
        have hq1 : q + 2 ≠ 1 := by omega
        simp only [hq0, hq1, ↓reduceIte]
        omega

/-- Decreasingly sorted list of `p`-adic valuations of the `3r + 3` three-mark hyperplane
forms at `(a, b)`. -/
def sortedValuations (r : ℕ) (choice : Fin r → Bool) (a b p : ℕ) : List ℕ :=
  ((univ : Finset (Fin (3 * r + 3))).val.map
    (fun m ↦ (evalThreeMarkForm r choice m a b).factorization p)).sort (· ≥ ·)

/-- Local flag-truncated multiplicity `∑_{i=0}^{q-1} min((n - i)_+, e_{p, i})` at prime `p`
(`docs/ThreeMarks.tex`, §1.2). -/
def localFlagCost (r : ℕ) (choice : Fin r → Bool) (a b p : ℕ) : ℕ :=
  let vals := sortedValuations r choice a b p
  ∑ i ∈ range (3 * r + 3), min ((2 * r + 1) - i) (vals.getD i 0)

/-- Target decreasing valuation profile `[n * e, (n - 1) * e, ..., 1 * e, 0, ..., 0]` of length
`3 * r + 3`. -/
def targetDecreasingList (r e : ℕ) : List ℕ :=
  ((List.range (2 * r + 1)).reverse.map (fun k ↦ (k + 1) * e)) ++ List.replicate (r + 2) 0

lemma targetDecreasingList_pairwise (r e : ℕ) :
    (targetDecreasingList r e).Pairwise (· ≥ ·) := by
  unfold targetDecreasingList
  rw [List.pairwise_append]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.pairwise_map, List.pairwise_reverse]
    refine List.Pairwise.imp (fun {a b} (hab : a < b) ↦ ?_) List.pairwise_lt_range
    exact Nat.mul_le_mul_right e (by omega)
  · exact List.pairwise_replicate.mpr (Or.inr le_rfl)
  · intro x _ y hy
    rw [List.mem_replicate] at hy
    rw [hy.2]
    exact Nat.zero_le x

lemma targetDecreasingList_coe (r e : ℕ) :
    (↑(targetDecreasingList r e) : Multiset ℕ) =
      ((Icc 1 (2 * r + 1)).val).map (· * e) + Multiset.replicate (r + 2) 0 := by
  unfold targetDecreasingList
  rw [← Multiset.coe_add]
  congr 1
  have hrev : (↑((List.range (2 * r + 1)).reverse.map (fun k ↦ (k + 1) * e)) : Multiset ℕ) =
      ((range (2 * r + 1)).val.map (· + 1)).map (· * e) := by
    change Multiset.map (fun k ↦ (k + 1) * e) ↑((List.range (2 * r + 1)).reverse) = _
    rw [Multiset.coe_reverse, range_val, Multiset.map_map]
    rfl
  rw [hrev]
  congr 1
  have hIcc : Icc 1 (2 * r + 1) =
      (range (2 * r + 1)).map ⟨fun k ↦ k + 1, fun _ _ h ↦ by dsimp at h; omega⟩ := by
    ext x
    simp only [mem_Icc, mem_map, mem_range]
    constructor
    · intro ⟨hx1, hx2⟩
      refine ⟨x - 1, by omega, ?_⟩
      change (x - 1) + 1 = x
      omega
    · rintro ⟨k, hk, hkx⟩
      change k + 1 = x at hkx
      omega
  rw [hIcc, map_val]
  rfl

lemma targetDecreasingList_getD (r e i : ℕ) (hi : i < 3 * r + 3) :
    (targetDecreasingList r e).getD i 0 =
      if i < 2 * r + 1 then ((2 * r + 1) - i) * e else 0 := by
  unfold targetDecreasingList
  have hlen1 : ((List.range (2 * r + 1)).reverse.map (fun k ↦ (k + 1) * e)).length = 2 * r + 1 := by
    simp
  rw [List.getD_eq_getElem?_getD]
  by_cases hlt : i < 2 * r + 1
  · simp only [hlt, ↓reduceIte]
    rw [List.getElem?_append_left (by omega)]
    rw [List.getElem?_eq_getElem (by omega)]
    simp only [Option.getD_some, List.getElem_map, List.getElem_reverse, List.length_range,
      List.getElem_range]
    congr 1
    omega
  · simp only [hlt, ↓reduceIte]
    rw [List.getElem?_append_right (by omega)]
    have hlt2 : i - (2 * r + 1) < r + 2 := by omega
    rw [hlen1, List.getElem?_eq_getElem (by simpa using hlt2)]
    simp

lemma evalThreeMarkForm_factorization {r : ℕ} (choice : Fin r → Bool) (m : Fin (3 * r + 3))
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (p : ℕ) :
    (evalThreeMarkForm r choice m a b).factorization p =
      threeMarkExpX r choice m * a.factorization p +
        threeMarkExpY r choice m * b.factorization p +
        threeMarkExpZ r choice m * (a + b).factorization p := by
  unfold evalThreeMarkForm
  have ha_pow : a ^ threeMarkExpX r choice m ≠ 0 := pow_ne_zero _ ha.ne'
  have hb_pow : b ^ threeMarkExpY r choice m ≠ 0 := pow_ne_zero _ hb.ne'
  have hc_pow : (a + b) ^ threeMarkExpZ r choice m ≠ 0 := pow_ne_zero _ (by omega)
  rw [Nat.factorization_mul (mul_ne_zero ha_pow hb_pow) hc_pow,
    Nat.factorization_mul ha_pow hb_pow, Finsupp.add_apply, Finsupp.add_apply,
    Nat.factorization_pow, Nat.factorization_pow, Nat.factorization_pow]
  simp [smul_eq_mul]

lemma sortedValuations_eq_target (r : ℕ) (choice : Fin r → Bool)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (p : ℕ) :
    sortedValuations r choice a b p =
      targetDecreasingList r ((a * b * (a + b)).factorization p) := by
  have hmul_abc : (a * b * (a + b)).factorization p =
      a.factorization p + b.factorization p + (a + b).factorization p := by
    rw [Nat.factorization_mul (mul_ne_zero ha.ne' hb.ne') (by omega),
      Nat.factorization_mul ha.ne' hb.ne', Finsupp.add_apply, Finsupp.add_apply]
  have hsingle : (b.factorization p = 0 ∧ (a + b).factorization p = 0) ∨
      (a.factorization p = 0 ∧ (a + b).factorization p = 0) ∨
      (a.factorization p = 0 ∧ b.factorization p = 0) := by
    by_cases hp : p.Prime
    · by_cases hpa : p ∣ a
      · have hnot_b : ¬ p ∣ b := fun hpb ↦ hp.not_dvd_one (hab.gcd_eq_one ▸ Nat.dvd_gcd hpa hpb)
        have hnot_c : ¬ p ∣ a + b := fun hpc ↦ hnot_b ((Nat.dvd_add_right hpa).mp hpc)
        exact Or.inl ⟨Nat.factorization_eq_zero_of_not_dvd hnot_b,
          Nat.factorization_eq_zero_of_not_dvd hnot_c⟩
      · by_cases hpb : p ∣ b
        · have hnot_c : ¬ p ∣ a + b := fun hpc ↦ hpa ((Nat.dvd_add_left hpb).mp hpc)
          exact Or.inr (Or.inl ⟨Nat.factorization_eq_zero_of_not_dvd hpa,
            Nat.factorization_eq_zero_of_not_dvd hnot_c⟩)
        · exact Or.inr (Or.inr ⟨Nat.factorization_eq_zero_of_not_dvd hpa,
            Nat.factorization_eq_zero_of_not_dvd hpb⟩)
    · exact Or.inl ⟨Nat.factorization_eq_zero_of_not_prime b hp,
        Nat.factorization_eq_zero_of_not_prime (a + b) hp⟩
  let e := (a * b * (a + b)).factorization p
  have hmultiset : (univ : Finset (Fin (3 * r + 3))).val.map
        (fun m ↦ (evalThreeMarkForm r choice m a b).factorization p) =
      ((Icc 1 (2 * r + 1)).val).map (· * e) + Multiset.replicate (r + 2) 0 := by
    rcases hsingle with ⟨hb0, hc0⟩ | ⟨ha0, hc0⟩ | ⟨ha0, hb0⟩
    · have he : e = a.factorization p := by dsimp [e]; rw [hmul_abc, hb0, hc0, add_zero, add_zero]
      have hfun : (fun m ↦ (evalThreeMarkForm r choice m a b).factorization p) =
          (fun k ↦ k * e) ∘ threeMarkExpX r choice := by
        funext m
        rw [Function.comp_apply, evalThreeMarkForm_factorization choice m ha hb p, hb0, hc0, he]
        ring
      rw [hfun, ← Multiset.map_map, threeMarkExpX_multiset r choice, Multiset.map_add,
        Multiset.map_replicate, zero_mul]
    · have he : e = b.factorization p := by dsimp [e]; rw [hmul_abc, ha0, hc0, zero_add, add_zero]
      have hfun : (fun m ↦ (evalThreeMarkForm r choice m a b).factorization p) =
          (fun k ↦ k * e) ∘ threeMarkExpY r choice := by
        funext m
        rw [Function.comp_apply, evalThreeMarkForm_factorization choice m ha hb p, ha0, hc0, he]
        ring
      rw [hfun, ← Multiset.map_map, threeMarkExpY_multiset r choice, Multiset.map_add,
        Multiset.map_replicate, zero_mul]
    · have he : e = (a + b).factorization p := by
        dsimp [e]; rw [hmul_abc, ha0, hb0, zero_add, zero_add]
      have hfun : (fun m ↦ (evalThreeMarkForm r choice m a b).factorization p) =
          (fun k ↦ k * e) ∘ threeMarkExpZ r choice := by
        funext m
        rw [Function.comp_apply, evalThreeMarkForm_factorization choice m ha hb p, ha0, hb0, he]
        ring
      rw [hfun, ← Multiset.map_map, threeMarkExpZ_multiset r choice, Multiset.map_add,
        Multiset.map_replicate, zero_mul]
  have hperm : List.Perm (sortedValuations r choice a b p) (targetDecreasingList r e) := by
    rw [← Multiset.coe_eq_coe]
    unfold sortedValuations
    rw [Multiset.sort_eq, hmultiset, targetDecreasingList_coe]
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ Nat.le_antisymm h2 h1)
    (Multiset.pairwise_sort _ _) (targetDecreasingList_pairwise r e)

/-- **Exact Local Flag Cost Theorem (`docs/ThreeMarks.tex`, Proof of Theorem 1.3):**
For every `r : ℕ`, every `choice : Fin r → Bool`, every coprime `a, b > 0`, and every `p : ℕ`,
`localFlagCost r choice a b p` equals `binom(2 * r + 2, 2)` if `p ∈ (a * b * (a + b)).primeFactors`
(matching `Flags.weight (2 * r + 1) (fun i ↦ e * i)`) and `0` otherwise. -/
theorem localFlagCost_eq (r : ℕ) (choice : Fin r → Bool)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (p : ℕ) :
    localFlagCost r choice a b p =
      if p ∈ (a * b * (a + b)).primeFactors then Nat.choose (2 * r + 2) 2 else 0 := by
  unfold localFlagCost
  dsimp only
  rw [sortedValuations_eq_target r choice ha hb hab p]
  let e := (a * b * (a + b)).factorization p
  have hmem_iff : p ∈ (a * b * (a + b)).primeFactors ↔ 0 < e := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    dsimp [e]
    omega
  have hsum_range : ∑ i ∈ range (3 * r + 3),
        min ((2 * r + 1) - i) ((targetDecreasingList r e).getD i 0) =
      ∑ i ∈ range (2 * r + 1), min ((2 * r + 1) - i) (((2 * r + 1) - i) * e) := by
    have hsub : range (2 * r + 1) ⊆ range (3 * r + 3) := range_mono (by omega)
    rw [← sum_subset hsub]
    · refine sum_congr rfl fun i hi ↦ ?_
      have hi_lt : i < 2 * r + 1 := mem_range.mp hi
      rw [targetDecreasingList_getD r e i (by omega)]
      simp only [hi_lt, ↓reduceIte]
    · intro i _ hnot
      have hi_ge : 2 * r + 1 ≤ i := by simp at hnot; exact hnot
      have h0 : (2 * r + 1) - i = 0 := by omega
      simp [h0]
  rw [hsum_range]
  by_cases hp : p ∈ (a * b * (a + b)).primeFactors
  · simp only [hp, ↓reduceIte]
    have he_pos : 0 < e := hmem_iff.mp hp
    have hweight : ∑ i ∈ range (2 * r + 1), min ((2 * r + 1) - i) (((2 * r + 1) - i) * e) =
        Flags.weight (2 * r + 1) (fun k ↦ e * k) := by
      unfold Flags.weight
      have hsplit : range (2 * r + 1 + 1) = insert 0 (Icc 1 (2 * r + 1)) := by
        ext x
        simp only [mem_range, mem_insert, mem_Icc]
        omega
      rw [hsplit, sum_insert (by simp)]
      dsimp only
      rw [mul_zero, min_self, zero_add]
      refine sum_bij (fun i _ ↦ (2 * r + 1) - i) ?_ ?_ ?_ ?_
      · intro i hi
        have hi_lt : i < 2 * r + 1 := mem_range.mp hi
        exact mem_Icc.mpr ⟨by omega, by omega⟩
      · intro i₁ hi₁ i₂ hi₂ heq
        have h1 : i₁ < 2 * r + 1 := mem_range.mp hi₁
        have h2 : i₂ < 2 * r + 1 := mem_range.mp hi₂
        omega
      · intro k hk
        obtain ⟨hk1, hk2⟩ := mem_Icc.mp hk
        exact ⟨(2 * r + 1) - k, mem_range.mpr (by omega), by omega⟩
      · intro i _
        rw [Nat.mul_comm _ e]
    rw [hweight, Flags.weight_multiples (2 * r + 1) e he_pos, Nat.choose_two_right]
    rfl
  · simp only [hp, ↓reduceIte]
    have he0 : e = 0 := by
      have := mt hmem_iff.mpr hp
      omega
    rw [he0]
    simp

/-! ## Section 3: Global Flag Counting Function, Projective Height, & `abc` Equivalence -/

/-- Global flag-truncated counting function `N_flag(P) = ∑_p localFlagCost(p) * log p` summed over
all prime factors of the hyperplane evaluations (`docs/ThreeMarks.tex`, Eq. (179)). -/
noncomputable def flagCount (r : ℕ) (choice : Fin r → Bool) (a b : ℕ) : ℝ :=
  ∑ p ∈ (∏ m : Fin (3 * r + 3), evalThreeMarkForm r choice m a b).primeFactors,
    (localFlagCost r choice a b p : ℝ) * Real.log p

/-- Projective height `h(P) = log max_{0 ≤ k ≤ n} P_k` of the primitive Veronese point
`veronesePoint n a b` (`docs/ThreeMarks.tex`, Eq. (180)). -/
noncomputable def veroneseHeight (n a b : ℕ) : ℝ :=
  Real.log ((univ.sup' univ_nonempty (veronesePoint n a b) : ℕ) : ℝ)

lemma primeFactors_prod_evalThreeMarkForm (r : ℕ) (choice : Fin r → Bool)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (∏ m : Fin (3 * r + 3), evalThreeMarkForm r choice m a b).primeFactors =
      (a * b * (a + b)).primeFactors := by
  have hprod_ne : (∏ m : Fin (3 * r + 3), evalThreeMarkForm r choice m a b) ≠ 0 := by
    rw [prod_ne_zero_iff]
    intro m _
    unfold evalThreeMarkForm
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ ha.ne') (pow_ne_zero _ hb.ne'))
      (pow_ne_zero _ (by omega))
  have habc_ne : a * b * (a + b) ≠ 0 := mul_ne_zero (mul_ne_zero ha.ne' hb.ne') (by omega)
  ext p
  simp only [Nat.mem_primeFactors, ne_eq, hprod_ne, habc_ne, not_false_eq_true, and_true]
  constructor
  · rintro ⟨hp, hdvd⟩
    refine ⟨hp, ?_⟩
    obtain ⟨m, _, hm⟩ := Prime.exists_mem_finset_dvd hp.prime hdvd
    unfold evalThreeMarkForm at hm
    rcases hp.prime.dvd_mul.mp hm with h1 | hc
    · rcases hp.prime.dvd_mul.mp h1 with ha' | hb'
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hp.prime.dvd_of_dvd_pow ha') b) (a + b)
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hp.prime.dvd_of_dvd_pow hb') a) (a + b)
    · exact dvd_mul_of_dvd_right (hp.prime.dvd_of_dvd_pow hc) (a * b)
  · rintro ⟨hp, hdvd⟩
    refine ⟨hp, ?_⟩
    have hn_pos : 1 ≤ 2 * r + 1 := by omega
    rcases hp.prime.dvd_mul.mp hdvd with h1 | hc
    · rcases hp.prime.dvd_mul.mp h1 with ha' | hb'
      · refine dvd_trans ?_ (dvd_prod_of_mem _ (mem_univ (⟨0, by omega⟩ : Fin (3 * r + 3))))
        unfold evalThreeMarkForm threeMarkExpX threeMarkExpY threeMarkExpZ
        simp only [show (0 : ℕ) < 3 by omega, ↓reduceDIte, ↓reduceIte, pow_zero, mul_one]
        exact dvd_pow ha' (by omega)
      · refine dvd_trans ?_ (dvd_prod_of_mem _ (mem_univ (⟨1, by omega⟩ : Fin (3 * r + 3))))
        unfold evalThreeMarkForm threeMarkExpX threeMarkExpY threeMarkExpZ
        simp only [show (1 : ℕ) < 3 by omega, ↓reduceDIte, show ¬ ((1 : ℕ) = 0) by omega,
          ↓reduceIte, pow_zero, one_mul, mul_one]
        exact dvd_pow hb' (by omega)
    · refine dvd_trans ?_ (dvd_prod_of_mem _ (mem_univ (⟨2, by omega⟩ : Fin (3 * r + 3))))
      unfold evalThreeMarkForm threeMarkExpX threeMarkExpY threeMarkExpZ
      simp only [show (2 : ℕ) < 3 by omega, ↓reduceDIte, show ¬ ((2 : ℕ) = 0) by omega,
        show ¬ ((2 : ℕ) = 1) by omega, ↓reduceIte, pow_zero, mul_one, one_mul]
      exact dvd_pow hc (by omega)

/-- **Global Flag Counting Identity (`docs/ThreeMarks.tex`, Theorem 1.3, Eq. (179)):**
For every `r : ℕ`, every `choice : Fin r → Bool`, and every coprime pair `a, b > 0`,
`flagCount r choice a b = binom(2 * r + 2, 2) * log rad(a * b * (a + b))`. -/
theorem flagCount_eq_choose_mul_log_radical (r : ℕ) (choice : Fin r → Bool)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) :
    flagCount r choice a b =
      (Nat.choose (2 * r + 2) 2 : ℝ) *
        Real.log (RationalAbc.naturalRadical (a * b * (a + b)) : ℝ) := by
  unfold flagCount RationalAbc.naturalRadical
  rw [primeFactors_prod_evalThreeMarkForm r choice ha hb]
  have hcongr : ∑ p ∈ (a * b * (a + b)).primeFactors,
        (localFlagCost r choice a b p : ℝ) * Real.log p =
      ∑ p ∈ (a * b * (a + b)).primeFactors,
        (Nat.choose (2 * r + 2) 2 : ℝ) * Real.log p := by
    refine sum_congr rfl fun p hp ↦ ?_
    rw [localFlagCost_eq r choice ha hb hab p]
    simp only [hp, ↓reduceIte]
  rw [hcongr, ← mul_sum, Nat.cast_prod,
    Real.log_prod (fun p hp ↦ by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)]

lemma sup_veronesePoint_eq_max_pow (n a b : ℕ) :
    univ.sup' univ_nonempty (veronesePoint n a b) = max (a ^ n) (b ^ n) := by
  apply le_antisymm
  · rw [sup'_le_iff]
    intro k _
    unfold veronesePoint
    rcases le_total a b with hab | hba
    · refine le_trans ?_ (le_max_right (a ^ n) (b ^ n))
      calc a ^ (n - (k : ℕ)) * b ^ (k : ℕ)
          ≤ b ^ (n - (k : ℕ)) * b ^ (k : ℕ) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hab _)
        _ = b ^ n := by rw [← pow_add, Nat.sub_add_cancel (Fin.is_le k)]
    · refine le_trans ?_ (le_max_left (a ^ n) (b ^ n))
      calc a ^ (n - (k : ℕ)) * b ^ (k : ℕ)
          ≤ a ^ (n - (k : ℕ)) * a ^ (k : ℕ) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hba _)
        _ = a ^ n := by rw [← pow_add, Nat.sub_add_cancel (Fin.is_le k)]
  · rw [max_le_iff]
    constructor
    · have h0 : a ^ n = veronesePoint n a b 0 := by simp [veronesePoint]
      rw [h0]
      exact le_sup' (veronesePoint n a b) (mem_univ 0)
    · have hn : b ^ n = veronesePoint n a b (Fin.last n) := by simp [veronesePoint]
      rw [hn]
      exact le_sup' (veronesePoint n a b) (mem_univ (Fin.last n))

/-- **Projective Veronese Height Identity (`docs/ThreeMarks.tex`, Theorem 1.3, Eq. (180)):**
With `n = 2 * r + 1` and `q = 3 * r + 3`, `(q - n - 1) * veroneseHeight n a b` equals
`(q - n - 1) * log max(a^n, b^n)` and `binom(n + 1, 2) * log max(a, b)`. -/
theorem veroneseHeight_eq_choose_mul_log_max (r : ℕ) (a b : ℕ) :
    ((3 * r + 3 - (2 * r + 1) - 1 : ℕ) : ℝ) * veroneseHeight (2 * r + 1) a b =
      ((3 * r + 3 - (2 * r + 1) - 1 : ℕ) : ℝ) *
        Real.log ((max (a ^ (2 * r + 1)) (b ^ (2 * r + 1)) : ℕ) : ℝ) ∧
    ((3 * r + 3 - (2 * r + 1) - 1 : ℕ) : ℝ) *
        Real.log ((max (a ^ (2 * r + 1)) (b ^ (2 * r + 1)) : ℕ) : ℝ) =
      (Nat.choose (2 * r + 2) 2 : ℝ) * Real.log ((max a b : ℕ) : ℝ) := by
  have hsup := sup_veronesePoint_eq_max_pow (2 * r + 1) a b
  refine ⟨by unfold veroneseHeight; rw [hsup], ?_⟩
  have hmax_pow : max (a ^ (2 * r + 1)) (b ^ (2 * r + 1)) = (max a b) ^ (2 * r + 1) := by
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab, max_eq_right (Nat.pow_le_pow_left hab _)]
    · rw [max_eq_left hba, max_eq_left (Nat.pow_le_pow_left hba _)]
  have hcoeff : (3 * r + 3 - (2 * r + 1) - 1) * (2 * r + 1) = Nat.choose (2 * r + 2) 2 := by
    rw [Nat.choose_two_right, show 2 * r + 2 - 1 = 2 * r + 1 by omega]
    have hq : 3 * r + 3 - (2 * r + 1) - 1 = r + 1 := by omega
    have hdiv : (2 * r + 2) * (2 * r + 1) / 2 = (r + 1) * (2 * r + 1) := by
      have : (2 * r + 2) * (2 * r + 1) = 2 * ((r + 1) * (2 * r + 1)) := by ring
      rw [this, Nat.mul_div_right _ (by omega)]
    rw [hq, hdiv]
  rw [hmax_pow, Nat.cast_pow, Real.log_pow, ← mul_assoc]
  have hcast : ((3 * r + 3 - (2 * r + 1) - 1 : ℕ) : ℝ) * ((2 * r + 1 : ℕ) : ℝ) =
      (Nat.choose (2 * r + 2) 2 : ℝ) := by
    exact_mod_cast hcoeff
  rw [hcast]

/-- Exact logarithmic sandwich `log max(a, b) ≤ log(a + b) ≤ log max(a, b) + log 2`
for `a, b > 0`. -/
theorem log_max_add_sandwich {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    Real.log ((max a b : ℕ) : ℝ) ≤ Real.log ((a + b : ℕ) : ℝ) ∧
      Real.log ((a + b : ℕ) : ℝ) ≤ Real.log ((max a b : ℕ) : ℝ) + Real.log 2 := by
  have hmax_pos : (0 : ℝ) < ((max a b : ℕ) : ℝ) := by
    have : 0 < max a b := lt_of_lt_of_le ha (le_max_left a b)
    exact_mod_cast this
  have hle1 : max a b ≤ a + b := max_le (by omega) (by omega)
  have hle2 : a + b ≤ 2 * max a b := by
    have h1 : a ≤ max a b := le_max_left a b
    have h2 : b ≤ max a b := le_max_right a b
    omega
  constructor
  · exact Real.log_le_log hmax_pos (by exact_mod_cast hle1)
  · calc Real.log ((a + b : ℕ) : ℝ)
        ≤ Real.log ((2 * max a b : ℕ) : ℝ) :=
          Real.log_le_log (by positivity) (by exact_mod_cast hle2)
      _ = Real.log (2 * ((max a b : ℕ) : ℝ)) := by push_cast; rfl
      _ = Real.log 2 + Real.log ((max a b : ℕ) : ℝ) := Real.log_mul (by norm_num) hmax_pos.ne'
      _ = Real.log ((max a b : ℕ) : ℝ) + Real.log 2 := add_comm _ _

/-- The arithmetic Vojta flag inequality on the Veronese locus of `(r, choice)` at exponent
increment `ε` and additive constant `C` (`docs/ThreeMarks.tex`, Eq. (185)). -/
def ThreeMarksFlagIneqAt (r : ℕ) (choice : Fin r → Bool) (ε C : ℝ) : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b →
    ((3 * r + 3 - (2 * r + 1) - 1 : ℕ) : ℝ) * veroneseHeight (2 * r + 1) a b ≤
      (1 + ε) * flagCount r choice a b + C

/-- The asymptotic Vojta flag conjecture on the Veronese locus of `(r, choice)`: for every
`ε > 0`, `(q - n - 1) h(P) ≤ (1 + ε) N_flag(P) + O_ε(1)` across all primitive triples. -/
def ThreeMarksVojtaConjecture (r : ℕ) (choice : Fin r → Bool) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ThreeMarksFlagIneqAt r choice ε C

/-- The rational `abc` conjecture (`∀ ε > 0, ∃ K > 0, RationalAbc.NaturalInequalityAt ε K`). -/
def RationalAbcConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ RationalAbc.NaturalInequalityAt ε K

lemma choose_two_r_add_two_pos (r : ℕ) : 0 < Nat.choose (2 * r + 2) 2 := by
  rw [Nat.choose_two_right]
  have : 2 ≤ (2 * r + 2) * (2 * r + 1) := by nlinarith
  exact Nat.div_pos this (by omega)

/-- Exact constant-level cancellation of `binom(2 * r + 2, 2) > 0` between `ThreeMarksFlagIneqAt`
and `max(a, b) ≤ K * rad(a * b * (a + b))^(1 + ε)`. -/
theorem threeMarks_flag_ineq_at_const_iff_max_abc (r : ℕ) (choice : Fin r → Bool)
    (ε : ℝ) {K : ℝ} (hK : 0 < K) :
    ThreeMarksFlagIneqAt r choice ε ((Nat.choose (2 * r + 2) 2 : ℝ) * Real.log K) ↔
      ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b →
        ((max a b : ℕ) : ℝ) ≤
          K * (RationalAbc.naturalRadical (a * b * (a + b)) : ℝ) ^ (1 + ε) := by
  unfold ThreeMarksFlagIneqAt
  have hCn_pos : (0 : ℝ) < (Nat.choose (2 * r + 2) 2 : ℝ) :=
    by exact_mod_cast choose_two_r_add_two_pos r
  refine forall_congr' fun a ↦ forall_congr' fun b ↦ ?_
  refine forall_congr' fun ha ↦ forall_congr' fun hb ↦ forall_congr' fun hab ↦ ?_
  rw [(veroneseHeight_eq_choose_mul_log_max r a b).1,
    (veroneseHeight_eq_choose_mul_log_max r a b).2,
    flagCount_eq_choose_mul_log_radical r choice ha hb hab]
  have hrad_pos : (0 : ℝ) < (RationalAbc.naturalRadical (a * b * (a + b)) : ℝ) := by
    rw [RationalAbc.naturalRadical, ← Nat.radical_eq_prod_primeFactors]
    exact_mod_cast Nat.radical_pos _
  have hmax_pos : (0 : ℝ) < ((max a b : ℕ) : ℝ) := by
    have : 0 < max a b := lt_of_lt_of_le ha (le_max_left a b)
    exact_mod_cast this
  have hrhs_pos : 0 < K * (RationalAbc.naturalRadical (a * b * (a + b)) : ℝ) ^ (1 + ε) :=
    mul_pos hK (Real.rpow_pos_of_pos hrad_pos _)
  have hlog_rhs : Real.log (K * (RationalAbc.naturalRadical (a * b * (a + b)) : ℝ) ^ (1 + ε)) =
      (1 + ε) * Real.log (RationalAbc.naturalRadical (a * b * (a + b)) : ℝ) + Real.log K := by
    rw [Real.log_mul hK.ne' (Real.rpow_pos_of_pos hrad_pos _).ne', Real.log_rpow hrad_pos]
    ring
  constructor
  · intro hle
    rw [← Real.log_le_log_iff hmax_pos hrhs_pos, hlog_rhs]
    have hmul : (Nat.choose (2 * r + 2) 2 : ℝ) * Real.log ((max a b : ℕ) : ℝ) ≤
        (Nat.choose (2 * r + 2) 2 : ℝ) *
          ((1 + ε) * Real.log (RationalAbc.naturalRadical (a * b * (a + b)) : ℝ) + Real.log K) := by
      linarith
    exact le_of_mul_le_mul_left hmul hCn_pos
  · intro hle
    have hlog := (Real.log_le_log_iff hmax_pos hrhs_pos).mpr hle
    rw [hlog_rhs] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hCn_pos.le
    linarith

/-- **Three-Mark Vojta Flag Inequality ↔ Rational `abc` (`docs/ThreeMarks.tex`, Theorem 1.3):**
For *every* `r : ℕ` (`n = 2 * r + 1`, `q = 3 * r + 3`) and *every* `choice : Fin r → Bool` among the
`2^r` three-mark arrangements, the arithmetic Vojta flag inequality on the Veronese locus of that
arrangement is **equivalent to the rational `abc` conjecture**. -/
theorem threeMarks_flag_ineq_iff_abc (r : ℕ) (choice : Fin r → Bool) :
    ThreeMarksVojtaConjecture r choice ↔ RationalAbcConjecture := by
  have hCn_pos : (0 : ℝ) < (Nat.choose (2 * r + 2) 2 : ℝ) :=
    by exact_mod_cast choose_two_r_add_two_pos r
  constructor
  · intro hvojta ε hε
    obtain ⟨C, hC⟩ := hvojta ε hε
    let K₀ : ℝ := Real.exp (C / (Nat.choose (2 * r + 2) 2 : ℝ))
    have hK₀_pos : 0 < K₀ := Real.exp_pos _
    have hC_eq : C = (Nat.choose (2 * r + 2) 2 : ℝ) * Real.log K₀ := by
      dsimp [K₀]
      rw [Real.log_exp]
      field_simp [hCn_pos.ne']
    rw [hC_eq, threeMarks_flag_ineq_at_const_iff_max_abc r choice ε hK₀_pos] at hC
    refine ⟨2 * K₀, by positivity, ?_⟩
    intro a b c ha hb hab hs
    subst hs
    have hmax := hC a b ha hb hab
    have hc_le : ((a + b : ℕ) : ℝ) ≤ 2 * ((max a b : ℕ) : ℝ) := by
      have h1 : a ≤ max a b := le_max_left a b
      have h2 : b ≤ max a b := le_max_right a b
      exact_mod_cast (show a + b ≤ 2 * max a b by omega)
    linarith
  · intro habc ε hε
    obtain ⟨K, hK_pos, hK⟩ := habc ε hε
    refine ⟨(Nat.choose (2 * r + 2) 2 : ℝ) * Real.log K, ?_⟩
    rw [threeMarks_flag_ineq_at_const_iff_max_abc r choice ε hK_pos]
    intro a b ha hb hab
    have hc := hK a b (a + b) ha hb hab rfl
    have hmax_le : ((max a b : ℕ) : ℝ) ≤ ((a + b : ℕ) : ℝ) :=
      by exact_mod_cast (max_le (by omega) (by omega) : max a b ≤ a + b)
    exact le_trans hmax_le hc

/-- All `2^r` odd-dimensional three-mark arrangements across all dimensions `2 * r + 1` yield
mutually equivalent Veronese Vojta flag conjectures. -/
theorem threeMarks_all_arrangements_uniform (r₁ r₂ : ℕ)
    (choice₁ : Fin r₁ → Bool) (choice₂ : Fin r₂ → Bool) :
    ThreeMarksVojtaConjecture r₁ choice₁ ↔ ThreeMarksVojtaConjecture r₂ choice₂ := by
  rw [threeMarks_flag_ineq_iff_abc r₁ choice₁, threeMarks_flag_ineq_iff_abc r₂ choice₂]

end ArithmeticJets.ThreeMarksAbcEquivalence
