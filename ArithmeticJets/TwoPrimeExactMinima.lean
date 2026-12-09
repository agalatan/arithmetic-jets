/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ArithmeticJets
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Int.Interval
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Exact Affine Errors at Two Selected Primes (`Jet-extensions.tex` Section 5)

This module formalizes Section 5 (`\ref{wl:section}`, lines 1276–1534) of `Jet-extensions.tex`,
complementing the concrete de Weger witnesses in root `ArithmeticJets.lean` Section 6 without
duplicating declarations:

1. **Capped & Infinite-Cap Prime-Level Regularity and Width–Error Centering (§5.0):**
   - `IsCappedPrimeJetOn`, `IsCappedPrimeJet`, `IsFullPrimeJetOn`, `IsFullPrimeJet`, and
     `PrimeSetJetOn`, together with exact `padicValInt` valuation characterizations
     (`isCappedPrimeJet_iff_padicValInt`, `isFullPrimeJet_iff_padicValInt`), bounded-diameter cap
     saturation (`isFullPrimeJetOn_Icc_iff_capped`), and exact residual-width vs. centered
     affine-error equivalence (`hasResidualWidthOn_iff_exists_affineError`).
2. **Slope-Forces-Period (`Lemma 5.2`) & General Two-Prime Family (`Proposition 5.3`, §5.1):**
   - General `r`-bin Dirichlet circle pigeonhole `exists_mul_sub_round_le_inv` for any `r ≥ 2`.
   - `lemma52_slope_forces_period` (`pnD(x) - Kx` constant modulo `L / r` across `[0, c]`).
   - `prop53Witness` and `prop53_exact_minimax`: proves `min_D E_c(D) = (r - 1) * A / (2 * r)` for
     any distinct primes `p ≠ r`, `e, f ≥ 2`, `a + B * p^e = r^f`, `a > 0`, `B ≥ r`, `(a, pr) = 1`,
     and `q > a * r * (2 + (r - 1)^2 * q / c)`.
   - Instantiates Proposition 5.3 on both de Weger's triple `2 + 3^10 * 109 = 23^5`
     (`11 * 3^9 / 23`)
     and the infinite 3-adic cubing family `1 + B_e * 3^e = 2^(2 * 3^(e - 1))` (`3^(e - 1) / 4` for
     every `e ≥ 2`, via repeated-cubing Lifting-the-Exponent `padicValInt_cubingC_sub_one`).
3. **Two-Mixed-Differences Periodic Separation (`Lemma 5.4`, §5.2):**
   - `fwdStep`, mixed-difference divisibility and archimedean vanishing, coprime bi-periodicity
     collapse `eq_const_of_coprime_periods_on_Icc`, cyclic coboundary solver
     `solveCyclicCoboundary`, and `lemma54_periodic_separation` producing `D(x) = μ x + U(x) + V(x)`
     on `{0, ..., c}` with `p r μ ∈ ℤ`, `U(x) ∈ (L / (pr)) ℤ`, and `V(x) ∈ (Q / (pr)) ℤ`.
4. **Ultrametric CRT All-`ℤ` Extension & Exact Infinite-Cap `{3, 23}` Minimum
   (`Theorem 5.1`, §5.3):**
   - `extend_primeSet_to_Z`: extends any compatible finite-set `P`-jet to all of `ℤ` one site at a
     time via ultrametric nearest neighbors and the Chinese Remainder Theorem.
   - `exists_global_deWeger_full_twoPrime_witness`, `deWeger_full_twoPrime_universal_lower_bound`,
     and `theorem51_deWeger_two_prime_exact_minima`: establishes the exact minimax error
     `334748833 / 138` across all infinite-cap `{3, 23}`-jets on `ℤ` with `W(D) = 3^9 * 23^4`.
-/

@[expose] public section

namespace ArithmeticJets.TwoPrimeExactMinima

open Finset

/-! ## Section 1: Prime-Level Jet Regularity, Valuations, and Residual Width Centering -/

section PrimeLevelRegularity

/-- Capped prime-level congruence condition on a subset `S ⊆ ℤ`:
`v_p(D(x) - D(y)) ≥ (min(e, v_p(x - y)) - 1)_+` for all `x, y ∈ S`. -/
def IsCappedPrimeJetOn (p e : ℕ) (S : Set ℤ) (D : ℤ → ℤ) : Prop :=
  ∀ ⦃x : ℤ⦄, x ∈ S → ∀ ⦃y : ℤ⦄, y ∈ S → ∀ k : ℕ, 1 ≤ k → k ≤ e →
    ((p : ℤ) ^ k ∣ x - y) → ((p : ℤ) ^ (k - 1) ∣ D x - D y)

/-- Global capped prime-level jet on `ℤ` anchored at `D 0 = 0`. -/
def IsCappedPrimeJet (p e : ℕ) (D : ℤ → ℤ) : Prop :=
  D 0 = 0 ∧ ∀ x y : ℤ, ∀ k : ℕ, 1 ≤ k → k ≤ e →
    ((p : ℤ) ^ k ∣ x - y) → ((p : ℤ) ^ (k - 1) ∣ D x - D y)

/-- Infinite-cap prime-level congruence condition on `S ⊆ ℤ`, retaining every `p`-adic level. -/
def IsFullPrimeJetOn (p : ℕ) (S : Set ℤ) (D : ℤ → ℤ) : Prop :=
  ∀ ⦃x : ℤ⦄, x ∈ S → ∀ ⦃y : ℤ⦄, y ∈ S → ∀ k : ℕ, 1 ≤ k →
    ((p : ℤ) ^ k ∣ x - y) → ((p : ℤ) ^ (k - 1) ∣ D x - D y)

/-- Global infinite-cap prime-level jet on `ℤ` anchored at `D 0 = 0`. -/
def IsFullPrimeJet (p : ℕ) (D : ℤ → ℤ) : Prop :=
  D 0 = 0 ∧ ∀ x y : ℤ, ∀ k : ℕ, 1 ≤ k →
    ((p : ℤ) ^ k ∣ x - y) → ((p : ℤ) ^ (k - 1) ∣ D x - D y)

/-- Infinite-cap compatibility across a selected set of primes `P ⊆ ℕ` on `S ⊆ ℤ`. -/
def PrimeSetJetOn (P : Set ℕ) (S : Set ℤ) (D : ℤ → ℤ) : Prop :=
  ∀ p ∈ P, IsFullPrimeJetOn p S D

/-- Global infinite-cap jet across a selected set of primes `P ⊆ ℕ` anchored at `D 0 = 0`. -/
def PrimeSetJet (P : Set ℕ) (D : ℤ → ℤ) : Prop :=
  D 0 = 0 ∧ ∀ p ∈ P, IsFullPrimeJetOn p Set.univ D

lemma IsCappedPrimeJetOn.mono_cap {p e₁ e₂ : ℕ} {S : Set ℤ} {D : ℤ → ℤ}
    (h : IsCappedPrimeJetOn p e₂ S D) (hle : e₁ ≤ e₂) :
    IsCappedPrimeJetOn p e₁ S D :=
  fun _ hx _ hy k hk1 hke hd ↦ h hx hy k hk1 (hke.trans hle) hd

lemma IsCappedPrimeJetOn.mono_set {p e : ℕ} {S₁ S₂ : Set ℤ} {D : ℤ → ℤ}
    (h : IsCappedPrimeJetOn p e S₂ D) (hsub : S₁ ⊆ S₂) :
    IsCappedPrimeJetOn p e S₁ D :=
  fun _ hx _ hy k hk1 hke hd ↦ h (hsub hx) (hsub hy) k hk1 hke hd

lemma IsCappedPrimeJet.on_set {p e : ℕ} {D : ℤ → ℤ}
    (h : IsCappedPrimeJet p e D) (S : Set ℤ) :
    IsCappedPrimeJetOn p e S D :=
  fun x _ y _ k hk1 hke hd ↦ h.2 x y k hk1 hke hd

lemma IsCappedPrimeJet.mono_cap {p e₁ e₂ : ℕ} {D : ℤ → ℤ}
    (h : IsCappedPrimeJet p e₂ D) (hle : e₁ ≤ e₂) :
    IsCappedPrimeJet p e₁ D :=
  ⟨h.1, fun x y k hk1 hke hd ↦ h.2 x y k hk1 (hke.trans hle) hd⟩

lemma IsFullPrimeJetOn.to_capped {p : ℕ} (e : ℕ) {S : Set ℤ} {D : ℤ → ℤ}
    (h : IsFullPrimeJetOn p S D) :
    IsCappedPrimeJetOn p e S D :=
  fun _ hx _ hy k hk1 _ hd ↦ h hx hy k hk1 hd

lemma IsFullPrimeJetOn.mono_set {p : ℕ} {S₁ S₂ : Set ℤ} {D : ℤ → ℤ}
    (h : IsFullPrimeJetOn p S₂ D) (hsub : S₁ ⊆ S₂) :
    IsFullPrimeJetOn p S₁ D :=
  fun _ hx _ hy k hk1 hd ↦ h (hsub hx) (hsub hy) k hk1 hd

lemma IsFullPrimeJet.on_set {p : ℕ} {D : ℤ → ℤ}
    (h : IsFullPrimeJet p D) (S : Set ℤ) :
    IsFullPrimeJetOn p S D :=
  fun x _ y _ k hk1 hd ↦ h.2 x y k hk1 hd

lemma IsFullPrimeJet.to_capped {p : ℕ} (e : ℕ) {D : ℤ → ℤ}
    (h : IsFullPrimeJet p D) :
    IsCappedPrimeJet p e D :=
  ⟨h.1, fun x y k hk1 _ hd ↦ h.2 x y k hk1 hd⟩

lemma isFullPrimeJet_iff_on_univ {p : ℕ} {D : ℤ → ℤ} :
    IsFullPrimeJet p D ↔ D 0 = 0 ∧ IsFullPrimeJetOn p Set.univ D :=
  ⟨fun h ↦ ⟨h.1, h.on_set Set.univ⟩,
    fun ⟨h0, h⟩ ↦ ⟨h0, fun _ _ k hk1 hd ↦ h trivial trivial k hk1 hd⟩⟩

/-- Exact `padicValInt` valuation equivalence for `IsCappedPrimeJet` (`Jet-extensions.tex`
equation on line 1281: `v_p(D(x) - D(y)) ≥ (min(e, v_p(x - y)) - 1)_+`). -/
theorem isCappedPrimeJet_iff_padicValInt (p e : ℕ) [Fact p.Prime] (D : ℤ → ℤ) :
    IsCappedPrimeJet p e D ↔
      D 0 = 0 ∧ ∀ x y : ℤ, x ≠ y →
        ((p : ℤ) ^ (min e (padicValInt p (x - y)) - 1)) ∣ (D x - D y) := by
  constructor
  · rintro ⟨h0, hjet⟩
    refine ⟨h0, fun x y hxy ↦ ?_⟩
    set m : ℕ := min e (padicValInt p (x - y))
    by_cases hm : m = 0
    · simp [hm]
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
      have hme : m ≤ e := min_le_left _ _
      have hmv : m ≤ padicValInt p (x - y) := min_le_right _ _
      have hd : (p : ℤ) ^ m ∣ x - y :=
        (pow_dvd_pow (p : ℤ) hmv).trans (padicValInt_dvd (x - y))
      exact hjet x y m hm1 hme hd
  · rintro ⟨h0, hval⟩
    refine ⟨h0, fun x y k hk1 hke hd ↦ ?_⟩
    by_cases hxy : x = y
    · subst hxy; simp
    · have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
      have hkv : k ≤ padicValInt p (x - y) :=
        ((padicValInt_dvd_iff k (x - y)).mp hd).resolve_left hne
      have hkm : k - 1 ≤ min e (padicValInt p (x - y)) - 1 := by
        have : k ≤ min e (padicValInt p (x - y)) := le_min hke hkv
        omega
      exact (pow_dvd_pow (p : ℤ) hkm).trans (hval x y hxy)

/-- Exact `padicValInt` valuation equivalence for `IsFullPrimeJet`. -/
theorem isFullPrimeJet_iff_padicValInt (p : ℕ) [Fact p.Prime] (D : ℤ → ℤ) :
    IsFullPrimeJet p D ↔
      D 0 = 0 ∧ ∀ x y : ℤ, x ≠ y →
        ((p : ℤ) ^ (padicValInt p (x - y) - 1)) ∣ (D x - D y) := by
  constructor
  · rintro ⟨h0, hjet⟩
    refine ⟨h0, fun x y hxy ↦ ?_⟩
    set v : ℕ := padicValInt p (x - y)
    by_cases hv : v = 0
    · simp [hv]
    · exact hjet x y v (Nat.pos_of_ne_zero hv) (padicValInt_dvd (x - y))
  · rintro ⟨h0, hval⟩
    refine ⟨h0, fun x y k hk1 hd ↦ ?_⟩
    by_cases hxy : x = y
    · subst hxy; simp
    · have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
      have hkv : k ≤ padicValInt p (x - y) :=
        ((padicValInt_dvd_iff k (x - y)).mp hd).resolve_left hne
      exact (pow_dvd_pow (p : ℤ) (by omega : k - 1 ≤ padicValInt p (x - y) - 1)).trans
        (hval x y hxy)

/-- When `c < p ^ (e + 1)` and `p ≥ 2`, cap `e` on `[0, c]` already tests every `p`-adic level
that can divide a nonzero site difference `x - y` (`x, y ∈ [0, c]`). -/
theorem isFullPrimeJetOn_Icc_iff_capped {p e : ℕ} {c : ℤ} {D : ℤ → ℤ}
    (hp : 2 ≤ p) (_hc0 : 0 ≤ c) (hce : c < (p : ℤ) ^ (e + 1)) :
    IsFullPrimeJetOn p (Set.Icc 0 c) D ↔ IsCappedPrimeJetOn p e (Set.Icc 0 c) D := by
  constructor
  · exact fun h ↦ h.to_capped e
  · intro h x hx y hy k hk1 hd
    by_cases hxy : x = y
    · subst hxy; simp
    · have hke : k ≤ e := by
        by_contra hgt
        have he1 : e + 1 ≤ k := by omega
        have hd' : (p : ℤ) ^ (e + 1) ∣ x - y := (pow_dvd_pow (p : ℤ) he1).trans hd
        have hp_pos : (0 : ℤ) < (p : ℤ) ^ (e + 1) := pow_pos (by omega : (0 : ℤ) < p) _
        have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
        have hle_abs : (p : ℤ) ^ (e + 1) ≤ |x - y| :=
          Int.le_of_dvd (abs_pos.mpr hne) ((dvd_abs _ _).mpr hd')
        have habs_le : |x - y| ≤ c := by
          rw [abs_le]
          rcases hx with ⟨hx0, hxc⟩
          rcases hy with ⟨hy0, hyc⟩
          constructor <;> omega
        omega
      exact h hx hy k hk1 hke hd

/-- Residuals `D(x) - s * x` on `S` lie in `[m, m + w]` of width `w`. -/
def HasResidualWidthOn {F : Type*} [Field F] [LinearOrder F]
    (S : Set ℤ) (D : ℤ → ℤ) (s m w : F) : Prop :=
  ∀ x ∈ S, m ≤ (D x : F) - s * (x : F) ∧ (D x : F) - s * (x : F) ≤ m + w

/-- Centered uniform affine approximation `|D(x) - (s * x + t)| ≤ E` on `S`. -/
def HasAffineErrorOn {F : Type*} [Field F] [LinearOrder F]
    (S : Set ℤ) (D : ℤ → ℤ) (s t E : F) : Prop :=
  ∀ x ∈ S, |(D x : F) - (s * (x : F) + t)| ≤ E

/-- Centering an interval `[m, m + w]` at `t = m + w / 2` gives error `E = w / 2`
(`Jet-extensions.tex` lines 1290–1291). -/
lemma hasAffineErrorOn_of_hasResidualWidthOn
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {S : Set ℤ} {D : ℤ → ℤ} {s m w : F} (hw : HasResidualWidthOn S D s m w) :
    HasAffineErrorOn S D s (m + w / 2) (w / 2) := by
  intro x hx
  rcases hw x hx with ⟨hl, hu⟩
  rw [abs_le]
  constructor <;> linarith

/-- An affine fit with error `E` at intercept `t` puts residuals in `[t - E, (t - E) + 2 * E]`
of width `2 * E`. -/
lemma hasResidualWidthOn_of_hasAffineErrorOn
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {S : Set ℤ} {D : ℤ → ℤ} {s t E : F} (he : HasAffineErrorOn S D s t E) :
    HasResidualWidthOn S D s (t - E) (2 * E) := by
  intro x hx
  rcases abs_le.mp (he x hx) with ⟨hl, hu⟩
  constructor <;> linarith

/-- Exact width–error equivalence: slope `s` has residual width `w` iff it has a centered
intercept `t` with uniform error `w / 2`. -/
theorem hasResidualWidthOn_iff_exists_affineError
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (S : Set ℤ) (D : ℤ → ℤ) (s w : F) :
    (∃ m : F, HasResidualWidthOn S D s m w) ↔
      ∃ t : F, HasAffineErrorOn S D s t (w / 2) := by
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨m + w / 2, hasAffineErrorOn_of_hasResidualWidthOn hm⟩
  · rintro ⟨t, ht⟩
    refine ⟨t - w / 2, ?_⟩
    have h := hasResidualWidthOn_of_hasAffineErrorOn ht
    intro x hx
    rcases h x hx with ⟨hl, hu⟩
    constructor <;> linarith

end PrimeLevelRegularity

/-! ## Section 2: Slope-Forces-Period (`Lemma 5.2`), General Family (`Prop. 5.3`), & Cubing -/

section SlopeForcesPeriodAndGeneralFamily

/-- **General `r`-Bin Dirichlet Circle Pigeonhole (`Jet-extensions.tex` Prop. 5.3):**
For every integer modulus `r ≥ 2` and every `α` in a linearly ordered field with floor, there exist
`1 ≤ n ≤ r - 1` and `K : ℤ` such that `|(n : F) * α - (K : F)| ≤ 1 / (r : F)`. -/
theorem exists_mul_sub_round_le_inv
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [FloorRing F]
    {r : ℕ} (hr : 2 ≤ r) (α : F) :
    ∃ n : ℤ, 1 ≤ n ∧ n ≤ (r : ℤ) - 1 ∧ ∃ K : ℤ, |(n : F) * α - (K : F)| ≤ 1 / (r : F) := by
  have hr_pos_f : (0 : F) < (r : F) := by exact_mod_cast (by omega : 0 < r)
  let pt : Fin (r - 1) → F := fun i ↦ ((i.1 + 1 : ℕ) : F) * α
  by_cases hlow : ∃ i : Fin (r - 1), Int.fract (pt i) < 1 / (r : F)
  · rcases hlow with ⟨i, hi⟩
    let n : ℤ := (i.1 + 1 : ℕ)
    refine ⟨n, by omega, by omega, ⌊pt i⌋, ?_⟩
    have hn_pt : (n : F) * α = pt i := by dsimp [n, pt]; norm_cast
    rw [hn_pt, show pt i - (⌊pt i⌋ : F) = Int.fract (pt i) from rfl, abs_le]
    have h0 : 0 ≤ Int.fract (pt i) := Int.fract_nonneg (pt i)
    constructor <;> linarith
  · by_cases hhigh : ∃ i : Fin (r - 1), ((r : F) - 1) / (r : F) ≤ Int.fract (pt i)
    · rcases hhigh with ⟨i, hi⟩
      let n : ℤ := (i.1 + 1 : ℕ)
      refine ⟨n, by omega, by omega, ⌊pt i⌋ + 1, ?_⟩
      have hn_pt : (n : F) * α = pt i := by dsimp [n, pt]; norm_cast
      have hdiff : (n : F) * α - ((⌊pt i⌋ + 1 : ℤ) : F) = Int.fract (pt i) - 1 := by
        rw [hn_pt, Int.cast_add, Int.cast_one]
        change pt i - ((⌊pt i⌋ : F) + 1) = (pt i - (⌊pt i⌋ : F)) - 1
        ring
      have hsub : ((r : F) - 1) / (r : F) - 1 = -(1 / (r : F)) := by
        field_simp [hr_pos_f.ne']
        ring
      rw [hdiff, abs_le]
      have h1 : Int.fract (pt i) < 1 := Int.fract_lt_one (pt i)
      constructor <;> linarith
    · push Not at hlow hhigh
      let bucket : Fin (r - 1) → Fin (r - 2) := fun i ↦
        let b : ℤ := ⌊(r : F) * Int.fract (pt i)⌋
        ⟨(b - 1).toNat, by
          have hlo : (1 : F) ≤ (r : F) * Int.fract (pt i) := by
            have := (mul_le_mul_iff_right₀ hr_pos_f).mpr (hlow i)
            rwa [mul_one_div_cancel hr_pos_f.ne'] at this
          have hhi : (r : F) * Int.fract (pt i) < ((r - 1 : ℕ) : F) := by
            have hcast : ((r - 1 : ℕ) : F) = (r : F) - 1 := by
              rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
            rw [hcast]
            have := (mul_lt_mul_iff_right₀ hr_pos_f).mpr (hhigh i)
            rwa [mul_div_cancel₀ _ hr_pos_f.ne'] at this
          have hb1 : (1 : ℤ) ≤ b := Int.le_floor.mpr (by exact_mod_cast hlo)
          have hb2 : b < ((r - 1 : ℕ) : ℤ) := Int.floor_lt.mpr (by exact_mod_cast hhi)
          omega⟩
      have hcard : Fintype.card (Fin (r - 2)) < Fintype.card (Fin (r - 1)) := by
        simp only [Fintype.card_fin]
        omega
      obtain ⟨i, j, hij, hbeq⟩ := Fintype.exists_ne_map_eq_of_card_lt bucket hcard
      have hval_eq : (bucket i).1 = (bucket j).1 := congrArg Fin.val hbeq
      have hpair : ∀ a b : Fin (r - 1), a.1 < b.1 → (bucket a).1 = (bucket b).1 →
          ∃ n : ℤ, 1 ≤ n ∧ n ≤ (r : ℤ) - 1 ∧
            ∃ K : ℤ, |(n : F) * α - (K : F)| ≤ 1 / (r : F) := by
        intro a b hab hbuk
        let ba : ℤ := ⌊(r : F) * Int.fract (pt a)⌋
        let bb : ℤ := ⌊(r : F) * Int.fract (pt b)⌋
        have hlo_a : (1 : F) ≤ (r : F) * Int.fract (pt a) := by
          have := (mul_le_mul_iff_right₀ hr_pos_f).mpr (hlow a)
          rwa [mul_one_div_cancel hr_pos_f.ne'] at this
        have hlo_b : (1 : F) ≤ (r : F) * Int.fract (pt b) := by
          have := (mul_le_mul_iff_right₀ hr_pos_f).mpr (hlow b)
          rwa [mul_one_div_cancel hr_pos_f.ne'] at this
        have hba1 : 1 ≤ ba := Int.le_floor.mpr (by exact_mod_cast hlo_a)
        have hbb1 : 1 ≤ bb := Int.le_floor.mpr (by exact_mod_cast hlo_b)
        have hbab : ba = bb := by
          have hto : ((ba - 1).toNat : ℤ) = ((bb - 1).toNat : ℤ) := congrArg Nat.cast hbuk
          rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)] at hto
          omega
        have hfa_lo : (ba : F) ≤ (r : F) * Int.fract (pt a) := Int.floor_le _
        have hfa_hi : (r : F) * Int.fract (pt a) < (ba : F) + 1 := Int.lt_floor_add_one _
        have hfb_lo : (ba : F) ≤ (r : F) * Int.fract (pt b) := hbab ▸ Int.floor_le _
        have hfb_hi : (r : F) * Int.fract (pt b) < (ba : F) + 1 := hbab ▸ Int.lt_floor_add_one _
        let n : ℤ := (b.1 + 1 : ℕ) - (a.1 + 1 : ℕ)
        refine ⟨n, by omega, by omega, ⌊pt b⌋ - ⌊pt a⌋, ?_⟩
        have hn_pt : (n : F) * α = pt b - pt a := by
          dsimp [n, pt]
          push_cast
          ring
        have hdiff_eq : (n : F) * α - ((⌊pt b⌋ - ⌊pt a⌋ : ℤ) : F) =
            Int.fract (pt b) - Int.fract (pt a) := by
          rw [hn_pt, Int.cast_sub]
          change (pt b - pt a) - ((⌊pt b⌋ : F) - (⌊pt a⌋ : F)) =
            (pt b - (⌊pt b⌋ : F)) - (pt a - (⌊pt a⌋ : F))
          ring
        rw [hdiff_eq, abs_le]
        have hdiff_u : (r : F) * (Int.fract (pt b) - Int.fract (pt a)) < 1 := by linarith
        have hdiff_l : (-1 : F) < (r : F) * (Int.fract (pt b) - Int.fract (pt a)) := by linarith
        constructor
        · have : -(1 / (r : F)) * (r : F) ≤
              (Int.fract (pt b) - Int.fract (pt a)) * (r : F) := by
            rw [neg_mul, one_div_mul_cancel hr_pos_f.ne']
            linarith
          exact le_of_mul_le_mul_right this hr_pos_f
        · have : (Int.fract (pt b) - Int.fract (pt a)) * (r : F) ≤
              (1 / (r : F)) * (r : F) := by
            rw [one_div_mul_cancel hr_pos_f.ne']
            linarith
          exact le_of_mul_le_mul_right this hr_pos_f
      rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
      · exact hpair i j hlt hval_eq
      · exact False.elim (hij (Fin.ext heq))
      · exact hpair j i hgt hval_eq.symm

/-- Distinct primes `p ≠ r` generate coprime integer casts. -/
lemma isCoprime_cast_primes {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r) :
    IsCoprime (p : ℤ) (r : ℤ) :=
  ((Nat.coprime_primes hp hr).mpr hpr).isCoprime

/-- Any integer `1 ≤ n ≤ r - 1` is Bézout-coprime to prime `r`. -/
lemma isCoprime_of_pos_lt_prime {r : ℕ} (hr : r.Prime) {n : ℤ}
    (hn1 : 1 ≤ n) (hnr : n ≤ (r : ℤ) - 1) :
    IsCoprime n (r : ℤ) := by
  have hr_int : Prime (r : ℤ) := Nat.prime_iff_prime_int.mp hr
  apply IsCoprime.symm
  rw [hr_int.coprime_iff_not_dvd]
  intro hdvd
  have hle : (r : ℤ) ≤ n := Int.le_of_dvd (by omega) hdvd
  omega

/-- **Lemma 5.2 (`\ref{wl:period}`, `Jet-extensions.tex` lines 1314–1331):**
Suppose the caps at distinct primes `p, r` are at least `e, d ≥ 1` on `[0, c]`. Write `q = p^e`,
`A = q / p`, `L = r^d`. If `1 ≤ n`, `(n, r) = 1`, `n * q + L ≤ c`, and residual width `w` at slope
`s` satisfies `w / A + |p * n * s - K| < 1`, then `x ↦ p * n * D(x) - K * x` is constant modulo
`L / r` on `[0, c]`. -/
theorem lemma52_slope_forces_period
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {p r e d : ℕ} (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r)
    (he : 1 ≤ e) (hd : 1 ≤ d)
    {c n K : ℤ} {D : ℤ → ℤ} {s m w : F}
    (hn : 1 ≤ n) (hcop_nr : IsCoprime n (r : ℤ))
    (hfit : n * ((p : ℤ) ^ e) + (r : ℤ) ^ d ≤ c)
    (hcap_p : IsCappedPrimeJetOn p e (Set.Icc 0 c) D)
    (hcap_r : IsCappedPrimeJetOn r d (Set.Icc 0 c) D)
    (hw : HasResidualWidthOn (Set.Icc 0 c) D s m w)
    (hsmall : w / (((p : ℤ) ^ e / (p : ℤ) : ℤ) : F) +
      |(p : F) * (n : F) * s - (K : F)| < 1) :
    ∀ ⦃x : ℤ⦄, x ∈ Set.Icc 0 c → ∀ ⦃y : ℤ⦄, y ∈ Set.Icc 0 c →
      ((r : ℤ) ^ d / (r : ℤ)) ∣
        (((p : ℤ) * n * D x - K * x) - ((p : ℤ) * n * D y - K * y)) := by
  let A : ℤ := (p : ℤ) ^ (e - 1)
  let L : ℤ := (r : ℤ) ^ d
  let L' : ℤ := (r : ℤ) ^ (d - 1)
  have hp_pos : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hr_pos : (0 : ℤ) < r := by exact_mod_cast hr.pos
  have hq_eq : (p : ℤ) ^ e = (p : ℤ) * A := by
    dsimp [A]
    cases e with
    | zero => omega
    | succ k => simp [pow_succ']
  have hA_div : (p : ℤ) ^ e / (p : ℤ) = A := by
    rw [hq_eq, Int.mul_ediv_cancel_left _ hp_pos.ne']
  have hL_eq : L = (r : ℤ) * L' := by
    dsimp [L, L']
    cases d with
    | zero => omega
    | succ k => simp [pow_succ']
  have hL'_div : (r : ℤ) ^ d / (r : ℤ) = L' := by
    change L / (r : ℤ) = L'
    rw [hL_eq, Int.mul_ediv_cancel_left _ hr_pos.ne']
  rw [hL'_div]
  have hA_pos : 0 < A := pow_pos hp_pos _
  have hL_nn : 0 ≤ L := (pow_pos hr_pos d).le
  have hh_pos : 1 ≤ n * ((p : ℤ) * A) := by
    have : 1 ≤ (p : ℤ) * A := by nlinarith
    nlinarith
  have hfit' : n * ((p : ℤ) * A) + L ≤ c := by rwa [← hq_eq]
  have hcop_rp : IsCoprime (r : ℤ) (p : ℤ) := isCoprime_cast_primes hr hp hpr.symm
  have hcop : IsCoprime L (n * ((p : ℤ) * A)) := by
    dsimp [L, A]
    rw [← hq_eq]
    exact (IsCoprime.mul_right hcop_nr.symm (hcop_rp.pow_right)).pow_left
  have hL_dvd : L' ∣ L := ⟨r, by rw [hL_eq, mul_comm]⟩
  have hstep_p : ∀ x : ℤ, 0 ≤ x → x + n * ((p : ℤ) * A) ≤ c →
      A ∣ (D (x + n * ((p : ℤ) * A)) - D x) := by
    intro x hx0 hxc
    rw [← hq_eq] at hxc ⊢
    have hq_pos : 0 < (p : ℤ) ^ e := pow_pos hp_pos e
    have hnq_pos : 0 < n * (p : ℤ) ^ e := mul_pos (by omega) hq_pos
    have hx_mem : x ∈ Set.Icc 0 c := ⟨hx0, by omega⟩
    have hxh_mem : x + n * (p : ℤ) ^ e ∈ Set.Icc 0 c := ⟨by omega, hxc⟩
    exact hcap_p hxh_mem hx_mem e he le_rfl ⟨n, by ring⟩
  have hstep_r : ∀ x : ℤ, 0 ≤ x → x + L ≤ c → L' ∣ (D (x + L) - D x) := by
    intro x hx0 hxc
    have hL_pos : 0 < L := pow_pos hr_pos d
    have hx_mem : x ∈ Set.Icc 0 c := ⟨hx0, by omega⟩
    have hxL_mem : x + L ∈ Set.Icc 0 c := ⟨by omega, hxc⟩
    exact hcap_r hxL_mem hx_mem d hd le_rfl ⟨1, by dsimp [L]; ring⟩
  have herr := hasAffineErrorOn_of_hasResidualWidthOn hw
  have hsmall' :
      (2 * (w / 2)) / (A : F) + |((p : ℤ) : F) * (n : F) * s - (K : F)| < 1 := by
    rw [Int.cast_natCast]
    rw [hA_div] at hsmall
    convert hsmall using 2
    ring
  have hbase := slope_forces_period hA_pos hL_nn hh_pos hfit' hcop hL_dvd hstep_p hstep_r
    (fun x hx0 hxc ↦ herr x ⟨hx0, hxc⟩) hsmall'
  intro x hx y hy
  have hdx := hbase x hx.1 hx.2
  have hdy := hbase y hy.1 hy.2
  have hsub := dvd_sub hdx hdy
  convert hsub using 1
  ring

/-- Least nonnegative residue `u(x) = (-v * invA * x) % r` in Proposition 5.3. -/
def prop53Res (r v invA x : ℤ) : ℤ :=
  (-v * invA * x) % r

/-- Explicit two-prime capped witness `D(x) = (v * x + A * u(x)) / r` from Proposition 5.3
(`Jet-extensions.tex` line 1348). -/
def prop53Witness (r A v invA x : ℤ) : ℤ :=
  (v * x + A * prop53Res r v invA x) / r

lemma prop53Res_bounds {r : ℤ} (hr : 0 < r) (v invA x : ℤ) :
    0 ≤ prop53Res r v invA x ∧ prop53Res r v invA x ≤ r - 1 := by
  dsimp [prop53Res]
  have h0 : 0 ≤ (-v * invA * x) % r := Int.emod_nonneg _ hr.ne'
  have h1 : (-v * invA * x) % r < r := Int.emod_lt_of_pos _ hr
  omega

lemma dvd_prop53Witness_num {r A v invA : ℤ}
    (hinvA : r ∣ A * invA - 1) (x : ℤ) :
    r ∣ (v * x + A * prop53Res r v invA x) := by
  rcases hinvA with ⟨k, hk⟩
  dsimp [prop53Res]
  have hmod : (-v * invA * x) % r = (-v * invA * x) - r * ((-v * invA * x) / r) := by
    have := Int.mul_ediv_add_emod (-v * invA * x) r
    omega
  rw [hmod]
  refine ⟨-v * x * k - A * ((-v * invA * x) / r), ?_⟩
  have hA : A * invA = 1 + r * k := by linarith
  calc v * x + A * (-v * invA * x - r * ((-v * invA * x) / r))
      = v * x - (A * invA) * (v * x) - r * A * ((-v * invA * x) / r) := by ring
    _ = v * x - (1 + r * k) * (v * x) - r * A * ((-v * invA * x) / r) := by rw [hA]
    _ = r * (-v * x * k - A * ((-v * invA * x) / r)) := by ring

lemma mul_prop53Witness {r A invA : ℤ} (v : ℤ)
    (hinvA : r ∣ A * invA - 1) (x : ℤ) :
    r * prop53Witness r A v invA x = v * x + A * prop53Res r v invA x :=
  Int.mul_ediv_cancel' (dvd_prop53Witness_num hinvA x)

lemma prop53Witness_zero {r A v invA : ℤ} :
    prop53Witness r A v invA 0 = 0 := by
  simp [prop53Witness, prop53Res]

/-- `prop53Witness` satisfies global cap-`e` regularity at `p`. -/
theorem prop53Witness_isCappedPrimeJet_p
    {p r e : ℕ} (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r) (he : 1 ≤ e)
    {v invA : ℤ} (hinvA : (r : ℤ) ∣ (p : ℤ) ^ (e - 1) * invA - 1) :
    IsCappedPrimeJet p e (prop53Witness (r : ℤ) ((p : ℤ) ^ (e - 1)) v invA) := by
  refine ⟨prop53Witness_zero, fun x y k hk1 hke hxy ↦ ?_⟩
  have hcop : IsCoprime ((p : ℤ) ^ (k - 1)) (r : ℤ) :=
    (isCoprime_cast_primes hp hr hpr).pow_left
  apply hcop.dvd_of_dvd_mul_left
  have hmul : (r : ℤ) *
      (prop53Witness (r : ℤ) ((p : ℤ) ^ (e - 1)) v invA x -
        prop53Witness (r : ℤ) ((p : ℤ) ^ (e - 1)) v invA y) =
      v * (x - y) + (p : ℤ) ^ (e - 1) *
        (prop53Res (r : ℤ) v invA x - prop53Res (r : ℤ) v invA y) := by
    linarith [mul_prop53Witness v hinvA x, mul_prop53Witness v hinvA y]
  rw [hmul]
  have hd1 : (p : ℤ) ^ (k - 1) ∣ v * (x - y) :=
    dvd_mul_of_dvd_right ((pow_dvd_pow (p : ℤ) (by omega : k - 1 ≤ k)).trans hxy) v
  have hd2 : (p : ℤ) ^ (k - 1) ∣
      (p : ℤ) ^ (e - 1) * (prop53Res (r : ℤ) v invA x - prop53Res (r : ℤ) v invA y) :=
    dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) (by omega : k - 1 ≤ e - 1)) _
  exact dvd_add hd1 hd2

/-- `prop53Witness` satisfies global infinite-cap regularity at `r`. -/
theorem prop53Witness_isFullPrimeJet_r
    {r : ℕ} (hr : r.Prime) {A v invA : ℤ} (hinvA : (r : ℤ) ∣ A * invA - 1) :
    IsFullPrimeJet r (prop53Witness (r : ℤ) A v invA) := by
  refine ⟨prop53Witness_zero, fun x y k hk1 hxy ↦ ?_⟩
  have hr_dvd : (r : ℤ) ∣ x - y := by
    simpa only [pow_one] using (pow_dvd_pow (r : ℤ) hk1).trans hxy
  rcases hr_dvd with ⟨m, hm⟩
  have hres : prop53Res (r : ℤ) v invA x = prop53Res (r : ℤ) v invA y := by
    dsimp [prop53Res]
    have hx : -v * invA * x = -v * invA * y + (-v * invA * m) * (r : ℤ) := by
      have hxy' : x = y + (r : ℤ) * m := by linarith
      rw [hxy']
      ring
    rw [hx, Int.add_mul_emod_self_right]
  have hmul : (r : ℤ) * (prop53Witness (r : ℤ) A v invA x -
      prop53Witness (r : ℤ) A v invA y) = v * (x - y) := by
    have hmx := mul_prop53Witness (A := A) v hinvA x
    have hmy := mul_prop53Witness (A := A) v hinvA y
    rw [hres] at hmx
    linarith
  have hdvd : (r : ℤ) ^ k ∣
      (r : ℤ) * (prop53Witness (r : ℤ) A v invA x - prop53Witness (r : ℤ) A v invA y) := by
    rw [hmul]
    exact dvd_mul_of_dvd_right hxy v
  have hpow : (r : ℤ) ^ k = (r : ℤ) * (r : ℤ) ^ (k - 1) := by
    cases k with
    | zero => omega
    | succ t => simp [pow_succ']
  rw [hpow] at hdvd
  have hr_ne : (r : ℤ) ≠ 0 := by exact_mod_cast hr.ne_zero
  exact (mul_dvd_mul_iff_left hr_ne).mp hdvd

/-- `prop53Witness` achieves exact Wronskian `W(D) = A * L` on `(a, c = r^f)`. -/
theorem prop53Witness_wronskian
    {r f : ℕ} (hr : r.Prime) (hf : 1 ≤ f)
    {A a v invA : ℤ}
    (hav : (r : ℤ) ∣ a * v + A) (hinvA : (r : ℤ) ∣ A * invA - 1) :
    wronskian (prop53Witness (r : ℤ) A v invA) a ((r : ℤ) ^ f) =
      A * (r : ℤ) ^ (f - 1) := by
  have hr2 : (2 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr.two_le
  have hr_ne : (r : ℤ) ≠ 0 := by omega
  rcases id hav with ⟨m₁, hm₁⟩
  rcases id hinvA with ⟨m₂, hm₂⟩
  have hua : prop53Res (r : ℤ) v invA a = 1 := by
    dsimp [prop53Res]
    have hcong : -v * invA * a = 1 + (-(m₁ * invA) + m₂) * (r : ℤ) := by
      have h1 : a * v = (r : ℤ) * m₁ - A := by linarith
      have h2 : A * invA = (r : ℤ) * m₂ + 1 := by linarith
      calc -v * invA * a = -(a * v) * invA := by ring
        _ = -((r : ℤ) * m₁ - A) * invA := by rw [h1]
        _ = (A * invA) - m₁ * invA * (r : ℤ) := by ring
        _ = ((r : ℤ) * m₂ + 1) - m₁ * invA * (r : ℤ) := by rw [h2]
        _ = 1 + (-(m₁ * invA) + m₂) * (r : ℤ) := by ring
    rw [hcong, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
  have huc : prop53Res (r : ℤ) v invA ((r : ℤ) ^ f) = 0 := by
    dsimp [prop53Res]
    have hpow : (r : ℤ) ^ f = (r : ℤ) ^ (f - 1) * (r : ℤ) := by
      cases f with
      | zero => omega
      | succ t => simp [pow_succ]
    rw [hpow, show -v * invA * ((r : ℤ) ^ (f - 1) * (r : ℤ)) =
      (-v * invA * (r : ℤ) ^ (f - 1)) * (r : ℤ) by ring, Int.mul_emod_left]
  have hDa := mul_prop53Witness v hinvA a
  have hDc := mul_prop53Witness v hinvA ((r : ℤ) ^ f)
  rw [hua, mul_one] at hDa
  rw [huc, mul_zero, add_zero] at hDc
  have hc_split : (r : ℤ) ^ f = (r : ℤ) * (r : ℤ) ^ (f - 1) := by
    cases f with
    | zero => omega
    | succ t => simp [pow_succ']
  apply mul_left_cancel₀ hr_ne
  unfold wronskian
  calc (r : ℤ) * ((r : ℤ) ^ f * prop53Witness (r : ℤ) A v invA a -
          a * prop53Witness (r : ℤ) A v invA ((r : ℤ) ^ f))
      = (r : ℤ) ^ f * ((r : ℤ) * prop53Witness (r : ℤ) A v invA a) -
          a * ((r : ℤ) * prop53Witness (r : ℤ) A v invA ((r : ℤ) ^ f)) := by ring
    _ = (r : ℤ) ^ f * (v * a + A) - a * (v * (r : ℤ) ^ f) := by rw [hDa, hDc]
    _ = (r : ℤ) ^ f * A := by ring
    _ = (r : ℤ) * (A * (r : ℤ) ^ (f - 1)) := by rw [hc_split]; ring

/-- Uniform affine error bound `≤ (r - 1) * A / (2 * r)` for `prop53Witness` across all `x : ℤ`,
with exact attainment at `x = 0`. -/
theorem prop53Witness_affine_error
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {r : ℕ} (hr : r.Prime) {A v invA : ℤ}
    (hA : 0 ≤ A) (hinvA : (r : ℤ) ∣ A * invA - 1) :
    let s : F := (v : F) / (r : F)
    let t : F := ((r : F) - 1) * (A : F) / (2 * (r : F))
    let E : F := ((r : F) - 1) * (A : F) / (2 * (r : F))
    (∀ x : ℤ, |(prop53Witness (r : ℤ) A v invA x : F) - (s * (x : F) + t)| ≤ E) ∧
      |(prop53Witness (r : ℤ) A v invA 0 : F) - (s * (0 : F) + t)| = E := by
  dsimp only
  have hr_pos_z : (0 : ℤ) < (r : ℤ) := by exact_mod_cast hr.pos
  have hr_pos : (0 : F) < (r : F) := by exact_mod_cast hr_pos_z
  have hr2 : (2 : F) ≤ (r : F) := by exact_mod_cast hr.two_le
  have hA_nn : (0 : F) ≤ (A : F) := by exact_mod_cast hA
  constructor
  · intro x
    have hmul : (r : F) * (prop53Witness (r : ℤ) A v invA x : F) =
        (v : F) * (x : F) + (A : F) * (prop53Res (r : ℤ) v invA x : F) := by
      exact_mod_cast mul_prop53Witness v hinvA x
    obtain ⟨hul, huu⟩ := prop53Res_bounds hr_pos_z v invA x
    have hul' : (0 : F) ≤ (prop53Res (r : ℤ) v invA x : F) := by exact_mod_cast hul
    have huu' : (prop53Res (r : ℤ) v invA x : F) ≤ (r : F) - 1 := by exact_mod_cast huu
    have hident : (prop53Witness (r : ℤ) A v invA x : F) -
        ((v : F) / (r : F) * (x : F) + ((r : F) - 1) * (A : F) / (2 * (r : F))) =
        ((A : F) / (r : F)) * ((prop53Res (r : ℤ) v invA x : F) - ((r : F) - 1) / 2) := by
      apply mul_left_cancel₀ hr_pos.ne'
      field_simp [hr_pos.ne']
      linarith
    have hAr_nn : (0 : F) ≤ (A : F) / (r : F) := div_nonneg hA_nn hr_pos.le
    have hE_eq : ((r : F) - 1) * (A : F) / (2 * (r : F)) =
        ((A : F) / (r : F)) * (((r : F) - 1) / 2) := by ring
    rw [hident, hE_eq, abs_le]
    constructor
    · nlinarith
    · nlinarith
  · rw [prop53Witness_zero]
    have hE_nn : (0 : F) ≤ ((r : F) - 1) * (A : F) / (2 * (r : F)) :=
      div_nonneg (mul_nonneg (by linarith) hA_nn) (by linarith)
    simp only [Int.cast_zero, mul_zero, zero_add, zero_sub, abs_neg]
    exact abs_of_nonneg hE_nn

/-- Existence of a global `{p, r}` witness achieving `(r - 1) * A / (2 * r)` in Proposition 5.3. -/
theorem exists_prop53_witness
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {p r e f : ℕ} (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r)
    (he : 1 ≤ e) (hf : 1 ≤ f) {a : ℤ} (hcop_ar : IsCoprime a (r : ℤ)) :
    ∃ (D : ℤ → ℤ) (s t : F),
      IsCappedPrimeJet p e D ∧
      IsFullPrimeJet r D ∧
      wronskian D a ((r : ℤ) ^ f) = (p : ℤ) ^ (e - 1) * (r : ℤ) ^ (f - 1) ∧
      HasAffineErrorOn Set.univ D s t
        (((r : F) - 1) * (((p : ℤ) ^ (e - 1) : ℤ) : F) / (2 * (r : F))) ∧
      |(D 0 : F) - (s * (0 : F) + t)| =
        ((r : F) - 1) * (((p : ℤ) ^ (e - 1) : ℤ) : F) / (2 * (r : F)) := by
  let A : ℤ := (p : ℤ) ^ (e - 1)
  have hcop_Ar : IsCoprime A (r : ℤ) := (isCoprime_cast_primes hp hr hpr).pow_left
  rcases hcop_ar with ⟨inv_a, k_a, hka⟩
  rcases hcop_Ar with ⟨inv_A, k_A, hkA⟩
  let v : ℤ := -(A * inv_a)
  have hav : (r : ℤ) ∣ a * v + A := ⟨A * k_a, by
    dsimp [v]
    linear_combination -A * hka⟩
  have hinvA : (r : ℤ) ∣ A * inv_A - 1 := ⟨-k_A, by linear_combination hkA⟩
  have hA_nn : 0 ≤ A := (pow_pos (by exact_mod_cast hp.pos) _).le
  obtain ⟨herr, hatt0⟩ := prop53Witness_affine_error (F := F) hr hA_nn hinvA
  refine ⟨prop53Witness (r : ℤ) A v inv_A, (v : F) / (r : F),
    ((r : F) - 1) * (A : F) / (2 * (r : F)),
    prop53Witness_isCappedPrimeJet_p hp hr hpr he hinvA,
    prop53Witness_isFullPrimeJet_r hr hinvA,
    prop53Witness_wronskian hr hf hav hinvA,
    fun x _ ↦ herr x, hatt0⟩

/-- In Proposition 5.3, `a + B * q = r^f` with `a > 0` and `B ≥ r` automatically forces `q < L`
and `n * q + L ≤ c` for every `1 ≤ n ≤ r - 1` (`Jet-extensions.tex` line 1361). -/
lemma prop53_q_lt_L_and_fit
    {r f : ℕ} (hr : r.Prime) (hf : 1 ≤ f)
    {a B q n : ℤ} (ha : 0 < a) (hq : 0 < q) (hB : (r : ℤ) ≤ B)
    (habc : a + B * q = (r : ℤ) ^ f) (hn : n ≤ (r : ℤ) - 1) :
    q < (r : ℤ) ^ (f - 1) ∧ n * q + (r : ℤ) ^ (f - 1) ≤ (r : ℤ) ^ f := by
  have hr_pos : (0 : ℤ) < (r : ℤ) := by exact_mod_cast hr.pos
  have hc_split : (r : ℤ) ^ f = (r : ℤ) * (r : ℤ) ^ (f - 1) := by
    cases f with
    | zero => omega
    | succ t => simp [pow_succ']
  have hmul_lt : (r : ℤ) * q < (r : ℤ) * (r : ℤ) ^ (f - 1) := by
    have hBq : (r : ℤ) * q ≤ B * q := mul_le_mul_of_nonneg_right hB hq.le
    linarith
  have hqL : q < (r : ℤ) ^ (f - 1) := lt_of_mul_lt_mul_left hmul_lt hr_pos.le
  refine ⟨hqL, ?_⟩
  have h1 : n * q ≤ ((r : ℤ) - 1) * q := mul_le_mul_of_nonneg_right hn hq.le
  have h2 : ((r : ℤ) - 1) * q ≤ ((r : ℤ) - 1) * (r : ℤ) ^ (f - 1) :=
    mul_le_mul_of_nonneg_left hqL.le (by omega)
  linarith

/-- In Proposition 5.3, `a + B * q = r^f` (`f ≥ 1`) and `IsCoprime a r` automatically imply
`IsCoprime B r`. -/
lemma prop53_isCoprime_B_r
    {r f : ℕ} (hr : r.Prime) (hf : 1 ≤ f)
    {a B q : ℤ} (habc : a + B * q = (r : ℤ) ^ f) (hcop_ar : IsCoprime a (r : ℤ)) :
    IsCoprime B (r : ℤ) := by
  have hr_int : Prime (r : ℤ) := Nat.prime_iff_prime_int.mp hr
  apply IsCoprime.symm
  rw [hr_int.coprime_iff_not_dvd]
  intro hdvd_B
  have hdvd_c : (r : ℤ) ∣ (r : ℤ) ^ f := dvd_pow_self _ (by omega : f ≠ 0)
  have hdvd_a : (r : ℤ) ∣ a := by
    have ha_eq : a = (r : ℤ) ^ f - B * q := by linarith
    rw [ha_eq]
    exact dvd_sub hdvd_c (dvd_mul_of_dvd_left hdvd_B q)
  exact hr_int.not_isUnit (hcop_ar.isUnit_of_dvd' (dvd_trans hdvd_a (dvd_refl a)) (dvd_refl _))

/-- If `z * q` has absolute value strictly smaller than `q > 0`, then `z = 0`. -/
lemma eq_zero_of_abs_mul_lt
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {z q : ℤ} (hq : 0 < q) (h : |((z * q : ℤ) : F)| < (q : F)) :
    z = 0 := by
  have hq_f : (0 : F) < (q : F) := by exact_mod_cast hq
  rw [Int.cast_mul, abs_mul, abs_of_pos hq_f] at h
  have hz_lt : |(z : F)| < 1 :=
    (mul_lt_mul_iff_left₀ hq_f).mp (by linarith : |(z : F)| * (q : F) < 1 * (q : F))
  rcases abs_lt.mp hz_lt with ⟨hl, hu⟩
  have hlz : (-1 : ℤ) < z := by exact_mod_cast hl
  have huz : z < 1 := by exact_mod_cast hu
  omega

/-- Pure-integer reformulation of the size condition `q > a * r * (2 + (r - 1)^2 * q / c)`
in Proposition 5.3. -/
lemma prop53_size_cond_iff_int
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {a r q c : ℤ} (hc : 0 < c) :
    (a : F) * (r : F) * (2 + ((r : F) - 1) ^ 2 * (q : F) / (c : F)) < (q : F) ↔
      a * r * (2 * c + (r - 1) ^ 2 * q) < c * q := by
  have hc_f : (0 : F) < (c : F) := by exact_mod_cast hc
  have hrew : (c : F) * ((a : F) * (r : F) * (2 + ((r : F) - 1) ^ 2 * (q : F) / (c : F))) =
      ((a * r * (2 * c + (r - 1) ^ 2 * q) : ℤ) : F) := by
    push_cast
    field_simp [hc_f.ne']
  constructor
  · intro h
    have hmul := (mul_lt_mul_iff_right₀ hc_f).mpr h
    rw [hrew] at hmul
    have hcq : (c : F) * (q : F) = ((c * q : ℤ) : F) := by push_cast; rfl
    rw [hcq] at hmul
    exact_mod_cast hmul
  · intro h
    have hf : ((a * r * (2 * c + (r - 1) ^ 2 * q) : ℤ) : F) < ((c * q : ℤ) : F) := by
      exact_mod_cast h
    rw [← hrew, Int.cast_mul] at hf
    exact (mul_lt_mul_iff_right₀ hc_f).mp hf

/-- **Proposition 5.3 Universal Lower Bound (`\ref{wl:family}`, `Jet-extensions.tex`
lines 1333–1375):**
Under `q = p^e`, `A = q / p`, `c = r^f`, `L = c / r` (`p ≠ r` primes, `e, f ≥ 2`),
`a + B * q = c`, `a > 0`, `B ≥ r`, `(a, p * r) = 1`, and `q > a * r * (2 + (r - 1)^2 * q / c)`,
every `D : ℤ → ℤ` with `D 0 = 0`, caps `(e, f)` at `(p, r)` on `[0, c]`, and `W(D) = A * L`
incurs uniform affine error `E ≥ (r - 1) * A / (2 * r)` on `[0, c]`. -/
theorem prop53_universal_lower_bound
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [FloorRing F]
    {p r e f : ℕ} (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r)
    (he : 2 ≤ e) (hf : 2 ≤ f)
    {a B : ℤ} (ha : 0 < a) (hB : (r : ℤ) ≤ B)
    (habc : a + B * (p : ℤ) ^ e = (r : ℤ) ^ f)
    (hcop_ar : IsCoprime a (r : ℤ))
    (hsize : (a : F) * (r : F) *
      (2 + ((r : F) - 1) ^ 2 * (((p : ℤ) ^ e : ℤ) : F) / (((r : ℤ) ^ f : ℤ) : F)) <
        (((p : ℤ) ^ e : ℤ) : F))
    {D : ℤ → ℤ} (hD0 : D 0 = 0)
    (hcap_p : IsCappedPrimeJetOn p e (Set.Icc 0 ((r : ℤ) ^ f)) D)
    (hcap_r : IsCappedPrimeJetOn r f (Set.Icc 0 ((r : ℤ) ^ f)) D)
    (hwron : wronskian D a ((r : ℤ) ^ f) = (p : ℤ) ^ (e - 1) * (r : ℤ) ^ (f - 1))
    {s t E : F} (herr : HasAffineErrorOn (Set.Icc 0 ((r : ℤ) ^ f)) D s t E) :
    ((r : F) - 1) * (((p : ℤ) ^ (e - 1) : ℤ) : F) / (2 * (r : F)) ≤ E := by
  by_contra hlt
  push Not at hlt
  let q : ℤ := (p : ℤ) ^ e
  let A : ℤ := (p : ℤ) ^ (e - 1)
  let c : ℤ := (r : ℤ) ^ f
  let L : ℤ := (r : ℤ) ^ (f - 1)
  let w : F := 2 * E
  have hp_pos : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hr_pos : (0 : ℤ) < r := by exact_mod_cast hr.pos
  have hp_f : (0 : F) < (p : F) := by exact_mod_cast hp_pos
  have hr_f : (0 : F) < (r : F) := by exact_mod_cast hr_pos
  have hq_pos : 0 < q := pow_pos hp_pos e
  have hA_pos : 0 < A := pow_pos hp_pos (e - 1)
  have hc_pos : 0 < c := pow_pos hr_pos f
  have hL_pos : 0 < L := pow_pos hr_pos (f - 1)
  have hq_f : (0 : F) < (q : F) := by exact_mod_cast hq_pos
  have hA_f : (0 : F) < (A : F) := by exact_mod_cast hA_pos
  have hc_f : (0 : F) < (c : F) := by exact_mod_cast hc_pos
  have hq_eq : q = (p : ℤ) * A := by
    dsimp [q, A]
    cases e with
    | zero => omega
    | succ k => simp [pow_succ']
  have hc_eq : c = (r : ℤ) * L := by
    dsimp [c, L]
    cases f with
    | zero => omega
    | succ k => simp [pow_succ']
  have h0_mem : (0 : ℤ) ∈ Set.Icc 0 c := ⟨le_rfl, hc_pos.le⟩
  have hc_mem : c ∈ Set.Icc 0 c := ⟨hc_pos.le, le_rfl⟩
  have ha_le_c : a ≤ c := by
    have hBq : 0 < B * q := mul_pos (by omega) hq_pos
    dsimp [c]; dsimp [q] at hBq; omega
  have ha_mem : a ∈ Set.Icc 0 c := ⟨ha.le, ha_le_c⟩
  have hE_nn : 0 ≤ E := (abs_nonneg _).trans (herr 0 h0_mem)
  -- 1. `D c = L * v` and `r * D a = A + a * v`:
  have hL_dvd_Dc : L ∣ D c := by
    have := hcap_r hc_mem h0_mem f (by omega) le_rfl ⟨1, by dsimp [c]; ring⟩
    simpa [L, hD0] using this
  rcases hL_dvd_Dc with ⟨v, hDc⟩
  have hrDa : (r : ℤ) * D a = A + a * v := by
    have hw : c * D a - a * D c = A * L := hwron
    rw [hDc, hc_eq] at hw
    apply mul_left_cancel₀ hL_pos.ne'
    linarith
  -- 2. Endpoint slope inequality `|r * s - v| ≤ r * w / c`:
  have he0 := herr 0 h0_mem
  have hec := herr c hc_mem
  rw [hD0] at he0
  rw [hDc] at hec
  rcases abs_le.mp he0 with ⟨he0l, he0u⟩
  rcases abs_le.mp hec with ⟨hecl, hecu⟩
  have hcs_abs : |(c : F) * s - ((L * v : ℤ) : F)| ≤ w := by
    rw [abs_le]
    dsimp [w]
    norm_num at he0l he0u
    constructor <;> linarith
  have hrs_abs : |(r : F) * s - (v : F)| ≤ (r : F) * w / (c : F) := by
    have hL_f : (0 : F) < (L : F) := by exact_mod_cast hL_pos
    have hc_f_eq : (c : F) = (r : F) * (L : F) := by exact_mod_cast hc_eq
    have hrew1 : (c : F) * s - ((L * v : ℤ) : F) = (L : F) * ((r : F) * s - (v : F)) := by
      rw [hc_f_eq, Int.cast_mul]; ring
    rw [hrew1, abs_mul, abs_of_pos hL_f] at hcs_abs
    have hrew2 : (r : F) * w / (c : F) = w / (L : F) := by
      rw [hc_f_eq]
      field_simp [hr_f.ne', hL_f.ne']
    rw [hrew2, le_div_iff₀ hL_f]
    linarith
  -- 3. Dirichlet circle pigeonhole at denominator `r`:
  obtain ⟨n, hn1, hnr, K, hK⟩ := exists_mul_sub_round_le_inv hr.two_le ((p : F) * s)
  have hK' : |(p : F) * (n : F) * s - (K : F)| ≤ 1 / (r : F) := by
    have hmul_assoc : (n : F) * ((p : F) * s) = (p : F) * (n : F) * s := by ring
    rwa [← hmul_assoc]
  -- 4. Apply Lemma 5.2 with `d = f - 1`:
  obtain ⟨_, hfit_L⟩ := prop53_q_lt_L_and_fit hr (by omega : 1 ≤ f) ha hq_pos hB habc hnr
  have hcop_nr : IsCoprime n (r : ℤ) := isCoprime_of_pos_lt_prime hr hn1 hnr
  have hw_lt : w < ((r : F) - 1) * (A : F) / (r : F) := by
    dsimp [w]
    have h1 : 2 * (((r : F) - 1) * (A : F) / (2 * (r : F))) =
        ((r : F) - 1) * (A : F) / (r : F) := by
      field_simp [hr_f.ne']
    linarith
  have hwA_lt : w / (A : F) + |(p : F) * (n : F) * s - (K : F)| < 1 := by
    have hwA : w / (A : F) < ((r : F) - 1) / (r : F) := by
      rw [div_lt_div_iff₀ hA_f hr_f]
      have := (lt_div_iff₀ hr_f).mp hw_lt
      linarith
    have hsum1 : ((r : F) - 1) / (r : F) + 1 / (r : F) = 1 := by
      field_simp [hr_f.ne']
      ring
    linarith
  have hA_div_eq : ((p : ℤ) ^ e / (p : ℤ) : ℤ) = A := by
    change q / (p : ℤ) = A
    rw [hq_eq, Int.mul_ediv_cancel_left _ hp_pos.ne']
  have hsmall_lem : w / (((p : ℤ) ^ e / (p : ℤ) : ℤ) : F) +
      |(p : F) * (n : F) * s - (K : F)| < 1 := by
    rwa [hA_div_eq]
  have hmod_lem := lemma52_slope_forces_period hp hr hpr (by omega : 1 ≤ e) (by omega : 1 ≤ f - 1)
    hn1 hcop_nr hfit_L hcap_p (hcap_r.mono_cap (by omega : f - 1 ≤ f))
    (hasResidualWidthOn_of_hasAffineErrorOn herr) hsmall_lem ha_mem h0_mem
  have hL_div_r : (r : ℤ) ^ (f - 1) / (r : ℤ) = (r : ℤ) ^ (f - 2) := by
    have hsplit2 : (r : ℤ) ^ (f - 1) = (r : ℤ) * (r : ℤ) ^ (f - 2) := by
      rcases Nat.exists_eq_add_of_le hf with ⟨t, rfl⟩
      have h1 : 2 + t - 1 = t + 1 := by omega
      have h2 : 2 + t - 2 = t := by omega
      rw [h1, h2, pow_succ']
    rw [hsplit2, Int.mul_ediv_cancel_left _ hr_pos.ne']
  rw [hL_div_r, hD0] at hmod_lem
  have hmod_a : (r : ℤ) ^ (f - 2) ∣ ((p : ℤ) * n * D a - K * a) := by
    simpa using hmod_lem
  rcases hmod_a with ⟨j, hj⟩
  -- 5. Multiply by `r` to obtain `n * q - a * J = j * L`:
  have hL_split2 : (r : ℤ) * (r : ℤ) ^ (f - 2) = L := by
    dsimp [L]
    rcases Nat.exists_eq_add_of_le hf with ⟨t, rfl⟩
    have h1 : 2 + t - 1 = t + 1 := by omega
    have h2 : 2 + t - 2 = t := by omega
    rw [h1, h2, pow_succ']
  let J : ℤ := (r : ℤ) * K - (p : ℤ) * n * v
  have hj_eq : n * q - a * J = j * L := by
    dsimp [J]
    calc n * q - a * ((r : ℤ) * K - (p : ℤ) * n * v)
        = (p : ℤ) * n * (A + a * v) - (r : ℤ) * K * a := by rw [hq_eq]; ring
      _ = (p : ℤ) * n * ((r : ℤ) * D a) - (r : ℤ) * K * a := by rw [← hrDa]
      _ = (r : ℤ) * ((p : ℤ) * n * D a - K * a) := by ring
      _ = (r : ℤ) * ((r : ℤ) ^ (f - 2) * j) := by rw [hj]
      _ = j * L := by rw [← mul_assoc, hL_split2, mul_comm]
  -- 6. Bound `|(J : F)| < 1 + (r - 1)^2 * q / c`:
  have hJ_cast : (J : F) = (r : F) * ((K : F) - (p : F) * (n : F) * s) +
      (p : F) * (n : F) * ((r : F) * s - (v : F)) := by
    dsimp [J]; push_cast; ring
  have hn_pos_f : (0 : F) < (n : F) := by exact_mod_cast (by omega : (0 : ℤ) < n)
  have hn_le_f : (n : F) ≤ (r : F) - 1 := by exact_mod_cast hnr
  have hJ_abs : |(J : F)| < 1 + ((r : F) - 1) ^ 2 * (q : F) / (c : F) := by
    have ht1 : |(r : F) * ((K : F) - (p : F) * (n : F) * s)| ≤ 1 := by
      rw [abs_mul, abs_of_pos hr_f, abs_sub_comm]
      have := mul_le_mul_of_nonneg_left hK' hr_f.le
      rwa [mul_one_div_cancel hr_f.ne'] at this
    have ht2 : |(p : F) * (n : F) * ((r : F) * s - (v : F))| <
        ((r : F) - 1) ^ 2 * (q : F) / (c : F) := by
      rw [abs_mul, abs_mul, abs_of_pos hp_f, abs_of_pos hn_pos_f]
      have h1 : (p : F) * (n : F) * |(r : F) * s - (v : F)| ≤
          (p : F) * (n : F) * ((r : F) * w / (c : F)) :=
        mul_le_mul_of_nonneg_left hrs_abs (mul_pos hp_f hn_pos_f).le
      have h2 : (p : F) * (n : F) * ((r : F) * w / (c : F)) <
          (p : F) * (n : F) * ((r : F) * (((r : F) - 1) * (A : F) / (r : F)) / (c : F)) := by
        apply mul_lt_mul_of_pos_left _ (mul_pos hp_f hn_pos_f)
        exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hw_lt hr_f) hc_f
      have h3 : (p : F) * (n : F) *
          ((r : F) * (((r : F) - 1) * (A : F) / (r : F)) / (c : F)) ≤
          ((r : F) - 1) ^ 2 * (q : F) / (c : F) := by
        have hq_cast : (q : F) = (p : F) * (A : F) := by exact_mod_cast hq_eq
        have hcancel : (r : F) * (((r : F) - 1) * (A : F) / (r : F)) =
            ((r : F) - 1) * (A : F) := mul_div_cancel₀ _ hr_f.ne'
        rw [hcancel, hq_cast]
        have hnum : (p : F) * (n : F) * (((r : F) - 1) * (A : F)) ≤
            ((r : F) - 1) ^ 2 * ((p : F) * (A : F)) := by
          have hr1_nn : (0 : F) ≤ (r : F) - 1 := by linarith [hn_pos_f, hn_le_f]
          have hfac_nn : (0 : F) ≤ (p : F) * (A : F) * ((r : F) - 1) :=
            mul_nonneg (mul_nonneg hp_f.le hA_f.le) hr1_nn
          have hmul_n := mul_le_mul_of_nonneg_right hn_le_f hfac_nn
          linarith
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right hnum hc_f.le
      exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)
    rw [hJ_cast]
    exact lt_of_le_of_lt (abs_add_le _ _) (by linarith)
  -- 7. Deduce `a * |J| < q / r` and `|(j : F)| < r`:
  have ha_f : (0 : F) < (a : F) := by exact_mod_cast ha
  have haJ_lt : (a : F) * |(J : F)| < (q : F) / (r : F) := by
    have hqr : (a : F) * (2 + ((r : F) - 1) ^ 2 * (q : F) / (c : F)) < (q : F) / (r : F) := by
      rw [lt_div_iff₀ hr_f]
      linarith
    have hstep : (a : F) * |(J : F)| <
        (a : F) * (1 + ((r : F) - 1) ^ 2 * (q : F) / (c : F)) :=
      mul_lt_mul_of_pos_left hJ_abs ha_f
    linarith
  have hj_lt_r : |(j : F)| < (r : F) := by
    have hL_f : (0 : F) < (L : F) := by exact_mod_cast hL_pos
    obtain ⟨hqL, _⟩ := prop53_q_lt_L_and_fit hr (by omega : 1 ≤ f) ha hq_pos hB habc hnr
    have hqL_f : (q : F) < (L : F) := by exact_mod_cast hqL
    have hjL_cast : (j : F) * (L : F) = (n : F) * (q : F) - (a : F) * (J : F) := by
      exact_mod_cast hj_eq.symm
    have hjL_abs : |(j : F)| * (L : F) < (r : F) * (L : F) := by
      have h1 : |(j : F) * (L : F)| ≤ |(n : F) * (q : F)| + |(a : F) * (J : F)| := by
        rw [hjL_cast]
        exact abs_sub _ _
      rw [abs_mul, abs_of_pos hL_f, abs_mul, abs_of_pos hn_pos_f, abs_of_pos hq_f,
        abs_mul, abs_of_pos ha_f] at h1
      have h2 : (n : F) * (q : F) ≤ ((r : F) - 1) * (q : F) :=
        mul_le_mul_of_nonneg_right hn_le_f hq_f.le
      have h3 : (q : F) / (r : F) ≤ (q : F) := by
        have hr1 : (1 : F) ≤ (r : F) := by exact_mod_cast (by omega : 1 ≤ r)
        exact div_le_self hq_f.le hr1
      have h4 : (r : F) * (q : F) < (r : F) * (L : F) :=
        mul_lt_mul_of_pos_left hqL_f hr_f
      linarith
    exact lt_of_mul_lt_mul_right hjL_abs hL_f.le
  -- 8. Multiply `n * q - a * J = j * L` by `r` using `r * L = a + B * q`:
  have hrn_Bj : ((r : ℤ) * n - B * j) * q = a * ((r : ℤ) * J + j) := by
    have hrL : (r : ℤ) * L = a + B * q := by rw [← hc_eq]; exact habc.symm
    calc ((r : ℤ) * n - B * j) * q
        = (r : ℤ) * (n * q) - B * q * j := by ring
      _ = (r : ℤ) * (j * L + a * J) - B * q * j := by
          have : n * q = j * L + a * J := by linarith
          rw [this]
      _ = j * ((r : ℤ) * L) + a * (r : ℤ) * J - B * q * j := by ring
      _ = j * (a + B * q) + a * (r : ℤ) * J - B * q * j := by rw [hrL]
      _ = a * ((r : ℤ) * J + j) := by ring
  have habs_rhs : |((a * ((r : ℤ) * J + j) : ℤ) : F)| < (q : F) := by
    rw [Int.cast_mul, abs_mul, abs_of_pos ha_f]
    have hcast_rj : (((r : ℤ) * J + j : ℤ) : F) = (r : F) * (J : F) + (j : F) := by
      push_cast; rfl
    rw [hcast_rj]
    have h1 : |(r : F) * (J : F) + (j : F)| ≤ (r : F) * |(J : F)| + |(j : F)| := by
      have := abs_add_le ((r : F) * (J : F)) (j : F)
      rwa [abs_mul, abs_of_pos hr_f] at this
    have h2 : (r : F) * |(J : F)| + |(j : F)| <
        (r : F) * (2 + ((r : F) - 1) ^ 2 * (q : F) / (c : F)) := by
      have := mul_lt_mul_of_pos_left hJ_abs hr_f
      linarith
    have h3 : (a : F) * |(r : F) * (J : F) + (j : F)| <
        (a : F) * ((r : F) * (2 + ((r : F) - 1) ^ 2 * (q : F) / (c : F))) :=
      mul_lt_mul_of_pos_left (lt_of_le_of_lt h1 h2) ha_f
    rw [← mul_assoc] at h3
    exact lt_trans h3 hsize
  have hzero : (r : ℤ) * n - B * j = 0 :=
    eq_zero_of_abs_mul_lt hq_pos (hrn_Bj ▸ habs_rhs)
  -- 9. `r * n = B * j` with `(B, r) = 1` forces `B ∣ n`, contradicting `1 ≤ n < r ≤ B`:
  have hcop_Br : IsCoprime B (r : ℤ) := prop53_isCoprime_B_r hr (by omega : 1 ≤ f) habc hcop_ar
  have hB_dvd_rn : B ∣ (r : ℤ) * n := ⟨j, by linarith⟩
  have hB_dvd_n : B ∣ n := hcop_Br.dvd_of_dvd_mul_left hB_dvd_rn
  have hB_le_n : B ≤ n := Int.le_of_dvd (by omega) hB_dvd_n
  omega

/-- **Proposition 5.3 Master Minimax Theorem (`\ref{wl:family}`, `Jet-extensions.tex`
lines 1333–1342):**
Packages both the explicit global witness achieving `(r - 1) * A / (2 * r)` and the matching
universal lower bound across all admissible two-prime capped maps on `[0, r^f]`. -/
theorem prop53_exact_minimax
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [FloorRing F]
    {p r e f : ℕ} (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r)
    (he : 2 ≤ e) (hf : 2 ≤ f)
    {a B : ℤ} (ha : 0 < a) (hB : (r : ℤ) ≤ B)
    (habc : a + B * (p : ℤ) ^ e = (r : ℤ) ^ f)
    (hcop_ar : IsCoprime a (r : ℤ))
    (hsize : a * (r : ℤ) *
      (2 * (r : ℤ) ^ f + ((r : ℤ) - 1) ^ 2 * (p : ℤ) ^ e) <
        (r : ℤ) ^ f * (p : ℤ) ^ e) :
    let E_opt : F := ((r : F) - 1) * (((p : ℤ) ^ (e - 1) : ℤ) : F) / (2 * (r : F))
    (∃ (D : ℤ → ℤ) (s t : F),
      IsCappedPrimeJet p e D ∧
      IsCappedPrimeJet r f D ∧
      wronskian D a ((r : ℤ) ^ f) = (p : ℤ) ^ (e - 1) * (r : ℤ) ^ (f - 1) ∧
      HasAffineErrorOn (Set.Icc 0 ((r : ℤ) ^ f)) D s t E_opt ∧
      |(D 0 : F) - (s * (0 : F) + t)| = E_opt) ∧
    (∀ (D : ℤ → ℤ), D 0 = 0 →
      IsCappedPrimeJetOn p e (Set.Icc 0 ((r : ℤ) ^ f)) D →
      IsCappedPrimeJetOn r f (Set.Icc 0 ((r : ℤ) ^ f)) D →
      wronskian D a ((r : ℤ) ^ f) = (p : ℤ) ^ (e - 1) * (r : ℤ) ^ (f - 1) →
      ∀ (s t E : F), HasAffineErrorOn (Set.Icc 0 ((r : ℤ) ^ f)) D s t E →
      E_opt ≤ E) := by
  dsimp only
  have hr_pos : (0 : ℤ) < r := by exact_mod_cast hr.pos
  have hc_pos : 0 < (r : ℤ) ^ f := pow_pos hr_pos f
  have hsize_f := (prop53_size_cond_iff_int (F := F) hc_pos).mpr hsize
  have hsize_f' : (a : F) * (r : F) *
      (2 + ((r : F) - 1) ^ 2 * (((p : ℤ) ^ e : ℤ) : F) / (((r : ℤ) ^ f : ℤ) : F)) <
        (((p : ℤ) ^ e : ℤ) : F) := by
    simpa only [Int.cast_natCast] using hsize_f
  constructor
  · obtain ⟨D, s, t, hpD, hrD, hw, herr, hatt0⟩ :=
      exists_prop53_witness (F := F) (e := e) (f := f) hp hr hpr (by omega) (by omega) hcop_ar
    exact ⟨D, s, t, hpD, hrD.to_capped f, hw,
      fun x hx ↦ herr x trivial, hatt0⟩
  · intro D hD0 hpD hrD hw s t E herr
    exact prop53_universal_lower_bound hp hr hpr he hf ha hB habc hcop_ar hsize_f'
      hD0 hpD hrD hw herr

/-- **Corollary (`Jet-extensions.tex` Theorem 5.1(1) & line 1377):**
Instantiating Proposition 5.3 at `(p, r, e, f, a, B) = (3, 23, 10, 5, 2, 109)` (`2 + 3^10 * 109 =
23^5`) immediately yields exact cap-`(10, 5)` minimum `11 * 3^9 / 23 = 216513 / 23`. -/
theorem deWeger_cap10_5_from_prop53
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [FloorRing F] :
    (∃ (D : ℤ → ℤ) (s t : F),
      IsCappedPrimeJet 3 10 D ∧
      IsCappedPrimeJet 23 5 D ∧
      wronskian D 2 (23 ^ 5) = 3 ^ 9 * 23 ^ 4 ∧
      HasAffineErrorOn (Set.Icc 0 (23 ^ 5)) D s t ((216513 : F) / 23)) ∧
    (∀ (D : ℤ → ℤ), D 0 = 0 →
      IsCappedPrimeJetOn 3 10 (Set.Icc 0 (23 ^ 5)) D →
      IsCappedPrimeJetOn 23 5 (Set.Icc 0 (23 ^ 5)) D →
      wronskian D 2 (23 ^ 5) = 3 ^ 9 * 23 ^ 4 →
      ∀ (s t E : F), HasAffineErrorOn (Set.Icc 0 (23 ^ 5)) D s t E →
      (216513 : F) / 23 ≤ E) := by
  have hp3 : Nat.Prime 3 := by norm_num
  have hr23 : Nat.Prime 23 := by norm_num
  have hcop : IsCoprime (2 : ℤ) (23 : ℤ) := ⟨12, -1, by norm_num⟩
  obtain ⟨⟨D, s, t, hpD, hrD, hw, herr, _⟩, hlow⟩ :=
    prop53_exact_minimax (F := F) hp3 hr23 (by norm_num) (e := 10) (f := 5)
      (by norm_num) (by norm_num) (a := 2) (B := 109)
      (by norm_num) (by norm_num) (by norm_num) hcop (by norm_num)
  have hE : (((23 : ℕ) : F) - 1) * (((((3 : ℕ) : ℤ) ^ (10 - 1) : ℤ) : F)) /
      (2 * ((23 : ℕ) : F)) = (216513 : F) / 23 := by norm_num
  rw [hE] at herr hlow
  exact ⟨⟨D, s, t, hpD, hrD, by simpa using hw, by simpa using herr⟩,
    fun D' h0 hp' hr' hw' s' t' E' he' ↦ hlow D' h0 (by simpa using hp')
      (by simpa using hr') (by simpa using hw') s' t' E' (by simpa using he')⟩

/-! ### Infinite 3-Adic Cubing Family `1 + B_e * 3^e = 2^(2 * 3^(e - 1))` (`lines 1380–1384`) -/

/-- Dyadic exponent `f(e) = 2 * 3^(e - 1)` for the infinite 3-adic cubing family. -/
def cubingExp (e : ℕ) : ℕ :=
  2 * 3 ^ (e - 1)

/-- Right endpoint `c(e) = 2^(2 * 3^(e - 1))` of the infinite 3-adic cubing family. -/
def cubingC (e : ℕ) : ℤ :=
  (2 : ℤ) ^ cubingExp e

/-- Cofactor `B(e) = (2^(2 * 3^(e - 1)) - 1) / 3^e` of the infinite 3-adic cubing family. -/
def cubingB (e : ℕ) : ℤ :=
  (cubingC e - 1) / (3 : ℤ) ^ e

lemma cubingC_eq_four_pow {e : ℕ} :
    cubingC e = (4 : ℤ) ^ (3 ^ (e - 1)) := by
  unfold cubingC cubingExp
  rw [pow_mul]
  norm_num

/-- **Lifting-the-Exponent by Repeated Cubing (`Jet-extensions.tex` line 1382):**
For every `m : ℕ`, `4^(3^m) - 1 = 3^(m + 1) * k` for an integer `k` not divisible by `3`. -/
theorem four_pow_three_pow_sub_one_exact (m : ℕ) :
    ∃ k : ℤ, ¬ ((3 : ℤ) ∣ k) ∧ (4 : ℤ) ^ (3 ^ m) - 1 = (3 : ℤ) ^ (m + 1) * k := by
  induction m with
  | zero =>
    refine ⟨1, by norm_num, by norm_num⟩
  | succ t ih =>
    rcases ih with ⟨k, hk_ndvd, hk_eq⟩
    let factor : ℤ := 1 + (3 : ℤ) ^ (t + 1) * k + (3 : ℤ) ^ (2 * t + 1) * k ^ 2
    refine ⟨k * factor, ?_, ?_⟩
    · intro hdvd
      have hp3 : Prime (3 : ℤ) := Nat.prime_iff_prime_int.mp (by norm_num)
      rcases hp3.dvd_or_dvd hdvd with h1 | h2
      · exact hk_ndvd h1
      · have h3_rest : (3 : ℤ) ∣ (3 : ℤ) ^ (t + 1) * k + (3 : ℤ) ^ (2 * t + 1) * k ^ 2 := by
          have hd_a : (3 : ℤ) ∣ (3 : ℤ) ^ (t + 1) * k :=
            dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) k
          have hd_b : (3 : ℤ) ∣ (3 : ℤ) ^ (2 * t + 1) * k ^ 2 :=
            dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) (k ^ 2)
          exact dvd_add hd_a hd_b
        have h3_one : (3 : ℤ) ∣ (1 : ℤ) := by
          have : (1 : ℤ) = factor - ((3 : ℤ) ^ (t + 1) * k + (3 : ℤ) ^ (2 * t + 1) * k ^ 2) := by
            dsimp [factor]; ring
          rw [this]
          exact dvd_sub h2 h3_rest
        norm_num at h3_one
    · have h4 : (4 : ℤ) ^ (3 ^ t) = 1 + (3 : ℤ) ^ (t + 1) * k := by linarith
      have hpow3 : (4 : ℤ) ^ (3 ^ (t + 1)) = ((4 : ℤ) ^ (3 ^ t)) ^ 3 := by
        rw [← pow_mul, pow_succ]
      rw [hpow3, h4]
      dsimp [factor]
      have hp1 : (3 : ℤ) ^ (t + 1 + 1) = 3 * (3 : ℤ) ^ (t + 1) := by rw [pow_succ']
      have hp2 : ((3 : ℤ) ^ (t + 1)) ^ 2 = 3 * (3 : ℤ) ^ (2 * t + 1) := by
        rw [← pow_mul, ← pow_succ']
        congr 1
        omega
      calc (1 + (3 : ℤ) ^ (t + 1) * k) ^ 3 - 1
          = 3 * (3 : ℤ) ^ (t + 1) * k +
              3 * (((3 : ℤ) ^ (t + 1)) ^ 2) * k ^ 2 +
              ((3 : ℤ) ^ (t + 1)) ^ 3 * k ^ 3 := by ring
        _ = (3 : ℤ) ^ (t + 1 + 1) *
              (k * (1 + (3 : ℤ) ^ (t + 1) * k + (3 : ℤ) ^ (2 * t + 1) * k ^ 2)) := by
            rw [hp1]
            have hp3_cube : ((3 : ℤ) ^ (t + 1)) ^ 3 =
                3 * (3 : ℤ) ^ (t + 1) * (3 : ℤ) ^ (2 * t + 1) := by
              calc ((3 : ℤ) ^ (t + 1)) ^ 3
                  = (3 : ℤ) ^ (t + 1) * ((3 : ℤ) ^ (t + 1)) ^ 2 := by ring
                _ = 3 * (3 : ℤ) ^ (t + 1) * (3 : ℤ) ^ (2 * t + 1) := by rw [hp2]; ring
            rw [hp2, hp3_cube]
            ring

/-- Exact `3`-adic valuation `v_3(2^(2 * 3^(e - 1)) - 1) = e` for all `e ≥ 1`. -/
theorem one_add_cubingB_mul_and_not_dvd {e : ℕ} (he : 1 ≤ e) :
    1 + cubingB e * (3 : ℤ) ^ e = cubingC e ∧ ¬ ((3 : ℤ) ∣ cubingB e) := by
  obtain ⟨k, hk_ndvd, hk_eq⟩ := four_pow_three_pow_sub_one_exact (e - 1)
  have he1 : e - 1 + 1 = e := by omega
  rw [he1, ← cubingC_eq_four_pow] at hk_eq
  have hB_eq : cubingB e = k := by
    unfold cubingB
    rw [hk_eq, Int.mul_ediv_cancel_left _ (pow_ne_zero e (by norm_num))]
  rw [hB_eq]
  exact ⟨by linarith, hk_ndvd⟩

/-- Exact `padicValInt` reformulation `v_3(4^(3^(e - 1)) - 1) = e` for all `e ≥ 1`. -/
theorem padicValInt_cubingC_sub_one {e : ℕ} (he : 1 ≤ e) :
    padicValInt 3 (cubingC e - 1) = e := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  obtain ⟨heq, hndvd⟩ := one_add_cubingB_mul_and_not_dvd he
  have hsub : cubingC e - 1 = (3 : ℤ) ^ e * cubingB e := by linarith
  have hB_ne : cubingB e ≠ 0 := fun h0 ↦ hndvd (h0 ▸ dvd_zero 3)
  have hne : cubingC e - 1 ≠ 0 := by
    rw [hsub]
    exact mul_ne_zero (pow_ne_zero e (by norm_num)) hB_ne
  apply le_antisymm
  · by_contra hgt
    have he1 : e + 1 ≤ padicValInt 3 (cubingC e - 1) := by omega
    have hdvd : (3 : ℤ) ^ (e + 1) ∣ cubingC e - 1 :=
      (pow_dvd_pow (3 : ℤ) he1).trans (padicValInt_dvd _)
    rw [hsub, pow_succ] at hdvd
    exact hndvd ((mul_dvd_mul_iff_left (pow_ne_zero e (by norm_num : (3 : ℤ) ≠ 0))).mp hdvd)
  · exact ((padicValInt_dvd_iff e (cubingC e - 1)).mp ⟨cubingB e, hsub⟩).resolve_left hne

lemma three_mul_three_pow_lt_cubingC {e : ℕ} (he : 2 ≤ e) :
    3 * (3 : ℤ) ^ e < cubingC e := by
  have hmain : ∀ m : ℕ, 3 * (3 : ℤ) ^ (2 + m) < (4 : ℤ) ^ (3 ^ (m + 1)) := by
    intro m
    induction m with
    | zero => norm_num
    | succ t ih =>
      have hX_ge : (64 : ℤ) ≤ (4 : ℤ) ^ (3 ^ (t + 1)) := by
        have h1 : 3 ≤ 3 ^ (t + 1) := by
          have : 3 ^ 1 ≤ 3 ^ (t + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          simpa using this
        calc (64 : ℤ) = (4 : ℤ) ^ 3 := by norm_num
          _ ≤ (4 : ℤ) ^ (3 ^ (t + 1)) := pow_le_pow_right₀ (by norm_num) h1
      have hpow3 : (4 : ℤ) ^ (3 ^ (t + 1 + 1)) = ((4 : ℤ) ^ (3 ^ (t + 1))) ^ 3 := by
        rw [← pow_mul, pow_succ]
      have hstep_lhs : 3 * (3 : ℤ) ^ (2 + (t + 1)) = 3 * (3 * (3 : ℤ) ^ (2 + t)) := by
        have : 2 + (t + 1) = (2 + t) + 1 := by omega
        rw [this, pow_succ]
        ring
      rw [hpow3, hstep_lhs]
      have h1 : 3 * (3 * (3 : ℤ) ^ (2 + t)) < 3 * (4 : ℤ) ^ (3 ^ (t + 1)) := by linarith
      have h2 : 3 * (4 : ℤ) ^ (3 ^ (t + 1)) ≤ ((4 : ℤ) ^ (3 ^ (t + 1))) ^ 3 := by
        let X : ℤ := (4 : ℤ) ^ (3 ^ (t + 1))
        change 3 * X ≤ X ^ 3
        have hX2 : 3 ≤ X * X := by dsimp [X] at hX_ge ⊢; nlinarith
        calc 3 * X ≤ (X * X) * X := mul_le_mul_of_nonneg_right hX2 (by dsimp [X] at hX_ge ⊢; omega)
          _ = X ^ 3 := by ring
      linarith
  rcases Nat.exists_eq_add_of_le he with ⟨m, rfl⟩
  rw [cubingC_eq_four_pow]
  have hsub : 2 + m - 1 = m + 1 := by omega
  rw [hsub]
  exact hmain m

lemma two_le_cubingB_and_size_cond {e : ℕ} (he : 2 ≤ e) :
    2 ≤ cubingB e ∧
      1 * (2 : ℤ) * (2 * cubingC e + ((2 : ℤ) - 1) ^ 2 * (3 : ℤ) ^ e) <
        cubingC e * (3 : ℤ) ^ e := by
  obtain ⟨heq, _⟩ := one_add_cubingB_mul_and_not_dvd (by omega : 1 ≤ e)
  have hlt := three_mul_three_pow_lt_cubingC he
  have hq_pos : (0 : ℤ) < (3 : ℤ) ^ e := pow_pos (by norm_num) e
  have hq_ge9 : (9 : ℤ) ≤ (3 : ℤ) ^ e := by
    calc (9 : ℤ) = (3 : ℤ) ^ 2 := by norm_num
      _ ≤ (3 : ℤ) ^ e := pow_le_pow_right₀ (by norm_num) he
  have hB2 : 2 ≤ cubingB e := by
    by_contra hB_lt
    have hB1 : cubingB e ≤ 1 := by omega
    have hle : cubingB e * (3 : ℤ) ^ e ≤ 1 * (3 : ℤ) ^ e :=
      mul_le_mul_of_nonneg_right hB1 hq_pos.le
    linarith
  refine ⟨hB2, ?_⟩
  have hc_pos : 0 < cubingC e := by linarith
  -- `4 * c + 2 * q < 4 * c + c = 5 * c < 9 * c ≤ c * q`:
  have h2q_lt_c : 2 * (3 : ℤ) ^ e < cubingC e := by linarith
  have h9c_le : 9 * cubingC e ≤ cubingC e * (3 : ℤ) ^ e := by
    rw [mul_comm 9]
    exact mul_le_mul_of_nonneg_left hq_ge9 hc_pos.le
  linarith

/-- **Infinite 3-Adic Cubing Family Exact Minimax (`Jet-extensions.tex` lines 1380–1384):**
For every `e ≥ 2`, Proposition 5.3 applies to `1 + cubingB e * 3^e = 2^(2 * 3^(e - 1))` with
`p = 3`, `r = 2`, `a = 1`, yielding exact two-prime capped minimax error `3^(e - 1) / 4`. -/
theorem cubing_family_exact_minimax
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [FloorRing F]
    {e : ℕ} (he : 2 ≤ e) :
    let f : ℕ := cubingExp e
    let E_opt : F := (((3 : ℤ) ^ (e - 1) : ℤ) : F) / 4
    (∃ (D : ℤ → ℤ) (s t : F),
      IsCappedPrimeJet 3 e D ∧
      IsCappedPrimeJet 2 f D ∧
      wronskian D 1 ((2 : ℤ) ^ f) = (3 : ℤ) ^ (e - 1) * (2 : ℤ) ^ (f - 1) ∧
      HasAffineErrorOn (Set.Icc 0 ((2 : ℤ) ^ f)) D s t E_opt) ∧
    (∀ (D : ℤ → ℤ), D 0 = 0 →
      IsCappedPrimeJetOn 3 e (Set.Icc 0 ((2 : ℤ) ^ f)) D →
      IsCappedPrimeJetOn 2 f (Set.Icc 0 ((2 : ℤ) ^ f)) D →
      wronskian D 1 ((2 : ℤ) ^ f) = (3 : ℤ) ^ (e - 1) * (2 : ℤ) ^ (f - 1) →
      ∀ (s t E : F), HasAffineErrorOn (Set.Icc 0 ((2 : ℤ) ^ f)) D s t E →
      E_opt ≤ E) := by
  dsimp only
  have hp3 : Nat.Prime 3 := by norm_num
  have hr2 : Nat.Prime 2 := by norm_num
  have hf2 : 2 ≤ cubingExp e := by
    unfold cubingExp
    have : 1 ≤ 3 ^ (e - 1) := Nat.one_le_pow _ 3 (by norm_num)
    omega
  obtain ⟨habc, _⟩ := one_add_cubingB_mul_and_not_dvd (by omega : 1 ≤ e)
  obtain ⟨hB2, hsize⟩ := two_le_cubingB_and_size_cond he
  have hcop : IsCoprime (1 : ℤ) (2 : ℤ) := isCoprime_one_left
  obtain ⟨⟨D, s, t, hpD, hrD, hw, herr, _⟩, hlow⟩ :=
    prop53_exact_minimax (F := F) hp3 hr2 (by norm_num) he hf2
      (a := 1) (B := cubingB e) (by norm_num) hB2 habc hcop hsize
  have hE : (((2 : ℕ) : F) - 1) * (((((3 : ℕ) : ℤ) ^ (e - 1) : ℤ) : F)) /
      (2 * ((2 : ℕ) : F)) = (((3 : ℤ) ^ (e - 1) : ℤ) : F) / 4 := by norm_num
  rw [hE] at herr hlow
  exact ⟨⟨D, s, t, hpD, hrD, hw, herr⟩, hlow⟩

end SlopeForcesPeriodAndGeneralFamily

/-! ## Section 3: Two-Mixed-Differences Periodic Separation (`Lemma 5.4`, `\ref{wl:separate}`) -/

section MixedDifferencesPeriodicSeparation

/-- Step-`u` forward difference operator `Δ_u D(x) = D(x + u) - D(x)` (`line 1388`). -/
def fwdStep (u : ℤ) (D : ℤ → ℤ) (x : ℤ) : ℤ :=
  D (x + u) - D x

lemma fwdStep_comm (u v : ℤ) (D : ℤ → ℤ) (x : ℤ) :
    fwdStep u (fwdStep v D) x = fwdStep v (fwdStep u D) x := by
  dsimp [fwdStep]
  have h1 : x + v + u = x + u + v := by ring
  rw [h1]
  ring

/-- Telescoping of `Δ_l G` over `M` steps of length `l` equals `Δ_{M * l} G`. -/
lemma fwdStep_telescopes (l : ℤ) (G : ℤ → ℤ) (x : ℤ) (M : ℕ) :
    ∑ j ∈ range M, fwdStep l G (x + (j : ℤ) * l) = fwdStep ((M : ℤ) * l) G x := by
  induction M with
  | zero => simp [fwdStep]
  | succ k ih =>
    rw [sum_range_succ, ih]
    dsimp only [fwdStep]
    have hstep1 : x + (k : ℤ) * l + l = x + (((k + 1 : ℕ) : ℤ) * l) := by push_cast; ring
    rw [hstep1]
    ring

/-- Any mixed difference `Δ_u Δ_v D(x)` kills affine functions, so residual width `w` bounds
`|Δ_u Δ_v D(x)| ≤ 2 * w` (`Jet-extensions.tex` lines 1417–1418). -/
lemma abs_mixed_fwdStep_le_two_mul_width
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {c u v x : ℤ} {D : ℤ → ℤ} {s m w : F}
    (hx : 0 ≤ x) (hu : 0 ≤ u) (hv : 0 ≤ v) (hfit : x + u + v ≤ c)
    (hw : HasResidualWidthOn (Set.Icc 0 c) D s m w) :
    |((fwdStep u (fwdStep v D) x : ℤ) : F)| ≤ 2 * w := by
  rcases hw x ⟨hx, by omega⟩ with ⟨h0l, h0u⟩
  rcases hw (x + u) ⟨by omega, by omega⟩ with ⟨h1l, h1u⟩
  rcases hw (x + v) ⟨by omega, by omega⟩ with ⟨h2l, h2u⟩
  rcases hw (x + u + v) ⟨by omega, by omega⟩ with ⟨h3l, h3u⟩
  have hident : ((fwdStep u (fwdStep v D) x : ℤ) : F) =
      ((D (x + u + v) : F) - s * ((x + u + v : ℤ) : F)) -
        ((D (x + u) : F) - s * ((x + u : ℤ) : F)) -
        ((D (x + v) : F) - s * ((x + v : ℤ) : F)) +
        ((D x : F) - s * (x : F)) := by
    dsimp [fwdStep]
    push_cast
    ring
  rw [hident, abs_le]
  constructor <;> linarith

/-- Prime-power mixed-difference divisibility: `(p^(e_h - 1) * r^(e_L - 1)) ∣ Δ_h Δ_L D(x)`
(`Jet-extensions.tex` lines 1415–1416). -/
lemma mixed_fwdStep_dvd
    {p r e_h e_Q e_L : ℕ} (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r)
    (heh1 : 1 ≤ e_h) (hehQ : e_h ≤ e_Q) (heL1 : 1 ≤ e_L)
    {c x : ℤ} {D : ℤ → ℤ}
    (hx0 : 0 ≤ x) (hfit : x + (p : ℤ) ^ e_h + (r : ℤ) ^ e_L ≤ c)
    (hcap_p : IsCappedPrimeJetOn p e_Q (Set.Icc 0 c) D)
    (hcap_r : IsCappedPrimeJetOn r e_L (Set.Icc 0 c) D) :
    ((p : ℤ) ^ (e_h - 1) * (r : ℤ) ^ (e_L - 1)) ∣
      fwdStep ((p : ℤ) ^ e_h) (fwdStep ((r : ℤ) ^ e_L) D) x := by
  let h : ℤ := (p : ℤ) ^ e_h
  let L : ℤ := (r : ℤ) ^ e_L
  have hh_pos : 0 < h := pow_pos (by exact_mod_cast hp.pos) e_h
  have hL_pos : 0 < L := pow_pos (by exact_mod_cast hr.pos) e_L
  have hcop : IsCoprime ((p : ℤ) ^ (e_h - 1)) ((r : ℤ) ^ (e_L - 1)) :=
    ((isCoprime_cast_primes hp hr hpr).pow_left).pow_right
  apply hcop.mul_dvd
  · -- Divisibility by `p^(e_h - 1)`:
    rw [fwdStep_comm]
    dsimp [fwdStep]
    have hd1 : (p : ℤ) ^ (e_h - 1) ∣ D (x + L + h) - D (x + L) :=
      hcap_p ⟨by omega, by dsimp [h, L] at hfit ⊢; omega⟩ ⟨by omega, by omega⟩
        e_h heh1 hehQ ⟨1, by dsimp [h]; ring⟩
    have hd2 : (p : ℤ) ^ (e_h - 1) ∣ D (x + h) - D x :=
      hcap_p ⟨by omega, by omega⟩ ⟨hx0, by omega⟩ e_h heh1 hehQ ⟨1, by dsimp [h]; ring⟩
    exact dvd_sub hd1 hd2
  · -- Divisibility by `r^(e_L - 1)`:
    dsimp [fwdStep]
    have hd1 : (r : ℤ) ^ (e_L - 1) ∣ D (x + h + L) - D (x + h) :=
      hcap_r ⟨by omega, by dsimp [h, L] at hfit ⊢; omega⟩ ⟨by omega, by omega⟩
        e_L heL1 le_rfl ⟨1, by dsimp [L]; ring⟩
    have hd2 : (r : ℤ) ^ (e_L - 1) ∣ D (x + L) - D x :=
      hcap_r ⟨by omega, by omega⟩ ⟨hx0, by omega⟩ e_L heL1 le_rfl ⟨1, by dsimp [L]; ring⟩
    exact dvd_sub hd1 hd2

/-- Any integer `z` divisible by `M > 0` with `|(z : F)| < (M : F)` vanishes (`z = 0`). -/
lemma eq_zero_of_dvd_and_abs_lt
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {M z : ℤ} (hM : 0 < M) (hdvd : M ∣ z) (hlt : |(z : F)| < (M : F)) :
    z = 0 := by
  rcases hdvd with ⟨q, rfl⟩
  have hq0 : q = 0 := eq_zero_of_abs_mul_lt hM (by rwa [mul_comm] at hlt)
  simp [hq0]

/-- Periodicity on `[0, c']` (`1 ≤ Q`) reduces every `G x` (`0 ≤ x ≤ c'`) to `G (x % Q)`. -/
lemma periodic_on_Icc_mod
    {G : ℤ → ℤ} {Q c' : ℤ} (hQ : 1 ≤ Q)
    (hper : ∀ x : ℤ, 0 ≤ x → x + Q ≤ c' → G (x + Q) = G x) :
    ∀ x : ℤ, 0 ≤ x → x ≤ c' → G x = G (x % Q) := by
  have hstep_nat : ∀ (k : ℕ) (y : ℤ), 0 ≤ y → y + (k : ℤ) * Q ≤ c' →
      G (y + (k : ℤ) * Q) = G y := by
    intro k
    induction k with
    | zero => intro y _ _; simp
    | succ m ih =>
      intro y hy0 hyc
      have h1 : y + ((m + 1 : ℕ) : ℤ) * Q = (y + (m : ℤ) * Q) + Q := by push_cast; ring
      rw [h1]
      have hym0 : 0 ≤ y + (m : ℤ) * Q := by
        have : (0 : ℤ) ≤ (m : ℤ) * Q := mul_nonneg (Nat.cast_nonneg m) (by omega)
        omega
      rw [hper _ hym0 (h1 ▸ hyc)]
      exact ih y hy0 (by linarith)
  intro x hx0 hxc
  have hQ0 : 0 < Q := by omega
  have hq_nn : 0 ≤ x / Q := Int.ediv_nonneg hx0 hQ0.le
  let k : ℕ := (x / Q).toNat
  have hk_eq : (k : ℤ) = x / Q := Int.toNat_of_nonneg hq_nn
  have hx_decomp : (x % Q) + (k : ℤ) * Q = x := by
    rw [hk_eq, mul_comm, add_comm]
    exact Int.mul_ediv_add_emod x Q
  have hr0 : 0 ≤ x % Q := Int.emod_nonneg x hQ0.ne'
  have := hstep_nat k (x % Q) hr0 (hx_decomp.symm ▸ hxc)
  rwa [hx_decomp] at this

/-- **Coprime Bi-Periodicity Collapse (`Jet-extensions.tex` lines 1423–1426):**
Any function `G : ℤ → ℤ` having coprime periods `Q, L ≥ 1` on `[0, c']` of length `c' ≥ Q + L` is
constant across `[0, c']`. -/
theorem eq_const_of_coprime_periods_on_Icc
    {G : ℤ → ℤ} {Q L c' : ℤ}
    (hQ : 1 ≤ Q) (hL : 1 ≤ L) (hfit : Q + L ≤ c') (hcop : IsCoprime Q L)
    (hperQ : ∀ x : ℤ, 0 ≤ x → x + Q ≤ c' → G (x + Q) = G x)
    (hperL : ∀ x : ℤ, 0 ≤ x → x + L ≤ c' → G (x + L) = G x) :
    ∀ x : ℤ, 0 ≤ x → x ≤ c' → G x = G 0 := by
  have hQ0 : 0 < Q := by omega
  have hmodQ := periodic_on_Icc_mod hQ hperQ
  have hstepL : ∀ r₀ : ℤ, 0 ≤ r₀ → r₀ < Q → G ((r₀ + L) % Q) = G r₀ := by
    intro r₀ hr0 hrQ
    have hrL0 : 0 ≤ r₀ + L := by omega
    have hrLc : r₀ + L ≤ c' := by omega
    rw [← hmodQ (r₀ + L) hrL0 hrLc, hperL r₀ hr0 hrLc]
  have hiter : ∀ m : ℕ, G (((m : ℤ) * L) % Q) = G 0 := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      let r₀ : ℤ := ((k : ℤ) * L) % Q
      have hr0 : 0 ≤ r₀ := Int.emod_nonneg _ hQ0.ne'
      have hrQ : r₀ < Q := Int.emod_lt_of_pos _ hQ0
      have hmod_step : (((k + 1 : ℕ) : ℤ) * L) % Q = (r₀ + L) % Q := by
        have h1 : (((k + 1 : ℕ) : ℤ) * L) = (k : ℤ) * L + L := by push_cast; ring
        rw [h1, Int.add_emod ((k : ℤ) * L) L Q, Int.add_emod r₀ L Q]
        have hr_mod : r₀ % Q = r₀ := Int.emod_emod ((k : ℤ) * L) Q
        rw [hr_mod]
      rw [hmod_step, hstepL r₀ hr0 hrQ, ih]
  rcases hcop.symm with ⟨u, v, huv⟩
  intro x hx0 hxc
  rw [hmodQ x hx0 hxc]
  have hmu_nn : 0 ≤ (x * u) % Q := Int.emod_nonneg _ hQ0.ne'
  let m : ℕ := ((x * u) % Q).toNat
  have hm_eq : (m : ℤ) = (x * u) % Q := Int.toNat_of_nonneg hmu_nn
  have hmL : ((m : ℤ) * L) % Q = x % Q := by
    have hdiv : Q * ((x * u) / Q) + (m : ℤ) = x * u := by
      rw [hm_eq]
      exact Int.mul_ediv_add_emod (x * u) Q
    have hcong : (m : ℤ) * L = x + (-(((x * u) / Q) * L + x * v)) * Q := by
      have h1 : (m : ℤ) = x * u - Q * ((x * u) / Q) := by linarith
      calc (m : ℤ) * L = (x * u - Q * ((x * u) / Q)) * L := by rw [h1]
        _ = x * (u * L + v * Q) + (-(((x * u) / Q) * L + x * v)) * Q := by ring
        _ = x + (-(((x * u) / Q) * L + x * v)) * Q := by rw [huv, mul_one]
    rw [hcong, Int.add_mul_emod_self_right]
  rw [← hmL, hiter m]

/-- Any globally `m`-periodic function `φ : ℤ → ℚ` (`m ≥ 1`) satisfies `φ x = φ (x % m)` for all
`x : ℤ`. -/
lemma periodic_global_mod_rat {φ : ℤ → ℚ} {m : ℤ} (_hm : 0 < m)
    (hper : ∀ x : ℤ, φ (x + m) = φ x) (x : ℤ) :
    φ x = φ (x % m) := by
  have hshift_nat : ∀ (k : ℕ) (y : ℤ), φ (y + (k : ℤ) * m) = φ y := by
    intro k
    induction k with
    | zero => intro y; simp
    | succ t ih =>
      intro y
      have h1 : y + ((t + 1 : ℕ) : ℤ) * m = (y + (t : ℤ) * m) + m := by push_cast; ring
      rw [h1, hper, ih]
  have hshift_int : ∀ (q : ℤ) (y : ℤ), φ (y + q * m) = φ y := by
    intro q y
    by_cases hq : 0 ≤ q
    · let k : ℕ := q.toNat
      have hk : (k : ℤ) = q := Int.toNat_of_nonneg hq
      rw [← hk]
      exact hshift_nat k y
    · let k : ℕ := (-q).toNat
      have hk : (k : ℤ) = -q := Int.toNat_of_nonneg (by omega)
      have hsym := hshift_nat k (y + q * m)
      have hcancel : (y + q * m) + (k : ℤ) * m = y := by rw [hk]; ring
      rw [hcancel] at hsym
      exact hsym.symm
  have hdecomp : (x % m) + (x / m) * m = x := by
    rw [mul_comm, add_comm]
    exact Int.mul_ediv_add_emod x m
  have := hshift_int (x / m) (x % m)
  rwa [hdecomp] at this

/-- Summing a globally `l`-periodic function over a translated window `x + S` (`0 ≤ x < l`) leaves
the sum invariant. -/
lemma sum_range_periodic_shift_rat
    {l_nat : ℕ} (hl : 1 ≤ l_nat) {φ : ℤ → ℚ}
    (hper : ∀ x : ℤ, φ (x + (l_nat : ℤ)) = φ x) (S : ℤ) :
    ∑ j ∈ range l_nat, φ ((j : ℤ) + S) = ∑ j ∈ range l_nat, φ (j : ℤ) := by
  let l : ℤ := (l_nat : ℤ)
  have hl_pos : 0 < l := by dsimp [l]; omega
  refine Finset.sum_bij (fun j _ ↦ (((j : ℤ) + S) % l).toNat) ?_ ?_ ?_ ?_
  · intro j _
    rw [mem_range]
    have h0 : 0 ≤ ((j : ℤ) + S) % l := Int.emod_nonneg _ hl_pos.ne'
    have h1 : ((j : ℤ) + S) % l < l := Int.emod_lt_of_pos _ hl_pos
    omega
  · intro j₁ hj₁ j₂ hj₂ heq
    rw [mem_range] at hj₁ hj₂
    have h0₁ : 0 ≤ ((j₁ : ℤ) + S) % l := Int.emod_nonneg _ hl_pos.ne'
    have h0₂ : 0 ≤ ((j₂ : ℤ) + S) % l := Int.emod_nonneg _ hl_pos.ne'
    have hmod_eq : ((j₁ : ℤ) + S) % l = ((j₂ : ℤ) + S) % l := by
      have := congrArg (Nat.cast (R := ℤ)) heq
      rwa [Int.toNat_of_nonneg h0₁, Int.toNat_of_nonneg h0₂] at this
    have hdiff_mod : (((j₁ : ℤ) + S) - ((j₂ : ℤ) + S)) % l = 0 := by
      rw [Int.sub_emod, hmod_eq, sub_self, Int.zero_emod]
    have hdvd : l ∣ ((j₁ : ℤ) - (j₂ : ℤ)) := by
      have : ((j₁ : ℤ) + S) - ((j₂ : ℤ) + S) = (j₁ : ℤ) - (j₂ : ℤ) := by ring
      rw [← this]
      exact Int.dvd_of_emod_eq_zero hdiff_mod
    by_contra hne
    have habs_pos : 0 < |(j₁ : ℤ) - (j₂ : ℤ)| := abs_pos.mpr (sub_ne_zero.mpr (by omega))
    have hle : l ≤ |(j₁ : ℤ) - (j₂ : ℤ)| := Int.le_of_dvd habs_pos ((dvd_abs _ _).mpr hdvd)
    have hlt_abs : |(j₁ : ℤ) - (j₂ : ℤ)| < l := by
      rw [abs_lt]; dsimp [l]; constructor <;> omega
    omega
  · intro y hy
    rw [mem_range] at hy
    let j : ℕ := (((y : ℤ) - S) % l).toNat
    have hj0 : 0 ≤ ((y : ℤ) - S) % l := Int.emod_nonneg _ hl_pos.ne'
    have hj1 : ((y : ℤ) - S) % l < l := Int.emod_lt_of_pos _ hl_pos
    have hj_cast : (j : ℤ) = ((y : ℤ) - S) % l := Int.toNat_of_nonneg hj0
    have hj_lt : j < l_nat := by
      have : (j : ℤ) < (l_nat : ℤ) := by rw [hj_cast]; exact hj1
      exact_mod_cast this
    refine ⟨j, mem_range.mpr hj_lt, ?_⟩
    have hback : ((j : ℤ) + S) % l = (y : ℤ) := by
      rw [hj_cast, Int.add_emod, Int.emod_emod, ← Int.add_emod]
      have : (y : ℤ) - S + S = (y : ℤ) := by ring
      rw [this]
      exact Int.emod_eq_of_lt (by omega) (by dsimp [l]; omega)
    rw [hback]
    exact Int.toNat_natCast y
  · intro j _
    have h0 : 0 ≤ ((j : ℤ) + S) % l := Int.emod_nonneg _ hl_pos.ne'
    rw [Int.toNat_of_nonneg h0]
    exact periodic_global_mod_rat hl_pos hper ((j : ℤ) + S)

/-- Summing any function over coprime multiples `((j * h) % l)` (`0 ≤ j < l`) permutes `range l`. -/
lemma sum_range_coprime_mul_mod_rat
    {l_nat : ℕ} (hl : 1 ≤ l_nat) {h : ℤ} (hcop : IsCoprime h (l_nat : ℤ))
    (ψ : ℤ → ℚ) :
    ∑ j ∈ range l_nat, ψ (((j : ℤ) * h) % (l_nat : ℤ)) =
      ∑ j ∈ range l_nat, ψ (j : ℤ) := by
  let l : ℤ := (l_nat : ℤ)
  have hl_pos : 0 < l := by dsimp [l]; omega
  rcases hcop with ⟨inv_h, inv_l, hbez⟩
  refine Finset.sum_bij (fun j _ ↦ (((j : ℤ) * h) % l).toNat) ?_ ?_ ?_ ?_
  · intro j _
    rw [mem_range]
    have h0 : 0 ≤ ((j : ℤ) * h) % l := Int.emod_nonneg _ hl_pos.ne'
    have h1 : ((j : ℤ) * h) % l < l := Int.emod_lt_of_pos _ hl_pos
    omega
  · intro j₁ hj₁ j₂ hj₂ heq
    rw [mem_range] at hj₁ hj₂
    have h0₁ : 0 ≤ ((j₁ : ℤ) * h) % l := Int.emod_nonneg _ hl_pos.ne'
    have h0₂ : 0 ≤ ((j₂ : ℤ) * h) % l := Int.emod_nonneg _ hl_pos.ne'
    have hmod_eq : ((j₁ : ℤ) * h) % l = ((j₂ : ℤ) * h) % l := by
      have := congrArg (Nat.cast (R := ℤ)) heq
      rwa [Int.toNat_of_nonneg h0₁, Int.toNat_of_nonneg h0₂] at this
    have hdvd_mul : l ∣ ((j₁ : ℤ) - (j₂ : ℤ)) * h := by
      have : ((j₁ : ℤ) - (j₂ : ℤ)) * h = (j₁ : ℤ) * h - (j₂ : ℤ) * h := by ring
      rw [this]
      apply Int.dvd_of_emod_eq_zero
      rw [Int.sub_emod, hmod_eq, sub_self, Int.zero_emod]
    have hcop_lh : IsCoprime l h := ⟨inv_l, inv_h, by dsimp [l]; linear_combination hbez⟩
    have hdvd : l ∣ ((j₁ : ℤ) - (j₂ : ℤ)) := hcop_lh.dvd_of_dvd_mul_right hdvd_mul
    by_contra hne
    have habs_pos : 0 < |(j₁ : ℤ) - (j₂ : ℤ)| := abs_pos.mpr (sub_ne_zero.mpr (by omega))
    have hle : l ≤ |(j₁ : ℤ) - (j₂ : ℤ)| := Int.le_of_dvd habs_pos ((dvd_abs _ _).mpr hdvd)
    have hlt_abs : |(j₁ : ℤ) - (j₂ : ℤ)| < l := by
      rw [abs_lt]; dsimp [l]; constructor <;> omega
    omega
  · intro y hy
    rw [mem_range] at hy
    let j : ℕ := (((y : ℤ) * inv_h) % l).toNat
    have hj0 : 0 ≤ ((y : ℤ) * inv_h) % l := Int.emod_nonneg _ hl_pos.ne'
    have hj1 : ((y : ℤ) * inv_h) % l < l := Int.emod_lt_of_pos _ hl_pos
    have hj_cast : (j : ℤ) = ((y : ℤ) * inv_h) % l := Int.toNat_of_nonneg hj0
    have hj_lt : j < l_nat := by
      have : (j : ℤ) < (l_nat : ℤ) := by rw [hj_cast]; exact hj1
      exact_mod_cast this
    refine ⟨j, mem_range.mpr hj_lt, ?_⟩
    have hdiv : l * (((y : ℤ) * inv_h) / l) + (j : ℤ) = (y : ℤ) * inv_h := by
      rw [hj_cast]
      exact Int.mul_ediv_add_emod ((y : ℤ) * inv_h) l
    have hcong :
        (j : ℤ) * h = (y : ℤ) + (-((((y : ℤ) * inv_h) / l) * h + (y : ℤ) * inv_l)) * l := by
      have h1 : (j : ℤ) = (y : ℤ) * inv_h - l * (((y : ℤ) * inv_h) / l) := by linarith
      calc (j : ℤ) * h = ((y : ℤ) * inv_h - l * (((y : ℤ) * inv_h) / l)) * h := by rw [h1]
        _ = (y : ℤ) * (inv_h * h + inv_l * l) +
              (-((((y : ℤ) * inv_h) / l) * h + (y : ℤ) * inv_l)) * l := by ring
        _ = (y : ℤ) + (-((((y : ℤ) * inv_h) / l) * h + (y : ℤ) * inv_l)) * l := by
            dsimp [l]; rw [hbez, mul_one]
    have hback : ((j : ℤ) * h) % l = (y : ℤ) := by
      rw [hcong, Int.add_mul_emod_self_right]
      exact Int.emod_eq_of_lt (by omega) (by dsimp [l]; omega)
    rw [hback]
    exact Int.toNat_natCast y
  · intro j _
    have h0 : 0 ≤ ((j : ℤ) * h) % l := Int.emod_nonneg _ hl_pos.ne'
    rw [Int.toNat_of_nonneg h0]

/-- **Cyclic Coboundary Solver on `ℤ / l ℤ` (`Jet-extensions.tex` lines 1434–1436):**
Given `l_nat ≥ 1`, `IsCoprime h l`, and `ψ : ℤ → ℚ` summing to `0` over `0 ≤ x < l`, there exists
`V : ℤ → ℚ` with `V 0 = 0`, `∀ x, V (x + l) = V x`, and `∀ x, V (x + h) - V x = ψ (x % l)`. -/
lemma solveCyclicCoboundary
    {l_nat : ℕ} (hl : 1 ≤ l_nat) {h : ℤ} (hcop : IsCoprime h (l_nat : ℤ))
    {ψ : ℤ → ℚ} (hsum : ∑ j ∈ range l_nat, ψ (j : ℤ) = 0) :
    ∃ V : ℤ → ℚ,
      V 0 = 0 ∧
      (∀ x : ℤ, V (x + (l_nat : ℤ)) = V x) ∧
      (∀ x : ℤ, V (x + h) - V x = ψ (x % (l_nat : ℤ))) := by
  let l : ℤ := (l_nat : ℤ)
  have hl_pos : 0 < l := by dsimp [l]; omega
  rcases hcop with ⟨inv_h, inv_l, hbez⟩
  let idx : ℤ → ℕ := fun x ↦ ((x * inv_h) % l).toNat
  let V : ℤ → ℚ := fun x ↦ ∑ j ∈ range (idx x), ψ (((j : ℤ) * h) % l)
  have hidx_cast : ∀ x : ℤ, (idx x : ℤ) = (x * inv_h) % l := fun x ↦
    Int.toNat_of_nonneg (Int.emod_nonneg _ hl_pos.ne')
  have hidx_lt : ∀ x : ℤ, idx x < l_nat := by
    intro x
    have h1 : (x * inv_h) % l < l := Int.emod_lt_of_pos _ hl_pos
    have h2 : (idx x : ℤ) < (l_nat : ℤ) := by rw [hidx_cast x]; exact h1
    exact_mod_cast h2
  have hidx_mul : ∀ x : ℤ, ((idx x : ℤ) * h) % l = x % l := by
    intro x
    have hdiv : l * ((x * inv_h) / l) + (idx x : ℤ) = x * inv_h := by
      rw [hidx_cast x]
      exact Int.mul_ediv_add_emod (x * inv_h) l
    have hcong : (idx x : ℤ) * h = x + (-(((x * inv_h) / l) * h + x * inv_l)) * l := by
      have h1 : (idx x : ℤ) = x * inv_h - l * ((x * inv_h) / l) := by linarith
      calc (idx x : ℤ) * h = (x * inv_h - l * ((x * inv_h) / l)) * h := by rw [h1]
        _ = x * (inv_h * h + inv_l * l) + (-(((x * inv_h) / l) * h + x * inv_l)) * l := by ring
        _ = x + (-(((x * inv_h) / l) * h + x * inv_l)) * l := by
            dsimp [l]; rw [hbez, mul_one]
    rw [hcong, Int.add_mul_emod_self_right]
  refine ⟨V, ?_, ?_, ?_⟩
  · have h0 : idx 0 = 0 := by simp [idx]
    simp [V, h0]
  · intro x
    have hper_idx : idx (x + l) = idx x := by
      dsimp [idx]
      have : (x + l) * inv_h = x * inv_h + inv_h * l := by ring
      rw [this, Int.add_mul_emod_self_right]
    dsimp [V]
    rw [hper_idx]
  · intro x
    have hstep_mod : ((x + h) * inv_h) % l = ((idx x : ℤ) + 1) % l := by
      have h1 : (x + h) * inv_h = (x * inv_h + 1) + (-inv_l) * l := by
        dsimp [l]; linear_combination hbez
      rw [h1, Int.add_mul_emod_self_right, ← Int.emod_add_emod, ← hidx_cast x]
    have hlt_x := hidx_lt x
    by_cases hlast : idx x + 1 < l_nat
    · have hnext : idx (x + h) = idx x + 1 := by
        have hlt_l : (idx x : ℤ) + 1 < l := by
          change (idx x : ℤ) + 1 < (l_nat : ℤ)
          exact_mod_cast hlast
        have hmod_eq : ((x + h) * inv_h) % l = (idx x : ℤ) + 1 := by
          rw [hstep_mod, Int.emod_eq_of_lt (by omega) hlt_l]
        have hcast_eq : (idx (x + h) : ℤ) = ((idx x + 1 : ℕ) : ℤ) := by
          rw [hidx_cast (x + h), hmod_eq]
          push_cast
          rfl
        exact_mod_cast hcast_eq
      dsimp [V]
      rw [hnext, sum_range_succ, add_sub_cancel_left, hidx_mul x]
    · have heq_last : idx x + 1 = l_nat := by omega
      have hnext0 : idx (x + h) = 0 := by
        have hmod0 : ((x + h) * inv_h) % l = 0 := by
          rw [hstep_mod]
          have : (idx x : ℤ) + 1 = l := by
            change (idx x : ℤ) + 1 = (l_nat : ℤ)
            exact_mod_cast heq_last
          rw [this, Int.emod_self]
        dsimp [idx]
        rw [hmod0]
        rfl
      have hfull : ∑ j ∈ range l_nat, ψ (((j : ℤ) * h) % l) = 0 := by
        rw [sum_range_coprime_mul_mod_rat hl ⟨inv_h, inv_l, hbez⟩, hsum]
      rw [← heq_last, sum_range_succ, hidx_mul x] at hfull
      dsimp [V]
      rw [hnext0, range_zero, sum_empty]
      change 0 - ∑ j ∈ range (idx x), ψ (((j : ℤ) * h) % l) = ψ (x % l)
      linarith

/-- If an `m`-periodic function `W : ℤ → ℚ` (`m ≥ 1`) with `W 0 = 0` has increments along a
coprime step `S` lying in `δ • ℤ`, then every value `W x` lies in `δ • ℤ` (`lines 1447–1451`). -/
lemma lattice_of_coprime_step_lattice
    {W : ℤ → ℚ} {m S : ℤ} {δ : ℚ}
    (hm : 1 ≤ m) (hW0 : W 0 = 0) (hper : ∀ x : ℤ, W (x + m) = W x)
    (hcop : IsCoprime S m)
    (hstep : ∀ r₀ : ℤ, 0 ≤ r₀ → r₀ < m → ∃ z : ℤ, W (r₀ + S) - W r₀ = δ * (z : ℚ)) :
    ∀ x : ℤ, ∃ z : ℤ, W x = δ * (z : ℚ) := by
  have hm0 : 0 < m := by omega
  have hmod := periodic_global_mod_rat hm0 hper
  have hiter : ∀ k : ℕ, ∃ z : ℤ, W (((k : ℤ) * S) % m) = δ * (z : ℚ) := by
    intro k
    induction k with
    | zero => exact ⟨0, by simp [hW0]⟩
    | succ t ih =>
      rcases ih with ⟨z₁, hz₁⟩
      let r₀ : ℤ := ((t : ℤ) * S) % m
      have hr0 : 0 ≤ r₀ := Int.emod_nonneg _ hm0.ne'
      have hrm : r₀ < m := Int.emod_lt_of_pos _ hm0
      obtain ⟨z₂, hz₂⟩ := hstep r₀ hr0 hrm
      have hmod_step : (((t + 1 : ℕ) : ℤ) * S) % m = (r₀ + S) % m := by
        have h1 : (((t + 1 : ℕ) : ℤ) * S) = (t : ℤ) * S + S := by push_cast; ring
        rw [h1, Int.add_emod ((t : ℤ) * S) S m, Int.add_emod r₀ S m]
        have hr_mod : r₀ % m = r₀ := Int.emod_emod ((t : ℤ) * S) m
        rw [hr_mod]
      refine ⟨z₁ + z₂, ?_⟩
      rw [hmod_step, ← hmod (r₀ + S)]
      have hsplit : W (r₀ + S) = W r₀ + (W (r₀ + S) - W r₀) := by ring
      rw [hsplit, hz₂, hz₁, Int.cast_add]
      ring
  rcases hcop with ⟨u, v, huv⟩
  intro x
  rw [hmod x]
  have hku_nn : 0 ≤ (x * u) % m := Int.emod_nonneg _ hm0.ne'
  let k : ℕ := ((x * u) % m).toNat
  have hk_eq : (k : ℤ) = (x * u) % m := Int.toNat_of_nonneg hku_nn
  have hkS : ((k : ℤ) * S) % m = x % m := by
    have hdiv : m * ((x * u) / m) + (k : ℤ) = x * u := by
      rw [hk_eq]
      exact Int.mul_ediv_add_emod (x * u) m
    have hcong : (k : ℤ) * S = x + (-(((x * u) / m) * S + x * v)) * m := by
      have h1 : (k : ℤ) = x * u - m * ((x * u) / m) := by linarith
      calc (k : ℤ) * S = (x * u - m * ((x * u) / m)) * S := by rw [h1]
        _ = x * (u * S + v * m) + (-(((x * u) / m) * S + x * v)) * m := by ring
        _ = x + (-(((x * u) / m) * S + x * v)) * m := by rw [huv, mul_one]
    rw [hcong, Int.add_mul_emod_self_right]
  rw [← hkS]
  exact hiter k

/-- **Lemma 5.4 (`\ref{wl:separate}`, `Jet-extensions.tex` lines 1393–1451):**
Let `p ≠ r` be distinct primes, `h = p^e_h ∣ Q = p^e_Q` (`1 ≤ e_h ≤ e_Q`) and
`l = r^e_l ∣ L = r^e_L` (`1 ≤ e_l ≤ e_L`), with `h + l + Q + L ≤ c`. Suppose `D : ℤ → ℤ` has
`D 0 = 0` and caps at `p, r` reaching `e_Q, e_L` on `[0, c]`. If the residual width `w` at some
slope `s : F` satisfies `2 * w < min ((h / p) * (L / r)) ((Q / p) * (l / r))`, then on `[0, c]`
`D(x) = μ * x + U(x) + V(x)` with `U` `h`-periodic, `V` `l`-periodic, `U(0) = V(0) = 0`,
`p * r * μ ∈ ℤ`, `U(x) ∈ (L / (p * r)) ℤ`, and `V(x) ∈ (Q / (p * r)) ℤ`. -/
theorem lemma54_periodic_separation
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {p r e_h e_Q e_l e_L : ℕ} (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r)
    (heh1 : 1 ≤ e_h) (hehQ : e_h ≤ e_Q) (hel1 : 1 ≤ e_l) (helL : e_l ≤ e_L)
    {c : ℤ} (hfit : (p : ℤ) ^ e_h + (r : ℤ) ^ e_l + (p : ℤ) ^ e_Q + (r : ℤ) ^ e_L ≤ c)
    {D : ℤ → ℤ} (hD0 : D 0 = 0)
    (hcap_p : IsCappedPrimeJetOn p e_Q (Set.Icc 0 c) D)
    (hcap_r : IsCappedPrimeJetOn r e_L (Set.Icc 0 c) D)
    {s m w : F} (hw : HasResidualWidthOn (Set.Icc 0 c) D s m w)
    (hthresh : 2 * w <
      min ((((p : ℤ) ^ (e_h - 1) * (r : ℤ) ^ (e_L - 1) : ℤ) : F))
          ((((p : ℤ) ^ (e_Q - 1) * (r : ℤ) ^ (e_l - 1) : ℤ) : F))) :
    let h : ℤ := (p : ℤ) ^ e_h
    let Q : ℤ := (p : ℤ) ^ e_Q
    let l : ℤ := (r : ℤ) ^ e_l
    let L : ℤ := (r : ℤ) ^ e_L
    ∃ (μ : ℚ) (U V : ℤ → ℚ),
      (∀ x ∈ Set.Icc 0 c, (D x : ℚ) = μ * (x : ℚ) + U x + V x) ∧
      (∀ x : ℤ, U (x + h) = U x) ∧
      (∀ x : ℤ, V (x + l) = V x) ∧
      U 0 = 0 ∧ V 0 = 0 ∧
      (∃ m_μ : ℤ, ((p : ℤ) * (r : ℤ) : ℚ) * μ = (m_μ : ℚ)) ∧
      (∀ x : ℤ, ∃ u : ℤ, U x = ((L : ℚ) / ((p : ℚ) * (r : ℚ))) * (u : ℚ)) ∧
      (∀ x : ℤ, ∃ v : ℤ, V x = ((Q : ℚ) / ((p : ℚ) * (r : ℚ))) * (v : ℚ)) := by
  dsimp only
  let h : ℤ := (p : ℤ) ^ e_h
  let Q : ℤ := (p : ℤ) ^ e_Q
  let l : ℤ := (r : ℤ) ^ e_l
  let L : ℤ := (r : ℤ) ^ e_L
  have hp_pos : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hr_pos : (0 : ℤ) < r := by exact_mod_cast hr.pos
  have hh_pos : 0 < h := pow_pos hp_pos e_h
  have hQ_pos : 0 < Q := pow_pos hp_pos e_Q
  have hl_pos : 0 < l := pow_pos hr_pos e_l
  have hL_pos : 0 < L := pow_pos hr_pos e_L
  have hcop_pr : IsCoprime (p : ℤ) (r : ℤ) := isCoprime_cast_primes hp hr hpr
  -- 1. Vanishing of `Δ_h Δ_L D` on `[0, c - h - L]` and `Δ_Q Δ_l D` on `[0, c - Q - l]`:
  have hthresh1 : 2 * w < (((p : ℤ) ^ (e_h - 1) * (r : ℤ) ^ (e_L - 1) : ℤ) : F) :=
    lt_of_lt_of_le hthresh (min_le_left _ _)
  have hthresh2 : 2 * w < (((p : ℤ) ^ (e_Q - 1) * (r : ℤ) ^ (e_l - 1) : ℤ) : F) :=
    lt_of_lt_of_le hthresh (min_le_right _ _)
  have hM1_pos : 0 < (p : ℤ) ^ (e_h - 1) * (r : ℤ) ^ (e_L - 1) :=
    mul_pos (pow_pos hp_pos _) (pow_pos hr_pos _)
  have hM2_pos : 0 < (p : ℤ) ^ (e_Q - 1) * (r : ℤ) ^ (e_l - 1) :=
    mul_pos (pow_pos hp_pos _) (pow_pos hr_pos _)
  have hvan_hL : ∀ x : ℤ, 0 ≤ x → x + h + L ≤ c → fwdStep h (fwdStep L D) x = 0 := by
    intro x hx0 hxc
    have hdvd := mixed_fwdStep_dvd hp hr hpr heh1 hehQ (hel1.trans helL) hx0 hxc hcap_p hcap_r
    have habs := abs_mixed_fwdStep_le_two_mul_width hx0 hh_pos.le hL_pos.le hxc hw
    exact eq_zero_of_dvd_and_abs_lt hM1_pos hdvd (lt_of_le_of_lt habs hthresh1)
  have hvan_Ql : ∀ x : ℤ, 0 ≤ x → x + Q + l ≤ c → fwdStep Q (fwdStep l D) x = 0 := by
    intro x hx0 hxc
    have hdvd := mixed_fwdStep_dvd hp hr hpr (heh1.trans hehQ) le_rfl hel1 hx0 hxc
      hcap_p (hcap_r.mono_cap helL)
    have habs := abs_mixed_fwdStep_le_two_mul_width hx0 hQ_pos.le hl_pos.le hxc hw
    exact eq_zero_of_dvd_and_abs_lt hM2_pos hdvd (lt_of_le_of_lt habs hthresh2)
  -- 2. Coprime bi-periodicity and telescoping collapse `F_fn = Δ_h Δ_l D = 0` on `[0, c - h - l]`:
  let F_fn : ℤ → ℤ := fwdStep h (fwdStep l D)
  have hper_FL : ∀ x : ℤ, 0 ≤ x → x + L ≤ c - h - l → F_fn (x + L) = F_fn x := by
    intro x hx0 hxc
    have hdiff : F_fn (x + L) - F_fn x =
        fwdStep h (fwdStep L D) (x + l) - fwdStep h (fwdStep L D) x := by
      dsimp [F_fn, fwdStep]
      have h1 : D (x + L + h + l) = D (x + l + h + L) := congrArg D (by ring)
      have h2 : D (x + L + h) = D (x + h + L) := congrArg D (by ring)
      have h3 : D (x + L + l) = D (x + l + L) := congrArg D (by ring)
      have h4 : D (x + h + l) = D (x + l + h) := congrArg D (by ring)
      rw [h1, h2, h3, h4]
      ring
    have hv1 := hvan_hL (x + l) (by omega) (by omega)
    have hv2 := hvan_hL x hx0 (by omega)
    linarith
  have hper_FQ : ∀ x : ℤ, 0 ≤ x → x + Q ≤ c - h - l → F_fn (x + Q) = F_fn x := by
    intro x hx0 hxc
    have hdiff : F_fn (x + Q) - F_fn x =
        fwdStep Q (fwdStep l D) (x + h) - fwdStep Q (fwdStep l D) x := by
      dsimp [F_fn, fwdStep]
      have h1 : D (x + Q + h + l) = D (x + h + Q + l) := congrArg D (by ring)
      have h2 : D (x + Q + h) = D (x + h + Q) := congrArg D (by ring)
      rw [h1, h2]
      ring
    have hv1 := hvan_Ql (x + h) (by omega) (by omega)
    have hv2 := hvan_Ql x hx0 (by omega)
    linarith
  have hcop_QL : IsCoprime Q L := (hcop_pr.pow_left).pow_right
  have hF_const : ∀ x : ℤ, 0 ≤ x → x ≤ c - h - l → F_fn x = F_fn 0 :=
    eq_const_of_coprime_periods_on_Icc (by omega) (by omega)
      (by linarith)
      hcop_QL hper_FQ hper_FL
  let M_nat : ℕ := r ^ (e_L - e_l)
  have hM_nat_pos : 1 ≤ M_nat := Nat.one_le_pow _ r hr.pos
  have hMl_eq : (M_nat : ℤ) * l = L := by
    change ((r ^ (e_L - e_l) : ℕ) : ℤ) * (r : ℤ) ^ e_l = (r : ℤ) ^ e_L
    push_cast
    rw [← pow_add, Nat.sub_add_cancel helL]
  have htel : ∑ j ∈ range M_nat, F_fn ((j : ℤ) * l) = fwdStep h (fwdStep L D) 0 := by
    have hF_rw : ∀ y : ℤ, F_fn y = fwdStep l (fwdStep h D) y := fun y ↦ fwdStep_comm h l D y
    simp_rw [hF_rw]
    have := fwdStep_telescopes l (fwdStep h D) 0 M_nat
    simp only [zero_add] at this
    rw [this, hMl_eq, fwdStep_comm]
  have hF0_zero : F_fn 0 = 0 := by
    have hv0 : fwdStep h (fwdStep L D) 0 = 0 :=
      hvan_hL 0 le_rfl (by linarith)
    rw [hv0] at htel
    have hsum_const : ∑ j ∈ range M_nat, F_fn ((j : ℤ) * l) = (M_nat : ℤ) * F_fn 0 := by
      have hterm : ∀ j ∈ range M_nat, F_fn ((j : ℤ) * l) = F_fn 0 := by
        intro j hj
        rw [mem_range] at hj
        have hj0 : 0 ≤ (j : ℤ) * l := mul_nonneg (Nat.cast_nonneg j) hl_pos.le
        have hj_le : (j : ℤ) * l ≤ L - l := by
          have : (j : ℤ) ≤ (M_nat : ℤ) - 1 := by omega
          have := mul_le_mul_of_nonneg_right this hl_pos.le
          linarith
        exact hF_const ((j : ℤ) * l) hj0 (by linarith)
      rw [sum_congr rfl hterm, sum_const, card_range, nsmul_eq_mul]
    rw [hsum_const] at htel
    exact (mul_eq_zero.mp htel).resolve_left (by omega : (M_nat : ℤ) ≠ 0)
  have hF_zero : ∀ x : ℤ, 0 ≤ x → x ≤ c - h - l → F_fn x = 0 := fun x hx0 hxc ↦
    (hF_const x hx0 hxc).trans hF0_zero
  -- 3. `g = Δ_h D` is `l`-periodic on `[0, c - h]`; construct `μ`, `V`, and `U`:
  let g : ℤ → ℤ := fwdStep h D
  have hg_per : ∀ x : ℤ, 0 ≤ x → x + l ≤ c - h → g (x + l) = g x := by
    intro x hx0 hxc
    have : g (x + l) - g x = F_fn x := by
      dsimp [g, F_fn]
      rw [fwdStep_comm]
      rfl
    have h0 := hF_zero x hx0 (by omega)
    linarith
  have hg_mod : ∀ x : ℤ, 0 ≤ x → x ≤ c - h → g x = g (x % l) :=
    periodic_on_Icc_mod (by omega) hg_per
  let l_nat : ℕ := r ^ e_l
  let h_nat : ℕ := p ^ e_h
  have hl_nat_pos : 1 ≤ l_nat := Nat.one_le_pow _ r hr.pos
  have hh_nat_pos : 1 ≤ h_nat := Nat.one_le_pow _ p hp.pos
  have hl_cast : (l_nat : ℤ) = l := by simp [l_nat, l]
  have hh_cast : (h_nat : ℤ) = h := by simp [h_nat, h]
  have hh_q_ne : (h : ℚ) ≠ 0 := by exact_mod_cast hh_pos.ne'
  have hl_q_ne : (l : ℚ) ≠ 0 := by exact_mod_cast hl_pos.ne'
  let μ : ℚ := (∑ j ∈ range l_nat, (g (j : ℤ) : ℚ)) / ((h : ℚ) * (l : ℚ))
  let ψ : ℤ → ℚ := fun x ↦ (g x : ℚ) - μ * (h : ℚ)
  have hψ_sum : ∑ j ∈ range l_nat, ψ (j : ℤ) = 0 := by
    dsimp [ψ]
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    have hl_q_cast : ((l_nat : ℚ)) = (l : ℚ) := by exact_mod_cast hl_cast
    rw [hl_q_cast]
    dsimp [μ]
    field_simp [hh_q_ne, hl_q_ne]
    ring
  have hcop_hl : IsCoprime h (l_nat : ℤ) := by
    rw [hl_cast]
    exact (hcop_pr.pow_left).pow_right
  obtain ⟨V, hV0, hV_per_nat, hV_step_nat⟩ := solveCyclicCoboundary hl_nat_pos hcop_hl hψ_sum
  have hV_per : ∀ x : ℤ, V (x + l) = V x := by simpa [hl_cast] using hV_per_nat
  have hV_step : ∀ x : ℤ, V (x + h) - V x = (g (x % l) : ℚ) - μ * (h : ℚ) := by
    simpa [hl_cast, ψ] using hV_step_nat
  let U_raw : ℤ → ℚ := fun x ↦ (D x : ℚ) - μ * (x : ℚ) - V x
  have hU_raw0 : U_raw 0 = 0 := by simp [U_raw, hD0, hV0]
  have hU_raw_per : ∀ x : ℤ, 0 ≤ x → x + h ≤ c → U_raw (x + h) = U_raw x := by
    intro x hx0 hxc
    have hg_eq : g x = g (x % l) := hg_mod x hx0 (by omega)
    have hdiff : U_raw (x + h) - U_raw x =
        (g x : ℚ) - μ * (h : ℚ) - (V (x + h) - V x) := by
      dsimp [U_raw, g, fwdStep]
      push_cast
      ring
    rw [hV_step x, hg_eq] at hdiff
    linarith
  have hU_raw_mod : ∀ x : ℤ, 0 ≤ x → x ≤ c → U_raw x = U_raw (x % h) := by
    have hstep_nat : ∀ (k : ℕ) (y : ℤ), 0 ≤ y → y + (k : ℤ) * h ≤ c →
        U_raw (y + (k : ℤ) * h) = U_raw y := by
      intro k
      induction k with
      | zero => intro y _ _; simp
      | succ t ih =>
        intro y hy0 hyc
        have h1 : y + ((t + 1 : ℕ) : ℤ) * h = (y + (t : ℤ) * h) + h := by push_cast; ring
        rw [h1]
        have hyt0 : 0 ≤ y + (t : ℤ) * h := by
          have : (0 : ℤ) ≤ (t : ℤ) * h := mul_nonneg (Nat.cast_nonneg t) hh_pos.le
          omega
        rw [hU_raw_per _ hyt0 (h1 ▸ hyc)]
        exact ih y hy0 (by linarith)
    intro x hx0 hxc
    have hq_nn : 0 ≤ x / h := Int.ediv_nonneg hx0 hh_pos.le
    let k : ℕ := (x / h).toNat
    have hk_eq : (k : ℤ) = x / h := Int.toNat_of_nonneg hq_nn
    have hx_decomp : (x % h) + (k : ℤ) * h = x := by
      rw [hk_eq, mul_comm, add_comm]
      exact Int.mul_ediv_add_emod x h
    have hr0 : 0 ≤ x % h := Int.emod_nonneg x hh_pos.ne'
    have := hstep_nat k (x % h) hr0 (hx_decomp.symm ▸ hxc)
    rwa [hx_decomp] at this
  let U : ℤ → ℚ := fun x ↦ U_raw (x % h)
  have hU0 : U 0 = 0 := by simp [U, hU_raw0]
  have hU_per : ∀ x : ℤ, U (x + h) = U x := by
    intro x
    dsimp [U]
    rw [Int.add_emod_right]
  have hdecomp : ∀ x ∈ Set.Icc 0 c, (D x : ℚ) = μ * (x : ℚ) + U x + V x := by
    intro x ⟨hx0, hxc⟩
    dsimp [U]
    rw [← hU_raw_mod x hx0 hxc]
    dsimp [U_raw]
    ring
  -- 4. Prove `p * l * μ ∈ ℤ`, `r * h * μ ∈ ℤ`, hence `p * r * μ ∈ ℤ`:
  have hU_per_Q : ∀ x : ℤ, U (x + Q) = U x := by
    intro x
    dsimp [U]
    have hQdvd : h ∣ Q := pow_dvd_pow (p : ℤ) hehQ
    rcases hQdvd with ⟨kQ, hkQ⟩
    rw [hkQ, mul_comm h kQ, Int.add_mul_emod_self_right]
  have hV_per_L : ∀ x : ℤ, V (x + L) = V x := by
    intro x
    have hmV := periodic_global_mod_rat hl_pos hV_per
    rw [hmV (x + L), hmV x]
    have hLdvd : l ∣ L := pow_dvd_pow (r : ℤ) helL
    rcases hLdvd with ⟨kL, hkL⟩
    rw [hkL, mul_comm l kL, Int.add_mul_emod_self_right]
  let A_Q : ℤ := (p : ℤ) ^ (e_Q - 1)
  let B_L : ℤ := (r : ℤ) ^ (e_L - 1)
  have hQ_split : Q = (p : ℤ) * A_Q := by
    dsimp [Q, A_Q]
    have : 1 ≤ e_Q := heh1.trans hehQ
    cases e_Q with
    | zero => omega
    | succ t => simp [pow_succ']
  have hL_split : L = (r : ℤ) * B_L := by
    dsimp [L, B_L]
    have : 1 ≤ e_L := hel1.trans helL
    cases e_L with
    | zero => omega
    | succ t => simp [pow_succ']
  have hAQ_pos : 0 < A_Q := pow_pos hp_pos _
  have hBL_pos : 0 < B_L := pow_pos hr_pos _
  have hQ_step_inc : ∀ x : ℤ, 0 ≤ x → x < l →
      ∃ m_Q : ℤ, μ * (Q : ℚ) + V (x + Q) - V x = (A_Q : ℚ) * (m_Q : ℚ) := by
    intro x hx0 hxl
    have hxc : x ≤ c := by dsimp [h, Q, l, L] at hfit hxl; omega
    have hxQc : x + Q ≤ c := by dsimp [h, Q, l, L] at hfit hxl ⊢; omega
    have hdvd : A_Q ∣ D (x + Q) - D x :=
      hcap_p ⟨by omega, hxQc⟩ ⟨hx0, hxc⟩ e_Q (heh1.trans hehQ) le_rfl ⟨1, by dsimp [Q]; ring⟩
    rcases hdvd with ⟨m_Q, hm_Q⟩
    refine ⟨m_Q, ?_⟩
    have h1 := hdecomp x ⟨hx0, hxc⟩
    have h2 := hdecomp (x + Q) ⟨by omega, hxQc⟩
    have hsub : (D (x + Q) : ℚ) - (D x : ℚ) = μ * (Q : ℚ) + V (x + Q) - V x := by
      rw [h1, h2, hU_per_Q x]
      push_cast
      ring
    have hm_cast : (D (x + Q) : ℚ) - (D x : ℚ) = (A_Q : ℚ) * (m_Q : ℚ) := by
      exact_mod_cast hm_Q
    linarith
  have hL_step_inc : ∀ x : ℤ, 0 ≤ x → x < h →
      ∃ m_L : ℤ, μ * (L : ℚ) + U (x + L) - U x = (B_L : ℚ) * (m_L : ℚ) := by
    intro x hx0 hxh
    have hxc : x ≤ c := by dsimp [h, Q, l, L] at hfit hxh; omega
    have hxLc : x + L ≤ c := by dsimp [h, Q, l, L] at hfit hxh ⊢; omega
    have hdvd : B_L ∣ D (x + L) - D x :=
      hcap_r ⟨by omega, hxLc⟩ ⟨hx0, hxc⟩ e_L (hel1.trans helL) le_rfl ⟨1, by dsimp [L]; ring⟩
    rcases hdvd with ⟨m_L, hm_L⟩
    refine ⟨m_L, ?_⟩
    have h1 := hdecomp x ⟨hx0, hxc⟩
    have h2 := hdecomp (x + L) ⟨by omega, hxLc⟩
    have hsub : (D (x + L) : ℚ) - (D x : ℚ) = μ * (L : ℚ) + U (x + L) - U x := by
      rw [h1, h2, hV_per_L x]
      push_cast
      ring
    have hm_cast : (D (x + L) : ℚ) - (D x : ℚ) = (B_L : ℚ) * (m_L : ℚ) := by
      exact_mod_cast hm_L
    linarith
  have hpl_int : ∃ A_int : ℤ, (((p : ℤ) * l : ℤ) : ℚ) * μ = (A_int : ℚ) := by
    have haux : ∀ j : ℕ, ∃ m : ℤ, j < l_nat →
        μ * (Q : ℚ) + V ((j : ℤ) + Q) - V (j : ℤ) = (A_Q : ℚ) * (m : ℚ) := by
      intro j
      by_cases hj : j < l_nat
      · obtain ⟨m, hm⟩ := hQ_step_inc (j : ℤ) (Nat.cast_nonneg j)
          (by rw [← hl_cast]; exact_mod_cast hj)
        exact ⟨m, fun _ ↦ hm⟩
      · exact ⟨0, fun h ↦ (hj h).elim⟩
    choose m_Q hm_Q using haux
    refine ⟨∑ j ∈ range l_nat, m_Q j, ?_⟩
    have hsum_eq : ∑ j ∈ range l_nat, (μ * (Q : ℚ) + V ((j : ℤ) + Q) - V (j : ℤ)) =
        ∑ j ∈ range l_nat, (A_Q : ℚ) * (m_Q j : ℚ) :=
      sum_congr rfl fun j hj ↦ hm_Q j (mem_range.mp hj)
    have hV_cancel : ∑ j ∈ range l_nat, V ((j : ℤ) + Q) = ∑ j ∈ range l_nat, V (j : ℤ) :=
      sum_range_periodic_shift_rat hl_nat_pos (by simpa [hl_cast] using hV_per) Q
    have hlhs : ∑ j ∈ range l_nat, (μ * (Q : ℚ) + V ((j : ℤ) + Q) - V (j : ℤ)) =
        (l : ℚ) * (μ * (Q : ℚ)) := by
      rw [sum_sub_distrib, sum_add_distrib, hV_cancel, sum_const, card_range, nsmul_eq_mul]
      have hl_q_cast : (l_nat : ℚ) = (l : ℚ) := by exact_mod_cast hl_cast
      rw [hl_q_cast]
      ring
    have hrhs : ∑ j ∈ range l_nat, (A_Q : ℚ) * (m_Q j : ℚ) =
        (A_Q : ℚ) * ((∑ j ∈ range l_nat, m_Q j : ℤ) : ℚ) := by
      rw [← mul_sum, Int.cast_sum]
    rw [hlhs, hrhs] at hsum_eq
    have hQ_q : (Q : ℚ) = (p : ℚ) * (A_Q : ℚ) := by exact_mod_cast hQ_split
    have hAQ_ne : (A_Q : ℚ) ≠ 0 := by exact_mod_cast hAQ_pos.ne'
    apply mul_left_cancel₀ hAQ_ne
    rw [hQ_q] at hsum_eq
    have hcast_pl : (((p : ℤ) * l : ℤ) : ℚ) = (p : ℚ) * (l : ℚ) := by push_cast; rfl
    rw [hcast_pl]
    linarith
  have hrh_int : ∃ B_int : ℤ, (((r : ℤ) * h : ℤ) : ℚ) * μ = (B_int : ℚ) := by
    have haux : ∀ j : ℕ, ∃ m : ℤ, j < h_nat →
        μ * (L : ℚ) + U ((j : ℤ) + L) - U (j : ℤ) = (B_L : ℚ) * (m : ℚ) := by
      intro j
      by_cases hj : j < h_nat
      · obtain ⟨m, hm⟩ := hL_step_inc (j : ℤ) (Nat.cast_nonneg j)
          (by rw [← hh_cast]; exact_mod_cast hj)
        exact ⟨m, fun _ ↦ hm⟩
      · exact ⟨0, fun h ↦ (hj h).elim⟩
    choose m_L hm_L using haux
    refine ⟨∑ j ∈ range h_nat, m_L j, ?_⟩
    have hsum_eq : ∑ j ∈ range h_nat, (μ * (L : ℚ) + U ((j : ℤ) + L) - U (j : ℤ)) =
        ∑ j ∈ range h_nat, (B_L : ℚ) * (m_L j : ℚ) :=
      sum_congr rfl fun j hj ↦ hm_L j (mem_range.mp hj)
    have hU_cancel : ∑ j ∈ range h_nat, U ((j : ℤ) + L) = ∑ j ∈ range h_nat, U (j : ℤ) :=
      sum_range_periodic_shift_rat hh_nat_pos (by simpa [hh_cast] using hU_per) L
    have hlhs : ∑ j ∈ range h_nat, (μ * (L : ℚ) + U ((j : ℤ) + L) - U (j : ℤ)) =
        (h : ℚ) * (μ * (L : ℚ)) := by
      rw [sum_sub_distrib, sum_add_distrib, hU_cancel, sum_const, card_range, nsmul_eq_mul]
      have hh_q_cast : (h_nat : ℚ) = (h : ℚ) := by exact_mod_cast hh_cast
      rw [hh_q_cast]
      ring
    have hrhs : ∑ j ∈ range h_nat, (B_L : ℚ) * (m_L j : ℚ) =
        (B_L : ℚ) * ((∑ j ∈ range h_nat, m_L j : ℤ) : ℚ) := by
      rw [← mul_sum, Int.cast_sum]
    rw [hlhs, hrhs] at hsum_eq
    have hL_q : (L : ℚ) = (r : ℚ) * (B_L : ℚ) := by exact_mod_cast hL_split
    have hBL_ne : (B_L : ℚ) ≠ 0 := by exact_mod_cast hBL_pos.ne'
    apply mul_left_cancel₀ hBL_ne
    rw [hL_q] at hsum_eq
    have hcast_rh : (((r : ℤ) * h : ℤ) : ℚ) = (r : ℚ) * (h : ℚ) := by push_cast; rfl
    rw [hcast_rh]
    linarith
  rcases hpl_int with ⟨A_int, hA_int⟩
  rcases hrh_int with ⟨B_int, hB_int⟩
  have hpr_int : ∃ m_μ : ℤ, ((p : ℤ) * (r : ℤ) : ℚ) * μ = (m_μ : ℚ) := by
    have hcop_sub : IsCoprime ((r : ℤ) ^ (e_l - 1)) ((p : ℤ) ^ (e_h - 1)) :=
      ((hcop_pr.symm).pow_left).pow_right
    rcases hcop_sub with ⟨u_b, v_b, hbez⟩
    have hl_sub : l = (r : ℤ) * (r : ℤ) ^ (e_l - 1) := by
      dsimp [l]
      cases e_l with
      | zero => omega
      | succ t => simp [pow_succ']
    have hh_sub : h = (p : ℤ) * (p : ℤ) ^ (e_h - 1) := by
      dsimp [h]
      cases e_h with
      | zero => omega
      | succ t => simp [pow_succ']
    refine ⟨u_b * A_int + v_b * B_int, ?_⟩
    have hbez_q : (u_b : ℚ) * (((r : ℤ) ^ (e_l - 1) : ℤ) : ℚ) +
        (v_b : ℚ) * (((p : ℤ) ^ (e_h - 1) : ℤ) : ℚ) = 1 := by
      exact_mod_cast hbez
    have hpl_q : (((p : ℤ) * l : ℤ) : ℚ) =
        ((p : ℤ) * (r : ℤ) : ℚ) * (((r : ℤ) ^ (e_l - 1) : ℤ) : ℚ) := by
      push_cast [hl_sub]; ring
    have hrh_q : (((r : ℤ) * h : ℤ) : ℚ) =
        ((p : ℤ) * (r : ℤ) : ℚ) * (((p : ℤ) ^ (e_h - 1) : ℤ) : ℚ) := by
      push_cast [hh_sub]; ring
    rw [hpl_q] at hA_int
    rw [hrh_q] at hB_int
    push_cast
    calc ((p : ℚ) * (r : ℚ)) * μ
        = ((p : ℚ) * (r : ℚ)) * μ *
            ((u_b : ℚ) * (((r : ℤ) ^ (e_l - 1) : ℤ) : ℚ) +
              (v_b : ℚ) * (((p : ℤ) ^ (e_h - 1) : ℤ) : ℚ)) := by
            rw [hbez_q, mul_one]
      _ = (u_b : ℚ) * (((p : ℤ) * (r : ℤ) : ℚ) * (((r : ℤ) ^ (e_l - 1) : ℤ) : ℚ) * μ) +
            (v_b : ℚ) * (((p : ℤ) * (r : ℤ) : ℚ) * (((p : ℤ) ^ (e_h - 1) : ℤ) : ℚ) * μ) := by
            push_cast; ring
      _ = (u_b : ℚ) * (A_int : ℚ) + (v_b : ℚ) * (B_int : ℚ) := by rw [hA_int, hB_int]
  -- 5. Deduce `U(x) ∈ (L / (p * r)) ℤ` and `V(x) ∈ (Q / (p * r)) ℤ`:
  rcases hpr_int with ⟨m_μ, hm_μ⟩
  have hp_q_ne : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hr_q_ne : (r : ℚ) ≠ 0 := by exact_mod_cast hr.ne_zero
  have hV_lat : ∀ x : ℤ, ∃ v : ℤ, V x = ((Q : ℚ) / ((p : ℚ) * (r : ℚ))) * (v : ℚ) := by
    apply lattice_of_coprime_step_lattice (by omega : 1 ≤ l) hV0 hV_per
      ((hcop_pr.pow_left).pow_right)
    intro r₀ hr0 hrl
    obtain ⟨m_Q, hm_Q⟩ := hQ_step_inc r₀ hr0 hrl
    refine ⟨(r : ℤ) * m_Q - m_μ, ?_⟩
    have hQ_q : (Q : ℚ) = (p : ℚ) * (A_Q : ℚ) := by exact_mod_cast hQ_split
    have hμ_eq : μ = (m_μ : ℚ) / ((p : ℚ) * (r : ℚ)) := by
      apply mul_left_cancel₀ (mul_ne_zero hp_q_ne hr_q_ne)
      rw [mul_div_cancel₀ _ (mul_ne_zero hp_q_ne hr_q_ne)]
      simpa using hm_μ
    have hinc : V (r₀ + Q) - V r₀ = (A_Q : ℚ) * (m_Q : ℚ) - μ * (Q : ℚ) := by linarith
    rw [hinc, hμ_eq, hQ_q]
    push_cast
    field_simp [hp_q_ne, hr_q_ne]
  have hU_lat : ∀ x : ℤ, ∃ u : ℤ, U x = ((L : ℚ) / ((p : ℚ) * (r : ℚ))) * (u : ℚ) := by
    apply lattice_of_coprime_step_lattice (by omega : 1 ≤ h) hU0 hU_per
      (((hcop_pr.symm).pow_left).pow_right)
    intro r₀ hr0 hrh
    obtain ⟨m_L, hm_L⟩ := hL_step_inc r₀ hr0 hrh
    refine ⟨(p : ℤ) * m_L - m_μ, ?_⟩
    have hL_q : (L : ℚ) = (r : ℚ) * (B_L : ℚ) := by exact_mod_cast hL_split
    have hμ_eq : μ = (m_μ : ℚ) / ((p : ℚ) * (r : ℚ)) := by
      apply mul_left_cancel₀ (mul_ne_zero hp_q_ne hr_q_ne)
      rw [mul_div_cancel₀ _ (mul_ne_zero hp_q_ne hr_q_ne)]
      simpa using hm_μ
    have hinc : U (r₀ + L) - U r₀ = (B_L : ℚ) * (m_L : ℚ) - μ * (L : ℚ) := by linarith
    rw [hinc, hμ_eq, hL_q]
    push_cast
    field_simp [hp_q_ne, hr_q_ne]
  exact ⟨μ, U, V, hdecomp, hU_per, hV_per, hU0, hV0, ⟨m_μ, hm_μ⟩, hU_lat, hV_lat⟩

/-- Centered affine-error corollary of Lemma 5.4 (`4 * E < min ((h/p)*(L/r)) ((Q/p)*(l/r))`). -/
theorem lemma54_periodic_separation_of_affine_error
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {p r e_h e_Q e_l e_L : ℕ} (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r)
    (heh1 : 1 ≤ e_h) (hehQ : e_h ≤ e_Q) (hel1 : 1 ≤ e_l) (helL : e_l ≤ e_L)
    {c : ℤ} (hfit : (p : ℤ) ^ e_h + (r : ℤ) ^ e_l + (p : ℤ) ^ e_Q + (r : ℤ) ^ e_L ≤ c)
    {D : ℤ → ℤ} (hD0 : D 0 = 0)
    (hcap_p : IsCappedPrimeJetOn p e_Q (Set.Icc 0 c) D)
    (hcap_r : IsCappedPrimeJetOn r e_L (Set.Icc 0 c) D)
    {s t E : F} (herr : HasAffineErrorOn (Set.Icc 0 c) D s t E)
    (hthresh : 4 * E <
      min ((((p : ℤ) ^ (e_h - 1) * (r : ℤ) ^ (e_L - 1) : ℤ) : F))
          ((((p : ℤ) ^ (e_Q - 1) * (r : ℤ) ^ (e_l - 1) : ℤ) : F))) :
    ∃ (μ : ℚ) (U V : ℤ → ℚ),
      (∀ x ∈ Set.Icc 0 c, (D x : ℚ) = μ * (x : ℚ) + U x + V x) ∧
      (∀ x : ℤ, U (x + (p : ℤ) ^ e_h) = U x) ∧
      (∀ x : ℤ, V (x + (r : ℤ) ^ e_l) = V x) ∧
      U 0 = 0 ∧ V 0 = 0 ∧
      (∃ m_μ : ℤ, ((p : ℤ) * (r : ℤ) : ℚ) * μ = (m_μ : ℚ)) ∧
      (∀ x : ℤ, ∃ u : ℤ, U x = ((((r : ℤ) ^ e_L : ℤ) : ℚ) / ((p : ℚ) * (r : ℚ))) * (u : ℚ)) ∧
      (∀ x : ℤ, ∃ v : ℤ, V x = ((((p : ℤ) ^ e_Q : ℤ) : ℚ) / ((p : ℚ) * (r : ℚ))) * (v : ℚ)) := by
  have hw := hasResidualWidthOn_of_hasAffineErrorOn herr
  have h2w : 2 * (2 * E) = 4 * E := by ring
  exact lemma54_periodic_separation hp hr hpr heh1 hehQ hel1 helL hfit hD0 hcap_p hcap_r hw
    (h2w.symm ▸ hthresh)

end MixedDifferencesPeriodicSeparation

/-! ## Section 4: Ultrametric CRT All-`ℤ` Extension & Theorem 5.1 Infinite-Cap Exact Minimum -/

section UltrametricExtensionAndTheorem51

/-- Simultaneous Chinese Remainder Theorem across any finite set `s : Finset ℕ` of primes. -/
lemma prime_finset_crt (s : Finset ℕ) (e : ℕ → ℕ) (res : ℕ → ℤ)
    (hs : ∀ p ∈ s, p.Prime) :
    ∃ z : ℤ, ∀ p ∈ s, (p : ℤ) ^ e p ∣ z - res p := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert p t hp ih =>
    obtain ⟨a, ha⟩ := ih (fun q hq ↦ hs q (mem_insert_of_mem hq))
    let M : ℤ := ∏ q ∈ t, (q : ℤ) ^ e q
    have hc : IsCoprime ((p : ℤ) ^ e p) M := by
      apply IsCoprime.prod_right
      intro q hq
      have hh := Nat.coprime_primes (hs p (mem_insert_self _ _)) (hs q (mem_insert_of_mem hq))
      exact (hh.mpr (by rintro rfl; exact hp hq)).isCoprime.pow
    rcases hc with ⟨u, v, huv⟩
    refine ⟨a + M * (v * (res p - a)), ?_⟩
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · refine ⟨u * (a - res q), ?_⟩
      linear_combination (res q - a) * huv
    · rw [add_sub_right_comm]
      exact dvd_add (ha q hq)
        (dvd_mul_of_dvd_left (dvd_prod_of_mem (fun l : ℕ ↦ (l : ℤ) ^ e l) hq) _)

/-- **Ultrametric Nearest-Neighbor + CRT Single-Site Value (`Jet-extensions.tex`
lines 1486–1491):**
Given a finite configuration `A : Finset ℤ` and `f : ℤ → ℤ` satisfying infinite-cap congruences at
every prime `p ∈ P`, any new integer `x ∉ A` has a value `z : ℤ` compatible with all `y ∈ A`
across every prime `p ∈ P` and every level `k ≥ 1`. -/
lemma extend_primeSet_value
    {P : Set ℕ} (hP : ∀ p ∈ P, p.Prime)
    {A : Finset ℤ} {f : ℤ → ℤ} (hf : PrimeSetJetOn P (A : Set ℤ) f)
    (x : ℤ) (hx : x ∉ A) :
    ∃ z : ℤ, ∀ p ∈ P, ∀ y ∈ A, ∀ k : ℕ, 1 ≤ k →
      ((p : ℤ) ^ k ∣ x - y) → ((p : ℤ) ^ (k - 1) ∣ z - f y) := by
  classical
  by_cases ha : A.Nonempty
  · choose b hb hmax using fun p : ℕ ↦
      Finset.exists_mem_eq_sup A ha (fun y ↦ padicValInt p (x - y))
    let prodDiff : ℤ := ∏ y ∈ A, (x - y)
    have hprod_ne : prodDiff ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun y hy ↦ sub_ne_zero.mpr fun heq ↦ hx (heq ▸ hy)
    let s : Finset ℕ := prodDiff.natAbs.primeFactors.filter (fun p ↦ p ∈ P)
    obtain ⟨z, hz⟩ := prime_finset_crt s
      (fun p ↦ padicValInt p (x - b p) - 1)
      (fun p ↦ f (b p))
      (fun p hp ↦ (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).1)
    refine ⟨z, ?_⟩
    intro p hpP y hy k hk1 hd
    by_cases hk_one : k = 1
    · subst hk_one; simp
    · have hp_prime : p.Prime := hP p hpP
      have : Fact p.Prime := ⟨hp_prime⟩
      have hxy_ne : x - y ≠ 0 := sub_ne_zero.mpr fun heq ↦ hx (heq ▸ hy)
      have hle_v : k ≤ padicValInt p (x - b p) := by
        rw [← hmax p]
        exact (((padicValInt_dvd_iff k (x - y)).mp hd).resolve_left hxy_ne).trans
          (Finset.le_sup (f := fun y ↦ padicValInt p (x - y)) hy)
      have hmem_s : p ∈ s := by
        refine mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp_prime, ?_, ?_⟩, hpP⟩
        · apply Int.natCast_dvd.mp
          have hp_dvd : (p : ℤ) ∣ x - y := by
            simpa only [pow_one] using (pow_dvd_pow (p : ℤ) hk1).trans hd
          exact hp_dvd.trans (dvd_prod_of_mem (fun w ↦ x - w) hy)
        · exact Int.natAbs_ne_zero.mpr hprod_ne
      have hb_dvd : (p : ℤ) ^ k ∣ x - b p :=
        (pow_dvd_pow (p : ℤ) hle_v).trans (padicValInt_dvd _)
      have hz_b : (p : ℤ) ^ (k - 1) ∣ z - f (b p) :=
        (pow_dvd_pow (p : ℤ) (by omega : k - 1 ≤ padicValInt p (x - b p) - 1)).trans (hz p hmem_s)
      have hb_y : (p : ℤ) ^ (k - 1) ∣ f (b p) - f y := by
        have hdiff_by : (p : ℤ) ^ k ∣ b p - y := by
          have : b p - y = (x - y) - (x - b p) := by ring
          rw [this]
          exact dvd_sub hd hb_dvd
        exact hf p hpP (hb p) hy k hk1 hdiff_by
      have hsum := dvd_add hz_b hb_y
      simpa only [sub_add_sub_cancel] using hsum
  · exact ⟨0, fun _ _ y hy ↦ (ha ⟨y, hy⟩).elim⟩

/-- One-site extension of `PrimeSetJetOn P` from `A` to `insert x A`. -/
lemma extend_primeSet_one
    {P : Set ℕ} (hP : ∀ p ∈ P, p.Prime)
    {A : Finset ℤ} {f : ℤ → ℤ} (hf : PrimeSetJetOn P (A : Set ℤ) f) (x : ℤ) :
    ∃ g : ℤ → ℤ, PrimeSetJetOn P ((insert x A : Finset ℤ) : Set ℤ) g ∧
      ∀ z ∈ A, g z = f z := by
  classical
  by_cases hx : x ∈ A
  · exact ⟨f, by rwa [insert_eq_of_mem hx], fun _ _ ↦ rfl⟩
  · obtain ⟨u, hu⟩ := extend_primeSet_value hP hf x hx
    let g : ℤ → ℤ := Function.update f x u
    have hagree : ∀ z ∈ A, g z = f z := fun z hz ↦
      Function.update_of_ne (by rintro rfl; exact hx hz) _ _
    have hgx : g x = u := Function.update_self _ _ _
    refine ⟨g, ?_, hagree⟩
    intro p hpP y hy z hz k hk1 hd
    rw [coe_insert, Set.mem_insert_iff] at hy hz
    rcases hy with hyx | hyA <;> rcases hz with hzx | hzA
    · rw [hyx, hzx]; simp
    · rw [hyx] at hd ⊢
      rw [hgx, hagree z hzA]
      exact hu p hpP z hzA k hk1 hd
    · rw [hzx] at hd ⊢
      rw [hgx, hagree y hyA]
      have hd_sym : (p : ℤ) ^ k ∣ x - y := by
        have : x - y = -(y - x) := by ring
        rw [this]
        exact hd.neg_right
      have hu_sym := hu p hpP y hyA k hk1 hd_sym
      have : f y - u = -(u - f y) := by ring
      rw [this]
      exact hu_sym.neg_right
    · rw [hagree y hyA, hagree z hzA]
      exact hf p hpP hyA hzA k hk1 hd

/-- **All-`ℤ` Ultrametric CRT Extension (`Jet-extensions.tex` lines 1485–1491):**
Every finite-domain assignment `f : ℤ → ℤ` satisfying infinite-cap congruences on `A : Finset ℤ`
at a selected set of primes `P` extends to a single map `g : ℤ → ℤ` agreeing with `f` on `A` and
satisfying infinite-cap congruences across **all** integers at every prime `p ∈ P`. -/
theorem extend_primeSet_to_Z
    {P : Set ℕ} (hP : ∀ p ∈ P, p.Prime)
    {A : Finset ℤ} {f : ℤ → ℤ} (hf : PrimeSetJetOn P (A : Set ℤ) f) :
    ∃ g : ℤ → ℤ, (∀ z ∈ A, g z = f z) ∧ PrimeSetJetOn P Set.univ g := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat ℤ
  let S : ℕ → Finset ℤ := fun n ↦ A ∪ (range n).image e
  have hstep_set : ∀ n : ℕ, S (n + 1) = insert (e n) (S n) := fun n ↦ by
    simp only [S, range_add_one, image_insert, union_insert]
  let Cfg (n : ℕ) := {u : ℤ → ℤ // PrimeSetJetOn P ((S n : Finset ℤ) : Set ℤ) u}
  have hstep_fn : ∀ (n : ℕ) (u : Cfg n), ∃ v : Cfg (n + 1), ∀ z ∈ S n, v.1 z = u.1 z := by
    intro n u
    obtain ⟨v, hv, heq⟩ := extend_primeSet_one hP u.2 (e n)
    exact ⟨⟨v, by rw [hstep_set]; exact hv⟩, heq⟩
  choose next hnext using hstep_fn
  let U : ∀ n : ℕ, Cfg n := Nat.rec
    ⟨f, by simp only [S, range_zero, image_empty, union_empty]; exact hf⟩
    next
  have hstable : ∀ {z : ℤ} {i j : ℕ}, z ∈ S i → i ≤ j →
      z ∈ S j ∧ (U j).1 z = (U i).1 z := by
    intro z i j hi hij
    induction j, hij using Nat.le_induction with
    | base => exact ⟨hi, rfl⟩
    | succ n _ ih =>
      exact ⟨by rw [hstep_set]; exact mem_insert_of_mem ih.1,
        (hnext n (U n) z ih.1).trans ih.2⟩
  let idx : ℤ → ℕ := fun x ↦ Function.surjInv he x + 1
  have hmem_idx : ∀ x : ℤ, x ∈ S (idx x) := fun x ↦
    mem_union_right _ (mem_image.mpr ⟨Function.surjInv he x,
      mem_range.mpr (Nat.lt_succ_self _), Function.surjInv_eq he x⟩)
  refine ⟨fun x ↦ (U (idx x)).1 x, ?_, ?_⟩
  · intro z hz
    exact (hstable (i := 0) (mem_union_left _ hz) (Nat.zero_le (idx z))).2
  · intro p hpP x _ y _ k hk1 hd
    obtain ⟨hx_m, hx_eq⟩ := hstable (hmem_idx x) (le_max_left (idx x) (idx y))
    obtain ⟨hy_m, hy_eq⟩ := hstable (hmem_idx y) (le_max_right (idx x) (idx y))
    dsimp only
    rw [← hx_eq, ← hy_eq]
    exact (U (max (idx x) (idx y))).2 p hpP hx_m hy_m k hk1 hd

/-- On `[0, 23^5]`, `deWegerTwoPrimeJet` already satisfies infinite-cap congruences at both `3`
and `23` (since `23^5 = 6436343 < 3^15` and `23^5 < 23^6`). -/
lemma deWegerTwoPrimeJet_fullOn_Icc :
    IsFullPrimeJetOn 3 (Set.Icc 0 (23 ^ 5)) deWegerTwoPrimeJet ∧
      IsFullPrimeJetOn 23 (Set.Icc 0 (23 ^ 5)) deWegerTwoPrimeJet := by
  constructor
  · rw [isFullPrimeJetOn_Icc_iff_capped (e := 14) (by norm_num) (by norm_num) (by norm_num)]
    intro x _ y _ k hk1 hk14 hd
    exact deWegerTwoPrimeJet_jet_three hk1 hk14 x y hd
  · rw [isFullPrimeJetOn_Icc_iff_capped (e := 5) (by norm_num) (by norm_num) (by norm_num)]
    intro x _ y _ k hk1 hk5 hd
    exact deWegerTwoPrimeJet_jet_twentyThree hk1 hk5 x y hd

/-- Exact positive attainment `+334748833 / 138` of `deWegerTwoPrimeJet` at `x = 48 ∈ [0, 23^5]`
and exact negative attainment `-334748833 / 138` at `x = 23 ∈ [0, 23^5]`. -/
theorem deWegerTwoPrimeJet_attains_extremes
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    let s : F := (54974645 : F) / 69
    let t : F := (58997 : F) / 138
    (deWegerTwoPrimeJet 48 : F) - (s * (48 : F) + t) = (334748833 : F) / 138 ∧
      (deWegerTwoPrimeJet 23 : F) - (s * (23 : F) + t) = -((334748833 : F) / 138) := by
  dsimp only
  have h48 : deWegerTwoPrimeJet 48 = 40669375 := by
    norm_num [deWegerTwoPrimeJet, deWegerRho, deWegerSigma]
  have h23 : deWegerTwoPrimeJet 23 = 15899593 := by
    norm_num [deWegerTwoPrimeJet, deWegerRho, deWegerSigma]
  rw [h48, h23]
  push_cast
  constructor <;> norm_num

/-- **All-`ℤ` Infinite-Cap `{3, 23}` Witness (`Jet-extensions.tex` Theorem 5.1(2) &
lines 1467–1491):**
There exists a global map `D : ℤ → ℤ` satisfying **all** `3`-adic and `23`-adic levels across
**all of `ℤ`** (`IsFullPrimeJet 3 D ∧ IsFullPrimeJet 23 D`), agreeing with `deWegerTwoPrimeJet` on
`[0, 23^5]`, achieving `W(D) = 3^9 * 23^4`, and having exact minimax error `334748833 / 138` on
`[0, 23^5]` (attained with opposite signs at `x = 48` and `x = 23`). -/
theorem exists_global_deWeger_full_twoPrime_witness
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    let s : F := (54974645 : F) / 69
    let t : F := (58997 : F) / 138
    let E_opt : F := (334748833 : F) / 138
    ∃ D : ℤ → ℤ,
      IsFullPrimeJet 3 D ∧
      IsFullPrimeJet 23 D ∧
      (∀ x ∈ Set.Icc 0 (23 ^ 5), D x = deWegerTwoPrimeJet x) ∧
      wronskian D 2 (23 ^ 5) = 3 ^ 9 * 23 ^ 4 ∧
      HasAffineErrorOn (Set.Icc 0 (23 ^ 5)) D s t E_opt ∧
      |(D 48 : F) - (s * (48 : F) + t)| = E_opt ∧
      |(D 23 : F) - (s * (23 : F) + t)| = E_opt := by
  dsimp only
  let P : Set ℕ := {3, 23}
  have hP : ∀ p ∈ P, p.Prime := by
    intro p hp
    rcases hp with rfl | rfl <;> norm_num
  let A : Finset ℤ := Finset.Icc 0 (23 ^ 5)
  have hA_coe : (A : Set ℤ) = Set.Icc 0 (23 ^ 5) := Finset.coe_Icc 0 (23 ^ 5)
  obtain ⟨hf3, hf23⟩ := deWegerTwoPrimeJet_fullOn_Icc
  have hfP : PrimeSetJetOn P (A : Set ℤ) deWegerTwoPrimeJet := by
    rw [hA_coe]
    intro p hp
    rcases hp with rfl | rfl
    · exact hf3
    · exact hf23
  obtain ⟨D, hagree_fin, hD_univ⟩ := extend_primeSet_to_Z hP hfP
  have hagree : ∀ x ∈ Set.Icc 0 (23 ^ 5), D x = deWegerTwoPrimeJet x := by
    intro x hx
    apply hagree_fin
    rwa [Finset.mem_Icc]
  have hD0 : D 0 = 0 := by
    rw [hagree 0 ⟨le_rfl, by norm_num⟩, deWegerTwoPrimeJet_zero]
  have hfull3 : IsFullPrimeJet 3 D :=
    isFullPrimeJet_iff_on_univ.mpr ⟨hD0, hD_univ 3 (Set.mem_insert 3 {23})⟩
  have hfull23 : IsFullPrimeJet 23 D :=
    isFullPrimeJet_iff_on_univ.mpr ⟨hD0, hD_univ 23 (Set.mem_insert_of_mem 3 rfl)⟩
  have hwron : wronskian D 2 (23 ^ 5) = 3 ^ 9 * 23 ^ 4 := by
    unfold wronskian
    rw [hagree 2 ⟨by norm_num, by norm_num⟩, hagree (23 ^ 5) ⟨by norm_num, le_rfl⟩]
    exact deWegerTwoPrimeJet_wronskian
  obtain ⟨hatt48, hatt23⟩ := deWegerTwoPrimeJet_attains_extremes (F := F)
  refine ⟨D, hfull3, hfull23, hagree, hwron, ?_, ?_, ?_⟩
  · intro x hx
    rw [hagree x hx]
    exact deWegerTwoPrimeJet_affine_error x
  · rw [hagree 48 ⟨by norm_num, by norm_num⟩, hatt48]
    exact abs_of_nonneg (by norm_num)
  · rw [hagree 23 ⟨by norm_num, by norm_num⟩, hatt23, abs_neg]
    exact abs_of_nonneg (by norm_num)

/-- Complete Diophantine parameterization `(u', v) = (-26 + 81 * k, 35 - 109 * k)` of
`109 * u' + 81 * v = 1` (`Jet-extensions.tex` lines 1510–1514). -/
theorem deWeger_det_solutions_iff (u' v : ℤ) :
    109 * u' + 81 * v = 1 ↔ ∃ k : ℤ, u' = -26 + 81 * k ∧ v = 35 - 109 * k := by
  constructor
  · intro h
    have hdvd : (81 : ℤ) ∣ (u' + 26) := by
      have hcop : IsCoprime (81 : ℤ) 109 := ⟨35, -26, by norm_num⟩
      apply hcop.dvd_of_dvd_mul_left
      refine ⟨35 - v, ?_⟩
      linarith
    rcases hdvd with ⟨k, hk⟩
    refine ⟨k, by omega, ?_⟩
    have : 81 * v = 1 - 109 * (-26 + 81 * k) := by linarith
    omega
  · rintro ⟨k, rfl, rfl⟩
    ring

/-- Opposite-sign and lower-magnitude consequences `26 ≤ |u'|`, `35 ≤ |v|`, and `u' * v < 0` for
every solution of `109 * u' + 81 * v = 1` (`Jet-extensions.tex` line 1514). -/
lemma deWeger_det_lower_bounds {u' v : ℤ} (h : 109 * u' + 81 * v = 1) :
    26 ≤ |u'| ∧ 35 ≤ |v| ∧ u' * v < 0 := by
  obtain ⟨k, rfl, rfl⟩ := (deWeger_det_solutions_iff u' v).mp h
  by_cases hk : k ≤ 0
  · have hu : -26 + 81 * k ≤ -26 := by omega
    have hv : 35 ≤ 35 - 109 * k := by omega
    refine ⟨?_, ?_, ?_⟩
    · rw [abs_of_neg (by omega)]; omega
    · rw [abs_of_pos (by omega)]; omega
    · nlinarith
  · have hk1 : 1 ≤ k := by omega
    have hu : 55 ≤ -26 + 81 * k := by omega
    have hv : 35 - 109 * k ≤ -74 := by omega
    refine ⟨?_, ?_, ?_⟩
    · rw [abs_of_pos (by omega)]; omega
    · rw [abs_of_neg (by omega)]; omega
    · nlinarith

lemma periodic_nat_mul_add {W : ℤ → ℚ} {p : ℤ} (hper : ∀ x : ℤ, W (x + p) = W x)
    (x : ℤ) (k : ℕ) :
    W (x + (k : ℤ) * p) = W x := by
  induction k with
  | zero => simp
  | succ t ih =>
    have h1 : x + ((t + 1 : ℕ) : ℤ) * p = (x + (t : ℤ) * p) + p := by push_cast; ring
    rw [h1, hper, ih]

/-- **Unconditional Universal Lower Bound (`Jet-extensions.tex` Theorem 5.1(2),
lines 1492–1534):**
Every map `D : ℤ → ℤ` with `D 0 = 0`, cap `14` at `p = 3` and cap `5` at `r = 23` on `[0, 23^5]`
(hence every infinite-cap `{3, 23}`-jet!), and `W(D) = 3^9 * 23^4` satisfies
`334748833 / 138 ≤ E` for every affine fit `|D(x) - (s * x + t)| ≤ E` on `[0, 23^5]`. -/
theorem deWeger_cap14_5_universal_lower_bound
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {D : ℤ → ℤ} (hD0 : D 0 = 0)
    (hcap3 : IsCappedPrimeJetOn 3 14 (Set.Icc 0 (23 ^ 5)) D)
    (hcap23 : IsCappedPrimeJetOn 23 5 (Set.Icc 0 (23 ^ 5)) D)
    (hwron : wronskian D 2 (23 ^ 5) = 3 ^ 9 * 23 ^ 4)
    {s t E : F} (herr : HasAffineErrorOn (Set.Icc 0 (23 ^ 5)) D s t E) :
    (334748833 : F) / 138 ≤ E := by
  by_contra hlt
  push Not at hlt
  have hp3 : Nat.Prime 3 := by norm_num
  have hr23 : Nat.Prime 23 := by norm_num
  have hthresh : 4 * E <
      min ((((3 : ℤ) ^ (8 - 1) * (23 : ℤ) ^ (4 - 1) : ℤ) : F))
          ((((3 : ℤ) ^ (14 - 1) * (23 : ℤ) ^ (2 - 1) : ℤ) : F)) := by
    have hmin_eq :
        min ((((3 : ℤ) ^ (8 - 1) * (23 : ℤ) ^ (4 - 1) : ℤ) : F))
            ((((3 : ℤ) ^ (14 - 1) * (23 : ℤ) ^ (2 - 1) : ℤ) : F)) =
        (26609229 : F) := by
      have h1 : (((3 : ℤ) ^ (8 - 1) * (23 : ℤ) ^ (4 - 1) : ℤ) : F) = (26609229 : F) := by
        norm_num
      have h2 : (((3 : ℤ) ^ (14 - 1) * (23 : ℤ) ^ (2 - 1) : ℤ) : F) = (36669429 : F) := by
        norm_num
      rw [h1, h2]
      exact min_eq_left (by norm_num)
    rw [hmin_eq]
    linarith
  -- 1. Apply Lemma 5.4 (`Q = 3^14, L = 23^4, h = 3^8, l = 23^2, c = 23^5`):
  obtain ⟨μ, U, V, hdecomp, hU_per, hV_per, hU0, hV0, _, hU_lat, hV_lat⟩ :=
    lemma54_periodic_separation_of_affine_error hp3 hr23 (by norm_num)
      (e_h := 8) (e_Q := 14) (e_l := 2) (e_L := 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (c := 23 ^ 5) (by norm_num) hD0 hcap3 (hcap23.mono_cap (by norm_num : 4 ≤ 5))
      herr hthresh
  -- 2. Extract integer coordinates `(u', v)` at `x = 2` solving `109 * u' + 81 * v = 1`:
  have hU_per' : ∀ x : ℤ, U (x + 6561) = U x := by simpa using hU_per
  have hV_per' : ∀ x : ℤ, V (x + 529) = V x := by simpa using hV_per
  obtain ⟨u, hu2⟩ := hU_lat 2
  obtain ⟨v, hv2⟩ := hV_lat 2
  have hUc : U (23 ^ 5) = U 2 := by
    have hsplit : (23 ^ 5 : ℤ) = 2 + ((981 : ℕ) : ℤ) * 6561 := by norm_num
    rw [hsplit]
    exact periodic_nat_mul_add hU_per' 2 981
  have hVc : V (23 ^ 5) = 0 := by
    have hsplit : (23 ^ 5 : ℤ) = 0 + ((12167 : ℕ) : ℤ) * 529 := by norm_num
    rw [hsplit, periodic_nat_mul_add hV_per' 0 12167, hV0]
  have hD2_q := hdecomp 2 ⟨by norm_num, by norm_num⟩
  have hDc_q := hdecomp (23 ^ 5) ⟨by norm_num, le_rfl⟩
  rw [hUc, hVc, add_zero] at hDc_q
  have hwron_q : (23 ^ 5 : ℚ) * (D 2 : ℚ) - 2 * (D (23 ^ 5) : ℚ) = (3 ^ 9 * 23 ^ 4 : ℚ) := by
    exact_mod_cast hwron
  rw [hD2_q, hDc_q, hu2, hv2] at hwron_q
  have hdioph_q : (109 : ℚ) * (u : ℚ) + 23 * 81 * (v : ℚ) = 23 := by
    norm_num at hwron_q ⊢
    linarith
  have hdioph_z : 109 * u + 23 * 81 * v = 23 := by exact_mod_cast hdioph_q
  have h23_dvd_u : (23 : ℤ) ∣ u := by
    have hcop : IsCoprime (23 : ℤ) 109 := ⟨19, -4, by norm_num⟩
    apply hcop.dvd_of_dvd_mul_left
    exact ⟨1 - 81 * v, by linarith⟩
  rcases h23_dvd_u with ⟨u', rfl⟩
  have hdet : 109 * u' + 81 * v = 1 := by omega
  -- 3. Evaluate at the three chord sites `(505197, 2965574, 3975966) ∈ [0, 23^5]`:
  have hU_505197 : U 505197 = 0 := by
    have : (505197 : ℤ) = 0 + ((77 : ℕ) : ℤ) * 6561 := by norm_num
    rw [this, periodic_nat_mul_add hU_per' 0 77, hU0]
  have hV_505197 : V 505197 = V 2 := by
    have : (505197 : ℤ) = 2 + ((955 : ℕ) : ℤ) * 529 := by norm_num
    rw [this, periodic_nat_mul_add hV_per' 2 955]
  have hU_2965574 : U 2965574 = U 2 := by
    have : (2965574 : ℤ) = 2 + ((452 : ℕ) : ℤ) * 6561 := by norm_num
    rw [this, periodic_nat_mul_add hU_per' 2 452]
  have hV_2965574 : V 2965574 = 0 := by
    have : (2965574 : ℤ) = 0 + ((5606 : ℕ) : ℤ) * 529 := by norm_num
    rw [this, periodic_nat_mul_add hV_per' 0 5606, hV0]
  have hU_3975966 : U 3975966 = 0 := by
    have : (3975966 : ℤ) = 0 + ((606 : ℕ) : ℤ) * 6561 := by norm_num
    rw [this, periodic_nat_mul_add hU_per' 0 606, hU0]
  have hV_3975966 : V 3975966 = V 2 := by
    have : (3975966 : ℤ) = 2 + ((7516 : ℕ) : ℤ) * 529 := by norm_num
    rw [this, periodic_nat_mul_add hV_per' 2 7516]
  have hx1_q : (D 505197 : ℚ) = μ * 505197 + (3 ^ 13 / 23 : ℚ) * (v : ℚ) := by
    rw [hdecomp 505197 ⟨by norm_num, by norm_num⟩, hU_505197, hV_505197, hv2]
    norm_num
  have hx2_q : (D 2965574 : ℚ) = μ * 2965574 + (23 ^ 4 / 3 : ℚ) * (u' : ℚ) := by
    rw [hdecomp 2965574 ⟨by norm_num, by norm_num⟩, hU_2965574, hV_2965574, hu2]
    push_cast; norm_num; ring
  have hx3_q : (D 3975966 : ℚ) = μ * 3975966 + (3 ^ 13 / 23 : ℚ) * (v : ℚ) := by
    rw [hdecomp 3975966 ⟨by norm_num, by norm_num⟩, hU_3975966, hV_3975966, hv2]
    norm_num
  -- Cast to `F` via `Rat.castHom F : ℚ →+* F` and apply `deWeger_two_prime_chord_lower`:
  let φ : ℚ →+* F := Rat.castHom F
  have hx1_f : (D 505197 : F) =
      φ μ * (505197 : F) + ((23 ^ 4 : F) * 0 + (3 ^ 13 / 23 : F) * (v : F)) := by
    have := congrArg φ hx1_q
    simpa [φ] using this
  have hx2_f : (D 2965574 : F) =
      φ μ * (2965574 : F) + ((23 ^ 4 / 3 : F) * (u' : F) + (3 ^ 13 : F) * 0) := by
    have := congrArg φ hx2_q
    simpa [φ] using this
  have hx3_f : (D 3975966 : F) =
      φ μ * (3975966 : F) + ((23 ^ 4 : F) * 0 + (3 ^ 13 / 23 : F) * (v : F)) := by
    have := congrArg φ hx3_q
    simpa [φ] using this
  have he1_f : |(D 505197 : F) - (s * (505197 : F) + t)| ≤ E := by
    simpa using herr 505197 ⟨by norm_num, by norm_num⟩
  have he2_f : |(D 2965574 : F) - (s * (2965574 : F) + t)| ≤ E := by
    simpa using herr 2965574 ⟨by norm_num, by norm_num⟩
  have he3_f : |(D 3975966 : F) - (s * (3975966 : F) + t)| ≤ E := by
    simpa using herr 3975966 ⟨by norm_num, by norm_num⟩
  have hchord := deWeger_two_prime_chord_lower (D := fun x ↦ (D x : F)) hdet
    hx1_f hx2_f hx3_f he1_f he2_f he3_f
  linarith [hchord.2.2.2.2.2.2.2]

/-- Global infinite-cap `{3, 23}` universal lower bound (`IsFullPrimeJet 3 D` and
`IsFullPrimeJet 23 D`). -/
theorem deWeger_full_twoPrime_universal_lower_bound
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {D : ℤ → ℤ} (hfull3 : IsFullPrimeJet 3 D) (hfull23 : IsFullPrimeJet 23 D)
    (hwron : wronskian D 2 (23 ^ 5) = 3 ^ 9 * 23 ^ 4)
    {s t E : F} (herr : HasAffineErrorOn (Set.Icc 0 (23 ^ 5)) D s t E) :
    (334748833 : F) / 138 ≤ E :=
  deWeger_cap14_5_universal_lower_bound hfull3.1
    ((hfull3.to_capped 14).on_set _) ((hfull23.to_capped 5).on_set _) hwron herr

/-- **Theorem 5.1 Master Theorem (`\ref{wl:example}`, `Jet-extensions.tex` lines 1293–1305):**
For `a = 2`, `b = 3^10 * 109`, `c = 23^5`, and target `W(D) = 3^9 * 23^4` with conditions imposed
only at `{3, 23}`:
1. With caps `10` and `5`, the exact minimax affine error on `[0, 23^5]` is `11 * 3^9 / 23`;
2. With infinite caps at both primes across all of `ℤ`, the exact minimax affine error on
   `[0, 23^5]` is `334748833 / 138`. -/
theorem theorem51_deWeger_two_prime_exact_minima
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [FloorRing F] :
    -- (1) Caps `(10, 5)` exact minimum `= 11 * 3^9 / 23`:
    ((∃ (D : ℤ → ℤ) (s t : F),
        IsCappedPrimeJet 3 10 D ∧ IsCappedPrimeJet 23 5 D ∧
        wronskian D 2 (23 ^ 5) = 3 ^ 9 * 23 ^ 4 ∧
        HasAffineErrorOn (Set.Icc 0 (23 ^ 5)) D s t ((11 * 3 ^ 9 : F) / 23)) ∧
      (∀ D : ℤ → ℤ, IsCappedPrimeJet 3 10 D → IsCappedPrimeJet 23 5 D →
        wronskian D 2 (23 ^ 5) = 3 ^ 9 * 23 ^ 4 →
        ∀ s t E : F, HasAffineErrorOn (Set.Icc 0 (23 ^ 5)) D s t E →
        (11 * 3 ^ 9 : F) / 23 ≤ E)) ∧
    -- (2) Infinite caps at `{3, 23}` exact minimum `= 334748833 / 138`:
    ((∃ (D : ℤ → ℤ) (s t : F),
        IsFullPrimeJet 3 D ∧ IsFullPrimeJet 23 D ∧
        wronskian D 2 (23 ^ 5) = 3 ^ 9 * 23 ^ 4 ∧
        HasAffineErrorOn (Set.Icc 0 (23 ^ 5)) D s t ((334748833 : F) / 138)) ∧
      (∀ D : ℤ → ℤ, IsFullPrimeJet 3 D → IsFullPrimeJet 23 D →
        wronskian D 2 (23 ^ 5) = 3 ^ 9 * 23 ^ 4 →
        ∀ s t E : F, HasAffineErrorOn (Set.Icc 0 (23 ^ 5)) D s t E →
        (334748833 : F) / 138 ≤ E)) := by
  have h11 : ((11 * 3 ^ 9 : F) / 23) = (216513 : F) / 23 := by norm_num
  obtain ⟨hw1, hl1⟩ := deWeger_cap10_5_from_prop53 (F := F)
  obtain ⟨D₂, hf3, hf23, _, hw2, herr2, _, _⟩ :=
    exists_global_deWeger_full_twoPrime_witness (F := F)
  refine ⟨⟨?_, ?_⟩, ⟨⟨D₂, (54974645 : F) / 69, (58997 : F) / 138, hf3, hf23, hw2, herr2⟩, ?_⟩⟩
  · rwa [h11]
  · intro D hpD hrD hw s t E herr
    rw [h11]
    exact hl1 D hpD.1 (hpD.on_set _) (hrD.on_set _) hw s t E herr
  · intro D hf3' hf23' hw s t E herr
    exact deWeger_full_twoPrime_universal_lower_bound hf3' hf23' hw herr

end UltrametricExtensionAndTheorem51

end ArithmeticJets.TwoPrimeExactMinima
