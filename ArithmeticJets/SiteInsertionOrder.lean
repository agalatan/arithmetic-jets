/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Prime.Basic

/-!
# Optimal Site-Insertion Order, `(2 / 3) ^ (1 / k)` Profile Optimum, and Value-Lattice Box Sandwich

Formalizes Section 4 (`lines 969–1165`) of `Jet-extensions.tex` without unproved hypotheses:

1. **Ultrametric Step Divisibility & Permutation-Invariant Total Insertion Product
   (`Jet-extensions` eq. (996)):**
   - `stepModulus k h = ∏ p ∈ h.primeFactors, p ^ (h.factorization p + 1 - k)` and ultrametric
     compatibility `gcd_stepModulus_dvd`.
   - `siteInsertMod k σ i` and `prod_siteInsertMod_eq_totalInsertMod`: for every bijection
     `σ : Fin (N + 1) ≃ Fin (N + 1)` and `k ≥ 2`, the product of sequential insertion LCM moduli
     is independent of `σ` and equals `∏_{p ≤ N} ∏_{j ∈ Icc k N} p ^ (N + 1 - min (N + 1) (p ^ j))`.

2. **Two-Outer-Thirds Interval-Covering Lemma & Exact `(2 / 3) ^ β` Profile Optimization
   (`Jet-extensions` §4.1):**
   - `interval_quotient_overlap` and `interval_quotient_cover`: whenever `0 < A` and
     `3 * A ≤ 2 * B`, the intervals `[A / j, B / j]` (`j ≥ 2`) overlap and cover `(0, B / 2]`.
   - `endsInwardProfile_strictMonoOn`, `endsInwardProfile_strictAntiOn`, `endsInwardProfile_le_max`,
     `outerThirdsLower_strictAntiOn`, and `outerThirdsLower_ge_min`: exact `(2 / 3) ^ β` minimax
     threshold for all `0 < β < 1`.

3. **Value-Lattice Box-Counting Sandwich & Sub-Critical Entropy Identity (`Jet-extensions` §4.3):**
   - `boundedStepJets_card_le`, `log_boundedStepJets_card_le`, `boundedStepJets_card_lower`,
     `log_boundedStepJets_card_lower`, and `subcritical_slack_identity`.
-/

@[expose] public section

namespace ArithmeticJets.SiteInsertionOrder

open scoped Classical

/-! ## Section 1: Ultrametric Step Divisibility & Permutation-Invariant Insertion Product -/

/-- Step modulus `P_k(h) = ∏_{p ∣ h} p ^ ((v_p(h) + 1 - k)_+)`. -/
def stepModulus (k h : ℕ) : ℕ :=
  ∏ p ∈ h.primeFactors, p ^ (h.factorization p + 1 - k)

/-- `stepModulus k h` is strictly positive for all `k, h : ℕ`. -/
theorem stepModulus_pos (k h : ℕ) : 0 < stepModulus k h :=
  Finset.prod_pos fun _ hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _

/-- Exact `p`-adic valuation of `stepModulus k h` for every prime `p`, `k ≥ 1`, and `h ≠ 0`. -/
theorem stepModulus_factorization {k h p : ℕ} (hk : 1 ≤ k) (hp : p.Prime) (hh : h ≠ 0) :
    (stepModulus k h).factorization p = h.factorization p + 1 - k := by
  unfold stepModulus
  rw [Nat.factorization_prod fun q hq =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero]
  have hsum_apply :
      ∀ (S : Finset ℕ) (g : ℕ → (ℕ →₀ ℕ)) (x : ℕ),
        (∑ q ∈ S, g q) x = ∑ q ∈ S, g q x := by
    intro S g x
    induction S using Finset.induction_on with
    | empty => simp
    | insert a t ha _ => simp [Finset.sum_insert ha]
  rw [hsum_apply]
  by_cases hmem : p ∈ h.primeFactors
  · rw [Finset.sum_eq_single p]
    · rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hp.factorization_self, mul_one]
    · intro q hq hqp
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hq_prime.factorization]
      simp [hqp]
    · intro hnot; exact absurd hmem hnot
  · have hzero :
        ∑ q ∈ h.primeFactors, (q ^ (h.factorization q + 1 - k)).factorization p = 0 := by
      refine Finset.sum_eq_zero fun q hq => ?_
      have hqp : q ≠ p := fun heq => hmem (heq ▸ hq)
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hq_prime.factorization]
      simp [hqp]
    rw [hzero]
    have hndvd : ¬ (p ∣ h) := fun hdvd =>
      hmem (Nat.mem_primeFactors.mpr ⟨hp, hdvd, hh⟩)
    rw [Nat.factorization_eq_zero_of_not_dvd hndvd]
    omega

/-- **Ultrametric Step Divisibility:**
For any pairwise distinct `x, y, z : ℤ`,
`Nat.gcd (stepModulus k |x - y|) (stepModulus k |x - z|) ∣ stepModulus k |y - z|`. -/
theorem gcd_stepModulus_dvd {k : ℕ} (hk : 2 ≤ k) {x y z : ℤ}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    Nat.gcd (stepModulus k (x - y).natAbs) (stepModulus k (x - z).natAbs) ∣
      stepModulus k (y - z).natAbs := by
  have hne_g : Nat.gcd (stepModulus k (x - y).natAbs) (stepModulus k (x - z).natAbs) ≠ 0 :=
    Nat.gcd_ne_zero_left (stepModulus_pos k _).ne'
  rw [← Nat.factorization_le_iff_dvd hne_g (stepModulus_pos k _).ne']
  intro p
  by_cases hp : p.Prime
  · have hk1 : 1 ≤ k := by omega
    rw [Nat.factorization_gcd (stepModulus_pos k _).ne' (stepModulus_pos k _).ne',
      Finsupp.inf_apply,
      stepModulus_factorization hk1 hp (Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hxy)),
      stepModulus_factorization hk1 hp (Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hxz)),
      stepModulus_factorization hk1 hp (Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hyz))]
    set m := min ((x - y).natAbs.factorization p) ((x - z).natAbs.factorization p)
    have hdvd_xy : ((p ^ m : ℕ) : ℤ) ∣ (x - y) :=
      Int.ofNat_dvd_left.mpr ((hp.pow_dvd_iff_le_factorization
        (Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hxy))).mpr (min_le_left _ _))
    have hdvd_xz : ((p ^ m : ℕ) : ℤ) ∣ (x - z) :=
      Int.ofNat_dvd_left.mpr ((hp.pow_dvd_iff_le_factorization
        (Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hxz))).mpr (min_le_right _ _))
    have hdvd_yz : ((p ^ m : ℕ) : ℤ) ∣ (y - z) := by
      have heq : y - z = (x - z) - (x - y) := by ring
      rw [heq]
      exact dvd_sub hdvd_xz hdvd_xy
    have hm_le : m ≤ (y - z).natAbs.factorization p :=
      (hp.pow_dvd_iff_le_factorization
        (Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hyz))).mp (Int.ofNat_dvd_left.mp hdvd_yz)
    change min ((x - y).natAbs.factorization p + 1 - k)
        ((x - z).natAbs.factorization p + 1 - k) ≤ (y - z).natAbs.factorization p + 1 - k
    omega
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

/-- Sequential site-insertion LCM modulus at step `i` under ordering `σ`. -/
def siteInsertMod (k : ℕ) {N : ℕ} (σ : Fin (N + 1) ≃ Fin (N + 1)) (i : Fin (N + 1)) : ℕ :=
  ((Finset.univ : Finset (Fin (N + 1))).filter (fun j => j < i)).lcm fun j =>
    stepModulus k ((σ i : ℤ) - (σ j : ℤ)).natAbs

/-- `siteInsertMod k σ i` is strictly positive. -/
theorem siteInsertMod_pos (k : ℕ) {N : ℕ} (σ : Fin (N + 1) ≃ Fin (N + 1)) (i : Fin (N + 1)) :
    0 < siteInsertMod k σ i := by
  unfold siteInsertMod
  refine Nat.pos_of_ne_zero ?_
  intro h0
  rw [Finset.lcm_eq_zero_iff] at h0
  rcases h0 with ⟨j, _, hj0⟩
  exact (stepModulus_pos k _).ne' hj0

/-- Permutation-invariant total insertion modulus
`∏_{p ≤ N, p prime} ∏_{j ∈ Icc k N} p ^ (N + 1 - min (N + 1) (p ^ j))`. -/
def totalInsertMod (k N : ℕ) : ℕ :=
  ∏ p ∈ (Finset.range (N + 1)).filter Nat.Prime,
    ∏ j ∈ Finset.Icc k N, p ^ (N + 1 - min (N + 1) (p ^ j))

/-- `totalInsertMod k N` is strictly positive. -/
theorem totalInsertMod_pos (k N : ℕ) : 0 < totalInsertMod k N :=
  Finset.prod_pos fun _ hp => Finset.prod_pos fun _ _ =>
    pow_pos (Finset.mem_filter.mp hp).2.pos _

/-- **Permutation-Invariant Total Insertion Product (`Jet-extensions` eq. (996)):**
For every `k ≥ 2`, `N : ℕ`, and bijection `σ : Fin (N + 1) ≃ Fin (N + 1)`,
`∏_{i > 0} siteInsertMod k σ i = totalInsertMod k N`. -/
theorem prod_siteInsertMod_eq_totalInsertMod {k : ℕ} (hk : 2 ≤ k) (N : ℕ)
    (σ : Fin (N + 1) ≃ Fin (N + 1)) :
    (∏ i ∈ (Finset.univ : Finset (Fin (N + 1))).filter (fun i => (0 : Fin (N + 1)) < i),
        siteInsertMod k σ i) =
      totalInsertMod k N := by
  have hlhs_pos :
      0 < ∏ i ∈ (Finset.univ : Finset (Fin (N + 1))).filter (fun i => (0 : Fin (N + 1)) < i),
        siteInsertMod k σ i :=
    Finset.prod_pos fun i _ => siteInsertMod_pos k σ i
  have hsum_apply :
      ∀ {ι : Type} (S : Finset ι) (g : ι → (ℕ →₀ ℕ)) (x : ℕ),
        (∑ q ∈ S, g q) x = ∑ q ∈ S, g q x := by
    intro ι S g x
    induction S using Finset.induction_on with
    | empty => simp
    | insert a t ha _ => simp [Finset.sum_insert ha]
  refine Nat.eq_of_factorization_eq hlhs_pos.ne' (totalInsertMod_pos k N).ne' fun p => ?_
  by_cases hp : p.Prime
  · -- Compute LHS valuation at `p`:
    have hlhs_full :
        (∏ i ∈ (Finset.univ : Finset (Fin (N + 1))).filter (fun i => (0 : Fin (N + 1)) < i),
            siteInsertMod k σ i) =
          ∏ i : Fin (N + 1), siteInsertMod k σ i := by
      have h0 : siteInsertMod k σ 0 = 1 := by
        unfold siteInsertMod
        have hemp : (Finset.univ : Finset (Fin (N + 1))).filter (fun j => j < 0) = ∅ := by
          ext j; simp
        rw [hemp]; simp
      rw [← Finset.mul_prod_erase Finset.univ (fun i => siteInsertMod k σ i) (Finset.mem_univ 0),
        h0, one_mul]
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      exact ⟨fun h => h.ne', fun h => Fin.pos_iff_ne_zero.mpr h⟩
    rw [hlhs_full, Nat.factorization_prod (fun i _ => (siteInsertMod_pos k σ i).ne'), hsum_apply]
    -- At each `i : Fin (N + 1)`, `(siteInsertMod k σ i).factorization p` equals the count of
    -- `j ∈ Icc k N` for which `∃ u < i, p ^ j ∣ |σ i - σ u|`:
    have hval_i : ∀ i : Fin (N + 1),
        (siteInsertMod k σ i).factorization p =
          ∑ j ∈ Finset.Icc k N,
            if ∃ u : Fin (N + 1), u < i ∧ p ^ j ∣ ((σ i : ℤ) - (σ u : ℤ)).natAbs
            then 1 else 0 := by
      intro i
      rw [Finset.sum_boole, Nat.cast_id]
      have hset :
          (Finset.Icc k N).filter
              (fun j => ∃ u : Fin (N + 1), u < i ∧ p ^ j ∣ ((σ i : ℤ) - (σ u : ℤ)).natAbs) =
            Finset.Icc k (k + (siteInsertMod k σ i).factorization p - 1) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨hkj, hjN⟩, ⟨u, hui, hdvd⟩⟩
          have hne_su : ((σ i : ℤ) - (σ u : ℤ)).natAbs ≠ 0 := by
            intro h0
            have heq : σ i = σ u := Fin.ext (by omega)
            exact hui.ne' (σ.injective heq)
          have hvp_u : j ≤ ((σ i : ℤ) - (σ u : ℤ)).natAbs.factorization p :=
            (hp.pow_dvd_iff_le_factorization hne_su).mp hdvd
          have hdvd_lcm :
              stepModulus k ((σ i : ℤ) - (σ u : ℤ)).natAbs ∣ siteInsertMod k σ i :=
            Finset.dvd_lcm (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hui⟩)
          have hle_fac :
              (stepModulus k ((σ i : ℤ) - (σ u : ℤ)).natAbs).factorization p ≤
                (siteInsertMod k σ i).factorization p :=
            (Nat.factorization_le_iff_dvd (stepModulus_pos k _).ne'
              (siteInsertMod_pos k σ i).ne').mpr hdvd_lcm p
          rw [stepModulus_factorization (by omega : 1 ≤ k) hp hne_su] at hle_fac
          omega
        · rintro ⟨hkj, hjle⟩
          have hpos_val : 1 ≤ (siteInsertMod k σ i).factorization p := by omega
          have hdvd_pow : p ^ (j + 1 - k) ∣ siteInsertMod k σ i :=
            (hp.pow_dvd_iff_le_factorization (siteInsertMod_pos k σ i).ne').mpr (by omega)
          -- Prime power dividing finite lcm must divide one of the entries:
          have hex : ∃ u ∈ (Finset.univ : Finset (Fin (N + 1))).filter (fun u => u < i),
              p ^ (j + 1 - k) ∣ stepModulus k ((σ i : ℤ) - (σ u : ℤ)).natAbs := by
            have hlcm_prime_pow : ∀ (S : Finset (Fin (N + 1))) (g : Fin (N + 1) → ℕ) (e : ℕ),
                1 ≤ e → p ^ e ∣ S.lcm g → ∃ u ∈ S, p ^ e ∣ g u := by
              intro S g e he
              induction S using Finset.induction_on with
              | empty =>
                  intro h1
                  have hle1 : p ^ e ≤ 1 := Nat.le_of_dvd Nat.one_pos (by simpa using h1)
                  have hge2 : 2 ≤ p ^ e := le_trans hp.two_le (le_self_pow₀ hp.one_lt.le (by omega))
                  omega
              | insert a s ha ih =>
                  intro h
                  rw [Finset.lcm_insert] at h
                  by_cases hga0 : g a = 0
                  · exact ⟨a, Finset.mem_insert_self a s, by rw [hga0]; exact dvd_zero _⟩
                  · by_cases hs0 : s.lcm g = 0
                    · rw [Finset.lcm_eq_zero_iff] at hs0
                      rcases hs0 with ⟨u, hus, hgu0⟩
                      exact ⟨u, Finset.mem_insert_of_mem hus, by rw [hgu0]; exact dvd_zero _⟩
                    · have hle_sup := (hp.pow_dvd_iff_le_factorization
                        (Nat.lcm_ne_zero hga0 hs0)).mp h
                      rw [Nat.factorization_lcm hga0 hs0, Finsupp.sup_apply] at hle_sup
                      rcases le_max_iff.mp hle_sup with h1 | h2
                      · exact ⟨a, Finset.mem_insert_self a s,
                          (hp.pow_dvd_iff_le_factorization hga0).mpr h1⟩
                      · rcases ih ((hp.pow_dvd_iff_le_factorization hs0).mpr h2) with ⟨u, hus, hu⟩
                        exact ⟨u, Finset.mem_insert_of_mem hus, hu⟩
            exact hlcm_prime_pow _ _ (j + 1 - k) (by omega) hdvd_pow
          rcases hex with ⟨u, hu_mem, hu_dvd⟩
          have hui : u < i := (Finset.mem_filter.mp hu_mem).2
          have hne_su : ((σ i : ℤ) - (σ u : ℤ)).natAbs ≠ 0 := by
            intro h0
            have heq : σ i = σ u := Fin.ext (by omega)
            exact hui.ne' (σ.injective heq)
          have hle_step := (hp.pow_dvd_iff_le_factorization (stepModulus_pos k _).ne').mp hu_dvd
          rw [stepModulus_factorization (by omega : 1 ≤ k) hp hne_su] at hle_step
          have hj_le_vp : j ≤ ((σ i : ℤ) - (σ u : ℤ)).natAbs.factorization p := by omega
          have hdvd_pj : p ^ j ∣ ((σ i : ℤ) - (σ u : ℤ)).natAbs :=
            (hp.pow_dvd_iff_le_factorization hne_su).mpr hj_le_vp
          have hle_N : ((σ i : ℤ) - (σ u : ℤ)).natAbs ≤ N := by
            have := (σ i).2; have := (σ u).2; omega
          have hjN : j ≤ N := by
            have h1 : p ^ j ≤ ((σ i : ℤ) - (σ u : ℤ)).natAbs :=
              Nat.le_of_dvd (Nat.pos_of_ne_zero hne_su) hdvd_pj
            have h2 : j < p ^ j := Nat.lt_pow_self hp.one_lt
            omega
          exact ⟨⟨hkj, hjN⟩, ⟨u, hui, hdvd_pj⟩⟩
      rw [hset, Nat.card_Icc]
      by_cases hv0 : (siteInsertMod k σ i).factorization p = 0
      · rw [hv0]; omega
      · omega
    rw [Finset.sum_congr rfl fun i _ => hval_i i, Finset.sum_comm]
    -- For each `j ∈ Icc k N`, count non-first-visited indices modulo `p ^ j`:
    have hcount_j : ∀ j ∈ Finset.Icc k N,
        (∑ i : Fin (N + 1),
            if ∃ u : Fin (N + 1), u < i ∧ p ^ j ∣ ((σ i : ℤ) - (σ u : ℤ)).natAbs
            then 1 else 0) =
          N + 1 - min (N + 1) (p ^ j) := by
      intro j _
      set M := p ^ j
      have hM_pos : 0 < M := pow_pos hp.pos j
      rw [Finset.sum_boole, Nat.cast_id]
      -- Complement: first-visited indices `i` (no `u < i` with `(σ i).1 % M = (σ u).1 % M`):
      have hdvd_iff_mod : ∀ i u : Fin (N + 1),
          M ∣ ((σ i : ℤ) - (σ u : ℤ)).natAbs ↔ (σ i).1 % M = (σ u).1 % M := by
        intro i u
        rw [← Int.ofNat_dvd_left, ← Int.modEq_iff_dvd, Int.natCast_modEq_iff]
        exact eq_comm
      set nonFirst := (Finset.univ : Finset (Fin (N + 1))).filter
        (fun i => ∃ u : Fin (N + 1), u < i ∧ M ∣ ((σ i : ℤ) - (σ u : ℤ)).natAbs)
      set firstVis := (Finset.univ : Finset (Fin (N + 1))).filter
        (fun i => ¬ ∃ u : Fin (N + 1), u < i ∧ M ∣ ((σ i : ℤ) - (σ u : ℤ)).natAbs)
      have hpart : nonFirst.card + firstVis.card = N + 1 := by
        rw [← Finset.card_union_of_disjoint]
        · convert Finset.card_fin (N + 1)
          ext i
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
            nonFirst, firstVis]
          exact Classical.em _
        · rw [Finset.disjoint_left]
          intro i h1 h2
          exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have hfirst_card : firstVis.card = min (N + 1) M := by
        have hbij : firstVis.card = (Finset.range (min (N + 1) M)).card := by
          refine Finset.card_bij (fun i _ => (σ i).1 % M) ?_ ?_ ?_
          · intro i _
            have hlt1 : (σ i).1 % M < M := Nat.mod_lt _ hM_pos
            have hlt2 : (σ i).1 % M < N + 1 := lt_of_le_of_lt (Nat.mod_le _ M) (σ i).2
            exact Finset.mem_range.mpr (lt_min hlt2 hlt1)
          · intro i₁ hi₁ i₂ hi₂ heq
            have h1 := (Finset.mem_filter.mp hi₁).2
            have h2 := (Finset.mem_filter.mp hi₂).2
            rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
            · exact absurd ⟨i₁, hlt, (hdvd_iff_mod i₂ i₁).mpr heq.symm⟩ h2
            · rfl
            · exact absurd ⟨i₂, hgt, (hdvd_iff_mod i₁ i₂).mpr heq⟩ h1
          · intro r hr
            have hr_lt : r < min (N + 1) M := Finset.mem_range.mp hr
            have hrN : r < N + 1 := lt_of_lt_of_le hr_lt (min_le_left _ _)
            have hrM : r < M := lt_of_lt_of_le hr_lt (min_le_right _ _)
            let classSet : Finset (Fin (N + 1)) :=
              (Finset.univ : Finset (Fin (N + 1))).filter (fun i => (σ i).1 % M = r)
            have hne : classSet.Nonempty := by
              refine ⟨σ.symm ⟨r, hrN⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
              simp [Nat.mod_eq_of_lt hrM]
            let i₀ := classSet.min' hne
            have hi₀_mem : i₀ ∈ classSet := Finset.min'_mem classSet hne
            have hi₀_mod : (σ i₀).1 % M = r := (Finset.mem_filter.mp hi₀_mem).2
            refine ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, ?_⟩, hi₀_mod⟩
            rintro ⟨u, hui, hdvd⟩
            have hu_mod : (σ u).1 % M = r := by
              rw [← hi₀_mod]; exact ((hdvd_iff_mod i₀ u).mp hdvd).symm
            have hu_mem : u ∈ classSet := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu_mod⟩
            have hle : i₀ ≤ u := Finset.min'_le classSet u hu_mem
            exact not_lt.mpr hle hui
        simpa [Finset.card_range] using hbij
      omega
    rw [Finset.sum_congr rfl hcount_j]
    -- Compute RHS valuation at `p`:
    unfold totalInsertMod
    rw [Nat.factorization_prod (fun q hq =>
      (Finset.prod_pos fun _ _ => pow_pos (Finset.mem_filter.mp hq).2.pos _).ne'), hsum_apply]
    by_cases hpN : p ≤ N
    · have hmem : p ∈ (Finset.range (N + 1)).filter Nat.Prime :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩
      symm
      rw [Finset.sum_eq_single p]
      · rw [Nat.factorization_prod (fun _ _ => pow_ne_zero _ hp.ne_zero), hsum_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hp.factorization_self, mul_one]
      · intro q hq hqp
        have hq_prime : q.Prime := (Finset.mem_filter.mp hq).2
        rw [Nat.factorization_prod (fun _ _ => pow_ne_zero _ hq_prime.ne_zero), hsum_apply]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hq_prime.factorization]
        simp [hqp]
      · intro hnot; exact absurd hmem hnot
    · have hrhs0 :
          ∑ q ∈ (Finset.range (N + 1)).filter Nat.Prime,
              (∏ j ∈ Finset.Icc k N, q ^ (N + 1 - min (N + 1) (q ^ j))).factorization p = 0 := by
        refine Finset.sum_eq_zero fun q hq => ?_
        have hq_lt : q < N + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hq).1
        have hqp : q ≠ p := by omega
        have hq_prime : q.Prime := (Finset.mem_filter.mp hq).2
        rw [Nat.factorization_prod (fun _ _ => pow_ne_zero _ hq_prime.ne_zero), hsum_apply]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hq_prime.factorization]
        simp [hqp]
      rw [hrhs0]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hkj : k ≤ j := (Finset.mem_Icc.mp hj).1
      have hle_pj : N + 1 ≤ p ^ j := by
        have h1 : N + 1 ≤ p := by omega
        exact le_trans h1 (le_self_pow₀ hp.one_lt.le (by omega))
      rw [min_eq_left hle_pj, Nat.sub_self]
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.factorization_eq_zero_of_not_prime _ hp]

/-! ## Section 2: Two-Outer-Thirds Interval-Covering & `(2 / 3) ^ β` Profile Optimization -/

/-- Whenever `3 * A ≤ 2 * B` and `j ≥ 2`, the adjacent quotient intervals `[A / j, B / j]` and
`[A / (j + 1), B / (j + 1)]` overlap: `A / j ≤ B / (j + 1)`. -/
theorem interval_quotient_overlap {A B : ℝ} (hA : 0 ≤ A) (hAB : 3 * A ≤ 2 * B) {j : ℕ}
    (hj : 2 ≤ j) :
    A / (j : ℝ) ≤ B / ((j + 1 : ℕ) : ℝ) := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_le_div_iff₀ hj_pos hj1_pos]
  have hj2 : (2 : ℝ) ≤ (j : ℝ) := Nat.ofNat_le_cast.mpr hj
  push_cast
  nlinarith

/-- Whenever `0 < A` and `3 * A ≤ 2 * B`, every `q ∈ (0, B / 2]` has a multiple `j * q ∈ [A, B]`
with `j ≥ 2`. -/
theorem interval_quotient_cover {A B : ℝ} (hA : 0 < A) (hAB : 3 * A ≤ 2 * B)
    {q : ℝ} (hq0 : 0 < q) (hqB : q ≤ B / 2) :
    ∃ j : ℕ, 2 ≤ j ∧ A ≤ (j : ℝ) * q ∧ (j : ℝ) * q ≤ B := by
  set j : ℕ := ⌊B / q⌋₊
  have h2_le : (2 : ℝ) ≤ B / q := by
    rw [le_div_iff₀ hq0]
    linarith
  have hj2 : 2 ≤ j := Nat.le_floor h2_le
  have hj_le : (j : ℝ) ≤ B / q := Nat.floor_le (by linarith)
  have hlt_j1 : B / q < ((j + 1 : ℕ) : ℝ) := by
    push_cast
    exact Nat.lt_floor_add_one (B / q)
  have hjq_le : (j : ℝ) * q ≤ B := (le_div_iff₀ hq0).mp hj_le
  have hq_gt : B / ((j + 1 : ℕ) : ℝ) < q := by
    have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_lt_iff₀ hj1_pos]
    have h1 := (div_lt_iff₀ hq0).mp hlt_j1
    linarith
  have hA_le : A ≤ (j : ℝ) * q := by
    have hov := interval_quotient_overlap hA.le hAB hj2
    have h1 : A / (j : ℝ) < q := lt_of_le_of_lt hov hq_gt
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_lt_iff₀ hj_pos] at h1
    linarith
  exact ⟨j, hj2, hA_le, hjq_le⟩

/-- Ends-inward insertion profile `F_β(t)` on `[0, 1/2]` (`Jet-extensions` eq. (1028)). -/
noncomputable def endsInwardProfile (β t : ℝ) : ℝ :=
  if t ≤ 1 / 3 then (1 + (2 : ℝ) ^ (-β)) * (1 - t) ^ β - (1 - 2 * t) ^ β
  else (1 - t) ^ β

/-- Outer-thirds lower profile `G_β(t)` on `[0, 1/3]` (`Jet-extensions` eq. (1052)). -/
noncomputable def outerThirdsLower (β t : ℝ) : ℝ :=
  (1 + (2 : ℝ) ^ (-β)) * (1 - t) ^ β - (2 / 3 - t) ^ β

/-- Value of `endsInwardProfile β` at `t = 1 / 3` is `(2 / 3) ^ β`. -/
theorem endsInwardProfile_at_third (β : ℝ) :
    endsInwardProfile β (1 / 3) = (2 / 3 : ℝ) ^ β := by
  unfold endsInwardProfile
  simp only [le_refl, ↓reduceIte]
  have h1 : (1 : ℝ) - 1 / 3 = 2 / 3 := by norm_num
  have h2 : (1 : ℝ) - 2 * (1 / 3) = 1 / 3 := by norm_num
  rw [h1, h2]
  have hpow : (2 : ℝ) ^ (-β) * (2 / 3 : ℝ) ^ β = (1 / 3 : ℝ) ^ β := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 2 / 3)]
    norm_num
  linarith

/-- Value of `outerThirdsLower β` at `t = 1 / 3` is `(2 / 3) ^ β`. -/
theorem outerThirdsLower_at_third (β : ℝ) :
    outerThirdsLower β (1 / 3) = (2 / 3 : ℝ) ^ β := by
  unfold outerThirdsLower
  have h1 : (1 : ℝ) - 1 / 3 = 2 / 3 := by norm_num
  have h2 : (2 : ℝ) / 3 - 1 / 3 = 1 / 3 := by norm_num
  rw [h1, h2]
  have hpow : (2 : ℝ) ^ (-β) * (2 / 3 : ℝ) ^ β = (1 / 3 : ℝ) ^ β := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 2 / 3)]
    norm_num
  linarith

/-- For `0 < β < 1`, `endsInwardProfile β` is strictly increasing on `[0, 1/3]`. -/
theorem endsInwardProfile_strictMonoOn {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    StrictMonoOn (endsInwardProfile β) (Set.Icc 0 (1 / 3)) := by
  let g : ℝ → ℝ := fun t => (1 + (2 : ℝ) ^ (-β)) * (1 - t) ^ β - (1 - 2 * t) ^ β
  have hg_eq : Set.EqOn (endsInwardProfile β) g (Set.Icc 0 (1 / 3)) := fun t ht => by
    unfold endsInwardProfile
    simp only [ht.2, ↓reduceIte]
    rfl
  rw [StrictMonoOn]
  intro x hx y hy hxy
  rw [hg_eq hx, hg_eq hy]
  have hcont : ContinuousOn g (Set.Icc 0 (1 / 3)) := by
    refine ContinuousOn.sub ?_ ?_
    · refine ContinuousOn.mul continuousOn_const ?_
      exact ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
        (fun _ _ => Or.inr hβ0.le)
    · exact ContinuousOn.rpow_const
        (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
        (fun _ _ => Or.inr hβ0.le)
  have hderiv : ∀ t ∈ interior (Set.Icc (0 : ℝ) (1 / 3)),
      HasDerivAt g
        (β * (2 * (1 - 2 * t) ^ (β - 1) - (1 + (2 : ℝ) ^ (-β)) * (1 - t) ^ (β - 1))) t := by
    intro t ht
    rw [interior_Icc] at ht
    have h1_pos : 0 < 1 - t := by linarith [ht.2]
    have h2_pos : 0 < 1 - 2 * t := by linarith [ht.2]
    have hd1 : HasDerivAt (fun u : ℝ => (1 - u) ^ β) (β * (1 - t) ^ (β - 1) * (-1)) t := by
      have hsub : HasDerivAt (fun u : ℝ => 1 - u) (-1) t := by
        convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t) using 1
        · ext u; simp
        · norm_num
      convert hsub.rpow_const (Or.inl h1_pos.ne') using 1
      ring
    have hd2 : HasDerivAt (fun u : ℝ => (1 - 2 * u) ^ β) (β * (1 - 2 * t) ^ (β - 1) * (-2)) t := by
      have hsub : HasDerivAt (fun u : ℝ => 1 - 2 * u) (-2) t := by
        convert (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).const_mul 2) using 1
        · ext u; simp
        · norm_num
      convert hsub.rpow_const (Or.inl h2_pos.ne') using 1
      ring
    have hcomb := (hd1.const_mul (1 + (2 : ℝ) ^ (-β))).sub hd2
    convert hcomb using 1
    ring
  rcases exists_hasDerivAt_eq_slope g
      (fun t => β * (2 * (1 - 2 * t) ^ (β - 1) - (1 + (2 : ℝ) ^ (-β)) * (1 - t) ^ (β - 1)))
      hxy (hcont.mono (Set.Icc_subset_Icc hx.1 hy.2))
      (fun t ht => hderiv t (by rw [interior_Icc]; exact ⟨lt_of_le_of_lt hx.1 ht.1,
        lt_of_lt_of_le ht.2 hy.2⟩)) with ⟨c, hc, hslope⟩
  have hc_int : c ∈ Set.Ioo (0 : ℝ) (1 / 3) :=
    ⟨lt_of_le_of_lt hx.1 hc.1, lt_of_lt_of_le hc.2 hy.2⟩
  have h1_pos : 0 < 1 - c := by linarith [hc_int.2]
  have h2_pos : 0 < 1 - 2 * c := by linarith [hc_int.2]
  have hlt_base : 1 - 2 * c < 1 - c := by linarith [hc_int.1]
  have hpow_gt : (1 - c) ^ (β - 1) < (1 - 2 * c) ^ (β - 1) :=
    Real.rpow_lt_rpow_of_neg h2_pos hlt_base (by linarith)
  have h2neg_lt : (2 : ℝ) ^ (-β) < 1 := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hβ0)
  have hpos_p : 0 < (1 - c) ^ (β - 1) := Real.rpow_pos_of_pos h1_pos _
  have hdiff_pos :
      0 < 2 * (1 - 2 * c) ^ (β - 1) - (1 + (2 : ℝ) ^ (-β)) * (1 - c) ^ (β - 1) := by
    nlinarith
  have hderiv_pos : 0 < (g y - g x) / (y - x) := by
    rw [← hslope]
    exact mul_pos hβ0 hdiff_pos
  have hyx : 0 < y - x := sub_pos.mpr hxy
  have hsub_pos : 0 < g y - g x := (div_pos_iff_of_pos_right hyx).mp hderiv_pos
  linarith

/-- For `0 < β`, `endsInwardProfile β` is strictly decreasing on `[1/3, 1/2]`. -/
theorem endsInwardProfile_strictAntiOn {β : ℝ} (hβ0 : 0 < β) :
    StrictAntiOn (endsInwardProfile β) (Set.Icc (1 / 3) (1 / 2)) := by
  intro x hx y hy hxy
  have hval : ∀ t ∈ Set.Icc (1 / 3 : ℝ) (1 / 2), endsInwardProfile β t = (1 - t) ^ β := by
    intro t ht
    by_cases ht3 : t = 1 / 3
    · subst ht3
      rw [endsInwardProfile_at_third β]
      norm_num
    · have hgt : ¬ t ≤ 1 / 3 := by
        have := ht.1; push Not; exact lt_of_le_of_ne this (Ne.symm ht3)
      unfold endsInwardProfile
      simp only [hgt, ↓reduceIte]
  rw [hval x hx, hval y hy]
  exact Real.rpow_lt_rpow (by linarith [hy.2]) (by linarith) hβ0

/-- Global maximum of `endsInwardProfile β` on `[0, 1/2]` is `(2 / 3) ^ β`, attained at `1 / 3`. -/
theorem endsInwardProfile_le_max {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (ht : t ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    endsInwardProfile β t ≤ (2 / 3 : ℝ) ^ β := by
  rw [← endsInwardProfile_at_third β]
  by_cases ht3 : t ≤ 1 / 3
  · exact (endsInwardProfile_strictMonoOn hβ0 hβ1).monotoneOn
      ⟨ht.1, ht3⟩ ⟨by norm_num, le_rfl⟩ ht3
  · push Not at ht3
    exact (endsInwardProfile_strictAntiOn hβ0).antitoneOn
      ⟨le_rfl, by norm_num⟩ ⟨ht3.le, ht.2⟩ ht3.le

/-- For `0 < β < 1`, `outerThirdsLower β` is strictly decreasing on `[0, 1/3]`. -/
theorem outerThirdsLower_strictAntiOn {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    StrictAntiOn (outerThirdsLower β) (Set.Icc 0 (1 / 3)) := by
  have hcont : ContinuousOn (outerThirdsLower β) (Set.Icc 0 (1 / 3)) := by
    refine ContinuousOn.sub ?_ ?_
    · refine ContinuousOn.mul continuousOn_const ?_
      exact ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
        (fun _ _ => Or.inr hβ0.le)
    · exact ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
        (fun _ _ => Or.inr hβ0.le)
  have hderiv : ∀ t ∈ interior (Set.Icc (0 : ℝ) (1 / 3)),
      HasDerivAt (outerThirdsLower β)
        (β * ((2 / 3 - t) ^ (β - 1) - (1 + (2 : ℝ) ^ (-β)) * (1 - t) ^ (β - 1))) t := by
    intro t ht
    rw [interior_Icc] at ht
    have h1_pos : 0 < 1 - t := by linarith [ht.2]
    have h2_pos : 0 < 2 / 3 - t := by linarith [ht.2]
    have hd1 : HasDerivAt (fun u : ℝ => (1 - u) ^ β) (β * (1 - t) ^ (β - 1) * (-1)) t := by
      have hsub : HasDerivAt (fun u : ℝ => 1 - u) (-1) t := by
        convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t) using 1
        · ext u; simp
        · norm_num
      convert hsub.rpow_const (Or.inl h1_pos.ne') using 1
      ring
    have hd2 : HasDerivAt (fun u : ℝ => (2 / 3 - u) ^ β) (β * (2 / 3 - t) ^ (β - 1) * (-1)) t := by
      have hsub : HasDerivAt (fun u : ℝ => 2 / 3 - u) (-1) t := by
        convert (hasDerivAt_const t (2 / 3 : ℝ)).sub (hasDerivAt_id t) using 1
        · ext u; simp
        · norm_num
      convert hsub.rpow_const (Or.inl h2_pos.ne') using 1
      ring
    have hcomb := (hd1.const_mul (1 + (2 : ℝ) ^ (-β))).sub hd2
    convert hcomb using 1
    · ext u; simp [outerThirdsLower]
    · ring
  intro x hx y hy hxy
  rcases exists_hasDerivAt_eq_slope (outerThirdsLower β)
      (fun t => β * ((2 / 3 - t) ^ (β - 1) - (1 + (2 : ℝ) ^ (-β)) * (1 - t) ^ (β - 1)))
      hxy (hcont.mono (Set.Icc_subset_Icc hx.1 hy.2))
      (fun t ht => hderiv t (by rw [interior_Icc]; exact ⟨lt_of_le_of_lt hx.1 ht.1,
        lt_of_lt_of_le ht.2 hy.2⟩)) with ⟨t, ht_oo, hslope⟩
  have ht : t ∈ Set.Ioo (0 : ℝ) (1 / 3) :=
    ⟨lt_of_le_of_lt hx.1 ht_oo.1, lt_of_lt_of_le ht_oo.2 hy.2⟩
  have h1_pos : 0 < 1 - t := by linarith [ht.2]
  have h2_pos : 0 < 2 / 3 - t := by linarith [ht.2]
  have hratio_lt : (1 - t) / (2 / 3 - t) < 2 := by
    rw [div_lt_iff₀ h2_pos]
    linarith [ht.2]
  have hpow_lt : ((1 - t) / (2 / 3 - t)) ^ (1 - β) < (2 : ℝ) ^ (1 - β) :=
    Real.rpow_lt_rpow (div_nonneg h1_pos.le h2_pos.le) hratio_lt (by linarith)
  have h2_split : (2 : ℝ) ^ (1 - β) = 2 * (2 : ℝ) ^ (-β) := by
    rw [sub_eq_add_neg, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
  have h2neg_lt : (2 : ℝ) ^ (-β) < 1 := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hβ0)
  have hratio_pow :
      (2 / 3 - t) ^ (β - 1) / (1 - t) ^ (β - 1) = ((1 - t) / (2 / 3 - t)) ^ (1 - β) := by
    rw [Real.div_rpow h1_pos.le h2_pos.le,
      show β - 1 = -(1 - β) by ring,
      Real.rpow_neg h2_pos.le, Real.rpow_neg h1_pos.le]
    field_simp
  have hpos_p : 0 < (1 - t) ^ (β - 1) := Real.rpow_pos_of_pos h1_pos _
  have hlt_main : (2 / 3 - t) ^ (β - 1) < (1 + (2 : ℝ) ^ (-β)) * (1 - t) ^ (β - 1) := by
    rw [← div_lt_iff₀ hpos_p, hratio_pow]
    linarith
  have hderiv_neg : (outerThirdsLower β y - outerThirdsLower β x) / (y - x) < 0 := by
    rw [← hslope]
    exact mul_neg_of_pos_of_neg hβ0 (by linarith)
  have hyx : 0 < y - x := sub_pos.mpr hxy
  have hsub_neg : outerThirdsLower β y - outerThirdsLower β x < 0 := by
    rw [div_lt_iff₀ hyx] at hderiv_neg
    linarith
  linarith

/-- Global minimum of `outerThirdsLower β` on `[0, 1/3]` is `(2 / 3) ^ β`, attained at `1 / 3`. -/
theorem outerThirdsLower_ge_min {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (ht : t ∈ Set.Icc (0 : ℝ) (1 / 3)) :
    (2 / 3 : ℝ) ^ β ≤ outerThirdsLower β t := by
  rw [← outerThirdsLower_at_third β]
  exact (outerThirdsLower_strictAntiOn hβ0 hβ1).antitoneOn ht ⟨by norm_num, le_rfl⟩ ht.2

/-! ## Section 3: Value-Lattice Box-Counting Sandwich & Sub-Critical Entropy Identity -/

/-- A map `f : Fin (N + 1) → ℤ` is a step-`k` jet on `{0, ..., N}` if `f 0 = 0` and
`stepModulus k |i - j| ∣ f i - f j` for all `i ≠ j`. -/
def IsStepJet (k N : ℕ) (f : Fin (N + 1) → ℤ) : Prop :=
  f 0 = 0 ∧ ∀ i j : Fin (N + 1), i ≠ j →
    (stepModulus k ((i.1 : ℤ) - (j.1 : ℤ)).natAbs : ℤ) ∣ (f i - f j)

/-- Finite set of bounded step-`k` jets `f` with `∀ i, |f i| ≤ H`. -/
noncomputable def boundedStepJets (k N H : ℕ) : Finset (Fin (N + 1) → ℤ) :=
  (Fintype.piFinset (fun _ : Fin (N + 1) => Finset.Icc (-(H : ℤ)) (H : ℤ))).filter
    (IsStepJet k N)

/-- The zero map is always in `boundedStepJets k N H`. -/
theorem zero_mem_boundedStepJets (k N H : ℕ) :
    (0 : Fin (N + 1) → ℤ) ∈ boundedStepJets k N H := by
  refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun _ =>
    Finset.mem_Icc.mpr ⟨by simp, by simp⟩, rfl, fun _ _ _ => by simp⟩

/-- Number of integers in `[-H, H]` lying in a single residue class modulo `M` (`M ≥ 1`) is at
most `2 * H / M + 1`. -/
lemma card_residue_class_in_Icc (H : ℕ) {M : ℕ} (hM : 0 < M) (r : ℤ) :
    ((Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun v => (M : ℤ) ∣ (v - r))).card ≤
      2 * H / M + 1 := by
  set S := (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun v => (M : ℤ) ∣ (v - r))
  by_cases hne : S.Nonempty
  · let v₀ := S.min' hne
    have hv₀_mem : v₀ ∈ S := Finset.min'_mem S hne
    have hv₀_lo : -(H : ℤ) ≤ v₀ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hv₀_mem).1).1
    have hv₀_dvd : (M : ℤ) ∣ (v₀ - r) := (Finset.mem_filter.mp hv₀_mem).2
    have hcard : S.card ≤ (Finset.range (2 * H / M + 1)).card := by
      refine Finset.card_le_card_of_injOn (fun v => ((v - v₀) / (M : ℤ)).toNat) ?_ ?_
      · intro v hv
        have hv_hi : v ≤ (H : ℤ) := (Finset.mem_Icc.mp (Finset.mem_filter.mp hv).1).2
        have hv_ge : v₀ ≤ v := Finset.min'_le S v hv
        have hdiff_le : v - v₀ ≤ (2 * H : ℤ) := by omega
        have hM_int : (0 : ℤ) < (M : ℤ) := Nat.cast_pos.mpr hM
        have hq_nn : 0 ≤ (v - v₀) / (M : ℤ) := Int.ediv_nonneg (by omega) hM_int.le
        have hq_le : (v - v₀) / (M : ℤ) ≤ ((2 * H / M : ℕ) : ℤ) := by
          rw [Int.natCast_ediv]
          exact Int.ediv_le_ediv hM_int (by push_cast; omega)
        dsimp only
        exact Finset.mem_range.mpr (by omega)
      · intro v₁ hv₁ v₂ hv₂ heq
        have hv₁_ge : v₀ ≤ v₁ := Finset.min'_le S v₁ hv₁
        have hv₂_ge : v₀ ≤ v₂ := Finset.min'_le S v₂ hv₂
        have hdvd₁ : (M : ℤ) ∣ (v₁ - v₀) := by
          have : v₁ - v₀ = (v₁ - r) - (v₀ - r) := by ring
          rw [this]; exact dvd_sub (Finset.mem_filter.mp hv₁).2 hv₀_dvd
        have hdvd₂ : (M : ℤ) ∣ (v₂ - v₀) := by
          have : v₂ - v₀ = (v₂ - r) - (v₀ - r) := by ring
          rw [this]; exact dvd_sub (Finset.mem_filter.mp hv₂).2 hv₀_dvd
        have hM_int : (0 : ℤ) < (M : ℤ) := Nat.cast_pos.mpr hM
        have hq_eq : (v₁ - v₀) / (M : ℤ) = (v₂ - v₀) / (M : ℤ) := by
          dsimp only at heq
          have h1 := Int.toNat_of_nonneg (Int.ediv_nonneg (by omega : 0 ≤ v₁ - v₀) hM_int.le)
          have h2 := Int.toNat_of_nonneg (Int.ediv_nonneg (by omega : 0 ≤ v₂ - v₀) hM_int.le)
          omega
        have hm₁ := Int.mul_ediv_cancel' hdvd₁
        have hm₂ := Int.mul_ediv_cancel' hdvd₂
        rw [hq_eq] at hm₁
        linarith
    simpa [Finset.card_range] using hcard
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

/-- **Sequential Insertion Upper Bound (`Jet-extensions` §4.3):**
For every ordering `σ : Fin (N + 1) ≃ Fin (N + 1)` starting at `0` (`σ 0 = 0`),
`(boundedStepJets k N H).card ≤ ∏_{i > 0} (2 * H / siteInsertMod k σ i + 1)`. -/
theorem boundedStepJets_card_le (k N H : ℕ)
    (σ : Fin (N + 1) ≃ Fin (N + 1)) (hσ0 : σ 0 = 0) :
    (boundedStepJets k N H).card ≤
      ∏ i ∈ (Finset.univ : Finset (Fin (N + 1))).filter (fun i => (0 : Fin (N + 1)) < i),
        (2 * H / siteInsertMod k σ i + 1) := by
  -- Induct on prefix length `m` (`1 ≤ m ≤ N + 1`) of restricted maps `Fin m → ℤ`:
  let proj : ∀ m : ℕ, m ≤ N + 1 → (Fin (N + 1) → ℤ) → (Fin m → ℤ) :=
    fun m hm f r => f (σ ⟨r.1, lt_of_lt_of_le r.2 hm⟩)
  have hind : ∀ m : ℕ, (hm : m ≤ N + 1) → 1 ≤ m →
      ((boundedStepJets k N H).image (proj m hm)).card ≤
        ∏ i ∈ (Finset.univ : Finset (Fin (N + 1))).filter
            (fun i => (0 : Fin (N + 1)) < i ∧ i.1 < m),
          (2 * H / siteInsertMod k σ i + 1) := by
    intro m
    induction m with
    | zero => intro _ h1; omega
    | succ m ih =>
        intro hm _
        by_cases hm0 : m = 0
        · subst hm0
          have hemp : (Finset.univ : Finset (Fin (N + 1))).filter
              (fun i => (0 : Fin (N + 1)) < i ∧ i.1 < 1) = ∅ := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false, not_and]
            intro hpos; have : 0 < i.1 := hpos; omega
          rw [hemp, Finset.prod_empty]
          have hsub : (boundedStepJets k N H).image (proj 1 hm) ⊆ {fun _ : Fin 1 => (0 : ℤ)} := by
            intro g hg
            rcases Finset.mem_image.mp hg with ⟨f, hf, rfl⟩
            rw [Finset.mem_singleton]
            ext r
            have hr0 : r.1 = 0 := by omega
            have hf0 : f 0 = 0 := (Finset.mem_filter.mp hf).2.1
            dsimp [proj]
            have hidx : (⟨r.1, lt_of_lt_of_le r.2 hm⟩ : Fin (N + 1)) = 0 := Fin.ext hr0
            rw [hidx, hσ0, hf0]
          exact le_trans (Finset.card_le_card hsub) (by simp)
        · have hm1 : 1 ≤ m := by omega
          have hm_le : m ≤ N + 1 := by omega
          let i_m : Fin (N + 1) := ⟨m, hm⟩
          have hsplit_set :
              (Finset.univ : Finset (Fin (N + 1))).filter
                  (fun i => (0 : Fin (N + 1)) < i ∧ i.1 < m + 1) =
                insert i_m ((Finset.univ : Finset (Fin (N + 1))).filter
                  (fun i => (0 : Fin (N + 1)) < i ∧ i.1 < m)) := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, i_m]
            constructor
            · rintro ⟨hpos, hlt⟩
              by_cases him : i.1 = m
              · left; exact Fin.ext him
              · right; exact ⟨hpos, by omega⟩
            · rintro (rfl | ⟨hpos, hlt⟩)
              · exact ⟨by change 0 < m; omega, Nat.lt_succ_self m⟩
              · exact ⟨hpos, by omega⟩
          have hnot_mem : i_m ∉ (Finset.univ : Finset (Fin (N + 1))).filter
              (fun i => (0 : Fin (N + 1)) < i ∧ i.1 < m) := by
            simp [i_m]
          rw [hsplit_set, Finset.prod_insert hnot_mem, mul_comm]
          -- Fiber counting over `restrict : (Fin (m + 1) → ℤ) → (Fin m → ℤ)`:
          let restrict : (Fin (m + 1) → ℤ) → (Fin m → ℤ) := fun g r => g r.castSucc
          have hfiber_le :
              ∀ p ∈ (boundedStepJets k N H).image (proj m hm_le),
                (((boundedStepJets k N H).image (proj (m + 1) hm)).filter
                  (fun g => restrict g = p)).card ≤ 2 * H / siteInsertMod k σ i_m + 1 := by
            intro p _
            set F := ((boundedStepJets k N H).image (proj (m + 1) hm)).filter
              (fun g => restrict g = p)
            by_cases hne : F.Nonempty
            · rcases hne with ⟨g₀, hg₀⟩
              let r₀ : ℤ := g₀ (Fin.last m)
              have hcard_inj :
                  F.card ≤ ((Finset.Icc (-(H : ℤ)) (H : ℤ)).filter
                    (fun v => (siteInsertMod k σ i_m : ℤ) ∣ (v - r₀))).card := by
                refine Finset.card_le_card_of_injOn (fun g => g (Fin.last m)) ?_ ?_
                · intro g hg
                  rcases Finset.mem_filter.mp hg with ⟨hg_im, hg_res⟩
                  rcases Finset.mem_filter.mp hg₀ with ⟨hg₀_im, hg₀_res⟩
                  rcases Finset.mem_image.mp hg_im with ⟨f, hf, rfl⟩
                  rcases Finset.mem_image.mp hg₀_im with ⟨f₀, hf₀, hg₀_eq⟩
                  refine Finset.mem_filter.mpr ⟨?_, ?_⟩
                  · exact Fintype.mem_piFinset.mp (Finset.mem_filter.mp hf).1 _
                  · rw [Int.ofNat_dvd_left]
                    refine Finset.lcm_dvd fun j hj => ?_
                    have hji : j < i_m := (Finset.mem_filter.mp hj).2
                    have hjm : j.1 < m := hji
                    have hpre_eq : f (σ j) = f₀ (σ j) := by
                      have h1 := congrFun hg_res ⟨j.1, hjm⟩
                      have h2 := congrFun hg₀_res ⟨j.1, hjm⟩
                      rw [← hg₀_eq] at h2
                      have h3 := h1.trans h2.symm
                      simpa [restrict, proj] using h3
                    have hne_s : σ i_m ≠ σ j := fun heq => hji.ne' (σ.injective heq)
                    have hd1 := (Finset.mem_filter.mp hf).2.2 (σ i_m) (σ j) hne_s
                    have hd2 := (Finset.mem_filter.mp hf₀).2.2 (σ i_m) (σ j) hne_s
                    have hsub_eq : proj (m + 1) hm f (Fin.last m) - r₀ =
                        (f (σ i_m) - f (σ j)) - (f₀ (σ i_m) - f₀ (σ j)) := by
                      dsimp [r₀]
                      rw [← hg₀_eq]
                      dsimp [proj, i_m, Fin.last]
                      linarith
                    rw [hsub_eq]
                    exact Int.ofNat_dvd_left.mp (dvd_sub hd1 hd2)
                · intro g₁ hg₁ g₂ hg₂ heq
                  have hr1 := (Finset.mem_filter.mp hg₁).2
                  have hr2 := (Finset.mem_filter.mp hg₂).2
                  ext r
                  refine Fin.lastCases heq (fun r' => ?_) r
                  exact congrFun (hr1.trans hr2.symm) r'
              exact le_trans hcard_inj (card_residue_class_in_Icc H (siteInsertMod_pos k σ i_m) r₀)
            · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
          have himage_maps :
              ∀ g ∈ (boundedStepJets k N H).image (proj (m + 1) hm),
                restrict g ∈ (boundedStepJets k N H).image (proj m hm_le) := by
            intro g hg
            rcases Finset.mem_image.mp hg with ⟨f, hf, rfl⟩
            exact Finset.mem_image.mpr ⟨f, hf, rfl⟩
          have hcard_mul := Finset.card_le_mul_card_image
            ((boundedStepJets k N H).image (proj (m + 1) hm))
            (2 * H / siteInsertMod k σ i_m + 1)
            (f := restrict)
            (fun p hp => by
              have hp' : p ∈ (boundedStepJets k N H).image (proj m hm_le) := by
                rcases Finset.mem_image.mp hp with ⟨g, hg, rfl⟩
                exact himage_maps g hg
              exact hfiber_le p hp')
          have him_sub :
              ((boundedStepJets k N H).image (proj (m + 1) hm)).image restrict ⊆
                (boundedStepJets k N H).image (proj m hm_le) := by
            intro p hp
            rcases Finset.mem_image.mp hp with ⟨g, hg, rfl⟩
            exact himage_maps g hg
          calc ((boundedStepJets k N H).image (proj (m + 1) hm)).card
              ≤ (((boundedStepJets k N H).image (proj (m + 1) hm)).image restrict).card *
                  (2 * H / siteInsertMod k σ i_m + 1) := by rw [mul_comm]; exact hcard_mul
            _ ≤ ((boundedStepJets k N H).image (proj m hm_le)).card *
                  (2 * H / siteInsertMod k σ i_m + 1) :=
                Nat.mul_le_mul_right _ (Finset.card_le_card him_sub)
            _ ≤ (∏ i ∈ (Finset.univ : Finset (Fin (N + 1))).filter
                  (fun i => (0 : Fin (N + 1)) < i ∧ i.1 < m),
                  (2 * H / siteInsertMod k σ i + 1)) *
                  (2 * H / siteInsertMod k σ i_m + 1) :=
                Nat.mul_le_mul_right _ (ih hm_le hm1)
  have hfull := hind (N + 1) le_rfl (Nat.succ_pos N)
  have hinj_full : Function.Injective (proj (N + 1) le_rfl) := by
    intro f₁ f₂ heq
    ext x
    have hx := congrFun heq (σ.symm x)
    simpa [proj] using hx
  rw [Finset.card_image_of_injective _ hinj_full] at hfull
  have hfilt_eq :
      (Finset.univ : Finset (Fin (N + 1))).filter (fun i => (0 : Fin (N + 1)) < i ∧ i.1 < N + 1) =
        (Finset.univ : Finset (Fin (N + 1))).filter (fun i => (0 : Fin (N + 1)) < i) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
    intro _
    exact i.2
  rwa [hfilt_eq] at hfull

/-- **Logarithmic Upper Bound (`Jet-extensions` eq. (1121) RHS):**
For every `A ≥ 0` and ordering `σ` starting at `0`,
`log C_k(N, ⌊e^A⌋) ≤ ∑_{i > 0} max(0, A - log M_σ(i)) + N * log 3`. -/
theorem log_boundedStepJets_card_le {k N : ℕ} (A : ℝ)
    (σ : Fin (N + 1) ≃ Fin (N + 1)) (hσ0 : σ 0 = 0) :
    Real.log ((boundedStepJets k N ⌊Real.exp A⌋₊).card : ℝ) ≤
      (∑ i ∈ (Finset.univ : Finset (Fin (N + 1))).filter (fun i => (0 : Fin (N + 1)) < i),
          max (0 : ℝ) (A - Real.log (siteInsertMod k σ i : ℝ))) +
        (N : ℝ) * Real.log 3 := by
  set S := (Finset.univ : Finset (Fin (N + 1))).filter (fun i => (0 : Fin (N + 1)) < i)
  have hS_card : S.card = N := by
    have hS_eq : S = Finset.univ.erase (0 : Fin (N + 1)) := by
      ext i
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      exact ⟨fun h => h.ne', fun h => Fin.pos_iff_ne_zero.mpr h⟩
    rw [hS_eq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
    omega
  have hcard_pos : 0 < ((boundedStepJets k N ⌊Real.exp A⌋₊).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0, zero_mem_boundedStepJets k N _⟩)
  have hle_nat : ((boundedStepJets k N ⌊Real.exp A⌋₊).card : ℝ) ≤
      ∏ i ∈ S, ((2 * ⌊Real.exp A⌋₊ / siteInsertMod k σ i + 1 : ℕ) : ℝ) := by
    exact_mod_cast boundedStepJets_card_le k N ⌊Real.exp A⌋₊ σ hσ0
  have hprod_le :
      ∀ (T : Finset (Fin (N + 1))) (a b : Fin (N + 1) → ℝ),
        (∀ i ∈ T, 0 ≤ a i) → (∀ i ∈ T, a i ≤ b i) → ∏ i ∈ T, a i ≤ ∏ i ∈ T, b i := by
    intro T a b ha hab
    induction T using Finset.induction_on with
    | empty => simp
    | insert x t hx ih =>
        rw [Finset.prod_insert hx, Finset.prod_insert hx]
        refine mul_le_mul (hab x (Finset.mem_insert_self x t))
          (ih (fun i hi => ha i (Finset.mem_insert_of_mem hi))
            (fun i hi => hab i (Finset.mem_insert_of_mem hi)))
          (Finset.prod_nonneg fun i hi => ha i (Finset.mem_insert_of_mem hi))
          (le_trans (ha x (Finset.mem_insert_self x t)) (hab x (Finset.mem_insert_self x t)))
  have hle_exp :
      (∏ i ∈ S, ((2 * ⌊Real.exp A⌋₊ / siteInsertMod k σ i + 1 : ℕ) : ℝ)) ≤
        ∏ i ∈ S, (3 * Real.exp (max (0 : ℝ) (A - Real.log (siteInsertMod k σ i : ℝ)))) := by
    refine hprod_le S _ _ (fun i _ => Nat.cast_nonneg _) fun i _ => ?_
    have hM_pos : (0 : ℝ) < (siteInsertMod k σ i : ℝ) :=
      Nat.cast_pos.mpr (siteInsertMod_pos k σ i)
    have hdiv_le :
        ((2 * ⌊Real.exp A⌋₊ / siteInsertMod k σ i : ℕ) : ℝ) ≤
          2 * Real.exp A / (siteInsertMod k σ i : ℝ) := by
      rw [le_div_iff₀ hM_pos]
      have h1 : ((2 * ⌊Real.exp A⌋₊ / siteInsertMod k σ i : ℕ) : ℝ) *
          (siteInsertMod k σ i : ℝ) ≤ (2 * ⌊Real.exp A⌋₊ : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self (2 * ⌊Real.exp A⌋₊) (siteInsertMod k σ i)
      have h2 : (⌊Real.exp A⌋₊ : ℝ) ≤ Real.exp A := Nat.floor_le (Real.exp_pos A).le
      linarith
    have hexp_eq :
        Real.exp A / (siteInsertMod k σ i : ℝ) =
          Real.exp (A - Real.log (siteInsertMod k σ i : ℝ)) := by
      rw [Real.exp_sub, Real.exp_log hM_pos]
    have h1_le : (1 : ℝ) ≤ Real.exp (max (0 : ℝ) (A - Real.log (siteInsertMod k σ i : ℝ))) :=
      Real.one_le_exp (le_max_left _ _)
    have hexp_le :
        Real.exp (A - Real.log (siteInsertMod k σ i : ℝ)) ≤
          Real.exp (max (0 : ℝ) (A - Real.log (siteInsertMod k σ i : ℝ))) :=
      Real.exp_le_exp.mpr (le_max_right _ _)
    have h2mul : 2 * Real.exp A / (siteInsertMod k σ i : ℝ) =
        2 * (Real.exp A / (siteInsertMod k σ i : ℝ)) := by ring
    push_cast
    linarith
  have hlog_le := Real.log_le_log hcard_pos (le_trans hle_nat hle_exp)
  rw [Real.log_prod (fun i _ => mul_ne_zero (by norm_num) (Real.exp_pos _).ne')] at hlog_le
  have hsum_eq :
      (∑ i ∈ S, Real.log (3 * Real.exp (max (0 : ℝ) (A - Real.log (siteInsertMod k σ i : ℝ))))) =
        (∑ i ∈ S, max (0 : ℝ) (A - Real.log (siteInsertMod k σ i : ℝ))) + (N : ℝ) * Real.log 3 := by
    have hterm : ∀ i ∈ S,
        Real.log (3 * Real.exp (max (0 : ℝ) (A - Real.log (siteInsertMod k σ i : ℝ)))) =
          max (0 : ℝ) (A - Real.log (siteInsertMod k σ i : ℝ)) + Real.log 3 := by
      intro i _
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, add_comm]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, hS_card,
      nsmul_eq_mul]
  rwa [hsum_eq] at hlog_le

/-- Generalized Chinese Remainder Theorem for finitely many moduli with pairwise compatible
residues `(gcd (m i) (m j) : ℤ) ∣ (r i - r j)`. -/
lemma exists_int_congr_finset_of_gcd_dvd {α : Type*} (S : Finset α) (m : α → ℕ) (r : α → ℤ)
    (hm_pos : ∀ i ∈ S, 0 < m i)
    (hcompat : ∀ i ∈ S, ∀ j ∈ S, (Nat.gcd (m i) (m j) : ℤ) ∣ (r i - r j)) :
    ∃ x : ℤ, ∀ i ∈ S, (m i : ℤ) ∣ (x - r i) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, fun _ h => absurd h (Finset.notMem_empty _)⟩
  | insert a s ha ih =>
      rcases ih (fun i hi => hm_pos i (Finset.mem_insert_of_mem hi))
        (fun i hi j hj => hcompat i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))
        with ⟨x₀, hx₀⟩
      set M := s.lcm m
      have hM_pos : 0 < M := by
        refine Nat.pos_of_ne_zero fun h0 => ?_
        rw [Finset.lcm_eq_zero_iff] at h0
        rcases h0 with ⟨j, hjs, hj0⟩
        exact (hm_pos j (Finset.mem_insert_of_mem hjs)).ne' hj0
      have hma_pos : 0 < m a := hm_pos a (Finset.mem_insert_self a s)
      have hgcd_dvd : (Nat.gcd (m a) M : ℤ) ∣ (x₀ - r a) := by
        by_cases h0 : x₀ - r a = 0
        · rw [h0]; exact dvd_zero _
        · rw [Int.ofNat_dvd_left, ← Nat.factorization_le_iff_dvd
            (Nat.gcd_ne_zero_left hma_pos.ne') (Int.natAbs_ne_zero.mpr h0)]
          intro p
          by_cases hp : p.Prime
          · rw [Nat.factorization_gcd hma_pos.ne' hM_pos.ne', Finsupp.inf_apply]
            set e := min ((m a).factorization p) (M.factorization p)
            by_cases he0 : e = 0
            · rw [he0]; exact Nat.zero_le _
            · have he1 : 1 ≤ e := Nat.pos_of_ne_zero he0
              have hdvd_M : p ^ e ∣ M :=
                (hp.pow_dvd_iff_le_factorization hM_pos.ne').mpr (min_le_right _ _)
              have hlcm_ex : ∀ (t : Finset α), (∀ j ∈ t, 0 < m j) →
                  p ^ e ∣ t.lcm m → ∃ j ∈ t, p ^ e ∣ m j := by
                intro t
                induction t using Finset.induction_on with
                | empty =>
                    intro _ h1
                    have hle1 : p ^ e ≤ 1 := Nat.le_of_dvd Nat.one_pos (by simpa using h1)
                    have hge2 : 2 ≤ p ^ e :=
                      le_trans hp.two_le (le_self_pow₀ hp.one_lt.le (by omega))
                    omega
                | insert b u hb ihu =>
                    intro hpos_u h
                    rw [Finset.lcm_insert] at h
                    have hmb : 0 < m b := hpos_u b (Finset.mem_insert_self b u)
                    have hlu : 0 < u.lcm m := by
                      refine Nat.pos_of_ne_zero fun h0 => ?_
                      rw [Finset.lcm_eq_zero_iff] at h0
                      rcases h0 with ⟨j, hju, hj0⟩
                      exact (hpos_u j (Finset.mem_insert_of_mem hju)).ne' hj0
                    have hle_sup := (hp.pow_dvd_iff_le_factorization
                      (Nat.lcm_ne_zero hmb.ne' hlu.ne')).mp h
                    rw [Nat.factorization_lcm hmb.ne' hlu.ne', Finsupp.sup_apply] at hle_sup
                    rcases le_max_iff.mp hle_sup with h1 | h2
                    · exact ⟨b, Finset.mem_insert_self b u,
                        (hp.pow_dvd_iff_le_factorization hmb.ne').mpr h1⟩
                    · rcases ihu (fun j hj => hpos_u j (Finset.mem_insert_of_mem hj))
                        ((hp.pow_dvd_iff_le_factorization hlu.ne').mpr h2) with ⟨j, hju, hj⟩
                      exact ⟨j, Finset.mem_insert_of_mem hju, hj⟩
              rcases hlcm_ex s (fun j hj => hm_pos j (Finset.mem_insert_of_mem hj)) hdvd_M with
                ⟨j, hjs, hj_dvd⟩
              have hma_dvd : p ^ e ∣ m a :=
                (hp.pow_dvd_iff_le_factorization hma_pos.ne').mpr (min_le_left _ _)
              have hgcd_j : ((p ^ e : ℕ) : ℤ) ∣ (r a - r j) :=
                dvd_trans (Int.ofNat_dvd.mpr (Nat.dvd_gcd hma_dvd hj_dvd))
                  (hcompat a (Finset.mem_insert_self a s) j (Finset.mem_insert_of_mem hjs))
              have hx_j : ((p ^ e : ℕ) : ℤ) ∣ (x₀ - r j) :=
                dvd_trans (Int.ofNat_dvd.mpr hj_dvd) (hx₀ j hjs)
              have hdiff : ((p ^ e : ℕ) : ℤ) ∣ (x₀ - r a) := by
                have heq : x₀ - r a = (x₀ - r j) - (r a - r j) := by ring
                rw [heq]; exact dvd_sub hx_j hgcd_j
              exact (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr h0)).mp
                (Int.ofNat_dvd_left.mp hdiff)
          · rw [Nat.factorization_eq_zero_of_not_prime _ hp]; exact Nat.zero_le _
      rcases hgcd_dvd with ⟨q, hq⟩
      have hbez : (Nat.gcd (m a) M : ℤ) =
          (m a : ℤ) * Int.gcdA (m a) M + (M : ℤ) * Int.gcdB (m a) M := by
        simpa [Int.gcd_natCast_natCast] using Int.gcd_eq_gcd_ab (m a : ℤ) (M : ℤ)
      let x : ℤ := x₀ - (M : ℤ) * (Int.gcdB (m a) M * q)
      refine ⟨x, fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with hia | his
      · rw [hia]
        refine ⟨Int.gcdA (m a) M * q, ?_⟩
        dsimp [x]
        have : x₀ - r a = ((m a : ℤ) * Int.gcdA (m a) M + (M : ℤ) * Int.gcdB (m a) M) * q := by
          rw [← hbez, hq]
        linarith
      · have hM_dvd : (m i : ℤ) ∣ (M : ℤ) := Int.ofNat_dvd.mpr (Finset.dvd_lcm his)
        have h1 : x - r i = (x₀ - r i) - (M : ℤ) * (Int.gcdB (m a) M * q) := by dsimp [x]; ring
        rw [h1]
        exact dvd_sub (hx₀ i his) (dvd_mul_of_dvd_left hM_dvd _)

/-- **Value-Lattice Coset Pigeonhole Lower Bound (`Jet-extensions` §4.3):**
For every `k ≥ 2`, `N, H : ℕ`, and ordering `σ` starting at `0`,
`(H + 1) ^ N ≤ (boundedStepJets k N H).card * ∏_{i > 0} siteInsertMod k σ i`. -/
theorem boundedStepJets_card_lower {k : ℕ} (hk : 2 ≤ k) (N H : ℕ)
    (σ : Fin (N + 1) ≃ Fin (N + 1)) (hσ0 : σ 0 = 0) :
    (H + 1) ^ N ≤
      (boundedStepJets k N H).card *
        ∏ i ∈ (Finset.univ : Finset (Fin (N + 1))).filter (fun i => (0 : Fin (N + 1)) < i),
          siteInsertMod k σ i := by
  set S := (Finset.univ : Finset (Fin (N + 1))).filter (fun i => (0 : Fin (N + 1)) < i)
  -- For any `g : Fin (N + 1) → ℤ` with `g 0 = 0`, inductively build `h` with `IsStepJet k N h`
  -- such that `0 ≤ g (σ i) - h (σ i) < siteInsertMod k σ i` for every `i > 0`:
  have hrep : ∀ g : Fin (N + 1) → ℤ, g 0 = 0 →
      ∃ h : Fin (N + 1) → ℤ, IsStepJet k N h ∧
        ∀ i ∈ S, 0 ≤ g (σ i) - h (σ i) ∧ g (σ i) - h (σ i) < (siteInsertMod k σ i : ℤ) := by
    intro g hg0
    -- Build `hVal : Fin (N + 1) → ℤ` (indexed by insertion order `r`, so `h (σ r) = hVal r`)
    -- by induction on prefix length `m ≤ N + 1`:
    have hind : ∀ m : ℕ, m ≤ N + 1 →
        ∃ hVal : Fin (N + 1) → ℤ,
          hVal 0 = 0 ∧
          (∀ i j : Fin (N + 1), i.1 < m → j.1 < m → i ≠ j →
            (stepModulus k ((σ i : ℤ) - (σ j : ℤ)).natAbs : ℤ) ∣ (hVal i - hVal j)) ∧
          (∀ i : Fin (N + 1), 0 < i.1 → i.1 < m →
            0 ≤ g (σ i) - hVal i ∧ g (σ i) - hVal i < (siteInsertMod k σ i : ℤ)) := by
      intro m
      induction m with
      | zero =>
          intro _
          exact ⟨fun _ => 0, rfl, fun _ _ hi => by omega, fun _ _ hi => by omega⟩
      | succ m ih =>
          intro hm
          rcases ih (by omega) with ⟨hPrev, hPrev0, hPrev_jet, hPrev_rem⟩
          by_cases hm0 : m = 0
          · subst hm0
            refine ⟨hPrev, hPrev0, fun i j hi hj hij => ?_, fun i hi1 hi2 => by omega⟩
            have hi0 : i.1 = 0 := by omega
            have hj0 : j.1 = 0 := by omega
            exact absurd (Fin.ext (by omega)) hij
          · let i_m : Fin (N + 1) := ⟨m, hm⟩
            let prevSet : Finset (Fin (N + 1)) :=
              (Finset.univ : Finset (Fin (N + 1))).filter (fun j => j < i_m)
            have hcrt := exists_int_congr_finset_of_gcd_dvd prevSet
              (fun j => stepModulus k ((σ i_m : ℤ) - (σ j : ℤ)).natAbs)
              (fun j => hPrev j)
              (fun j _ => stepModulus_pos k _)
              (fun j₁ hj₁ j₂ hj₂ => by
                by_cases h12 : j₁ = j₂
                · subst h12; simp
                · have h1m : j₁.1 < m := (Finset.mem_filter.mp hj₁).2
                  have h2m : j₂.1 < m := (Finset.mem_filter.mp hj₂).2
                  have hne1 : (σ i_m : ℤ) ≠ (σ j₁ : ℤ) := fun h =>
                    (Finset.mem_filter.mp hj₁).2.ne' (σ.injective (Fin.ext (by omega)))
                  have hne2 : (σ i_m : ℤ) ≠ (σ j₂ : ℤ) := fun h =>
                    (Finset.mem_filter.mp hj₂).2.ne' (σ.injective (Fin.ext (by omega)))
                  have hne12 : (σ j₁ : ℤ) ≠ (σ j₂ : ℤ) := fun h =>
                    h12 (σ.injective (Fin.ext (by omega)))
                  exact dvd_trans (Int.ofNat_dvd.mpr (gcd_stepModulus_dvd hk hne1 hne2 hne12))
                    (hPrev_jet j₁ j₂ h1m h2m h12))
            rcases hcrt with ⟨x₀, hx₀⟩
            set M := siteInsertMod k σ i_m
            have hM_pos : (0 : ℤ) < (M : ℤ) := Nat.cast_pos.mpr (siteInsertMod_pos k σ i_m)
            let val_m : ℤ := g (σ i_m) - ((g (σ i_m) - x₀) % (M : ℤ))
            let hNew : Fin (N + 1) → ℤ := fun r => if r = i_m then val_m else hPrev r
            have hval_congr : (M : ℤ) ∣ (val_m - x₀) := by
              refine ⟨(g (σ i_m) - x₀) / (M : ℤ), ?_⟩
              have hdiv := Int.emod_add_mul_ediv (g (σ i_m) - x₀) (M : ℤ)
              dsimp [val_m]
              linarith
            refine ⟨hNew, ?_, ?_, ?_⟩
            · have hne0 : (0 : Fin (N + 1)) ≠ i_m := fun h => hm0 (congrArg Fin.val h).symm
              simp [hNew, hne0, hPrev0]
            · intro i j hi hj hij
              by_cases him : i = i_m
              · subst him
                have hjm_ne : j.1 ≠ m := fun h => hij (Fin.ext h.symm)
                have hjm : j < i_m := by change j.1 < m; omega
                have hj_ne : j ≠ i_m := hjm.ne
                simp only [hNew, ↓reduceIte, hj_ne]
                have hstep_dvd_M :
                    (stepModulus k ((σ i_m : ℤ) - (σ j : ℤ)).natAbs : ℤ) ∣ (M : ℤ) :=
                  Int.ofNat_dvd.mpr
                    (Finset.dvd_lcm (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjm⟩))
                have h1 : val_m - hPrev j = (val_m - x₀) + (x₀ - hPrev j) := by ring
                rw [h1]
                exact dvd_add (dvd_trans hstep_dvd_M hval_congr)
                  (hx₀ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjm⟩))
              · by_cases hjm : j = i_m
                · subst hjm
                  have him_ne : i.1 ≠ m := fun h => hij (Fin.ext h)
                  have him_lt : i < i_m := by change i.1 < m; omega
                  simp only [hNew, ↓reduceIte, him]
                  have hstep_dvd_M :
                      (stepModulus k ((σ i_m : ℤ) - (σ i : ℤ)).natAbs : ℤ) ∣ (M : ℤ) :=
                    Int.ofNat_dvd.mpr
                      (Finset.dvd_lcm (Finset.mem_filter.mpr ⟨Finset.mem_univ i, him_lt⟩))
                  have hsym :
                      ((σ i : ℤ) - (σ i_m : ℤ)).natAbs =
                        ((σ i_m : ℤ) - (σ i : ℤ)).natAbs := by
                    rw [← Int.natAbs_neg]; congr 1; ring
                  rw [hsym]
                  have h1 : hPrev i - val_m = -((val_m - x₀) + (x₀ - hPrev i)) := by ring
                  rw [h1]
                  exact dvd_neg.mpr (dvd_add (dvd_trans hstep_dvd_M hval_congr)
                    (hx₀ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, him_lt⟩)))
                · simp only [hNew, him, hjm, ↓reduceIte]
                  have him_ne : i.1 ≠ m := fun h => him (Fin.ext h)
                  have hjm_ne : j.1 ≠ m := fun h => hjm (Fin.ext h)
                  exact hPrev_jet i j (by omega) (by omega) hij
            · intro i hi1 hi2
              by_cases him : i = i_m
              · subst him
                simp only [hNew, ↓reduceIte]
                have hsub : g (σ i_m) - val_m = (g (σ i_m) - x₀) % (M : ℤ) := by
                  dsimp [val_m]; ring
                rw [hsub]
                exact ⟨Int.emod_nonneg _ hM_pos.ne', Int.emod_lt_of_pos _ hM_pos⟩
              · simp only [hNew, him, ↓reduceIte]
                have him_ne : i.1 ≠ m := fun h => him (Fin.ext h)
                exact hPrev_rem i hi1 (by omega)
    rcases hind (N + 1) le_rfl with ⟨hVal, hVal0, hVal_jet, hVal_rem⟩
    refine ⟨fun x => hVal (σ.symm x), ⟨?_, ?_⟩, ?_⟩
    · have h0 : σ.symm 0 = 0 := by simpa [hσ0] using Equiv.symm_apply_apply σ 0
      change hVal (σ.symm 0) = 0
      rw [h0, hVal0]
    · intro x y hxy
      have hne : σ.symm x ≠ σ.symm y := fun h => hxy (σ.symm.injective h)
      have hj := hVal_jet (σ.symm x) (σ.symm y) (σ.symm x).2 (σ.symm y).2 hne
      simpa using hj
    · intro i hi
      have hi1 : 0 < i.1 := (Finset.mem_filter.mp hi).2
      simpa using hVal_rem i hi1 i.2
  -- Pigeonhole on the nonnegative box `B = {g | g 0 = 0 ∧ ∀ i > 0, 0 ≤ g i ≤ H}`:
  let B : Finset (Fin (N + 1) → ℤ) :=
    (Fintype.piFinset (fun i : Fin (N + 1) =>
      if i = 0 then ({0} : Finset ℤ) else Finset.Icc (0 : ℤ) (H : ℤ)))
  have hB_card : B.card = (H + 1) ^ N := by
    dsimp [B]
    rw [Fintype.card_piFinset,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin (N + 1)))]
    simp only [↓reduceIte, Finset.card_singleton, one_mul]
    have hprod :
        (∏ i ∈ Finset.univ.erase (0 : Fin (N + 1)),
            (if i = 0 then ({0} : Finset ℤ) else Finset.Icc (0 : ℤ) (H : ℤ)).card) =
          ∏ _i ∈ Finset.univ.erase (0 : Fin (N + 1)), (H + 1) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
      simp only [hi0, ↓reduceIte, Int.card_Icc]
      omega
    rw [hprod, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
    simp
  choose hFn hh_jet hh_rem using hrep
  let remTuple : (Fin (N + 1) → ℤ) → (∀ i : {i : Fin (N + 1) // i ∈ S},
      Fin (siteInsertMod k σ i.1)) := fun g i =>
    if hg0 : g 0 = 0 then
      ⟨(g (σ i.1) - hFn g hg0 (σ i.1)).toNat, by
        have h := hh_rem g hg0 i.1 i.2
        omega⟩
    else ⟨0, siteInsertMod_pos k σ i.1⟩
  let T : Finset (∀ i : {i : Fin (N + 1) // i ∈ S}, Fin (siteInsertMod k σ i.1)) := Finset.univ
  have hT_card : T.card = ∏ i ∈ S, siteInsertMod k σ i := by
    dsimp [T]
    rw [Fintype.card_pi]
    simp only [Fintype.card_fin]
    exact Finset.prod_coe_sort S (fun i => siteInsertMod k σ i)
  have hT_ne : T.Nonempty := ⟨fun i => ⟨0, siteInsertMod_pos k σ i.1⟩, Finset.mem_univ _⟩
  -- Pigeonhole: `B.card = ∑ t ∈ T, (B.filter (remTuple · = t)).card ≤ T.card * max_fiber`:
  have hsum_fibers :
      B.card = ∑ t ∈ T, (B.filter (fun g => remTuple g = t)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext g
      simp [T]
    · intro t₁ _ t₂ _ h12
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro g hg₁ hg₂
      exact h12 ((Finset.mem_filter.mp hg₁).2.symm.trans (Finset.mem_filter.mp hg₂).2)
  have hfiber_le_jets : ∀ t ∈ T,
      (B.filter (fun g => remTuple g = t)).card ≤ (boundedStepJets k N H).card := by
    intro t _
    set F := B.filter (fun g => remTuple g = t)
    by_cases hne : F.Nonempty
    · rcases hne with ⟨g₀, hg₀⟩
      have hg₀_B : g₀ ∈ B := (Finset.mem_filter.mp hg₀).1
      have hg₀_0 : g₀ 0 = 0 := by
        have := Fintype.mem_piFinset.mp hg₀_B 0
        simpa using this
      refine Finset.card_le_card_of_injOn (fun g => g - g₀) ?_ ?_
      · intro g hg
        have hg_B : g ∈ B := (Finset.mem_filter.mp hg).1
        have hg_0 : g 0 = 0 := by
          have := Fintype.mem_piFinset.mp hg_B 0
          simpa using this
        have hrem_eq : remTuple g = remTuple g₀ :=
          (Finset.mem_filter.mp hg).2.trans (Finset.mem_filter.mp hg₀).2.symm
        have hdiff_eq : g - g₀ = hFn g hg_0 - hFn g₀ hg₀_0 := by
          ext x
          by_cases hx0 : x = 0
          · subst hx0
            simp [hg_0, hg₀_0, (hh_jet g hg_0).1, (hh_jet g₀ hg₀_0).1]
          · let i := σ.symm x
            have hiS : i ∈ S := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              refine Fin.pos_iff_ne_zero.mpr fun h0 => hx0 ?_
              have := congrArg σ h0
              simpa [i, hσ0] using this
            have hrem_i := congrArg Fin.val (congrFun hrem_eq ⟨i, hiS⟩)
            dsimp [remTuple] at hrem_i
            simp only [hg_0, hg₀_0, ↓reduceDIte] at hrem_i
            have h1 := hh_rem g hg_0 i hiS
            have h2 := hh_rem g₀ hg₀_0 i hiS
            have hσi : σ i = x := Equiv.apply_symm_apply σ x
            rw [hσi] at hrem_i h1 h2
            have heq_sub : g x - hFn g hg_0 x = g₀ x - hFn g₀ hg₀_0 x := by omega
            simp only [Pi.sub_apply]
            linarith
        refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun x => ?_, ?_⟩
        · by_cases hx0 : x = 0
          · subst hx0; simp [hg_0, hg₀_0]
          · have hgx := Fintype.mem_piFinset.mp hg_B x
            have hg₀x := Fintype.mem_piFinset.mp hg₀_B x
            simp only [hx0, ↓reduceIte, Finset.mem_Icc] at hgx hg₀x
            dsimp only
            simp only [Pi.sub_apply]
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · dsimp only
          rw [hdiff_eq]
          refine ⟨by simp [(hh_jet g hg_0).1, (hh_jet g₀ hg₀_0).1], fun i j hij => ?_⟩
          have h1 := (hh_jet g hg_0).2 i j hij
          have h2 := (hh_jet g₀ hg₀_0).2 i j hij
          have hsub : (hFn g hg_0 - hFn g₀ hg₀_0) i - (hFn g hg_0 - hFn g₀ hg₀_0) j =
              (hFn g hg_0 i - hFn g hg_0 j) - (hFn g₀ hg₀_0 i - hFn g₀ hg₀_0 j) := by
            simp only [Pi.sub_apply]; ring
          rw [hsub]
          exact dvd_sub h1 h2
      · intro g₁ _ g₂ _ heq
        ext x
        have hx := congrFun heq x
        simp only [Pi.sub_apply] at hx
        linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  calc (H + 1) ^ N = B.card := hB_card.symm
    _ = ∑ t ∈ T, (B.filter (fun g => remTuple g = t)).card := hsum_fibers
    _ ≤ ∑ _t ∈ T, (boundedStepJets k N H).card := Finset.sum_le_sum hfiber_le_jets
    _ = (boundedStepJets k N H).card * T.card := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (boundedStepJets k N H).card * ∏ i ∈ S, siteInsertMod k σ i := by rw [hT_card]

/-- **Logarithmic Lower Bound (`Jet-extensions` eq. (1121) LHS):**
For every `k ≥ 2`, `N : ℕ`, and `A ≥ 0`,
`max 0 (N * A - log (totalInsertMod k N)) ≤ log C_k(N, ⌊e^A⌋)`. -/
theorem log_boundedStepJets_card_lower {k : ℕ} (hk : 2 ≤ k) (N : ℕ) (A : ℝ) :
    max (0 : ℝ) ((N : ℝ) * A - Real.log (totalInsertMod k N : ℝ)) ≤
      Real.log ((boundedStepJets k N ⌊Real.exp A⌋₊).card : ℝ) := by
  have hcard_ge1 : (1 : ℝ) ≤ ((boundedStepJets k N ⌊Real.exp A⌋₊).card : ℝ) :=
    Nat.one_le_cast.mpr (Finset.card_pos.mpr ⟨0, zero_mem_boundedStepJets k N _⟩)
  refine max_le (Real.log_nonneg hcard_ge1) ?_
  have hlow := boundedStepJets_card_lower hk N ⌊Real.exp A⌋₊ (Equiv.refl _) rfl
  rw [prod_siteInsertMod_eq_totalInsertMod hk N (Equiv.refl _)] at hlow
  have hlow_real :
      (((⌊Real.exp A⌋₊ + 1 : ℕ) : ℝ) ^ N) ≤
        ((boundedStepJets k N ⌊Real.exp A⌋₊).card : ℝ) * (totalInsertMod k N : ℝ) := by
    exact_mod_cast hlow
  have hexp_lt : Real.exp A < ((⌊Real.exp A⌋₊ + 1 : ℕ) : ℝ) := by
    push_cast; exact Nat.lt_floor_add_one (Real.exp A)
  have hexp_pow : Real.exp ((N : ℝ) * A) ≤ ((⌊Real.exp A⌋₊ + 1 : ℕ) : ℝ) ^ N := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos A).le hexp_lt.le N
  have hlog := Real.log_le_log (Real.exp_pos _) (le_trans hexp_pow hlow_real)
  rw [Real.log_exp, Real.log_mul (by linarith) (Nat.cast_ne_zero.mpr (totalInsertMod_pos k N).ne')]
    at hlog
  linarith

/-- **Exact Sub-Critical Entropy Slack Identity (`Jet-extensions` line 1159):**
`∑_{i ∈ S} max(0, A - ℓ i) - (|S| * A - ∑_{i ∈ S} ℓ i) = ∑_{i ∈ S} max(0, ℓ i - A)`. -/
theorem subcritical_slack_identity {ι : Type*} (S : Finset ι) (A : ℝ) (ℓ : ι → ℝ) :
    (∑ i ∈ S, max (0 : ℝ) (A - ℓ i)) - ((S.card : ℝ) * A - ∑ i ∈ S, ℓ i) =
      ∑ i ∈ S, max (0 : ℝ) (ℓ i - A) := by
  have h1 : (S.card : ℝ) * A - ∑ i ∈ S, ℓ i = ∑ i ∈ S, (A - ℓ i) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [h1, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : A ≤ ℓ i
  · rw [max_eq_left (by linarith : A - ℓ i ≤ 0), max_eq_right (by linarith : 0 ≤ ℓ i - A)]
    ring
  · push Not at h
    rw [max_eq_right (by linarith : 0 ≤ A - ℓ i), max_eq_left (by linarith : ℓ i - A ≤ 0)]
    ring

end ArithmeticJets.SiteInsertionOrder
