/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ArithmeticJets.HankelRigidity
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Primorial

/-!
# End-to-End Finite & Global Subexponential Polynomial Rigidity Bootstrap

This module closes the end-to-end finite-window and global subexponential polynomial rigidity
pipeline atop `ArithmeticJets.HankelRigidity`:

1. **Finite Box & Modular Pigeonhole Recurrence Construction (`pigeonhole_int_recurrence`,
   `pigeonhole_mod_primorial_recurrence`)**:
   - `pigeonhole_int_recurrence`: finite box pigeonhole on `{0, ..., A}^(L + 1)` constructs a
     nonzero integer recurrence `Q ∈ ℤ[X]` with `Q.natDegree ≤ L` and
     `∑ j ∈ Q.support, |Q.coeff j| ≤ (L + 1) * A` annihilating `f` on `{0, ..., M - 1}` whenever
     `∀ n ≤ M + L, |f n| ≤ (H : ℤ)` and `(2 * (L + 1) * A * H + 1)^M < (A + 1)^(L + 1)`.
   - `pigeonhole_mod_primorial_recurrence`: binary pigeonhole into
     `∏_{p ≤ P₀} (Fin (p^k) → ZMod p)` constructs a nonzero `Q ∈ ℤ[X]` of degree `≤ L` and `ℓ¹`
     norm `≤ L + 1` annihilating `f` modulo every prime `p ≤ P₀` across `{0, ..., p^k - 1}`
     whenever `2 * P₀^(k + 1) ≤ L`.
2. **Monic `(X - 1)^r` Stripping & Hasse-Derivative Bad-Prime Bound (`strip_X_sub_one_pow`,
   `hasseDeriv_eval_one_eq_stripped`, `stripped_eval_one_abs_le`)**:
   Every nonzero `Q ∈ ℤ[X]` factors in `ℤ[X]` as `Q = (X - 1)^r * B` with `B ≠ 0`, `B.eval 1 ≠ 0`,
   and `r + B.natDegree = Q.natDegree`. Taylor/Hasse evaluation at `1` proves
   `(Polynomial.hasseDeriv r Q).eval 1 = B.eval 1` and the elementary bad-prime bound
   `0 < |B.eval 1| ∧ |B.eval 1| ≤ 2 ^ Q.natDegree * (∑ j ∈ Q.support, |Q.coeff j|)`.
3. **Elementary Primorial Bound & End-to-End Finite/Global Rigidity
   (`two_pow_div_six_lt_primorial`, `finite_interval_polynomial_rigidity`,
   `finite_window_full_period_rigidity`, `global_subexponential_polynomial_rigidity`,
   `global_period_p_polynomial_rigidity`)**:
   Couples `Chebyshev.theta_ge` (`2^(P / 6) < primorial P` for `P ≥ 5184`) and bad-prime
   cancellation with `HankelRigidity.crt_rigidity` and `HankelRigidity.period_collapse_full_window`
   to prove finite-window Newton polynomial rigidity and—by consecutive-scale degree locking
   `L(P₀ + 1) ≤ N'(P₀)`—global `ℚ[X]` polynomiality of every `f : ℕ → ℤ` with mod-`p` period `p^k`
   and subcritical growth `log(1 + |f n|) = o(n^(1 / (k * (k + 1))))` (`o(√n)` for `k = 1`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ArithmeticJets.FiniteRigidityBootstrap

open Finset Polynomial

/-! ## Section 1: Finite Box & Modular Pigeonhole Integer Recurrence Construction -/

lemma shiftEval_finset_sum {R ι : Type*} [CommRing R] (s : Finset ι) (P : ι → R[X])
    (f : ℕ → R) (x : ℕ) :
    HankelRigidity.shiftEval (∑ i ∈ s, P i) f x =
      ∑ i ∈ s, HankelRigidity.shiftEval (P i) f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [HankelRigidity.shiftEval]
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha,
      congrFun (HankelRigidity.shiftEval_add (P a) (∑ i ∈ s, P i) f) x, ih]

/-- Difference polynomial `∑_{j=0}^L (c₁(j) - c₂(j)) X^j ∈ ℤ[X]` attached to two box vectors. -/
noncomputable def boxDiffPoly {L A : ℕ} (c₁ c₂ : Fin (L + 1) → Fin (A + 1)) : ℤ[X] :=
  ∑ j : Fin (L + 1), Polynomial.monomial (j : ℕ) (((c₁ j : ℕ) : ℤ) - ((c₂ j : ℕ) : ℤ))

lemma boxDiffPoly_props {L A : ℕ} {c₁ c₂ : Fin (L + 1) → Fin (A + 1)} (hne : c₁ ≠ c₂) :
    let Q := boxDiffPoly c₁ c₂
    Q ≠ 0 ∧ Q.natDegree ≤ L ∧
      (∑ k ∈ Q.support, |Q.coeff k|) ≤ (((L + 1) * A : ℕ) : ℤ) ∧
      ∀ (f : ℕ → ℤ) (x : ℕ),
        HankelRigidity.shiftEval Q f x =
          (∑ j : Fin (L + 1), ((c₁ j : ℕ) : ℤ) * f (x + (j : ℕ))) -
            ∑ j : Fin (L + 1), ((c₂ j : ℕ) : ℤ) * f (x + (j : ℕ)) := by
  dsimp only
  let Q := boxDiffPoly c₁ c₂
  have hcoeff : ∀ k : ℕ, Q.coeff k =
      if hk : k < L + 1 then (((c₁ ⟨k, hk⟩ : ℕ) : ℤ) - ((c₂ ⟨k, hk⟩ : ℕ) : ℤ)) else 0 := by
    intro k
    dsimp [Q, boxDiffPoly]
    change (Polynomial.lcoeff ℤ k) (∑ j : Fin (L + 1), _) = _
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply, coeff_monomial]
    by_cases hk : k < L + 1
    · simp only [hk, ↓reduceDIte]
      rw [sum_eq_single (⟨k, hk⟩ : Fin (L + 1))]
      · simp
      · intro j _ hne_j
        have hval : (j : ℕ) ≠ k := fun h ↦ hne_j (Fin.ext h)
        simp [hval]
      · intro hnot
        exact False.elim (hnot (mem_univ _))
    · simp only [hk, ↓reduceDIte]
      refine sum_eq_zero fun j _ ↦ ?_
      have hval : (j : ℕ) ≠ k := by have := j.isLt; omega
      simp [hval]
  have hQ_ne : Q ≠ 0 := by
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hne
    intro hzero
    have hc0 : Q.coeff (j₀ : ℕ) = 0 := by rw [hzero, coeff_zero]
    rw [hcoeff (j₀ : ℕ)] at hc0
    simp only [j₀.isLt, ↓reduceDIte, Fin.eta] at hc0
    apply hj₀
    apply Fin.ext
    omega
  have hQ_deg : Q.natDegree ≤ L := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [hcoeff N]
    have hnlt : ¬ N < L + 1 := by omega
    simp [hnlt]
  have hQ_l1 : (∑ k ∈ Q.support, |Q.coeff k|) ≤ (((L + 1) * A : ℕ) : ℤ) := by
    have hsub : Q.support ⊆ range (L + 1) := by
      intro k hk
      exact mem_range.mpr
        (Nat.lt_succ_of_le ((Polynomial.le_natDegree_of_mem_supp k hk).trans hQ_deg))
    have hle_range : (∑ k ∈ Q.support, |Q.coeff k|) ≤ ∑ k ∈ range (L + 1), |Q.coeff k| :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ abs_nonneg _)
    refine hle_range.trans ?_
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ |Q.coeff k|) (L + 1)]
    have hbound : (∑ j : Fin (L + 1), |Q.coeff (j : ℕ)|) ≤
        ∑ _j : Fin (L + 1), (A : ℤ) := by
      refine sum_le_sum fun j _ ↦ ?_
      rw [hcoeff (j : ℕ)]
      simp only [j.isLt, ↓reduceDIte]
      have h1 : (c₁ j : ℕ) ≤ A := Nat.le_of_lt_succ (c₁ j).isLt
      have h2 : (c₂ j : ℕ) ≤ A := Nat.le_of_lt_succ (c₂ j).isLt
      rw [abs_le]
      constructor <;> omega
    refine hbound.trans ?_
    simp [Nat.cast_mul]
  refine ⟨hQ_ne, hQ_deg, hQ_l1, ?_⟩
  intro f x
  dsimp [Q, boxDiffPoly]
  rw [shiftEval_finset_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [HankelRigidity.shiftEval_monomial]
  ring

/-- **Finite Box Pigeonhole Recurrence Construction:**
For any `f : ℕ → ℤ` with `|f n| ≤ H` on `{0, ..., M + L}`, whenever
`(2 * (L + 1) * A * H + 1) ^ M < (A + 1) ^ (L + 1)`, there exists a nonzero polynomial `Q ∈ ℤ[X]`
with `Q.natDegree ≤ L` and `∑ j ∈ Q.support, |Q.coeff j| ≤ (L + 1) * A` annihilating `f` on
`{0, ..., M - 1}`. -/
theorem pigeonhole_int_recurrence (f : ℕ → ℤ) (L M A H : ℕ)
    (hf : ∀ n ≤ M + L, |f n| ≤ (H : ℤ))
    (hcard : (2 * (L + 1) * A * H + 1) ^ M < (A + 1) ^ (L + 1)) :
    ∃ Q : ℤ[X], Q ≠ 0 ∧ Q.natDegree ≤ L ∧
      (∑ j ∈ Q.support, |Q.coeff j|) ≤ (((L + 1) * A : ℕ) : ℤ) ∧
      ∀ x < M, HankelRigidity.shiftEval Q f x = 0 := by
  let B : ℕ := (L + 1) * A * H
  let evalBox : (Fin (L + 1) → Fin (A + 1)) → Fin M → ℤ := fun c x ↦
    ∑ j : Fin (L + 1), ((c j : ℕ) : ℤ) * f ((x : ℕ) + (j : ℕ))
  have hbound : ∀ (c : Fin (L + 1) → Fin (A + 1)) (x : Fin M),
      0 ≤ evalBox c x + (B : ℤ) ∧ (evalBox c x + (B : ℤ)).toNat < 2 * B + 1 := by
    intro c x
    have habs : |evalBox c x| ≤ (B : ℤ) := by
      dsimp [evalBox]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      have hterm : (∑ j : Fin (L + 1), |((c j : ℕ) : ℤ) * f ((x : ℕ) + (j : ℕ))|) ≤
          ∑ _j : Fin (L + 1), (A : ℤ) * (H : ℤ) := by
        refine sum_le_sum fun j _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        have hcj : ((c j : ℕ) : ℤ) ≤ (A : ℤ) :=
          by exact_mod_cast Nat.le_of_lt_succ (c j).isLt
        have hfx : |f ((x : ℕ) + (j : ℕ))| ≤ (H : ℤ) :=
          hf ((x : ℕ) + (j : ℕ)) (by have := x.isLt; have := j.isLt; omega)
        exact mul_le_mul hcj hfx (abs_nonneg _) (Nat.cast_nonneg A)
      refine hterm.trans ?_
      dsimp [B]
      simp [mul_assoc]
    obtain ⟨hlo, hhi⟩ := abs_le.mp habs
    have hnn : 0 ≤ evalBox c x + (B : ℤ) := by omega
    refine ⟨hnn, ?_⟩
    have hlt_int : evalBox c x + (B : ℤ) < ((2 * B + 1 : ℕ) : ℤ) := by push_cast; omega
    omega
  let Φ : (Fin (L + 1) → Fin (A + 1)) → (Fin M → Fin (2 * B + 1)) :=
    fun c x ↦ ⟨(evalBox c x + (B : ℤ)).toNat, (hbound c x).2⟩
  have hcard_lt : Fintype.card (Fin M → Fin (2 * B + 1)) <
      Fintype.card (Fin (L + 1) → Fin (A + 1)) := by
    simp only [Fintype.card_fun, Fintype.card_fin]
    have h2B : 2 * B + 1 = 2 * (L + 1) * A * H + 1 := by dsimp [B]; ring
    rwa [h2B]
  obtain ⟨c₁, c₂, hne, hΦ⟩ := Fintype.exists_ne_map_eq_of_card_lt Φ hcard_lt
  obtain ⟨hQ_ne, hQ_deg, hQ_l1, hQ_eval⟩ := boxDiffPoly_props hne
  refine ⟨boxDiffPoly c₁ c₂, hQ_ne, hQ_deg, hQ_l1, ?_⟩
  intro x hx
  rw [hQ_eval]
  have hfx := congrFun hΦ ⟨x, hx⟩
  have htoNat : (evalBox c₁ ⟨x, hx⟩ + (B : ℤ)).toNat =
      (evalBox c₂ ⟨x, hx⟩ + (B : ℤ)).toNat := congrArg Fin.val hfx
  have hnn1 := (hbound c₁ ⟨x, hx⟩).1
  have hnn2 := (hbound c₂ ⟨x, hx⟩).1
  have heq_box : evalBox c₁ ⟨x, hx⟩ = evalBox c₂ ⟨x, hx⟩ := by omega
  dsimp [evalBox] at heq_box
  linarith

/-- **Modular Primorial Box Pigeonhole Recurrence:**
Whenever `2 * P₀ ^ (k + 1) ≤ L`, binary box pigeonhole into `∏_{p ≤ P₀} (Fin (p^k) → ZMod p)`
constructs a nonzero polynomial `Q ∈ ℤ[X]` with `Q.natDegree ≤ L` and `ℓ¹` coefficient sum
`≤ L + 1` such that `(p : ℤ) ∣ shiftEval Q f x` for every prime `p ≤ P₀` and every `x < p^k`. -/
theorem pigeonhole_mod_primorial_recurrence (f : ℕ → ℤ) {k P₀ L : ℕ}
    (hL : 2 * P₀ ^ (k + 1) ≤ L) :
    ∃ Q : ℤ[X], Q ≠ 0 ∧ Q.natDegree ≤ L ∧
      (∑ j ∈ Q.support, |Q.coeff j|) ≤ (L + 1 : ℤ) ∧
      ∀ p ∈ (range (P₀ + 1)).filter Nat.Prime,
        ∀ x < p ^ k, (p : ℤ) ∣ HankelRigidity.shiftEval Q f x := by
  let S₀ : Finset ℕ := (range (P₀ + 1)).filter Nat.Prime
  have hneZero : ∀ p : S₀, NeZero (p : ℕ) :=
    fun p ↦ ⟨(mem_filter.mp p.2).2.ne_zero⟩
  let _instNeZero (p : S₀) : NeZero (p : ℕ) := hneZero p
  let Φ : (Fin (L + 1) → Fin 2) → (∀ p : S₀, Fin ((p : ℕ) ^ k) → ZMod (p : ℕ)) :=
    fun c p x ↦
      ((∑ j : Fin (L + 1), ((c j : ℕ) : ℤ) * f ((x : ℕ) + (j : ℕ)) : ℤ) : ZMod (p : ℕ))
  have hcard_cod : Fintype.card (∀ p : S₀, Fin ((p : ℕ) ^ k) → ZMod (p : ℕ)) ≤
      2 ^ (2 * P₀ ^ (k + 1)) := by
    rw [Fintype.card_pi]
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]
    have hattach : (∏ p : S₀, (p : ℕ) ^ ((p : ℕ) ^ k)) = ∏ p ∈ S₀, p ^ (p ^ k) := by
      exact prod_coe_sort S₀ (fun p ↦ p ^ (p ^ k))
    rw [hattach]
    have hle_pow : (∏ p ∈ S₀, p ^ (p ^ k)) ≤ ∏ p ∈ S₀, p ^ (P₀ ^ k) := by
      refine prod_le_prod fun p hp ↦ ?_
      obtain ⟨hp_range, hp_prime⟩ := mem_filter.mp hp
      have hp_le : p ≤ P₀ := Nat.le_of_lt_succ (mem_range.mp hp_range)
      exact Nat.pow_le_pow_right hp_prime.pos (Nat.pow_le_pow_left hp_le k)
    refine hle_pow.trans ?_
    rw [prod_pow]
    have hprim : (∏ p ∈ S₀, p) = primorial P₀ := rfl
    rw [hprim]
    calc (primorial P₀) ^ (P₀ ^ k)
        ≤ (4 ^ P₀) ^ (P₀ ^ k) := Nat.pow_le_pow_left (primorial_le_four_pow P₀) _
      _ = 4 ^ (P₀ * P₀ ^ k) := (pow_mul 4 P₀ (P₀ ^ k)).symm
      _ = 4 ^ (P₀ ^ (k + 1)) := by rw [pow_succ']
      _ = (2 ^ 2) ^ (P₀ ^ (k + 1)) := rfl
      _ = 2 ^ (2 * P₀ ^ (k + 1)) := (pow_mul 2 2 _).symm
  have hcard_lt : Fintype.card (∀ p : S₀, Fin ((p : ℕ) ^ k) → ZMod (p : ℕ)) <
      Fintype.card (Fin (L + 1) → Fin 2) := by
    simp only [Fintype.card_fun, Fintype.card_fin]
    exact lt_of_le_of_lt hcard_cod (Nat.pow_lt_pow_right (by omega) (by omega))
  obtain ⟨c₁, c₂, hne, hΦ⟩ := Fintype.exists_ne_map_eq_of_card_lt Φ hcard_lt
  obtain ⟨hQ_ne, hQ_deg, hQ_l1, hQ_eval⟩ := boxDiffPoly_props (A := 1) hne
  refine ⟨boxDiffPoly c₁ c₂, hQ_ne, hQ_deg, by simpa using hQ_l1, ?_⟩
  intro p hp x hx
  rw [hQ_eval]
  have hp_eq := congrFun (congrFun hΦ ⟨p, hp⟩) ⟨x, hx⟩
  dsimp [Φ] at hp_eq
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hp_eq, sub_self]

/-! ## Section 2: Monic `(X - 1)^r` Stripping & Hasse-Derivative Bad-Prime Bound in `ℤ[X]` -/

/-- Every nonzero integer polynomial `Q ∈ ℤ[X]` factors as `Q = (X - 1)^r * B` with `B ≠ 0`,
`B.eval 1 ≠ 0`, and `r + B.natDegree = Q.natDegree`. -/
theorem strip_X_sub_one_pow (Q : ℤ[X]) (hQ : Q ≠ 0) :
    ∃ (r : ℕ) (B : ℤ[X]),
      Q = (X - 1 : ℤ[X]) ^ r * B ∧ B ≠ 0 ∧ B.eval 1 ≠ 0 ∧ r + B.natDegree = Q.natDegree := by
  suffices h : ∀ (d : ℕ) (P : ℤ[X]), P ≠ 0 → P.natDegree = d →
      ∃ (r : ℕ) (B : ℤ[X]),
        P = (X - 1 : ℤ[X]) ^ r * B ∧ B ≠ 0 ∧ B.eval 1 ≠ 0 ∧ r + B.natDegree = P.natDegree from
    h Q.natDegree Q hQ rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro P hP hdeg
    by_cases h1 : P.eval 1 = 0
    · have hdvd : (X - C (1 : ℤ)) ∣ P := Polynomial.dvd_iff_isRoot.mpr h1
      obtain ⟨P₁, hP₁⟩ := hdvd
      have hsub1 : (X - C (1 : ℤ)) = (X - 1 : ℤ[X]) := by simp
      rw [hsub1] at hP₁
      have hP₁_ne : P₁ ≠ 0 := right_ne_zero_of_mul (hP₁ ▸ hP)
      have hmon : (X - 1 : ℤ[X]).Monic := by
        rw [← hsub1]
        exact Polynomial.monic_X_sub_C (1 : ℤ)
      have hd_sub : (X - 1 : ℤ[X]).natDegree = 1 := by
        rw [← hsub1]
        exact Polynomial.natDegree_X_sub_C (1 : ℤ)
      have hd_mul : P.natDegree = 1 + P₁.natDegree := by
        rw [hP₁, Polynomial.natDegree_mul hmon.ne_zero hP₁_ne, hd_sub]
      obtain ⟨r₁, B, hB_eq, hB_ne, hB1, hrB⟩ :=
        ih P₁.natDegree (by omega) P₁ hP₁_ne rfl
      refine ⟨r₁ + 1, B, ?_, hB_ne, hB1, by omega⟩
      rw [hP₁, hB_eq, pow_succ', mul_assoc]
    · exact ⟨0, P, by simp, hP, h1, by simp⟩

/-- Hasse-derivative evaluation identity at `X = 1`: if `Q = (X - 1)^r * B`, then
`(Polynomial.hasseDeriv r Q).eval 1 = B.eval 1`. -/
theorem hasseDeriv_eval_one_eq_stripped {Q B : ℤ[X]} {r : ℕ}
    (hQ : Q = (X - 1 : ℤ[X]) ^ r * B) :
    (Polynomial.hasseDeriv r Q).eval 1 = B.eval 1 := by
  rw [← Polynomial.taylor_coeff (1 : ℤ) Q r, hQ, Polynomial.taylor_apply,
    Polynomial.mul_comp, Polynomial.pow_comp]
  have hcomp : (X - 1 : ℤ[X]).comp (X + C (1 : ℤ)) = X := by
    simp [Polynomial.sub_comp]
  rw [hcomp]
  have h0r : (X ^ r * B.comp (X + C (1 : ℤ))).coeff r =
      (X ^ r * B.comp (X + C (1 : ℤ))).coeff (0 + r) := by rw [zero_add]
  rw [h0r, Polynomial.coeff_X_pow_mul]
  change (Polynomial.taylor (1 : ℤ) B).coeff 0 = B.eval 1
  exact Polynomial.taylor_coeff_zero (1 : ℤ) B

lemma poly_eval_finset_sum {R ι : Type*} [CommSemiring R] (s : Finset ι) (g : ι → R[X]) (x : R) :
    (∑ i ∈ s, g i).eval x = ∑ i ∈ s, (g i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, Polynomial.eval_add, ih]

lemma poly_eval_finset_prod {R ι : Type*} [CommSemiring R] (s : Finset ι) (g : ι → R[X]) (x : R) :
    (∏ i ∈ s, g i).eval x = ∏ i ∈ s, (g i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [prod_insert ha, prod_insert ha, Polynomial.eval_mul, ih]

lemma choose_le_two_pow (j r : ℕ) : j.choose r ≤ 2 ^ j := by
  by_cases hr : r ≤ j
  · rw [← Nat.sum_range_choose j]
    exact single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le hr))
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    exact Nat.zero_le _

/-- **Elementary Bad-Prime Bound via Hasse Derivative:**
If `Q = (X - 1)^r * B ∈ ℤ[X]` with `B.eval 1 ≠ 0`, then
`0 < |B.eval 1| ∧ |B.eval 1| ≤ 2 ^ Q.natDegree * (∑ j ∈ Q.support, |Q.coeff j|)`. -/
theorem stripped_eval_one_abs_le {Q B : ℤ[X]} {r : ℕ}
    (hQ : Q = (X - 1 : ℤ[X]) ^ r * B) (hB1 : B.eval 1 ≠ 0) :
    0 < |B.eval 1| ∧ |B.eval 1| ≤ (2 : ℤ) ^ Q.natDegree * (∑ j ∈ Q.support, |Q.coeff j|) := by
  refine ⟨abs_pos.mpr hB1, ?_⟩
  rw [← hasseDeriv_eval_one_eq_stripped hQ, Polynomial.hasseDeriv_apply, Polynomial.sum_def,
    poly_eval_finset_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun j hj ↦ ?_
  rw [Polynomial.eval_monomial, one_pow, mul_one, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (j.choose r))]
  have hj_deg : j ≤ Q.natDegree := Polynomial.le_natDegree_of_mem_supp j hj
  have hch : ((j.choose r : ℕ) : ℤ) ≤ (2 : ℤ) ^ Q.natDegree := by
    exact_mod_cast (choose_le_two_pow j r).trans (Nat.pow_le_pow_right (by omega) hj_deg)
  exact mul_le_mul_of_nonneg_right hch (abs_nonneg _)

/-! ## Section 3: Elementary Primorial Lower Bound `2^(P / 6) < primorial P` & Bad-Prime Split -/

lemma two_thirds_lt_log_two : (2 / 3 : ℝ) < Real.log 2 := by
  have hstep : (15 / 16 : ℝ) < Real.exp (-1 / 16) := by
    have h := Real.add_one_lt_exp (x := (-1 / 16 : ℝ)) (by norm_num)
    linarith
  have hpow : ((15 / 16 : ℝ) ^ 32) < (Real.exp (-1 / 16)) ^ 32 :=
    pow_lt_pow_left₀ hstep (by norm_num) (by norm_num)
  have hexp_neg : (Real.exp (-1 / 16)) ^ 32 = Real.exp (-2) := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [hexp_neg] at hpow
  have hmul : Real.exp 2 * Real.exp (-2) = 1 := by
    rw [← Real.exp_add]
    norm_num
  have hnum : (1 : ℝ) < 8 * (15 / 16 : ℝ) ^ 32 := by norm_num
  have hexp2_lt8 : Real.exp 2 < 8 := by
    have he2_pos : 0 < Real.exp 2 := Real.exp_pos 2
    nlinarith
  have hlog8 : (2 : ℝ) < Real.log 8 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp2_lt8
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    norm_num
  linarith

lemma log_twelve_lt_three : Real.log 12 < 3 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have hstep : (5 / 4 : ℝ) < Real.exp (1 / 4) := by
    have h := Real.add_one_lt_exp (x := (1 / 4 : ℝ)) (by norm_num)
    linarith
  have hpow : ((5 / 4 : ℝ) ^ 12) < (Real.exp (1 / 4)) ^ 12 :=
    pow_lt_pow_left₀ hstep (by norm_num) (by norm_num)
  have hexp : (Real.exp (1 / 4)) ^ 12 = Real.exp 3 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [hexp] at hpow
  exact lt_trans (by norm_num : (12 : ℝ) < (5 / 4) ^ 12) hpow

lemma theta_ge_div_six {P : ℕ} (hP : 5184 ≤ P) : (P : ℝ) / 6 ≤ Chebyshev.theta P := by
  have hP_real : (5184 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
  have hP_pos : (0 : ℝ) < (P : ℝ) := by linarith
  let t : ℝ := Real.sqrt P
  have ht72 : (72 : ℝ) ≤ t := by
    have h72 : (72 : ℝ) = Real.sqrt 5184 := by
      rw [show (5184 : ℝ) = 72 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h72]
    exact Real.sqrt_le_sqrt hP_real
  have ht_pos : 0 < t := by linarith
  have ht_sq : t * t = (P : ℝ) := Real.mul_self_sqrt hP_pos.le
  have hlog_t : Real.log t < t / 12 + 2 := by
    have hsub := Real.log_le_sub_one_of_pos (div_pos ht_pos (by norm_num : (0 : ℝ) < 12))
    rw [Real.log_div ht_pos.ne' (by norm_num)] at hsub
    linarith [log_twelve_lt_three]
  have hlog_P : Real.log (P : ℝ) = 2 * Real.log t := by
    dsimp [t]
    rw [Real.log_sqrt hP_pos.le]
    ring
  have hterm_sqrt : 2 * Real.sqrt P * Real.log P < (P : ℝ) / 3 + 8 * t := by
    change 2 * t * Real.log P < (P : ℝ) / 3 + 8 * t
    rw [hlog_P]
    have hmul : 4 * t * Real.log t < 4 * t * (t / 12 + 2) :=
      mul_lt_mul_of_pos_left hlog_t (by positivity)
    nlinarith [hmul, ht_sq]
  have hterm_P1 : Real.log ((P : ℝ) + 1) < 4 * t := by
    have hle : (P : ℝ) + 1 ≤ (2 * t) ^ 2 := by nlinarith [ht_sq]
    have h1 : Real.log ((P : ℝ) + 1) ≤ Real.log ((2 * t) ^ 2) :=
      Real.log_le_log (by positivity) hle
    rw [Real.log_pow] at h1
    push_cast at h1
    have h2 : Real.log (2 * t) ≤ 2 * t - 1 := Real.log_le_sub_one_of_pos (by positivity)
    linarith
  have hterm_main : (2 / 3 : ℝ) * (P : ℝ) < (P : ℝ) * Real.log 2 := by
    have := mul_lt_mul_of_pos_right two_thirds_lt_log_two hP_pos
    linarith
  have hge := Chebyshev.theta_ge P
  have hquad : (P : ℝ) / 6 ≤ (2 / 3 : ℝ) * (P : ℝ) - 4 * t - ((P : ℝ) / 3 + 8 * t) := by
    nlinarith [ht_sq, ht72]
  linarith

/-- **Elementary Exponential Primorial Lower Bound:**
For every integer `P ≥ 5184`, `2 ^ (P / 6) < primorial P`. -/
theorem two_pow_div_six_lt_primorial {P : ℕ} (hP : 5184 ≤ P) :
    2 ^ (P / 6) < primorial P := by
  have hm_pos : 1 ≤ P / 6 := by omega
  have h2_lt_e : (2 : ℝ) < Real.exp 1 := by
    have h := Real.add_one_lt_exp (x := (1 : ℝ)) (by norm_num)
    linarith
  have hpow_lt : ((2 ^ (P / 6) : ℕ) : ℝ) < Real.exp ((P / 6 : ℕ) : ℝ) := by
    push_cast
    calc (2 : ℝ) ^ (P / 6)
        < (Real.exp 1) ^ (P / 6) :=
          pow_lt_pow_left₀ h2_lt_e (by norm_num) (by omega)
      _ = Real.exp ((P / 6 : ℕ) : ℝ) := by
          rw [← Real.exp_nat_mul, mul_one]
  have hdiv_le : ((P / 6 : ℕ) : ℝ) ≤ (P : ℝ) / 6 := by
    have hnat : (P / 6) * 6 ≤ P := Nat.div_mul_le_self P 6
    have hreal : ((P / 6 : ℕ) : ℝ) * 6 ≤ (P : ℝ) := by exact_mod_cast hnat
    linarith
  have hexp_le : Real.exp ((P / 6 : ℕ) : ℝ) ≤ (primorial P : ℝ) := by
    calc Real.exp ((P / 6 : ℕ) : ℝ)
        ≤ Real.exp ((P : ℝ) / 6) := Real.exp_le_exp.mpr hdiv_le
      _ ≤ Real.exp (Chebyshev.theta P) := Real.exp_le_exp.mpr (theta_ge_div_six hP)
      _ = (primorial P : ℝ) := by
          rw [Chebyshev.theta_eq_log_primorial (P : ℝ), Nat.floor_natCast,
            Real.exp_log (by exact_mod_cast primorial_pos P)]
  exact_mod_cast lt_of_lt_of_le hpow_lt hexp_le

/-- Removing all primes dividing a nonzero integer `z` from `primorial P` reduces the prime product
by at most a factor of `|z|`. -/
lemma primorial_le_abs_mul_good_primes (P : ℕ) {z : ℤ} (hz : z ≠ 0) :
    (primorial P : ℤ) ≤
      |z| * ∏ p ∈ ((range (P + 1)).filter Nat.Prime).filter (fun p : ℕ ↦ ¬ (p : ℤ) ∣ z),
        (p : ℤ) := by
  classical
  let S_all : Finset ℕ := (range (P + 1)).filter Nat.Prime
  let S_good : Finset ℕ := S_all.filter (fun p : ℕ ↦ ¬ (p : ℤ) ∣ z)
  let S_bad : Finset ℕ := S_all.filter (fun p : ℕ ↦ (p : ℤ) ∣ z)
  have hprim : (primorial P : ℤ) = ∏ p ∈ S_all, (p : ℤ) := by
    unfold primorial
    exact Nat.cast_prod _ _
  have hsplit : (∏ p ∈ S_all, (p : ℤ)) = (∏ p ∈ S_bad, (p : ℤ)) * (∏ p ∈ S_good, (p : ℤ)) :=
    (Finset.prod_filter_mul_prod_filter_not S_all (fun p ↦ (p : ℤ) ∣ z) (fun p ↦ (p : ℤ))).symm
  have hdvd_bad : (∏ p ∈ S_bad, (p : ℤ)) ∣ |z| := by
    rw [dvd_abs]
    exact HankelRigidity.prod_primes_dvd_of_forall_dvd S_bad
      (fun p hp ↦ (mem_filter.mp (mem_filter.mp hp).1).2)
      (fun p hp ↦ (mem_filter.mp hp).2)
  have hbad_le : (∏ p ∈ S_bad, (p : ℤ)) ≤ |z| :=
    Int.le_of_dvd (abs_pos.mpr hz) hdvd_bad
  have hgood_nn : 0 ≤ ∏ p ∈ S_good, (p : ℤ) :=
    prod_nonneg fun p _ ↦ Nat.cast_nonneg p
  rw [hprim, hsplit]
  exact mul_le_mul_of_nonneg_right hbad_le hgood_nn

/-! ## Section 4: End-to-End Finite-Interval & Global Subexponential Polynomial Rigidity -/

lemma fwdDiff_abs_le_two_pow_mul {f : ℕ → ℤ} {r x H N : ℕ}
    (hx : x + r ≤ N) (hf : ∀ n ≤ N, |f n| ≤ (H : ℤ)) :
    |HankelRigidity.fwdDiff^[r] f x| ≤ (2 : ℤ) ^ r * (H : ℤ) := by
  rw [HankelRigidity.fwdDiff_iterate_eq_signed_sum f r x]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hterm : (∑ k ∈ range (r + 1), |(-1 : ℤ) ^ (r - k) * (r.choose k : ℤ) * f (x + k)|) ≤
      ∑ k ∈ range (r + 1), (r.choose k : ℤ) * (H : ℤ) := by
    refine sum_le_sum fun k hk ↦ ?_
    have hkr : k ≤ r := Nat.le_of_lt_succ (mem_range.mp hk)
    rw [abs_mul, abs_mul, abs_neg_one_pow, one_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hf (x + k) (by omega)) (Nat.cast_nonneg _)
  refine hterm.trans ?_
  rw [← sum_mul]
  have hsum_ch : (∑ k ∈ range (r + 1), (r.choose k : ℤ)) = (2 : ℤ) ^ r := by
    exact_mod_cast Nat.sum_range_choose r
  rw [hsum_ch]

lemma propagate_mod_period_shiftEval {f : ℕ → ℤ} {Q : ℤ[X]} {p k M L : ℕ}
    (hdeg : Q.natDegree ≤ L) (hp_pos : 0 < p ^ k)
    (hper : ∀ y, y + p ^ k ≤ M + L → (p : ℤ) ∣ (f (y + p ^ k) - f y))
    (hbase : ∀ x < p ^ k, (p : ℤ) ∣ HankelRigidity.shiftEval Q f x) :
    ∀ y ≤ M, (p : ℤ) ∣ HankelRigidity.shiftEval Q f y := by
  intro y
  induction y using Nat.strong_induction_on with
  | ind y ih =>
    intro hyM
    by_cases hlt : y < p ^ k
    · exact hbase y hlt
    · have hge : p ^ k ≤ y := by omega
      have hprev : (p : ℤ) ∣ HankelRigidity.shiftEval Q f (y - p ^ k) :=
        ih (y - p ^ k) (by omega) (by omega)
      have hdiff : (p : ℤ) ∣
          (HankelRigidity.shiftEval Q f y - HankelRigidity.shiftEval Q f (y - p ^ k)) := by
        unfold HankelRigidity.shiftEval Polynomial.sum
        rw [← sum_sub_distrib]
        refine Finset.dvd_sum fun j hj ↦ ?_
        rw [← mul_sub]
        have hj_le : j ≤ L := (Polynomial.le_natDegree_of_mem_supp j hj).trans hdeg
        have heq_idx : y + j = (y - p ^ k + j) + p ^ k := by omega
        rw [heq_idx]
        exact dvd_mul_of_dvd_right (hper (y - p ^ k + j) (by omega)) _
      have hsum := dvd_add hdiff hprev
      simpa using hsum

/-- **End-to-End Finite-Interval Polynomial Rigidity Theorem (`crt_rigidity` Bootstrap):**
Let `1 ≤ k`, `5184 ≤ P₀`, `L = 2 * P₀^(k + 1)`, `P₁ = 60 * P₀^(k + 1)`, and `P₁^k ≤ N'`. If `f`
has mod-`p` period `p^k` for primes `p ≤ P₁` on `{0, ..., N' + P₁^k + L}` and satisfies the
subexponential height bound `(L + 1) * H < 2^(P₀ / 6)`, then there exists `r ≤ L` such that
`fwdDiff^[r] f` and all `(r + 1) × (r + 1)` Hankel minors vanish on `{0, ..., N'}` and `f` agrees
on `{0, ..., N'}` with `newtonPoly f r`. -/
theorem finite_interval_polynomial_rigidity (f : ℕ → ℤ) {k P₀ N' H : ℕ}
    (hk : 1 ≤ k) (hP₀ : 5184 ≤ P₀)
    (_hN' : (60 * P₀ ^ (k + 1)) ^ k ≤ N')
    (hper : ∀ p ≤ 60 * P₀ ^ (k + 1), p.Prime →
      ∀ y, y + p ^ k ≤ N' + (60 * P₀ ^ (k + 1)) ^ k + 2 * P₀ ^ (k + 1) →
        (p : ℤ) ∣ (f (y + p ^ k) - f y))
    (hf : ∀ n ≤ N' + (60 * P₀ ^ (k + 1)) ^ k + 2 * P₀ ^ (k + 1), |f n| ≤ (H : ℤ))
    (hH : (2 * P₀ ^ (k + 1) + 1) * H < 2 ^ (P₀ / 6)) :
    ∃ r ≤ 2 * P₀ ^ (k + 1),
      (∀ x, x + r ≤ N' → HankelRigidity.fwdDiff^[r] f x = 0) ∧
      (∀ x₀, x₀ + 2 * r ≤ N' → (HankelRigidity.hankelMatrix f x₀ (r + 1)).det = 0) ∧
      (∀ x ≤ N', f x = HankelRigidity.newtonPoly f r x) := by
  let L : ℕ := 2 * P₀ ^ (k + 1)
  let P₁ : ℕ := 60 * P₀ ^ (k + 1)
  let M_eval : ℕ := N' + P₁ ^ k
  obtain ⟨Q, hQ_ne, hQ_deg, hQ_l1, hQ_mod⟩ :=
    pigeonhole_mod_primorial_recurrence f (k := k) (P₀ := P₀) (L := L) le_rfl
  have hP₀_le_P₁ : P₀ ≤ P₁ := by
    dsimp [P₁]
    have : P₀ ^ 1 ≤ P₀ ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  have hQ_zero : ∀ y ≤ M_eval, HankelRigidity.shiftEval Q f y = 0 := by
    intro y hy
    let S₀ : Finset ℕ := (range (P₀ + 1)).filter Nat.Prime
    have hdvd_all : ∀ p ∈ S₀, (p : ℤ) ∣ HankelRigidity.shiftEval Q f y := by
      intro p hp
      obtain ⟨hp_range, hp_prime⟩ := mem_filter.mp hp
      have hp_le : p ≤ P₀ := Nat.le_of_lt_succ (mem_range.mp hp_range)
      exact propagate_mod_period_shiftEval hQ_deg (pow_pos hp_prime.pos k)
        (fun z hz ↦ hper p (hp_le.trans hP₀_le_P₁) hp_prime z
          (by dsimp [M_eval, P₁, L] at hz; omega))
        (hQ_mod p hp) y hy
    have hprim_dvd : (primorial P₀ : ℤ) ∣ HankelRigidity.shiftEval Q f y := by
      have hcast : (primorial P₀ : ℤ) = ∏ p ∈ S₀, (p : ℤ) := Nat.cast_prod _ _
      rw [hcast]
      exact HankelRigidity.prod_primes_dvd_of_forall_dvd S₀
        (fun p hp ↦ (mem_filter.mp hp).2) hdvd_all
    have habs_lt : |HankelRigidity.shiftEval Q f y| < (primorial P₀ : ℤ) := by
      have hle_l1 : |HankelRigidity.shiftEval Q f y| ≤ ((L + 1 : ℤ) * (H : ℤ)) := by
        unfold HankelRigidity.shiftEval Polynomial.sum
        refine (abs_sum_le_sum_abs _ _).trans ?_
        have h1 : (∑ j ∈ Q.support, |Q.coeff j * f (y + j)|) ≤
            ∑ j ∈ Q.support, |Q.coeff j| * (H : ℤ) := by
          refine sum_le_sum fun j hj ↦ ?_
          rw [abs_mul]
          have hj_le : j ≤ L := (Polynomial.le_natDegree_of_mem_supp j hj).trans hQ_deg
          exact mul_le_mul_of_nonneg_left (hf (y + j) (by dsimp [M_eval, P₁, L] at hy hj_le; omega))
            (abs_nonneg _)
        refine h1.trans ?_
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right hQ_l1 (Nat.cast_nonneg H)
      have hlt_pow : ((L + 1 : ℤ) * (H : ℤ)) < ((2 ^ (P₀ / 6) : ℕ) : ℤ) := by
        dsimp [L]
        exact_mod_cast hH
      have hpow_prim : ((2 ^ (P₀ / 6) : ℕ) : ℤ) < (primorial P₀ : ℤ) :=
        by exact_mod_cast two_pow_div_six_lt_primorial hP₀
      exact lt_of_le_of_lt hle_l1 (lt_trans hlt_pow hpow_prim)
    exact Int.eq_zero_of_abs_lt_dvd hprim_dvd habs_lt
  obtain ⟨r, B, hQB, _, hB1, hrB⟩ := strip_X_sub_one_pow Q hQ_ne
  have hr_le : r ≤ L := by omega
  let N_outer : ℕ := M_eval + Q.natDegree
  let S₁_all : Finset ℕ := (range (P₁ + 1)).filter Nat.Prime
  let S₁ : Finset ℕ := S₁_all.filter (fun p ↦ ¬ (p : ℤ) ∣ B.eval 1)
  have hP₁_5184 : 5184 ≤ P₁ := le_trans hP₀ hP₀_le_P₁
  have harch : ∀ x, x + r ≤ N' → |HankelRigidity.fwdDiff^[r] f x| < ∏ p ∈ S₁, (p : ℤ) := by
    intro x hx
    have hprim_le := primorial_le_abs_mul_good_primes P₁ hB1
    obtain ⟨hB1_pos, hB1_hi⟩ := stripped_eval_one_abs_le hQB hB1
    have hB1_bound : |B.eval 1| ≤ (2 : ℤ) ^ L * (L + 1 : ℤ) := by
      have hpow_le : (2 : ℤ) ^ Q.natDegree ≤ (2 : ℤ) ^ L :=
        by exact_mod_cast Nat.pow_le_pow_right (by omega) hQ_deg
      have hl1_nn : 0 ≤ ∑ j ∈ Q.support, |Q.coeff j| := sum_nonneg fun _ _ ↦ abs_nonneg _
      exact hB1_hi.trans (mul_le_mul hpow_le hQ_l1 hl1_nn (by positivity))
    have hdiff_bound : |HankelRigidity.fwdDiff^[r] f x| ≤ (2 : ℤ) ^ L * (H : ℤ) := by
      have h1 : |HankelRigidity.fwdDiff^[r] f x| ≤ (2 : ℤ) ^ r * (H : ℤ) :=
        fwdDiff_abs_le_two_pow_mul
          (N := N' + (60 * P₀ ^ (k + 1)) ^ k + 2 * P₀ ^ (k + 1)) (by omega) hf
      have hpow_le : (2 : ℤ) ^ r ≤ (2 : ℤ) ^ L :=
        by exact_mod_cast Nat.pow_le_pow_right (by omega) hr_le
      exact h1.trans (mul_le_mul_of_nonneg_right hpow_le (Nat.cast_nonneg H))
    have hprod_lt : |B.eval 1| * |HankelRigidity.fwdDiff^[r] f x| < (primorial P₁ : ℤ) := by
      have hmul_le : |B.eval 1| * |HankelRigidity.fwdDiff^[r] f x| ≤
          ((2 : ℤ) ^ L * (L + 1 : ℤ)) * ((2 : ℤ) ^ L * (H : ℤ)) :=
        mul_le_mul hB1_bound hdiff_bound (abs_nonneg _) (by positivity)
      have hrew : ((2 : ℤ) ^ L * (L + 1 : ℤ)) * ((2 : ℤ) ^ L * (H : ℤ)) =
          (2 : ℤ) ^ (2 * L) * ((L + 1 : ℤ) * (H : ℤ)) := by
        rw [show 2 * L = L + L by ring, pow_add]
        ring
      have hP₀_le_L : P₀ / 6 ≤ L := by
        have hpow : P₀ ≤ P₀ ^ (k + 1) := Nat.le_self_pow (by omega) P₀
        dsimp [L]
        omega
      have hLH_lt : (L + 1 : ℤ) * (H : ℤ) < (2 : ℤ) ^ L := by
        have h1 : (L + 1 : ℤ) * (H : ℤ) < ((2 ^ (P₀ / 6) : ℕ) : ℤ) := by
          dsimp [L]
          exact_mod_cast hH
        have h2 : ((2 ^ (P₀ / 6) : ℕ) : ℤ) ≤ (2 : ℤ) ^ L :=
          by exact_mod_cast Nat.pow_le_pow_right (by omega) hP₀_le_L
        exact lt_of_lt_of_le h1 h2
      have h3L_le : 3 * L ≤ P₁ / 6 := by
        have h30 : P₁ = 30 * L := by dsimp [P₁, L]; ring
        omega
      have h2_3L : (2 : ℤ) ^ (2 * L) * (2 : ℤ) ^ L ≤ ((2 ^ (P₁ / 6) : ℕ) : ℤ) := by
        rw [← pow_add, show 2 * L + L = 3 * L by ring]
        exact_mod_cast Nat.pow_le_pow_right (by omega) h3L_le
      have hprim1 : ((2 ^ (P₁ / 6) : ℕ) : ℤ) < (primorial P₁ : ℤ) :=
        by exact_mod_cast two_pow_div_six_lt_primorial hP₁_5184
      have hstep :
          |B.eval 1| * |HankelRigidity.fwdDiff^[r] f x| < (2 : ℤ) ^ (2 * L) * (2 : ℤ) ^ L := by
        rw [hrew] at hmul_le
        exact lt_of_le_of_lt hmul_le (mul_lt_mul_of_pos_left hLH_lt (by positivity))
      exact lt_trans hstep (lt_of_le_of_lt h2_3L hprim1)
    by_contra hnot_lt
    push Not at hnot_lt
    have hcontra :
        |B.eval 1| * (∏ p ∈ S₁, (p : ℤ)) ≤ |B.eval 1| * |HankelRigidity.fwdDiff^[r] f x| :=
      mul_le_mul_of_nonneg_left hnot_lt hB1_pos.le
    linarith
  have hcrt := HankelRigidity.crt_rigidity (f := f) (B := B) (r := r) (N := N_outer) (N' := N')
    S₁ (fun _ ↦ k)
    (fun y hy ↦ by rw [← hQB]; exact hQ_zero y (by dsimp [N_outer] at hy; omega))
    (fun p hp ↦ ⟨(mem_filter.mp (mem_filter.mp hp).1).2, (mem_filter.mp hp).2⟩)
    (fun p hp y hy ↦ by
      obtain ⟨hp_all, _⟩ := mem_filter.mp hp
      obtain ⟨hp_range, hp_prime⟩ := mem_filter.mp hp_all
      have hp_le : p ≤ P₁ := Nat.le_of_lt_succ (mem_range.mp hp_range)
      exact hper p hp_le hp_prime y (by dsimp [N_outer, M_eval, P₁, L] at hy ⊢; omega))
    (fun p hp ↦ by
      obtain ⟨hp_all, _⟩ := mem_filter.mp hp
      have hp_le : p ≤ P₁ := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hp_all).1)
      have hpk_le : p ^ k ≤ P₁ ^ k := Nat.pow_le_pow_left hp_le k
      dsimp [N_outer, M_eval, P₁, L] at hpk_le ⊢
      omega)
    harch
  exact ⟨r, hr_le, hcrt⟩

/-- **Full-Window Periodic Finite Rigidity (`period_collapse_full_window` Bootstrap):**
Using `HankelRigidity.period_collapse_full_window`, the extra `+ P₁^k` grid buffer is eliminated:
mod-`p` period `p^k` and height `H` on `{0, ..., N' + L}` alone force `f x = newtonPoly f r x` on
the entire `{0, ..., N'}` whenever `P₁^k ≤ N' + 1`. -/
theorem finite_window_full_period_rigidity (f : ℕ → ℤ) {k P₀ N' H : ℕ}
    (hk : 1 ≤ k) (hP₀ : 5184 ≤ P₀)
    (hN' : (60 * P₀ ^ (k + 1)) ^ k ≤ N' + 1)
    (hper : ∀ p ≤ 60 * P₀ ^ (k + 1), p.Prime →
      ∀ y, y + p ^ k ≤ N' + 2 * P₀ ^ (k + 1) → (p : ℤ) ∣ (f (y + p ^ k) - f y))
    (hf : ∀ n ≤ N' + 2 * P₀ ^ (k + 1), |f n| ≤ (H : ℤ))
    (hH : (2 * P₀ ^ (k + 1) + 1) * H < 2 ^ (P₀ / 6)) :
    ∃ r ≤ 2 * P₀ ^ (k + 1), ∀ x ≤ N', f x = HankelRigidity.newtonPoly f r x := by
  let L : ℕ := 2 * P₀ ^ (k + 1)
  let P₁ : ℕ := 60 * P₀ ^ (k + 1)
  obtain ⟨Q, hQ_ne, hQ_deg, hQ_l1, hQ_mod⟩ :=
    pigeonhole_mod_primorial_recurrence f (k := k) (P₀ := P₀) (L := L) le_rfl
  have hP₀_le_P₁ : P₀ ≤ P₁ := by
    dsimp [P₁]
    have : P₀ ^ 1 ≤ P₀ ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  have hQ_zero : ∀ y ≤ N', HankelRigidity.shiftEval Q f y = 0 := by
    intro y hy
    let S₀ : Finset ℕ := (range (P₀ + 1)).filter Nat.Prime
    have hdvd_all : ∀ p ∈ S₀, (p : ℤ) ∣ HankelRigidity.shiftEval Q f y := by
      intro p hp
      obtain ⟨hp_range, hp_prime⟩ := mem_filter.mp hp
      have hp_le : p ≤ P₀ := Nat.le_of_lt_succ (mem_range.mp hp_range)
      exact propagate_mod_period_shiftEval hQ_deg (pow_pos hp_prime.pos k)
        (fun z hz ↦ hper p (hp_le.trans hP₀_le_P₁) hp_prime z hz) (hQ_mod p hp) y hy
    have hprim_dvd : (primorial P₀ : ℤ) ∣ HankelRigidity.shiftEval Q f y := by
      have hcast : (primorial P₀ : ℤ) = ∏ p ∈ S₀, (p : ℤ) := Nat.cast_prod _ _
      rw [hcast]
      exact HankelRigidity.prod_primes_dvd_of_forall_dvd S₀
        (fun p hp ↦ (mem_filter.mp hp).2) hdvd_all
    have habs_lt : |HankelRigidity.shiftEval Q f y| < (primorial P₀ : ℤ) := by
      have hle_l1 : |HankelRigidity.shiftEval Q f y| ≤ ((L + 1 : ℤ) * (H : ℤ)) := by
        unfold HankelRigidity.shiftEval Polynomial.sum
        refine (abs_sum_le_sum_abs _ _).trans ?_
        have h1 : (∑ j ∈ Q.support, |Q.coeff j * f (y + j)|) ≤
            ∑ j ∈ Q.support, |Q.coeff j| * (H : ℤ) := by
          refine sum_le_sum fun j hj ↦ ?_
          rw [abs_mul]
          have hj_le : j ≤ L := (Polynomial.le_natDegree_of_mem_supp j hj).trans hQ_deg
          exact mul_le_mul_of_nonneg_left (hf (y + j) (by omega)) (abs_nonneg _)
        refine h1.trans ?_
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right hQ_l1 (Nat.cast_nonneg H)
      have hlt_pow : ((L + 1 : ℤ) * (H : ℤ)) < ((2 ^ (P₀ / 6) : ℕ) : ℤ) := by
        dsimp [L]
        exact_mod_cast hH
      exact lt_of_le_of_lt hle_l1 (lt_trans hlt_pow
        (by exact_mod_cast two_pow_div_six_lt_primorial hP₀))
    exact Int.eq_zero_of_abs_lt_dvd hprim_dvd habs_lt
  obtain ⟨r, B, hQB, _, hB1, hrB⟩ := strip_X_sub_one_pow Q hQ_ne
  have hr_le : r ≤ L := by omega
  let N_sub : ℕ := N' + Q.natDegree
  let S₁_all : Finset ℕ := (range (P₁ + 1)).filter Nat.Prime
  let S₁ : Finset ℕ := S₁_all.filter (fun p ↦ ¬ (p : ℤ) ∣ B.eval 1)
  have hzero_diff : ∀ x, x + r ≤ N' → HankelRigidity.fwdDiff^[r] f x = 0 := by
    intro x hx
    have hdvd_S₁ : ∀ p ∈ S₁, (p : ℤ) ∣ HankelRigidity.fwdDiff^[r] f x := by
      intro p hp
      obtain ⟨hp_all, hp_not_dvd⟩ := mem_filter.mp hp
      obtain ⟨hp_range, hp_prime⟩ := mem_filter.mp hp_all
      have : Fact p.Prime := ⟨hp_prime⟩
      have hp_le : p ≤ P₁ := Nat.le_of_lt_succ (mem_range.mp hp_range)
      have hpk_le : p ^ k ≤ P₁ ^ k := Nat.pow_le_pow_left hp_le k
      exact HankelRigidity.period_collapse_full_window (N := N_sub)
        (fun y hy ↦ by rw [← hQB]; exact hQ_zero y (by dsimp [N_sub] at hy; omega))
        (fun y hy ↦ hper p hp_le hp_prime y (by dsimp [N_sub, L] at hy ⊢; omega))
        hp_not_dvd (by dsimp [N_sub, P₁] at hpk_le ⊢; omega) x (by dsimp [N_sub]; omega)
    have hprod_dvd : (∏ p ∈ S₁, (p : ℤ)) ∣ HankelRigidity.fwdDiff^[r] f x :=
      HankelRigidity.prod_primes_dvd_of_forall_dvd S₁
        (fun p hp ↦ (mem_filter.mp (mem_filter.mp hp).1).2) hdvd_S₁
    have hprim_le := primorial_le_abs_mul_good_primes P₁ hB1
    obtain ⟨hB1_pos, hB1_hi⟩ := stripped_eval_one_abs_le hQB hB1
    have hB1_bound : |B.eval 1| ≤ (2 : ℤ) ^ L * (L + 1 : ℤ) := by
      have hpow_le : (2 : ℤ) ^ Q.natDegree ≤ (2 : ℤ) ^ L :=
        by exact_mod_cast Nat.pow_le_pow_right (by omega) hQ_deg
      have hl1_nn : 0 ≤ ∑ j ∈ Q.support, |Q.coeff j| := sum_nonneg fun _ _ ↦ abs_nonneg _
      exact hB1_hi.trans (mul_le_mul hpow_le hQ_l1 hl1_nn (by positivity))
    have hdiff_bound : |HankelRigidity.fwdDiff^[r] f x| ≤ (2 : ℤ) ^ L * (H : ℤ) := by
      have h1 : |HankelRigidity.fwdDiff^[r] f x| ≤ (2 : ℤ) ^ r * (H : ℤ) :=
        fwdDiff_abs_le_two_pow_mul (N := N' + 2 * P₀ ^ (k + 1)) (by omega) hf
      have hpow_le : (2 : ℤ) ^ r ≤ (2 : ℤ) ^ L :=
        by exact_mod_cast Nat.pow_le_pow_right (by omega) hr_le
      exact h1.trans (mul_le_mul_of_nonneg_right hpow_le (Nat.cast_nonneg H))
    have hprod_lt : |B.eval 1| * |HankelRigidity.fwdDiff^[r] f x| < (primorial P₁ : ℤ) := by
      have hmul_le : |B.eval 1| * |HankelRigidity.fwdDiff^[r] f x| ≤
          (2 : ℤ) ^ (2 * L) * ((L + 1 : ℤ) * (H : ℤ)) := by
        calc |B.eval 1| * |HankelRigidity.fwdDiff^[r] f x|
            ≤ ((2 : ℤ) ^ L * (L + 1 : ℤ)) * ((2 : ℤ) ^ L * (H : ℤ)) :=
              mul_le_mul hB1_bound hdiff_bound (abs_nonneg _) (by positivity)
          _ = (2 : ℤ) ^ (2 * L) * ((L + 1 : ℤ) * (H : ℤ)) := by
              rw [show 2 * L = L + L by ring, pow_add]; ring
      have hP₀_le_L : P₀ / 6 ≤ L := by
        have hpow : P₀ ≤ P₀ ^ (k + 1) := Nat.le_self_pow (by omega) P₀
        dsimp [L]; omega
      have hLH_lt : (L + 1 : ℤ) * (H : ℤ) < (2 : ℤ) ^ L := by
        have h1 : (L + 1 : ℤ) * (H : ℤ) < ((2 ^ (P₀ / 6) : ℕ) : ℤ) := by
          dsimp [L]
          exact_mod_cast hH
        have h2 : ((2 ^ (P₀ / 6) : ℕ) : ℤ) ≤ (2 : ℤ) ^ L :=
          by exact_mod_cast Nat.pow_le_pow_right (by omega) hP₀_le_L
        exact lt_of_lt_of_le h1 h2
      have h3L_le : 3 * L ≤ P₁ / 6 := by
        have h30 : P₁ = 30 * L := by dsimp [P₁, L]; ring
        omega
      have h2_3L : (2 : ℤ) ^ (2 * L) * (2 : ℤ) ^ L ≤ ((2 ^ (P₁ / 6) : ℕ) : ℤ) := by
        rw [← pow_add, show 2 * L + L = 3 * L by ring]
        exact_mod_cast Nat.pow_le_pow_right (by omega) h3L_le
      have hprim1 : ((2 ^ (P₁ / 6) : ℕ) : ℤ) < (primorial P₁ : ℤ) :=
        by exact_mod_cast two_pow_div_six_lt_primorial (le_trans hP₀ hP₀_le_P₁)
      exact lt_trans (lt_of_le_of_lt hmul_le (mul_lt_mul_of_pos_left hLH_lt (by positivity)))
        (lt_of_le_of_lt h2_3L hprim1)
    have harch : |HankelRigidity.fwdDiff^[r] f x| < ∏ p ∈ S₁, (p : ℤ) := by
      by_contra hnot_lt
      push Not at hnot_lt
      have hcontra := mul_le_mul_of_nonneg_left hnot_lt hB1_pos.le
      linarith
    exact Int.eq_zero_of_abs_lt_dvd hprod_dvd harch
  exact ⟨r, hr_le, (HankelRigidity.finite_poly_iff f r N').mp hzero_diff⟩

/-- Rational Newton interpolation polynomial `∑_{j=0}^{r-1} ((Δ^j f)(0) / j!) ∏_{i < j} (X - i)`
in `ℚ[X]` realizing `HankelRigidity.newtonPoly f r`. -/
noncomputable def newtonRatPoly (f : ℕ → ℤ) (r : ℕ) : ℚ[X] :=
  ∑ j ∈ range r,
    Polynomial.C (((HankelRigidity.fwdDiff^[j] f 0 : ℤ) : ℚ) / (j.factorial : ℚ)) *
      ∏ i ∈ range j, (X - Polynomial.C (i : ℚ))

lemma descFactorial_cast_rat (x j : ℕ) :
    (x.descFactorial j : ℚ) = ∏ i ∈ range j, ((x : ℚ) - (i : ℚ)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.descFactorial_succ, prod_range_succ, Nat.cast_mul, ih, mul_comm]
    by_cases hjx : j ≤ x
    · rw [Nat.cast_sub hjx]
    · have hsub0 : x - j = 0 := Nat.sub_eq_zero_of_le (by omega)
      rw [hsub0, Nat.cast_zero, mul_zero]
      symm
      refine mul_eq_zero_of_left ?_ _
      exact prod_eq_zero (mem_range.mpr (by omega)) (sub_self _)

lemma newtonRatPoly_eval (f : ℕ → ℤ) (r x : ℕ) :
    ((HankelRigidity.newtonPoly f r x : ℤ) : ℚ) = (newtonRatPoly f r).eval (x : ℚ) := by
  unfold HankelRigidity.newtonPoly newtonRatPoly
  push_cast
  rw [poly_eval_finset_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, poly_eval_finset_prod]
  have hprod : (∏ i ∈ range j, (X - C (i : ℚ)).eval (x : ℚ)) = (x.descFactorial j : ℚ) := by
    rw [descFactorial_cast_rat]
    refine prod_congr rfl fun i _ ↦ ?_
    simp
  rw [hprod, Nat.descFactorial_eq_factorial_mul_choose]
  have hfac_ne : (j.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  push_cast
  field_simp [hfac_ne]

lemma newtonPoly_lock_of_overlap {f : ℕ → ℤ} {r₁ r₂ N : ℕ}
    (hr₁ : r₁ ≤ N) (hr₂ : r₂ ≤ N)
    (h₁ : ∀ x ≤ N, f x = HankelRigidity.newtonPoly f r₁ x)
    (h₂ : ∀ x ≤ N, f x = HankelRigidity.newtonPoly f r₂ x) :
    ∀ z : ℕ, HankelRigidity.newtonPoly f r₁ z = HankelRigidity.newtonPoly f r₂ z := by
  have haux : ∀ {a b : ℕ}, a ≤ b → b ≤ N →
      (∀ x ≤ N, f x = HankelRigidity.newtonPoly f a x) →
      ∀ z : ℕ, HankelRigidity.newtonPoly f a z = HankelRigidity.newtonPoly f b z := by
    intro a b hab hbN ha z
    unfold HankelRigidity.newtonPoly
    have hzero : ∀ y, y + a ≤ N → HankelRigidity.fwdDiff^[a] f y = 0 :=
      (HankelRigidity.finite_poly_iff f a N).mpr ha
    have hwin : ∀ y ≤ N - a, HankelRigidity.fwdDiff^[a] f y = 0 :=
      fun y hy ↦ hzero y (by omega)
    refine sum_subset (range_mono hab) fun j hj_b hj_not_a ↦ ?_
    have hjb : j < b := mem_range.mp hj_b
    have haj : a ≤ j := by simp at hj_not_a; exact hj_not_a
    have hdecomp : j = (j - a) + a := by omega
    rw [hdecomp, Function.iterate_add_apply,
      HankelRigidity.fwdDiff_iterate_eq_zero_of_window _ hwin (j - a) 0 (by omega), zero_mul]
  rcases le_total r₁ r₂ with hle | hge
  · exact haux hle hr₂ h₁
  · exact fun z ↦ (haux hge hr₁ h₂ z).symm

lemma step_degree_le_prev_horizon {k P₀ : ℕ} (hk : 1 ≤ k) (hP₀ : 1 ≤ P₀) :
    2 * (P₀ + 1) ^ (k + 1) ≤ (60 * P₀ ^ (k + 1)) ^ k := by
  have hP_succ : P₀ + 1 ≤ 2 * P₀ := by omega
  have h1 : 2 * (P₀ + 1) ^ (k + 1) ≤ 2 * (2 * P₀) ^ (k + 1) :=
    Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hP_succ (k + 1))
  have h2 : 2 * (2 * P₀) ^ (k + 1) = (4 * 2 ^ k) * P₀ ^ (k + 1) := by
    rw [mul_pow, pow_succ']
    ring
  have h4_le_60 : 4 * 2 ^ k ≤ 60 ^ k := by
    have haux : ∀ m : ℕ, 4 * 2 ^ (1 + m) ≤ 60 ^ (1 + m) := by
      intro m
      induction m with
      | zero => norm_num
      | succ m ih =>
        calc 4 * 2 ^ (1 + (m + 1))
            = 2 * (4 * 2 ^ (1 + m)) := by
              rw [show 1 + (m + 1) = (1 + m) + 1 by omega, pow_succ]; ring
          _ ≤ 60 * 60 ^ (1 + m) := Nat.mul_le_mul (by omega) ih
          _ = 60 ^ (1 + (m + 1)) := by
              rw [show 1 + (m + 1) = (1 + m) + 1 by omega, pow_succ]; ring
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact haux m
  have hP_pow : P₀ ^ (k + 1) ≤ (P₀ ^ (k + 1)) ^ k :=
    Nat.le_self_pow (by omega) _
  calc 2 * (P₀ + 1) ^ (k + 1)
      ≤ (4 * 2 ^ k) * P₀ ^ (k + 1) := by rw [← h2]; exact h1
    _ ≤ 60 ^ k * (P₀ ^ (k + 1)) ^ k := Nat.mul_le_mul h4_le_60 hP_pow
    _ = (60 * P₀ ^ (k + 1)) ^ k := (mul_pow 60 (P₀ ^ (k + 1)) k).symm

/-- **Global Subexponential Polynomial Rigidity Theorem:**
Let `k ≥ 1` and `f : ℕ → ℤ` satisfy `(p : ℤ) ∣ (f (n + p^k) - f n)` for all primes `p` and all
`n : ℕ`. If `log(1 + |f n|) = o(n^(1 / (k * (k + 1))))`, then `f` is globally the restriction to
`ℕ` of a rational polynomial `P ∈ ℚ[X]`. -/
theorem global_subexponential_polynomial_rigidity {k : ℕ} (hk : 1 ≤ k) (f : ℕ → ℤ)
    (hper : ∀ p : ℕ, p.Prime → ∀ n : ℕ, (p : ℤ) ∣ (f (n + p ^ k) - f n))
    (hgrowth : ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      Real.log (1 + |(f n : ℝ)|) ≤ ε * (n : ℝ) ^ (1 / ((k * (k + 1) : ℕ) : ℝ))) :
    ∃ P : ℚ[X], ∀ n : ℕ, (f n : ℚ) = P.eval (n : ℚ) := by
  have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let ε₀ : ℝ := Real.log 2 / (30 * 180)
  obtain ⟨N₀, hN₀⟩ := hgrowth ε₀ (by positivity)
  let B₀ : ℕ := ∑ j ∈ range (N₀ + 1), (f j).natAbs
  have hB₀_bound : ∀ n ≤ N₀, |f n| ≤ (B₀ : ℤ) := by
    intro n hn
    have hmem : n ∈ range (N₀ + 1) := mem_range.mpr (Nat.lt_succ_of_le hn)
    have hle : (f n).natAbs ≤ B₀ :=
      single_le_sum (f := fun j ↦ (f j).natAbs) (fun _ _ ↦ Nat.zero_le _) hmem
    have habs : |f n| = ((f n).natAbs : ℤ) := Int.abs_eq_natAbs (f n)
    rw [habs]
    exact_mod_cast hle
  let α : ℝ := Real.log 2 / (30 * ((k + 1 : ℕ) : ℝ))
  have hα_pos : 0 < α := by positivity
  let C_log : ℝ := max 0 (((k + 1 : ℕ) : ℝ) * (-Real.log α))
  let M_const : ℕ := ⌈C_log / Real.log 2⌉₊ + B₀ + 200
  let P_start : ℕ := max 5184 (60 * M_const)
  have hscale_valid : ∀ P₀ ≥ P_start,
      ∃ r ≤ 2 * P₀ ^ (k + 1),
        ∀ x ≤ (60 * P₀ ^ (k + 1)) ^ k, f x = HankelRigidity.newtonPoly f r x := by
    intro P₀ hP₀
    have hP₀_5184 : 5184 ≤ P₀ := le_trans (le_max_left _ _) hP₀
    have hP₀_M : 60 * M_const ≤ P₀ := le_trans (le_max_right _ _) hP₀
    let N' : ℕ := (60 * P₀ ^ (k + 1)) ^ k
    let L : ℕ := 2 * P₀ ^ (k + 1)
    let N_grid : ℕ := N' + L
    let H : ℕ := B₀ + 2 ^ (P₀ / 30 + 1)
    have hN_grid_le : N_grid ≤ (180 * P₀) ^ (k * (k + 1)) := by
      dsimp [N_grid, N', L]
      have hL_le_N' : 2 * P₀ ^ (k + 1) ≤ (60 * P₀ ^ (k + 1)) ^ k := by
        calc 2 * P₀ ^ (k + 1)
            ≤ 60 * P₀ ^ (k + 1) := by omega
          _ ≤ (60 * P₀ ^ (k + 1)) ^ k := Nat.le_self_pow (by omega) _
      have h180 : 60 * P₀ ^ (k + 1) ≤ (180 * P₀) ^ (k + 1) := by
        rw [mul_pow]
        refine Nat.mul_le_mul ?_ le_rfl
        calc 60 ≤ 180 ^ 1 := by norm_num
          _ ≤ 180 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      calc (60 * P₀ ^ (k + 1)) ^ k + 2 * P₀ ^ (k + 1)
          ≤ 2 * (60 * P₀ ^ (k + 1)) ^ k := by omega
        _ ≤ 3 ^ k * (60 * P₀ ^ (k + 1)) ^ k :=
            Nat.mul_le_mul_right _ (le_trans (by norm_num : 2 ≤ 3 ^ 1)
              (Nat.pow_le_pow_right (by omega) hk))
        _ = (180 * P₀ ^ (k + 1)) ^ k := by
            rw [← mul_pow, show 3 * (60 * P₀ ^ (k + 1)) = 180 * P₀ ^ (k + 1) by ring]
        _ ≤ ((180 * P₀) ^ (k + 1)) ^ k := by
            refine Nat.pow_le_pow_left ?_ k
            rw [mul_pow]
            refine Nat.mul_le_mul ?_ le_rfl
            exact le_trans (by norm_num : 180 ≤ 180 ^ 1)
              (Nat.pow_le_pow_right (by omega) (by omega))
        _ = (180 * P₀) ^ (k * (k + 1)) := by
            rw [← pow_mul, Nat.mul_comm (k + 1) k]
    have hf_H : ∀ n ≤ N_grid, |f n| ≤ (H : ℤ) := by
      intro n hn
      by_cases hn0 : n ≤ N₀
      · exact (hB₀_bound n hn0).trans (by dsimp [H]; exact_mod_cast Nat.le_add_right B₀ _)
      · have hn_ge : N₀ ≤ n := by omega
        have hlog_n := hN₀ n hn_ge
        have hexp_pos : (0 : ℝ) < ((k * (k + 1) : ℕ) : ℝ) := by
          have : 0 < k * (k + 1) := Nat.mul_pos (by omega) (by omega)
          exact_mod_cast this
        have hrpow_le : (n : ℝ) ^ (1 / ((k * (k + 1) : ℕ) : ℝ)) ≤ 180 * (P₀ : ℝ) := by
          have hn_le_real : (n : ℝ) ≤ ((180 * P₀ : ℝ)) ^ (k * (k + 1)) := by
            exact_mod_cast (hn.trans hN_grid_le)
          calc (n : ℝ) ^ (1 / ((k * (k + 1) : ℕ) : ℝ))
              ≤ (((180 * P₀ : ℝ)) ^ (k * (k + 1))) ^ (1 / ((k * (k + 1) : ℕ) : ℝ)) :=
                Real.rpow_le_rpow (Nat.cast_nonneg n) hn_le_real (by positivity)
            _ = (180 * (P₀ : ℝ)) ^ (((k * (k + 1) : ℕ) : ℝ) * (1 / ((k * (k + 1) : ℕ) : ℝ))) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            _ = 180 * (P₀ : ℝ) := by
                rw [mul_one_div_cancel hexp_pos.ne', Real.rpow_one]
        have hlog_hi : Real.log (1 + |(f n : ℝ)|) ≤ ((P₀ : ℝ) / 30) * Real.log 2 := by
          have h1 : ε₀ * (n : ℝ) ^ (1 / ((k * (k + 1) : ℕ) : ℝ)) ≤ ε₀ * (180 * (P₀ : ℝ)) :=
            mul_le_mul_of_nonneg_left hrpow_le (by positivity)
          have h2 : ε₀ * (180 * (P₀ : ℝ)) = ((P₀ : ℝ) / 30) * Real.log 2 := by
            dsimp [ε₀]; ring
          linarith
        have hdiv_le_succ : (P₀ : ℝ) / 30 ≤ ((P₀ / 30 + 1 : ℕ) : ℝ) := by
          have hnat : P₀ < (P₀ / 30 + 1) * 30 := by omega
          have hreal : (P₀ : ℝ) < ((P₀ / 30 + 1 : ℕ) : ℝ) * 30 := by exact_mod_cast hnat
          linarith
        have habs_le : |(f n : ℝ)| ≤ ((2 ^ (P₀ / 30 + 1) : ℕ) : ℝ) := by
          have h1 : Real.log (1 + |(f n : ℝ)|) ≤ Real.log (((2 ^ (P₀ / 30 + 1) : ℕ) : ℝ)) := by
            push_cast
            rw [Real.log_pow]
            nlinarith [hl2_pos, hdiv_le_succ]
          have h2 := (Real.log_le_log_iff (by positivity) (by positivity)).mp h1
          linarith
        have hint : |f n| ≤ ((2 ^ (P₀ / 30 + 1) : ℕ) : ℤ) := by
          rw [← Int.cast_abs] at habs_le
          exact_mod_cast habs_le
        exact hint.trans (by dsimp [H]; exact_mod_cast Nat.le_add_left _ B₀)
    have hH_lt : (L + 1) * H < 2 ^ (P₀ / 6) := by
      have hP₀_pos : (0 : ℝ) < (P₀ : ℝ) := by positivity
      have hlogP : ((k + 1 : ℕ) : ℝ) * Real.log (P₀ : ℝ) ≤
          ((P₀ : ℝ) / 30) * Real.log 2 + C_log := by
        have hsub := Real.log_le_sub_one_of_pos (mul_pos hα_pos hP₀_pos)
        rw [Real.log_mul hα_pos.ne' hP₀_pos.ne'] at hsub
        have hmul : ((k + 1 : ℕ) : ℝ) * Real.log (P₀ : ℝ) ≤
            ((k + 1 : ℕ) : ℝ) * (α * (P₀ : ℝ) - Real.log α) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have hid : ((k + 1 : ℕ) : ℝ) * (α * (P₀ : ℝ)) = ((P₀ : ℝ) / 30) * Real.log 2 := by
          dsimp [α]
          have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [hk1_ne]
        have hC : ((k + 1 : ℕ) : ℝ) * (-Real.log α) ≤ C_log := le_max_right _ _
        linarith
      have hC_le : C_log ≤ (M_const : ℝ) * Real.log 2 := by
        have hceil : C_log / Real.log 2 ≤ (⌈C_log / Real.log 2⌉₊ : ℝ) := Nat.le_ceil _
        have hM_ge : (⌈C_log / Real.log 2⌉₊ : ℝ) ≤ (M_const : ℝ) := by
          dsimp [M_const]
          exact_mod_cast (by omega : ⌈C_log / Real.log 2⌉₊ ≤ ⌈C_log / Real.log 2⌉₊ + B₀ + 200)
        have := mul_le_mul_of_nonneg_right (hceil.trans hM_ge) hl2_pos.le
        rwa [div_mul_cancel₀ _ hl2_pos.ne'] at this
      have hM_le_P30 : M_const + 2 ≤ P₀ / 30 := by
        dsimp [M_const] at hP₀_M ⊢
        omega
      have hL1_le : L + 1 ≤ 2 ^ (2 * (P₀ / 30)) := by
        have hpow_real : ((P₀ ^ (k + 1) : ℕ) : ℝ) ≤ ((2 ^ (2 * (P₀ / 30) - 2) : ℕ) : ℝ) := by
          rw [← Real.log_le_log_iff (by positivity) (by positivity)]
          push_cast
          rw [Real.log_pow, Real.log_pow]
          have hexp_le : (P₀ : ℝ) / 30 + (M_const : ℝ) ≤ ((2 * (P₀ / 30) - 2 : ℕ) : ℝ) := by
            have hnat : P₀ < (P₀ / 30 + 1) * 30 := by omega
            have h1 : (P₀ : ℝ) / 30 < ((P₀ / 30 + 1 : ℕ) : ℝ) := by
              have : (P₀ : ℝ) < ((P₀ / 30 + 1 : ℕ) : ℝ) * 30 := by exact_mod_cast hnat
              linarith
            have h2 : (P₀ / 30 + 1) + M_const ≤ 2 * (P₀ / 30) - 2 := by
              dsimp [M_const] at hM_le_P30 ⊢
              omega
            have h2_real : ((P₀ / 30 + 1 : ℕ) : ℝ) + (M_const : ℝ) ≤
                ((2 * (P₀ / 30) - 2 : ℕ) : ℝ) := by exact_mod_cast h2
            linarith
          nlinarith [hlogP, hC_le, hexp_le, hl2_pos]
        have hpow_nat : P₀ ^ (k + 1) ≤ 2 ^ (2 * (P₀ / 30) - 2) := by exact_mod_cast hpow_real
        have hsplit_pow : 2 ^ (2 * (P₀ / 30)) = 2 ^ (2 * (P₀ / 30) - 2) * 4 := by
          have heq : 2 * (P₀ / 30) = (2 * (P₀ / 30) - 2) + 2 := by omega
          rw [heq, pow_add]
          rfl
        dsimp [L]
        rw [hsplit_pow]
        have : 1 ≤ 2 ^ (2 * (P₀ / 30) - 2) := Nat.one_le_pow _ 2 (by omega)
        nlinarith
      have hH_le : H ≤ 2 ^ (2 * (P₀ / 30)) := by
        dsimp [H]
        have hB_lt : B₀ < 2 ^ (B₀ + 1) := by
          calc B₀ < 2 ^ B₀ := Nat.lt_two_pow_self
            _ ≤ 2 ^ (B₀ + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have hB_pow : 2 ^ (B₀ + 1) ≤ 2 ^ (2 * (P₀ / 30) - 1) := by
          refine Nat.pow_le_pow_right (by omega) ?_
          dsimp [M_const] at hM_le_P30
          omega
        have h2_pow : 2 ^ (P₀ / 30 + 1) ≤ 2 ^ (2 * (P₀ / 30) - 1) := by
          refine Nat.pow_le_pow_right (by omega) ?_
          omega
        have hsplit_pow : 2 * (P₀ / 30) = (2 * (P₀ / 30) - 1) + 1 := by omega
        rw [hsplit_pow, pow_succ]
        omega
      calc (L + 1) * H
          ≤ 2 ^ (2 * (P₀ / 30)) * 2 ^ (2 * (P₀ / 30)) := Nat.mul_le_mul hL1_le hH_le
        _ = 2 ^ (4 * (P₀ / 30)) := by
            rw [← pow_add, show 2 * (P₀ / 30) + 2 * (P₀ / 30) = 4 * (P₀ / 30) by ring]
        _ < 2 ^ (P₀ / 6) := Nat.pow_lt_pow_right (by omega) (by omega)
    exact finite_window_full_period_rigidity f hk hP₀_5184 (by omega)
      (fun p _ hp y _ ↦ hper p hp y) hf_H hH_lt
  obtain ⟨r₀, hr₀_le, hbase⟩ := hscale_valid P_start le_rfl
  have hr₀_N : ∀ m : ℕ, r₀ ≤ (60 * ((P_start + m) ^ (k + 1))) ^ k := by
    intro m
    calc r₀ ≤ 2 * P_start ^ (k + 1) := hr₀_le
      _ ≤ 2 * (P_start + m) ^ (k + 1) :=
          Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega) _)
      _ ≤ 60 * (P_start + m) ^ (k + 1) := by omega
      _ ≤ (60 * (P_start + m) ^ (k + 1)) ^ k := Nat.le_self_pow (by omega) _
  have hind : ∀ m : ℕ, ∀ x ≤ (60 * ((P_start + m) ^ (k + 1))) ^ k,
      f x = HankelRigidity.newtonPoly f r₀ x := by
    intro m
    induction m with
    | zero => simpa using hbase
    | succ m ih =>
      let P_prev := P_start + m
      let P_next := P_start + (m + 1)
      obtain ⟨r', hr'_le, hnext⟩ := hscale_valid P_next (by dsimp [P_next]; omega)
      have hP_prev_1 : 1 ≤ P_prev := by
        have : 5184 ≤ P_start := le_max_left _ _
        dsimp [P_prev]; omega
      have hr'_prev : r' ≤ (60 * P_prev ^ (k + 1)) ^ k := by
        have hstep := step_degree_le_prev_horizon hk hP_prev_1
        have heq_next : P_next = P_prev + 1 := by dsimp [P_next, P_prev]; omega
        rw [heq_next] at hr'_le
        exact hr'_le.trans hstep
      have hmono_win : (60 * P_prev ^ (k + 1)) ^ k ≤ (60 * P_next ^ (k + 1)) ^ k :=
        Nat.pow_le_pow_left
          (Nat.mul_le_mul_left 60 (Nat.pow_le_pow_left (by dsimp [P_prev, P_next]; omega) _)) k
      have hlock := newtonPoly_lock_of_overlap (r₁ := r₀) (r₂ := r')
        (N := (60 * P_prev ^ (k + 1)) ^ k)
        (hr₀_N m) hr'_prev ih (fun x hx ↦ hnext x (hx.trans hmono_win))
      intro x hx
      rw [hnext x hx, ← hlock x]
  refine ⟨newtonRatPoly f r₀, ?_⟩
  intro n
  have hn_le : n ≤ (60 * ((P_start + n) ^ (k + 1))) ^ k := by
    calc n ≤ P_start + n := by omega
      _ ≤ (P_start + n) ^ 1 := by simp
      _ ≤ (P_start + n) ^ (k + 1) := Nat.pow_le_pow_right (by
          have : 5184 ≤ P_start := le_max_left _ _; omega) (by omega)
      _ ≤ 60 * (P_start + n) ^ (k + 1) := by omega
      _ ≤ (60 * (P_start + n) ^ (k + 1)) ^ k := Nat.le_self_pow (by omega) _
  rw [hind n n hn_le, newtonRatPoly_eval]

/-- **`k = 1` Global `o(√n)` Period-`p` Polynomial Rigidity Corollary:**
Any integer sequence `f : ℕ → ℤ` satisfying `(p : ℤ) ∣ (f (n + p) - f n)` for all primes `p` and
all `n : ℕ` with `log(1 + |f n|) = o(√n)` (`1 / (k + 1) = 1 / 2` at `k = 1`) is globally a
polynomial in `ℚ[X]`. -/
theorem global_period_p_polynomial_rigidity (f : ℕ → ℤ)
    (hper : ∀ p : ℕ, p.Prime → ∀ n : ℕ, (p : ℤ) ∣ (f (n + p) - f n))
    (hgrowth : ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      Real.log (1 + |(f n : ℝ)|) ≤ ε * Real.sqrt n) :
    ∃ P : ℚ[X], ∀ n : ℕ, (f n : ℚ) = P.eval (n : ℚ) := by
  refine global_subexponential_polynomial_rigidity (k := 1) le_rfl f
    (fun p hp n ↦ by simpa using hper p hp n) ?_
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := hgrowth ε hε
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hsqrt : Real.sqrt n = (n : ℝ) ^ (1 / ((1 * (1 + 1) : ℕ) : ℝ)) := by
    rw [Real.sqrt_eq_rpow]
    norm_num
  rw [← hsqrt]
  exact hN₀ n hn

end ArithmeticJets.FiniteRigidityBootstrap
