module

public import ArithmeticJets
public import ArithmeticJets.RationalAbc
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.GroupTheory.Index

/-!
# Iterated Buium–Frobenius Wronskian GCD Tower & Coordinatewise Frobenius Subring Index

This file unifies the iterated Buium–Frobenius Wronskian GCD tower (`Frobenius-gcd` Theorem 1.1)
with the coordinatewise Frobenius subring tower `A_m(0, a, c) ⊆ ℤ × ℤ × ℤ` and its exact additive
subgroup index (`Arithmetic-disks` §3) across every primitive positive integer triple `a + b = c`:

1. **Exact `p`-adic Multiplicity-Stripping Law for Iterated `(buiumDeriv p)^[r]`:**
   - Bridges `n.factorization p = padicValNat p n` (`factorization_eq_padicValNat`) and proves
     for every prime `p` (including `p = 2`) and `x ≠ y` with `(p : ℤ) ∣ (x - y)` that
     `(p : ℤ) ^ (padicValNat p (x - y).natAbs + 1) ∣ (x ^ p - y ^ p)`
     (`pow_padicValNat_succ_dvd_pow_sub_pow`).
   - Deduces the congruence
     `buiumDeriv p x - buiumDeriv p y ≡ (x - y) / (p : ℤ) [ZMOD (p : ℤ) ^ k]`
     (`buiumDeriv_sub_modEq_div`), exact single-step valuation drop (`padicValNat_buiumDeriv_sub`),
     and `r`-fold valuation drop
     `padicValNat p ((buiumDeriv p)^[r] x - (buiumDeriv p)^[r] y).natAbs =
       padicValNat p (x - y).natAbs - r`
     for all `0 ≤ r ≤ padicValNat p (x - y).natAbs` (`padicValNat_iter_buiumDeriv_sub`), together
     with coprime valuation preservation (`coprime_pow_dvd_iter_buiumDeriv_sub`) and exact local
     GCD `Int.gcd n (buiumDeriv p n) = n.natAbs / p` (`int_gcd_self_buiumDeriv`).

2. **Iterated Frobenius–Wronskian GCD Tower (`Frobenius-gcd` Theorem 1.1):**
   - Defines `stripMult m n = ∏ p ∈ n.primeFactors, p ^ (n.factorization p - m)` with
     `stripMult 0 n = n` (`n ≠ 0`) and `stripMult 1 n = n / naturalRadical n`.
   - Proves exact local Wronskian valuation
     `padicValNat p (wronskian ((buiumDeriv p)^[r]) a c).natAbs = (a * b * c).factorization p - r`
     and full coprime prime-power divisibility (`iter_buium_wronskian_local`), anchored by the
     quadratic `p = 2, r = 1` identity `2 * wronskian (buiumDeriv 2) a c = a * b * c`
     (`two_mul_wronskian_buiumDeriv_two`) eliminating all extraneous prime factors.
   - Deduces `iterated_frobenius_wronskian_gcd`, the level-`1` specialization
     `level_one_frobenius_wronskian_gcd`, and the setwise coprimality criterion
     `iterated_frobenius_wronskian_gcd_eq_one_iff`.

3. **Coordinatewise Frobenius Subring Tower `A_m(0, a, c) ⊆ ℤ × ℤ × ℤ` (`Arithmetic-disks` §3):**
   - Defines `coordBuium`, `frobeniusTowerSubring`, and `congruenceTripleSubring A B C`, proves the
     4-generator basis theorem (`congruenceTripleSubring_le_of_gens_mem`,
     `congruenceTripleSubring_eq_closure_gens`) and exact CRT additive index
     `(congruenceTripleSubring A B C).toAddSubgroup.index = A * B * C`
     (`congruenceTripleSubring_index`).
   - Proves by induction on `m` that
     `frobeniusTowerSubring (a : ℤ) (c : ℤ) m =
       congruenceTripleSubring (stripMult m a) (stripMult m b) (stripMult m c)`
     (`frobeniusTowerSubring_eq_congruenceTripleSubring`), has exact additive index
     `stripMult m (a * b * c)` (`frobeniusTowerSubring_index`), and equals the `m`-th iterated
     Frobenius–Wronskian GCD for every `1 ≤ m` (`iterated_frobenius_wronskian_gcd_eq_tower_index`).
-/

@[expose] public section

namespace ArithmeticJets.IteratedFrobeniusTower

open Finset

/-! ## Section 1: Exact `p`-adic Multiplicity-Stripping Law for Iterated `(buiumDeriv p)^[r]` -/

lemma prime_pow_factorization_self {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (p ^ e).factorization p = e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ]
    have h1 := congrFun (congrArg DFunLike.coe
      (Nat.factorization_mul (pow_ne_zero e hp.ne_zero) hp.ne_zero)) p
    dsimp at h1
    rw [h1, ih, hp.factorization_self]

/-- Bridge identifying `n.factorization p` with `padicValNat p n` for every prime `p`. -/
lemma factorization_eq_padicValNat {p : ℕ} (hp : p.Prime) (n : ℕ) :
    n.factorization p = padicValNat p n := by
  by_cases hn : n = 0
  · subst hn
    unfold padicValNat
    simp
  · have hnp : 1 < p ∧ n ≠ 0 := ⟨hp.one_lt, hn⟩
    have hspec := Nat.maxPowDvdDiv.go_spec hnp
    have hpad : padicValNat p n = (Nat.maxPowDvdDiv.go n p hnp).1 := by
      unfold padicValNat Nat.maxPowDvdDiv
      split_ifs
      rfl
    rw [hpad]
    let q := (Nat.maxPowDvdDiv.go n p hnp).2
    let e := (Nat.maxPowDvdDiv.go n p hnp).1
    have hmul : q * p ^ e = n := hspec.1
    have hnd : ¬ p ∣ q := hspec.2
    have hq_ne : q ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hmul
      exact hn hmul.symm
    have hfac := congrFun (congrArg DFunLike.coe
      (Nat.factorization_mul hq_ne (pow_ne_zero e hp.ne_zero))) p
    rw [hmul] at hfac
    dsimp at hfac
    rw [hfac, Nat.factorization_eq_zero_of_not_dvd hnd, zero_add,
      prime_pow_factorization_self hp e]

lemma int_pow_dvd_iff_natAbs {p e : ℕ} {z : ℤ} :
    (p : ℤ) ^ e ∣ z ↔ p ^ e ∣ z.natAbs := by
  rw [← Nat.cast_pow, Int.natCast_dvd]

lemma padicValNat_eq_of_dvd_not_dvd {p : ℕ} (hp : p.Prime) {z : ℤ} (hz : z ≠ 0) {k : ℕ}
    (hdvd : (p : ℤ) ^ k ∣ z) (hndvd : ¬ (p : ℤ) ^ (k + 1) ∣ z) :
    padicValNat p z.natAbs = k := by
  rw [← factorization_eq_padicValNat hp]
  have hz_abs : z.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hz
  have h1 : k ≤ z.natAbs.factorization p :=
    (hp.pow_dvd_iff_le_factorization hz_abs).mp (int_pow_dvd_iff_natAbs.mp hdvd)
  have h2 : ¬ (k + 1 ≤ z.natAbs.factorization p) := fun hle ↦
    hndvd (int_pow_dvd_iff_natAbs.mpr ((hp.pow_dvd_iff_le_factorization hz_abs).mpr hle))
  omega

lemma dvd_and_not_dvd_of_padicValNat_eq {p : ℕ} (hp : p.Prime) {z : ℤ} (hz : z ≠ 0) {k : ℕ}
    (hk : padicValNat p z.natAbs = k) :
    (p : ℤ) ^ k ∣ z ∧ ¬ (p : ℤ) ^ (k + 1) ∣ z := by
  have hz_abs : z.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hz
  have hfac : z.natAbs.factorization p = k := by
    rw [factorization_eq_padicValNat hp, hk]
  constructor
  · exact int_pow_dvd_iff_natAbs.mpr
      ((hp.pow_dvd_iff_le_factorization hz_abs).mpr (by omega))
  · intro hd
    have hle := (hp.pow_dvd_iff_le_factorization hz_abs).mp (int_pow_dvd_iff_natAbs.mp hd)
    omega

lemma buiumDeriv_zero {p : ℕ} (hp : p.Prime) : buiumDeriv p 0 = 0 := by
  simp [buiumDeriv, zero_pow hp.ne_zero]

/-- `(buiumDeriv p)^[r] 0 = 0` for every prime `p` and iteration depth `r : ℕ`. -/
theorem iter_buiumDeriv_zero {p : ℕ} (hp : p.Prime) (r : ℕ) :
    (buiumDeriv p)^[r] 0 = 0 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, buiumDeriv_zero hp]

/-- For every prime `p` (including `p = 2`) and `x ≠ y` with `(p : ℤ) ∣ (x - y)`,
`(p : ℤ) ^ (padicValNat p (x - y).natAbs + 1) ∣ (x ^ p - y ^ p)`. -/
theorem pow_padicValNat_succ_dvd_pow_sub_pow {p : ℕ} (hp : p.Prime) {x y : ℤ}
    (hxy : x ≠ y) (hdvd : (p : ℤ) ∣ (x - y)) :
    (p : ℤ) ^ (padicValNat p (x - y).natAbs + 1) ∣ (x ^ p - y ^ p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hsub_ne : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have habs_ne : (x - y).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hsub_ne
  have hk_ge1 : 1 ≤ padicValNat p (x - y).natAbs := by
    rw [← factorization_eq_padicValNat hp]
    have hp1 : p ^ 1 ∣ (x - y).natAbs := by
      rw [pow_one, ← Int.natCast_dvd]
      exact hdvd
    exact (hp.pow_dvd_iff_le_factorization habs_ne).mp hp1
  have hpk : (p : ℤ) ^ (padicValNat p (x - y).natAbs) ∣ (x - y) :=
    (dvd_and_not_dvd_of_padicValNat_eq hp hsub_ne rfl).1
  exact pow_succ_dvd_pow_sub_pow p hk_ge1 hpk

/-- Congruence law `buiumDeriv p x - buiumDeriv p y ≡ (x - y) / p [ZMOD p ^ v_p(x - y)]`
whenever `x ≠ y` and `(p : ℤ) ∣ (x - y)`. -/
theorem buiumDeriv_sub_modEq_div {p : ℕ} (hp : p.Prime) {x y : ℤ}
    (hxy : x ≠ y) (hdvd : (p : ℤ) ∣ (x - y)) :
    buiumDeriv p x - buiumDeriv p y ≡ (x - y) / (p : ℤ)
      [ZMOD (p : ℤ) ^ (padicValNat p (x - y).natAbs)] := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Int.modEq_iff_dvd]
  have hp_ne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  apply (mul_dvd_mul_iff_left hp_ne).mp
  have hrhs : (p : ℤ) * ((x - y) / (p : ℤ) - (buiumDeriv p x - buiumDeriv p y)) =
      x ^ p - y ^ p := by
    rw [mul_sub, Int.mul_ediv_cancel' hdvd, mul_sub, mul_buiumDeriv, mul_buiumDeriv]
    ring
  have hlhs : (p : ℤ) * (p : ℤ) ^ (padicValNat p (x - y).natAbs) =
      (p : ℤ) ^ (padicValNat p (x - y).natAbs + 1) := by
    rw [pow_succ']
  rw [hlhs, hrhs]
  exact pow_padicValNat_succ_dvd_pow_sub_pow hp hxy hdvd

/-- Exact single-step `p`-adic valuation drop: if `x ≠ y` and `(p : ℤ) ∣ (x - y)`, then
`buiumDeriv p x ≠ buiumDeriv p y` and
`padicValNat p (buiumDeriv p x - buiumDeriv p y).natAbs = padicValNat p (x - y).natAbs - 1`. -/
theorem padicValNat_buiumDeriv_sub {p : ℕ} (hp : p.Prime) {x y : ℤ}
    (hxy : x ≠ y) (hdvd : (p : ℤ) ∣ (x - y)) :
    buiumDeriv p x ≠ buiumDeriv p y ∧
      padicValNat p (buiumDeriv p x - buiumDeriv p y).natAbs =
        padicValNat p (x - y).natAbs - 1 := by
  have hsub_ne : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have habs_ne : (x - y).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hsub_ne
  let k := padicValNat p (x - y).natAbs
  have hk_ge1 : 1 ≤ k := by
    dsimp [k]
    rw [← factorization_eq_padicValNat hp]
    have hp1 : p ^ 1 ∣ (x - y).natAbs := by rw [pow_one, ← Int.natCast_dvd]; exact hdvd
    exact (hp.pow_dvd_iff_le_factorization habs_ne).mp hp1
  obtain ⟨hpk_dvd, hpk1_ndvd⟩ := dvd_and_not_dvd_of_padicValNat_eq hp hsub_ne (rfl : k = k)
  let q := (x - y) / (p : ℤ)
  have hmul_q : (p : ℤ) * q = x - y := Int.mul_ediv_cancel' hdvd
  have hp_ne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hq_dvd : (p : ℤ) ^ (k - 1) ∣ q := by
    apply (mul_dvd_mul_iff_left hp_ne).mp
    have hpow : (p : ℤ) * (p : ℤ) ^ (k - 1) = (p : ℤ) ^ k := by
      conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    rw [hpow, hmul_q]
    exact hpk_dvd
  have hq_ndvd : ¬ (p : ℤ) ^ k ∣ q := by
    intro hqd
    apply hpk1_ndvd
    rw [← hmul_q, pow_succ']
    exact mul_dvd_mul_left (p : ℤ) hqd
  have hdiff_pk : (p : ℤ) ^ k ∣ (q - (buiumDeriv p x - buiumDeriv p y)) :=
    Int.modEq_iff_dvd.mp (buiumDeriv_sub_modEq_div hp hxy hdvd)
  have hΔ_dvd : (p : ℤ) ^ (k - 1) ∣ (buiumDeriv p x - buiumDeriv p y) := by
    have hdiff_k1 : (p : ℤ) ^ (k - 1) ∣ (q - (buiumDeriv p x - buiumDeriv p y)) :=
      (pow_dvd_pow (p : ℤ) (Nat.sub_le k 1)).trans hdiff_pk
    have hrew : buiumDeriv p x - buiumDeriv p y =
        q - (q - (buiumDeriv p x - buiumDeriv p y)) := by ring
    rw [hrew]
    exact dvd_sub hq_dvd hdiff_k1
  have hΔ_ndvd : ¬ (p : ℤ) ^ ((k - 1) + 1) ∣ (buiumDeriv p x - buiumDeriv p y) := by
    rw [show (k - 1) + 1 = k by omega]
    intro hΔk
    apply hq_ndvd
    have hrew : q = (q - (buiumDeriv p x - buiumDeriv p y)) +
        (buiumDeriv p x - buiumDeriv p y) := by ring
    rw [hrew]
    exact dvd_add hdiff_pk hΔk
  have hΔ_ne : buiumDeriv p x - buiumDeriv p y ≠ 0 := by
    intro h0
    apply hΔ_ndvd
    rw [h0]
    exact dvd_zero _
  exact ⟨sub_ne_zero.mp hΔ_ne, padicValNat_eq_of_dvd_not_dvd hp hΔ_ne hΔ_dvd hΔ_ndvd⟩

/-- **Exact `r`-Fold `p`-adic Multiplicity-Stripping Law:**
For every prime `p`, `x ≠ y`, and `0 ≤ r ≤ padicValNat p (x - y).natAbs`,
`(buiumDeriv p)^[r] x ≠ (buiumDeriv p)^[r] y` and
`padicValNat p ((buiumDeriv p)^[r] x - (buiumDeriv p)^[r] y).natAbs =
  padicValNat p (x - y).natAbs - r`. -/
theorem padicValNat_iter_buiumDeriv_sub {p : ℕ} (hp : p.Prime) {x y : ℤ} (hxy : x ≠ y)
    {r : ℕ} (hr : r ≤ padicValNat p (x - y).natAbs) :
    (buiumDeriv p)^[r] x ≠ (buiumDeriv p)^[r] y ∧
      padicValNat p ((buiumDeriv p)^[r] x - (buiumDeriv p)^[r] y).natAbs =
        padicValNat p (x - y).natAbs - r := by
  induction r with
  | zero =>
    exact ⟨hxy, by simp⟩
  | succ r ih =>
    obtain ⟨hne_r, hval_r⟩ := ih (Nat.le_of_succ_le hr)
    have hge1 : 1 ≤ padicValNat p ((buiumDeriv p)^[r] x - (buiumDeriv p)^[r] y).natAbs := by
      omega
    have hdvd_r : (p : ℤ) ∣ ((buiumDeriv p)^[r] x - (buiumDeriv p)^[r] y) := by
      have hpk := (dvd_and_not_dvd_of_padicValNat_eq hp (sub_ne_zero.mpr hne_r) rfl).1
      simpa only [pow_one] using (pow_dvd_pow (p : ℤ) hge1).trans hpk
    obtain ⟨hne_succ, hval_succ⟩ := padicValNat_buiumDeriv_sub hp hne_r hdvd_r
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine ⟨hne_succ, ?_⟩
    rw [hval_succ, hval_r]
    omega

/-- Coprime congruence preservation across arbitrary iteration depth `r`:
for primes `q ≠ p`, `(q : ℤ) ^ e ∣ (x - y)` implies
`(q : ℤ) ^ e ∣ ((buiumDeriv p)^[r] x - (buiumDeriv p)^[r] y)`. -/
theorem coprime_pow_dvd_iter_buiumDeriv_sub {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : q ≠ p) (r e : ℕ) {x y : ℤ} (hxy : (q : ℤ) ^ e ∣ (x - y)) :
    (q : ℤ) ^ e ∣ ((buiumDeriv p)^[r] x - (buiumDeriv p)^[r] y) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  induction r with
  | zero => exact hxy
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact buiumDeriv_jet_ne hne.symm e ih

/-- When `(p : ℤ)` does not divide `n`, `n` divides `buiumDeriv p n` in `ℤ`. -/
lemma self_dvd_buiumDeriv_of_not_dvd {p : ℕ} (hp : p.Prime) {n : ℤ} (hnd : ¬ (p : ℤ) ∣ n) :
    n ∣ buiumDeriv p n := by
  have : Fact p.Prime := ⟨hp⟩
  have hpi : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hcop : IsCoprime n (p : ℤ) := (hpi.coprime_iff_not_dvd.mpr hnd).symm
  have hmul : n ∣ (p : ℤ) * buiumDeriv p n := by
    rw [mul_buiumDeriv]
    have hpow : n ^ p = n * n ^ (p - 1) := by
      conv_lhs => rw [show p = (p - 1) + 1 by exact (Nat.sub_add_cancel hp.pos).symm, pow_succ']
    rw [hpow]
    exact ⟨1 - n ^ (p - 1), by ring⟩
  exact hcop.dvd_of_dvd_mul_left hmul

/-- **Exact Local GCD Identity:**
For every prime `p` and nonzero `n : ℤ` with `(p : ℤ) ∣ n`,
`Int.gcd n (buiumDeriv p n) = n.natAbs / p`. -/
theorem int_gcd_self_buiumDeriv {p : ℕ} (hp : p.Prime) {n : ℤ}
    (hn : n ≠ 0) (hdvd : (p : ℤ) ∣ n) :
    Int.gcd n (buiumDeriv p n) = n.natAbs / p := by
  have hn_sub : n - 0 ≠ 0 := by simpa using hn
  have hdvd_sub : (p : ℤ) ∣ (n - 0) := by simpa using hdvd
  obtain ⟨hbn_ne0, hval_bn⟩ := padicValNat_buiumDeriv_sub hp hn hdvd_sub
  rw [buiumDeriv_zero hp] at hbn_ne0 hval_bn
  rw [sub_zero, sub_zero] at hval_bn
  have hn_abs_ne : n.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hn
  have hbn_abs_ne : (buiumDeriv p n).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hbn_ne0
  have hp_dvd_abs : p ∣ n.natAbs := Int.natCast_dvd.mp hdvd
  let d := n.natAbs / p
  have hd_mul : d * p = n.natAbs := Nat.div_mul_cancel hp_dvd_abs
  have hd_ne : d ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hd_mul
    exact hn_abs_ne hd_mul.symm
  have hd_fac_p : d.factorization p = n.natAbs.factorization p - 1 := by
    have h1 := congrFun (congrArg DFunLike.coe (Nat.factorization_mul hd_ne hp.ne_zero)) p
    rw [hd_mul] at h1
    dsimp at h1
    rw [hp.factorization_self] at h1
    omega
  have hd_fac_ne : ∀ {q : ℕ}, q.Prime → q ≠ p → d.factorization q = n.natAbs.factorization q := by
    intro q hq hqp
    have h1 := congrFun (congrArg DFunLike.coe (Nat.factorization_mul hd_ne hp.ne_zero)) q
    rw [hd_mul] at h1
    dsimp at h1
    have hnd : ¬ q ∣ p := fun h ↦ by
      rcases hp.eq_one_or_self_of_dvd q h with h1' | h2'
      · exact hq.ne_one h1'
      · exact hqp h2'
    rw [Nat.factorization_eq_zero_of_not_dvd hnd, add_zero] at h1
    exact h1.symm
  have hbn_fac_p : (buiumDeriv p n).natAbs.factorization p = n.natAbs.factorization p - 1 := by
    rw [factorization_eq_padicValNat hp, factorization_eq_padicValNat hp, hval_bn]
  apply Nat.dvd_antisymm
  · have hg_ne : Int.gcd n (buiumDeriv p n) ≠ 0 := by
      rw [Int.gcd_def]
      exact Nat.gcd_ne_zero_left hn_abs_ne
    rw [← Nat.factorization_le_iff_dvd hg_ne hd_ne]
    intro q
    by_cases hq : q.Prime
    · rcases eq_or_ne q p with rfl | hqp
      · have hg_dvd_bn : Int.gcd n (buiumDeriv q n) ∣ (buiumDeriv q n).natAbs := by
          rw [Int.gcd_def]; exact Nat.gcd_dvd_right _ _
        have hle := (Nat.factorization_le_iff_dvd hg_ne hbn_abs_ne).mpr hg_dvd_bn q
        omega
      · have hg_dvd_n : Int.gcd n (buiumDeriv p n) ∣ n.natAbs := by
          rw [Int.gcd_def]; exact Nat.gcd_dvd_left _ _
        have hle := (Nat.factorization_le_iff_dvd hg_ne hn_abs_ne).mpr hg_dvd_n q
        rw [hd_fac_ne hq hqp]
        exact hle
    · rw [Nat.factorization_eq_zero_of_not_prime _ hq]
      exact Nat.zero_le _
  · rw [Int.gcd_def]
    refine Nat.dvd_gcd ⟨p, hd_mul.symm⟩ ?_
    rw [← Nat.factorization_le_iff_dvd hd_ne hbn_abs_ne]
    intro q
    by_cases hq : q.Prime
    · by_cases hqp : q = p
      · subst hqp
        omega
      · rw [hd_fac_ne hq hqp]
        have hqe_abs : q ^ (n.natAbs.factorization q) ∣ n.natAbs := Nat.ordProj_dvd n.natAbs q
        have hqe_int : (q : ℤ) ^ (n.natAbs.factorization q) ∣ (n - 0) := by
          rw [sub_zero, int_pow_dvd_iff_natAbs]; exact hqe_abs
        have hqe_bn := coprime_pow_dvd_iter_buiumDeriv_sub hp hq hqp 1
          (n.natAbs.factorization q) hqe_int
        simp only [Function.iterate_one, buiumDeriv_zero hp, sub_zero] at hqe_bn
        exact (hq.pow_dvd_iff_le_factorization hbn_abs_ne).mp (int_pow_dvd_iff_natAbs.mp hqe_bn)
    · rw [Nat.factorization_eq_zero_of_not_prime _ hq]
      exact Nat.zero_le _

/-! ## Section 2: `stripMult` & Iterated Frobenius–Wronskian GCD Tower (`Frobenius-gcd` Thm 1.1) -/

/-- Multiplicity-stripping operator `stripMult m n = ∏ p ∈ n.primeFactors, p ^ (v_p(n) - m)`. -/
def stripMult (m n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p ^ (n.factorization p - m)

lemma stripMult_pos (m n : ℕ) : 0 < stripMult m n := by
  unfold stripMult
  exact prod_pos fun p hp ↦ pow_pos (Nat.mem_primeFactors.mp hp).1.pos _

lemma prod_primeFactors_pow_self {n : ℕ} (hn : n ≠ 0) :
    (∏ p ∈ n.primeFactors, p ^ (n.factorization p)) = n := by
  rw [← Nat.prod_factorization_eq_prod_primeFactors (fun p k ↦ p ^ k)]
  have hne : (n.factorization.prod fun p k ↦ p ^ k) ≠ 0 := by
    rw [Nat.prod_factorization_eq_prod_primeFactors]
    exact prod_ne_zero_iff.mpr fun p hp ↦ pow_ne_zero _ (Nat.mem_primeFactors.mp hp).1.ne_zero
  refine Nat.eq_of_factorization_eq hne hn fun p ↦ ?_
  have hf := @Nat.factorization_prod_pow_eq_self n.factorization
    (fun q hq ↦ (Nat.mem_primeFactors.mp hq).1)
  exact congrFun (congrArg DFunLike.coe hf) p

lemma stripMult_dvd_self (m n : ℕ) : stripMult m n ∣ n := by
  by_cases hn : n = 0
  · subst hn; exact dvd_zero _
  · conv_rhs => rw [← prod_primeFactors_pow_self hn]
    unfold stripMult
    exact prod_dvd_prod_of_dvd _ _ fun p _ ↦ pow_dvd_pow p (Nat.sub_le _ m)

lemma finsupp_sum_apply_nat (s : Finset ℕ) (g : ℕ → ℕ →₀ ℕ) (p : ℕ) :
    (∑ q ∈ s, g q) p = ∑ q ∈ s, g q p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih => rw [sum_insert has, Finsupp.add_apply, sum_insert has, ih]

lemma factorization_stripMult {m n : ℕ} (_hn : n ≠ 0) (p : ℕ) :
    (stripMult m n).factorization p = n.factorization p - m := by
  unfold stripMult
  have hne : ∀ q ∈ n.primeFactors, q ^ (n.factorization q - m) ≠ 0 :=
    fun q hq ↦ pow_ne_zero _ (Nat.mem_primeFactors.mp hq).1.ne_zero
  have hfac := congrFun (congrArg DFunLike.coe (Nat.factorization_prod hne)) p
  rw [finsupp_sum_apply_nat] at hfac
  rw [hfac]
  by_cases hp : p ∈ n.primeFactors
  · have hp_prime : p.Prime := (Nat.mem_primeFactors.mp hp).1
    rw [sum_eq_single p]
    · exact prime_pow_factorization_self hp_prime _
    · intro q hq hqp
      have hq_prime : q.Prime := (Nat.mem_primeFactors.mp hq).1
      have hnd : ¬ p ∣ q ^ (n.factorization q - m) := fun hd ↦ by
        rcases hq_prime.eq_one_or_self_of_dvd p (hp_prime.dvd_of_dvd_pow hd) with h1 | h2
        · exact hp_prime.ne_one h1
        · exact hqp h2.symm
      exact Nat.factorization_eq_zero_of_not_dvd hnd
    · intro hnot; exact False.elim (hnot hp)
  · have hf0 : n.factorization p = 0 := by
      by_contra hne0
      exact hp (Finsupp.mem_support_iff.mpr hne0)
    rw [hf0, Nat.zero_sub]
    refine sum_eq_zero fun q hq ↦ ?_
    by_cases hp_prime : p.Prime
    · have hne_qp : q ≠ p := fun h ↦ hp (h ▸ hq)
      have hq_prime : q.Prime := (Nat.mem_primeFactors.mp hq).1
      have hnd : ¬ p ∣ q ^ (n.factorization q - m) := fun hd ↦ by
        rcases hq_prime.eq_one_or_self_of_dvd p (hp_prime.dvd_of_dvd_pow hd) with h1 | h2
        · exact hp_prime.ne_one h1
        · exact hne_qp h2.symm
      exact Nat.factorization_eq_zero_of_not_dvd hnd
    · exact Nat.factorization_eq_zero_of_not_prime _ hp_prime

@[simp]
lemma stripMult_zero {n : ℕ} (hn : n ≠ 0) : stripMult 0 n = n := by
  refine Nat.eq_of_factorization_eq (stripMult_pos 0 n).ne' hn fun p ↦ ?_
  rw [factorization_stripMult hn p, Nat.sub_zero]

lemma naturalRadical_pos_local (n : ℕ) : 0 < RationalAbc.naturalRadical n := by
  unfold RationalAbc.naturalRadical
  exact prod_pos fun p hp ↦ (Nat.mem_primeFactors.mp hp).1.pos

lemma naturalRadical_dvd_self_local (n : ℕ) : RationalAbc.naturalRadical n ∣ n := by
  by_cases hn : n = 0
  · subst hn; exact dvd_zero _
  · conv_rhs => rw [← prod_primeFactors_pow_self hn]
    unfold RationalAbc.naturalRadical
    refine prod_dvd_prod_of_dvd _ _ fun p hp ↦ ?_
    have hpos : 1 ≤ n.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
    simpa using pow_dvd_pow p hpos

/-- At level `m = 1`, `stripMult 1 n = n / naturalRadical n` for every `n ≠ 0`. -/
theorem stripMult_one {n : ℕ} (hn : n ≠ 0) :
    stripMult 1 n = n / RationalAbc.naturalRadical n := by
  have hdvd := naturalRadical_dvd_self_local n
  have hrad_ne : RationalAbc.naturalRadical n ≠ 0 := (naturalRadical_pos_local n).ne'
  have hdiv_ne : n / RationalAbc.naturalRadical n ≠ 0 := by
    intro h0
    have hmul := Nat.div_mul_cancel hdvd
    rw [h0, zero_mul] at hmul
    exact hn hmul.symm
  refine Nat.eq_of_factorization_eq (stripMult_pos 1 n).ne' hdiv_ne fun p ↦ ?_
  rw [factorization_stripMult hn p]
  have hmul : (n / RationalAbc.naturalRadical n) * RationalAbc.naturalRadical n = n :=
    Nat.div_mul_cancel hdvd
  have hfac := congrFun (congrArg DFunLike.coe (Nat.factorization_mul hdiv_ne hrad_ne)) p
  rw [hmul] at hfac
  dsimp at hfac
  have hrad_fac : (RationalAbc.naturalRadical n).factorization p =
      if p ∈ n.primeFactors then 1 else 0 := by
    unfold RationalAbc.naturalRadical
    have hne_q : ∀ q ∈ n.primeFactors, q ≠ 0 :=
      fun q hq ↦ (Nat.mem_primeFactors.mp hq).1.ne_zero
    have h1 := congrFun (congrArg DFunLike.coe (Nat.factorization_prod hne_q)) p
    rw [finsupp_sum_apply_nat] at h1
    rw [h1]
    by_cases hp : p ∈ n.primeFactors
    · simp only [hp, ↓reduceIte]
      have hp_prime : p.Prime := (Nat.mem_primeFactors.mp hp).1
      rw [sum_eq_single p]
      · exact hp_prime.factorization_self
      · intro q hq hqp
        have hq_prime : q.Prime := (Nat.mem_primeFactors.mp hq).1
        have hnd : ¬ p ∣ q := fun hd ↦ by
          rcases hq_prime.eq_one_or_self_of_dvd p hd with h1' | h2'
          · exact hp_prime.ne_one h1'
          · exact hqp h2'.symm
        exact Nat.factorization_eq_zero_of_not_dvd hnd
      · intro hnot; exact False.elim (hnot hp)
    · simp only [hp, ↓reduceIte]
      refine sum_eq_zero fun q hq ↦ ?_
      by_cases hp_prime : p.Prime
      · have hne : q ≠ p := fun h ↦ hp (h ▸ hq)
        have hq_prime : q.Prime := (Nat.mem_primeFactors.mp hq).1
        have hnd : ¬ p ∣ q := fun hd ↦ by
          rcases hq_prime.eq_one_or_self_of_dvd p hd with h1' | h2'
          · exact hp_prime.ne_one h1'
          · exact hne h2'.symm
        exact Nat.factorization_eq_zero_of_not_dvd hnd
      · exact Nat.factorization_eq_zero_of_not_prime q hp_prime
  rw [hrad_fac] at hfac
  by_cases hp : p ∈ n.primeFactors
  · simp only [hp, ↓reduceIte] at hfac
    omega
  · simp only [hp, ↓reduceIte] at hfac
    have hf0 : n.factorization p = 0 := by
      by_contra hne0
      exact hp (Finsupp.mem_support_iff.mpr hne0)
    omega

/-- Semigroup property `stripMult (m₁ + m₂) n = stripMult m₂ (stripMult m₁ n)` (`n ≠ 0`). -/
lemma stripMult_add (m₁ m₂ : ℕ) {n : ℕ} (hn : n ≠ 0) :
    stripMult (m₁ + m₂) n = stripMult m₂ (stripMult m₁ n) := by
  refine Nat.eq_of_factorization_eq (stripMult_pos _ n).ne' (stripMult_pos _ _).ne' fun p ↦ ?_
  rw [factorization_stripMult hn p, factorization_stripMult (stripMult_pos m₁ n).ne' p,
    factorization_stripMult hn p]
  omega

/-- Multiplicativity of `stripMult m` on coprime positive integers. -/
lemma stripMult_mul_of_coprime (m : ℕ) {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) (hcop : x.Coprime y) :
    stripMult m (x * y) = stripMult m x * stripMult m y := by
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  have hmul_ne : stripMult m x * stripMult m y ≠ 0 :=
    mul_ne_zero (stripMult_pos m x).ne' (stripMult_pos m y).ne'
  refine Nat.eq_of_factorization_eq (stripMult_pos m _).ne' hmul_ne fun p ↦ ?_
  rw [factorization_stripMult hxy p]
  have h1 := congrFun (congrArg DFunLike.coe
    (Nat.factorization_mul (stripMult_pos m x).ne' (stripMult_pos m y).ne')) p
  have h2 := congrFun (congrArg DFunLike.coe (Nat.factorization_mul hx hy)) p
  dsimp at h1 h2
  rw [h1, h2, factorization_stripMult hx p, factorization_stripMult hy p]
  by_cases hp : p.Prime
  · by_cases hpx : p ∣ x
    · have hpy : ¬ p ∣ y := fun h ↦ hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpx h)
      rw [Nat.factorization_eq_zero_of_not_dvd hpy]
      omega
    · rw [Nat.factorization_eq_zero_of_not_dvd hpx]
      omega
  · rw [Nat.factorization_eq_zero_of_not_prime x hp,
      Nat.factorization_eq_zero_of_not_prime y hp]
    omega

/-- `stripMult m n = 1` iff every prime factor of `n` has multiplicity at most `m`. -/
theorem stripMult_eq_one_iff {m n : ℕ} (hn : n ≠ 0) :
    stripMult m n = 1 ↔ ∀ p ∈ n.primeFactors, n.factorization p ≤ m := by
  constructor
  · intro h1 p hp
    have hfac : (stripMult m n).factorization p = 0 := by rw [h1]; simp
    rw [factorization_stripMult hn p] at hfac
    omega
  · intro hle
    refine Nat.eq_of_factorization_eq (stripMult_pos m n).ne' one_ne_zero fun p ↦ ?_
    rw [factorization_stripMult hn p, Nat.factorization_one, Finsupp.coe_zero, Pi.zero_apply]
    by_cases hp : p ∈ n.primeFactors
    · have := hle p hp; omega
    · have hf0 : n.factorization p = 0 := by
        by_contra hne0
        exact hp (Finsupp.mem_support_iff.mpr hne0)
      omega

lemma padicValNat_mul_of_not_dvd {p c : ℕ} (hp : p.Prime) (hc_ne : c ≠ 0) (hnd : ¬ p ∣ c)
    {X : ℤ} (hX : X ≠ 0) :
    (c : ℤ) * X ≠ 0 ∧ padicValNat p ((c : ℤ) * X).natAbs = padicValNat p X.natAbs := by
  have hmul_ne : (c : ℤ) * X ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hc_ne) hX
  refine ⟨hmul_ne, ?_⟩
  rw [← factorization_eq_padicValNat hp, ← factorization_eq_padicValNat hp, Int.natAbs_mul,
    Int.natAbs_natCast]
  have h1 := congrFun (congrArg DFunLike.coe
    (Nat.factorization_mul hc_ne (Int.natAbs_ne_zero.mpr hX))) p
  dsimp at h1
  rw [h1, Nat.factorization_eq_zero_of_not_dvd hnd, zero_add]

lemma int_sub_padicValNat_of_lt {p : ℕ} (hp : p.Prime) {X Y : ℤ} (hX : X ≠ 0) {u : ℕ}
    (hu : padicValNat p X.natAbs = u) (hY : (p : ℤ) ^ (u + 1) ∣ Y) :
    (X - Y ≠ 0 ∧ padicValNat p (X - Y).natAbs = u) ∧
      (Y - X ≠ 0 ∧ padicValNat p (Y - X).natAbs = u) := by
  obtain ⟨hXu_dvd, hXu1_ndvd⟩ := dvd_and_not_dvd_of_padicValNat_eq hp hX hu
  have hYu_dvd : (p : ℤ) ^ u ∣ Y := (pow_dvd_pow (p : ℤ) (Nat.le_succ u)).trans hY
  have h1_dvd : (p : ℤ) ^ u ∣ (X - Y) := dvd_sub hXu_dvd hYu_dvd
  have h1_ndvd : ¬ (p : ℤ) ^ (u + 1) ∣ (X - Y) := by
    intro hd
    apply hXu1_ndvd
    have hrew : X = (X - Y) + Y := by ring
    rw [hrew]
    exact dvd_add hd hY
  have h1_ne : X - Y ≠ 0 := fun h0 ↦ h1_ndvd (h0 ▸ dvd_zero _)
  have h2_ne : Y - X ≠ 0 := fun h0 ↦ h1_ne (by linarith)
  have hval1 := padicValNat_eq_of_dvd_not_dvd hp h1_ne h1_dvd h1_ndvd
  have habs_eq : (Y - X).natAbs = (X - Y).natAbs := by
    rw [← neg_sub X Y, Int.natAbs_neg]
  exact ⟨⟨h1_ne, hval1⟩, ⟨h2_ne, habs_eq ▸ hval1⟩⟩

/-- **Local Wronskian Valuation & Coprime Divisibility on Primitive Triples:**
For every primitive positive triple `a + b = c`, prime `p ∈ (a * b * c).primeFactors`, and
`1 ≤ r ≤ (a * b * c).factorization p`:
1. `wronskian ((buiumDeriv p)^[r]) (a : ℤ) (c : ℤ) ≠ 0`,
2. `padicValNat p (wronskian ((buiumDeriv p)^[r]) (a : ℤ) (c : ℤ)).natAbs =
     (a * b * c).factorization p - r`,
3. for every prime `q ≠ p`, `((q ^ ((a * b * c).factorization q) : ℕ) : ℤ)` divides
   `wronskian ((buiumDeriv p)^[r]) (a : ℤ) (c : ℤ)`. -/
theorem iter_buium_wronskian_local {a b c p r : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (hs : a + b = c)
    (hp_mem : p ∈ (a * b * c).primeFactors)
    (hr1 : 1 ≤ r) (hr_le : r ≤ (a * b * c).factorization p) :
    wronskian ((buiumDeriv p)^[r]) (a : ℤ) (c : ℤ) ≠ 0 ∧
      padicValNat p (wronskian ((buiumDeriv p)^[r]) (a : ℤ) (c : ℤ)).natAbs =
        (a * b * c).factorization p - r ∧
      ∀ q : ℕ, q.Prime → q ≠ p →
        ((q ^ ((a * b * c).factorization q) : ℕ) : ℤ) ∣
          wronskian ((buiumDeriv p)^[r]) (a : ℤ) (c : ℤ) := by
  have hc : 0 < c := by omega
  have hp : p.Prime := (Nat.mem_primeFactors.mp hp_mem).1
  have hac : a.Coprime c := by rw [← hs]; exact Nat.coprime_self_add_right.mpr hab
  have hbc : b.Coprime c := by rw [← hs, add_comm]; exact Nat.coprime_self_add_right.mpr hab.symm
  let f : ℤ → ℤ := (buiumDeriv p)^[r]
  have hf0 : f 0 = 0 := iter_buiumDeriv_zero hp r
  have hs_int : (a : ℤ) + (b : ℤ) = (c : ℤ) := by exact_mod_cast hs
  have hW_bc : wronskian f (a : ℤ) (c : ℤ) =
      (b : ℤ) * f (a : ℤ) - (a : ℤ) * (f (c : ℤ) - f (a : ℤ)) := by
    unfold wronskian
    rw [← hs_int]
    ring
  have hfac_sum : ∀ q : ℕ, (a * b * c).factorization q =
      a.factorization q + b.factorization q + c.factorization q := by
    intro q
    have h1 := congrFun (congrArg DFunLike.coe
      (Nat.factorization_mul (mul_ne_zero ha.ne' hb.ne') hc.ne')) q
    have h2 := congrFun (congrArg DFunLike.coe (Nat.factorization_mul ha.ne' hb.ne')) q
    dsimp at h1 h2
    omega
  have hp_val : wronskian f (a : ℤ) (c : ℤ) ≠ 0 ∧
      padicValNat p (wronskian f (a : ℤ) (c : ℤ)).natAbs = (a * b * c).factorization p - r := by
    have hp_dvd_abc : p ∣ a * b * c := (Nat.mem_primeFactors.mp hp_mem).2.1
    rcases hp.dvd_mul.mp hp_dvd_abc with hp_ab | hpc
    · rcases hp.dvd_mul.mp hp_ab with hpa | hpb
      · have hnb : ¬ p ∣ b := fun h ↦ hp.not_dvd_one (hab.gcd_eq_one ▸ Nat.dvd_gcd hpa h)
        have hnc : ¬ p ∣ c := fun h ↦ hp.not_dvd_one (hac.gcd_eq_one ▸ Nat.dvd_gcd hpa h)
        have hfp : (a * b * c).factorization p = a.factorization p := by
          have h := hfac_sum p
          rw [Nat.factorization_eq_zero_of_not_dvd hnb,
            Nat.factorization_eq_zero_of_not_dvd hnc] at h
          omega
        have ha_ne0 : (a : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
        have hr_a : r ≤ padicValNat p ((a : ℤ) - 0).natAbs := by
          rw [sub_zero, Int.natAbs_natCast, ← factorization_eq_padicValNat hp, ← hfp]
          exact hr_le
        obtain ⟨hfa_ne, hfa_val⟩ := padicValNat_iter_buiumDeriv_sub hp ha_ne0 hr_a
        change f (a : ℤ) ≠ f 0 at hfa_ne
        change padicValNat p (f (a : ℤ) - f 0).natAbs = _ at hfa_val
        rw [hf0] at hfa_ne hfa_val
        rw [sub_zero, sub_zero, Int.natAbs_natCast,
          ← factorization_eq_padicValNat hp a, ← hfp] at hfa_val
        obtain ⟨hX_ne, hX_val⟩ := padicValNat_mul_of_not_dvd hp hc.ne' hnc hfa_ne
        have hY_dvd : (p : ℤ) ^ (((a * b * c).factorization p - r) + 1) ∣
            (a : ℤ) * f (c : ℤ) := by
          have ha_pow : p ^ (a.factorization p) ∣ a := Nat.ordProj_dvd a p
          have hle_exp : ((a * b * c).factorization p - r) + 1 ≤ a.factorization p := by omega
          have ha_int : (p : ℤ) ^ (((a * b * c).factorization p - r) + 1) ∣ (a : ℤ) := by
            rw [← Nat.cast_pow, Int.natCast_dvd_natCast]
            exact (pow_dvd_pow p hle_exp).trans ha_pow
          exact dvd_mul_of_dvd_left ha_int _
        exact (int_sub_padicValNat_of_lt hp hX_ne (hX_val.trans hfa_val) hY_dvd).1
      · have hna : ¬ p ∣ a := fun h ↦ hp.not_dvd_one (hab.gcd_eq_one ▸ Nat.dvd_gcd h hpb)
        have hnc : ¬ p ∣ c := fun h ↦ hp.not_dvd_one (hbc.gcd_eq_one ▸ Nat.dvd_gcd hpb h)
        have hfp : (a * b * c).factorization p = b.factorization p := by
          have h := hfac_sum p
          rw [Nat.factorization_eq_zero_of_not_dvd hna,
            Nat.factorization_eq_zero_of_not_dvd hnc] at h
          omega
        have hca_eq : (c : ℤ) - (a : ℤ) = (b : ℤ) := by linarith
        have hca_ne : (c : ℤ) ≠ (a : ℤ) := by omega
        have hr_b : r ≤ padicValNat p ((c : ℤ) - (a : ℤ)).natAbs := by
          rw [hca_eq, Int.natAbs_natCast, ← factorization_eq_padicValNat hp b, ← hfp]
          exact hr_le
        obtain ⟨hfca_ne, hfca_val⟩ := padicValNat_iter_buiumDeriv_sub hp hca_ne hr_b
        change f (c : ℤ) ≠ f (a : ℤ) at hfca_ne
        change padicValNat p (f (c : ℤ) - f (a : ℤ)).natAbs = _ at hfca_val
        rw [hca_eq, Int.natAbs_natCast, ← factorization_eq_padicValNat hp b, ← hfp] at hfca_val
        obtain ⟨hX_ne, hX_val⟩ :=
          padicValNat_mul_of_not_dvd hp ha.ne' hna (sub_ne_zero.mpr hfca_ne)
        have hY_dvd : (p : ℤ) ^ (((a * b * c).factorization p - r) + 1) ∣
            (b : ℤ) * f (a : ℤ) := by
          have hb_pow : p ^ (b.factorization p) ∣ b := Nat.ordProj_dvd b p
          have hle_exp : ((a * b * c).factorization p - r) + 1 ≤ b.factorization p := by omega
          have hb_int : (p : ℤ) ^ (((a * b * c).factorization p - r) + 1) ∣ (b : ℤ) := by
            rw [← Nat.cast_pow, Int.natCast_dvd_natCast]
            exact (pow_dvd_pow p hle_exp).trans hb_pow
          exact dvd_mul_of_dvd_left hb_int _
        rw [hW_bc]
        exact (int_sub_padicValNat_of_lt hp hX_ne (hX_val.trans hfca_val) hY_dvd).2
    · have hna : ¬ p ∣ a := fun h ↦ hp.not_dvd_one (hac.gcd_eq_one ▸ Nat.dvd_gcd h hpc)
      have hnb : ¬ p ∣ b := fun h ↦ hp.not_dvd_one (hbc.gcd_eq_one ▸ Nat.dvd_gcd h hpc)
      have hfp : (a * b * c).factorization p = c.factorization p := by
        have h := hfac_sum p
        rw [Nat.factorization_eq_zero_of_not_dvd hna,
          Nat.factorization_eq_zero_of_not_dvd hnb] at h
        omega
      have hc_ne0 : (c : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
      have hr_c : r ≤ padicValNat p ((c : ℤ) - 0).natAbs := by
        rw [sub_zero, Int.natAbs_natCast, ← factorization_eq_padicValNat hp, ← hfp]
        exact hr_le
      obtain ⟨hfc_ne, hfc_val⟩ := padicValNat_iter_buiumDeriv_sub hp hc_ne0 hr_c
      change f (c : ℤ) ≠ f 0 at hfc_ne
      change padicValNat p (f (c : ℤ) - f 0).natAbs = _ at hfc_val
      rw [hf0] at hfc_ne hfc_val
      rw [sub_zero, sub_zero, Int.natAbs_natCast,
        ← factorization_eq_padicValNat hp c, ← hfp] at hfc_val
      obtain ⟨hX_ne, hX_val⟩ := padicValNat_mul_of_not_dvd hp ha.ne' hna hfc_ne
      have hY_dvd : (p : ℤ) ^ (((a * b * c).factorization p - r) + 1) ∣
          (c : ℤ) * f (a : ℤ) := by
        have hc_pow : p ^ (c.factorization p) ∣ c := Nat.ordProj_dvd c p
        have hle_exp : ((a * b * c).factorization p - r) + 1 ≤ c.factorization p := by omega
        have hc_int : (p : ℤ) ^ (((a * b * c).factorization p - r) + 1) ∣ (c : ℤ) := by
          rw [← Nat.cast_pow, Int.natCast_dvd_natCast]
          exact (pow_dvd_pow p hle_exp).trans hc_pow
        exact dvd_mul_of_dvd_left hc_int _
      exact (int_sub_padicValNat_of_lt hp hX_ne (hX_val.trans hfc_val) hY_dvd).2
  refine ⟨hp_val.1, hp_val.2, ?_⟩
  intro q hq hqp
  rw [Nat.cast_pow]
  by_cases hqa : q ∣ a
  · have hnb : ¬ q ∣ b := fun h ↦ hq.not_dvd_one (hab.gcd_eq_one ▸ Nat.dvd_gcd hqa h)
    have hnc : ¬ q ∣ c := fun h ↦ hq.not_dvd_one (hac.gcd_eq_one ▸ Nat.dvd_gcd hqa h)
    have hfq : (a * b * c).factorization q = a.factorization q := by
      have h := hfac_sum q
      rw [Nat.factorization_eq_zero_of_not_dvd hnb,
        Nat.factorization_eq_zero_of_not_dvd hnc] at h
      omega
    rw [hfq]
    have hqa_int : (q : ℤ) ^ (a.factorization q) ∣ (a : ℤ) := by
      rw [← Nat.cast_pow, Int.natCast_dvd_natCast]
      exact Nat.ordProj_dvd a q
    have hfa_dvd : (q : ℤ) ^ (a.factorization q) ∣ f (a : ℤ) := by
      have h1 := coprime_pow_dvd_iter_buiumDeriv_sub hp hq hqp r (a.factorization q)
        (by simpa using hqa_int : (q : ℤ) ^ (a.factorization q) ∣ ((a : ℤ) - 0))
      change (q : ℤ) ^ (a.factorization q) ∣ (f (a : ℤ) - f 0) at h1
      rwa [hf0, sub_zero] at h1
    exact dvd_sub (dvd_mul_of_dvd_right hfa_dvd _) (dvd_mul_of_dvd_left hqa_int _)
  · by_cases hqb : q ∣ b
    · have hnc : ¬ q ∣ c := fun h ↦ hq.not_dvd_one (hbc.gcd_eq_one ▸ Nat.dvd_gcd hqb h)
      have hfq : (a * b * c).factorization q = b.factorization q := by
        have h := hfac_sum q
        rw [Nat.factorization_eq_zero_of_not_dvd hqa,
          Nat.factorization_eq_zero_of_not_dvd hnc] at h
        omega
      rw [hfq, hW_bc]
      have hqb_int : (q : ℤ) ^ (b.factorization q) ∣ (b : ℤ) := by
        rw [← Nat.cast_pow, Int.natCast_dvd_natCast]
        exact Nat.ordProj_dvd b q
      have hfca_dvd : (q : ℤ) ^ (b.factorization q) ∣ (f (c : ℤ) - f (a : ℤ)) := by
        have hca_eq : (c : ℤ) - (a : ℤ) = (b : ℤ) := by linarith
        exact coprime_pow_dvd_iter_buiumDeriv_sub hp hq hqp r (b.factorization q)
          (by rw [hca_eq]; exact hqb_int)
      exact dvd_sub (dvd_mul_of_dvd_left hqb_int _) (dvd_mul_of_dvd_right hfca_dvd _)
    · have hfq : (a * b * c).factorization q = c.factorization q := by
        have h := hfac_sum q
        rw [Nat.factorization_eq_zero_of_not_dvd hqa,
          Nat.factorization_eq_zero_of_not_dvd hqb] at h
        omega
      rw [hfq]
      have hqc_int : (q : ℤ) ^ (c.factorization q) ∣ (c : ℤ) := by
        rw [← Nat.cast_pow, Int.natCast_dvd_natCast]
        exact Nat.ordProj_dvd c q
      have hfc_dvd : (q : ℤ) ^ (c.factorization q) ∣ f (c : ℤ) := by
        have h1 := coprime_pow_dvd_iter_buiumDeriv_sub hp hq hqp r (c.factorization q)
          (by simpa using hqc_int : (q : ℤ) ^ (c.factorization q) ∣ ((c : ℤ) - 0))
        change (q : ℤ) ^ (c.factorization q) ∣ (f (c : ℤ) - f 0) at h1
        rwa [hf0, sub_zero] at h1
      exact dvd_sub (dvd_mul_of_dvd_left hqc_int _) (dvd_mul_of_dvd_right hfc_dvd _)

lemma two_dvd_triple_prod {a b c : ℕ} (hs : a + b = c) : 2 ∣ a * b * c := by
  rcases Nat.mod_two_eq_zero_or_one a with ha2 | ha2
  · have hda : 2 ∣ a := Nat.dvd_of_mod_eq_zero ha2
    exact (hda.trans (dvd_mul_right a b)).trans (dvd_mul_right (a * b) c)
  · rcases Nat.mod_two_eq_zero_or_one b with hb2 | hb2
    · have hdb : 2 ∣ b := Nat.dvd_of_mod_eq_zero hb2
      exact (hdb.trans (dvd_mul_left b a)).trans (dvd_mul_right (a * b) c)
    · have hdc : 2 ∣ c := Nat.dvd_of_mod_eq_zero (by omega)
      exact hdc.trans (dvd_mul_left c (a * b))

/-- Exact quadratic anchor at `(p, r) = (2, 1)`:
`2 * wronskian (buiumDeriv 2) (a : ℤ) (c : ℤ) = (a : ℤ) * (b : ℤ) * (c : ℤ)`. -/
lemma two_mul_wronskian_buiumDeriv_two {a b c : ℕ} (hs : a + b = c) :
    (2 : ℤ) * wronskian (buiumDeriv 2) (a : ℤ) (c : ℤ) = (a : ℤ) * (b : ℤ) * (c : ℤ) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hm2 : ∀ x : ℤ, (2 : ℤ) * buiumDeriv 2 x = x - x ^ 2 := fun x ↦ mul_buiumDeriv 2 x
  have hs_int : (a : ℤ) + (b : ℤ) = (c : ℤ) := by exact_mod_cast hs
  calc (2 : ℤ) * wronskian (buiumDeriv 2) (a : ℤ) (c : ℤ)
      = (c : ℤ) * ((2 : ℤ) * buiumDeriv 2 (a : ℤ)) -
          (a : ℤ) * ((2 : ℤ) * buiumDeriv 2 (c : ℤ)) := by
          unfold wronskian; ring
    _ = (c : ℤ) * ((a : ℤ) - (a : ℤ) ^ 2) - (a : ℤ) * ((c : ℤ) - (c : ℤ) ^ 2) := by
          rw [hm2, hm2]
    _ = (a : ℤ) * (b : ℤ) * (c : ℤ) := by
          rw [← hs_int]; ring

/-- Cumulative level-`m` index set
`{(p, r) | p ∈ N.primeFactors, 1 ≤ r ≤ min m (N.factorization p)}` of the Frobenius–Wronskian
tower. -/
def frobeniusTowerPairs (m N : ℕ) : Finset (ℕ × ℕ) :=
  N.primeFactors.biUnion (fun p ↦ (Icc 1 (min m (N.factorization p))).image (fun r ↦ (p, r)))

lemma mem_frobeniusTowerPairs {m N p r : ℕ} :
    (p, r) ∈ frobeniusTowerPairs m N ↔
      p ∈ N.primeFactors ∧ 1 ≤ r ∧ r ≤ min m (N.factorization p) := by
  unfold frobeniusTowerPairs
  simp only [mem_biUnion, mem_image, mem_Icc, Prod.mk.injEq]
  constructor
  · rintro ⟨p', hp', r', ⟨hr1, hr2⟩, rfl, rfl⟩
    exact ⟨hp', hr1, hr2⟩
  · rintro ⟨hp, hr1, hr2⟩
    exact ⟨p, hp, r, ⟨hr1, hr2⟩, rfl, rfl⟩

/-- **Exact Iterated Frobenius–Wronskian GCD Tower (`Frobenius-gcd` Theorem 1.1):**
For every `1 ≤ m` and every primitive positive triple `a + b = c`, the Finset GCD of
`(wronskian ((buiumDeriv p)^[r]) (a : ℤ) (c : ℤ)).natAbs` over
`(p, r) ∈ frobeniusTowerPairs m (a * b * c)` equals `stripMult m (a * b * c)`. -/
theorem iterated_frobenius_wronskian_gcd {a b c m : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (hs : a + b = c) (hm : 1 ≤ m) :
    (frobeniusTowerPairs m (a * b * c)).gcd
      (fun pr ↦ (wronskian ((buiumDeriv pr.1)^[pr.2]) (a : ℤ) (c : ℤ)).natAbs) =
        stripMult m (a * b * c) := by
  have hc : 0 < c := by omega
  let N := a * b * c
  have hN_ne : N ≠ 0 := mul_ne_zero (mul_ne_zero ha.ne' hb.ne') hc.ne'
  let f : ℕ × ℕ → ℕ := fun pr ↦ (wronskian ((buiumDeriv pr.1)^[pr.2]) (a : ℤ) (c : ℤ)).natAbs
  have h2_mem_pf : 2 ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_triple_prod hs, hN_ne⟩
  have h2_fac_pos : 1 ≤ N.factorization 2 :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp h2_mem_pf)
  have h21_mem : (2, 1) ∈ frobeniusTowerPairs m N :=
    mem_frobeniusTowerPairs.mpr ⟨h2_mem_pf, le_rfl, le_min hm h2_fac_pos⟩
  have hf21_dvd_N : f (2, 1) ∣ N := by
    refine ⟨2, ?_⟩
    have hmul := congrArg Int.natAbs (two_mul_wronskian_buiumDeriv_two hs)
    rw [Int.natAbs_mul, show (2 : ℤ).natAbs = 2 by rfl] at hmul
    have hrhs : ((a : ℤ) * (b : ℤ) * (c : ℤ)).natAbs = N := by
      simp [N, Int.natAbs_mul]
    rw [hrhs] at hmul
    dsimp [f]
    linarith
  have hf21_ne : f (2, 1) ≠ 0 := by
    intro h0
    rcases hf21_dvd_N with ⟨k, hk⟩
    rw [h0, zero_mul] at hk
    exact hN_ne hk
  apply Nat.dvd_antisymm
  · have hg_dvd_21 : (frobeniusTowerPairs m N).gcd f ∣ f (2, 1) := Finset.gcd_dvd h21_mem
    have hg_ne : (frobeniusTowerPairs m N).gcd f ≠ 0 := fun h0 ↦
      hf21_ne (zero_dvd_iff.mp (h0 ▸ hg_dvd_21))
    have hS_ne : stripMult m N ≠ 0 := (stripMult_pos m N).ne'
    rw [← Nat.factorization_le_iff_dvd hg_ne hS_ne]
    intro q
    rw [factorization_stripMult hN_ne q]
    by_cases hq_mem : q ∈ N.primeFactors
    · have hq_prime : q.Prime := (Nat.mem_primeFactors.mp hq_mem).1
      have hq_fac_pos : 1 ≤ N.factorization q :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hq_mem)
      let rq := min m (N.factorization q)
      have hrq_mem : (q, rq) ∈ frobeniusTowerPairs m N :=
        mem_frobeniusTowerPairs.mpr ⟨hq_mem, le_min hm hq_fac_pos, le_rfl⟩
      have hrq_le : rq ≤ N.factorization q := min_le_right m _
      obtain ⟨hW_ne, hW_val, _⟩ := iter_buium_wronskian_local ha hb hab hs hq_mem
        (le_min hm hq_fac_pos) hrq_le
      have hfq_ne : f (q, rq) ≠ 0 := Int.natAbs_ne_zero.mpr hW_ne
      have hg_dvd_q : (frobeniusTowerPairs m N).gcd f ∣ f (q, rq) := Finset.gcd_dvd hrq_mem
      have hle := (Nat.factorization_le_iff_dvd hg_ne hfq_ne).mpr hg_dvd_q q
      have hfq_fac : (f (q, rq)).factorization q = N.factorization q - rq := by
        dsimp [f]
        rw [factorization_eq_padicValNat hq_prime, hW_val]
      dsimp [rq, N] at hfq_fac hle ⊢
      omega
    · have hg_dvd_N : (frobeniusTowerPairs m N).gcd f ∣ N := hg_dvd_21.trans hf21_dvd_N
      have hle := (Nat.factorization_le_iff_dvd hg_ne hN_ne).mpr hg_dvd_N q
      have hf0 : N.factorization q = 0 := by
        by_contra hne0
        exact hq_mem (Finsupp.mem_support_iff.mpr hne0)
      omega
  · refine Finset.dvd_gcd fun pr hpr ↦ ?_
    rcases pr with ⟨p, r⟩
    obtain ⟨hp_mem, hr1, hr_min⟩ := mem_frobeniusTowerPairs.mp hpr
    have hr_le : r ≤ N.factorization p := hr_min.trans (min_le_right m _)
    have hr_m : r ≤ m := hr_min.trans (min_le_left m _)
    obtain ⟨hW_ne, hW_val, hW_cop⟩ :=
      iter_buium_wronskian_local ha hb hab hs hp_mem hr1 hr_le
    have hfpr_ne : f (p, r) ≠ 0 := Int.natAbs_ne_zero.mpr hW_ne
    have hS_ne : stripMult m N ≠ 0 := (stripMult_pos m N).ne'
    rw [← Nat.factorization_le_iff_dvd hS_ne hfpr_ne]
    intro q
    rw [factorization_stripMult hN_ne q]
    by_cases hq_prime : q.Prime
    · by_cases hqp : q = p
      · subst hqp
        have hfp : (f (q, r)).factorization q = N.factorization q - r := by
          dsimp [f]
          rw [factorization_eq_padicValNat hq_prime, hW_val]
        omega
      · have hdvd_int := hW_cop q hq_prime hqp
        have hdvd_nat : q ^ (N.factorization q) ∣ f (p, r) := Int.natCast_dvd.mp hdvd_int
        have hle := (hq_prime.pow_dvd_iff_le_factorization hfpr_ne).mp hdvd_nat
        omega
    · rw [Nat.factorization_eq_zero_of_not_prime N hq_prime, Nat.zero_sub]
      exact Nat.zero_le _

/-- Level-`1` specialization recovering the exact radical quotient
`((a * b * c).primeFactors).gcd (fun p ↦ |W(buiumDeriv p, a, c)|) =
  (a * b * c) / rad(a * b * c)`. -/
theorem level_one_frobenius_wronskian_gcd {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (hs : a + b = c) :
    ((a * b * c).primeFactors).gcd
      (fun p ↦ (wronskian (buiumDeriv p) (a : ℤ) (c : ℤ)).natAbs) =
        (a * b * c) / RationalAbc.naturalRadical (a * b * c) := by
  have hc : 0 < c := by omega
  have hN_ne : a * b * c ≠ 0 := mul_ne_zero (mul_ne_zero ha.ne' hb.ne') hc.ne'
  rw [← stripMult_one hN_ne, ← iterated_frobenius_wronskian_gcd ha hb hab hs le_rfl]
  have hpairs_eq : frobeniusTowerPairs 1 (a * b * c) =
      (a * b * c).primeFactors.image (fun p ↦ (p, 1)) := by
    ext ⟨p, r⟩
    rw [mem_frobeniusTowerPairs, mem_image]
    constructor
    · rintro ⟨hp, hr1, hr2⟩
      have hmin : min 1 ((a * b * c).factorization p) = 1 :=
        min_eq_left (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp))
      rw [hmin] at hr2
      have hr_eq : r = 1 := by omega
      subst hr_eq
      exact ⟨p, hp, rfl⟩
    · rintro ⟨p', hp', hpair⟩
      injection hpair with h1 h2
      subst h1; subst h2
      refine ⟨hp', le_rfl, le_min le_rfl ?_⟩
      exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp')
  rw [hpairs_eq, gcd_image]
  rfl

/-- Setwise coprimality characterization: the level-`m` (`1 ≤ m`) Frobenius–Wronskian GCD equals
`1` iff every prime dividing `a * b * c` has multiplicity at most `m`. -/
theorem iterated_frobenius_wronskian_gcd_eq_one_iff {a b c m : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (hs : a + b = c) (hm : 1 ≤ m) :
    (frobeniusTowerPairs m (a * b * c)).gcd
      (fun pr ↦ (wronskian ((buiumDeriv pr.1)^[pr.2]) (a : ℤ) (c : ℤ)).natAbs) = 1 ↔
        ∀ p ∈ (a * b * c).primeFactors, (a * b * c).factorization p ≤ m := by
  have hc : 0 < c := by omega
  have hN_ne : a * b * c ≠ 0 := mul_ne_zero (mul_ne_zero ha.ne' hb.ne') hc.ne'
  rw [iterated_frobenius_wronskian_gcd ha hb hab hs hm, stripMult_eq_one_iff hN_ne]

/-! ## Section 3: Coordinatewise Frobenius Subring Tower `A_m(0, a, c) ⊆ ℤ × ℤ × ℤ` -/

/-- Coordinatewise Buium `p`-derivation on `ℤ × ℤ × ℤ`. -/
def coordBuium (p : ℕ) (w : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (buiumDeriv p w.1, buiumDeriv p w.2.1, buiumDeriv p w.2.2)

/-- Recursive coordinatewise Frobenius subring tower `A_m(0, a, c) ⊆ ℤ × ℤ × ℤ`:
`A_0 = Subring.closure {(0, a, c)}` and
`A_{m+1} = Subring.closure (A_m ∪ {coordBuium p w | p.Prime, w ∈ A_m})`. -/
def frobeniusTowerSubring (a c : ℤ) : ℕ → Subring (ℤ × ℤ × ℤ)
  | 0 => Subring.closure {(0, a, c)}
  | m + 1 => Subring.closure
      ((frobeniusTowerSubring a c m : Set (ℤ × ℤ × ℤ)) ∪
        {z | ∃ p : ℕ, p.Prime ∧ ∃ w ∈ frobeniusTowerSubring a c m, z = coordBuium p w})

/-- Three-branch congruence subring
`{(w₀, w₁, w₂) ∈ ℤ³ | A ∣ (w₁ - w₀) ∧ C ∣ (w₂ - w₀) ∧ B ∣ (w₂ - w₁)}`. -/
def congruenceTripleSubring (A B C : ℕ) : Subring (ℤ × ℤ × ℤ) where
  carrier := {w | (A : ℤ) ∣ (w.2.1 - w.1) ∧ (C : ℤ) ∣ (w.2.2 - w.1) ∧ (B : ℤ) ∣ (w.2.2 - w.2.1)}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := by
    rintro ⟨x₀, x₁, x₂⟩ ⟨y₀, y₁, y₂⟩ ⟨hA₁, hC₁, hB₁⟩ ⟨hA₂, hC₂, hB₂⟩
    dsimp at *
    refine ⟨?_, ?_, ?_⟩
    · rw [show (x₁ + y₁) - (x₀ + y₀) = (x₁ - x₀) + (y₁ - y₀) by ring]
      exact dvd_add hA₁ hA₂
    · rw [show (x₂ + y₂) - (x₀ + y₀) = (x₂ - x₀) + (y₂ - y₀) by ring]
      exact dvd_add hC₁ hC₂
    · rw [show (x₂ + y₂) - (x₁ + y₁) = (x₂ - x₁) + (y₂ - y₁) by ring]
      exact dvd_add hB₁ hB₂
  neg_mem' := by
    rintro ⟨x₀, x₁, x₂⟩ ⟨hA, hC, hB⟩
    dsimp at *
    refine ⟨?_, ?_, ?_⟩
    · rw [show (-x₁) - (-x₀) = -(x₁ - x₀) by ring]; exact dvd_neg.mpr hA
    · rw [show (-x₂) - (-x₀) = -(x₂ - x₀) by ring]; exact dvd_neg.mpr hC
    · rw [show (-x₂) - (-x₁) = -(x₂ - x₁) by ring]; exact dvd_neg.mpr hB
  mul_mem' := by
    rintro ⟨x₀, x₁, x₂⟩ ⟨y₀, y₁, y₂⟩ ⟨hA₁, hC₁, hB₁⟩ ⟨hA₂, hC₂, hB₂⟩
    dsimp at *
    refine ⟨?_, ?_, ?_⟩
    · rw [show x₁ * y₁ - x₀ * y₀ = x₁ * (y₁ - y₀) + (x₁ - x₀) * y₀ by ring]
      exact dvd_add (dvd_mul_of_dvd_right hA₂ _) (dvd_mul_of_dvd_left hA₁ _)
    · rw [show x₂ * y₂ - x₀ * y₀ = x₂ * (y₂ - y₀) + (x₂ - x₀) * y₀ by ring]
      exact dvd_add (dvd_mul_of_dvd_right hC₂ _) (dvd_mul_of_dvd_left hC₁ _)
    · rw [show x₂ * y₂ - x₁ * y₁ = x₂ * (y₂ - y₁) + (x₂ - x₁) * y₁ by ring]
      exact dvd_add (dvd_mul_of_dvd_right hB₂ _) (dvd_mul_of_dvd_left hB₁ _)

lemma mem_congruenceTripleSubring {A B C : ℕ} {w : ℤ × ℤ × ℤ} :
    w ∈ congruenceTripleSubring A B C ↔
      (A : ℤ) ∣ (w.2.1 - w.1) ∧ (C : ℤ) ∣ (w.2.2 - w.1) ∧ (B : ℤ) ∣ (w.2.2 - w.2.1) :=
  Iff.rfl

lemma congruenceTripleSubring_anti {A₁ B₁ C₁ A₂ B₂ C₂ : ℕ}
    (hA : A₂ ∣ A₁) (hB : B₂ ∣ B₁) (hC : C₂ ∣ C₁) :
    congruenceTripleSubring A₁ B₁ C₁ ≤ congruenceTripleSubring A₂ B₂ C₂ := by
  intro w ⟨hwA, hwC, hwB⟩
  exact ⟨(Int.natCast_dvd_natCast.mpr hA).trans hwA,
    (Int.natCast_dvd_natCast.mpr hC).trans hwC,
    (Int.natCast_dvd_natCast.mpr hB).trans hwB⟩

/-- **Four-Generator Basis Criterion for `congruenceTripleSubring A B C`:**
When `B.Coprime C`, any subring `S : Subring (ℤ × ℤ × ℤ)` containing
`(0, A * B, 0)`, `(0, 0, B * C)`, and `(0, A * C, A * C)` (together with `1 = (1, 1, 1) ∈ S`)
contains `congruenceTripleSubring A B C`. -/
theorem congruenceTripleSubring_le_of_gens_mem {A B C : ℕ} (hBC : B.Coprime C)
    {S : Subring (ℤ × ℤ × ℤ)}
    (hgAB : ((0 : ℤ), ((A * B : ℕ) : ℤ), (0 : ℤ)) ∈ S)
    (hgBC : ((0 : ℤ), (0 : ℤ), ((B * C : ℕ) : ℤ)) ∈ S)
    (hgAC : ((0 : ℤ), ((A * C : ℕ) : ℤ), ((A * C : ℕ) : ℤ)) ∈ S) :
    congruenceTripleSubring A B C ≤ S := by
  rintro ⟨w₀, w₁, w₂⟩ ⟨⟨u', hu'⟩, ⟨v', hv'⟩, hB_dvd⟩
  dsimp at hu' hv' hB_dvd
  have hBC_bez : (1 : ℤ) = (B : ℤ) * B.gcdA C + (C : ℤ) * B.gcdB C := by
    have h := Nat.gcd_eq_gcd_ab B C
    rwa [hBC.gcd_eq_one, Nat.cast_one] at h
  let k₃ : ℤ := u' * B.gcdB C
  let k₁ : ℤ := u' * B.gcdA C
  have hu'_eq : u' = k₁ * (B : ℤ) + k₃ * (C : ℤ) := by
    dsimp [k₁, k₃]
    linear_combination u' * hBC_bez
  have hB_v : (B : ℤ) ∣ (v' - k₃ * (A : ℤ)) := by
    have hcop_BC : IsCoprime (B : ℤ) (C : ℤ) := hBC.isCoprime
    apply hcop_BC.dvd_of_dvd_mul_left
    have hvu : w₂ - w₁ = (C : ℤ) * v' - (A : ℤ) * u' := by linarith
    rw [hvu, hu'_eq] at hB_dvd
    have hrew : (C : ℤ) * (v' - k₃ * (A : ℤ)) =
        ((C : ℤ) * v' - (A : ℤ) * (k₁ * (B : ℤ) + k₃ * (C : ℤ))) +
          (B : ℤ) * ((A : ℤ) * k₁) := by ring
    rw [hrew]
    exact dvd_add hB_dvd (dvd_mul_right (B : ℤ) _)
  obtain ⟨k₂, hk₂⟩ := hB_v
  have hv'_eq : v' = k₂ * (B : ℤ) + k₃ * (A : ℤ) := by linarith
  have hw_decomp : (w₀, w₁, w₂) =
      w₀ • (1 : ℤ × ℤ × ℤ) +
        k₁ • ((0 : ℤ), ((A * B : ℕ) : ℤ), (0 : ℤ)) +
        k₂ • ((0 : ℤ), (0 : ℤ), ((B * C : ℕ) : ℤ)) +
        k₃ • ((0 : ℤ), ((A * C : ℕ) : ℤ), ((A * C : ℕ) : ℤ)) := by
    ext
    · simp
    · simp; rw [hu'_eq] at hu'; linear_combination hu'
    · simp; rw [hv'_eq] at hv'; linear_combination hv'
  rw [hw_decomp]
  refine S.add_mem (S.add_mem (S.add_mem ?_ ?_) ?_) ?_
  · exact S.toAddSubgroup.zsmul_mem S.one_mem w₀
  · exact S.toAddSubgroup.zsmul_mem hgAB k₁
  · exact S.toAddSubgroup.zsmul_mem hgBC k₂
  · exact S.toAddSubgroup.zsmul_mem hgAC k₃

/-- Exact subring generation of `congruenceTripleSubring A B C` when `B.Coprime C`. -/
theorem congruenceTripleSubring_eq_closure_gens {A B C : ℕ} (hBC : B.Coprime C) :
    congruenceTripleSubring A B C =
      Subring.closure {((0 : ℤ), ((A * B : ℕ) : ℤ), (0 : ℤ)),
        ((0 : ℤ), (0 : ℤ), ((B * C : ℕ) : ℤ)),
        ((0 : ℤ), ((A * C : ℕ) : ℤ), ((A * C : ℕ) : ℤ))} := by
  apply le_antisymm
  · refine congruenceTripleSubring_le_of_gens_mem hBC ?_ ?_ ?_
    · exact Subring.subset_closure (by simp)
    · exact Subring.subset_closure (by simp)
    · exact Subring.subset_closure (by simp)
  · rw [Subring.closure_le]
    rintro w (rfl | rfl | rfl)
    · refine ⟨⟨(B : ℤ), by push_cast; ring⟩, ⟨0, by simp⟩, ⟨-(A : ℤ), by push_cast; ring⟩⟩
    · refine ⟨⟨0, by simp⟩, ⟨(B : ℤ), by push_cast; ring⟩, ⟨(C : ℤ), by push_cast; ring⟩⟩
    · refine ⟨⟨(C : ℤ), by push_cast; ring⟩, ⟨(A : ℤ), by push_cast; ring⟩, ⟨0, by simp⟩⟩

/-- **Exact CRT Additive Index Formula:**
For pairwise coprime positive integers `A, B, C`,
`(congruenceTripleSubring A B C).toAddSubgroup.index = A * B * C`. -/
theorem congruenceTripleSubring_index {A B C : ℕ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hAC : A.Coprime C) (hBC : B.Coprime C) :
    (congruenceTripleSubring A B C).toAddSubgroup.index = A * B * C := by
  have : NeZero A := ⟨hA.ne'⟩
  have : NeZero B := ⟨hB.ne'⟩
  have : NeZero C := ⟨hC.ne'⟩
  let Φ : (ℤ × ℤ × ℤ) →+ (ZMod A × ZMod B × ZMod C) :=
    { toFun := fun w ↦
        (((w.2.1 - w.1 : ℤ) : ZMod A),
          ((w.2.2 - w.2.1 : ℤ) : ZMod B),
          ((w.2.2 - w.1 : ℤ) : ZMod C))
      map_zero' := by simp
      map_add' := fun x y ↦ by
        ext <;> dsimp <;> push_cast <;> ring }
  have hker : Φ.ker = (congruenceTripleSubring A B C).toAddSubgroup := by
    ext w
    rw [AddMonoidHom.mem_ker, Subring.mem_toAddSubgroup, mem_congruenceTripleSubring]
    dsimp [Φ]
    rw [Prod.ext_iff, Prod.ext_iff]
    dsimp
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
    tauto
  have hsurj : Function.Surjective Φ := by
    rintro ⟨rA, rB, rC⟩
    have hAC_bez : (1 : ℤ) = (A : ℤ) * A.gcdA C + (C : ℤ) * A.gcdB C := by
      have h := Nat.gcd_eq_gcd_ab A C
      rwa [hAC.gcd_eq_one, Nat.cast_one] at h
    have hBC_bez : (1 : ℤ) = (B : ℤ) * B.gcdA C + (C : ℤ) * B.gcdB C := by
      have h := Nat.gcd_eq_gcd_ab B C
      rwa [hBC.gcd_eq_one, Nat.cast_one] at h
    let d₁ : ℤ := (rC.val : ℤ) * ((A : ℤ) * A.gcdA C) + (rA.val : ℤ) * ((C : ℤ) * A.gcdB C)
    let d₂ : ℤ := (rB.val : ℤ) * ((C : ℤ) * B.gcdB C)
    refine ⟨((0 : ℤ), d₁, d₁ + d₂), ?_⟩
    dsimp [Φ]
    ext
    · dsimp [d₁]
      have h1 : (1 : ZMod A) = (C : ZMod A) * (A.gcdB C : ZMod A) := by
        have hc := congrArg (Int.cast : ℤ → ZMod A) hAC_bez
        push_cast at hc
        rw [ZMod.natCast_self, zero_mul, zero_add] at hc
        exact hc
      push_cast
      rw [ZMod.natCast_self, zero_mul, mul_zero, zero_add, sub_zero, ← h1, mul_one,
        ZMod.natCast_zmod_val]
    · dsimp [d₂]
      rw [add_sub_cancel_left]
      have h1 : (1 : ZMod B) = (C : ZMod B) * (B.gcdB C : ZMod B) := by
        have hc := congrArg (Int.cast : ℤ → ZMod B) hBC_bez
        push_cast at hc
        rw [ZMod.natCast_self, zero_mul, zero_add] at hc
        exact hc
      push_cast
      rw [← h1, mul_one, ZMod.natCast_zmod_val]
    · dsimp [d₁, d₂]
      have h1 : (1 : ZMod C) = (A : ZMod C) * (A.gcdA C : ZMod C) := by
        have hc := congrArg (Int.cast : ℤ → ZMod C) hAC_bez
        push_cast at hc
        rw [ZMod.natCast_self, zero_mul, add_zero] at hc
        exact hc
      push_cast
      rw [ZMod.natCast_self]
      simp only [zero_mul, mul_zero, add_zero, sub_zero]
      rw [← h1, mul_one, ZMod.natCast_zmod_val]
  rw [← hker, AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr hsurj, AddSubgroup.card_top,
    Nat.card_prod, Nat.card_prod, Nat.card_zmod, Nat.card_zmod, Nat.card_zmod, mul_assoc]

lemma finset_gcd_eq_linear_comb_local (S : Finset ℕ) (w : ℕ → ℕ) :
    ∃ β : ℕ → ℤ, (∑ p ∈ S, (w p : ℤ) * β p) = ((S.gcd w : ℕ) : ℤ) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ 0, by simp⟩
  | @insert q s hqs ih =>
    obtain ⟨β₀, hβ₀⟩ := ih
    let g_s : ℕ := s.gcd w
    have hbez : ((Nat.gcd (w q) g_s : ℕ) : ℤ) =
        (w q : ℤ) * (w q).gcdA g_s + (g_s : ℤ) * (w q).gcdB g_s :=
      Nat.gcd_eq_gcd_ab (w q) g_s
    refine ⟨fun p ↦ if p = q then (w q).gcdA g_s else (w q).gcdB g_s * β₀ p, ?_⟩
    rw [sum_insert hqs]
    simp only [↓reduceIte]
    have hrest :
        (∑ p ∈ s, (w p : ℤ) * (if p = q then (w q).gcdA g_s else (w q).gcdB g_s * β₀ p)) =
          (w q).gcdB g_s * (∑ p ∈ s, (w p : ℤ) * β₀ p) := by
      rw [mul_sum]
      refine sum_congr rfl fun p hp ↦ ?_
      have hne : p ≠ q := fun h ↦ hqs (h ▸ hp)
      simp only [hne, ↓reduceIte]
      ring
    rw [hrest, hβ₀]
    have hgcd_ins : (insert q s).gcd w = Nat.gcd (w q) g_s := Finset.gcd_insert
    rw [hgcd_ins, hbez]
    ring

lemma primeFactors_gcd_div_eq_stripMult_one {N : ℕ} (hN : 2 ≤ N) :
    N.primeFactors.gcd (fun p ↦ N / p) = stripMult 1 N := by
  have hN_ne : N ≠ 0 := by omega
  obtain ⟨p₀, hp₀_prime, hp₀_dvd⟩ := Nat.exists_prime_and_dvd (by omega : N ≠ 1)
  have hp₀_mem : p₀ ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hp₀_prime, hp₀_dvd, hN_ne⟩
  have hdiv_p₀_ne : N / p₀ ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (by omega) hp₀_dvd) hp₀_prime.pos).ne'
  have hg_dvd_p₀ : N.primeFactors.gcd (fun p ↦ N / p) ∣ (N / p₀) := Finset.gcd_dvd hp₀_mem
  have hg_ne : N.primeFactors.gcd (fun p ↦ N / p) ≠ 0 :=
    fun h0 ↦ hdiv_p₀_ne (zero_dvd_iff.mp (h0 ▸ hg_dvd_p₀))
  have hS_ne : stripMult 1 N ≠ 0 := (stripMult_pos 1 N).ne'
  apply Nat.dvd_antisymm
  · rw [← Nat.factorization_le_iff_dvd hg_ne hS_ne]
    intro q
    rw [factorization_stripMult hN_ne q]
    by_cases hq_mem : q ∈ N.primeFactors
    · obtain ⟨hq_prime, hq_dvd, _⟩ := Nat.mem_primeFactors.mp hq_mem
      have hNq_ne : N / q ≠ 0 :=
        (Nat.div_pos (Nat.le_of_dvd (by omega) hq_dvd) hq_prime.pos).ne'
      have hg_dvd_q : N.primeFactors.gcd (fun p ↦ N / p) ∣ (N / q) := Finset.gcd_dvd hq_mem
      have hle := (Nat.factorization_le_iff_dvd hg_ne hNq_ne).mpr hg_dvd_q q
      have hmul : (N / q) * q = N := Nat.div_mul_cancel hq_dvd
      have h1 := congrFun (congrArg DFunLike.coe (Nat.factorization_mul hNq_ne hq_prime.ne_zero)) q
      rw [hmul] at h1
      dsimp at h1
      rw [hq_prime.factorization_self] at h1
      omega
    · have hg_dvd_N : N.primeFactors.gcd (fun p ↦ N / p) ∣ N :=
        hg_dvd_p₀.trans ⟨p₀, (Nat.div_mul_cancel hp₀_dvd).symm⟩
      have hle := (Nat.factorization_le_iff_dvd hg_ne hN_ne).mpr hg_dvd_N q
      have hf0 : N.factorization q = 0 := by
        by_contra hne0
        exact hq_mem (Finsupp.mem_support_iff.mpr hne0)
      omega
  · refine Finset.dvd_gcd fun p hp ↦ ?_
    obtain ⟨hp_prime, hp_dvd, _⟩ := Nat.mem_primeFactors.mp hp
    have hNp_ne : N / p ≠ 0 :=
      (Nat.div_pos (Nat.le_of_dvd (by omega) hp_dvd) hp_prime.pos).ne'
    rw [← Nat.factorization_le_iff_dvd hS_ne hNp_ne]
    intro q
    rw [factorization_stripMult hN_ne q]
    have hmul : (N / p) * p = N := Nat.div_mul_cancel hp_dvd
    have h1 := congrFun (congrArg DFunLike.coe (Nat.factorization_mul hNp_ne hp_prime.ne_zero)) q
    rw [hmul] at h1
    dsimp at h1
    by_cases hq_prime : q.Prime
    · by_cases hqp : q = p
      · subst hqp
        rw [hq_prime.factorization_self] at h1
        omega
      · have hnd : ¬ q ∣ p := fun h ↦ by
          rcases hp_prime.eq_one_or_self_of_dvd q h with h1' | h2'
          · exact hq_prime.ne_one h1'
          · exact hqp h2'
        rw [Nat.factorization_eq_zero_of_not_dvd hnd, add_zero] at h1
        omega
    · rw [Nat.factorization_eq_zero_of_not_prime N hq_prime, Nat.zero_sub]
      exact Nat.zero_le _

lemma stripMult_one_dvd_buiumDeriv_sub {p M : ℕ} (hp : p.Prime) (hM : M ≠ 0) {x y : ℤ}
    (hxy : (M : ℤ) ∣ (x - y)) :
    ((stripMult 1 M : ℕ) : ℤ) ∣ (buiumDeriv p x - buiumDeriv p y) := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases heq : x = y
  · subst heq; simp
  · have hsub_ne : x - y ≠ 0 := sub_ne_zero.mpr heq
    have hbn_dvd : stripMult 1 M ∣ (buiumDeriv p x - buiumDeriv p y).natAbs := by
      by_cases hbn0 : (buiumDeriv p x - buiumDeriv p y).natAbs = 0
      · rw [hbn0]; exact dvd_zero _
      · rw [← Nat.factorization_le_iff_dvd (stripMult_pos 1 M).ne' hbn0]
        intro q
        rw [factorization_stripMult hM q]
        by_cases hq : q.Prime
        · have : Fact q.Prime := ⟨hq⟩
          have hqM_nat : q ^ (M.factorization q) ∣ M := Nat.ordProj_dvd M q
          have hqM_int : (q : ℤ) ^ (M.factorization q) ∣ (x - y) := by
            rw [← Nat.cast_pow]
            exact (Int.natCast_dvd_natCast.mpr hqM_nat).trans hxy
          by_cases hqp : q = p
          · subst hqp
            by_cases hMq0 : M.factorization q = 0
            · omega
            · have hge1 : 1 ≤ M.factorization q := Nat.pos_of_ne_zero hMq0
              have hd1 := buiumDeriv_jet_self q hge1 hqM_int
              exact (hq.pow_dvd_iff_le_factorization hbn0).mp (int_pow_dvd_iff_natAbs.mp hd1)
          · have hd2 := buiumDeriv_jet_ne (Ne.symm hqp) (M.factorization q) hqM_int
            have hle := (hq.pow_dvd_iff_le_factorization hbn0).mp (int_pow_dvd_iff_natAbs.mp hd2)
            omega
        · rw [Nat.factorization_eq_zero_of_not_prime M hq]
          exact Nat.zero_le _
    exact Int.natCast_dvd.mpr hbn_dvd

lemma embed_stripMult_one_mem_step {S : Subring (ℤ × ℤ × ℤ)}
    (ι : ℤ →+ (ℤ × ℤ × ℤ))
    (hι_buium : ∀ p : ℕ, p.Prime → ∀ z : ℤ, coordBuium p (ι z) = ι (buiumDeriv p z))
    {N : ℕ} (hN_pos : 0 < N) (hmem : ι (N : ℤ) ∈ S) :
    ι ((stripMult 1 N : ℕ) : ℤ) ∈
      Subring.closure ((S : Set (ℤ × ℤ × ℤ)) ∪
        {z | ∃ p : ℕ, p.Prime ∧ ∃ w ∈ S, z = coordBuium p w}) := by
  let S' := Subring.closure ((S : Set (ℤ × ℤ × ℤ)) ∪
    {z | ∃ p : ℕ, p.Prime ∧ ∃ w ∈ S, z = coordBuium p w})
  have hN_S' : ι (N : ℤ) ∈ S' := Subring.subset_closure (Or.inl hmem)
  by_cases hN1 : N = 1
  · subst hN1
    have h1 : stripMult 1 1 = 1 := by simp [stripMult]
    rw [h1]
    exact hN_S'
  · have hN2 : 2 ≤ N := by omega
    have hdiv_mem : ∀ p ∈ N.primeFactors, ι ((N / p : ℕ) : ℤ) ∈ S' := by
      intro p hp
      obtain ⟨hp_prime, hp_dvd, _⟩ := Nat.mem_primeFactors.mp hp
      have hbuium_S' : ι (buiumDeriv p (N : ℤ)) ∈ S' := by
        rw [← hι_buium p hp_prime (N : ℤ)]
        exact Subring.subset_closure (Or.inr ⟨p, hp_prime, ι (N : ℤ), hmem, rfl⟩)
      have hN_int_ne : (N : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
      have hp_int_dvd : (p : ℤ) ∣ (N : ℤ) := Int.natCast_dvd_natCast.mpr hp_dvd
      have hgcd := int_gcd_self_buiumDeriv hp_prime hN_int_ne hp_int_dvd
      rw [Int.natAbs_natCast] at hgcd
      have hbez := Int.gcd_eq_gcd_ab (N : ℤ) (buiumDeriv p (N : ℤ))
      rw [hgcd] at hbez
      have hmap : ι ((N / p : ℕ) : ℤ) =
          ((N : ℤ).gcdA (buiumDeriv p (N : ℤ))) • ι (N : ℤ) +
            ((N : ℤ).gcdB (buiumDeriv p (N : ℤ))) • ι (buiumDeriv p (N : ℤ)) := by
        rw [hbez, map_add, mul_comm (N : ℤ), mul_comm (buiumDeriv p (N : ℤ)),
          ← smul_eq_mul, ← smul_eq_mul, map_zsmul, map_zsmul]
      rw [hmap]
      exact S'.add_mem (S'.toAddSubgroup.zsmul_mem hN_S' _)
        (S'.toAddSubgroup.zsmul_mem hbuium_S' _)
    obtain ⟨β, hβ⟩ := finset_gcd_eq_linear_comb_local N.primeFactors (fun p ↦ N / p)
    rw [primeFactors_gcd_div_eq_stripMult_one hN2] at hβ
    have hsum_eq : ι ((stripMult 1 N : ℕ) : ℤ) =
        ∑ p ∈ N.primeFactors, (β p) • ι ((N / p : ℕ) : ℤ) := by
      rw [← hβ, map_sum]
      refine sum_congr rfl fun p _ ↦ ?_
      rw [mul_comm, ← smul_eq_mul, map_zsmul]
    rw [hsum_eq]
    exact S'.toAddSubgroup.sum_mem fun p hp ↦ S'.toAddSubgroup.zsmul_mem (hdiv_mem p hp) (β p)

/-- Base level `m = 0`: for every primitive positive triple `a + b = c`,
`frobeniusTowerSubring (a : ℤ) (c : ℤ) 0 = congruenceTripleSubring a b c`. -/
theorem frobeniusTowerSubring_zero {a b c : ℕ}
    (_ha : 0 < a) (_hb : 0 < b) (hab : a.Coprime b) (hs : a + b = c) :
    frobeniusTowerSubring (a : ℤ) (c : ℤ) 0 = congruenceTripleSubring a b c := by
  have hbc : b.Coprime c := by rw [← hs, add_comm]; exact Nat.coprime_self_add_right.mpr hab.symm
  have hs_int : (a : ℤ) + (b : ℤ) = (c : ℤ) := by exact_mod_cast hs
  unfold frobeniusTowerSubring
  apply le_antisymm
  · rw [Subring.closure_le]
    rintro w rfl
    refine ⟨⟨1, by simp⟩, ⟨1, by simp⟩, ⟨1, by dsimp; linarith⟩⟩
  · let A₀ := Subring.closure {((0 : ℤ), (a : ℤ), (c : ℤ))}
    let x : ℤ × ℤ × ℤ := ((0 : ℤ), (a : ℤ), (c : ℤ))
    have hx : x ∈ A₀ := Subring.subset_closure (Set.mem_singleton x)
    have h1 : (1 : ℤ × ℤ × ℤ) ∈ A₀ := A₀.one_mem
    refine congruenceTripleSubring_le_of_gens_mem hbc ?_ ?_ ?_
    · have h_ab : ((0 : ℤ), ((a * b : ℕ) : ℤ), (0 : ℤ)) =
          -(x * (x - (c : ℤ) • (1 : ℤ × ℤ × ℤ))) := by
        ext
        · simp [x]
        · simp [x]; rw [← hs_int]; ring
        · simp [x]
      rw [h_ab]
      exact A₀.neg_mem (A₀.mul_mem hx (A₀.sub_mem hx (A₀.toAddSubgroup.zsmul_mem h1 _)))
    · have h_bc : ((0 : ℤ), (0 : ℤ), ((b * c : ℕ) : ℤ)) =
          x * (x - (a : ℤ) • (1 : ℤ × ℤ × ℤ)) := by
        ext
        · simp [x]
        · simp [x]
        · simp [x]; rw [← hs_int]; ring
      rw [h_bc]
      exact A₀.mul_mem hx (A₀.sub_mem hx (A₀.toAddSubgroup.zsmul_mem h1 _))
    · have h_ac : ((0 : ℤ), ((a * c : ℕ) : ℤ), ((a * c : ℕ) : ℤ)) =
          ((a : ℤ) * (c : ℤ)) • (1 : ℤ × ℤ × ℤ) -
            (x - (a : ℤ) • (1 : ℤ × ℤ × ℤ)) * (x - (c : ℤ) • (1 : ℤ × ℤ × ℤ)) := by
        ext
        · simp [x]
        · simp [x]
        · simp [x]
      rw [h_ac]
      exact A₀.sub_mem (A₀.toAddSubgroup.zsmul_mem h1 _)
        (A₀.mul_mem (A₀.sub_mem hx (A₀.toAddSubgroup.zsmul_mem h1 _))
          (A₀.sub_mem hx (A₀.toAddSubgroup.zsmul_mem h1 _)))

/-- **Exact Coordinatewise Frobenius Subring Tower Characterization (`Arithmetic-disks` §3):**
For every primitive positive triple `a + b = c` and every level `m : ℕ`,
`frobeniusTowerSubring (a : ℤ) (c : ℤ) m =
  congruenceTripleSubring (stripMult m a) (stripMult m b) (stripMult m c)`. -/
theorem frobeniusTowerSubring_eq_congruenceTripleSubring {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (hs : a + b = c) (m : ℕ) :
    frobeniusTowerSubring (a : ℤ) (c : ℤ) m =
      congruenceTripleSubring (stripMult m a) (stripMult m b) (stripMult m c) := by
  have hc : 0 < c := by omega
  have hac : a.Coprime c := by rw [← hs]; exact Nat.coprime_self_add_right.mpr hab
  have hbc : b.Coprime c := by rw [← hs, add_comm]; exact Nat.coprime_self_add_right.mpr hab.symm
  induction m with
  | zero =>
    rw [stripMult_zero ha.ne', stripMult_zero hb.ne', stripMult_zero hc.ne']
    exact frobeniusTowerSubring_zero ha hb hab hs
  | succ m ih =>
    let A := stripMult m a
    let B := stripMult m b
    let C := stripMult m c
    have hA_pos : 0 < A := stripMult_pos m a
    have hB_pos : 0 < B := stripMult_pos m b
    have hC_pos : 0 < C := stripMult_pos m c
    have hAB_cop : A.Coprime B :=
      hab.coprime_dvd_left (stripMult_dvd_self m a) |>.coprime_dvd_right (stripMult_dvd_self m b)
    have hAC_cop : A.Coprime C :=
      hac.coprime_dvd_left (stripMult_dvd_self m a) |>.coprime_dvd_right (stripMult_dvd_self m c)
    have hBC_cop : B.Coprime C :=
      hbc.coprime_dvd_left (stripMult_dvd_self m b) |>.coprime_dvd_right (stripMult_dvd_self m c)
    let A' := stripMult (m + 1) a
    let B' := stripMult (m + 1) b
    let C' := stripMult (m + 1) c
    have hA'_eq : A' = stripMult 1 A := stripMult_add m 1 ha.ne'
    have hB'_eq : B' = stripMult 1 B := stripMult_add m 1 hb.ne'
    have hC'_eq : C' = stripMult 1 C := stripMult_add m 1 hc.ne'
    have hB'C'_cop : B'.Coprime C' :=
      hbc.coprime_dvd_left (stripMult_dvd_self (m + 1) b)
        |>.coprime_dvd_right (stripMult_dvd_self (m + 1) c)
    change Subring.closure
      ((frobeniusTowerSubring (a : ℤ) (c : ℤ) m : Set (ℤ × ℤ × ℤ)) ∪
        {z | ∃ p : ℕ, p.Prime ∧ ∃ w ∈ frobeniusTowerSubring (a : ℤ) (c : ℤ) m,
          z = coordBuium p w}) = congruenceTripleSubring A' B' C'
    rw [ih]
    change Subring.closure
      ((congruenceTripleSubring A B C : Set (ℤ × ℤ × ℤ)) ∪
        {z | ∃ p : ℕ, p.Prime ∧ ∃ w ∈ congruenceTripleSubring A B C, z = coordBuium p w}) =
      congruenceTripleSubring A' B' C'
    apply le_antisymm
    · rw [Subring.closure_le]
      rintro z (hz_mem | ⟨p, hp, w, ⟨hwA, hwC, hwB⟩, rfl⟩)
      · exact congruenceTripleSubring_anti
          (hA'_eq ▸ stripMult_dvd_self 1 A)
          (hB'_eq ▸ stripMult_dvd_self 1 B)
          (hC'_eq ▸ stripMult_dvd_self 1 C) hz_mem
      · refine ⟨?_, ?_, ?_⟩
        · rw [hA'_eq]; exact stripMult_one_dvd_buiumDeriv_sub hp hA_pos.ne' hwA
        · rw [hC'_eq]; exact stripMult_one_dvd_buiumDeriv_sub hp hC_pos.ne' hwC
        · rw [hB'_eq]; exact stripMult_one_dvd_buiumDeriv_sub hp hB_pos.ne' hwB
    · refine congruenceTripleSubring_le_of_gens_mem hB'C'_cop ?_ ?_ ?_
      · let ι₁ : ℤ →+ (ℤ × ℤ × ℤ) :=
          { toFun := fun z ↦ (0, z, 0)
            map_zero' := rfl
            map_add' := fun x y ↦ by ext <;> simp }
        have h1 : A' * B' = stripMult 1 (A * B) := by
          rw [hA'_eq, hB'_eq, ← stripMult_mul_of_coprime 1 hA_pos.ne' hB_pos.ne' hAB_cop]
        rw [h1]
        refine embed_stripMult_one_mem_step ι₁
          (fun p hp z ↦ by dsimp [ι₁, coordBuium]; rw [buiumDeriv_zero hp])
          (Nat.mul_pos hA_pos hB_pos) ?_
        dsimp [ι₁]
        exact ⟨⟨(B : ℤ), by push_cast; ring⟩, ⟨0, by simp⟩, ⟨-(A : ℤ), by push_cast; ring⟩⟩
      · let ι₂ : ℤ →+ (ℤ × ℤ × ℤ) :=
          { toFun := fun z ↦ (0, 0, z)
            map_zero' := rfl
            map_add' := fun x y ↦ by ext <;> simp }
        have h2 : B' * C' = stripMult 1 (B * C) := by
          rw [hB'_eq, hC'_eq, ← stripMult_mul_of_coprime 1 hB_pos.ne' hC_pos.ne' hBC_cop]
        rw [h2]
        refine embed_stripMult_one_mem_step ι₂
          (fun p hp z ↦ by dsimp [ι₂, coordBuium]; rw [buiumDeriv_zero hp])
          (Nat.mul_pos hB_pos hC_pos) ?_
        dsimp [ι₂]
        exact ⟨⟨0, by simp⟩, ⟨(B : ℤ), by push_cast; ring⟩, ⟨(C : ℤ), by push_cast; ring⟩⟩
      · let ι₃ : ℤ →+ (ℤ × ℤ × ℤ) :=
          { toFun := fun z ↦ (0, z, z)
            map_zero' := rfl
            map_add' := fun x y ↦ by ext <;> simp }
        have h3 : A' * C' = stripMult 1 (A * C) := by
          rw [hA'_eq, hC'_eq, ← stripMult_mul_of_coprime 1 hA_pos.ne' hC_pos.ne' hAC_cop]
        change ι₃ ((A' * C' : ℕ) : ℤ) ∈ _
        rw [h3]
        refine embed_stripMult_one_mem_step ι₃
          (fun p hp z ↦ by dsimp [ι₃, coordBuium]; rw [buiumDeriv_zero hp])
          (Nat.mul_pos hA_pos hC_pos) ?_
        dsimp [ι₃]
        exact ⟨⟨(C : ℤ), by push_cast; ring⟩, ⟨(A : ℤ), by push_cast; ring⟩, ⟨0, by simp⟩⟩

/-- **Exact Additive Subgroup Index of `A_m(0, a, c)` (`Arithmetic-disks` §3):**
For every primitive positive triple `a + b = c` and every `m : ℕ`,
`(frobeniusTowerSubring (a : ℤ) (c : ℤ) m).toAddSubgroup.index = stripMult m (a * b * c)`. -/
theorem frobeniusTowerSubring_index {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (hs : a + b = c) (m : ℕ) :
    (frobeniusTowerSubring (a : ℤ) (c : ℤ) m).toAddSubgroup.index = stripMult m (a * b * c) := by
  have hc : 0 < c := by omega
  have hac : a.Coprime c := by rw [← hs]; exact Nat.coprime_self_add_right.mpr hab
  have hbc : b.Coprime c := by rw [← hs, add_comm]; exact Nat.coprime_self_add_right.mpr hab.symm
  rw [frobeniusTowerSubring_eq_congruenceTripleSubring ha hb hab hs m]
  have hAC_cop : (stripMult m a).Coprime (stripMult m c) :=
    hac.coprime_dvd_left (stripMult_dvd_self m a) |>.coprime_dvd_right (stripMult_dvd_self m c)
  have hBC_cop : (stripMult m b).Coprime (stripMult m c) :=
    hbc.coprime_dvd_left (stripMult_dvd_self m b) |>.coprime_dvd_right (stripMult_dvd_self m c)
  rw [congruenceTripleSubring_index (stripMult_pos m a) (stripMult_pos m b) (stripMult_pos m c)
    hAC_cop hBC_cop]
  rw [← stripMult_mul_of_coprime m ha.ne' hb.ne' hab,
    ← stripMult_mul_of_coprime m (mul_ne_zero ha.ne' hb.ne') hc.ne' (hac.mul_left hbc)]

/-- At `m = 0`, the subring `A_0(0, a, c)` has additive index `a * b * c` in `ℤ³`. -/
theorem frobeniusTowerSubring_index_zero {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (hs : a + b = c) :
    (frobeniusTowerSubring (a : ℤ) (c : ℤ) 0).toAddSubgroup.index = a * b * c := by
  have hc : 0 < c := by omega
  rw [frobeniusTowerSubring_index ha hb hab hs 0,
    stripMult_zero (mul_ne_zero (mul_ne_zero ha.ne' hb.ne') hc.ne')]

/-- At `m = 1`, the first Frobenius subring `A_1(0, a, c)` has additive index
`(a * b * c) / naturalRadical (a * b * c)`. -/
theorem frobeniusTowerSubring_index_one {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (hs : a + b = c) :
    (frobeniusTowerSubring (a : ℤ) (c : ℤ) 1).toAddSubgroup.index =
      (a * b * c) / RationalAbc.naturalRadical (a * b * c) := by
  have hc : 0 < c := by omega
  rw [frobeniusTowerSubring_index ha hb hab hs 1,
    stripMult_one (mul_ne_zero (mul_ne_zero ha.ne' hb.ne') hc.ne')]

/-- **Unifying Iterated Frobenius–Wronskian & Subring Index Bridge Theorem:**
For every `1 ≤ m` and every primitive positive triple `a + b = c`, the `m`-th iterated
Frobenius–Wronskian GCD equals the additive subgroup index of `A_m(0, a, c)` in `ℤ × ℤ × ℤ`. -/
theorem iterated_frobenius_wronskian_gcd_eq_tower_index {a b c m : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (hs : a + b = c) (hm : 1 ≤ m) :
    (frobeniusTowerPairs m (a * b * c)).gcd
      (fun pr ↦ (wronskian ((buiumDeriv pr.1)^[pr.2]) (a : ℤ) (c : ℤ)).natAbs) =
        (frobeniusTowerSubring (a : ℤ) (c : ℤ) m).toAddSubgroup.index := by
  rw [iterated_frobenius_wronskian_gcd ha hb hab hs hm,
    frobeniusTowerSubring_index ha hb hab hs m]

end ArithmeticJets.IteratedFrobeniusTower
