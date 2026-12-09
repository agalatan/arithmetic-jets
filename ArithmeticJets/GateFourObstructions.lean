/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.ReduceModChar

/-!
# Gate 4: Finite-Extension Obstructions for Rational Logarithmic Derivatives

Machine-checked forms of the two extension obstructions in `docs/DerivativeCandidates.md`
("Extension obstruction for valuation-only weights" and "Testing a unit contribution").

A *logarithmic derivative* on a field `K` is a map `ℓ : K → K` with `ℓ (x * y) = ℓ x + ℓ y` for
nonzero `x, y` (`IsLogDeriv`). A place of `K` is modelled by an additive valuation
`w : AddValuation K (WithTop ℤ)` whose restriction to `ℚ` is `m · v_p` (`RestrictsTo w p m`),
where `m` is the ramification index.

1. **Eisenstein tower** (`eisenstein_logDeriv_identity`, `eisenstein_derivative_val`,
   `eisenstein_unit_cancellation`, `eisenstein_val_bound`, `prime_eq_zero_of_eisenstein_tower`,
   `rat_logDeriv_eq_zero_of_primes`, `rat_logDeriv_eq_zero_of_eisenstein_towers`): for a root
   `α` of `T^e + pT + p` with `e = p^r`, the relation `α^e = -p(1 + α)` gives
   `e · ℓ(α) = ℓ(p) + ℓ(1 + α)`. At a place where `α` is a uniformizer and `w|ℚ = e · v_p`, the
   generator `f'(α) = eα^(e-1) + p` of the local different has valuation exactly `e`. If
   `ℓ(α)` meets the budget `w(ℓ(α)) ≥ -1 - e`, then `w(ℓ(1 + α) + ℓ(p)) ≥ (r - 1)e - 1`. If
   moreover `ℓ(1 + α) = 0` (global units vanish) then `v_p(ℓ_ℚ(p)) ≥ r - 1`. A tower over all
   `r` therefore kills `ℓ_ℚ(p)`; towers at every prime kill `ℓ_ℚ` on `ℚ^×`.
2. **Unit contribution** (`unit_logDeriv_mul_derivative`): imposing `D(1 + α) = D(α)` for
   `D(x) = x ℓ(x)` forces `ℓ(1 + α) · f'(α) = -p · ℓ(p)` for every `e ≥ 1`.
3. **Sextic `T^6 + 3T + 3` and the place above `17`** (`sextic_values`,
   `sextic_scaled_identity`, `sextic_scaled_reduction`, `sextic_derivative_identity`,
   `sextic_reduction_no_root`, `sextic_place`, `sextic_forbidden_pole`): at `t = -6/5`,
   `17^(-2) f(t + 17Y) ≡ 2(5 + 2Y^2) (mod 17)` with `5 + 2Y^2` rootless in `𝔽_17`. At any place
   with `w|ℚ = v_17` and `w((5α + 6)/85) ≥ 0`, one gets `w(f'(α)) = 1`, so `ℓ(1 + α)` has a pole
   of order one whenever `17 ∤ ℓ(3)`.

The arithmetic input that such places exist (Eisenstein total ramification with
`ℤ_p[α]` the full local ring, and the Hensel lift of a root of `5 + 2Y^2` to the unramified
quadratic extension of `ℚ_17`) is classical and enters only as the hypotheses on `w`.
-/

@[expose] public section

namespace ArithmeticJets.GateFourObstructions

open Finset

/-! ## Section 1: Logarithmic Derivatives -/

/-- `ℓ` is a logarithmic derivative: `ℓ (x * y) = ℓ x + ℓ y` for nonzero `x, y`. -/
def IsLogDeriv {K : Type*} [Field K] (ℓ : K → K) : Prop :=
  ∀ x y : K, x ≠ 0 → y ≠ 0 → ℓ (x * y) = ℓ x + ℓ y

namespace IsLogDeriv

variable {K : Type*} [Field K] {ℓ : K → K}

theorem map_one (h : IsLogDeriv ℓ) : ℓ 1 = 0 := by
  have h1 := h 1 1 one_ne_zero one_ne_zero
  rw [mul_one] at h1
  linear_combination -h1

theorem map_pow (h : IsLogDeriv ℓ) {x : K} (hx : x ≠ 0) (n : ℕ) : ℓ (x ^ n) = n * ℓ x := by
  induction n with
  | zero => simp [h.map_one]
  | succ n ih =>
    rw [pow_succ, h _ _ (pow_ne_zero n hx) hx, ih]
    push_cast
    ring

theorem map_neg_one [CharZero K] (h : IsLogDeriv ℓ) : ℓ (-1) = 0 := by
  have hne : (-1 : K) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have h1 := h (-1) (-1) hne hne
  rw [neg_one_mul, neg_neg, h.map_one] at h1
  have h2 : (2 : K) * ℓ (-1) = 0 := by linear_combination -h1
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd h3 two_ne_zero
  · exact h3

theorem map_neg [CharZero K] (h : IsLogDeriv ℓ) {x : K} (hx : x ≠ 0) : ℓ (-x) = ℓ x := by
  rw [← neg_one_mul, h _ _ (neg_ne_zero.mpr one_ne_zero) hx, h.map_neg_one, zero_add]

end IsLogDeriv

/-! ## Section 2: The Eisenstein Relation `α^e = -p(1 + α)` -/

variable {K : Type*} [Field K] [CharZero K]

lemma alpha_ne_zero {p e : ℕ} (hp : p ≠ 0) (he : 1 ≤ e) {α : K}
    (hα : α ^ e = -(p : K) * (1 + α)) : α ≠ 0 := by
  rintro rfl
  rw [zero_pow (by omega)] at hα
  exact Nat.cast_ne_zero.mpr hp (by linear_combination hα)

lemma one_add_alpha_ne_zero {p e : ℕ} {α : K} (hα : α ^ e = -(p : K) * (1 + α)) :
    1 + α ≠ 0 := by
  intro h
  have hα1 : α = -1 := by linear_combination h
  rw [h, mul_zero, hα1] at hα
  exact pow_ne_zero e (neg_ne_zero.mpr one_ne_zero) hα

/-- `e · ℓ(α) = ℓ(p) + ℓ(1 + α)` for a root of `T^e + pT + p`. -/
theorem eisenstein_logDeriv_identity {ℓ : K → K} (h : IsLogDeriv ℓ) {p e : ℕ} (hp : p ≠ 0)
    (he : 1 ≤ e) {α : K} (hα : α ^ e = -(p : K) * (1 + α)) :
    (e : K) * ℓ α = ℓ (p : K) + ℓ (1 + α) := by
  have hpK : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp
  have hu := one_add_alpha_ne_zero hα
  rw [← h.map_pow (alpha_ne_zero hp he hα), hα, neg_mul, ← neg_one_mul,
    h _ _ (neg_ne_zero.mpr one_ne_zero) (mul_ne_zero hpK hu), h.map_neg_one, h _ _ hpK hu,
    zero_add]

/-- **Unit contribution:** if `D(x) = x ℓ(x)` satisfies `D(1 + α) = D(α)`, then
`ℓ(1 + α) · (e α^(e-1) + p) = -p · ℓ(p)`. -/
theorem unit_logDeriv_mul_derivative {ℓ : K → K} (h : IsLogDeriv ℓ) {p e : ℕ} (hp : p ≠ 0)
    (he : 1 ≤ e) {α : K} (hα : α ^ e = -(p : K) * (1 + α))
    (hD : (1 + α) * ℓ (1 + α) = α * ℓ α) :
    ℓ (1 + α) * ((e : K) * α ^ (e - 1) + p) = -(p : K) * ℓ (p : K) := by
  have hα0 := alpha_ne_zero hp he hα
  have h1 := eisenstein_logDeriv_identity h hp he hα
  obtain ⟨m, rfl⟩ : ∃ m, e = m + 1 := ⟨e - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  apply mul_left_cancel₀ hα0
  rw [pow_succ] at hα
  push_cast at h1 ⊢
  linear_combination ((m : K) + 1) * ℓ (1 + α) * hα - (p : K) * ((m : K) + 1) * hD -
    (p : K) * α * h1

/-- With `z = 1 + (e - 1)(1 + α)`, the identity `D(1 + α) = D(α)` forces
`z · ℓ(1 + α) = α · ℓ(p)`. -/
theorem unit_logDeriv_mul_z {ℓ : K → K} (h : IsLogDeriv ℓ) {p e : ℕ} (hp : p ≠ 0)
    (he : 1 ≤ e) {α : K} (hα : α ^ e = -(p : K) * (1 + α))
    (hD : (1 + α) * ℓ (1 + α) = α * ℓ α) :
    (1 + ((e : K) - 1) * (1 + α)) * ℓ (1 + α) = α * ℓ (p : K) := by
  have h1 := eisenstein_logDeriv_identity h hp he hα
  linear_combination (e : K) * hD + α * h1

/-- **Archimedean bound for the unit value:** at a complex embedding, if `α^e = -p(1 + α)` with
`p ≥ 2`, `e ≥ 2p`, and `M · (1 + (e - 1)(1 + α)) = α · λ`, then `‖M‖ ≤ 3‖λ‖`. -/
theorem archimedean_unit_bound {p e : ℕ} (hp : 2 ≤ p) (he : 2 * p ≤ e) {α M lam : ℂ}
    (hα : α ^ e = -(p : ℂ) * (1 + α))
    (hM : M * (1 + ((e : ℂ) - 1) * (1 + α)) = α * lam) : ‖M‖ ≤ 3 * ‖lam‖ := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have he' : 2 * (p : ℝ) ≤ e := by exact_mod_cast he
  have he1 : (3 : ℝ) ≤ (e : ℝ) - 1 := by linarith
  set u : ℂ := 1 + α with hu
  set z : ℂ := 1 + ((e : ℂ) - 1) * u with hz
  have hzu : z - 1 = ((e : ℂ) - 1) * u := by rw [hz]; ring
  have hnorm_e : ‖((e : ℂ) - 1)‖ = (e : ℝ) - 1 := by
    have hc : ((e : ℂ) - 1) = (((e : ℝ) - 1 : ℝ) : ℂ) := by push_cast; ring
    rw [hc, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hnu : ((e : ℝ) - 1) * ‖u‖ ≤ ‖z‖ + 1 := by
    rw [← hnorm_e, ← norm_mul, ← hzu]
    calc ‖z - 1‖ ≤ ‖z‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖z‖ + 1 := by rw [norm_one]
  have hαu : ‖α‖ ^ e = p * ‖u‖ := by
    have := congrArg norm hα
    rwa [norm_pow, norm_mul, norm_neg, Complex.norm_natCast] at this
  have hzre : z.re = 1 + ((e : ℝ) - 1) * u.re := by
    rw [hz]
    simp
  have hzhalf : 1 / 2 ≤ ‖z‖ := by
    by_contra hlt
    have hlt' : ‖z‖ < 1 / 2 := not_le.mp hlt
    have hre : z.re < 1 / 2 := lt_of_le_of_lt (Complex.re_le_norm z) hlt'
    have hure : u.re < 0 := by nlinarith
    have hαre : α.re < -1 := by
      have : u.re = 1 + α.re := by rw [hu]; simp
      linarith
    have hα1 : 1 < ‖α‖ := by
      have := Complex.abs_re_le_norm α
      rw [abs_of_neg (by linarith)] at this
      linarith
    have hpow : 1 < ‖α‖ ^ e := one_lt_pow₀ hα1 (by omega)
    rw [hαu] at hpow
    have hu0 : 0 ≤ ‖u‖ := norm_nonneg u
    nlinarith
  have hzpos : 0 < ‖z‖ := by linarith
  have hαle : ‖α‖ ≤ 1 + ‖u‖ := by
    have hαeq : α = u - 1 := by rw [hu]; ring
    rw [hαeq]
    calc ‖u - 1‖ ≤ ‖u‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 1 + ‖u‖ := by rw [norm_one]; ring
  have hMz : ‖M‖ * ‖z‖ = ‖α‖ * ‖lam‖ := by
    rw [← norm_mul, ← norm_mul, hM]
  have hlam0 : 0 ≤ ‖lam‖ := norm_nonneg lam
  have hM0 : 0 ≤ ‖M‖ := norm_nonneg M
  have hu3 : 3 * ‖u‖ ≤ ‖z‖ + 1 := by nlinarith [norm_nonneg u]
  have key : ‖M‖ * ‖z‖ ≤ 3 * ‖lam‖ * ‖z‖ := by
    rw [hMz]
    have : ‖α‖ ≤ 3 * ‖z‖ := by linarith
    nlinarith
  exact le_of_mul_le_mul_right key hzpos

/-- For a complex-valued logarithmic derivative, the unit value obeys
`‖ℓ(1 + α)‖ ≤ 3‖ℓ(p)‖` whenever `p ≥ 2` and `e ≥ 2p`. -/
theorem archimedean_logDeriv_unit_bound {ℓ : ℂ → ℂ} (h : IsLogDeriv ℓ) {p e : ℕ} (hp : 2 ≤ p)
    (he : 2 * p ≤ e) {α : ℂ} (hα : α ^ e = -(p : ℂ) * (1 + α))
    (hD : (1 + α) * ℓ (1 + α) = α * ℓ α) : ‖ℓ (1 + α)‖ ≤ 3 * ‖ℓ (p : ℂ)‖ :=
  archimedean_unit_bound hp he hα (by
    rw [mul_comm]
    exact unit_logDeriv_mul_z h (by omega) (by omega) hα hD)

/-! ## Section 3: Valuations and the Eisenstein Tower -/

/-- The restriction of `w` to `ℚ` is `m · v_p`. -/
def RestrictsTo (w : AddValuation K (WithTop ℤ)) (p m : ℕ) : Prop :=
  ∀ q : ℚ, q ≠ 0 → w (q : K) = (((m : ℤ) * padicValRat p q : ℤ) : WithTop ℤ)

lemma RestrictsTo.val_prime_pow {w : AddValuation K (WithTop ℤ)} {p m : ℕ} [hp : Fact p.Prime]
    (hw : RestrictsTo w p m) (r : ℕ) :
    w ((p ^ r : ℕ) : K) = (((m : ℤ) * r : ℤ) : WithTop ℤ) := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hcast : ((p ^ r : ℕ) : K) = (((p : ℚ) ^ r : ℚ) : K) := by
    rw [show (((p : ℚ) ^ r : ℚ) : K) = Rat.castHom K ((p : ℚ) ^ r) from rfl, map_pow,
      map_natCast, Nat.cast_pow]
  rw [hcast, hw _ (pow_ne_zero _ hp0), padicValRat.pow, padicValRat.self hp.out.one_lt,
    mul_one]

omit [CharZero K] in
lemma RestrictsTo.val_intCast_nonneg {w : AddValuation K (WithTop ℤ)} {p m : ℕ}
    (hw : RestrictsTo w p m) (n : ℤ) : 0 ≤ w (n : K) := by
  by_cases hn : n = 0
  · rw [hn, Int.cast_zero, AddValuation.map_zero]
    exact le_top
  · have hcast : (n : K) = ((n : ℚ) : K) := by push_cast; ring
    rw [hcast, hw _ (by exact_mod_cast hn), padicValRat.of_int]
    exact_mod_cast mul_nonneg (Int.natCast_nonneg m) (Int.natCast_nonneg _)

omit [CharZero K] in
lemma RestrictsTo.val_intCast_eq_zero {w : AddValuation K (WithTop ℤ)} {p m : ℕ}
    (hw : RestrictsTo w p m) {n : ℤ} (hn : ¬ (p : ℤ) ∣ n) :
    w (n : K) = 0 := by
  have hn0 : n ≠ 0 := by rintro rfl; exact hn (dvd_zero _)
  have hcast : (n : K) = ((n : ℚ) : K) := by push_cast; ring
  rw [hcast, hw _ (by exact_mod_cast hn0), padicValRat.of_int,
    padicValInt.eq_zero_of_not_dvd hn]
  simp

/-- At an Eisenstein place (`w α = 1`, `w|ℚ = e · v_p`, `e = p^r`, `r ≥ 1`), the generator
`f'(α) = eα^(e-1) + p` of the local different has valuation exactly `e`. -/
theorem eisenstein_derivative_val {p r : ℕ} [hp : Fact p.Prime] (hr : 1 ≤ r)
    (w : AddValuation K (WithTop ℤ)) (hw : RestrictsTo w p (p ^ r)) {α : K}
    (hwα : w α = ((1 : ℤ) : WithTop ℤ)) :
    w (((p ^ r : ℕ) : K) * α ^ (p ^ r - 1) + p) = (((p ^ r : ℕ) : ℤ) : WithTop ℤ) := by
  have he2 : 2 ≤ p ^ r := le_trans hp.out.two_le (Nat.le_self_pow (by omega) p)
  have hwp : w (p : K) = (((p ^ r : ℕ) : ℤ) : WithTop ℤ) := by
    have := hw.val_prime_pow 1
    rw [pow_one] at this
    rw [this]
    norm_num
  have hwpow : w (α ^ (p ^ r - 1)) = (((p ^ r - 1 : ℕ) : ℤ) : WithTop ℤ) := by
    rw [AddValuation.map_pow, hwα, ← WithTop.coe_nsmul, nsmul_eq_mul, mul_one]
  have hw1 : w (((p ^ r : ℕ) : K) * α ^ (p ^ r - 1)) =
      ((((p ^ r : ℕ) : ℤ) * r + ((p ^ r - 1 : ℕ) : ℤ) : ℤ) : WithTop ℤ) := by
    rw [AddValuation.map_mul, hw.val_prime_pow r, hwpow, ← WithTop.coe_add]
  have hlt : (((p ^ r : ℕ) : ℤ) : WithTop ℤ) <
      ((((p ^ r : ℕ) : ℤ) * r + ((p ^ r - 1 : ℕ) : ℤ) : ℤ) : WithTop ℤ) := by
    rw [WithTop.coe_lt_coe, Nat.cast_sub (show 1 ≤ p ^ r by omega), Nat.cast_one]
    have hr' : (1 : ℤ) ≤ r := by exact_mod_cast hr
    have he' : (2 : ℤ) ≤ ((p ^ r : ℕ) : ℤ) := by exact_mod_cast he2
    nlinarith
  rw [AddValuation.map_add_of_distinct_val, hw1, hwp]
  · exact min_eq_right hlt.le
  · rw [hw1, hwp]
    exact hlt.ne'

/-- **Unit cancellation at an Eisenstein place:** if `w(ℓ(α)) ≥ -1 - e` then
`w(ℓ(p) + ℓ(1 + α)) ≥ (r - 1)e - 1`. -/
theorem eisenstein_unit_cancellation {p r : ℕ} [hp : Fact p.Prime]
    (w : AddValuation K (WithTop ℤ)) (hw : RestrictsTo w p (p ^ r)) {α : K}
    (hα : α ^ (p ^ r) = -(p : K) * (1 + α)) {ℓ : K → K} (hℓ : IsLogDeriv ℓ)
    (hbudget : ((-1 - ((p ^ r : ℕ) : ℤ) : ℤ) : WithTop ℤ) ≤ w (ℓ α)) :
    ((((r : ℤ) - 1) * ((p ^ r : ℕ) : ℤ) - 1 : ℤ) : WithTop ℤ) ≤ w (ℓ (p : K) + ℓ (1 + α)) := by
  have he : 1 ≤ p ^ r := Nat.one_le_pow _ _ hp.out.pos
  rw [← eisenstein_logDeriv_identity hℓ hp.out.ne_zero he hα, AddValuation.map_mul,
    hw.val_prime_pow r]
  calc ((((r : ℤ) - 1) * ((p ^ r : ℕ) : ℤ) - 1 : ℤ) : WithTop ℤ)
      = ((((p ^ r : ℕ) : ℤ) * r : ℤ) : WithTop ℤ) +
          ((-1 - ((p ^ r : ℕ) : ℤ) : ℤ) : WithTop ℤ) := by
        rw [← WithTop.coe_add]
        congr 1
        ring
    _ ≤ _ := add_le_add le_rfl hbudget

/-- **Valuation bound:** with global-unit vanishing `ℓ(1 + α) = 0` and `ℓ(p) = λ ∈ ℚ^×`,
the Eisenstein place forces `v_p(λ) ≥ r - 1`. -/
theorem eisenstein_val_bound {p r : ℕ} [hp : Fact p.Prime] (hr : 1 ≤ r)
    (w : AddValuation K (WithTop ℤ)) (hw : RestrictsTo w p (p ^ r)) {α : K}
    (hα : α ^ (p ^ r) = -(p : K) * (1 + α)) {ℓ : K → K} (hℓ : IsLogDeriv ℓ)
    (hbudget : ((-1 - ((p ^ r : ℕ) : ℤ) : ℤ) : WithTop ℤ) ≤ w (ℓ α))
    (hunit : ℓ (1 + α) = 0) {lam : ℚ} (hlam : lam ≠ 0) (hagree : ℓ (p : K) = (lam : K)) :
    (r : ℤ) - 1 ≤ padicValRat p lam := by
  have h := eisenstein_unit_cancellation w hw hα hℓ hbudget
  rw [hunit, add_zero, hagree, hw lam hlam, WithTop.coe_le_coe] at h
  have he2 : (2 : ℤ) ≤ ((p ^ r : ℕ) : ℤ) := by
    have : 2 ≤ p ^ r := le_trans hp.out.two_le (Nat.le_self_pow (by omega) p)
    exact_mod_cast this
  by_contra hlt
  have hlt' : padicValRat p lam ≤ (r : ℤ) - 2 := by omega
  nlinarith

/-- A rational number whose `p`-adic valuation is at least `r - 1` for every `r ≥ 1` is zero. -/
theorem eq_zero_of_val_unbounded {p : ℕ} {lam : ℚ}
    (hbound : ∀ r : ℕ, 1 ≤ r → lam ≠ 0 → (r : ℤ) - 1 ≤ padicValRat p lam) : lam = 0 := by
  by_contra hlam
  have h := hbound ((padicValRat p lam).toNat + 2) (by omega) hlam
  have h2 := Int.self_le_toNat (padicValRat p lam)
  push_cast at h
  omega

/-- **Eisenstein tower kills a prime:** if for every `r ≥ 1` there is a field with an Eisenstein
place for `T^(p^r) + pT + p`, a logarithmic derivative extending `ℓ_ℚ`, vanishing on the unit
`1 + α` and meeting the budget `w(ℓ(α)) ≥ -1 - p^r`, then `ℓ_ℚ(p) = 0`. -/
theorem prime_eq_zero_of_eisenstein_tower {p : ℕ} [hp : Fact p.Prime] (ℓQ : ℚ → ℚ)
    (L : ℕ → Type*) [∀ r, Field (L r)] [∀ r, CharZero (L r)]
    (w : ∀ r, AddValuation (L r) (WithTop ℤ)) (α : ∀ r, L r) (ℓ : ∀ r, L r → L r)
    (hw : ∀ r, 1 ≤ r → RestrictsTo (w r) p (p ^ r))
    (hα : ∀ r, 1 ≤ r → α r ^ (p ^ r) = -(p : L r) * (1 + α r))
    (hℓ : ∀ r, IsLogDeriv (ℓ r))
    (hagree : ∀ r, ∀ q : ℚ, q ≠ 0 → ℓ r (q : L r) = (ℓQ q : L r))
    (hunit : ∀ r, 1 ≤ r → ℓ r (1 + α r) = 0)
    (hbudget : ∀ r, 1 ≤ r → ((-1 - ((p ^ r : ℕ) : ℤ) : ℤ) : WithTop ℤ) ≤ w r (ℓ r (α r))) :
    ℓQ p = 0 := by
  apply eq_zero_of_val_unbounded (p := p)
  intro r hr hlam
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hag : ℓ r (p : L r) = (ℓQ p : L r) := by
    have := hagree r p hp0
    rwa [Rat.cast_natCast] at this
  exact eisenstein_val_bound hr (w r) (hw r hr) (hα r hr) (hℓ r) (hbudget r hr) (hunit r hr)
    hlam hag

/-- A logarithmic derivative on `ℚ` vanishing at every prime vanishes on `ℚ^×`. -/
theorem rat_logDeriv_eq_zero_of_primes {ℓQ : ℚ → ℚ} (h : IsLogDeriv ℓQ)
    (hp : ∀ p : ℕ, p.Prime → ℓQ p = 0) : ∀ q : ℚ, q ≠ 0 → ℓQ q = 0 := by
  have hnat : ∀ n : ℕ, n ≠ 0 → ℓQ n = 0 := by
    intro n
    induction n using Nat.recOnMul with
    | zero => intro h0; exact absurd rfl h0
    | one => intro _; rw [Nat.cast_one]; exact h.map_one
    | prime p hpp => intro _; exact hp p hpp
    | mul a b iha ihb =>
      intro hab
      have ha : a ≠ 0 := fun ha ↦ hab (by rw [ha, zero_mul])
      have hb : b ≠ 0 := fun hb ↦ hab (by rw [hb, mul_zero])
      rw [Nat.cast_mul, h _ _ (by exact_mod_cast ha) (by exact_mod_cast hb), iha ha, ihb hb,
        add_zero]
  have hint : ∀ n : ℤ, n ≠ 0 → ℓQ n = 0 := by
    intro n hn
    rcases Int.natAbs_eq n with hn' | hn'
    · rw [hn', Int.cast_natCast]
      exact hnat _ (Int.natAbs_ne_zero.mpr hn)
    · rw [hn', Int.cast_neg, Int.cast_natCast,
        h.map_neg (by exact_mod_cast Int.natAbs_ne_zero.mpr hn)]
      exact hnat _ (Int.natAbs_ne_zero.mpr hn)
  intro q hq
  have hden : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
  have hnum : q.num ≠ 0 := Rat.num_ne_zero.mpr hq
  have hmul := h q q.den hq hden
  rw [Rat.mul_den_eq_num, hint _ hnum, hnat _ q.den_nz, add_zero] at hmul
  exact hmul.symm

/-- **Gate 4 extension obstruction:** a logarithmic derivative on `ℚ` that admits, at every prime
`p` and every `r ≥ 1`, the Eisenstein-tower extension data of `prime_eq_zero_of_eisenstein_tower`
vanishes on `ℚ^×`. -/
theorem rat_logDeriv_eq_zero_of_eisenstein_towers {ℓQ : ℚ → ℚ} (hQ : IsLogDeriv ℓQ)
    (L : ℕ → ℕ → Type*) [∀ p r, Field (L p r)] [∀ p r, CharZero (L p r)]
    (w : ∀ p r, AddValuation (L p r) (WithTop ℤ)) (α : ∀ p r, L p r)
    (ℓ : ∀ p r, L p r → L p r)
    (hw : ∀ p r, p.Prime → 1 ≤ r → RestrictsTo (w p r) p (p ^ r))
    (hα : ∀ p r, p.Prime → 1 ≤ r → α p r ^ (p ^ r) = -(p : L p r) * (1 + α p r))
    (hℓ : ∀ p r, IsLogDeriv (ℓ p r))
    (hagree : ∀ p r, ∀ q : ℚ, q ≠ 0 → ℓ p r (q : L p r) = (ℓQ q : L p r))
    (hunit : ∀ p r, p.Prime → 1 ≤ r → ℓ p r (1 + α p r) = 0)
    (hbudget : ∀ p r, p.Prime → 1 ≤ r →
      ((-1 - ((p ^ r : ℕ) : ℤ) : ℤ) : WithTop ℤ) ≤ w p r (ℓ p r (α p r))) :
    ∀ q : ℚ, q ≠ 0 → ℓQ q = 0 := by
  refine rat_logDeriv_eq_zero_of_primes hQ fun p hpp ↦ ?_
  have : Fact p.Prime := ⟨hpp⟩
  exact prime_eq_zero_of_eisenstein_tower ℓQ (L p) (w p) (α p) (ℓ p) (fun r hr ↦ hw p r hpp hr)
    (fun r hr ↦ hα p r hpp hr) (hℓ p) (hagree p) (fun r hr ↦ hunit p r hpp hr)
    (fun r hr ↦ hbudget p r hpp hr)

/-! ## Section 4: The Sextic `T^6 + 3T + 3` and a Forbidden Pole Above `17` -/

/-- `f(-6/5) = 129 · 17^2 / 5^6` and `f'(-6/5) = -129 · 17^2 / 5^5` for `f = T^6 + 3T + 3`. -/
theorem sextic_values :
    (-6 / 5 : ℚ) ^ 6 + 3 * (-6 / 5) + 3 = 129 * 17 ^ 2 / 5 ^ 6 ∧
      6 * (-6 / 5 : ℚ) ^ 5 + 3 = -(129 * 17 ^ 2) / 5 ^ 5 := by
  constructor <;> norm_num

/-- The scaled sextic `G` with `5^6 f((-6 + 85Y)/5) = 17^2 G(Y)`. -/
def sexticG {R : Type*} [CommRing R] (Y : R) : R :=
  129 - 10965 * Y + 486000 * Y ^ 2 - 9180000 * Y ^ 3 + 97537500 * Y ^ 4 -
    552712500 * Y ^ 5 + 1305015625 * Y ^ 6

/-- `5^6 f((-6 + 85Y)/5) = 17^2 G(Y)` as a polynomial identity. -/
theorem sextic_scaled_identity {R : Type*} [CommRing R] (Y : R) :
    (-6 + 85 * Y) ^ 6 + 3 * 5 ^ 5 * (-6 + 85 * Y) + 3 * 5 ^ 6 = 17 ^ 2 * sexticG Y := by
  unfold sexticG
  ring

/-- `G(Y) ≡ 2(5 + 2Y^2) (mod 17)`, i.e. `17^(-2) f(t + 17Y) ≡ 5 + 2Y^2` after the unit `5^6`. -/
theorem sextic_scaled_reduction {R : Type*} [CommRing R] (Y : R) :
    sexticG Y = 2 * (5 + 2 * Y ^ 2) + 17 * (7 - 645 * Y + 28588 * Y ^ 2 - 540000 * Y ^ 3 +
      5737500 * Y ^ 4 - 32512500 * Y ^ 5 + 76765625 * Y ^ 6) := by
  unfold sexticG
  ring

/-- `5^5 f'((-6 + 85Y)/5) = 17 (194400 Y + 17 R(Y))` with integral `R`. -/
theorem sextic_derivative_identity {R : Type*} [CommRing R] (Y : R) :
    6 * (-6 + 85 * Y) ^ 5 + 3 * 5 ^ 5 = 17 * (194400 * Y + 17 * (-129 - 324000 * Y ^ 2 +
      4590000 * Y ^ 3 - 32512500 * Y ^ 4 + 92118750 * Y ^ 5)) := by
  ring

/-- `5 + 2Y^2` has no root in `𝔽_17`: `-5/2 = 6` is a non-residue (`6^8 = -1`). -/
theorem sextic_reduction_no_root : ∀ y : ZMod 17, (5 : ZMod 17) + 2 * y ^ 2 ≠ 0 := by
  have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  intro y hy
  have h17 : (17 : ZMod 17) = 0 := by
    have := ZMod.natCast_self 17
    exact_mod_cast this
  have hsq : y ^ 2 = 6 := by linear_combination 9 * hy - (y ^ 2 + 3) * h17
  have hy0 : y ≠ 0 := by
    rintro rfl
    have h5 : (5 : ZMod 17) = 0 := by simpa using hy
    have h5' : ((5 : ℤ) : ZMod 17) = 0 := by exact_mod_cast h5
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h5'
    norm_num at h5'
  have hferm := ZMod.pow_card_sub_one_eq_one hy0
  have h16 : y ^ (17 - 1) = (y ^ 2) ^ 8 := by rw [← pow_mul]
  rw [h16, hsq] at hferm
  have h68 : (6 : ZMod 17) ^ 8 = 16 := by reduce_mod_char
  rw [h68] at hferm
  have : (15 : ZMod 17) = 0 := by linear_combination hferm
  have h15 : ((15 : ℤ) : ZMod 17) = 0 := by exact_mod_cast this
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h15
  norm_num at h15

omit [CharZero K] in
lemma val_sum_nonneg {w : AddValuation K (WithTop ℤ)} {p m : ℕ} [Fact p.Prime]
    (hw : RestrictsTo w p m) {Y : K} (hY : 0 ≤ w Y) (c : ℕ → ℤ) (n : ℕ) :
    0 ≤ w (∑ i ∈ range n, (c i : K) * Y ^ i) := by
  apply AddValuation.map_le_sum
  intro i _
  rw [AddValuation.map_mul, AddValuation.map_pow]
  exact add_nonneg (hw.val_intCast_nonneg (c i)) (nsmul_nonneg hY i)

/-- **The place above `17`:** if `α = (-6 + 85Y)/5` is a root of `T^6 + 3T + 3` and `w` is a
place with `w|ℚ = v_17` and `w(Y) ≥ 0`, then `w(Y) = 0` and `w(f'(α)) = 1`. -/
theorem sextic_place (w : AddValuation K (WithTop ℤ)) (hw : RestrictsTo w 17 1) {Y : K}
    (hY : 0 ≤ w Y)
    (hroot : ((-6 + 85 * Y) / 5) ^ 6 + 3 * ((-6 + 85 * Y) / 5) + 3 = 0) :
    w Y = 0 ∧ w (6 * ((-6 + 85 * Y) / 5) ^ 5 + 3) = ((1 : ℤ) : WithTop ℤ) := by
  have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  have h5 : (5 : K) ≠ 0 := by norm_num
  have hG : sexticG Y = 0 := by
    have h1 : (17 : K) ^ 2 * sexticG Y = 5 ^ 6 *
        (((-6 + 85 * Y) / 5) ^ 6 + 3 * ((-6 + 85 * Y) / 5) + 3) := by
      rw [← sextic_scaled_identity]
      field_simp
    rw [hroot, mul_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left (by norm_num)
  have hwint : ∀ n : ℤ, ¬ (17 : ℤ) ∣ n → w (n : K) = 0 := fun n hn ↦
    hw.val_intCast_eq_zero (by exact_mod_cast hn)
  have hw17 : w (17 : K) = ((1 : ℤ) : WithTop ℤ) := by
    have := hw.val_prime_pow 1
    norm_num at this
    rw [this, WithTop.coe_one]
  have hY0 : w Y = 0 := by
    refine le_antisymm ?_ hY
    by_contra hpos
    have hpos' : 0 < w Y := not_le.mp hpos
    set S : K := ∑ i ∈ range 6, (((![-10965, 486000, -9180000, 97537500, -552712500,
      1305015625] : Fin 6 → ℤ) ⟨i % 6, Nat.mod_lt _ (by norm_num)⟩ : ℤ) : K) * Y ^ i with hS
    have hSval : 0 ≤ w S := val_sum_nonneg hw hY _ 6
    have hGS : sexticG Y = (129 : ℤ) + Y * S := by
      simp only [hS, sexticG, Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num
      ring
    have h129 : w ((129 : ℤ) : K) = 0 := hwint 129 (by norm_num)
    have hYS : 0 < w (Y * S) := by
      rw [AddValuation.map_mul]
      exact lt_of_lt_of_le hpos' (le_add_of_nonneg_right hSval)
    have hval : w (sexticG Y) = 0 := by
      rw [hGS, AddValuation.map_add_of_distinct_val, h129]
      · exact min_eq_left hYS.le
      · rw [h129]
        exact hYS.ne
    rw [hG, AddValuation.map_zero] at hval
    exact WithTop.top_ne_zero hval
  refine ⟨hY0, ?_⟩
  set R : K := ∑ i ∈ range 6, (((![-129, 0, -324000, 4590000, -32512500, 92118750] :
    Fin 6 → ℤ) ⟨i % 6, Nat.mod_lt _ (by norm_num)⟩ : ℤ) : K) * Y ^ i with hR
  have hRval : 0 ≤ w R := val_sum_nonneg hw hY _ 6
  have hder : (5 : K) ^ 5 * (6 * ((-6 + 85 * Y) / 5) ^ 5 + 3) =
      17 * ((194400 : ℤ) * Y + 17 * R) := by
    have h := sextic_derivative_identity Y
    simp only [hR, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    field_simp
    linear_combination h
  have hw5 : w ((5 : K) ^ 5) = 0 := by
    rw [AddValuation.map_pow]
    have : w (5 : K) = 0 := by exact_mod_cast hwint 5 (by norm_num)
    rw [this, nsmul_zero]
  have hlin : w ((194400 : ℤ) * Y) = 0 := by
    rw [AddValuation.map_mul, hwint 194400 (by norm_num), hY0, add_zero]
  have h17R : 0 < w (17 * R) := by
    rw [AddValuation.map_mul, hw17]
    exact lt_of_lt_of_le (by exact_mod_cast (show (0 : ℤ) < 1 by norm_num))
      (le_add_of_nonneg_right hRval)
  have hsum : w ((194400 : ℤ) * Y + 17 * R) = 0 := by
    rw [AddValuation.map_add_of_distinct_val, hlin]
    · exact min_eq_left h17R.le
    · rw [hlin]
      exact h17R.ne
  have htot := congrArg w hder
  rw [AddValuation.map_mul, AddValuation.map_mul, hw5, hw17, hsum, zero_add, add_zero] at htot
  exact htot

/-- **Forbidden pole above `17`:** in the setting of `sextic_place`, if `D(x) = x ℓ(x)` respects
`D(1 + α) = D(α)` and `ℓ(3) = λ` with `v_17(λ) = 0`, then `w(ℓ(1 + α)) = -1`, a pole at a place
where both `α` and `1 + α` are units and the different is trivial. -/
theorem sextic_forbidden_pole (w : AddValuation K (WithTop ℤ)) (hw : RestrictsTo w 17 1)
    {Y : K} (hY : 0 ≤ w Y)
    (hroot : ((-6 + 85 * Y) / 5) ^ 6 + 3 * ((-6 + 85 * Y) / 5) + 3 = 0)
    {ℓ : K → K} (hℓ : IsLogDeriv ℓ)
    (hD : (1 + (-6 + 85 * Y) / 5) * ℓ (1 + (-6 + 85 * Y) / 5) =
      ((-6 + 85 * Y) / 5) * ℓ ((-6 + 85 * Y) / 5))
    {lam : ℚ} (hlam0 : lam ≠ 0) (hlam : padicValRat 17 lam = 0) (hagree : ℓ (3 : K) = (lam : K)) :
    w (ℓ (1 + (-6 + 85 * Y) / 5)) = ((-1 : ℤ) : WithTop ℤ) := by
  have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  set α : K := (-6 + 85 * Y) / 5 with hαdef
  have hα : α ^ 6 = -((3 : ℕ) : K) * (1 + α) := by
    push_cast
    linear_combination hroot
  have hid := unit_logDeriv_mul_derivative hℓ (p := 3) (by norm_num) (by norm_num) hα hD
  have hder := (sextic_place w hw hY hroot).2
  norm_num at hid
  rw [hagree] at hid
  have hw3 : w (3 : K) = 0 := by
    have := hw.val_intCast_eq_zero (n := 3) (by norm_num)
    exact_mod_cast this
  have hwlam : w (lam : K) = 0 := by
    rw [hw lam hlam0, hlam]
    simp
  have htot := congrArg w hid
  rw [AddValuation.map_mul, AddValuation.map_neg, AddValuation.map_mul, hw3, hwlam, add_zero]
    at htot
  have hder' : w (6 * α ^ 5 + 3) = ((1 : ℤ) : WithTop ℤ) := hder
  rw [hder'] at htot
  generalize hv : w (ℓ (1 + α)) = v at htot
  induction v with
  | top => exact absurd htot (by simp)
  | coe n =>
    rw [← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_eq_coe] at htot
    congr 1
    omega

end ArithmeticJets.GateFourObstructions
