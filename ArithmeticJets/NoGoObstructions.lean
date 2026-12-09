/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ArithmeticJets
public import ArithmeticJets.ContinuousFrobeniusNoGo
public import ArithmeticJets.DepthTwoInterpolation
public import ArithmeticJets.FiniteRigidityBootstrap
public import Mathlib.Algebra.Polynomial.Derivation
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Nat.Choose.Lucas
public import Mathlib.NumberTheory.Multiplicity
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.RingTheory.Localization.Integral

/-!
# No-Go Obstructions and the Evasion Disjunction

This module collects, in one place, the obstructions that a candidate arithmetic derivative on
`ℤ` must evade before it can pass Gate 3 (an archimedean height exponent `θ < 1`). It is the
formal companion of `docs/NO_GO_CONSTRAINTS.md`.

Throughout, the two-point Wronskian of a map `D` is `W_D(a, c) = c * D a - a * D c`, and
`HasHeightExponent D θ` says `|W_D(a, c)| ≤ K * a * c ^ (1 + θ)` for all coprime `1 ≤ a < c`.
Combined with `abc / rad(abc) ∣ W_D(a, c)`, an exponent `θ < 1` would give
`c ^ (1 - θ) ≪ rad(abc)`; at `θ = 1` the inequality is empty.

1. **Leibniz no-go** (`derivation_int_eq_zero`, `additive_leibniz_int_eq_zero`,
   `wronskian_eq_zero_of_additive`): every derivation `ℤ → M` is zero, and every additive map
   `ℤ → ℤ` has identically vanishing Wronskian.
2. **Buium `δ_p` and the `q = 1` tautology** (`buiumDeriv_two_eq_neg_qDeriv`,
   `two_mul_wronskian_buiumDeriv_two_int`, `buium_two_wronskian_dvd_iff_of_odd`,
   `buium_two_hasHeightExponent_one`, `buium_two_not_hasHeightExponent_of_lt_one`,
   `prime_mul_wronskian_buiumDeriv`, `buium_hasHeightExponent_pred`,
   `buium_not_hasHeightExponent_of_lt`): `δ_2(n) = -(d/dq [n]_q)|_{q=1}`,
   `2 * W(a, c) = abc` exactly, so `δ_2` has exponent exactly `θ = 1`, and for every prime `p`
   the exponent of `δ_p` is exactly `p - 1`.
3. **Congruence-preserving rigidity against the degree barrier** (`choose_add_prime_modEq`,
   `newtonPoly_add_prime_dvd`, `buiumDeriv_add_prime_sub`, `hasBuiumDefect_of_modEq_buium`,
   `degree_barrier`, `prime_factor_lt_of_buium_defects`, `rigidity_collision`): a
   polynomial of degree `< p` on a window is `p`-periodic modulo `p`, while `δ_p(x + p) ≡ δ_p(x) + 1
   (mod p)`. So a window polynomial that agrees with `δ_p` modulo `p` for every `p ∣ abc` has
   degree above the largest prime factor `P⁺(abc)`. The finite rigidity theorem caps that degree
   for congruence-periodic functions of small height.
4. **Perfect-ring collapse** (`derivation_eq_zero_of_frobenius_surjective`,
   `kaehler_subsingleton_of_frobenius_surjective`, `nnrat_monoidAlgebra_derivation_eq_zero`,
   `nnrat_monoidAlgebra_kaehler_subsingleton`, `polynomial_derivative_ne_zero`,
   `perfect_monoid_collapse`): in characteristic `p` with surjective Frobenius every derivation and
   the module of Kähler differentials vanish, so `𝔽_p[Q^{ℚ≥0}]` carries no derivation at all.
5. **Depth-one failure and the Wronskian kernel line** (`depth_one_wronskian_failure`,
   `InJetLattice`, `wronskian_dvd_of_inJetLattice`, `exists_inJetLattice_wronskian_eq`,
   `inJetLattice_wronskian_iff`, `inJetLattice_ker_iff`): the jet-value lattice of a triple maps
   onto exactly `ABC ℤ` under the Wronskian, and its intersection with the kernel is the line of
   additive jets `t • (a, c)`.
6. **Evasion disjunction** (`abc_dvd_poly_wronskian`, `not_hasHeightExponent_of_eventually_ge`,
   `polyJet_degenerate_of_hasHeightExponent`, `ratPolyJet_degenerate_of_hasHeightExponent`,
   `evasion_disjunction`, `evasion_disjunction_of_nondegenerate`): every polynomial jet on `ℕ`
   with `θ < 1` has identically zero Wronskian. With global rigidity, a nondegenerate `ℤ`-valued
   jet on `ℕ` with `θ < 1` must have `D 0 ≠ 0`, break `p^k`-periodicity modulo some prime `p`, or
   grow faster than `exp(ε n^(1/(k(k+1))))` along a subsequence.
-/

@[expose] public section

namespace ArithmeticJets.NoGoObstructions

open Finset Polynomial Filter

/-! ## Section 1: Leibniz No-Go -/

/-- Every derivation `ℤ → M` over `ℤ` is zero. -/
theorem derivation_int_eq_zero {M : Type*} [AddCommGroup M] (D : Derivation ℤ ℤ M) : D = 0 := by
  ext n
  have h := D.map_algebraMap n
  simpa using h

/-- An additive map `ℤ → ℤ` satisfying the Leibniz rule is identically zero. -/
theorem additive_leibniz_int_eq_zero (D : ℤ → ℤ) (hadd : ∀ x y, D (x + y) = D x + D y)
    (hmul : ∀ x y, D (x * y) = x * D y + y * D x) : ∀ n, D n = 0 := by
  have h1 : D 1 = 0 := by
    have h := hmul 1 1
    simp only [mul_one, one_mul] at h
    linarith
  intro n
  let f : ℤ →+ ℤ := AddMonoidHom.mk' D hadd
  have h := map_zsmul f n 1
  simp only [smul_eq_mul, mul_one] at h
  have hn : D n = n * D 1 := h
  rw [hn, h1, mul_zero]

/-- Every additive map `ℤ → ℤ` has identically vanishing Wronskian. -/
theorem wronskian_eq_zero_of_additive (D : ℤ →+ ℤ) (a c : ℤ) : wronskian D a c = 0 := by
  have ha : D a = a * D 1 := by simpa using map_zsmul D a 1
  have hc : D c = c * D 1 := by simpa using map_zsmul D c 1
  simp only [wronskian, ha, hc]
  ring

/-! ## Section 2: Buium `δ_p` and the `q = 1` Jet Tautology -/

/-- The `q`-integer `[n]_q = 1 + q + ⋯ + q^(n - 1)`. -/
noncomputable def qInt (n : ℕ) : ℤ[X] :=
  ∑ i ∈ range n, X ^ i

/-- `(d/dq [n]_q)|_{q=1} = 0 + 1 + ⋯ + (n - 1)`. -/
theorem qInt_derivative_eval_one (n : ℕ) :
    (derivative (qInt n)).eval 1 = ∑ i ∈ range n, (i : ℤ) := by
  simp [qInt, derivative_X_pow, Polynomial.eval_finsetSum]

lemma sum_range_cast_mul_two (n : ℕ) : (∑ i ∈ range n, (i : ℤ)) * 2 = (n : ℤ) * (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, add_mul, ih]
    push_cast
    ring

/-- **`q = 1` tautology:** `δ_2(n) = (n - n^2) / 2 = -(d/dq [n]_q)|_{q=1}`. -/
theorem buiumDeriv_two_eq_neg_qDeriv (n : ℕ) :
    buiumDeriv 2 (n : ℤ) = -(derivative (qInt n)).eval 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h1 := mul_buiumDeriv 2 (n : ℤ)
  have h2 := sum_range_cast_mul_two n
  rw [← qInt_derivative_eval_one] at h2
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℤ) ≠ 0)
  push_cast at h1
  linear_combination h1 + h2

/-- `2 * W_{δ_2}(a, c) = abc` for every `a + b = c` in `ℤ`. -/
theorem two_mul_wronskian_buiumDeriv_two_int {a b c : ℤ} (habc : a + b = c) :
    2 * wronskian (buiumDeriv 2) a c = a * b * c := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have ha := mul_buiumDeriv 2 a
  have hc := mul_buiumDeriv 2 c
  push_cast at ha hc
  subst habc
  simp only [wronskian]
  linear_combination (a + b) * ha - a * hc

/-- `δ_2` has no poles at odd primes: for `q` coprime to `2`, `q^e ∣ W_{δ_2}(a, c)` if and only
if `q^e ∣ abc`. -/
theorem buium_two_wronskian_dvd_iff_of_odd {a b c : ℤ} (habc : a + b = c) {q : ℤ}
    (hq : IsCoprime q 2) (e : ℕ) :
    q ^ e ∣ wronskian (buiumDeriv 2) a c ↔ q ^ e ∣ a * b * c := by
  rw [← two_mul_wronskian_buiumDeriv_two_int habc]
  constructor
  · intro h
    exact dvd_mul_of_dvd_right h 2
  · intro h
    exact (hq.pow_left (m := e)).dvd_of_dvd_mul_left h

/-- `p * W_{δ_p}(a, c) = a * c * (c^(p - 1) - a^(p - 1))`. -/
theorem prime_mul_wronskian_buiumDeriv (p : ℕ) [hp : Fact p.Prime] (a c : ℤ) :
    (p : ℤ) * wronskian (buiumDeriv p) a c = a * c * (c ^ (p - 1) - a ^ (p - 1)) := by
  have ha := mul_buiumDeriv p a
  have hc := mul_buiumDeriv p c
  obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.out.one_lt; omega⟩
  have hpq : p - 1 = q := by omega
  rw [hpq]
  rw [hq] at ha hc
  simp only [wronskian]
  rw [hq]
  linear_combination c * ha - a * hc

/-- The two-point Wronskian `c * D a - a * D c` of a map `D : ℕ → ℤ`. -/
def natWronskian (D : ℕ → ℤ) (a c : ℕ) : ℤ :=
  (c : ℤ) * D a - (a : ℤ) * D c

/-- **Gate 3 (height exponent):** `|W_D(a, c)| ≤ K * a * c ^ (1 + θ)` for all coprime
`1 ≤ a < c`. -/
def HasHeightExponent (D : ℕ → ℤ) (θ : ℝ) : Prop :=
  ∃ K : ℝ, ∀ a c : ℕ, 1 ≤ a → a < c → Nat.Coprime a c →
    |(natWronskian D a c : ℝ)| ≤ K * a * (c : ℝ) ^ (1 + θ)

/-- Height exponents are monotone: a bound with `θ` gives one with any `θ' ≥ θ`. -/
theorem HasHeightExponent.mono {D : ℕ → ℤ} {θ θ' : ℝ} (h : HasHeightExponent D θ)
    (hθ : θ ≤ θ') : HasHeightExponent D θ' := by
  obtain ⟨K, hK⟩ := h
  refine ⟨max K 0, fun a c ha hac hcop ↦ ?_⟩
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast (show 1 ≤ c by omega)
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hpow : (c : ℝ) ^ (1 + θ) ≤ (c : ℝ) ^ (1 + θ') :=
    Real.rpow_le_rpow_of_exponent_le hc1 (by linarith)
  have hpos : (0 : ℝ) ≤ (c : ℝ) ^ (1 + θ) := Real.rpow_nonneg (by linarith) _
  calc |(natWronskian D a c : ℝ)| ≤ K * a * (c : ℝ) ^ (1 + θ) := hK a c ha hac hcop
    _ ≤ max K 0 * a * (c : ℝ) ^ (1 + θ) := by
        have := le_max_left K 0
        have : K * a ≤ max K 0 * a := mul_le_mul_of_nonneg_right this ha0
        exact mul_le_mul_of_nonneg_right this hpos
    _ ≤ max K 0 * a * (c : ℝ) ^ (1 + θ') :=
        mul_le_mul_of_nonneg_left hpow (mul_nonneg (le_max_right K 0) ha0)

lemma exists_nat_rpow_gt {ε : ℝ} (hε : 0 < ε) (B : ℝ) (N : ℕ) :
    ∃ c : ℕ, N ≤ c ∧ B < (c : ℝ) ^ ε := by
  have ht : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ε) atTop atTop :=
    (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  obtain ⟨c, hc1, hc2⟩ := ((ht.eventually_gt_atTop B).and (eventually_ge_atTop N)).exists
  exact ⟨c, hc2, hc1⟩

/-- If `|W_D(1, c)| ≥ m * c ^ s` for all large `c`, then `D` has no height exponent `θ` with
`1 + θ < s`. -/
theorem not_hasHeightExponent_of_eventually_ge {D : ℕ → ℤ} {θ s m : ℝ} (hθs : 1 + θ < s)
    (hm : 0 < m) (N₀ : ℕ)
    (hge : ∀ c : ℕ, N₀ ≤ c → m * (c : ℝ) ^ s ≤ |(natWronskian D 1 c : ℝ)|) :
    ¬ HasHeightExponent D θ := by
  rintro ⟨K, hK⟩
  obtain ⟨c, hc, hcK⟩ := exists_nat_rpow_gt (sub_pos.mpr hθs) (K / m) (max N₀ 2)
  have hc2 : 2 ≤ c := le_trans (le_max_right _ _) hc
  have hcN : N₀ ≤ c := le_trans (le_max_left _ _) hc
  have hcpos : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  have h1 := hge c hcN
  have h2 : |(natWronskian D 1 c : ℝ)| ≤ K * (c : ℝ) ^ (1 + θ) := by
    simpa using hK 1 c le_rfl (by omega) (Nat.coprime_one_left c)
  have hsplit : (c : ℝ) ^ s = (c : ℝ) ^ (s - (1 + θ)) * (c : ℝ) ^ (1 + θ) := by
    rw [← Real.rpow_add hcpos]
    congr 1
    ring
  have hB : 0 < (c : ℝ) ^ (1 + θ) := Real.rpow_pos_of_pos hcpos _
  have hA : K < (c : ℝ) ^ (s - (1 + θ)) * m := (div_lt_iff₀ hm).mp hcK
  have h3 : K * (c : ℝ) ^ (1 + θ) < (c : ℝ) ^ (s - (1 + θ)) * m * (c : ℝ) ^ (1 + θ) :=
    mul_lt_mul_of_pos_right hA hB
  rw [hsplit] at h1
  nlinarith [h1, h2, h3]

lemma natWronskian_buium (p : ℕ) (a c : ℕ) :
    natWronskian (fun n ↦ buiumDeriv p (n : ℤ)) a c = wronskian (buiumDeriv p) (a : ℤ) c :=
  rfl

/-- `δ_2` satisfies Gate 3 with exponent exactly `θ = 1` (constant `K = 1/2`). -/
theorem buium_two_hasHeightExponent_one :
    HasHeightExponent (fun n ↦ buiumDeriv 2 (n : ℤ)) 1 := by
  refine ⟨1 / 2, fun a c ha hac _ ↦ ?_⟩
  have hW := two_mul_wronskian_buiumDeriv_two_int (a := (a : ℤ)) (b := (c : ℤ) - a)
    (c := (c : ℤ)) (by ring)
  have hW' : (2 : ℝ) * (natWronskian (fun n ↦ buiumDeriv 2 (n : ℤ)) a c : ℝ) =
      (a : ℝ) * ((c : ℝ) - a) * c := by
    rw [natWronskian_buium]
    exact_mod_cast hW
  have hac' : (a : ℝ) < c := by exact_mod_cast hac
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hprod : 0 ≤ (a : ℝ) * ((c : ℝ) - a) * c :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have hsq : 0 ≤ (a : ℝ) ^ 2 * c := by positivity
  rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two]
  rw [abs_of_nonneg (by linarith)]
  nlinarith

/-- `δ_2` admits no height exponent `θ < 1`: the `q = 1` jet sits exactly on the vacuous line. -/
theorem buium_two_not_hasHeightExponent_of_lt_one {θ : ℝ} (hθ : θ < 1) :
    ¬ HasHeightExponent (fun n ↦ buiumDeriv 2 (n : ℤ)) θ := by
  refine not_hasHeightExponent_of_eventually_ge (s := 2) (m := 1 / 4) (by linarith)
    (by norm_num) 2 (fun c hc ↦ ?_)
  have hW := two_mul_wronskian_buiumDeriv_two_int (a := ((1 : ℕ) : ℤ)) (b := (c : ℤ) - 1)
    (c := (c : ℤ)) (by push_cast; ring)
  have hW' : (2 : ℝ) * (natWronskian (fun n ↦ buiumDeriv 2 (n : ℤ)) 1 c : ℝ) =
      ((c : ℝ) - 1) * c := by
    rw [natWronskian_buium]
    have := hW
    push_cast at this ⊢
    exact_mod_cast (by linarith : (2 : ℤ) * wronskian (buiumDeriv 2) 1 (c : ℤ) =
      ((c : ℤ) - 1) * c)
  have hc' : (2 : ℝ) ≤ c := by exact_mod_cast hc
  rw [Real.rpow_two]
  have hnn : 0 ≤ ((c : ℝ) - 1) * c := mul_nonneg (by linarith) (by linarith)
  rw [abs_of_nonneg (by linarith)]
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ c - 2) (by linarith : (0 : ℝ) ≤ c)]

/-- For every prime `p`, `δ_p` satisfies Gate 3 with exponent `θ = p - 1` (constant `K = 1`). -/
theorem buium_hasHeightExponent_pred (p : ℕ) [hp : Fact p.Prime] :
    HasHeightExponent (fun n ↦ buiumDeriv p (n : ℤ)) ((p : ℝ) - 1) := by
  refine ⟨1, fun a c ha hac _ ↦ ?_⟩
  obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.out.one_lt; omega⟩
  have hW := prime_mul_wronskian_buiumDeriv p (a : ℤ) (c : ℤ)
  rw [← natWronskian_buium] at hW
  have hpq : p - 1 = q := by omega
  rw [hpq] at hW
  have hW' : (p : ℝ) * (natWronskian (fun n ↦ buiumDeriv p (n : ℤ)) a c : ℝ) =
      (a : ℝ) * c * ((c : ℝ) ^ q - (a : ℝ) ^ q) := by
    exact_mod_cast hW
  have hac' : (a : ℝ) ≤ c := by exact_mod_cast hac.le
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.out.one_lt.le
  have hpow : (a : ℝ) ^ q ≤ (c : ℝ) ^ q := pow_le_pow_left₀ (by linarith) hac' q
  have hapow : 0 ≤ (a : ℝ) ^ q := by positivity
  have hrp : (c : ℝ) ^ (1 + ((p : ℝ) - 1)) = (c : ℝ) * (c : ℝ) ^ q := by
    rw [show (1 : ℝ) + ((p : ℝ) - 1) = ((q + 1 : ℕ) : ℝ) by rw [hq]; push_cast; ring,
      Real.rpow_natCast, pow_succ]
    ring
  rw [hrp]
  have hprod : 0 ≤ (a : ℝ) * c * ((c : ℝ) ^ q - (a : ℝ) ^ q) :=
    mul_nonneg (by positivity) (by linarith)
  have hWnn : 0 ≤ (natWronskian (fun n ↦ buiumDeriv p (n : ℤ)) a c : ℝ) := by
    by_contra hneg
    have hneg' := not_le.mp hneg
    nlinarith
  rw [abs_of_nonneg hWnn]
  have hle : (a : ℝ) * c * ((c : ℝ) ^ q - (a : ℝ) ^ q) ≤ (a : ℝ) * c * (c : ℝ) ^ q := by
    have : 0 ≤ (a : ℝ) * c := by positivity
    nlinarith
  nlinarith

/-- For every prime `p`, `δ_p` admits no height exponent `θ < p - 1`. -/
theorem buium_not_hasHeightExponent_of_lt (p : ℕ) [hp : Fact p.Prime] {θ : ℝ}
    (hθ : θ < (p : ℝ) - 1) : ¬ HasHeightExponent (fun n ↦ buiumDeriv p (n : ℤ)) θ := by
  obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.out.one_lt; omega⟩
  have hq1 : 1 ≤ q := by have := hp.out.two_le; omega
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  refine not_hasHeightExponent_of_eventually_ge (s := (p : ℝ)) (m := 1 / (2 * p))
    (by linarith) (by positivity) 2 (fun c hc ↦ ?_)
  have hW := prime_mul_wronskian_buiumDeriv p ((1 : ℕ) : ℤ) (c : ℤ)
  rw [← natWronskian_buium] at hW
  have hpq : p - 1 = q := by omega
  rw [hpq] at hW
  have hW' : (p : ℝ) * (natWronskian (fun n ↦ buiumDeriv p (n : ℤ)) 1 c : ℝ) =
      (c : ℝ) * ((c : ℝ) ^ q - 1) := by
    have h' : (p : ℤ) * natWronskian (fun n ↦ buiumDeriv p (n : ℤ)) 1 c =
        (c : ℤ) * ((c : ℤ) ^ q - 1) := by
      rw [hW]
      push_cast
      ring
    exact_mod_cast h'
  have hc' : (2 : ℝ) ≤ c := by exact_mod_cast hc
  have hcq : 2 ≤ (c : ℝ) ^ q := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ q := pow_le_pow_right₀ (by norm_num) hq1
      _ ≤ (c : ℝ) ^ q := pow_le_pow_left₀ (by norm_num) hc' q
  have hrp : (c : ℝ) ^ (p : ℝ) = (c : ℝ) * (c : ℝ) ^ q := by
    rw [Real.rpow_natCast, hq, pow_succ]
    ring
  rw [hrp]
  have hnn : 0 ≤ (c : ℝ) * ((c : ℝ) ^ q - 1) := mul_nonneg (by linarith) (by linarith)
  have hWnn : 0 ≤ (natWronskian (fun n ↦ buiumDeriv p (n : ℤ)) 1 c : ℝ) := by
    by_contra hneg
    have hneg' := not_le.mp hneg
    nlinarith
  rw [abs_of_nonneg hWnn, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  have hhalf : (c : ℝ) ^ q ≤ 2 * ((c : ℝ) ^ q - 1) := by linarith
  have hc0 : (0 : ℝ) ≤ c := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hhalf hc0]

/-! ## Section 3: Congruence-Preserving Rigidity Against the Degree Barrier -/

/-- For `k < p`, `binom(x + p, k) ≡ binom(x, k) (mod p)` (Lucas). -/
theorem choose_add_prime_modEq {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : k < p) (x : ℕ) :
    (x + p).choose k ≡ x.choose k [MOD p] := by
  have := Fact.mk hp
  have h1 := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := x + p) (k := k) (p := p)
  have h2 := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := x) (k := k) (p := p)
  rw [Nat.mod_eq_of_lt hk, Nat.div_eq_of_lt hk, Nat.choose_zero_right, mul_one] at h1 h2
  rw [Nat.add_mod_right] at h1
  exact h1.trans h2.symm

/-- A Newton polynomial of degree `< r ≤ p` is `p`-periodic modulo `p`. -/
theorem newtonPoly_add_prime_dvd (f : ℕ → ℤ) {r p : ℕ} (hp : p.Prime) (hr : r ≤ p) (x : ℕ) :
    (p : ℤ) ∣ HankelRigidity.newtonPoly f r (x + p) - HankelRigidity.newtonPoly f r x := by
  unfold HankelRigidity.newtonPoly
  rw [← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro j hj
  have hjp : j < p := lt_of_lt_of_le (Finset.mem_range.mp hj) hr
  rw [← mul_sub]
  exact dvd_mul_of_dvd_right (Nat.modEq_iff_dvd.mp (choose_add_prime_modEq hp hjp x).symm) _

/-- A function agreeing on `{0, …, N}` with a Newton polynomial of degree `< r ≤ p` is
`p`-periodic modulo `p` on that window. -/
theorem window_poly_add_prime_dvd {f : ℕ → ℤ} {r p N : ℕ} (hp : p.Prime) (hr : r ≤ p)
    (hpoly : ∀ x ≤ N, f x = HankelRigidity.newtonPoly f r x) {x : ℕ} (hx : x + p ≤ N) :
    (p : ℤ) ∣ f (x + p) - f x := by
  rw [hpoly (x + p) hx, hpoly x (by omega)]
  exact newtonPoly_add_prime_dvd f hp hr x

/-- **Buium defect:** `δ_p(x + p) ≡ δ_p(x) + 1 (mod p)`. -/
theorem buiumDeriv_add_prime_sub (p : ℕ) [hp : Fact p.Prime] (x : ℤ) :
    (p : ℤ) ∣ buiumDeriv p (x + p) - buiumDeriv p x - 1 := by
  have h1 := mul_buiumDeriv p (x + p)
  have h2 := mul_buiumDeriv p x
  have h3 := sq_dvd_add_pow_sub_sub (p : ℤ) x p
  have h4 : (p : ℤ) ^ 2 ∣ (x + p) ^ p - x ^ p := by
    have e : (x + p) ^ p - x ^ p =
        ((x + p) ^ p - x ^ (p - 1) * p * p - x ^ p) + (p : ℤ) ^ 2 * x ^ (p - 1) := by ring
    rw [e]
    exact dvd_add h3 (dvd_mul_right _ _)
  have h5 : (p : ℤ) * (buiumDeriv p (x + p) - buiumDeriv p x - 1) = -((x + p) ^ p - x ^ p) := by
    linear_combination h1 - h2
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  rw [sq] at h4
  have h6 : (p : ℤ) * p ∣ (p : ℤ) * (buiumDeriv p (x + p) - buiumDeriv p x - 1) := by
    rw [h5]
    exact (dvd_neg).mpr h4
  exact (mul_dvd_mul_iff_left hp0).mp h6

/-- `f` has a Buium defect at `p` on `{0, …, N}`: it is not `p`-periodic modulo `p` there. -/
def HasBuiumDefect (f : ℕ → ℤ) (p N : ℕ) : Prop :=
  ∃ x, x + p ≤ N ∧ ¬ (p : ℤ) ∣ f (x + p) - f x

/-- Any function congruent to `δ_p` modulo `p` on `{0, …, N}` with `p ≤ N` has a Buium defect. -/
theorem hasBuiumDefect_of_modEq_buium {f : ℕ → ℤ} {p N : ℕ} [hp : Fact p.Prime] (hpN : p ≤ N)
    (hf : ∀ x ≤ N, (p : ℤ) ∣ f x - buiumDeriv p (x : ℤ)) : HasBuiumDefect f p N := by
  refine ⟨0, by omega, fun h ↦ ?_⟩
  rw [zero_add] at h
  have h1 := hf p hpN
  have h0 := hf 0 (by omega)
  have hb := buiumDeriv_add_prime_sub p 0
  rw [zero_add] at hb
  push_cast at h0
  have hsum : (p : ℤ) ∣ (f p - f 0) - (f p - buiumDeriv p (p : ℤ)) + (f 0 - buiumDeriv p 0) -
      (buiumDeriv p (p : ℤ) - buiumDeriv p 0 - 1) :=
    dvd_sub (dvd_add (dvd_sub h h1) h0) hb
  have e : (f p - f 0) - (f p - buiumDeriv p (p : ℤ)) + (f 0 - buiumDeriv p 0) -
      (buiumDeriv p (p : ℤ) - buiumDeriv p 0 - 1) = 1 := by ring
  rw [e] at hsum
  have hp1 : (p : ℤ) = 1 := Int.eq_one_of_dvd_one (Int.natCast_nonneg p) hsum
  have : p = 1 := by exact_mod_cast hp1
  exact hp.out.one_lt.ne' this

/-- **Degree barrier:** a window polynomial of degree `< r` with a Buium defect at `p` has
`p < r`. -/
theorem degree_barrier {f : ℕ → ℤ} {r p N : ℕ} (hp : p.Prime)
    (hpoly : ∀ x ≤ N, f x = HankelRigidity.newtonPoly f r x) (hdef : HasBuiumDefect f p N) :
    p < r := by
  by_contra hle
  obtain ⟨x, hx, hnd⟩ := hdef
  replace hle := not_lt.mp hle
  exact hnd (window_poly_add_prime_dvd hp hle hpoly hx)

/-- **Largest-prime barrier:** if a window polynomial of degree `< r` has a Buium defect at every
prime `p ∣ m`, then every prime factor of `m` is `< r`, i.e. `P⁺(m) < r`. -/
theorem prime_factor_lt_of_buium_defects {f : ℕ → ℤ} {r N m : ℕ}
    (hpoly : ∀ x ≤ N, f x = HankelRigidity.newtonPoly f r x)
    (hdef : ∀ p, p.Prime → p ∣ m → HasBuiumDefect f p N) :
    ∀ p, p.Prime → p ∣ m → p < r :=
  fun p hp hpm ↦ degree_barrier hp hpoly (hdef p hp hpm)

/-- **Rigidity collision:** under the hypotheses of the finite-interval rigidity theorem, a
function congruent to `δ_p` modulo `p` on the window for every prime `p ∣ m` (with `p ≤ N'`) has
`P⁺(m) < 2 * P₀^(k + 1)`. -/
theorem rigidity_collision (f : ℕ → ℤ) {k P₀ N' H m : ℕ}
    (hk : 1 ≤ k) (hP₀ : 5184 ≤ P₀)
    (hN' : (60 * P₀ ^ (k + 1)) ^ k ≤ N')
    (hper : ∀ p ≤ 60 * P₀ ^ (k + 1), p.Prime →
      ∀ y, y + p ^ k ≤ N' + (60 * P₀ ^ (k + 1)) ^ k + 2 * P₀ ^ (k + 1) →
        (p : ℤ) ∣ (f (y + p ^ k) - f y))
    (hf : ∀ n ≤ N' + (60 * P₀ ^ (k + 1)) ^ k + 2 * P₀ ^ (k + 1), |f n| ≤ (H : ℤ))
    (hH : (2 * P₀ ^ (k + 1) + 1) * H < 2 ^ (P₀ / 6))
    (hbuium : ∀ p, p.Prime → p ∣ m → p ≤ N' ∧ ∀ x ≤ N', (p : ℤ) ∣ f x - buiumDeriv p (x : ℤ)) :
    ∀ p, p.Prime → p ∣ m → p < 2 * P₀ ^ (k + 1) := by
  obtain ⟨r, hr, -, -, hpoly⟩ :=
    FiniteRigidityBootstrap.finite_interval_polynomial_rigidity f hk hP₀ hN' hper hf hH
  intro p hp hpm
  have := Fact.mk hp
  obtain ⟨hpN, hcong⟩ := hbuium p hp hpm
  exact lt_of_lt_of_le (degree_barrier hp hpoly (hasBuiumDefect_of_modEq_buium hpN hcong)) hr

/-! ## Section 4: Perfect-Ring Collapse of Derivations and Kähler Differentials -/

/-- In characteristic `p` with surjective Frobenius, every derivation vanishes. -/
theorem derivation_eq_zero_of_frobenius_surjective {R A M : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
    {p : ℕ} [Fact p.Prime] [CharP A p] (hsurj : Function.Surjective (frobenius A p))
    (D : Derivation R A M) : D = 0 := by
  ext x
  obtain ⟨y, rfl⟩ := hsurj x
  rw [zero_apply, frobenius_def, Derivation.leibniz_pow,
    ← Nat.cast_smul_eq_nsmul A, CharP.cast_eq_zero A p, zero_smul]

/-- In characteristic `p` with surjective Frobenius, the Kähler differentials vanish. -/
theorem kaehler_subsingleton_of_frobenius_surjective {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] {p : ℕ} [Fact p.Prime] [CharP A p]
    (hsurj : Function.Surjective (frobenius A p)) : Subsingleton (KaehlerDifferential R A) := by
  have hD : KaehlerDifferential.D R A = 0 :=
    derivation_eq_zero_of_frobenius_surjective hsurj _
  have h := KaehlerDifferential.span_range_derivation R A
  rw [hD] at h
  have hle : Submodule.span A (Set.range ⇑(0 : Derivation R A (KaehlerDifferential R A))) ≤ ⊥ := by
    rw [Submodule.span_le]
    rintro _ ⟨y, rfl⟩
    simp
  refine subsingleton_of_forall_eq 0 fun ω ↦ ?_
  have hω : ω ∈ Submodule.span A (Set.range ⇑(0 : Derivation R A (KaehlerDifferential R A))) := by
    rw [h]
    exact Submodule.mem_top
  simpa using hle hω

/-- Every derivation on `𝔽_p[Q^{ℚ≥0}]` vanishes. -/
theorem nnrat_monoidAlgebra_derivation_eq_zero {p : ℕ} [Fact p.Prime] {M : Type*}
    [AddCommGroup M] [Module (AddMonoidAlgebra (ZMod p) NNRat) M] [Module (ZMod p) M]
    [IsScalarTower (ZMod p) (AddMonoidAlgebra (ZMod p) NNRat) M]
    (D : Derivation (ZMod p) (AddMonoidAlgebra (ZMod p) NNRat) M) : D = 0 :=
  derivation_eq_zero_of_frobenius_surjective
    ContinuousFrobeniusNoGo.frobenius_nnrat_monoidAlgebra_bijective.2 D

/-- The Kähler differentials of `𝔽_p[Q^{ℚ≥0}]` over `𝔽_p` vanish. -/
theorem nnrat_monoidAlgebra_kaehler_subsingleton {p : ℕ} [Fact p.Prime] :
    Subsingleton (KaehlerDifferential (ZMod p) (AddMonoidAlgebra (ZMod p) NNRat)) :=
  kaehler_subsingleton_of_frobenius_surjective
    ContinuousFrobeniusNoGo.frobenius_nnrat_monoidAlgebra_bijective.2

/-- **Contrast:** `d/dX` is a nonzero derivation of `𝔽_p[X]`. -/
theorem polynomial_derivative_ne_zero {p : ℕ} [Fact p.Prime] :
    (derivative' : Derivation (ZMod p) (ZMod p)[X] (ZMod p)[X]) ≠ 0 := by
  intro h
  have h1 := congrArg (fun D : Derivation (ZMod p) (ZMod p)[X] (ZMod p)[X] ↦ D X) h
  simp at h1

/-- **Perfect monoid collapse:** on `𝔽_p[Q^{ℚ≥0}]` every radical ideal is idempotent and the
Kähler differentials vanish, while `𝔽_p[X]` keeps `(X)^2 ≠ (X)` and the derivation `d/dX`. -/
theorem perfect_monoid_collapse {p : ℕ} [Fact p.Prime] :
    (∀ I : Ideal (AddMonoidAlgebra (ZMod p) NNRat), I.IsRadical → ∀ k, 1 ≤ k → I ^ k = I) ∧
      Subsingleton (KaehlerDifferential (ZMod p) (AddMonoidAlgebra (ZMod p) NNRat)) ∧
      (Ideal.span ({X} : Set (ZMod p)[X])) ^ 2 ≠ Ideal.span ({X} : Set (ZMod p)[X]) ∧
      (derivative' : Derivation (ZMod p) (ZMod p)[X] (ZMod p)[X]) ≠ 0 :=
  ⟨fun _ hI _ hk ↦ ContinuousFrobeniusNoGo.nnrat_monoidAlgebra_radical_ideal_pow_eq_self hI hk,
    nnrat_monoidAlgebra_kaehler_subsingleton,
    ContinuousFrobeniusNoGo.polynomial_span_X_isRadical_and_sq_ne.2,
    polynomial_derivative_ne_zero⟩

/-! ## Section 5: Depth-One Failure and the Wronskian Kernel Line -/

/-- **Depth-one failure:** in the cusp ring `ℚ[X^2, X^3]` compatible jet data need not satisfy
product divisibility, and in the depth-one local ring `(ℚ + (X, Y)^2)_(X, Y)^2` the jet
`subQuadJet` violates `abc ∣ W`. -/
theorem depth_one_wronskian_failure :
    ¬ (cuspA * cuspB * cuspC ∣ (cuspC * cuspU - cuspA * 0)) ∧
      ¬ (DepthTwoInterpolation.subQuadA * DepthTwoInterpolation.subQuadB *
          DepthTwoInterpolation.subQuadC ∣
        wronskian DepthTwoInterpolation.subQuadJet DepthTwoInterpolation.subQuadA
          DepthTwoInterpolation.subQuadC) ∧
      ¬ DepthTwoInterpolation.HasDepthAtLeastTwo DepthTwoInterpolation.SubQuadLocalRing :=
  ⟨cusp_compatible_not_interpolable.2.1, DepthTwoInterpolation.subQuad_not_abc_dvd_wronskian,
    DepthTwoInterpolation.not_hasDepthAtLeastTwo_subQuadLocalRing⟩

/-- Jet-value lattice of a triple with cores `A, B, C`: `A ∣ u`, `C ∣ v`, `B ∣ v - u`. -/
def InJetLattice (A B C u v : ℤ) : Prop :=
  A ∣ u ∧ C ∣ v ∧ B ∣ v - u

/-- Every point of the jet lattice has Wronskian divisible by `ABC` (pairwise coprime cores). -/
theorem wronskian_dvd_of_inJetLattice {A B C a b c u v : ℤ} (habc : a + b = c)
    (hA : A ∣ a) (hB : B ∣ b) (hC : C ∣ c)
    (hAB : IsCoprime A B) (hAC : IsCoprime A C) (hBC : IsCoprime B C)
    (h : InJetLattice A B C u v) : A * B * C ∣ c * u - a * v := by
  obtain ⟨hu, hv, hvu⟩ := h
  have h1 : A ∣ c * u - a * v := dvd_sub (dvd_mul_of_dvd_right hu c) (dvd_mul_of_dvd_left hA v)
  have h3 : C ∣ c * u - a * v := dvd_sub (dvd_mul_of_dvd_left hC u) (dvd_mul_of_dvd_right hv a)
  have h2 : B ∣ c * u - a * v := by
    have e : c * u - a * v = b * u - a * (v - u) := by rw [← habc]; ring
    rw [e]
    exact dvd_sub (dvd_mul_of_dvd_left hB u) (dvd_mul_of_dvd_right hvu a)
  exact (hAC.mul_left hBC).mul_dvd (hAB.mul_dvd h1 h2) h3

/-- For coprime `a, c` the Wronskian value `ABC` is attained on the jet lattice. -/
theorem exists_inJetLattice_wronskian_eq {A B C a c : ℤ} (hac : IsCoprime a c) :
    ∃ u v, InJetLattice A B C u v ∧ c * u - a * v = A * B * C := by
  obtain ⟨s, t, hst⟩ := hac
  refine ⟨A * B * C * t, -(A * B * C * s), ⟨⟨B * C * t, by ring⟩, ⟨-(A * B * s), by ring⟩,
    ⟨-(A * C * s) - A * C * t, by ring⟩⟩, ?_⟩
  linear_combination (A * B * C) * hst

/-- **Exact Wronskian image:** for coprime `a, c` and pairwise coprime cores dividing `a, b, c`,
the Wronskian maps the jet lattice onto `ABC ℤ`. -/
theorem inJetLattice_wronskian_iff {A B C a b c : ℤ} (habc : a + b = c) (hac : IsCoprime a c)
    (hA : A ∣ a) (hB : B ∣ b) (hC : C ∣ c)
    (hAB : IsCoprime A B) (hAC : IsCoprime A C) (hBC : IsCoprime B C) (n : ℤ) :
    (∃ u v, InJetLattice A B C u v ∧ c * u - a * v = n) ↔ A * B * C ∣ n := by
  constructor
  · rintro ⟨u, v, h, rfl⟩
    exact wronskian_dvd_of_inJetLattice habc hA hB hC hAB hAC hBC h
  · rintro ⟨k, rfl⟩
    obtain ⟨u, v, ⟨hu, hv, hvu⟩, hW⟩ :=
      exists_inJetLattice_wronskian_eq (A := A) (B := B) (C := C) hac
    refine ⟨u * k, v * k, ⟨dvd_mul_of_dvd_left hu k, dvd_mul_of_dvd_left hv k, ?_⟩, ?_⟩
    · have e : v * k - u * k = (v - u) * k := by ring
      rw [e]
      exact dvd_mul_of_dvd_left hvu k
    · linear_combination k * hW

/-- **Kernel line:** for coprime `a ≠ 0, c` with cores dividing `a, b, c`, the jet-lattice points
with zero Wronskian are exactly the additive jets `t • (a, c)`. -/
theorem inJetLattice_ker_iff {A B C a b c : ℤ} (habc : a + b = c) (ha : a ≠ 0)
    (hac : IsCoprime a c) (hA : A ∣ a) (hB : B ∣ b) (hC : C ∣ c) (u v : ℤ) :
    (InJetLattice A B C u v ∧ c * u - a * v = 0) ↔ ∃ t : ℤ, u = t * a ∧ v = t * c := by
  constructor
  · rintro ⟨-, hW⟩
    have hdvd : a ∣ c * u := ⟨v, by linarith⟩
    obtain ⟨t, ht⟩ := hac.dvd_of_dvd_mul_left hdvd
    refine ⟨t, by rw [ht]; ring, ?_⟩
    apply mul_left_cancel₀ ha
    rw [ht] at hW
    linear_combination -hW
  · rintro ⟨t, rfl, rfl⟩
    refine ⟨⟨dvd_mul_of_dvd_right hA t, dvd_mul_of_dvd_right hC t, ?_⟩, by ring⟩
    have e : t * c - t * a = t * b := by rw [← habc]; ring
    rw [e]
    exact dvd_mul_of_dvd_right hB t

/-! ## Section 6: Polynomial Jets and the Evasion Disjunction -/

/-- For an integer polynomial with `P(0) = 0`, `abc ∣ c * P(a) - a * P(c)` on every pairwise
coprime triple `a + b = c`: the divisibility gate carries no radical information. -/
theorem abc_dvd_poly_wronskian (P : ℤ[X]) (hP0 : P.eval 0 = 0) {a b c : ℤ} (habc : a + b = c)
    (hab : IsCoprime a b) (hac : IsCoprime a c) (hbc : IsCoprime b c) :
    a * b * c ∣ c * P.eval a - a * P.eval c := by
  have hdvd : ∀ x : ℤ, x ∣ P.eval x := fun x ↦ by
    simpa [hP0] using Polynomial.sub_dvd_eval_sub x 0 P
  have ha : a ∣ c * P.eval a - a * P.eval c :=
    dvd_sub (dvd_mul_of_dvd_right (hdvd a) c) (dvd_mul_right a _)
  have hc : c ∣ c * P.eval a - a * P.eval c :=
    dvd_sub (dvd_mul_right c _) (dvd_mul_of_dvd_right (hdvd c) a)
  have hb : b ∣ c * P.eval a - a * P.eval c := by
    have e : c * P.eval a - a * P.eval c = b * P.eval a - a * (P.eval c - P.eval a) := by
      rw [← habc]; ring
    have hcb : c - a = b := by rw [← habc]; ring
    rw [e]
    refine dvd_sub (dvd_mul_right b _) (dvd_mul_of_dvd_right ?_ a)
    rw [← hcb]
    exact Polynomial.sub_dvd_eval_sub c a P
  exact (hac.mul_left hbc).mul_dvd (hab.mul_dvd ha hb) hc

/-- **Polynomial-jet no-go:** if `d * D n = P(n)` for a nonzero `d`, `P ∈ ℤ[X]`, and `D 0 = 0`,
then any height exponent `θ < 1` forces `W_D ≡ 0`. -/
theorem polyJet_degenerate_of_hasHeightExponent {D : ℕ → ℤ} (hD0 : D 0 = 0) {d : ℤ}
    (hd : d ≠ 0) {P : ℤ[X]} (hP : ∀ n : ℕ, d * D n = P.eval (n : ℤ)) {θ : ℝ} (hθ : θ < 1)
    (hH : HasHeightExponent D θ) : ∀ a c : ℕ, natWronskian D a c = 0 := by
  have hP0 : P.eval 0 = 0 := by simpa [hD0] using (hP 0).symm
  have hP1 : d * D 1 = P.eval 1 := by simpa using hP 1
  set Q : ℤ[X] := C (P.eval 1) * X - P with hQ
  by_cases hQ0 : Q = 0
  · have hPX : ∀ x : ℤ, P.eval x = P.eval 1 * x := fun x ↦ by
      have h := congrArg (Polynomial.eval x) hQ0
      simp only [hQ, eval_sub, eval_mul, eval_C, eval_X, eval_zero] at h
      linarith
    intro a c
    apply mul_left_cancel₀ hd
    have h1 := hP a
    have h2 := hP c
    rw [hPX] at h1 h2
    simp only [natWronskian, mul_zero]
    linear_combination (c : ℤ) * h1 - (a : ℤ) * h2
  · exfalso
    obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ, ∀ c : ℕ, N₀ ≤ c → Q.eval (c : ℤ) ≠ 0 := by
      refine ⟨∑ r ∈ Q.roots.toFinset, r.natAbs + 1, fun c hc hroot ↦ ?_⟩
      have hmem : (c : ℤ) ∈ Q.roots.toFinset := by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ0]
        exact hroot
      have hle : ((c : ℤ)).natAbs ≤ ∑ r ∈ Q.roots.toFinset, r.natAbs :=
        Finset.single_le_sum (f := fun r : ℤ ↦ r.natAbs) (fun _ _ ↦ Nat.zero_le _) hmem
      rw [Int.natAbs_natCast] at hle
      omega
    have hdpos : 0 < |(d : ℝ)| := abs_pos.mpr (by exact_mod_cast hd)
    have hint : ∀ c : ℕ, max N₀ 2 ≤ c → ((c : ℤ) - 1) * c ≤ |d| * |natWronskian D 1 c| := by
      intro c hc
      have hQc : Q.eval (c : ℤ) ≠ 0 := hN₀ c (le_trans (le_max_left _ _) hc)
      have hdW : d * natWronskian D 1 c = Q.eval (c : ℤ) := by
        have hc' := hP c
        simp only [natWronskian, hQ, eval_sub, eval_mul, eval_C, eval_X, Nat.cast_one]
        linear_combination (c : ℤ) * hP1 - hc'
      have hdiv : ((c : ℤ) - 1) * c ∣ Q.eval (c : ℤ) := by
        have h := abc_dvd_poly_wronskian P hP0 (a := 1) (b := (c : ℤ) - 1) (c := (c : ℤ))
          (by ring) isCoprime_one_left isCoprime_one_left ⟨-1, 1, by ring⟩
        have e1 : (1 : ℤ) * ((c : ℤ) - 1) * c = ((c : ℤ) - 1) * c := by ring
        have e2 : (c : ℤ) * P.eval 1 - 1 * P.eval (c : ℤ) = Q.eval (c : ℤ) := by
          simp only [hQ, eval_sub, eval_mul, eval_C, eval_X]
          ring
        rwa [e1, e2] at h
      have hle := Int.le_of_dvd (abs_pos.mpr hQc) ((dvd_abs _ _).mpr hdiv)
      rw [← hdW, abs_mul] at hle
      exact hle
    refine not_hasHeightExponent_of_eventually_ge (s := 2) (m := 1 / (2 * |(d : ℝ)|))
      (by linarith) (by positivity) (max N₀ 2) (fun c hc ↦ ?_) hH
    have h := hint c hc
    have hc2 : (2 : ℝ) ≤ c := by exact_mod_cast le_trans (le_max_right _ _) hc
    have hR : ((c : ℝ) - 1) * c ≤ |(d : ℝ)| * |(natWronskian D 1 c : ℝ)| := by
      exact_mod_cast h
    rw [Real.rpow_two, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ c - 2) (by linarith : (0 : ℝ) ≤ c)]

/-- **Rational polynomial-jet no-go:** if `D n = P(n)` for some `P ∈ ℚ[X]` and `D 0 = 0`, then
any height exponent `θ < 1` forces `W_D ≡ 0`. -/
theorem ratPolyJet_degenerate_of_hasHeightExponent {D : ℕ → ℤ} (hD0 : D 0 = 0) {P : ℚ[X]}
    (hP : ∀ n : ℕ, (D n : ℚ) = P.eval (n : ℚ)) {θ : ℝ} (hθ : θ < 1)
    (hH : HasHeightExponent D θ) : ∀ a c : ℕ, natWronskian D a c = 0 := by
  obtain ⟨b, hb, hmap⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) P
  have hb0 : (b : ℤ) ≠ 0 := nonZeroDivisors.ne_zero hb
  refine polyJet_degenerate_of_hasHeightExponent hD0 hb0
    (P := IsLocalization.integerNormalization (nonZeroDivisors ℤ) P) (fun n ↦ ?_) hθ hH
  have h := congrArg (Polynomial.eval (n : ℚ)) hmap
  rw [Polynomial.eval_natCast_map, Polynomial.eval_smul, ← hP n] at h
  simp only [algebraMap_int_eq, eq_intCast, zsmul_eq_mul] at h
  exact_mod_cast h.symm

/-- **Evasion disjunction (formal core):** a `ℤ`-valued jet on `ℕ` with `D 0 = 0` that is
`p^k`-periodic modulo every prime and of subexponential growth `o(n^(1/(k(k+1))))` cannot have a
height exponent `θ < 1` unless its Wronskian vanishes identically. -/
theorem evasion_disjunction {k : ℕ} (hk : 1 ≤ k) (D : ℕ → ℤ) (hD0 : D 0 = 0)
    (hper : ∀ p : ℕ, p.Prime → ∀ n : ℕ, (p : ℤ) ∣ (D (n + p ^ k) - D n))
    (hgrowth : ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      Real.log (1 + |(D n : ℝ)|) ≤ ε * (n : ℝ) ^ (1 / ((k * (k + 1) : ℕ) : ℝ)))
    {θ : ℝ} (hθ : θ < 1) (hH : HasHeightExponent D θ) :
    ∀ a c : ℕ, natWronskian D a c = 0 := by
  obtain ⟨P, hP⟩ :=
    FiniteRigidityBootstrap.global_subexponential_polynomial_rigidity hk D hper hgrowth
  exact ratPolyJet_degenerate_of_hasHeightExponent hD0 hP hθ hH

/-- **Evasion disjunction:** a nondegenerate `ℤ`-valued jet on `ℕ` with a height exponent
`θ < 1` has `D 0 ≠ 0`, or breaks `p^k`-periodicity modulo some prime, or is not of
subexponential growth `o(n^(1/(k(k+1))))`. -/
theorem evasion_disjunction_of_nondegenerate {k : ℕ} (hk : 1 ≤ k) (D : ℕ → ℤ)
    (hnd : ∃ a c : ℕ, natWronskian D a c ≠ 0) {θ : ℝ} (hθ : θ < 1)
    (hH : HasHeightExponent D θ) :
    D 0 ≠ 0 ∨ (∃ p : ℕ, p.Prime ∧ ∃ n : ℕ, ¬ (p : ℤ) ∣ (D (n + p ^ k) - D n)) ∨
      ¬ (∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
        Real.log (1 + |(D n : ℝ)|) ≤ ε * (n : ℝ) ^ (1 / ((k * (k + 1) : ℕ) : ℝ))) := by
  by_cases h0 : D 0 = 0
  · right
    by_cases hp : ∀ p : ℕ, p.Prime → ∀ n : ℕ, (p : ℤ) ∣ (D (n + p ^ k) - D n)
    · right
      intro hg
      obtain ⟨a, c, hac⟩ := hnd
      exact hac (evasion_disjunction hk D h0 hp hg hθ hH a c)
    · left
      by_contra hne
      apply hp
      intro p hpp n
      by_contra hdiv
      exact hne ⟨p, hpp, n, hdiv⟩
  · exact Or.inl h0

end ArithmeticJets.NoGoObstructions
