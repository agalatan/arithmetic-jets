/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ArithmeticJets.PrimeIdealWeights
public import ArithmeticJets.RationalIdealSeries
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.RingTheory.DedekindDomain.Factorization

/-!
# Number-Field Dedekind Ideal Frobenius Filtrations and Dedekind Zeta Logarithmic Derivatives

Extending the rational binomial-GCD Frobenius filtration of
`ArithmeticJets/FrobeniusFiltrationAndLifts.lean` from `ℤ` to arbitrary algebraic number
fields `K` (`[Field K] [NumberField K]`), this module formalizes three unconditional
pillars on `Ideal (𝓞 K)`:

1. **Number-Field Ideal Multiplicity Filtration & Scholze Period-`log(N P)` Jumps:**
   - `two_le_prime_absNorm`, `frobenius_sub_mem_prime`, & `polya_frobenius_prod_mem_pow`:
     For every height-one prime `P : HeightOneSpectrum (𝓞 K)`, `2 ≤ N P`,
     `x ^ (N P) - x ∈ P.asIdeal` for all `x : 𝓞 K`, and
     `∏_{r < k} (x ^ ((N P)^(r + 1)) - x) ∈ P.asIdeal ^ k`.
   - `idealFrobeniusFiltration`, `idealFrobeniusFiltration_eq_finprod`,
     `idealFrobeniusFiltration_zero`, `idealFrobeniusFiltration_one`,
     `idealFrobeniusFiltration_dvd_of_le`, `idealFrobeniusFiltration_mono`,
     `absNorm_div_stripOne_eq_idealNormRadical`, `idealVal_filtration_step_prime_pow`,
     `idealFrobeniusFiltration_prime_pow_step`, `absNorm_filtration_step_of_unique_pow`,
     & `idealFrobeniusFiltration_absNorm_self`: Exact Dedekind-domain multiplicity
     stripping `v_P(I) - ⌊log_{N P} d⌋`, radical norm recovery, Scholze step jumps at
     `(N P)^k - 1 → (N P)^k`, and unit collapse `idealFrobeniusFiltration (N I) I = ⊤`.

2. **Exact Dedekind Ideal von Mangoldt Terminal Jump & `K = ℚ` Compatibility:**
   - `idealVonMangoldt`, `prime_pow_eq_imp`,
     `idealFrobeniusFiltration_pred_absNorm_prime_pow`,
     `idealFrobeniusFiltration_pred_absNorm_of_not_prime_pow`, &
     `log_idealFrobeniusFiltration_terminal_jump`: For every nonzero `I : Ideal (𝓞 K)`,
     `log (N G_{N I - 1}(I) / N G_{N I}(I)) = Λ_K(I)` unconditionally.
   - `rat_prime_absNorm_prime`, `rat_absNorm_idealFrobeniusFiltration_eq`, &
     `rat_idealVonMangoldt_eq_vonMangoldt`: Over `K = ℚ`,
     `N G_d((n)) = n / gcd(n, lcm(1, ..., d))` and `Λ_ℚ((n)) = Λ(n)` for all `1 ≤ n`.

3. **Absolute Convergence & Global Dedekind Zeta Logarithmic Derivative (`Re s > 1`):**
   - `local_euler_hasSum`, `local_euler_hasDerivAt`, & `finite_euler_log_hasDerivAt`:
     Local geometric series and `HasDerivAt` Euler-factor identities at each height-one
     prime `P` and across finite norm cutoffs `primesThrough K B` (`0 < s`).
   - `summable_prime_log_div`, `summable_ideal_terminal_jump`, &
     `dedekind_frobenius_zeta_log_deriv`: For all `1 < s`,
     `∑'_{I ≠ ⊥} (N I)^(-s) log (N G_{N I - 1}(I) / N G_{N I}(I)) =
      ∑'_P log(N P) / ((N P)^s - 1)`.
-/

@[expose] public section

namespace ArithmeticJets.DedekindFrobeniusFiltration

open NumberField IsDedekindDomain
open scoped Classical

/-! ## Section 1: Finite-Field Frobenius Vanishing & Pólya–Frobenius Congruences -/

section FiniteFieldFrobenius

variable {K : Type*} [Field K] [NumberField K]

/-- Every nonzero ideal `I : Ideal (𝓞 K)` has nonzero absolute norm. -/
theorem absNorm_ne_zero_of_ne_bot {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    I.absNorm ≠ 0 :=
  mt Ideal.absNorm_eq_zero_iff.mp hI

/-- Every nonzero ideal `I : Ideal (𝓞 K)` has strictly positive absolute norm. -/
theorem absNorm_pos_of_ne_bot {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    0 < I.absNorm :=
  Nat.pos_of_ne_zero (absNorm_ne_zero_of_ne_bot hI)

/-- Every height-one prime ideal `P : HeightOneSpectrum (𝓞 K)` satisfies `2 ≤ N P`. -/
theorem two_le_prime_absNorm (P : HeightOneSpectrum (𝓞 K)) :
    2 ≤ P.asIdeal.absNorm := by
  have h0 : P.asIdeal.absNorm ≠ 0 := absNorm_ne_zero_of_ne_bot P.ne_bot
  have h1 : P.asIdeal.absNorm ≠ 1 := mt Ideal.absNorm_eq_one_iff.mp P.isPrime.ne_top
  omega

/-- Every height-one prime ideal `P : HeightOneSpectrum (𝓞 K)` satisfies `1 < N P`. -/
theorem one_lt_prime_absNorm (P : HeightOneSpectrum (𝓞 K)) :
    1 < P.asIdeal.absNorm :=
  two_le_prime_absNorm P

/-- **Residue-Field Frobenius Vanishing:**
For every `P : HeightOneSpectrum (𝓞 K)` and `x : 𝓞 K`, `x ^ (N P) - x ∈ P.asIdeal`. -/
theorem frobenius_sub_mem_prime (P : HeightOneSpectrum (𝓞 K)) (x : 𝓞 K) :
    x ^ P.asIdeal.absNorm - x ∈ P.asIdeal := by
  have hmax : P.asIdeal.IsMaximal := P.isMaximal
  let _ : Field (𝓞 K ⧸ P.asIdeal) := Ideal.Quotient.field P.asIdeal
  have _ : Finite (𝓞 K ⧸ P.asIdeal) :=
    Ring.HasFiniteQuotients.finiteQuotient P.ne_bot
  let _ : Fintype (𝓞 K ⧸ P.asIdeal) := Fintype.ofFinite (𝓞 K ⧸ P.asIdeal)
  have hcard : P.asIdeal.absNorm = Fintype.card (𝓞 K ⧸ P.asIdeal) := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, hcard,
    FiniteField.pow_card, sub_self]

/-- Iterated Frobenius congruence `x ^ ((N P)^(r + 1)) - x ∈ P.asIdeal` for all `r : ℕ`. -/
theorem frobenius_iter_sub_mem_prime (P : HeightOneSpectrum (𝓞 K)) (x : 𝓞 K) (r : ℕ) :
    x ^ (P.asIdeal.absNorm ^ (r + 1)) - x ∈ P.asIdeal := by
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  induction r with
  | zero =>
      rw [zero_add, pow_one, Ideal.Quotient.eq_zero_iff_mem]
      exact frobenius_sub_mem_prime P x
  | succ r ih =>
      have h1 : Ideal.Quotient.mk P.asIdeal (x ^ P.asIdeal.absNorm - x) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (frobenius_sub_mem_prime P x)
      have hx_q :
          (Ideal.Quotient.mk P.asIdeal x) ^ P.asIdeal.absNorm =
            Ideal.Quotient.mk P.asIdeal x := by
        rw [map_sub, map_pow] at h1
        exact sub_eq_zero.mp h1
      rw [map_sub, map_pow] at ih ⊢
      have hx_r :
          (Ideal.Quotient.mk P.asIdeal x) ^ (P.asIdeal.absNorm ^ (r + 1)) =
            Ideal.Quotient.mk P.asIdeal x :=
        sub_eq_zero.mp ih
      rw [pow_succ, pow_mul, hx_r, hx_q, sub_self]

/-- **Pólya–Frobenius Product Congruence:**
For every `P : HeightOneSpectrum (𝓞 K)`, `x : 𝓞 K`, and `k : ℕ`,
`∏_{0 ≤ r < k} (x ^ ((N P)^(r + 1)) - x) ∈ P.asIdeal ^ k`. -/
theorem polya_frobenius_prod_mem_pow (P : HeightOneSpectrum (𝓞 K)) (x : 𝓞 K) (k : ℕ) :
    (∏ r ∈ Finset.range k, (x ^ (P.asIdeal.absNorm ^ (r + 1)) - x)) ∈ P.asIdeal ^ k := by
  induction k with
  | zero =>
      rw [Finset.prod_range_zero, pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
  | succ k ih =>
      rw [Finset.prod_range_succ, pow_succ]
      exact Ideal.mul_mem_mul ih (frobenius_iter_sub_mem_prime P x k)

end FiniteFieldFrobenius

/-! ## Section 2: Dedekind Ideal Multiplicity Filtration & Scholze Period Jumps -/

section IdealFiltration

variable {K : Type*} [Field K] [NumberField K]

/-- `P`-adic ideal multiplicity `v_P(I)` of `I : Ideal (𝓞 K)` at `P : HeightOneSpectrum (𝓞 K)`. -/
noncomputable def idealVal (P : HeightOneSpectrum (𝓞 K)) (I : Ideal (𝓞 K)) : ℕ :=
  (Associates.mk P.asIdeal).count (Associates.mk I).factors

/-- Finite support of height-one prime ideals dividing `I` (`∅` if `I = ⊥`). -/
noncomputable def primeSupport (I : Ideal (𝓞 K)) : Finset (HeightOneSpectrum (𝓞 K)) := by
  classical
  exact if hI : I = ⊥ then ∅ else (Ideal.finite_factors hI).toFinset

/-- For `I ≠ ⊥`, `P ∈ primeSupport I` iff `P.asIdeal ∣ I`. -/
theorem mem_primeSupport_iff {I : Ideal (𝓞 K)} (hI : I ≠ ⊥)
    (P : HeightOneSpectrum (𝓞 K)) :
    P ∈ primeSupport I ↔ P.asIdeal ∣ I := by
  classical
  simp [primeSupport, hI]

/-- For `I ≠ ⊥`, `idealVal P I ≠ 0` iff `P.asIdeal ∣ I`. -/
theorem idealVal_ne_zero_iff {I : Ideal (𝓞 K)} (hI : I ≠ ⊥)
    (P : HeightOneSpectrum (𝓞 K)) :
    idealVal P I ≠ 0 ↔ P.asIdeal ∣ I :=
  Associates.count_ne_zero_iff_dvd hI P.irreducible

/-- For `I ≠ ⊥`, `P ∉ primeSupport I` implies `idealVal P I = 0`. -/
theorem idealVal_eq_zero_of_not_mem_primeSupport {I : Ideal (𝓞 K)} (hI : I ≠ ⊥)
    {P : HeightOneSpectrum (𝓞 K)} (hP : P ∉ primeSupport I) :
    idealVal P I = 0 := by
  by_contra hne
  exact hP ((mem_primeSupport_iff hI P).mpr ((idealVal_ne_zero_iff hI P).mp hne))

/-- Distinct height-one primes do not divide powers of one another. -/
lemma not_dvd_pow_of_ne {P Q : HeightOneSpectrum (𝓞 K)} (hne : Q ≠ P) (e : ℕ) :
    ¬ Q.asIdeal ∣ P.asIdeal ^ e := by
  intro hdvd
  have hq_prime : Prime Q.asIdeal := Ideal.prime_of_isPrime Q.ne_bot Q.isPrime
  have hqp : Q.asIdeal ∣ P.asIdeal := hq_prime.dvd_of_dvd_pow hdvd
  have hle : P.asIdeal ≤ Q.asIdeal := Ideal.dvd_iff_le.mp hqp
  have heq : P.asIdeal = Q.asIdeal := P.isMaximal.eq_of_le Q.isPrime.ne_top hle
  exact hne (HeightOneSpectrum.ext heq.symm)

/-- Finite-product Dedekind prime factorization `∏_{P ∈ primeSupport I} P^{v_P(I)} = I`. -/
theorem ideal_eq_prod_primeSupport {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    (∏ P ∈ primeSupport I, P.asIdeal ^ idealVal P I) = I := by
  have hfin := Ideal.finprod_heightOneSpectrum_factorization (I := I) hI
  have hsupp :
      Function.mulSupport (fun P : HeightOneSpectrum (𝓞 K) ↦ P.maxPowDividing I) ⊆
        (primeSupport I : Set (HeightOneSpectrum (𝓞 K))) := by
    intro P hP
    rw [Function.mem_mulSupport] at hP
    have hval_ne : idealVal P I ≠ 0 := by
      intro h0
      apply hP
      change P.asIdeal ^ idealVal P I = 1
      rw [h0, pow_zero]
    exact (mem_primeSupport_iff hI P).mpr ((idealVal_ne_zero_iff hI P).mp hval_ne)
  rw [finprod_eq_prod_of_mulSupport_subset _ hsupp] at hfin
  exact hfin

/-- Multiplicative norm factorization `N I = ∏_{P ∈ primeSupport I} (N P)^{v_P(I)}`. -/
theorem absNorm_eq_prod_primeSupport {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    I.absNorm = ∏ P ∈ primeSupport I, P.asIdeal.absNorm ^ idealVal P I := by
  conv_lhs => rw [← ideal_eq_prod_primeSupport hI]
  rw [map_prod]
  exact Finset.prod_congr rfl fun P _ => map_pow Ideal.absNorm P.asIdeal (idealVal P I)

/-- Exact prime-power divisibility characterization: `P^k ∣ I ↔ k ≤ v_P(I)` for `I ≠ ⊥`. -/
theorem pow_dvd_iff_le_idealVal {I : Ideal (𝓞 K)} (hI : I ≠ ⊥)
    (P : HeightOneSpectrum (𝓞 K)) (k : ℕ) :
    P.asIdeal ^ k ∣ I ↔ k ≤ idealVal P I := by
  constructor
  · intro hdvd
    by_contra hgt
    have hle : idealVal P I + 1 ≤ k := by omega
    have hdvd1 : P.asIdeal ^ (idealVal P I + 1) ∣ I :=
      dvd_trans (pow_dvd_pow P.asIdeal hle) hdvd
    have hfin := Ideal.finprod_heightOneSpectrum_factorization (I := I) hI
    have hdvd2 :
        P.asIdeal ^ (idealVal P I + 1) ∣
          ∏ᶠ v : HeightOneSpectrum (𝓞 K), v.maxPowDividing I := by
      rwa [hfin]
    exact Ideal.finprod_not_dvd P I hI hdvd2
  · intro hle
    by_cases hk0 : k = 0
    · rw [hk0, pow_zero]
      exact one_dvd I
    · have hval_ne : idealVal P I ≠ 0 := by omega
      have hmem : P ∈ primeSupport I :=
        (mem_primeSupport_iff hI P).mpr ((idealVal_ne_zero_iff hI P).mp hval_ne)
      rw [← ideal_eq_prod_primeSupport hI]
      exact dvd_trans (pow_dvd_pow P.asIdeal hle)
        (Finset.dvd_prod_of_mem (fun Q => Q.asIdeal ^ idealVal Q I) hmem)

/-- `v_P(P^e) = e` for every height-one prime `P` and `e : ℕ`. -/
theorem idealVal_prime_pow_self (P : HeightOneSpectrum (𝓞 K)) (e : ℕ) :
    idealVal P (P.asIdeal ^ e) = e := by
  have hne : P.asIdeal ^ e ≠ ⊥ := pow_ne_zero e P.ne_bot
  have hge : e ≤ idealVal P (P.asIdeal ^ e) :=
    (pow_dvd_iff_le_idealVal hne P e).mp dvd_rfl
  have hle : idealVal P (P.asIdeal ^ e) ≤ e := by
    by_contra hgt
    have hdvd : P.asIdeal ^ (e + 1) ∣ P.asIdeal ^ e :=
      (pow_dvd_iff_le_idealVal hne P (e + 1)).mpr (by omega)
    have hndvd : P.asIdeal.absNorm ^ (e + 1) ∣ P.asIdeal.absNorm ^ e := by
      simpa only [map_pow] using map_dvd Ideal.absNorm hdvd
    have hq2 : 2 ≤ P.asIdeal.absNorm := two_le_prime_absNorm P
    have hqe_pos : 0 < P.asIdeal.absNorm ^ e := Nat.pow_pos (by omega)
    have hle_nat : P.asIdeal.absNorm ^ (e + 1) ≤ P.asIdeal.absNorm ^ e :=
      Nat.le_of_dvd hqe_pos hndvd
    have hlt_nat : P.asIdeal.absNorm ^ e < P.asIdeal.absNorm ^ (e + 1) := by
      rw [pow_succ]
      calc P.asIdeal.absNorm ^ e
          = P.asIdeal.absNorm ^ e * 1 := (mul_one _).symm
        _ < P.asIdeal.absNorm ^ e * P.asIdeal.absNorm :=
            Nat.mul_lt_mul_of_pos_left (by omega) hqe_pos
    omega
  omega

/-- For `Q ≠ P`, `v_Q(P^e) = 0`. -/
theorem idealVal_prime_pow_of_ne {P Q : HeightOneSpectrum (𝓞 K)} (hne : Q ≠ P) (e : ℕ) :
    idealVal Q (P.asIdeal ^ e) = 0 := by
  have hne_bot : P.asIdeal ^ e ≠ ⊥ := pow_ne_zero e P.ne_bot
  by_contra h0
  have hdvd : Q.asIdeal ∣ P.asIdeal ^ e := (idealVal_ne_zero_iff hne_bot Q).mp h0
  exact not_dvd_pow_of_ne hne e hdvd

/-- For `e ≥ 1`, `primeSupport (P.asIdeal ^ e) = {P}`. -/
theorem primeSupport_prime_pow (P : HeightOneSpectrum (𝓞 K)) {e : ℕ} (he : 1 ≤ e) :
    primeSupport (P.asIdeal ^ e) = {P} := by
  have hne : P.asIdeal ^ e ≠ ⊥ := pow_ne_zero e P.ne_bot
  ext Q
  rw [mem_primeSupport_iff hne, Finset.mem_singleton]
  constructor
  · intro hdvd
    by_contra hqp
    exact not_dvd_pow_of_ne hqp e hdvd
  · rintro rfl
    exact dvd_pow_self Q.asIdeal (by omega)

/-- Exact `P`-adic valuation of a finite product `∏_{Q ∈ s} Q^{f Q}` of height-one prime powers. -/
theorem idealVal_finset_prod_pow (s : Finset (HeightOneSpectrum (𝓞 K)))
    (f : HeightOneSpectrum (𝓞 K) → ℕ) (P : HeightOneSpectrum (𝓞 K)) :
    idealVal P (∏ Q ∈ s, Q.asIdeal ^ f Q) = if P ∈ s then f P else 0 := by
  classical
  have hprod_ne : (∏ Q ∈ s, Q.asIdeal ^ f Q) ≠ ⊥ := by
    induction s using Finset.induction_on with
    | empty =>
        simp
    | insert Q t hQt ih =>
        rw [Finset.prod_insert hQt]
        exact mul_ne_zero (pow_ne_zero (f Q) Q.ne_bot) ih
  have hnot_dvd_other :
      ∀ t : Finset (HeightOneSpectrum (𝓞 K)), P ∉ t →
        ¬ P.asIdeal ∣ ∏ Q ∈ t, Q.asIdeal ^ f Q := by
    intro t hPt
    induction t using Finset.induction_on with
    | empty =>
        rw [Finset.prod_empty]
        intro hd1
        have hle : (1 : Ideal (𝓞 K)) ≤ P.asIdeal := Ideal.dvd_iff_le.mp hd1
        rw [Ideal.one_eq_top] at hle
        exact P.isPrime.ne_top (top_unique hle)
    | insert Q t hQt ih =>
        rw [Finset.prod_insert hQt]
        have hPQ : P ≠ Q := fun h => hPt (h ▸ Finset.mem_insert_self Q t)
        have hPt' : P ∉ t := fun h => hPt (Finset.mem_insert_of_mem h)
        intro hd_mul
        have hp_prime : Prime P.asIdeal := Ideal.prime_of_isPrime P.ne_bot P.isPrime
        rcases hp_prime.dvd_or_dvd hd_mul with hdQ | hdt
        · exact not_dvd_pow_of_ne hPQ (f Q) hdQ
        · exact ih hPt' hdt
  split_ifs with hPs
  · have hge : f P ≤ idealVal P (∏ Q ∈ s, Q.asIdeal ^ f Q) :=
      (pow_dvd_iff_le_idealVal hprod_ne P (f P)).mp
        (Finset.dvd_prod_of_mem (fun Q => Q.asIdeal ^ f Q) hPs)
    have hle : idealVal P (∏ Q ∈ s, Q.asIdeal ^ f Q) ≤ f P := by
      by_contra hgt
      have hdvd : P.asIdeal ^ (f P + 1) ∣ ∏ Q ∈ s, Q.asIdeal ^ f Q :=
        (pow_dvd_iff_le_idealVal hprod_ne P (f P + 1)).mpr (by omega)
      rw [← Finset.mul_prod_erase s (fun Q => Q.asIdeal ^ f Q) hPs] at hdvd
      set R_rest := ∏ Q ∈ s.erase P, Q.asIdeal ^ f Q
      have hcancel :
          ∀ m : ℕ, P.asIdeal ^ (m + 1) ∣ P.asIdeal ^ m * R_rest → False := by
        intro m
        induction m with
        | zero =>
            rw [zero_add, pow_one, pow_zero, one_mul]
            exact hnot_dvd_other (s.erase P) (Finset.notMem_erase P s)
        | succ m ihm =>
            intro hdm
            have hP_ne : P.asIdeal ≠ ⊥ := P.ne_bot
            rcases hdm with ⟨C, hC⟩
            have hC' :
                P.asIdeal * (P.asIdeal ^ m * R_rest) =
                  P.asIdeal * (P.asIdeal ^ (m + 1) * C) := by
              calc P.asIdeal * (P.asIdeal ^ m * R_rest)
                  = P.asIdeal ^ (m + 1) * R_rest := by
                      rw [← mul_assoc, ← pow_succ']
                _ = P.asIdeal ^ (m + 1 + 1) * C := hC
                _ = P.asIdeal * (P.asIdeal ^ (m + 1) * C) := by
                      rw [pow_succ' P.asIdeal (m + 1), mul_assoc]
            exact ihm ⟨C, mul_left_cancel₀ hP_ne hC'⟩
      exact hcancel (f P) hdvd
    omega
  · by_contra hne
    have hdvd : P.asIdeal ∣ ∏ Q ∈ s, Q.asIdeal ^ f Q :=
      (idealVal_ne_zero_iff hprod_ne P).mp hne
    exact hnot_dvd_other s hPs hdvd

/-- **Number-Field Dedekind Ideal Frobenius Filtration `G_d(I)` (`Frobenius-legs` §3):**
Strips `⌊log_{N P} d⌋` layers of `P`-adic multiplicity at every height-one prime `P ∣ I`. -/
noncomputable def idealFrobeniusFiltration (d : ℕ) (I : Ideal (𝓞 K)) : Ideal (𝓞 K) :=
  if I = ⊥ then ⊥
  else ∏ P ∈ primeSupport I,
    P.asIdeal ^ (idealVal P I - Nat.log P.asIdeal.absNorm d)

/-- `idealFrobeniusFiltration d ⊥ = ⊥`. -/
@[simp]
theorem idealFrobeniusFiltration_bot (d : ℕ) :
    idealFrobeniusFiltration d (⊥ : Ideal (𝓞 K)) = ⊥ := by
  simp [idealFrobeniusFiltration]

/-- `idealFrobeniusFiltration d I` coincides with the global `finprod`
over all height-one primes. -/
theorem idealFrobeniusFiltration_eq_finprod {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) (d : ℕ) :
    idealFrobeniusFiltration d I =
      ∏ᶠ P : HeightOneSpectrum (𝓞 K),
        P.asIdeal ^ (idealVal P I - Nat.log P.asIdeal.absNorm d) := by
  simp only [idealFrobeniusFiltration, hI, ↓reduceIte]
  symm
  refine finprod_eq_prod_of_mulSupport_subset _ fun P hP => ?_
  rw [Function.mem_mulSupport] at hP
  by_contra hnot
  have h0 : idealVal P I = 0 := idealVal_eq_zero_of_not_mem_primeSupport hI hnot
  apply hP
  rw [h0, Nat.zero_sub, pow_zero]

/-- For `I ≠ ⊥`, `idealFrobeniusFiltration d I` is nonzero. -/
theorem idealFrobeniusFiltration_ne_bot {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) (d : ℕ) :
    idealFrobeniusFiltration d I ≠ ⊥ := by
  classical
  simp only [idealFrobeniusFiltration, hI, ↓reduceIte]
  induction (primeSupport I) using Finset.induction_on with
  | empty => simp
  | insert P s hPs ih =>
      rw [Finset.prod_insert hPs]
      exact mul_ne_zero (pow_ne_zero _ P.ne_bot) ih

/-- Absolute norm of `idealFrobeniusFiltration d I` for `I ≠ ⊥`. -/
theorem absNorm_idealFrobeniusFiltration {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) (d : ℕ) :
    (idealFrobeniusFiltration d I).absNorm =
      ∏ P ∈ primeSupport I,
        P.asIdeal.absNorm ^ (idealVal P I - Nat.log P.asIdeal.absNorm d) := by
  simp only [idealFrobeniusFiltration, hI, ↓reduceIte, map_prod]
  exact Finset.prod_congr rfl fun P _ => map_pow Ideal.absNorm P.asIdeal _

/-- Exact `P`-adic valuation of `idealFrobeniusFiltration d I` for `I ≠ ⊥`. -/
theorem idealVal_idealFrobeniusFiltration {I : Ideal (𝓞 K)} (hI : I ≠ ⊥)
    (d : ℕ) (P : HeightOneSpectrum (𝓞 K)) :
    idealVal P (idealFrobeniusFiltration d I) =
      idealVal P I - Nat.log P.asIdeal.absNorm d := by
  simp only [idealFrobeniusFiltration, hI, ↓reduceIte]
  rw [idealVal_finset_prod_pow]
  split_ifs with hPs
  · rfl
  · rw [idealVal_eq_zero_of_not_mem_primeSupport hI hPs, Nat.zero_sub]

/-- At `d = 0`, `idealFrobeniusFiltration 0 I = I`. -/
@[simp]
theorem idealFrobeniusFiltration_zero (I : Ideal (𝓞 K)) :
    idealFrobeniusFiltration 0 I = I := by
  by_cases hI : I = ⊥
  · simp [hI]
  · simp only [idealFrobeniusFiltration, hI, ↓reduceIte, Nat.log_zero_right, Nat.sub_zero]
    exact ideal_eq_prod_primeSupport hI

/-- At `d = 1`, `idealFrobeniusFiltration 1 I = I`. -/
@[simp]
theorem idealFrobeniusFiltration_one (I : Ideal (𝓞 K)) :
    idealFrobeniusFiltration 1 I = I := by
  by_cases hI : I = ⊥
  · simp [hI]
  · simp only [idealFrobeniusFiltration, hI, ↓reduceIte]
    have hcongr :
        (∏ P ∈ primeSupport I,
            P.asIdeal ^ (idealVal P I - Nat.log P.asIdeal.absNorm 1)) =
          ∏ P ∈ primeSupport I, P.asIdeal ^ idealVal P I := by
      refine Finset.prod_congr rfl fun P _ => ?_
      rw [Nat.log_one_right, Nat.sub_zero]
    rw [hcongr, ideal_eq_prod_primeSupport hI]

/-- Antitone ideal divisibility:
`d₁ ≤ d₂ → idealFrobeniusFiltration d₂ I ∣ idealFrobeniusFiltration d₁ I`. -/
theorem idealFrobeniusFiltration_dvd_of_le {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    (I : Ideal (𝓞 K)) :
    idealFrobeniusFiltration d₂ I ∣ idealFrobeniusFiltration d₁ I := by
  by_cases hI : I = ⊥
  · simp [hI]
  · simp only [idealFrobeniusFiltration, hI, ↓reduceIte]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun P _ => pow_dvd_pow P.asIdeal ?_
    have hlog : Nat.log P.asIdeal.absNorm d₁ ≤ Nat.log P.asIdeal.absNorm d₂ :=
      Nat.log_mono_right hd
    omega

/-- Monotone ideal inclusion:
`d₁ ≤ d₂ → idealFrobeniusFiltration d₁ I ≤ idealFrobeniusFiltration d₂ I`. -/
theorem idealFrobeniusFiltration_mono {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    (I : Ideal (𝓞 K)) :
    idealFrobeniusFiltration d₁ I ≤ idealFrobeniusFiltration d₂ I :=
  Ideal.dvd_iff_le.mp (idealFrobeniusFiltration_dvd_of_le hd I)

/-- Antitone norm divisibility:
`d₁ ≤ d₂ → (idealFrobeniusFiltration d₂ I).absNorm ∣ (idealFrobeniusFiltration d₁ I).absNorm`. -/
theorem absNorm_idealFrobeniusFiltration_dvd_of_le {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    (I : Ideal (𝓞 K)) :
    (idealFrobeniusFiltration d₂ I).absNorm ∣ (idealFrobeniusFiltration d₁ I).absNorm :=
  map_dvd Ideal.absNorm (idealFrobeniusFiltration_dvd_of_le hd I)

/-- Norm radical `∏_{P ∣ I} N P` of an ideal `I : Ideal (𝓞 K)`. -/
noncomputable def idealNormRadical (I : Ideal (𝓞 K)) : ℕ :=
  ∏ P ∈ primeSupport I, P.asIdeal.absNorm

/-- Uniform level-1 multiplicity strip `∏_{P ∣ I} P^{v_P(I) - 1}`. -/
noncomputable def idealStripOne (I : Ideal (𝓞 K)) : Ideal (𝓞 K) :=
  if I = ⊥ then ⊥
  else ∏ P ∈ primeSupport I, P.asIdeal ^ (idealVal P I - 1)

/-- Dividing `N I` by the norm of its level-1 multiplicity strip recovers `∏_{P ∣ I} N P`. -/
theorem absNorm_div_stripOne_eq_idealNormRadical {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    I.absNorm / (idealStripOne I).absNorm = idealNormRadical I := by
  have hstrip_norm :
      (idealStripOne I).absNorm =
        ∏ P ∈ primeSupport I, P.asIdeal.absNorm ^ (idealVal P I - 1) := by
    simp only [idealStripOne, hI, ↓reduceIte, map_prod]
    exact Finset.prod_congr rfl fun P _ => map_pow Ideal.absNorm P.asIdeal _
  have hmul :
      (idealStripOne I).absNorm * idealNormRadical I = I.absNorm := by
    rw [hstrip_norm, idealNormRadical, absNorm_eq_prod_primeSupport hI,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun P hP => ?_
    have hv_ne : idealVal P I ≠ 0 :=
      (idealVal_ne_zero_iff hI P).mpr ((mem_primeSupport_iff hI P).mp hP)
    have hv1 : idealVal P I - 1 + 1 = idealVal P I := by omega
    rw [← pow_succ, hv1]
  have hstrip_pos : 0 < (idealStripOne I).absNorm := by
    rw [hstrip_norm]
    exact Finset.prod_pos fun P _ =>
      Nat.pow_pos (Nat.lt_of_lt_of_le Nat.zero_lt_two (two_le_prime_absNorm P))
  rw [← hmul, Nat.mul_div_cancel_left _ hstrip_pos]

/-- Base-`q` logarithm just below `q^k` for any base `2 ≤ q` and `1 ≤ k`:
`⌊log_q (q^k - 1)⌋ = k - 1`. -/
lemma nat_log_pow_pred {q k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) :
    Nat.log q (q ^ k - 1) = k - 1 := by
  have hqk_eq : q ^ k = q * q ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
  have hpow_pos : 1 ≤ q ^ (k - 1) := Nat.one_le_pow (k - 1) q (by omega)
  have hpow_le : q ^ (k - 1) ≤ q ^ k - 1 := by
    have hmul : 2 * q ^ (k - 1) ≤ q ^ k := by
      rw [hqk_eq]; exact Nat.mul_le_mul_right (q ^ (k - 1)) hq
    omega
  have hle : k - 1 ≤ Nat.log q (q ^ k - 1) :=
    Nat.le_log_of_pow_le (by omega) hpow_le
  have hlt : ¬ k ≤ Nat.log q (q ^ k - 1) := by
    intro hge
    have hcontra : q ^ k ≤ q ^ k - 1 :=
      Nat.pow_le_of_le_log (by omega) hge
    omega
  omega

/-- **Scholze `P`-adic Exponent Step Jump:**
Across `d = (N P)^k - 1 → (N P)^k` (`1 ≤ k`), the `P`-adic valuation of
`idealFrobeniusFiltration d I` drops by `1` iff `P^k ∣ I` (and `0` otherwise). -/
theorem idealVal_filtration_step_prime_pow {I : Ideal (𝓞 K)} (hI : I ≠ ⊥)
    (P : HeightOneSpectrum (𝓞 K)) {k : ℕ} (hk : 1 ≤ k) :
    idealVal P (idealFrobeniusFiltration (P.asIdeal.absNorm ^ k - 1) I) -
        idealVal P (idealFrobeniusFiltration (P.asIdeal.absNorm ^ k) I) =
      if P.asIdeal ^ k ∣ I then 1 else 0 := by
  have hq2 : 2 ≤ P.asIdeal.absNorm := two_le_prime_absNorm P
  rw [idealVal_idealFrobeniusFiltration hI, idealVal_idealFrobeniusFiltration hI,
    nat_log_pow_pred hq2 hk, Nat.log_pow (by omega) k,
    pow_dvd_iff_le_idealVal hI P k]
  split_ifs <;> omega

/-- **Scholze Prime-Power Ideal Norm Step Jump:**
For `I = P^e` (`e ≥ 1`) and `k ≥ 1` (`q = N P`),
`N G_{q^k - 1}(P^e) / N G_{q^k}(P^e) = if k ≤ e then q else 1`. -/
theorem idealFrobeniusFiltration_prime_pow_step (P : HeightOneSpectrum (𝓞 K))
    {e k : ℕ} (he : 1 ≤ e) (hk : 1 ≤ k) :
    (idealFrobeniusFiltration (P.asIdeal.absNorm ^ k - 1) (P.asIdeal ^ e)).absNorm /
        (idealFrobeniusFiltration (P.asIdeal.absNorm ^ k) (P.asIdeal ^ e)).absNorm =
      if k ≤ e then P.asIdeal.absNorm else 1 := by
  have hne : P.asIdeal ^ e ≠ ⊥ := pow_ne_zero e P.ne_bot
  have hq2 : 2 ≤ P.asIdeal.absNorm := two_le_prime_absNorm P
  rw [absNorm_idealFrobeniusFiltration hne, absNorm_idealFrobeniusFiltration hne,
    primeSupport_prime_pow P he, Finset.prod_singleton, Finset.prod_singleton,
    idealVal_prime_pow_self, nat_log_pow_pred hq2 hk, Nat.log_pow (by omega) k]
  split_ifs with hke
  · have hexp : e - (k - 1) = (e - k) + 1 := by omega
    rw [hexp, pow_succ,
      Nat.mul_div_cancel_left _ (Nat.pow_pos (by omega : 0 < P.asIdeal.absNorm))]
  · have h1 : e - (k - 1) = 0 := by omega
    have h2 : e - k = 0 := by omega
    rw [h1, h2, pow_zero, Nat.div_self Nat.zero_lt_one]

/-- Prime-power norm step jump equals `N P` iff `P^k ∣ P^e`. -/
theorem idealFrobeniusFiltration_prime_pow_step_eq_iff (P : HeightOneSpectrum (𝓞 K))
    {e k : ℕ} (he : 1 ≤ e) (hk : 1 ≤ k) :
    (idealFrobeniusFiltration (P.asIdeal.absNorm ^ k - 1) (P.asIdeal ^ e)).absNorm /
        (idealFrobeniusFiltration (P.asIdeal.absNorm ^ k) (P.asIdeal ^ e)).absNorm =
      P.asIdeal.absNorm ↔ P.asIdeal ^ k ∣ P.asIdeal ^ e := by
  have hne : P.asIdeal ^ e ≠ ⊥ := pow_ne_zero e P.ne_bot
  rw [idealFrobeniusFiltration_prime_pow_step P he hk,
    pow_dvd_iff_le_idealVal hne P k, idealVal_prime_pow_self]
  have hq1 : P.asIdeal.absNorm ≠ 1 := by
    have := two_le_prime_absNorm P; omega
  split_ifs with h
  · simp [h]
  · simp [h, hq1.symm]

/-- General norm step jump at `(N P)^k` when no other `Q ∣ I` has a power equal to `(N P)^k`. -/
theorem absNorm_filtration_step_of_unique_pow {I : Ideal (𝓞 K)} (hI : I ≠ ⊥)
    (P : HeightOneSpectrum (𝓞 K)) {k : ℕ} (hk : 1 ≤ k)
    (huniq : ∀ Q ∈ primeSupport I, Q ≠ P → ∀ r : ℕ, 1 ≤ r →
      Q.asIdeal.absNorm ^ r ≠ P.asIdeal.absNorm ^ k) :
    (idealFrobeniusFiltration (P.asIdeal.absNorm ^ k - 1) I).absNorm /
        (idealFrobeniusFiltration (P.asIdeal.absNorm ^ k) I).absNorm =
      if P.asIdeal ^ k ∣ I then P.asIdeal.absNorm else 1 := by
  classical
  have hp_norm2 : 2 ≤ P.asIdeal.absNorm := two_le_prime_absNorm P
  have hpk2 : 2 ≤ P.asIdeal.absNorm ^ k := by
    calc 2 ≤ P.asIdeal.absNorm := hp_norm2
      _ = P.asIdeal.absNorm ^ 1 := (pow_one _).symm
      _ ≤ P.asIdeal.absNorm ^ k := Nat.pow_le_pow_right (by omega) hk
  have hlog_other :
      ∀ Q ∈ primeSupport I, Q ≠ P →
        Nat.log Q.asIdeal.absNorm (P.asIdeal.absNorm ^ k - 1) =
          Nat.log Q.asIdeal.absNorm (P.asIdeal.absNorm ^ k) := by
    intro Q hQI hQP
    have hq2 : 2 ≤ Q.asIdeal.absNorm := two_le_prime_absNorm Q
    have hle :
        Nat.log Q.asIdeal.absNorm (P.asIdeal.absNorm ^ k - 1) ≤
          Nat.log Q.asIdeal.absNorm (P.asIdeal.absNorm ^ k) :=
      Nat.log_mono_right (by omega)
    set r := Nat.log Q.asIdeal.absNorm (P.asIdeal.absNorm ^ k)
    by_cases hr0 : r = 0
    · omega
    · have hr1 : 1 ≤ r := by omega
      have hqr_le : Q.asIdeal.absNorm ^ r ≤ P.asIdeal.absNorm ^ k :=
        Nat.pow_le_of_le_log (by omega) le_rfl
      have hqr_ne : Q.asIdeal.absNorm ^ r ≠ P.asIdeal.absNorm ^ k :=
        huniq Q hQI hQP r hr1
      have hge : r ≤ Nat.log Q.asIdeal.absNorm (P.asIdeal.absNorm ^ k - 1) :=
        Nat.le_log_of_pow_le (by omega) (by omega)
      omega
  have hden_pos :
      0 < (idealFrobeniusFiltration (P.asIdeal.absNorm ^ k) I).absNorm :=
    absNorm_pos_of_ne_bot (idealFrobeniusFiltration_ne_bot hI _)
  suffices hmul :
      (idealFrobeniusFiltration (P.asIdeal.absNorm ^ k - 1) I).absNorm =
        (idealFrobeniusFiltration (P.asIdeal.absNorm ^ k) I).absNorm *
          (if P.asIdeal ^ k ∣ I then P.asIdeal.absNorm else 1) by
    rw [hmul, Nat.mul_div_cancel_left _ hden_pos]
  rw [absNorm_idealFrobeniusFiltration hI, absNorm_idealFrobeniusFiltration hI,
    pow_dvd_iff_le_idealVal hI P k]
  by_cases hPI : P ∈ primeSupport I
  · rw [← Finset.mul_prod_erase (primeSupport I) _ hPI,
      ← Finset.mul_prod_erase (primeSupport I) _ hPI]
    have hrest :
        (∏ Q ∈ (primeSupport I).erase P,
            Q.asIdeal.absNorm ^
              (idealVal Q I -
                Nat.log Q.asIdeal.absNorm (P.asIdeal.absNorm ^ k - 1))) =
          ∏ Q ∈ (primeSupport I).erase P,
            Q.asIdeal.absNorm ^
              (idealVal Q I -
                Nat.log Q.asIdeal.absNorm (P.asIdeal.absNorm ^ k)) := by
      refine Finset.prod_congr rfl fun Q hQ => ?_
      rcases Finset.mem_erase.mp hQ with ⟨hQP, hQmem⟩
      rw [hlog_other Q hQmem hQP]
    rw [hrest, nat_log_pow_pred hp_norm2 hk, Nat.log_pow (by omega) k]
    split_ifs with hkle
    · have hexp : idealVal P I - (k - 1) = (idealVal P I - k) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    · have heq_exp : idealVal P I - (k - 1) = idealVal P I - k := by omega
      rw [heq_exp, mul_one]
  · have hv0 : idealVal P I = 0 :=
      idealVal_eq_zero_of_not_mem_primeSupport hI hPI
    have hnot_le : ¬ k ≤ idealVal P I := by omega
    simp only [hnot_le, ↓reduceIte, mul_one]
    refine Finset.prod_congr rfl fun Q hQ => ?_
    have hQP : Q ≠ P := fun h => hPI (h ▸ hQ)
    rw [hlog_other Q hQ hQP]

/-- **Unit Collapse at the Ideal Norm (`d = N I`):**
For every nonzero ideal `I : Ideal (𝓞 K)`, `idealFrobeniusFiltration (N I) I = ⊤`. -/
theorem idealFrobeniusFiltration_absNorm_self {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    idealFrobeniusFiltration I.absNorm I = ⊤ := by
  simp only [idealFrobeniusFiltration, hI, ↓reduceIte, ← Ideal.one_eq_top]
  refine Finset.prod_eq_one fun P hP => ?_
  have hdvd_norm : P.asIdeal.absNorm ^ idealVal P I ∣ I.absNorm := by
    rw [absNorm_eq_prod_primeSupport hI]
    exact Finset.dvd_prod_of_mem _ hP
  have hle_norm : P.asIdeal.absNorm ^ idealVal P I ≤ I.absNorm :=
    Nat.le_of_dvd (absNorm_pos_of_ne_bot hI) hdvd_norm
  have hle_log : idealVal P I ≤ Nat.log P.asIdeal.absNorm I.absNorm :=
    Nat.le_log_of_pow_le (one_lt_prime_absNorm P) hle_norm
  have hsub0 : idealVal P I - Nat.log P.asIdeal.absNorm I.absNorm = 0 := by omega
  rw [hsub0, pow_zero]

/-- At `d = N I` (`I ≠ ⊥`), `(idealFrobeniusFiltration I.absNorm I).absNorm = 1`. -/
theorem absNorm_idealFrobeniusFiltration_self {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    (idealFrobeniusFiltration I.absNorm I).absNorm = 1 := by
  rw [idealFrobeniusFiltration_absNorm_self hI, Ideal.absNorm_top]

end IdealFiltration

/-! ## Section 3: Exact Dedekind Ideal von Mangoldt Terminal Jump & `K = ℚ` Compatibility -/

section TerminalJumpAndRationals

variable {K : Type*} [Field K] [NumberField K]

/-- Uniqueness of prime-power ideal representation `P₁^{k₁} = P₂^{k₂}` (`k₁, k₂ ≥ 1`). -/
theorem prime_pow_eq_imp {P₁ P₂ : HeightOneSpectrum (𝓞 K)} {k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (_hk₂ : 1 ≤ k₂) (heq : P₁.asIdeal ^ k₁ = P₂.asIdeal ^ k₂) :
    P₁ = P₂ ∧ k₁ = k₂ := by
  have hPeq : P₁ = P₂ := by
    by_contra hne
    have hv := congrArg (idealVal P₁) heq
    rw [idealVal_prime_pow_self, idealVal_prime_pow_of_ne hne] at hv
    omega
  subst hPeq
  have hv := congrArg (idealVal P₁) heq
  rw [idealVal_prime_pow_self, idealVal_prime_pow_self] at hv
  exact ⟨rfl, hv⟩

/-- Dedekind ideal von Mangoldt function `Λ_K(I)`: `log(N P)` when `I = P^k` (`k ≥ 1`)
and `0` otherwise. -/
noncomputable def idealVonMangoldt (I : Ideal (𝓞 K)) : ℝ := by
  classical
  exact if h : ∃ (P : HeightOneSpectrum (𝓞 K)) (k : ℕ), 1 ≤ k ∧ I = P.asIdeal ^ k
    then Real.log (Classical.choose h).asIdeal.absNorm
    else 0

/-- Evaluation of `idealVonMangoldt` on a positive power `P^k` (`1 ≤ k`). -/
theorem idealVonMangoldt_prime_pow (P : HeightOneSpectrum (𝓞 K)) {k : ℕ} (hk : 1 ≤ k) :
    idealVonMangoldt (P.asIdeal ^ k) = Real.log P.asIdeal.absNorm := by
  classical
  have hex : ∃ (Q : HeightOneSpectrum (𝓞 K)) (m : ℕ),
      1 ≤ m ∧ P.asIdeal ^ k = Q.asIdeal ^ m := ⟨P, k, hk, rfl⟩
  simp only [idealVonMangoldt, hex, ↓reduceDIte]
  rcases Classical.choose_spec hex with ⟨m, hm, heq⟩
  have hPQ : P = Classical.choose hex := (prime_pow_eq_imp hk hm heq).1
  exact congrArg (fun Q : HeightOneSpectrum (𝓞 K) ↦
    Real.log (Q.asIdeal.absNorm : ℝ)) hPQ.symm

/-- Evaluation of `idealVonMangoldt` on any ideal not of the form `P^k` (`k ≥ 1`). -/
theorem idealVonMangoldt_of_not_prime_pow {I : Ideal (𝓞 K)}
    (h : ¬ ∃ (P : HeightOneSpectrum (𝓞 K)) (k : ℕ), 1 ≤ k ∧ I = P.asIdeal ^ k) :
    idealVonMangoldt I = 0 := by
  classical
  simp [idealVonMangoldt, h]

/-- `idealVonMangoldt I` is nonnegative for every `I : Ideal (𝓞 K)`. -/
theorem idealVonMangoldt_nonneg (I : Ideal (𝓞 K)) :
    0 ≤ idealVonMangoldt I := by
  classical
  unfold idealVonMangoldt
  split_ifs with h
  · refine Real.log_nonneg ?_
    have h2 := two_le_prime_absNorm (Classical.choose h)
    exact_mod_cast (by omega : 1 ≤ (Classical.choose h).asIdeal.absNorm)
  · exact le_rfl

/-- For every nonzero ideal `I`, `idealVonMangoldt I ≤ log(N I)`. -/
theorem idealVonMangoldt_le_log_absNorm {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    idealVonMangoldt I ≤ Real.log I.absNorm := by
  classical
  by_cases h : ∃ (P : HeightOneSpectrum (𝓞 K)) (k : ℕ), 1 ≤ k ∧ I = P.asIdeal ^ k
  · rcases h with ⟨P, k, hk, rfl⟩
    rw [idealVonMangoldt_prime_pow P hk, map_pow]
    refine Real.log_le_log ?_ ?_
    · have h2 := two_le_prime_absNorm P
      exact_mod_cast (by omega : 0 < P.asIdeal.absNorm)
    · have h2 := two_le_prime_absNorm P
      have hle_nat : P.asIdeal.absNorm ≤ P.asIdeal.absNorm ^ k := by
        calc P.asIdeal.absNorm
            = P.asIdeal.absNorm ^ 1 := (pow_one _).symm
          _ ≤ P.asIdeal.absNorm ^ k := Nat.pow_le_pow_right (by omega) hk
      exact_mod_cast hle_nat
  · rw [idealVonMangoldt_of_not_prime_pow h]
    refine Real.log_nonneg ?_
    have hpos := absNorm_pos_of_ne_bot hI
    exact_mod_cast hpos

/-- Just below `N(P^k)` (`1 ≤ k`), `idealFrobeniusFiltration (N(P^k) - 1) (P^k) = P`. -/
theorem idealFrobeniusFiltration_pred_absNorm_prime_pow
    (P : HeightOneSpectrum (𝓞 K)) {k : ℕ} (hk : 1 ≤ k) :
    idealFrobeniusFiltration ((P.asIdeal ^ k).absNorm - 1) (P.asIdeal ^ k) =
      P.asIdeal := by
  have hne : P.asIdeal ^ k ≠ ⊥ := pow_ne_zero k P.ne_bot
  have hq2 : 2 ≤ P.asIdeal.absNorm := two_le_prime_absNorm P
  simp only [idealFrobeniusFiltration, hne, ↓reduceIte,
    primeSupport_prime_pow P hk, Finset.prod_singleton,
    idealVal_prime_pow_self, map_pow, nat_log_pow_pred hq2 hk]
  have hexp : k - (k - 1) = 1 := by omega
  rw [hexp, pow_one]

/-- Just below `N I` (`I ≠ ⊥`), if `I` is not a positive prime power `P^k`, then
`idealFrobeniusFiltration (N I - 1) I = ⊤`. -/
theorem idealFrobeniusFiltration_pred_absNorm_of_not_prime_pow {I : Ideal (𝓞 K)}
    (hI : I ≠ ⊥)
    (h : ¬ ∃ (P : HeightOneSpectrum (𝓞 K)) (k : ℕ), 1 ≤ k ∧ I = P.asIdeal ^ k) :
    idealFrobeniusFiltration (I.absNorm - 1) I = ⊤ := by
  classical
  simp only [idealFrobeniusFiltration, hI, ↓reduceIte, ← Ideal.one_eq_top]
  by_cases hcard0 : (primeSupport I).card = 0
  · rw [Finset.card_eq_zero.mp hcard0, Finset.prod_empty]
  · by_cases hcard1 : (primeSupport I).card = 1
    · rcases Finset.card_eq_one.mp hcard1 with ⟨P, hP_eq⟩
      have hmem : P ∈ primeSupport I := by rw [hP_eq]; exact Finset.mem_singleton_self P
      have hv_ne : idealVal P I ≠ 0 :=
        (idealVal_ne_zero_iff hI P).mpr ((mem_primeSupport_iff hI P).mp hmem)
      have hI_eq : I = P.asIdeal ^ idealVal P I := by
        conv_lhs => rw [← ideal_eq_prod_primeSupport hI]
        rw [hP_eq, Finset.prod_singleton]
      exact absurd ⟨P, idealVal P I, Nat.pos_of_ne_zero hv_ne, hI_eq⟩ h
    · have hcard2 : 1 < (primeSupport I).card := by omega
      refine Finset.prod_eq_one fun P hP => ?_
      rcases Finset.exists_mem_ne hcard2 P with ⟨Q, hQ, hQP⟩
      have hsub : ({P, Q} : Finset (HeightOneSpectrum (𝓞 K))) ⊆ primeSupport I := by
        intro R hR
        rcases Finset.mem_insert.mp hR with rfl | hRQ
        · exact hP
        · rw [Finset.mem_singleton.mp hRQ]; exact hQ
      have hdvd_prod :
          (∏ R ∈ ({P, Q} : Finset (HeightOneSpectrum (𝓞 K))),
              R.asIdeal.absNorm ^ idealVal R I) ∣
            I.absNorm := by
        rw [absNorm_eq_prod_primeSupport hI]
        exact Finset.prod_dvd_prod_of_subset ({P, Q} : Finset _)
          (primeSupport I) (fun R => R.asIdeal.absNorm ^ idealVal R I) hsub
      rw [Finset.prod_pair hQP.symm] at hdvd_prod
      have hQ_val : 1 ≤ idealVal Q I :=
        Nat.pos_of_ne_zero
          ((idealVal_ne_zero_iff hI Q).mpr ((mem_primeSupport_iff hI Q).mp hQ))
      have hQ_norm2 : 2 ≤ Q.asIdeal.absNorm := two_le_prime_absNorm Q
      have hQ_pow2 : 2 ≤ Q.asIdeal.absNorm ^ idealVal Q I := by
        calc 2 ≤ Q.asIdeal.absNorm := hQ_norm2
          _ = Q.asIdeal.absNorm ^ 1 := (pow_one _).symm
          _ ≤ Q.asIdeal.absNorm ^ idealVal Q I :=
              Nat.pow_le_pow_right (by omega) hQ_val
      have hP_pow1 : 1 ≤ P.asIdeal.absNorm ^ idealVal P I :=
        Nat.one_le_pow _ _ (by have := two_le_prime_absNorm P; omega)
      have hle_norm :
          P.asIdeal.absNorm ^ idealVal P I * Q.asIdeal.absNorm ^ idealVal Q I ≤
            I.absNorm :=
        Nat.le_of_dvd (absNorm_pos_of_ne_bot hI) hdvd_prod
      have h2mul :
          2 * P.asIdeal.absNorm ^ idealVal P I ≤ I.absNorm := by
        calc 2 * P.asIdeal.absNorm ^ idealVal P I
            = P.asIdeal.absNorm ^ idealVal P I * 2 := mul_comm _ _
          _ ≤ P.asIdeal.absNorm ^ idealVal P I *
                (Q.asIdeal.absNorm ^ idealVal Q I) :=
              Nat.mul_le_mul_left _ hQ_pow2
          _ ≤ I.absNorm := hle_norm
      have hle_pred : P.asIdeal.absNorm ^ idealVal P I ≤ I.absNorm - 1 := by omega
      have hle_log : idealVal P I ≤ Nat.log P.asIdeal.absNorm (I.absNorm - 1) :=
        Nat.le_log_of_pow_le (one_lt_prime_absNorm P) hle_pred
      have h0 : idealVal P I - Nat.log P.asIdeal.absNorm (I.absNorm - 1) = 0 := by omega
      rw [h0, pow_zero]

/-- **Unconditional Dedekind Ideal von Mangoldt Terminal Jump Theorem (`Frobenius-legs` §3):**
For every nonzero ideal `I : Ideal (𝓞 K)`,
`log (N G_{N I - 1}(I) / N G_{N I}(I)) = Λ_K(I)`. -/
theorem log_idealFrobeniusFiltration_terminal_jump {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    Real.log
        (((idealFrobeniusFiltration (I.absNorm - 1) I).absNorm : ℝ) /
          ((idealFrobeniusFiltration I.absNorm I).absNorm : ℝ)) =
      idealVonMangoldt I := by
  classical
  rw [absNorm_idealFrobeniusFiltration_self hI, Nat.cast_one, div_one]
  by_cases h : ∃ (P : HeightOneSpectrum (𝓞 K)) (k : ℕ), 1 ≤ k ∧ I = P.asIdeal ^ k
  · rcases h with ⟨P, k, hk, rfl⟩
    rw [idealFrobeniusFiltration_pred_absNorm_prime_pow P hk,
      idealVonMangoldt_prime_pow P hk]
  · rw [idealFrobeniusFiltration_pred_absNorm_of_not_prime_pow hI h,
      Ideal.absNorm_top, Nat.cast_one, Real.log_one,
      idealVonMangoldt_of_not_prime_pow h]

/-! ### Rational Compatibility (`K = ℚ`) with `binomGcd` & `ArithmeticFunction.vonMangoldt` -/

/-- Every height-one prime ideal `P : HeightOneSpectrum (𝓞 ℚ)` has prime absolute norm. -/
theorem rat_prime_absNorm_prime (P : HeightOneSpectrum (𝓞 ℚ)) :
    P.asIdeal.absNorm.Prime := by
  set p := P.asIdeal.absNorm
  have hp2 : 2 ≤ p := two_le_prime_absNorm P
  rw [Nat.prime_def_lt']
  refine ⟨hp2, fun m hm2 hmp hdvd => ?_⟩
  rcases hdvd with ⟨q, hpq⟩
  have hmem_prod : ((m : 𝓞 ℚ) * (q : 𝓞 ℚ)) ∈ P.asIdeal := by
    have hspan := ArithmeticJets.RationalERH.rational_span_absNorm P.asIdeal
    have hp_mem : (p : 𝓞 ℚ) ∈ P.asIdeal := by
      rw [← hspan]
      exact Ideal.mem_span_singleton_self _
    have hcast : (p : 𝓞 ℚ) = (m : 𝓞 ℚ) * (q : 𝓞 ℚ) := by exact_mod_cast hpq
    rwa [← hcast]
  rcases P.isPrime.mem_or_mem hmem_prod with hm_mem | hq_mem
  · have hle : Ideal.span {(m : 𝓞 ℚ)} ≤ P.asIdeal :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hm_mem)
    have hdvd_m : p ∣ (Ideal.span {(m : 𝓞 ℚ)}).absNorm :=
      map_dvd Ideal.absNorm (Ideal.dvd_iff_le.mpr hle)
    rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, Module.finrank_self,
      pow_one] at hdvd_m
    have hple : p ≤ m := Nat.le_of_dvd (by omega) hdvd_m
    omega
  · have hle : Ideal.span {(q : 𝓞 ℚ)} ≤ P.asIdeal :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hq_mem)
    have hdvd_q : p ∣ (Ideal.span {(q : 𝓞 ℚ)}).absNorm :=
      map_dvd Ideal.absNorm (Ideal.dvd_iff_le.mpr hle)
    rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, Module.finrank_self,
      pow_one] at hdvd_q
    have hq_pos : 0 < q := by
      by_contra hq0
      have hqz : q = 0 := by omega
      rw [hqz, mul_zero] at hpq
      omega
    have hple : p ≤ q := Nat.le_of_dvd hq_pos hdvd_q
    have hpm : m * q ≤ 1 * q := by simpa [hpq] using hple
    have hm1 : m ≤ 1 := Nat.le_of_mul_le_mul_right hpm hq_pos
    omega

/-- Height-one primes of `𝓞 ℚ` are uniquely determined by their absolute norm. -/
theorem rat_prime_absNorm_injective :
    Function.Injective (fun P : HeightOneSpectrum (𝓞 ℚ) ↦ P.asIdeal.absNorm) := by
  intro P₁ P₂ heq
  dsimp at heq
  apply HeightOneSpectrum.ext
  rw [← ArithmeticJets.RationalERH.rational_span_absNorm P₁.asIdeal,
    ← ArithmeticJets.RationalERH.rational_span_absNorm P₂.asIdeal, heq]

/-- **Compatibility of `idealFrobeniusFiltration` over `ℚ` with `n / gcd(n, lcm(1, ..., d))`:**
For all `d : ℕ` and `1 ≤ n`,
`N (idealFrobeniusFiltration d ((n))) = n / gcd(n, Nat.lcmUpto d)`. -/
theorem rat_absNorm_idealFrobeniusFiltration_eq (d : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (idealFrobeniusFiltration d (Ideal.span {(n : 𝓞 ℚ)})).absNorm =
      n / Nat.gcd n (Nat.lcmUpto d) := by
  set I : Ideal (𝓞 ℚ) := Ideal.span {(n : 𝓞 ℚ)}
  have hInorm : I.absNorm = n := by
    dsimp [I]
    rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, Module.finrank_self, pow_one]
  have hI_ne : I ≠ ⊥ := by
    intro hbot
    rw [hbot, Ideal.absNorm_bot] at hInorm
    omega
  have hlhs_ne : (idealFrobeniusFiltration d I).absNorm ≠ 0 :=
    absNorm_ne_zero_of_ne_bot (idealFrobeniusFiltration_ne_bot hI_ne d)
  have hn0 : n ≠ 0 := by omega
  have hL0 : Nat.lcmUpto d ≠ 0 := (Nat.lcmUpto_pos d).ne'
  have hrhs_ne : n / Nat.gcd n (Nat.lcmUpto d) ≠ 0 :=
    Nat.div_ne_zero_iff.mpr ⟨Nat.gcd_ne_zero_left hn0,
      Nat.gcd_le_left (Nat.lcmUpto d) (by omega)⟩
  have hsum_apply :
      ∀ (s : Finset (HeightOneSpectrum (𝓞 ℚ))) (g : HeightOneSpectrum (𝓞 ℚ) → ℕ) (p : ℕ),
        (∏ P ∈ s, P.asIdeal.absNorm ^ g P).factorization p =
          ∑ P ∈ s, g P * (P.asIdeal.absNorm.factorization p) := by
    intro s g p
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert P t hPt ih =>
        have hP0 : P.asIdeal.absNorm ^ g P ≠ 0 :=
          pow_ne_zero _ (by have := two_le_prime_absNorm P; omega)
        have ht0 : (∏ Q ∈ t, Q.asIdeal.absNorm ^ g Q) ≠ 0 :=
          (Finset.prod_pos fun Q _ =>
            Nat.pow_pos (by have := two_le_prime_absNorm Q; omega)).ne'
        rw [Finset.prod_insert hPt, Nat.factorization_mul hP0 ht0,
          Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply,
          smul_eq_mul, ih, Finset.sum_insert hPt]
  refine Nat.eq_of_factorization_eq hlhs_ne hrhs_ne fun p => ?_
  by_cases hp : p.Prime
  · rw [Nat.factorization_div (Nat.gcd_dvd_left _ _), Finsupp.tsub_apply,
      Nat.factorization_gcd hn0 hL0, Finsupp.inf_apply,
      Nat.factorization_lcmUpto d hp, absNorm_idealFrobeniusFiltration hI_ne]
    have hn_fac :
        n.factorization p =
          ∑ P ∈ primeSupport I,
            idealVal P I * (P.asIdeal.absNorm.factorization p) := by
      rw [← hInorm, absNorm_eq_prod_primeSupport hI_ne, hsum_apply]
    rw [hsum_apply, hn_fac]
    by_cases hex : ∃ P ∈ primeSupport I, P.asIdeal.absNorm = p
    · rcases hex with ⟨P₀, hP₀_mem, hP₀_eq⟩
      have hsingle :
          ∀ f : HeightOneSpectrum (𝓞 ℚ) → ℕ,
            (∑ P ∈ primeSupport I, f P * (P.asIdeal.absNorm.factorization p)) = f P₀ := by
        intro f
        rw [Finset.sum_eq_single P₀]
        · rw [hP₀_eq, hp.factorization_self, mul_one]
        · intro Q _ hQP₀
          have hQp_ne : Q.asIdeal.absNorm ≠ p := fun h =>
            hQP₀ (rat_prime_absNorm_injective (h.trans hP₀_eq.symm))
          have hQ_prime := rat_prime_absNorm_prime Q
          have hzf : Q.asIdeal.absNorm.factorization p = 0 :=
            Nat.factorization_eq_zero_of_not_dvd fun hd =>
              hQp_ne ((Nat.prime_dvd_prime_iff_eq hp hQ_prime).mp hd).symm
          rw [hzf, mul_zero]
        · intro hnot
          exact absurd hP₀_mem hnot
      rw [hsingle, hsingle, hP₀_eq]
      omega
    · have hzero :
          ∀ f : HeightOneSpectrum (𝓞 ℚ) → ℕ,
            (∑ P ∈ primeSupport I, f P * (P.asIdeal.absNorm.factorization p)) = 0 := by
        intro f
        refine Finset.sum_eq_zero fun Q hQ => ?_
        have hQp_ne : Q.asIdeal.absNorm ≠ p := fun h => hex ⟨Q, hQ, h⟩
        have hQ_prime := rat_prime_absNorm_prime Q
        have hzf : Q.asIdeal.absNorm.factorization p = 0 :=
          Nat.factorization_eq_zero_of_not_dvd fun hd =>
            hQp_ne ((Nat.prime_dvd_prime_iff_eq hp hQ_prime).mp hd).symm
        rw [hzf, mul_zero]
      rw [hzero, hzero]
      omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- **Compatibility of `idealVonMangoldt` over `ℚ` with `ArithmeticFunction.vonMangoldt`:**
For every `1 ≤ n`, `idealVonMangoldt ((n : 𝓞 ℚ)) = Λ(n)`. -/
theorem rat_idealVonMangoldt_eq_vonMangoldt {n : ℕ} (hn : 1 ≤ n) :
    idealVonMangoldt (Ideal.span {(n : 𝓞 ℚ)}) = ArithmeticFunction.vonMangoldt n := by
  set I : Ideal (𝓞 ℚ) := Ideal.span {(n : 𝓞 ℚ)}
  have hInorm : I.absNorm = n := by
    dsimp [I]
    rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, Module.finrank_self, pow_one]
  have hI_ne : I ≠ ⊥ := by
    intro hbot
    rw [hbot, Ideal.absNorm_bot] at hInorm
    omega
  rw [← log_idealFrobeniusFiltration_terminal_jump hI_ne, hInorm,
    rat_absNorm_idealFrobeniusFiltration_eq (n - 1) hn,
    rat_absNorm_idealFrobeniusFiltration_eq n hn]
  have hn_dvd_L : n ∣ Nat.lcmUpto n :=
    Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩)
  rw [Nat.gcd_eq_left hn_dvd_L, Nat.div_self hn, Nat.cast_one, div_one]
  by_cases hn1 : n = 1
  · subst hn1
    simp [ArithmeticFunction.vonMangoldt_apply]
  · have hn2 : 2 ≤ n := by omega
    rw [ArithmeticFunction.vonMangoldt_apply]
    split_ifs with hpp
    · rcases hpp with ⟨p, k, hp_irr, hk, rfl⟩
      have hp : p.Prime := Nat.prime_iff.mpr hp_irr
      have hmf_prime : (p ^ k).minFac.Prime := Nat.minFac_prime (by omega)
      have hmf_eq : (p ^ k).minFac = p :=
        (Nat.prime_dvd_prime_iff_eq hmf_prime hp).mp
          (hmf_prime.dvd_of_dvd_pow (Nat.minFac_dvd (p ^ k)))
      rw [hmf_eq]
      have hquo_eq : p ^ k / Nat.gcd (p ^ k) (Nat.lcmUpto (p ^ k - 1)) = p := by
        have hq_ne : p ^ k / Nat.gcd (p ^ k) (Nat.lcmUpto (p ^ k - 1)) ≠ 0 :=
          Nat.div_ne_zero_iff.mpr ⟨Nat.gcd_ne_zero_left (by omega),
            Nat.gcd_le_left _ (by omega)⟩
        refine Nat.eq_of_factorization_eq hq_ne hp.ne_zero fun q => ?_
        by_cases hq : q.Prime
        · rw [Nat.factorization_div (Nat.gcd_dvd_left _ _), Finsupp.tsub_apply,
            Nat.factorization_gcd (by omega) (Nat.lcmUpto_pos _).ne',
            Finsupp.inf_apply, Nat.factorization_lcmUpto _ hq,
            Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
          by_cases hqp : q = p
          · subst hqp
            rw [hq.factorization_self, mul_one, nat_log_pow_pred hq.two_le hk]
            omega
          · have hzero : p.factorization q = 0 :=
              Nat.factorization_eq_zero_of_not_dvd fun hd =>
                hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp hd)
            rw [hzero, mul_zero]
            omega
        · simp [Nat.factorization_eq_zero_of_not_prime _ hq]
      rw [hquo_eq]
    · have hdvd_pred : n ∣ Nat.lcmUpto (n - 1) := by
        refine (Nat.factorization_le_iff_dvd (by omega)
          (Nat.lcmUpto_pos _).ne').mp fun p => ?_
        by_cases hp : p.Prime
        · by_cases hfp0 : n.factorization p = 0
          · simp [hfp0]
          · set k := n.factorization p
            have hk_pos : 0 < k := Nat.pos_of_ne_zero hfp0
            have hpk_dvd : p ^ k ∣ n :=
              (hp.pow_dvd_iff_le_factorization (by omega)).mpr le_rfl
            have hpk_le : p ^ k ≤ n := Nat.le_of_dvd (by omega) hpk_dvd
            have hpk_ne : p ^ k ≠ n := fun heq =>
              hpp ⟨p, k, Nat.prime_iff.mp hp, hk_pos, heq⟩
            rw [Nat.factorization_lcmUpto _ hp]
            exact Nat.le_log_of_pow_le hp.one_lt (by omega)
        · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
      rw [Nat.gcd_eq_left hdvd_pred, Nat.div_self (by omega), Nat.cast_one,
        Real.log_one]

end TerminalJumpAndRationals

/-! ## Section 4: Absolute Convergence & Dedekind Zeta Logarithmic Derivative (`Re s > 1`) -/

section DedekindZetaLogDeriv

variable {K : Type*} [Field K] [NumberField K]

/-- **Local Euler-Factor Geometric `HasSum` Identity (`0 < s`):**
For every `P : HeightOneSpectrum (𝓞 K)` (`q = N P ≥ 2`) and `0 < s`,
`∑_{k = 0}^∞ log q / ((q^(k + 1))^s) = log q / (q^s - 1)`. -/
theorem local_euler_hasSum (P : HeightOneSpectrum (𝓞 K)) {s : ℝ} (hs : 0 < s) :
    HasSum
      (fun k : ℕ ↦
        Real.log P.asIdeal.absNorm / (((P.asIdeal.absNorm ^ (k + 1) : ℕ) : ℝ) ^ s))
      (Real.log P.asIdeal.absNorm / ((P.asIdeal.absNorm : ℝ) ^ s - 1)) := by
  set q : ℝ := (P.asIdeal.absNorm : ℝ)
  have hq2 : (2 : ℝ) ≤ q := Nat.ofNat_le_cast.mpr (two_le_prime_absNorm P)
  have hq_pos : 0 < q := by linarith
  have hqs_gt1 : 1 < q ^ s := Real.one_lt_rpow (by linarith) hs
  have hr_nonneg : 0 ≤ (q ^ s)⁻¹ := inv_nonneg.mpr (by linarith)
  have hr_lt1 : (q ^ s)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hqs_gt1
  have hgeom := (hasSum_geometric_of_lt_one hr_nonneg hr_lt1).mul_left
    (Real.log q * (q ^ s)⁻¹)
  have hval :
      Real.log q * (q ^ s)⁻¹ * (1 - (q ^ s)⁻¹)⁻¹ = Real.log q / (q ^ s - 1) := by
    have hqs_ne : q ^ s ≠ 0 := by linarith
    have hsub_ne : q ^ s - 1 ≠ 0 := by linarith
    have h1sub_ne : 1 - (q ^ s)⁻¹ ≠ 0 := by linarith
    field_simp
  rw [hval] at hgeom
  have hfun :
      (fun k : ℕ ↦ Real.log q * (q ^ s)⁻¹ * ((q ^ s)⁻¹) ^ k) =
        fun k : ℕ ↦
          Real.log P.asIdeal.absNorm /
            (((P.asIdeal.absNorm ^ (k + 1) : ℕ) : ℝ) ^ s) := by
    ext k
    have hpow : (((P.asIdeal.absNorm ^ (k + 1) : ℕ) : ℝ) ^ s) = (q ^ s) ^ (k + 1) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast q (k + 1), ← Real.rpow_mul hq_pos.le,
        mul_comm ((k + 1 : ℕ) : ℝ) s, Real.rpow_mul hq_pos.le, Real.rpow_natCast]
    rw [hpow, pow_succ', inv_pow, div_eq_mul_inv, mul_inv]
    ring
  rwa [hfun] at hgeom

/-- **Local Euler-Factor `HasDerivAt` Identity (`0 < s`):**
`d/dσ [-log(1 - (N P)^(-σ))]|_{σ = s} = - log(N P) / ((N P)^s - 1)`. -/
theorem local_euler_hasDerivAt (P : HeightOneSpectrum (𝓞 K)) {s : ℝ} (hs : 0 < s) :
    HasDerivAt
      (fun σ : ℝ ↦ -Real.log (1 - (P.asIdeal.absNorm : ℝ) ^ (-σ)))
      (-(Real.log P.asIdeal.absNorm / ((P.asIdeal.absNorm : ℝ) ^ s - 1))) s := by
  set q : ℝ := (P.asIdeal.absNorm : ℝ)
  have hq2 : (2 : ℝ) ≤ q := Nat.ofNat_le_cast.mpr (two_le_prime_absNorm P)
  have hq_pos : 0 < q := by linarith
  have hfun_eq :
      (fun σ : ℝ ↦ 1 - q ^ (-σ)) =
        fun σ : ℝ ↦ 1 - Real.exp (-(Real.log q) * σ) := by
    ext σ
    rw [Real.rpow_def_of_pos hq_pos]
    ring_nf
  have hexp_deriv :
      HasDerivAt (fun σ : ℝ ↦ Real.exp (-(Real.log q) * σ))
        (-(Real.log q) * q ^ (-s)) s := by
    have hlin : HasDerivAt (fun σ : ℝ ↦ -(Real.log q) * σ) (-(Real.log q)) s := by
      simpa using (hasDerivAt_id s).const_mul (-(Real.log q))
    have hd := hlin.exp
    have hexp_val : Real.exp (-(Real.log q) * s) = q ^ (-s) := by
      rw [Real.rpow_def_of_pos hq_pos]
      ring_nf
    rw [hexp_val, mul_comm] at hd
    exact hd
  have h1sub_deriv :
      HasDerivAt (fun σ : ℝ ↦ 1 - q ^ (-σ)) (Real.log q * q ^ (-s)) s := by
    rw [hfun_eq]
    simpa using hexp_deriv.const_sub (1 : ℝ)
  have hq_neg_lt1 : q ^ (-s) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
  have h1sub_ne : 1 - q ^ (-s) ≠ 0 := by linarith
  have hlog_deriv := (h1sub_deriv.log h1sub_ne).neg
  have hderiv_val :
      -(Real.log q * q ^ (-s) / (1 - q ^ (-s))) = -(Real.log q / (q ^ s - 1)) := by
    have hqs_pos : 0 < q ^ s := Real.rpow_pos_of_pos hq_pos s
    have hprod : q ^ (-s) * q ^ s = 1 := by
      rw [← Real.rpow_add hq_pos, neg_add_cancel, Real.rpow_zero]
    have hden_eq : (1 - q ^ (-s)) * q ^ s = q ^ s - 1 := by
      calc (1 - q ^ (-s)) * q ^ s
          = q ^ s - q ^ (-s) * q ^ s := by ring
        _ = q ^ s - 1 := by rw [hprod]
    congr 1
    rw [← hden_eq, ← mul_div_mul_right _ _ hqs_pos.ne', mul_assoc, hprod, mul_one]
  rwa [hderiv_val] at hlog_deriv

/-- Finiteness of height-one prime ideals of `𝓞 K` with absolute norm at most `B`. -/
theorem finite_primes_absNorm_le (K : Type*) [Field K] [NumberField K] (B : ℕ) :
    {P : HeightOneSpectrum (𝓞 K) | P.asIdeal.absNorm ≤ B}.Finite := by
  have hunion :
      {P : HeightOneSpectrum (𝓞 K) | P.asIdeal.absNorm ≤ B} ⊆
        ⋃ b ∈ Finset.range (B + 1),
          {P : HeightOneSpectrum (𝓞 K) | P.asIdeal.absNorm = b} := by
    intro P hP
    have hPB : P.asIdeal.absNorm ≤ B := hP
    rw [Set.mem_iUnion₂]
    exact ⟨P.asIdeal.absNorm, Finset.mem_range.mpr (by omega), rfl⟩
  refine Set.Finite.subset ((Finset.finite_toSet _).biUnion fun b _ => ?_) hunion
  have hfin_ideal : {I : Ideal (𝓞 K) | I.absNorm = b}.Finite :=
    Ring.HasFiniteQuotients.finite_absNorm_eq b
  exact hfin_ideal.preimage HeightOneSpectrum.asIdeal_injective.injOn

/-- Finite set of height-one prime ideals of `𝓞 K` of absolute norm `≤ B`. -/
noncomputable def primesThrough (K : Type*) [Field K] [NumberField K] (B : ℕ) :
    Finset (HeightOneSpectrum (𝓞 K)) :=
  (finite_primes_absNorm_le K B).toFinset

/-- **Finite-Cutoff Euler-Product Logarithmic Derivative (`0 < s`):**
`d/dσ [log ∏_{N P ≤ B} (1 - (N P)^(-σ))⁻¹]|_{σ = s} = - ∑_{N P ≤ B} log(N P) / ((N P)^s - 1)`. -/
theorem finite_euler_log_hasDerivAt (B : ℕ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt
      (fun σ : ℝ ↦
        Real.log (∏ P ∈ primesThrough K B, (1 - (P.asIdeal.absNorm : ℝ) ^ (-σ))⁻¹))
      (-(∑ P ∈ primesThrough K B,
        Real.log P.asIdeal.absNorm / ((P.asIdeal.absNorm : ℝ) ^ s - 1))) s := by
  have hsum_deriv :
      HasDerivAt
        (fun σ : ℝ ↦
          ∑ P ∈ primesThrough K B, -Real.log (1 - (P.asIdeal.absNorm : ℝ) ^ (-σ)))
        (∑ P ∈ primesThrough K B,
          -(Real.log P.asIdeal.absNorm / ((P.asIdeal.absNorm : ℝ) ^ s - 1))) s := by
    have hraw := HasDerivAt.sum fun P (_ : P ∈ primesThrough K B) =>
      local_euler_hasDerivAt P hs
    have hfn :
        (∑ P ∈ primesThrough K B,
            fun σ : ℝ ↦ -Real.log (1 - (P.asIdeal.absNorm : ℝ) ^ (-σ))) =
          fun σ : ℝ ↦
            ∑ P ∈ primesThrough K B,
              -Real.log (1 - (P.asIdeal.absNorm : ℝ) ^ (-σ)) := by
      ext σ
      simp [Finset.sum_apply]
    rwa [hfn] at hraw
  rw [Finset.sum_neg_distrib] at hsum_deriv
  have hnhd :
      (fun σ : ℝ ↦
        Real.log (∏ P ∈ primesThrough K B, (1 - (P.asIdeal.absNorm : ℝ) ^ (-σ))⁻¹))
        =ᶠ[nhds s]
      (fun σ : ℝ ↦
        ∑ P ∈ primesThrough K B, -Real.log (1 - (P.asIdeal.absNorm : ℝ) ^ (-σ))) := by
    filter_upwards [lt_mem_nhds hs] with σ hσ
    have hpos :
        ∀ P ∈ primesThrough K B, (0 : ℝ) < 1 - (P.asIdeal.absNorm : ℝ) ^ (-σ) := by
      intro P _
      have hq2 : (2 : ℝ) ≤ (P.asIdeal.absNorm : ℝ) := by
        have := two_le_prime_absNorm P
        exact_mod_cast this
      have hlt1 : (P.asIdeal.absNorm : ℝ) ^ (-σ) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
      linarith
    rw [Real.log_prod fun P hP => inv_ne_zero (hpos P hP).ne']
    refine Finset.sum_congr rfl fun P _ => Real.log_inv _
  exact hsum_deriv.congr_of_eventuallyEq hnhd

/-- Bound `log x ≤ x^δ / δ` for all `1 ≤ x` and `0 < δ`. -/
lemma log_le_rpow_div {x δ : ℝ} (hx : 1 ≤ x) (hδ : 0 < δ) :
    Real.log x ≤ x ^ δ / δ := by
  have hx_pos : 0 < x := by linarith
  have hxd_pos : 0 < x ^ δ := Real.rpow_pos_of_pos hx_pos δ
  have hlog_pow : Real.log (x ^ δ) = δ * Real.log x := by
    rw [Real.log_rpow hx_pos, mul_comm]
  have hle_sub : Real.log (x ^ δ) ≤ x ^ δ - 1 :=
    Real.log_le_sub_one_of_pos hxd_pos
  rw [le_div_iff₀ hδ, mul_comm]
  linarith

/-- **Absolute Convergence of Prime-Ideal Logarithmic Weights (`1 < s`):**
`Summable (P ↦ log(N P) / ((N P)^s - 1))` over `HeightOneSpectrum (𝓞 K)`. -/
theorem summable_prime_log_div {s : ℝ} (hs : 1 < s) :
    Summable
      (fun P : HeightOneSpectrum (𝓞 K) ↦
        Real.log P.asIdeal.absNorm / ((P.asIdeal.absNorm : ℝ) ^ s - 1)) := by
  set s' : ℝ := (1 + s) / 2
  set δ : ℝ := (s - 1) / 2
  have hs' : 1 < s' := by dsimp [s']; linarith
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hbase :
      Summable (fun P : HeightOneSpectrum (𝓞 K) ↦
        (2 / δ) * (P.asIdeal.absNorm : ℝ) ^ (-s')) :=
    (ArithmeticJets.ArtinFactors.summable_prime_norm K
      (s := (s' : ℂ)) (by simpa using hs')).mul_left (2 / δ)
  refine Summable.of_nonneg_of_le (fun P => ?_) (fun P => ?_) hbase
  · have hq2 : (2 : ℝ) ≤ (P.asIdeal.absNorm : ℝ) := by
      have := two_le_prime_absNorm P
      exact_mod_cast this
    have hqs : 1 < (P.asIdeal.absNorm : ℝ) ^ s :=
      Real.one_lt_rpow (by linarith) (by linarith)
    exact div_nonneg (Real.log_nonneg (by linarith)) (by linarith)
  · set q : ℝ := (P.asIdeal.absNorm : ℝ)
    have hq2 : (2 : ℝ) ≤ q := Nat.ofNat_le_cast.mpr (two_le_prime_absNorm P)
    have hq_pos : 0 < q := by linarith
    have hqs_ge2 : 2 ≤ q ^ s := by
      calc (2 : ℝ) ≤ q := hq2
        _ = q ^ (1 : ℝ) := (Real.rpow_one q).symm
        _ ≤ q ^ s := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hden_ge : q ^ s / 2 ≤ q ^ s - 1 := by linarith
    have hnum_le : Real.log q ≤ q ^ δ / δ := log_le_rpow_div (by linarith) hδ
    have hqs_pos : 0 < q ^ s := by linarith
    calc Real.log q / (q ^ s - 1)
        ≤ (q ^ δ / δ) / (q ^ s / 2) :=
          div_le_div₀ (div_nonneg (Real.rpow_nonneg hq_pos.le δ) hδ.le)
            hnum_le (by linarith) hden_ge
      _ = (2 / δ) * (q ^ δ * (q ^ s)⁻¹) := by field_simp
      _ = (2 / δ) * q ^ (-s') := by
          rw [← Real.rpow_neg hq_pos.le, ← Real.rpow_add hq_pos]
          congr 2
          dsimp [δ, s']
          ring

/-- **Absolute Convergence of the Global Ideal Terminal-Jump Dirichlet Series (`1 < s`):**
`Summable (I ↦ (N I)^(-s) log(N G_{N I - 1}(I) / N G_{N I}(I)))` over `{I // I ≠ ⊥}`. -/
theorem summable_ideal_terminal_jump {s : ℝ} (hs : 1 < s) :
    Summable
      (fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} ↦
        ((I.1.absNorm : ℝ) ^ (-s)) *
          Real.log
            (((idealFrobeniusFiltration (I.1.absNorm - 1) I.1).absNorm : ℝ) /
              ((idealFrobeniusFiltration I.1.absNorm I.1).absNorm : ℝ))) := by
  set s' : ℝ := (1 + s) / 2
  set δ : ℝ := (s - 1) / 2
  have hs' : 1 < s' := by dsimp [s']; linarith
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hbase_all :
      Summable (fun J : Ideal (𝓞 K) ↦ (1 / δ) * (J.absNorm : ℝ) ^ (-s')) :=
    (ArithmeticJets.ArtinFactors.summable_ideal_norm K
      (s := (s' : ℂ)) (by simpa using hs')).mul_left (1 / δ)
  have hbase :
      Summable (fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} ↦
        (1 / δ) * (I.1.absNorm : ℝ) ^ (-s')) :=
    hbase_all.comp_injective Subtype.val_injective
  refine Summable.of_nonneg_of_le (fun I => ?_) (fun I => ?_) hbase
  · rw [log_idealFrobeniusFiltration_terminal_jump I.2]
    exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (idealVonMangoldt_nonneg I.1)
  · rw [log_idealFrobeniusFiltration_terminal_jump I.2]
    set n : ℝ := (I.1.absNorm : ℝ)
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (absNorm_pos_of_ne_bot I.2)
    have hn_pos : 0 < n := by linarith
    have hvm_le : idealVonMangoldt I.1 ≤ n ^ δ / δ :=
      le_trans (idealVonMangoldt_le_log_absNorm I.2) (log_le_rpow_div hn1 hδ)
    calc n ^ (-s) * idealVonMangoldt I.1
        ≤ n ^ (-s) * (n ^ δ / δ) :=
          mul_le_mul_of_nonneg_left hvm_le (Real.rpow_nonneg hn_pos.le _)
      _ = (1 / δ) * (n ^ (-s) * n ^ δ) := by ring
      _ = (1 / δ) * n ^ (-s') := by
          rw [← Real.rpow_add hn_pos]
          congr 2
          dsimp [δ, s']
          ring

/-- **Global Number-Field Mellin / Dirichlet Series Identity (`Frobenius-legs` §3, `1 < s`):**
`∑'_{I ≠ ⊥} (N I)^(-s) log(N G_{N I - 1}(I) / N G_{N I}(I)) =
 ∑'_P log(N P) / ((N P)^s - 1)`. -/
theorem dedekind_frobenius_zeta_log_deriv {s : ℝ} (hs : 1 < s) :
    (∑' I : {I : Ideal (𝓞 K) // I ≠ ⊥},
        ((I.1.absNorm : ℝ) ^ (-s)) *
          Real.log
            (((idealFrobeniusFiltration (I.1.absNorm - 1) I.1).absNorm : ℝ) /
              ((idealFrobeniusFiltration I.1.absNorm I.1).absNorm : ℝ))) =
      ∑' P : HeightOneSpectrum (𝓞 K),
        Real.log P.asIdeal.absNorm / ((P.asIdeal.absNorm : ℝ) ^ s - 1) := by
  let f : {I : Ideal (𝓞 K) // I ≠ ⊥} → ℝ := fun I =>
    ((I.1.absNorm : ℝ) ^ (-s)) *
      Real.log
        (((idealFrobeniusFiltration (I.1.absNorm - 1) I.1).absNorm : ℝ) /
          ((idealFrobeniusFiltration I.1.absNorm I.1).absNorm : ℝ))
  let φ : HeightOneSpectrum (𝓞 K) × ℕ → {I : Ideal (𝓞 K) // I ≠ ⊥} :=
    fun pk => ⟨pk.1.asIdeal ^ (pk.2 + 1), pow_ne_zero (pk.2 + 1) pk.1.ne_bot⟩
  have hφ_inj : Function.Injective φ := by
    rintro ⟨P₁, k₁⟩ ⟨P₂, k₂⟩ heq
    have hideal : P₁.asIdeal ^ (k₁ + 1) = P₂.asIdeal ^ (k₂ + 1) :=
      congrArg Subtype.val heq
    rcases prime_pow_eq_imp (by omega) (by omega) hideal with ⟨rfl, hk⟩
    exact Prod.ext rfl (by omega)
  have hsupp : Function.support f ⊆ Set.range φ := by
    intro I hI_supp
    rw [Function.mem_support] at hI_supp
    have hvm_ne : idealVonMangoldt I.1 ≠ 0 := by
      intro h0
      apply hI_supp
      dsimp [f]
      rw [log_idealFrobeniusFiltration_terminal_jump I.2, h0, mul_zero]
    by_contra hnot_range
    apply hvm_ne
    refine idealVonMangoldt_of_not_prime_pow ?_
    rintro ⟨P, m, hm, hIm⟩
    apply hnot_range
    refine ⟨(P, m - 1), Subtype.ext ?_⟩
    dsimp [φ]
    have hm1 : m - 1 + 1 = m := by omega
    rw [hm1, hIm]
  have hf_sum : Summable f := summable_ideal_terminal_jump hs
  have hcomp_sum : Summable (fun pk : HeightOneSpectrum (𝓞 K) × ℕ ↦ f (φ pk)) :=
    hf_sum.comp_injective hφ_inj
  calc (∑' I : {I : Ideal (𝓞 K) // I ≠ ⊥}, f I)
      = ∑' pk : HeightOneSpectrum (𝓞 K) × ℕ, f (φ pk) :=
        (hφ_inj.tsum_eq hsupp).symm
    _ = ∑' (P : HeightOneSpectrum (𝓞 K)) (k : ℕ), f (φ (P, k)) :=
        hcomp_sum.tsum_prod
    _ = ∑' P : HeightOneSpectrum (𝓞 K),
          Real.log P.asIdeal.absNorm / ((P.asIdeal.absNorm : ℝ) ^ s - 1) := by
        refine tsum_congr fun P => ?_
        have hterm :
            (fun k : ℕ ↦ f (φ (P, k))) =
              fun k : ℕ ↦
                Real.log P.asIdeal.absNorm /
                  (((P.asIdeal.absNorm ^ (k + 1) : ℕ) : ℝ) ^ s) := by
          ext k
          dsimp [f, φ]
          rw [log_idealFrobeniusFiltration_terminal_jump
            (pow_ne_zero (k + 1) P.ne_bot),
            idealVonMangoldt_prime_pow P (by omega), map_pow,
            Real.rpow_neg (Nat.cast_nonneg _), mul_comm, div_eq_mul_inv]
        rw [hterm]
        exact (local_euler_hasSum P (by linarith)).tsum_eq

end DedekindZetaLogDeriv

end ArithmeticJets.DedekindFrobeniusFiltration
