/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ArithmeticJets.PastenLogDerivativeAbc
public import ArithmeticJets.RationalAbc
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.NormNum.Prime

/-!
# Pasten Supremum-Norm vs Logarithmic-Norm Separation & `1/2 + ε` Box-Injection Bound

This module formalizes the unconditional separation between supremum-norm and logarithmic-norm
Pasten prime-deformation costs on squarefree semiprime triples `1 + 2 * P = q₁ * q₂`, together with
the quantitative `O_ε(c^(1/2 + ε))` two-branch supremum-norm bound under the open
`RationalAbcConjecture` and its unconditional Proth-prime sharpness when `a = 1` (Issue #281):

1. **Logarithmic vs Unweighted Supremum Prime-Deformation Norms**:
   - Defines `pastenLogNormOn` (`max_{p ∈ S} |ψ p| / p`) and `pastenSupNormOn`
     (`max_{p ∈ S} |ψ p|`), along with the infimum deformation costs `minLogDeformCost` and
     `minSupDeformCost` over all nondegenerate (`W_ψ(a, b) ≠ 0`) additive prime deformations
     `D_ψ(a) + D_ψ(b) = D_ψ(c)`.
   - Proves `2 * pastenLogNormOn ψ S ≤ pastenSupNormOn ψ S` on prime sets, integrality of
     `pastenSupNormOn`, and smooth-support transfer
     `pastenSupNormOn ψ S ≤ c^(1/2) * pastenLogNormOn ψ S` whenever `∀ p ∈ S, p^2 ≤ c`.
2. **Unconditional Squarefree `1 + 2 * P = q₁ * q₂` Separation (Pillar 1)**:
   - For every prime `P` and primes `q₁ < q₂` with `1 + 2 * P = q₁ * q₂`, proves automatic pairwise
     distinctness of `{2, P, q₁, q₂}` (`3 ≤ q₁`, `5 ≤ q₂`, `7 ≤ P`).
   - Constructs the sub-unit logarithmic witness `(ψ_2 = 0, ψ_{q₁} = 0, ψ_{q₂} = 2, ψ_P = q₁)`
     achieving `D_ψ(1) + D_ψ(2 * P) = D_ψ(q₁ * q₂)`, `W_ψ(1, 2 * P) = 2 * q₁ ≠ 0`, and
     `pastenLogNormOn ψ S = max (2 / q₂) (q₁ / P) < 3 / q₂ < 1`, alongside the universal positivity
     lower bound `1 / (4 * P) ≤ minLogDeformCost 1 (2 * P) (q₁ * q₂)`.
   - Proves the 3-stage elimination supremum-norm lower bound
     `semiprimeSupThreshold q₁ q₂ + 1 ≤ pastenSupNormOn ψ S` (forcing `ψ 2 = 0`, then `ψ q₁ = 0`,
     then `(q₁ : ℝ) ≤ |ψ P|`) for every nondegenerate additive deformation `ψ`, yielding
     `((q₂ : ℝ) / 3) * (semiprimeSupThreshold q₁ q₂ + 1) ≤ minSupDeformCost / minLogDeformCost`,
     linear-in-`c` divergence `≥ c / 9` when `q₁ * (q₁ + 2) ≤ q₂`, power-scaled exponent transfer
     on `q₁ ∈ [c^α, 2 * c^α]`, and `norm_num`-certified records `(505709, 97, 10427)` (`≥ 170307`)
     and `(3051173, 167, 36541)` (`≥ 1023148 > 10^6`).
3. **Quantitative `c^(1/2 + ε)` Two-Branch Box-Injection Bound & Proth Sharpness (Pillar 2)**:
   - Formalizes the 2D quotient-and-residue box `[0, B]²` (`exists_two_prime_box_collision`),
     proving unconditionally that whenever any prime `P ∣ a * b * c` satisfies `c < P^2` on a
     coprime two-branch triple (`2 ≤ a`, `2 ≤ b`, `a + b = c`), there exists a nondegenerate 3-prime
     deformation with `pastenSupNormOn ψ S ≤ (2 * Ω(abc) + 2) * c^(1/2)`
     (`exists_supNorm_le_sqrt_of_large_prime`).
   - Combines the large-prime box construction with smooth-support `c^(1/2)` transfer from
     logarithmic Bézout–pigeonhole lifting to deduce `pastenSupNormOn ψ S ≤ C * c^(1/2 + ε)` across
     all coprime triples with `2 ≤ a` and `2 ≤ b` assuming the open `RationalAbcConjecture`
     (`rationalAbc_imp_twoBranchSupNorm_half`).
   - Proves unconditional sharpness of `2 ≤ a ∧ 2 ≤ b`: on single-branch (`a = 1`) Proth-prime
     triples `(1, 3 * 2^k, P)` (`P = 1 + 3 * 2^k` prime, `rad(abc) = 6 * P > P`), every
     nondegenerate additive deformation satisfies `pastenSupNormOn ψ S ≥ (P - 1) / 6`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ArithmeticJets.PastenSupNormSeparation

open Finset

/-! ## Section 1: Multiplicative Prime-Deformation Derivatives, Log-Norm, & Supremum-Norm -/

/-- Pasten's prime-deformation arithmetic derivative `D_ψ(n) = ∑_{p ∣ n} v_p(n) * (n / p) * ψ(p)`
associated to a prime-weight assignment `ψ : ℕ → ℤ`. -/
def pastenDeriv (ψ : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ p ∈ n.primeFactors, (n.factorization p : ℤ) * ((n / p : ℕ) : ℤ) * ψ p

@[simp]
lemma pastenDeriv_zero (ψ : ℕ → ℤ) : pastenDeriv ψ 0 = 0 := by
  simp [pastenDeriv]

@[simp]
lemma pastenDeriv_one (ψ : ℕ → ℤ) : pastenDeriv ψ 1 = 0 := by
  simp [pastenDeriv]

lemma pastenDeriv_congr {ψ₁ ψ₂ : ℕ → ℤ} {n : ℕ}
    (h : ∀ p ∈ n.primeFactors, ψ₁ p = ψ₂ p) :
    pastenDeriv ψ₁ n = pastenDeriv ψ₂ n := by
  unfold pastenDeriv
  exact sum_congr rfl fun p hp ↦ by rw [h p hp]

/-- On any prime `p`, `D_ψ(p) = ψ(p)`. -/
theorem pastenDeriv_prime (ψ : ℕ → ℤ) {p : ℕ} (hp : p.Prime) :
    pastenDeriv ψ p = ψ p := by
  unfold pastenDeriv
  rw [hp.primeFactors, sum_singleton, hp.factorization_self, Nat.div_self hp.pos]
  ring

/-- On any prime power `p^k`, `D_ψ(p^k) = k * p^(k - 1) * ψ(p)`. -/
theorem pastenDeriv_prime_pow (ψ : ℕ → ℤ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    pastenDeriv ψ (p ^ k) = (k : ℤ) * ((p ^ (k - 1) : ℕ) : ℤ) * ψ p := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · unfold pastenDeriv
    rw [Nat.primeFactors_pow p hk, hp.primeFactors, sum_singleton, Nat.factorization_pow,
      Finsupp.coe_smul, Pi.smul_apply, hp.factorization_self, smul_eq_mul, mul_one]
    have hdiv : p ^ k / p = p ^ (k - 1) := by
      have hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel (Nat.pos_of_ne_zero hk)).symm
      conv_lhs => rw [hk1, pow_succ]
      exact Nat.mul_div_cancel _ hp.pos
    rw [hdiv]

lemma prime_mul_factorization_mul_div (x p : ℕ) :
    (p : ℤ) * ((x.factorization p : ℤ) * ((x / p : ℕ) : ℤ)) =
      (x.factorization p : ℤ) * (x : ℤ) := by
  by_cases hdvd : p ∣ x
  · have hmul : p * (x / p) = x := Nat.mul_div_cancel' hdvd
    calc (p : ℤ) * ((x.factorization p : ℤ) * ((x / p : ℕ) : ℤ))
        = (x.factorization p : ℤ) * (((p * (x / p) : ℕ) : ℤ)) := by push_cast; ring
      _ = (x.factorization p : ℤ) * (x : ℤ) := by rw [hmul]
  · rw [Nat.factorization_eq_zero_of_not_dvd hdvd]
    simp

lemma pastenDeriv_eq_sum_superset (ψ : ℕ → ℤ) {x : ℕ} {S : Finset ℕ}
    (hsub : x.primeFactors ⊆ S) :
    pastenDeriv ψ x =
      ∑ p ∈ S, (x.factorization p : ℤ) * ((x / p : ℕ) : ℤ) * ψ p := by
  unfold pastenDeriv
  refine sum_subset hsub fun p _ hp_not ↦ ?_
  have hf0 : x.factorization p = 0 := by
    rw [Nat.mem_primeFactors_iff_mem_primeFactorsList.not] at hp_not
    by_cases hx : x = 0
    · subst hx; simp
    · by_contra hne
      exact hp_not (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp
        (Finsupp.mem_support_iff.mpr hne))
  rw [hf0]
  simp

/-- Exact Leibniz rule `D_ψ(m * n) = m * D_ψ(n) + n * D_ψ(m)` for nonzero `m, n : ℕ`. -/
theorem pastenDeriv_mul (ψ : ℕ → ℤ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    pastenDeriv ψ (m * n) = (m : ℤ) * pastenDeriv ψ n + (n : ℤ) * pastenDeriv ψ m := by
  let S := (m * n).primeFactors
  have hS_eq : S = m.primeFactors ∪ n.primeFactors := Nat.primeFactors_mul hm hn
  have hm_sub : m.primeFactors ⊆ S := hS_eq ▸ subset_union_left
  have hn_sub : n.primeFactors ⊆ S := hS_eq ▸ subset_union_right
  rw [pastenDeriv_eq_sum_superset ψ (le_refl S),
    pastenDeriv_eq_sum_superset ψ hn_sub,
    pastenDeriv_eq_sum_superset ψ hm_sub,
    mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun p hp ↦ ?_
  have hp_prime : p.Prime := (Nat.mem_primeFactors.mp hp).1
  have hp_ne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
  apply mul_left_cancel₀ hp_ne
  have h1 := prime_mul_factorization_mul_div (m * n) p
  have h2 := prime_mul_factorization_mul_div n p
  have h3 := prime_mul_factorization_mul_div m p
  have hfac :
      ((m * n).factorization p : ℤ) = (m.factorization p : ℤ) + (n.factorization p : ℤ) := by
    have h := congrFun (congrArg DFunLike.coe (Nat.factorization_mul hm hn)) p
    exact_mod_cast h
  calc (p : ℤ) * (((m * n).factorization p : ℤ) * ((m * n / p : ℕ) : ℤ) * ψ p)
      = ((p : ℤ) * (((m * n).factorization p : ℤ) * ((m * n / p : ℕ) : ℤ))) * ψ p := by ring
    _ = (((m * n).factorization p : ℤ) * ((m * n : ℕ) : ℤ)) * ψ p := by rw [h1]
    _ = (((m.factorization p : ℤ) + (n.factorization p : ℤ)) * ((m : ℤ) * (n : ℤ))) * ψ p := by
        rw [hfac]; push_cast; ring
    _ = (m : ℤ) * (((n.factorization p : ℤ) * (n : ℤ))) * ψ p +
          (n : ℤ) * (((m.factorization p : ℤ) * (m : ℤ))) * ψ p := by ring
    _ = (m : ℤ) * ((p : ℤ) * ((n.factorization p : ℤ) * ((n / p : ℕ) : ℤ))) * ψ p +
          (n : ℤ) * ((p : ℤ) * ((m.factorization p : ℤ) * ((m / p : ℕ) : ℤ))) * ψ p := by
        rw [← h2, ← h3]
    _ = (p : ℤ) * ((m : ℤ) * ((n.factorization p : ℤ) * ((n / p : ℕ) : ℤ) * ψ p) +
          (n : ℤ) * ((m.factorization p : ℤ) * ((m / p : ℕ) : ℤ) * ψ p)) := by ring

/-- Pasten's arithmetic Wronskian `W_ψ(a, b) = a * D_ψ(b) - b * D_ψ(a)`. -/
def pastenWronskian (ψ : ℕ → ℤ) (a b : ℕ) : ℤ :=
  (a : ℤ) * pastenDeriv ψ b - (b : ℤ) * pastenDeriv ψ a

/-- Logarithmic prime-weight norm `max_{p ∈ S} |ψ(p)| / p` on a finite set `S` (`0` if `S = ∅`). -/
noncomputable def pastenLogNormOn (ψ : ℕ → ℤ) (S : Finset ℕ) : ℝ :=
  if h : S.Nonempty then S.sup' h (fun p ↦ |(ψ p : ℝ)| / (p : ℝ)) else 0

/-- Unweighted supremum prime-weight norm `max_{p ∈ S} |ψ(p)|` on `S` (`0` if `S = ∅`). -/
noncomputable def pastenSupNormOn (ψ : ℕ → ℤ) (S : Finset ℕ) : ℝ :=
  if h : S.Nonempty then S.sup' h (fun p ↦ |(ψ p : ℝ)|) else 0

lemma pastenLogNormOn_nonneg (ψ : ℕ → ℤ) (S : Finset ℕ) : 0 ≤ pastenLogNormOn ψ S := by
  unfold pastenLogNormOn
  split_ifs with h
  · obtain ⟨p, hp⟩ := h
    exact le_trans (div_nonneg (abs_nonneg _) (Nat.cast_nonneg p))
      (le_sup' (fun q ↦ |(ψ q : ℝ)| / (q : ℝ)) hp)
  · exact le_rfl

lemma div_le_pastenLogNormOn (ψ : ℕ → ℤ) {S : Finset ℕ} {p : ℕ} (hp : p ∈ S) :
    |(ψ p : ℝ)| / (p : ℝ) ≤ pastenLogNormOn ψ S := by
  unfold pastenLogNormOn
  have hne : S.Nonempty := ⟨p, hp⟩
  simp only [hne, ↓reduceDIte]
  exact le_sup' (fun q ↦ |(ψ q : ℝ)| / (q : ℝ)) hp

lemma pastenSupNormOn_nonneg (ψ : ℕ → ℤ) (S : Finset ℕ) : 0 ≤ pastenSupNormOn ψ S := by
  unfold pastenSupNormOn
  split_ifs with h
  · obtain ⟨p, hp⟩ := h
    exact le_trans (abs_nonneg _) (le_sup' (fun q ↦ |(ψ q : ℝ)|) hp)
  · exact le_rfl

lemma abs_le_pastenSupNormOn (ψ : ℕ → ℤ) {S : Finset ℕ} {p : ℕ} (hp : p ∈ S) :
    |(ψ p : ℝ)| ≤ pastenSupNormOn ψ S := by
  unfold pastenSupNormOn
  have hne : S.Nonempty := ⟨p, hp⟩
  simp only [hne, ↓reduceDIte]
  exact le_sup' (fun q ↦ |(ψ q : ℝ)|) hp

lemma natAbs_cast_real (z : ℤ) : ((z.natAbs : ℕ) : ℝ) = |(z : ℝ)| := by
  have h : ((z.natAbs : ℕ) : ℤ) = |z| := Int.natCast_natAbs z
  have hr : (((z.natAbs : ℕ) : ℤ) : ℝ) = ((|z| : ℤ) : ℝ) := by exact_mod_cast h
  simpa only [Int.cast_natCast, Int.cast_abs] using hr

/-- Because `ψ` takes integer values, `pastenSupNormOn ψ S` is always a natural number in `ℝ`. -/
theorem pastenSupNormOn_eq_natCast (ψ : ℕ → ℤ) (S : Finset ℕ) :
    ∃ m : ℕ, pastenSupNormOn ψ S = (m : ℝ) := by
  unfold pastenSupNormOn
  split_ifs with h
  · obtain ⟨p, _, hp_eq⟩ := exists_mem_eq_sup' h (fun q ↦ |(ψ q : ℝ)|)
    exact ⟨(ψ p).natAbs, hp_eq.trans (natAbs_cast_real (ψ p)).symm⟩
  · exact ⟨0, by simp⟩

/-- On any finite set of primes `S`, `2 * pastenLogNormOn ψ S ≤ pastenSupNormOn ψ S`. -/
theorem two_mul_pastenLogNormOn_le_pastenSupNormOn (ψ : ℕ → ℤ) {S : Finset ℕ}
    (hprimes : ∀ p ∈ S, p.Prime) :
    2 * pastenLogNormOn ψ S ≤ pastenSupNormOn ψ S := by
  unfold pastenLogNormOn
  split_ifs with h
  · have hle : S.sup' h (fun p ↦ |(ψ p : ℝ)| / (p : ℝ)) ≤ pastenSupNormOn ψ S / 2 := by
      refine sup'_le h _ fun p hp ↦ ?_
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hprimes p hp).two_le
      have h1 : |(ψ p : ℝ)| / (p : ℝ) ≤ |(ψ p : ℝ)| / 2 :=
        div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hp2
      exact h1.trans (div_le_div_of_nonneg_right (abs_le_pastenSupNormOn ψ hp) (by norm_num))
    linarith
  · simp [pastenSupNormOn_nonneg]

/-- **Smooth-Support `c^(1/2)` Log-to-Sup Transfer:**
Whenever every element `p ∈ S` satisfies `0 < p` and `p^2 ≤ c`,
`pastenSupNormOn ψ S ≤ (c : ℝ) ^ (1 / 2 : ℝ) * pastenLogNormOn ψ S`. -/
theorem supNormOn_le_rpow_half_mul_logNormOn (ψ : ℕ → ℤ) {S : Finset ℕ} {c : ℕ}
    (hpos : ∀ p ∈ S, 0 < p) (hsmooth : ∀ p ∈ S, p ^ 2 ≤ c) :
    pastenSupNormOn ψ S ≤ (c : ℝ) ^ (1 / 2 : ℝ) * pastenLogNormOn ψ S := by
  unfold pastenSupNormOn
  split_ifs with h
  · refine sup'_le h _ fun p hp ↦ ?_
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpos p hp
    have hsq_r : (p : ℝ) ^ (2 : ℕ) ≤ (c : ℝ) := by exact_mod_cast hsmooth p hp
    have hp_le : (p : ℝ) ≤ (c : ℝ) ^ (1 / 2 : ℝ) := by
      have hr := Real.rpow_le_rpow (by positivity) hsq_r (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_natCast (p : ℝ) 2, ← Real.rpow_mul hp_pos.le] at hr
      norm_num at hr
      simpa using hr
    calc |(ψ p : ℝ)| = (p : ℝ) * (|(ψ p : ℝ)| / (p : ℝ)) :=
          (mul_div_cancel₀ _ hp_pos.ne').symm
      _ ≤ (c : ℝ) ^ (1 / 2 : ℝ) * pastenLogNormOn ψ S :=
          mul_le_mul hp_le (div_le_pastenLogNormOn ψ hp)
            (div_nonneg (abs_nonneg _) hp_pos.le) (Real.rpow_nonneg (Nat.cast_nonneg c) _)
  · exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg c) _) (pastenLogNormOn_nonneg ψ S)

/-- Infimum logarithmic deformation norm `inf_ψ pastenLogNormOn ψ (a * b * c).primeFactors` over all
nondegenerate (`W_ψ(a, b) ≠ 0`) additive prime deformations `D_ψ(a) + D_ψ(b) = D_ψ(c)`. -/
noncomputable def minLogDeformCost (a b c : ℕ) : ℝ :=
  sInf {B : ℝ | ∃ ψ : ℕ → ℤ,
    pastenDeriv ψ a + pastenDeriv ψ b = pastenDeriv ψ c ∧
    pastenWronskian ψ a b ≠ 0 ∧
    pastenLogNormOn ψ (a * b * c).primeFactors = B}

/-- Infimum unweighted supremum deformation norm `inf_ψ pastenSupNormOn ψ (a * b * c).primeFactors`
over all nondegenerate (`W_ψ(a, b) ≠ 0`) additive prime deformations `D_ψ(a) + D_ψ(b) = D_ψ(c)`. -/
noncomputable def minSupDeformCost (a b c : ℕ) : ℝ :=
  sInf {B : ℝ | ∃ ψ : ℕ → ℤ,
    pastenDeriv ψ a + pastenDeriv ψ b = pastenDeriv ψ c ∧
    pastenWronskian ψ a b ≠ 0 ∧
    pastenSupNormOn ψ (a * b * c).primeFactors = B}

/-- Whenever `(a, b, c)` admits at least one nondegenerate additive prime deformation,
`2 * minLogDeformCost a b c ≤ minSupDeformCost a b c`. -/
theorem two_mul_minLogDeformCost_le_minSupDeformCost {a b c : ℕ}
    (hne : ∃ ψ : ℕ → ℤ,
      pastenDeriv ψ a + pastenDeriv ψ b = pastenDeriv ψ c ∧ pastenWronskian ψ a b ≠ 0) :
    2 * minLogDeformCost a b c ≤ minSupDeformCost a b c := by
  let S := (a * b * c).primeFactors
  have hprimes : ∀ p ∈ S, p.Prime := fun p hp ↦ (Nat.mem_primeFactors.mp hp).1
  obtain ⟨ψ₀, hadd₀, hW₀⟩ := hne
  have hne_sup : {B : ℝ | ∃ ψ : ℕ → ℤ,
      pastenDeriv ψ a + pastenDeriv ψ b = pastenDeriv ψ c ∧
      pastenWronskian ψ a b ≠ 0 ∧ pastenSupNormOn ψ S = B}.Nonempty :=
    ⟨pastenSupNormOn ψ₀ S, ψ₀, hadd₀, hW₀, rfl⟩
  have hbdd_log : BddBelow {B : ℝ | ∃ ψ : ℕ → ℤ,
      pastenDeriv ψ a + pastenDeriv ψ b = pastenDeriv ψ c ∧
      pastenWronskian ψ a b ≠ 0 ∧ pastenLogNormOn ψ S = B} := by
    refine ⟨0, ?_⟩
    rintro B ⟨ψ, _, _, rfl⟩
    exact pastenLogNormOn_nonneg ψ S
  refine le_csInf hne_sup ?_
  rintro B ⟨ψ, hadd, hW, rfl⟩
  have h1 : minLogDeformCost a b c ≤ pastenLogNormOn ψ S :=
    csInf_le hbdd_log ⟨ψ, hadd, hW, rfl⟩
  have h2 := two_mul_pastenLogNormOn_le_pastenSupNormOn ψ hprimes
  linarith

/-! ## Section 2: Unconditional Squarefree `1 + 2 * P = q₁ * q₂` Separation (Pillar 1) -/

/-- Structural prime bounds and pairwise distinctness of `{2, P, q₁, q₂}` for any prime semiprime
triple `1 + 2 * P = q₁ * q₂` with `q₁ < q₂`. -/
theorem semiprime_triple_bounds {P q₁ q₂ : ℕ}
    (_hP : P.Prime) (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hlt : q₁ < q₂)
    (heq : 1 + 2 * P = q₁ * q₂) :
    3 ≤ q₁ ∧ 5 ≤ q₂ ∧ 7 ≤ P ∧
    2 ≠ P ∧ 2 ≠ q₁ ∧ 2 ≠ q₂ ∧ P ≠ q₁ ∧ P ≠ q₂ ∧ q₁ ≠ q₂ := by
  have hq₁_ge2 := hq₁.two_le
  have hq₁_ne2 : q₁ ≠ 2 := by
    rintro rfl
    omega
  have hq₁_ge3 : 3 ≤ q₁ := by omega
  have hq₂_ne4 : q₂ ≠ 4 := by
    rintro rfl
    norm_num at hq₂
  have hq₂_ge5 : 5 ≤ q₂ := by omega
  have hprod_ge15 : 15 ≤ q₁ * q₂ := Nat.mul_le_mul hq₁_ge3 hq₂_ge5
  have hP_ge7 : 7 ≤ P := by omega
  have hPq₁ : P ≠ q₁ := by
    rintro rfl
    nlinarith
  have hPq₂ : P ≠ q₂ := by
    rintro rfl
    nlinarith
  exact ⟨hq₁_ge3, hq₂_ge5, hP_ge7, by omega, by omega, by omega, hPq₁, hPq₂, by omega⟩

/-- Exact prime support `{2, P, q₁, q₂}` of `1 * (2 * P) * (q₁ * q₂)`. -/
theorem semiprime_primeFactors_eq {P q₁ q₂ : ℕ}
    (hP : P.Prime) (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) :
    (1 * (2 * P) * (q₁ * q₂)).primeFactors = ({2, P, q₁, q₂} : Finset ℕ) := by
  rw [one_mul,
    Nat.primeFactors_mul (mul_ne_zero (by norm_num) hP.ne_zero)
      (mul_ne_zero hq₁.ne_zero hq₂.ne_zero),
    Nat.primeFactors_mul (by norm_num) hP.ne_zero,
    Nat.primeFactors_mul hq₁.ne_zero hq₂.ne_zero,
    Nat.prime_two.primeFactors, hP.primeFactors, hq₁.primeFactors, hq₂.primeFactors]
  ext x
  simp
  tauto

lemma semiprime_pastenDeriv_two_mul_P (ψ : ℕ → ℤ) {P : ℕ} (hP : P.Prime) :
    pastenDeriv ψ (2 * P) = 2 * ψ P + (P : ℤ) * ψ 2 := by
  rw [pastenDeriv_mul ψ (by norm_num) hP.ne_zero,
    pastenDeriv_prime ψ hP, pastenDeriv_prime ψ Nat.prime_two]
  ring

lemma semiprime_pastenDeriv_q1_mul_q2 (ψ : ℕ → ℤ) {q₁ q₂ : ℕ}
    (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) :
    pastenDeriv ψ (q₁ * q₂) = (q₁ : ℤ) * ψ q₂ + (q₂ : ℤ) * ψ q₁ := by
  rw [pastenDeriv_mul ψ hq₁.ne_zero hq₂.ne_zero,
    pastenDeriv_prime ψ hq₂, pastenDeriv_prime ψ hq₁]

lemma semiprime_pastenWronskian_eq (ψ : ℕ → ℤ) {P : ℕ} (hP : P.Prime) :
    pastenWronskian ψ 1 (2 * P) = 2 * ψ P + (P : ℤ) * ψ 2 := by
  unfold pastenWronskian
  rw [pastenDeriv_one, semiprime_pastenDeriv_two_mul_P ψ hP]
  ring

/-- Sub-unit logarithmic witness `(ψ 2 = 0, ψ q₁ = 0, ψ q₂ = 2, ψ P = q₁)` for
`1 + 2 * P = q₁ * q₂`. -/
def semiprimeLogWitness (P q₁ q₂ : ℕ) : ℕ → ℤ :=
  fun p ↦ if p = q₂ then 2 else if p = P then (q₁ : ℤ) else 0

/-- The logarithmic witness satisfies `D_ψ(1) + D_ψ(2 * P) = D_ψ(q₁ * q₂)`. -/
theorem semiprimeLogWitness_additive {P q₁ q₂ : ℕ}
    (hP : P.Prime) (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hlt : q₁ < q₂)
    (heq : 1 + 2 * P = q₁ * q₂) :
    pastenDeriv (semiprimeLogWitness P q₁ q₂) 1 +
      pastenDeriv (semiprimeLogWitness P q₁ q₂) (2 * P) =
      pastenDeriv (semiprimeLogWitness P q₁ q₂) (q₁ * q₂) := by
  obtain ⟨_, _, _, h2P, _, h2q₂, hPq₁, hPq₂, hq₁q₂⟩ :=
    semiprime_triple_bounds hP hq₁ hq₂ hlt heq
  rw [pastenDeriv_one, zero_add,
    semiprime_pastenDeriv_two_mul_P _ hP, semiprime_pastenDeriv_q1_mul_q2 _ hq₁ hq₂]
  dsimp [semiprimeLogWitness]
  simp [hPq₂, h2q₂, h2P, hq₁q₂, hPq₁.symm]
  ring

/-- The logarithmic witness has exact Wronskian `W_ψ(1, 2 * P) = 2 * q₁ ≠ 0`. -/
theorem semiprimeLogWitness_wronskian {P q₁ q₂ : ℕ}
    (hP : P.Prime) (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hlt : q₁ < q₂)
    (heq : 1 + 2 * P = q₁ * q₂) :
    pastenWronskian (semiprimeLogWitness P q₁ q₂) 1 (2 * P) = 2 * (q₁ : ℤ) ∧
    pastenWronskian (semiprimeLogWitness P q₁ q₂) 1 (2 * P) ≠ 0 := by
  obtain ⟨hq₁_ge3, _, _, h2P, _, h2q₂, _, hPq₂, _⟩ :=
    semiprime_triple_bounds hP hq₁ hq₂ hlt heq
  have hw : pastenWronskian (semiprimeLogWitness P q₁ q₂) 1 (2 * P) = 2 * (q₁ : ℤ) := by
    rw [semiprime_pastenWronskian_eq _ hP]
    dsimp [semiprimeLogWitness]
    simp [hPq₂, h2q₂, h2P]
  refine ⟨hw, ?_⟩
  rw [hw]
  omega

/-- The logarithmic witness achieves exact logarithmic norm `max (2 / q₂) (q₁ / P) < 3 / q₂ < 1`. -/
theorem semiprimeLogWitness_logNorm_bounds {P q₁ q₂ : ℕ}
    (hP : P.Prime) (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hlt : q₁ < q₂)
    (heq : 1 + 2 * P = q₁ * q₂) :
    pastenLogNormOn (semiprimeLogWitness P q₁ q₂) (1 * (2 * P) * (q₁ * q₂)).primeFactors =
      max (2 / (q₂ : ℝ)) ((q₁ : ℝ) / (P : ℝ)) ∧
    pastenLogNormOn (semiprimeLogWitness P q₁ q₂) (1 * (2 * P) * (q₁ * q₂)).primeFactors <
      3 / (q₂ : ℝ) ∧
    pastenLogNormOn (semiprimeLogWitness P q₁ q₂) (1 * (2 * P) * (q₁ * q₂)).primeFactors < 1 := by
  obtain ⟨hq₁_ge3, hq₂_ge5, hP_ge7, h2P, _, h2q₂, hPq₁, hPq₂, hq₁q₂⟩ :=
    semiprime_triple_bounds hP hq₁ hq₂ hlt heq
  let ψ := semiprimeLogWitness P q₁ q₂
  let S := (1 * (2 * P) * (q₁ * q₂)).primeFactors
  have hS : S = ({2, P, q₁, q₂} : Finset ℕ) := semiprime_primeFactors_eq hP hq₁ hq₂
  have hψ2 : ψ 2 = 0 := by dsimp [ψ, semiprimeLogWitness]; simp [h2q₂, h2P]
  have hψq₁ : ψ q₁ = 0 := by dsimp [ψ, semiprimeLogWitness]; simp [hq₁q₂, hPq₁.symm]
  have hψq₂ : ψ q₂ = 2 := by dsimp [ψ, semiprimeLogWitness]; simp
  have hψP : ψ P = (q₁ : ℤ) := by dsimp [ψ, semiprimeLogWitness]; simp [hPq₂]
  have hq₂_pos : (0 : ℝ) < (q₂ : ℝ) := by positivity
  have hP_pos : (0 : ℝ) < (P : ℝ) := by positivity
  have hle_max : pastenLogNormOn ψ S ≤ max (2 / (q₂ : ℝ)) ((q₁ : ℝ) / (P : ℝ)) := by
    unfold pastenLogNormOn
    split_ifs with hne
    · refine sup'_le hne _ fun p hp ↦ ?_
      have hp' : p = 2 ∨ p = P ∨ p = q₁ ∨ p = q₂ := by
        rw [hS] at hp; simpa [or_assoc] using hp
      rcases hp' with rfl | rfl | rfl | rfl
      · rw [hψ2]; simp; left; positivity
      · rw [hψP, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg q₁)]
        exact le_max_right _ _
      · rw [hψq₁]; simp; left; positivity
      · rw [hψq₂]; norm_num
    · exact le_max_of_le_left (by positivity)
  have hge_max : max (2 / (q₂ : ℝ)) ((q₁ : ℝ) / (P : ℝ)) ≤ pastenLogNormOn ψ S := by
    refine max_le ?_ ?_
    · have hmem : q₂ ∈ S := by rw [hS]; simp
      have h1 := div_le_pastenLogNormOn ψ hmem
      rw [hψq₂] at h1; norm_num at h1; exact h1
    · have hmem : P ∈ S := by rw [hS]; simp
      have h1 := div_le_pastenLogNormOn ψ hmem
      rw [hψP, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg q₁)] at h1
      exact h1
  have heq_norm : pastenLogNormOn ψ S = max (2 / (q₂ : ℝ)) ((q₁ : ℝ) / (P : ℝ)) :=
    le_antisymm hle_max hge_max
  have hlt_3 : max (2 / (q₂ : ℝ)) ((q₁ : ℝ) / (P : ℝ)) < 3 / (q₂ : ℝ) := by
    refine max_lt ?_ ?_
    · exact div_lt_div_of_pos_right (by norm_num) hq₂_pos
    · rw [div_lt_div_iff₀ hP_pos hq₂_pos]
      have hnat : q₁ * q₂ < 3 * P := by omega
      exact_mod_cast hnat
  have hlt_1 : (3 : ℝ) / (q₂ : ℝ) < 1 := by
    rw [div_lt_one hq₂_pos]
    exact_mod_cast (show 3 < q₂ by omega)
  exact ⟨heq_norm, heq_norm.trans_lt hlt_3, (heq_norm.trans_lt hlt_3).trans hlt_1⟩

/-- Every nondegenerate deformation `ψ` of `(1, 2 * P, q₁ * q₂)` satisfies
`1 / (4 * P) ≤ pastenLogNormOn ψ (1 * (2 * P) * (q₁ * q₂)).primeFactors`. -/
theorem semiprime_logNorm_lower_bound (ψ : ℕ → ℤ) {P q₁ q₂ : ℕ}
    (hP : P.Prime) (hq₁ : q₁.Prime) (hq₂ : q₂.Prime)
    (hW : pastenWronskian ψ 1 (2 * P) ≠ 0) :
    1 / (4 * (P : ℝ)) ≤ pastenLogNormOn ψ (1 * (2 * P) * (q₁ * q₂)).primeFactors := by
  let S := (1 * (2 * P) * (q₁ * q₂)).primeFactors
  have hS : S = ({2, P, q₁, q₂} : Finset ℕ) := semiprime_primeFactors_eq hP hq₁ hq₂
  have h2_mem : 2 ∈ S := by rw [hS]; simp
  have hP_mem : P ∈ S := by rw [hS]; simp
  have hW_ge1 : (1 : ℤ) ≤ |pastenWronskian ψ 1 (2 * P)| :=
    Int.one_le_abs hW
  have hW_r : (1 : ℝ) ≤ |(pastenWronskian ψ 1 (2 * P) : ℝ)| := by
    have hc : ((1 : ℤ) : ℝ) ≤ ((|pastenWronskian ψ 1 (2 * P)| : ℤ) : ℝ) := by
      exact_mod_cast hW_ge1
    simpa only [Int.cast_one, Int.cast_abs] using hc
  rw [semiprime_pastenWronskian_eq ψ hP] at hW_r
  push_cast at hW_r
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP.pos
  have htri : |2 * (ψ P : ℝ) + (P : ℝ) * (ψ 2 : ℝ)| ≤
      2 * |(ψ P : ℝ)| + (P : ℝ) * |(ψ 2 : ℝ)| := by
    calc |2 * (ψ P : ℝ) + (P : ℝ) * (ψ 2 : ℝ)|
        ≤ |2 * (ψ P : ℝ)| + |(P : ℝ) * (ψ 2 : ℝ)| := abs_add_le _ _
      _ = 2 * |(ψ P : ℝ)| + (P : ℝ) * |(ψ 2 : ℝ)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
            abs_of_nonneg hP_pos.le]
  have hdP : |(ψ P : ℝ)| ≤ (P : ℝ) * pastenLogNormOn ψ S := by
    have h := div_le_pastenLogNormOn ψ hP_mem
    rwa [div_le_iff₀ hP_pos, mul_comm] at h
  have hd2 : |(ψ 2 : ℝ)| ≤ 2 * pastenLogNormOn ψ S := by
    have h := div_le_pastenLogNormOn ψ h2_mem
    rw [Nat.cast_ofNat] at h
    rwa [div_le_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm] at h
  have h4P : (1 : ℝ) ≤ 4 * (P : ℝ) * pastenLogNormOn ψ S := by
    nlinarith
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- Positivity and sub-unit upper bounds on `minLogDeformCost 1 (2 * P) (q₁ * q₂)`. -/
theorem semiprime_minLogDeformCost_bounds {P q₁ q₂ : ℕ}
    (hP : P.Prime) (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hlt : q₁ < q₂)
    (heq : 1 + 2 * P = q₁ * q₂) :
    1 / (4 * (P : ℝ)) ≤ minLogDeformCost 1 (2 * P) (q₁ * q₂) ∧
    minLogDeformCost 1 (2 * P) (q₁ * q₂) ≤ max (2 / (q₂ : ℝ)) ((q₁ : ℝ) / (P : ℝ)) ∧
    minLogDeformCost 1 (2 * P) (q₁ * q₂) ≤ 3 / (q₂ : ℝ) := by
  let S := (1 * (2 * P) * (q₁ * q₂)).primeFactors
  let w := semiprimeLogWitness P q₁ q₂
  have hadd_w := semiprimeLogWitness_additive hP hq₁ hq₂ hlt heq
  have hW_w := (semiprimeLogWitness_wronskian hP hq₁ hq₂ hlt heq).2
  obtain ⟨heq_w, hlt3_w, _⟩ := semiprimeLogWitness_logNorm_bounds hP hq₁ hq₂ hlt heq
  let Adm : Set ℝ := {B : ℝ | ∃ ψ : ℕ → ℤ,
    pastenDeriv ψ 1 + pastenDeriv ψ (2 * P) = pastenDeriv ψ (q₁ * q₂) ∧
    pastenWronskian ψ 1 (2 * P) ≠ 0 ∧ pastenLogNormOn ψ S = B}
  have hne : Adm.Nonempty := ⟨pastenLogNormOn w S, w, hadd_w, hW_w, rfl⟩
  have hbdd : BddBelow Adm := by
    refine ⟨0, ?_⟩
    rintro B ⟨ψ, _, _, rfl⟩
    exact pastenLogNormOn_nonneg ψ S
  have hlow : 1 / (4 * (P : ℝ)) ≤ minLogDeformCost 1 (2 * P) (q₁ * q₂) := by
    refine le_csInf hne ?_
    rintro B ⟨ψ, _, hW, rfl⟩
    exact semiprime_logNorm_lower_bound ψ hP hq₁ hq₂ hW
  have hhigh : minLogDeformCost 1 (2 * P) (q₁ * q₂) ≤ pastenLogNormOn w S :=
    csInf_le hbdd ⟨w, hadd_w, hW_w, rfl⟩
  exact ⟨hlow, heq_w ▸ hhigh, hhigh.trans (le_of_lt hlt3_w)⟩

/-- Supremum-norm 3-stage elimination threshold
`min(⌊(q₁ q₂ - 1) / (2(q₁ + q₂) + 5)⌋, ⌊(q₂ - 1) / (q₁ + 2)⌋, ⌈q₁ / 2⌉)`
for `1 + 2 * P = q₁ * q₂`. -/
def semiprimeSupThreshold (q₁ q₂ : ℕ) : ℕ :=
  min ((q₁ * q₂ - 1) / (2 * (q₁ + q₂) + 5))
    (min ((q₂ - 1) / (q₁ + 2)) ((q₁ + 1) / 2))

/-- **Stage 1 Elimination (`ψ 2 = 0`):**
From `(q₁ * q₂) * ψ 2 = 2 * q₂ * ψ q₁ + 2 * q₁ * ψ q₂ + ψ 2 - 4 * ψ P`, if
`(2 * (q₁ + q₂) + 5) * pastenSupNormOn ψ S < q₁ * q₂`, then `ψ 2 = 0`. -/
theorem semiprime_stage1_psi_two_eq_zero (ψ : ℕ → ℤ) {P q₁ q₂ : ℕ}
    (hP : P.Prime) (hq₁ : q₁.Prime) (hq₂ : q₂.Prime)
    (heq : 1 + 2 * P = q₁ * q₂)
    (hadd : pastenDeriv ψ 1 + pastenDeriv ψ (2 * P) = pastenDeriv ψ (q₁ * q₂))
    (hbound : ((2 * (q₁ + q₂) + 5 : ℕ) : ℝ) *
      pastenSupNormOn ψ (1 * (2 * P) * (q₁ * q₂)).primeFactors < ((q₁ * q₂ : ℕ) : ℝ)) :
    ψ 2 = 0 := by
  let S := (1 * (2 * P) * (q₁ * q₂)).primeFactors
  have hS : S = ({2, P, q₁, q₂} : Finset ℕ) := semiprime_primeFactors_eq hP hq₁ hq₂
  rw [pastenDeriv_one, zero_add, semiprime_pastenDeriv_two_mul_P ψ hP,
    semiprime_pastenDeriv_q1_mul_q2 ψ hq₁ hq₂] at hadd
  have heq_z : (1 : ℤ) + 2 * (P : ℤ) = (q₁ : ℤ) * (q₂ : ℤ) := by exact_mod_cast heq
  have hisol : ((q₁ * q₂ : ℕ) : ℤ) * ψ 2 =
      2 * (q₂ : ℤ) * ψ q₁ + 2 * (q₁ : ℤ) * ψ q₂ + ψ 2 - 4 * ψ P := by
    push_cast
    linear_combination 2 * hadd - (ψ 2) * heq_z
  by_contra hne
  have h2_ge1 : (1 : ℝ) ≤ |(ψ 2 : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |ψ 2| := Int.one_le_abs hne
    have hr : ((1 : ℤ) : ℝ) ≤ ((|ψ 2| : ℤ) : ℝ) := by exact_mod_cast h1
    simpa only [Int.cast_one, Int.cast_abs] using hr
  have hisol_r : ((q₁ * q₂ : ℕ) : ℝ) * (ψ 2 : ℝ) =
      2 * (q₂ : ℝ) * (ψ q₁ : ℝ) + 2 * (q₁ : ℝ) * (ψ q₂ : ℝ) + (ψ 2 : ℝ) - 4 * (ψ P : ℝ) := by
    exact_mod_cast hisol
  have hM2 : |(ψ 2 : ℝ)| ≤ pastenSupNormOn ψ S :=
    abs_le_pastenSupNormOn ψ (by rw [hS]; simp)
  have hMP : |(ψ P : ℝ)| ≤ pastenSupNormOn ψ S :=
    abs_le_pastenSupNormOn ψ (by rw [hS]; simp)
  have hMq₁ : |(ψ q₁ : ℝ)| ≤ pastenSupNormOn ψ S :=
    abs_le_pastenSupNormOn ψ (by rw [hS]; simp)
  have hMq₂ : |(ψ q₂ : ℝ)| ≤ pastenSupNormOn ψ S :=
    abs_le_pastenSupNormOn ψ (by rw [hS]; simp)
  have hlhs : ((q₁ * q₂ : ℕ) : ℝ) ≤ |((q₁ * q₂ : ℕ) : ℝ) * (ψ 2 : ℝ)| := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) h2_ge1
  have hrhs : |2 * (q₂ : ℝ) * (ψ q₁ : ℝ) + 2 * (q₁ : ℝ) * (ψ q₂ : ℝ) + (ψ 2 : ℝ) -
        4 * (ψ P : ℝ)| ≤
      ((2 * (q₁ + q₂) + 5 : ℕ) : ℝ) * pastenSupNormOn ψ S := by
    have ht1 := abs_sub
      (2 * (q₂ : ℝ) * (ψ q₁ : ℝ) + 2 * (q₁ : ℝ) * (ψ q₂ : ℝ) + (ψ 2 : ℝ)) (4 * (ψ P : ℝ))
    have ht2 := abs_add_le
      (2 * (q₂ : ℝ) * (ψ q₁ : ℝ) + 2 * (q₁ : ℝ) * (ψ q₂ : ℝ)) (ψ 2 : ℝ)
    have ht3 := abs_add_le (2 * (q₂ : ℝ) * (ψ q₁ : ℝ)) (2 * (q₁ : ℝ) * (ψ q₂ : ℝ))
    have hm1 : |2 * (q₂ : ℝ) * (ψ q₁ : ℝ)| = 2 * (q₂ : ℝ) * |(ψ q₁ : ℝ)| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        abs_of_nonneg (Nat.cast_nonneg q₂)]
    have hm2 : |2 * (q₁ : ℝ) * (ψ q₂ : ℝ)| = 2 * (q₁ : ℝ) * |(ψ q₂ : ℝ)| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        abs_of_nonneg (Nat.cast_nonneg q₁)]
    have hm3 : |4 * (ψ P : ℝ)| = 4 * |(ψ P : ℝ)| := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    have hq₁_nn : (0 : ℝ) ≤ (q₁ : ℝ) := Nat.cast_nonneg q₁
    have hq₂_nn : (0 : ℝ) ≤ (q₂ : ℝ) := Nat.cast_nonneg q₂
    push_cast
    nlinarith
  rw [hisol_r] at hlhs
  linarith

/-- **Stage 2 Elimination (`ψ q₁ = 0`):**
Once `ψ 2 = 0`, `(q₂ : ℤ) * ψ q₁ = 2 * ψ P - (q₁ : ℤ) * ψ q₂`; if also
`(q₁ + 2) * pastenSupNormOn ψ S < q₂`, then `ψ q₁ = 0`. -/
theorem semiprime_stage2_psi_q1_eq_zero (ψ : ℕ → ℤ) {P q₁ q₂ : ℕ}
    (hP : P.Prime) (hq₁ : q₁.Prime) (hq₂ : q₂.Prime)
    (hadd : pastenDeriv ψ 1 + pastenDeriv ψ (2 * P) = pastenDeriv ψ (q₁ * q₂))
    (hψ2 : ψ 2 = 0)
    (hbound : ((q₁ + 2 : ℕ) : ℝ) *
      pastenSupNormOn ψ (1 * (2 * P) * (q₁ * q₂)).primeFactors < (q₂ : ℝ)) :
    ψ q₁ = 0 := by
  let S := (1 * (2 * P) * (q₁ * q₂)).primeFactors
  have hS : S = ({2, P, q₁, q₂} : Finset ℕ) := semiprime_primeFactors_eq hP hq₁ hq₂
  rw [pastenDeriv_one, zero_add, semiprime_pastenDeriv_two_mul_P ψ hP,
    semiprime_pastenDeriv_q1_mul_q2 ψ hq₁ hq₂, hψ2, mul_zero, add_zero] at hadd
  have hisol : (q₂ : ℤ) * ψ q₁ = 2 * ψ P - (q₁ : ℤ) * ψ q₂ := by linarith
  by_contra hne
  have h1_ge : (1 : ℝ) ≤ |(ψ q₁ : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |ψ q₁| := Int.one_le_abs hne
    have hr : ((1 : ℤ) : ℝ) ≤ ((|ψ q₁| : ℤ) : ℝ) := by exact_mod_cast h1
    simpa only [Int.cast_one, Int.cast_abs] using hr
  have hisol_r : (q₂ : ℝ) * (ψ q₁ : ℝ) = 2 * (ψ P : ℝ) - (q₁ : ℝ) * (ψ q₂ : ℝ) := by
    exact_mod_cast hisol
  have hMP : |(ψ P : ℝ)| ≤ pastenSupNormOn ψ S :=
    abs_le_pastenSupNormOn ψ (by rw [hS]; simp)
  have hMq₂ : |(ψ q₂ : ℝ)| ≤ pastenSupNormOn ψ S :=
    abs_le_pastenSupNormOn ψ (by rw [hS]; simp)
  have hlhs : (q₂ : ℝ) ≤ |(q₂ : ℝ) * (ψ q₁ : ℝ)| := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg q₂)]
    exact le_mul_of_one_le_right (Nat.cast_nonneg q₂) h1_ge
  have hrhs : |2 * (ψ P : ℝ) - (q₁ : ℝ) * (ψ q₂ : ℝ)| ≤
      ((q₁ + 2 : ℕ) : ℝ) * pastenSupNormOn ψ S := by
    have ht1 := abs_sub (2 * (ψ P : ℝ)) ((q₁ : ℝ) * (ψ q₂ : ℝ))
    have hm1 : |2 * (ψ P : ℝ)| = 2 * |(ψ P : ℝ)| := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hm2 : |(q₁ : ℝ) * (ψ q₂ : ℝ)| = (q₁ : ℝ) * |(ψ q₂ : ℝ)| := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg q₁)]
    have hq₁_nn : (0 : ℝ) ≤ (q₁ : ℝ) := Nat.cast_nonneg q₁
    push_cast
    nlinarith
  rw [hisol_r] at hlhs
  linarith

/-- **Stage 3 Elimination (`q₁ ≤ |ψ P| ≤ pastenSupNormOn ψ S`):**
Once `ψ 2 = 0` and `ψ q₁ = 0`, `2 * ψ P = q₁ * ψ q₂ ≠ 0`; since `q₁` is an odd prime, `2 ∣ ψ q₂`
and `ψ q₂ ≠ 0`, forcing `(q₁ : ℝ) ≤ |(ψ P : ℝ)| ≤ pastenSupNormOn ψ S`. -/
theorem semiprime_stage3_supNorm_ge_q1 (ψ : ℕ → ℤ) {P q₁ q₂ : ℕ}
    (hP : P.Prime) (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hlt : q₁ < q₂)
    (heq : 1 + 2 * P = q₁ * q₂)
    (hadd : pastenDeriv ψ 1 + pastenDeriv ψ (2 * P) = pastenDeriv ψ (q₁ * q₂))
    (hW : pastenWronskian ψ 1 (2 * P) ≠ 0)
    (hψ2 : ψ 2 = 0) (hψq₁ : ψ q₁ = 0) :
    (q₁ : ℝ) ≤ pastenSupNormOn ψ (1 * (2 * P) * (q₁ * q₂)).primeFactors := by
  obtain ⟨hq₁_ge3, _, _, _, _, _, _, _, _⟩ := semiprime_triple_bounds hP hq₁ hq₂ hlt heq
  let S := (1 * (2 * P) * (q₁ * q₂)).primeFactors
  have hS : S = ({2, P, q₁, q₂} : Finset ℕ) := semiprime_primeFactors_eq hP hq₁ hq₂
  rw [pastenDeriv_one, zero_add, semiprime_pastenDeriv_two_mul_P ψ hP,
    semiprime_pastenDeriv_q1_mul_q2 ψ hq₁ hq₂, hψ2, hψq₁] at hadd
  simp only [mul_zero, add_zero] at hadd
  rw [semiprime_pastenWronskian_eq ψ hP, hψ2, mul_zero, add_zero] at hW
  have hψq₂_ne : (ψ q₂).natAbs ≠ 0 := by
    intro h0
    have hq₂0 : ψ q₂ = 0 := Int.natAbs_eq_zero.mp h0
    rw [hq₂0, mul_zero] at hadd
    exact hW hadd
  have hnat_eq : 2 * (ψ P).natAbs = q₁ * (ψ q₂).natAbs := by
    have h := congrArg Int.natAbs hadd
    simpa [Int.natAbs_mul] using h
  have hcop : Nat.Coprime 2 q₁ :=
    (Nat.coprime_primes Nat.prime_two hq₁).mpr (by omega)
  have hdvd : 2 ∣ (ψ q₂).natAbs :=
    hcop.dvd_of_dvd_mul_left ⟨(ψ P).natAbs, by linarith⟩
  have hge2 : 2 ≤ (ψ q₂).natAbs :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero hψq₂_ne) hdvd
  have hge_q₁ : q₁ ≤ (ψ P).natAbs := by nlinarith
  have hr : (q₁ : ℝ) ≤ (((ψ P).natAbs : ℕ) : ℝ) := by exact_mod_cast hge_q₁
  rw [natAbs_cast_real] at hr
  have hP_in_S : P ∈ (1 * (2 * P) * (q₁ * q₂)).primeFactors := by
    rw [semiprime_primeFactors_eq hP hq₁ hq₂]; simp
  exact hr.trans (abs_le_pastenSupNormOn ψ hP_in_S)

/-- **Unconditional 3-Stage Supremum-Norm Lower Bound:**
For every prime semiprime triple `1 + 2 * P = q₁ * q₂` (`q₁ < q₂`) and every nondegenerate additive
Pasten deformation `ψ`, `semiprimeSupThreshold q₁ q₂ < pastenSupNormOn ψ S` and
`semiprimeSupThreshold q₁ q₂ + 1 ≤ pastenSupNormOn ψ S`. -/
theorem semiprime_supNorm_gt_threshold (ψ : ℕ → ℤ) {P q₁ q₂ : ℕ}
    (hP : P.Prime) (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hlt : q₁ < q₂)
    (heq : 1 + 2 * P = q₁ * q₂)
    (hadd : pastenDeriv ψ 1 + pastenDeriv ψ (2 * P) = pastenDeriv ψ (q₁ * q₂))
    (hW : pastenWronskian ψ 1 (2 * P) ≠ 0) :
    (semiprimeSupThreshold q₁ q₂ : ℝ) <
      pastenSupNormOn ψ (1 * (2 * P) * (q₁ * q₂)).primeFactors ∧
    ((semiprimeSupThreshold q₁ q₂ + 1 : ℕ) : ℝ) ≤
      pastenSupNormOn ψ (1 * (2 * P) * (q₁ * q₂)).primeFactors := by
  obtain ⟨hq₁_ge3, hq₂_ge5, _, _, _, _, _, _, _⟩ := semiprime_triple_bounds hP hq₁ hq₂ hlt heq
  let S := (1 * (2 * P) * (q₁ * q₂)).primeFactors
  obtain ⟨m, hm_eq⟩ := pastenSupNormOn_eq_natCast ψ S
  let B := semiprimeSupThreshold q₁ q₂
  have hB_lt_m : B < m := by
    by_contra hle
    have hm_le_B : m ≤ B := by omega
    have hB_le1 : B ≤ (q₁ * q₂ - 1) / (2 * (q₁ + q₂) + 5) := min_le_left _ _
    have hB_le2 : B ≤ (q₂ - 1) / (q₁ + 2) := (min_le_right _ _).trans (min_le_left _ _)
    have hB_le3 : B ≤ (q₁ + 1) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have hm1_nat : (2 * (q₁ + q₂) + 5) * m < q₁ * q₂ := by
      have h1 : (2 * (q₁ + q₂) + 5) * m ≤
          (2 * (q₁ + q₂) + 5) * ((q₁ * q₂ - 1) / (2 * (q₁ + q₂) + 5)) :=
        Nat.mul_le_mul_left _ (hm_le_B.trans hB_le1)
      have h2 := Nat.mul_div_le (q₁ * q₂ - 1) (2 * (q₁ + q₂) + 5)
      have hprod_pos : 1 ≤ q₁ * q₂ := by nlinarith
      omega
    have hm1_r : ((2 * (q₁ + q₂) + 5 : ℕ) : ℝ) * pastenSupNormOn ψ S < ((q₁ * q₂ : ℕ) : ℝ) := by
      rw [hm_eq]
      exact_mod_cast hm1_nat
    have hψ2 := semiprime_stage1_psi_two_eq_zero ψ hP hq₁ hq₂ heq hadd hm1_r
    have hm2_nat : (q₁ + 2) * m < q₂ := by
      have h1 : (q₁ + 2) * m ≤ (q₁ + 2) * ((q₂ - 1) / (q₁ + 2)) :=
        Nat.mul_le_mul_left _ (hm_le_B.trans hB_le2)
      have h2 := Nat.mul_div_le (q₂ - 1) (q₁ + 2)
      omega
    have hm2_r : ((q₁ + 2 : ℕ) : ℝ) * pastenSupNormOn ψ S < (q₂ : ℝ) := by
      rw [hm_eq]
      exact_mod_cast hm2_nat
    have hψq₁ := semiprime_stage2_psi_q1_eq_zero ψ hP hq₁ hq₂ hadd hψ2 hm2_r
    have hge_q₁ := semiprime_stage3_supNorm_ge_q1 ψ hP hq₁ hq₂ hlt heq hadd hW hψ2 hψq₁
    rw [hm_eq] at hge_q₁
    have hq₁_le_m : q₁ ≤ m := by exact_mod_cast hge_q₁
    -- Wait: check B ≤ (q₁ - 1) / 2 from hB_le1!
    have ht1_lt : (q₁ * q₂ - 1) / (2 * (q₁ + q₂) + 5) < q₁ := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      nlinarith
    omega
  have h1 : (B : ℝ) < pastenSupNormOn ψ S := by
    rw [hm_eq]; exact_mod_cast hB_lt_m
  have h2 : ((B + 1 : ℕ) : ℝ) ≤ pastenSupNormOn ψ S := by
    rw [hm_eq]; exact_mod_cast (show B + 1 ≤ m by omega)
  exact ⟨h1, h2⟩

/-- Infimum supremum-norm cost lower bound
`semiprimeSupThreshold q₁ q₂ + 1 ≤ minSupDeformCost 1 (2 * P) (q₁ * q₂)`. -/
theorem semiprime_minSupDeformCost_ge {P q₁ q₂ : ℕ}
    (hP : P.Prime) (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hlt : q₁ < q₂)
    (heq : 1 + 2 * P = q₁ * q₂) :
    ((semiprimeSupThreshold q₁ q₂ + 1 : ℕ) : ℝ) ≤
      minSupDeformCost 1 (2 * P) (q₁ * q₂) := by
  let S := (1 * (2 * P) * (q₁ * q₂)).primeFactors
  let w := semiprimeLogWitness P q₁ q₂
  have hne : {B : ℝ | ∃ ψ : ℕ → ℤ,
      pastenDeriv ψ 1 + pastenDeriv ψ (2 * P) = pastenDeriv ψ (q₁ * q₂) ∧
      pastenWronskian ψ 1 (2 * P) ≠ 0 ∧ pastenSupNormOn ψ S = B}.Nonempty :=
    ⟨pastenSupNormOn w S, w, semiprimeLogWitness_additive hP hq₁ hq₂ hlt heq,
      (semiprimeLogWitness_wronskian hP hq₁ hq₂ hlt heq).2, rfl⟩
  refine le_csInf hne ?_
  rintro B ⟨ψ, hadd, hW, rfl⟩
  exact (semiprime_supNorm_gt_threshold ψ hP hq₁ hq₂ hlt heq hadd hW).2

/-- **Unconditional Supremum-to-Logarithmic Cost Ratio Separation Theorem:**
For every prime semiprime triple `1 + 2 * P = q₁ * q₂` (`q₁ < q₂`),
`((q₂ : ℝ) / 3) * (semiprimeSupThreshold q₁ q₂ + 1) ≤
  minSupDeformCost 1 (2 * P) (q₁ * q₂) / minLogDeformCost 1 (2 * P) (q₁ * q₂)`. -/
theorem semiprime_sup_div_log_ratio_ge {P q₁ q₂ : ℕ}
    (hP : P.Prime) (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hlt : q₁ < q₂)
    (heq : 1 + 2 * P = q₁ * q₂) :
    ((q₂ : ℝ) / 3) * ((semiprimeSupThreshold q₁ q₂ + 1 : ℕ) : ℝ) ≤
      minSupDeformCost 1 (2 * P) (q₁ * q₂) /
        minLogDeformCost 1 (2 * P) (q₁ * q₂) := by
  obtain ⟨hlog_low, _, hlog_high⟩ := semiprime_minLogDeformCost_bounds hP hq₁ hq₂ hlt heq
  have hsup_low := semiprime_minSupDeformCost_ge hP hq₁ hq₂ hlt heq
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP.pos
  have hq₂_pos : (0 : ℝ) < (q₂ : ℝ) := by exact_mod_cast hq₂.pos
  have hlog_pos : 0 < minLogDeformCost 1 (2 * P) (q₁ * q₂) :=
    lt_of_lt_of_le (by positivity) hlog_low
  rw [le_div_iff₀ hlog_pos]
  have hmul1 : (((q₂ : ℝ) / 3) * ((semiprimeSupThreshold q₁ q₂ + 1 : ℕ) : ℝ)) *
      minLogDeformCost 1 (2 * P) (q₁ * q₂) ≤
      (((q₂ : ℝ) / 3) * ((semiprimeSupThreshold q₁ q₂ + 1 : ℕ) : ℝ)) * (3 / (q₂ : ℝ)) :=
    mul_le_mul_of_nonneg_left hlog_high (by positivity)
  have hcancel : (((q₂ : ℝ) / 3) * ((semiprimeSupThreshold q₁ q₂ + 1 : ℕ) : ℝ)) *
      (3 / (q₂ : ℝ)) = ((semiprimeSupThreshold q₁ q₂ + 1 : ℕ) : ℝ) := by
    field_simp [hq₂_pos.ne']
  linarith

/-- **Unbalanced Semiprime Linear-in-`c` Ratio Bound:**
Whenever `q₁ * (q₁ + 2) ≤ q₂`, `q₁ / 3 ≤ semiprimeSupThreshold q₁ q₂`,
`(q₁ : ℝ) / 3 ≤ minSupDeformCost 1 (2 * P) (q₁ * q₂)`, and
`((q₁ * q₂ : ℕ) : ℝ) / 9 ≤
  minSupDeformCost 1 (2 * P) (q₁ * q₂) / minLogDeformCost 1 (2 * P) (q₁ * q₂)`. -/
theorem semiprime_unbalanced_linear_ratio_ge {P q₁ q₂ : ℕ}
    (hP : P.Prime) (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hlt : q₁ < q₂)
    (heq : 1 + 2 * P = q₁ * q₂) (hunbal : q₁ * (q₁ + 2) ≤ q₂) :
    (q₁ : ℝ) / 3 ≤ minSupDeformCost 1 (2 * P) (q₁ * q₂) ∧
    ((q₁ * q₂ : ℕ) : ℝ) / 9 ≤
      minSupDeformCost 1 (2 * P) (q₁ * q₂) / minLogDeformCost 1 (2 * P) (q₁ * q₂) := by
  obtain ⟨hq₁_ge3, hq₂_ge5, _, _, _, _, _, _, _⟩ := semiprime_triple_bounds hP hq₁ hq₂ hlt heq
  let k := q₁ / 3
  have hk_ge1 : 1 ≤ k := Nat.div_pos hq₁_ge3 (by norm_num)
  have h3k_le : 3 * k ≤ q₁ := Nat.mul_div_le q₁ 3
  have h2q₁_le : 2 * q₁ + 9 ≤ q₂ := by
    have h3q : 3 * (q₁ + 2) ≤ q₁ * (q₁ + 2) := Nat.mul_le_mul_right (q₁ + 2) hq₁_ge3
    omega
  have ht1 : k ≤ (q₁ * q₂ - 1) / (2 * (q₁ + q₂) + 5) := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    have h1 : 2 * (q₁ + q₂) + 5 + 4 ≤ 3 * q₂ := by omega
    have h2 : k * (2 * (q₁ + q₂) + 5) + 4 * k ≤ k * (3 * q₂) := by
      have hm := Nat.mul_le_mul_left k h1
      linarith
    have hmul_le : k * (3 * q₂) ≤ q₁ * q₂ := by
      calc k * (3 * q₂) = (3 * k) * q₂ := by ring
        _ ≤ q₁ * q₂ := Nat.mul_le_mul_right q₂ h3k_le
    have hprod_pos : 1 ≤ q₁ * q₂ := by nlinarith
    omega
  have ht2 : k ≤ (q₂ - 1) / (q₁ + 2) := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    have h1 : 3 * (k * (q₁ + 2)) ≤ q₁ * (q₁ + 2) := by
      calc 3 * (k * (q₁ + 2)) = (3 * k) * (q₁ + 2) := by ring
        _ ≤ q₁ * (q₁ + 2) := Nat.mul_le_mul_right (q₁ + 2) h3k_le
    have hpos : 1 ≤ k * (q₁ + 2) := Nat.mul_pos hk_ge1 (by omega)
    omega
  have ht3 : k ≤ (q₁ + 1) / 2 := by omega
  have hk_le_B : k ≤ semiprimeSupThreshold q₁ q₂ :=
    le_min ht1 (le_min ht2 ht3)
  have hq₁_le_3B : (q₁ : ℝ) / 3 ≤ ((semiprimeSupThreshold q₁ q₂ + 1 : ℕ) : ℝ) := by
    have hnat : q₁ ≤ 3 * (k + 1) := by
      have hd := Nat.div_add_mod q₁ 3
      have hm := Nat.mod_lt q₁ (by norm_num : 0 < 3)
      dsimp [k]; omega
    have hnat2 : q₁ ≤ 3 * (semiprimeSupThreshold q₁ q₂ + 1) :=
      hnat.trans (Nat.mul_le_mul_left 3 (Nat.add_le_add_right hk_le_B 1))
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 3)]
    have hr : (q₁ : ℝ) ≤ ((3 * (semiprimeSupThreshold q₁ q₂ + 1) : ℕ) : ℝ) := by
      exact_mod_cast hnat2
    push_cast at hr ⊢
    linarith
  have hsup := semiprime_minSupDeformCost_ge hP hq₁ hq₂ hlt heq
  have hrat := semiprime_sup_div_log_ratio_ge hP hq₁ hq₂ hlt heq
  refine ⟨hq₁_le_3B.trans hsup, ?_⟩
  have hm := mul_le_mul_of_nonneg_left hq₁_le_3B (by positivity : (0 : ℝ) ≤ (q₂ : ℝ) / 3)
  have hrew : ((q₂ : ℝ) / 3) * ((q₁ : ℝ) / 3) = ((q₁ * q₂ : ℕ) : ℝ) / 9 := by
    push_cast; ring
  rw [hrew] at hm
  exact hm.trans hrat

/-- **Power-Scaled Semiprime Exponent Separation (`q₁ ∈ [c^α, 2 * c^α]`):**
On any prime semiprime triple `1 + 2 * P = c = q₁ * q₂` with `q₁ * (q₁ + 2) ≤ q₂` and
`c^α ≤ q₁ ≤ 2 * c^α`, the supremum deformation cost grows as `minSupDeformCost ≥ c^α / 3` while
the logarithmic deformation cost decays as `minLogDeformCost ≤ 6 * c^(α - 1)`. -/
theorem semiprime_power_scaled_exponent_transfer {P q₁ q₂ : ℕ} {α : ℝ}
    (hP : P.Prime) (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hlt : q₁ < q₂)
    (heq : 1 + 2 * P = q₁ * q₂) (hunbal : q₁ * (q₁ + 2) ≤ q₂)
    (hlow : ((q₁ * q₂ : ℕ) : ℝ) ^ α ≤ (q₁ : ℝ))
    (hhigh : (q₁ : ℝ) ≤ 2 * ((q₁ * q₂ : ℕ) : ℝ) ^ α) :
    ((q₁ * q₂ : ℕ) : ℝ) ^ α / 3 ≤ minSupDeformCost 1 (2 * P) (q₁ * q₂) ∧
    minLogDeformCost 1 (2 * P) (q₁ * q₂) ≤ 6 * ((q₁ * q₂ : ℕ) : ℝ) ^ (α - 1) := by
  have hsup := (semiprime_unbalanced_linear_ratio_ge hP hq₁ hq₂ hlt heq hunbal).1
  have hlog := (semiprime_minLogDeformCost_bounds hP hq₁ hq₂ hlt heq).2.2
  have hq₁_pos : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast hq₁.pos
  have hq₂_pos : (0 : ℝ) < (q₂ : ℝ) := by exact_mod_cast hq₂.pos
  have hc_pos : (0 : ℝ) < ((q₁ * q₂ : ℕ) : ℝ) :=
    by exact_mod_cast Nat.mul_pos hq₁.pos hq₂.pos
  refine ⟨(div_le_div_of_nonneg_right hlow (by norm_num)).trans hsup, hlog.trans ?_⟩
  have h3_eq : (3 : ℝ) / (q₂ : ℝ) = (3 * (q₁ : ℝ)) / ((q₁ * q₂ : ℕ) : ℝ) := by
    push_cast
    field_simp [hq₁_pos.ne', hq₂_pos.ne']
  rw [h3_eq]
  have hle1 : (3 * (q₁ : ℝ)) / ((q₁ * q₂ : ℕ) : ℝ) ≤
      (6 * ((q₁ * q₂ : ℕ) : ℝ) ^ α) / ((q₁ * q₂ : ℕ) : ℝ) := by
    refine div_le_div_of_nonneg_right ?_ hc_pos.le
    linarith
  have hpow_sub : (6 * ((q₁ * q₂ : ℕ) : ℝ) ^ α) / ((q₁ * q₂ : ℕ) : ℝ) =
      6 * ((q₁ * q₂ : ℕ) : ℝ) ^ (α - 1) := by
    rw [Real.rpow_sub hc_pos, Real.rpow_one]
    ring
  rwa [hpow_sub] at hle1

/-- Concrete `norm_num`-certified medium separation record at
`(P, q₁, q₂) = (505709, 97, 10427)` (`1 + 2 * 505709 = 1011419 = 97 * 10427`,
`semiprimeSupThreshold 97 10427 = 48`), achieving cost ratio `≥ 170307`. -/
theorem medium_semiprime_sup_log_ratio_certificate :
    minLogDeformCost 1 (2 * 505709) (97 * 10427) ≤ 3 / 10427 ∧
    49 ≤ minSupDeformCost 1 (2 * 505709) (97 * 10427) ∧
    170307 ≤
      minSupDeformCost 1 (2 * 505709) (97 * 10427) /
        minLogDeformCost 1 (2 * 505709) (97 * 10427) := by
  have hP : Nat.Prime 505709 := by norm_num
  have hq₁ : Nat.Prime 97 := by norm_num
  have hq₂ : Nat.Prime 10427 := by norm_num
  have hlt : 97 < 10427 := by norm_num
  have heq : 1 + 2 * 505709 = 97 * 10427 := by norm_num
  have hB : semiprimeSupThreshold 97 10427 = 48 := by
    unfold semiprimeSupThreshold
    norm_num
  have hlog := (semiprime_minLogDeformCost_bounds hP hq₁ hq₂ hlt heq).2.2
  have hsup := semiprime_minSupDeformCost_ge hP hq₁ hq₂ hlt heq
  have hrat := semiprime_sup_div_log_ratio_ge hP hq₁ hq₂ hlt heq
  rw [hB] at hsup hrat
  norm_num at hlog hsup hrat
  exact ⟨hlog, hsup, by linarith⟩

/-- **Million-Scale Certified Supremum-vs-Logarithmic Separation Record (`> 10^6`):**
At `(P, q₁, q₂) = (3051173, 167, 36541)` (`1 + 2 * 3051173 = 6102347 = 167 * 36541`,
`semiprimeSupThreshold 167 36541 = 83`), `minLogDeformCost ≤ 3 / 36541`,
`84 ≤ minSupDeformCost`, and `1023148 ≤ minSupDeformCost / minLogDeformCost`. -/
theorem record_semiprime_sup_log_ratio_gt_million :
    minLogDeformCost 1 (2 * 3051173) (167 * 36541) ≤ 3 / 36541 ∧
    84 ≤ minSupDeformCost 1 (2 * 3051173) (167 * 36541) ∧
    1023148 ≤
      minSupDeformCost 1 (2 * 3051173) (167 * 36541) /
        minLogDeformCost 1 (2 * 3051173) (167 * 36541) := by
  have hP : Nat.Prime 3051173 := by norm_num
  have hq₁ : Nat.Prime 167 := by norm_num
  have hq₂ : Nat.Prime 36541 := by norm_num
  have hlt : 167 < 36541 := by norm_num
  have heq : 1 + 2 * 3051173 = 167 * 36541 := by norm_num
  have hB : semiprimeSupThreshold 167 36541 = 83 := by
    unfold semiprimeSupThreshold
    norm_num
  have hlog := (semiprime_minLogDeformCost_bounds hP hq₁ hq₂ hlt heq).2.2
  have hsup := semiprime_minSupDeformCost_ge hP hq₁ hq₂ hlt heq
  have hrat := semiprime_sup_div_log_ratio_ge hP hq₁ hq₂ hlt heq
  rw [hB] at hsup hrat
  norm_num at hlog hsup hrat
  exact ⟨hlog, hsup, hrat⟩

/-! ## Section 3: 2D Box Injection (`[0, B]²`) in the Large-Prime Regime & Proth Sharpness -/

/-- Total prime multiplicity `Ω(n) = ∑_{p ∣ n} v_p(n)`. -/
def bigOmega (n : ℕ) : ℕ :=
  ∑ p ∈ n.primeFactors, n.factorization p

@[simp]
lemma bigOmega_one : bigOmega 1 = 0 := by
  simp [bigOmega]

lemma bigOmega_pos {n : ℕ} (hn : 2 ≤ n) : 0 < bigOmega n := by
  obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
  have hp : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd, by omega⟩
  have hf_pos : 0 < n.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
  unfold bigOmega
  exact lt_of_lt_of_le hf_pos
    (single_le_sum (f := fun q ↦ n.factorization q) (fun _ _ ↦ Nat.zero_le _) hp)

lemma bigOmega_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    bigOmega (m * n) = bigOmega m + bigOmega n := by
  unfold bigOmega
  have hS : (m * n).primeFactors = m.primeFactors ∪ n.primeFactors := Nat.primeFactors_mul hm hn
  have hm_zero : ∀ p ∉ m.primeFactors, m.factorization p = 0 := by
    intro p hp
    by_contra hne
    exact hp (Finsupp.mem_support_iff.mpr hne)
  have hn_zero : ∀ p ∉ n.primeFactors, n.factorization p = 0 := by
    intro p hp
    by_contra hne
    exact hp (Finsupp.mem_support_iff.mpr hne)
  rw [hS, sum_subset subset_union_left (fun p _ hp ↦ hm_zero p hp),
    sum_subset subset_union_right (fun p _ hp ↦ hn_zero p hp), ← sum_add_distrib]
  refine sum_congr rfl fun p _ ↦ ?_
  exact congrFun (congrArg DFunLike.coe (Nat.factorization_mul hm hn)) p

lemma disjoint_primeFactors_of_coprime {x y : ℕ} (hcop : x.Coprime y) :
    Disjoint x.primeFactors y.primeFactors := by
  rw [disjoint_left]
  intro p hpx hpy
  have hp : p.Prime := (Nat.mem_primeFactors.mp hpx).1
  have hdx : p ∣ x := (Nat.mem_primeFactors.mp hpx).2.1
  have hdy : p ∣ y := (Nat.mem_primeFactors.mp hpy).2.1
  exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdx hdy)

lemma abs_sub_natCast_le_of_lt_succ {x y B : ℕ} (hx : x < B + 1) (hy : y < B + 1) :
    |(x : ℤ) - (y : ℤ)| ≤ (B : ℤ) := by
  rw [abs_le]
  constructor <;> omega

/-- **2D Quotient-and-Residue Box Pigeonhole (`[0, B]²`):**
For positive `w₁, w₂, M, P` with `z = M * P` and
`B = Nat.sqrt (w₁ + w₂) + (w₁ + w₂) / P + M + 2`, two distinct points in `[0, B]²` share both
their residue modulo `M` and their quotient on division by `min (M * B) z`, producing a nonzero
pair `(u₁, u₂)` and multiplier `u_z` with `|u₁|, |u₂|, |u_z| ≤ B`,
`w₁ * u₁ + w₂ * u₂ = M * u_z`, and `|M * u_z| < z`. -/
theorem exists_two_prime_box_collision {w₁ w₂ M P : ℕ}
    (_hw₁ : 0 < w₁) (_hw₂ : 0 < w₂) (hM : 0 < M) (hP : 0 < P) :
    let B := Nat.sqrt (w₁ + w₂) + (w₁ + w₂) / P + M + 2
    ∃ u₁ u₂ u_z : ℤ,
      (u₁ ≠ 0 ∨ u₂ ≠ 0) ∧
      |u₁| ≤ (B : ℤ) ∧
      |u₂| ≤ (B : ℤ) ∧
      |u_z| ≤ (B : ℤ) ∧
      (w₁ : ℤ) * u₁ + (w₂ : ℤ) * u₂ = (M : ℤ) * u_z ∧
      |(M : ℤ) * u_z| < ((M * P : ℕ) : ℤ) := by
  let z : ℕ := M * P
  have hz : 0 < z := Nat.mul_pos hM hP
  let s : ℕ := Nat.sqrt (w₁ + w₂)
  let q : ℕ := (w₁ + w₂) / P
  let B : ℕ := s + q + M + 2
  have hB_def : B = s + q + M + 2 := rfl
  have hs_nn : 0 ≤ s := Nat.zero_le s
  have hq_nn : 0 ≤ q := Nat.zero_le q
  have hB_pos : 0 < B := by rw [hB_def]; linarith
  have hs_le_B : s + 1 ≤ B := by rw [hB_def]; linarith
  have hq_le_B : q + 1 ≤ B := by rw [hB_def]; linarith
  have hM_le_B : M ≤ B := by rw [hB_def]; linarith
  let Δ : ℕ := min (M * B) z
  have hΔ_pos : 0 < Δ := lt_min (Nat.mul_pos hM hB_pos) hz
  have hcard_lt : M * (((w₁ + w₂) * B) / Δ + 1) < (B + 1) * (B + 1) := by
    by_cases hle : M * B ≤ z
    · have hΔ_eq : Δ = M * B := min_eq_left hle
      rw [hΔ_eq, Nat.mul_div_mul_right (w₁ + w₂) M hB_pos]
      have hmul_le : M * ((w₁ + w₂) / M + 1) ≤ (w₁ + w₂) + M := by
        rw [mul_add, mul_one]
        exact Nat.add_le_add_right (Nat.mul_div_le (w₁ + w₂) M) M
      have hsqrt_lt : w₁ + w₂ < (s + 1) ^ 2 := by
        have hlt : w₁ + w₂ < (s + 1) * (s + 1) := Nat.lt_succ_sqrt (w₁ + w₂)
        linarith [show (s + 1) * (s + 1) = (s + 1) ^ 2 by ring]
      have hsq_le : (s + 1) ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left hs_le_B 2
      nlinarith
    · have hΔ_eq : Δ = z := min_eq_right (le_of_not_ge hle)
      rw [hΔ_eq]
      have h1 : (M * (((w₁ + w₂) * B) / z)) * P ≤ (w₁ + w₂) * B := by
        calc (M * (((w₁ + w₂) * B) / z)) * P = (((w₁ + w₂) * B) / z) * (M * P) := by ring
          _ = (((w₁ + w₂) * B) / z) * z := rfl
          _ ≤ (w₁ + w₂) * B := Nat.div_mul_le_self _ _
      have hdiv_lt : w₁ + w₂ < P * (q + 1) := by
        have hd := Nat.div_add_mod (w₁ + w₂) P
        have hm := Nat.mod_lt (w₁ + w₂) hP
        dsimp [q]
        nlinarith
      have h2 : (w₁ + w₂) * B < ((q + 1) * B) * P := by
        have hmB := Nat.mul_lt_mul_of_pos_right hdiv_lt hB_pos
        linarith [show (P * (q + 1)) * B = ((q + 1) * B) * P by ring]
      have hlt_quot : M * (((w₁ + w₂) * B) / z) < (q + 1) * B :=
        Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt h1 h2)
      have hqB_le : (q + 1) * B ≤ B * B := Nat.mul_le_mul_right B hq_le_B
      nlinarith
  have : NeZero M := ⟨hM.ne'⟩
  let val : Fin (B + 1) × Fin (B + 1) → ℕ := fun r ↦ w₁ * (r.1 : ℕ) + w₂ * (r.2 : ℕ)
  have hval_div : ∀ r : Fin (B + 1) × Fin (B + 1), val r / Δ < ((w₁ + w₂) * B) / Δ + 1 := by
    intro r
    have hr1 : (r.1 : ℕ) ≤ B := Nat.le_of_lt_succ r.1.isLt
    have hr2 : (r.2 : ℕ) ≤ B := Nat.le_of_lt_succ r.2.isLt
    have hval_le : val r ≤ (w₁ + w₂) * B := by
      dsimp [val]; nlinarith
    exact Nat.lt_succ_of_le (Nat.div_le_div_right hval_le)
  let Φ : Fin (B + 1) × Fin (B + 1) → ZMod M × Fin (((w₁ + w₂) * B) / Δ + 1) :=
    fun r ↦ (((val r : ℕ) : ZMod M), ⟨val r / Δ, hval_div r⟩)
  have hcard_fintype :
      Fintype.card (ZMod M × Fin (((w₁ + w₂) * B) / Δ + 1)) <
        Fintype.card (Fin (B + 1) × Fin (B + 1)) := by
    simpa [ZMod.card] using hcard_lt
  have hnot_inj : ¬ Function.Injective Φ := fun hinj ↦
    not_le_of_gt hcard_fintype (Fintype.card_le_of_injective Φ hinj)
  unfold Function.Injective at hnot_inj
  push Not at hnot_inj
  obtain ⟨p, p', hΦ_eq, hpq_ne⟩ := hnot_inj
  let u₁ : ℤ := ((p.1 : ℕ) : ℤ) - ((p'.1 : ℕ) : ℤ)
  let u₂ : ℤ := ((p.2 : ℕ) : ℤ) - ((p'.2 : ℕ) : ℤ)
  let S : ℤ := (w₁ : ℤ) * u₁ + (w₂ : ℤ) * u₂
  have hS_eq : S = (val p : ℤ) - (val p' : ℤ) := by
    dsimp [S, u₁, u₂, val]; ring
  have hfst : ((val p : ℕ) : ZMod M) = ((val p' : ℕ) : ZMod M) := congrArg Prod.fst hΦ_eq
  have hsnd : val p / Δ = val p' / Δ := congrArg (fun x ↦ (x.2 : ℕ)) hΦ_eq
  have hSzmod : (S : ZMod M) = 0 := by
    rw [hS_eq]; push_cast; simp [hfst]
  obtain ⟨u_z, hu_z⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd S M).mp hSzmod
  have hS_lt_Δ : |S| < (Δ : ℤ) := by
    have hdp := Nat.div_add_mod (val p) Δ
    have hdq := Nat.div_add_mod (val p') Δ
    have hmp := Nat.mod_lt (val p) hΔ_pos
    have hmq := Nat.mod_lt (val p') hΔ_pos
    have hdiff_mod : S = ((val p % Δ : ℕ) : ℤ) - ((val p' % Δ : ℕ) : ℤ) := by
      have hp_z : (Δ : ℤ) * ((val p / Δ : ℕ) : ℤ) + ((val p % Δ : ℕ) : ℤ) = (val p : ℤ) := by
        exact_mod_cast hdp
      have hq_z : (Δ : ℤ) * ((val p' / Δ : ℕ) : ℤ) + ((val p' % Δ : ℕ) : ℤ) = (val p' : ℤ) := by
        exact_mod_cast hdq
      rw [hsnd] at hp_z
      linarith
    rw [hdiff_mod, abs_lt]
    constructor <;> omega
  have hΔ_le_MB : (Δ : ℤ) ≤ ((M * B : ℕ) : ℤ) := by
    exact_mod_cast (min_le_left (M * B) z)
  have hΔ_le_z : (Δ : ℤ) ≤ (z : ℤ) := by
    exact_mod_cast (min_le_right (M * B) z)
  refine ⟨u₁, u₂, u_z, ?_, ?_, ?_, ?_, hu_z, ?_⟩
  · by_contra hboth
    push Not at hboth
    apply hpq_ne
    have h1 : (p.1 : ℕ) = (p'.1 : ℕ) := by dsimp [u₁] at hboth; omega
    have h2 : (p.2 : ℕ) = (p'.2 : ℕ) := by dsimp [u₂] at hboth; omega
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  · exact abs_sub_natCast_le_of_lt_succ p.1.isLt p'.1.isLt
  · exact abs_sub_natCast_le_of_lt_succ p.2.isLt p'.2.isLt
  · have hlt_MB : |(M : ℤ) * u_z| < (M : ℤ) * (B : ℤ) := by
      have h1 : |(M : ℤ) * u_z| < ((M * B : ℕ) : ℤ) := by
        rw [← hu_z]; exact lt_of_lt_of_le hS_lt_Δ hΔ_le_MB
      simpa [Nat.cast_mul] using h1
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg M)] at hlt_MB
    have hM_z : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM
    nlinarith
  · rw [← hu_z]
    exact lt_of_lt_of_le hS_lt_Δ hΔ_le_z

lemma coprime_mul_eq_zero_of_abs_lt {u z : ℕ} (_hu : 0 < u) (hz : 0 < z)
    (hcop : u.Coprime z) {D_u D_z : ℤ}
    (heq : (u : ℤ) * D_z = (z : ℤ) * D_u) (hlt : |D_z| < (z : ℤ)) :
    D_z = 0 ∧ D_u = 0 := by
  have hnat_eq : u * D_z.natAbs = z * D_u.natAbs := by
    have h := congrArg Int.natAbs heq
    simpa [Int.natAbs_mul] using h
  have hdvd : z ∣ D_z.natAbs :=
    hcop.symm.dvd_of_dvd_mul_left ⟨D_u.natAbs, by linarith⟩
  have hDz_lt : D_z.natAbs < z := by
    have h1 : ((D_z.natAbs : ℕ) : ℤ) < (z : ℤ) := by
      rwa [Int.natCast_natAbs]
    exact_mod_cast h1
  have hDz0 : D_z.natAbs = 0 := by
    by_contra hne
    have hge := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd
    omega
  have hDz : D_z = 0 := Int.natAbs_eq_zero.mp hDz0
  rw [hDz, mul_zero] at heq
  have hz_ne : (z : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hz.ne'
  rcases mul_eq_zero.mp heq.symm with h0 | hDu
  · exact False.elim (hz_ne h0)
  · exact ⟨hDz, hDu⟩

lemma large_prime_factorization_eq_one_and_div_sq_lt {z c P : ℕ}
    (hz2 : 2 ≤ z) (hzc : z ≤ c) (hP_mem : P ∈ z.primeFactors) (hP_gt : c < P ^ 2) :
    z.factorization P = 1 ∧ 0 < z / P ∧ (z / P) * P = z ∧ (z / P) ^ 2 < c := by
  obtain ⟨hP_prime, hP_dvd, _⟩ := Nat.mem_primeFactors.mp hP_mem
  have hf_ge1 : 1 ≤ z.factorization P := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hP_mem)
  have hf_le1 : z.factorization P ≤ 1 := by
    by_contra hgt
    have h2 : 2 ≤ z.factorization P := by omega
    have hdvd2 : P ^ 2 ∣ z := (pow_dvd_pow P h2).trans (Nat.ordProj_dvd z P)
    have hle_z : P ^ 2 ≤ z := Nat.le_of_dvd (by omega) hdvd2
    omega
  have hf_eq1 : z.factorization P = 1 := by omega
  have hmul : (z / P) * P = z := Nat.div_mul_cancel hP_dvd
  have hM_pos : 0 < z / P := Nat.div_pos (Nat.le_of_dvd (by omega) hP_dvd) hP_prime.pos
  have hM_lt_P : z / P < P := by
    nlinarith
  have hM_sq : (z / P) ^ 2 < c := by
    have h1 : (z / P) * (z / P) < (z / P) * P := Nat.mul_lt_mul_of_pos_left hM_lt_P hM_pos
    nlinarith
  exact ⟨hf_eq1, hM_pos, hmul, hM_sq⟩

lemma single_prime_weight_pastenDeriv {x p : ℕ} (hp : p ∈ x.primeFactors) (u : ℤ) :
    pastenDeriv (fun q ↦ if q = p then u else 0) x =
      ((x.factorization p * (x / p) : ℕ) : ℤ) * u := by
  unfold pastenDeriv
  rw [sum_eq_single p]
  · simp [Nat.cast_mul]
  · intro q _ hqp
    simp [hqp]
  · intro hnot
    exact False.elim (hnot hp)

lemma nat_le_rpow_half_of_sq_le {m K : ℕ} (h : m ^ 2 ≤ K) :
    (m : ℝ) ≤ (K : ℝ) ^ (1 / 2 : ℝ) := by
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have h_r : (m : ℝ) ^ (2 : ℕ) ≤ (K : ℝ) := by exact_mod_cast h
  have hr := Real.rpow_le_rpow (by positivity) h_r (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← Real.rpow_natCast (m : ℝ) 2, ← Real.rpow_mul hm_nn] at hr
  norm_num at hr
  simpa using hr

lemma rpow_half_le_nat_of_le_sq {K P : ℕ} (h : K ≤ P ^ 2) :
    (K : ℝ) ^ (1 / 2 : ℝ) ≤ (P : ℝ) := by
  have hP_nn : (0 : ℝ) ≤ (P : ℝ) := Nat.cast_nonneg P
  have h_r : (K : ℝ) ≤ (P : ℝ) ^ (2 : ℕ) := by exact_mod_cast h
  have hr := Real.rpow_le_rpow (Nat.cast_nonneg K) h_r (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← Real.rpow_natCast (P : ℝ) 2, ← Real.rpow_mul hP_nn] at hr
  norm_num at hr
  simpa using hr

lemma box_bound_le_bigOmega_sqrt {w₁ w₂ P M c Ω : ℕ}
    (hc4 : 4 ≤ c) (hΩ_pos : 1 ≤ Ω) (hw_le : w₁ + w₂ ≤ Ω * c)
    (hP_gt : c < P ^ 2) (hM_sq : M ^ 2 < c) :
    ((Nat.sqrt (w₁ + w₂) + (w₁ + w₂) / P + M + 2 : ℕ) : ℝ) ≤
      (2 * (Ω : ℝ) + 2) * (c : ℝ) ^ (1 / 2 : ℝ) := by
  have hc_pos : (0 : ℝ) < (c : ℝ) := by positivity
  have hc_half_pos : (0 : ℝ) < (c : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hc_pos _
  have h1 : ((Nat.sqrt (w₁ + w₂) : ℕ) : ℝ) ≤ (Ω : ℝ) * (c : ℝ) ^ (1 / 2 : ℝ) := by
    have hsq : (Nat.sqrt (w₁ + w₂)) ^ 2 ≤ Ω ^ 2 * c := by
      have hs := Nat.sqrt_le (w₁ + w₂)
      have hΩ2 : Ω ≤ Ω ^ 2 := by nlinarith
      have hΩc : Ω * c ≤ Ω ^ 2 * c := Nat.mul_le_mul_right c hΩ2
      nlinarith
    have hr := nat_le_rpow_half_of_sq_le hsq
    have hrhs : ((Ω ^ 2 * c : ℕ) : ℝ) ^ (1 / 2 : ℝ) = (Ω : ℝ) * (c : ℝ) ^ (1 / 2 : ℝ) := by
      push_cast
      rw [Real.mul_rpow (by positivity) hc_pos.le,
        ← Real.rpow_natCast (Ω : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg Ω)]
      norm_num
    rwa [hrhs] at hr
  have h2 : (((w₁ + w₂) / P : ℕ) : ℝ) ≤ (Ω : ℝ) * (c : ℝ) ^ (1 / 2 : ℝ) := by
    apply le_of_mul_le_mul_right _ hc_half_pos
    have hP_ge : (c : ℝ) ^ (1 / 2 : ℝ) ≤ (P : ℝ) := rpow_half_le_nat_of_le_sq hP_gt.le
    have hnat : ((w₁ + w₂) / P) * P ≤ Ω * c := (Nat.div_mul_le_self _ _).trans hw_le
    have hnat_r : (((w₁ + w₂) / P : ℕ) : ℝ) * (P : ℝ) ≤ (Ω : ℝ) * (c : ℝ) := by
      exact_mod_cast hnat
    have hc_split : (c : ℝ) ^ (1 / 2 : ℝ) * (c : ℝ) ^ (1 / 2 : ℝ) = (c : ℝ) := by
      rw [← Real.rpow_add hc_pos]
      norm_num
    calc (((w₁ + w₂) / P : ℕ) : ℝ) * (c : ℝ) ^ (1 / 2 : ℝ)
        ≤ (((w₁ + w₂) / P : ℕ) : ℝ) * (P : ℝ) :=
          mul_le_mul_of_nonneg_left hP_ge (Nat.cast_nonneg _)
      _ ≤ (Ω : ℝ) * (c : ℝ) := hnat_r
      _ = ((Ω : ℝ) * (c : ℝ) ^ (1 / 2 : ℝ)) * (c : ℝ) ^ (1 / 2 : ℝ) := by
          rw [mul_assoc, hc_split]
  have h3 : (M : ℝ) ≤ (c : ℝ) ^ (1 / 2 : ℝ) := nat_le_rpow_half_of_sq_le hM_sq.le
  have h4 : (2 : ℝ) ≤ (c : ℝ) ^ (1 / 2 : ℝ) :=
    nat_le_rpow_half_of_sq_le (show 2 ^ 2 ≤ c by omega)
  push_cast
  linarith

lemma glued_three_prime_abs_le {S_a S_b S_c : Finset ℕ} {p_a p_b p_c q : ℕ}
    {u_a u_b u_c : ℤ} {B : ℕ}
    (hua : |u_a| ≤ (B : ℤ)) (hub : |u_b| ≤ (B : ℤ)) (huc : |u_c| ≤ (B : ℤ)) :
    |(if q ∈ S_a then (if q = p_a then u_a else 0)
      else if q ∈ S_b then (if q = p_b then u_b else 0)
      else if q ∈ S_c then (if q = p_c then u_c else 0)
      else 0)| ≤ (B : ℤ) := by
  have h0B : (0 : ℤ) ≤ (B : ℤ) := Nat.cast_nonneg B
  by_cases hqa : q ∈ S_a
  · simp only [hqa, ↓reduceIte]
    by_cases h1 : q = p_a
    · simp only [h1, ↓reduceIte]; exact hua
    · simp only [h1, ↓reduceIte, abs_zero]; exact h0B
  · simp only [hqa, ↓reduceIte]
    by_cases hqb : q ∈ S_b
    · simp only [hqb, ↓reduceIte]
      by_cases h1 : q = p_b
      · simp only [h1, ↓reduceIte]; exact hub
      · simp only [h1, ↓reduceIte, abs_zero]; exact h0B
    · simp only [hqb, ↓reduceIte]
      by_cases hqc : q ∈ S_c
      · simp only [hqc, ↓reduceIte]
        by_cases h1 : q = p_c
        · simp only [h1, ↓reduceIte]; exact huc
        · simp only [h1, ↓reduceIte, abs_zero]; exact h0B
      · simp only [hqc, ↓reduceIte, abs_zero]; exact h0B

lemma exists_prime_weight_le_bigOmega_mul {x c : ℕ} (hx2 : 2 ≤ x) (hxc : x ≤ c) :
    ∃ p ∈ x.primeFactors,
      0 < x.factorization p * (x / p) ∧ x.factorization p * (x / p) ≤ bigOmega x * c := by
  obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd (by omega : x ≠ 1)
  have hp : p ∈ x.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd, by omega⟩
  have hf_pos : 0 < x.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
  have hdiv_pos : 0 < x / p := Nat.div_pos (Nat.le_of_dvd (by omega) hp_dvd) hp_prime.pos
  have hf_le : x.factorization p ≤ bigOmega x := by
    unfold bigOmega
    exact single_le_sum (f := fun q ↦ x.factorization q) (fun _ _ ↦ Nat.zero_le _) hp
  have hw_le : x.factorization p * (x / p) ≤ bigOmega x * c := by
    calc x.factorization p * (x / p) ≤ x.factorization p * x :=
          Nat.mul_le_mul_left _ (Nat.div_le_self x p)
      _ ≤ bigOmega x * c := Nat.mul_le_mul hf_le hxc
  exact ⟨p, hp, Nat.mul_pos hf_pos hdiv_pos, hw_le⟩

/-- **Unconditional Large-Prime `O(Ω(abc) * c^(1/2))` Supremum-Norm Theorem:**
For every primitive two-branch triple `a + b = c` (`2 ≤ a`, `2 ≤ b`, `a.Coprime b`), if any prime
factor `P ∈ (a * b * c).primeFactors` satisfies `c < P^2`, then unconditionally there exists a
nondegenerate (`W_ψ(a, b) ≠ 0`) additive Pasten deformation `D_ψ(a) + D_ψ(b) = D_ψ(c)` satisfying
`pastenSupNormOn ψ (a * b * c).primeFactors ≤ (2 * Ω(a * b * c) + 2) * c^(1/2)`. -/
theorem exists_supNorm_le_sqrt_of_large_prime {a b c : ℕ}
    (ha2 : 2 ≤ a) (hb2 : 2 ≤ b) (hab : a.Coprime b) (hs : a + b = c)
    (hlarge : ∃ P ∈ (a * b * c).primeFactors, c < P ^ 2) :
    ∃ ψ : ℕ → ℤ,
      pastenDeriv ψ a + pastenDeriv ψ b = pastenDeriv ψ c ∧
      pastenWronskian ψ a b ≠ 0 ∧
      pastenSupNormOn ψ (a * b * c).primeFactors ≤
        (2 * (bigOmega (a * b * c) : ℝ) + 2) * (c : ℝ) ^ (1 / 2 : ℝ) := by
  have ha_pos : 0 < a := by omega
  have hb_pos : 0 < b := by omega
  have hc4 : 4 ≤ c := by omega
  have hc2 : 2 ≤ c := by omega
  have hc_pos : 0 < c := by omega
  have hac : a.Coprime c := by rw [← hs]; exact Nat.coprime_self_add_right.mpr hab
  have hbc : b.Coprime c := by rw [← hs, add_comm]; exact Nat.coprime_self_add_right.mpr hab.symm
  have hdisj_ab := disjoint_primeFactors_of_coprime hab
  have hdisj_ac := disjoint_primeFactors_of_coprime hac
  have hdisj_bc := disjoint_primeFactors_of_coprime hbc
  have hS_abc : (a * b * c).primeFactors =
      a.primeFactors ∪ b.primeFactors ∪ c.primeFactors := by
    rw [Nat.primeFactors_mul (mul_ne_zero ha_pos.ne' hb_pos.ne') hc_pos.ne',
      Nat.primeFactors_mul ha_pos.ne' hb_pos.ne']
  have hbo_abc : bigOmega (a * b * c) = bigOmega a + bigOmega b + bigOmega c := by
    rw [bigOmega_mul (mul_ne_zero ha_pos.ne' hb_pos.ne') hc_pos.ne',
      bigOmega_mul ha_pos.ne' hb_pos.ne']
  have habc_ge2 : 2 ≤ a * b * c := by
    calc 2 ≤ 2 * 2 * 4 := by norm_num
      _ ≤ a * b * c := Nat.mul_le_mul (Nat.mul_le_mul ha2 hb2) hc4
  have hΩ_pos : 1 ≤ bigOmega (a * b * c) := bigOmega_pos habc_ge2
  have hs_z : (a : ℤ) + (b : ℤ) = (c : ℤ) := by exact_mod_cast hs
  obtain ⟨P, hP_mem, hP_gt⟩ := hlarge
  have hP_pos : 0 < P := (Nat.mem_primeFactors.mp hP_mem).1.pos
  rw [hS_abc, mem_union, mem_union] at hP_mem
  rcases hP_mem with (hPa | hPb) | hPc
  · -- Subcase 1: Large prime P divides a
    obtain ⟨hfP, hM_pos, hMP_eq, hM_sq⟩ :=
      large_prime_factorization_eq_one_and_div_sq_lt ha2 (by omega) hPa hP_gt
    obtain ⟨pc, hpc, hwc_pos, hwc_le⟩ :=
      exists_prime_weight_le_bigOmega_mul (c := c) hc2 (le_refl c)
    obtain ⟨pb, hpb, hwb_pos, hwb_le⟩ :=
      exists_prime_weight_le_bigOmega_mul (c := c) hb2 (by omega)
    let wc := c.factorization pc * (c / pc)
    let wb := b.factorization pb * (b / pb)
    let M := a / P
    let B := Nat.sqrt (wc + wb) + (wc + wb) / P + M + 2
    obtain ⟨uc, ub_tilde, ua, hne_u, huc_le, hub_le, hua_le, hbox_eq, hbox_lt⟩ :=
      exists_two_prime_box_collision hwc_pos hwb_pos hM_pos hP_pos
    rw [hMP_eq] at hbox_lt
    let ψ_a : ℕ → ℤ := fun q ↦ if q = P then ua else 0
    let ψ_b : ℕ → ℤ := fun q ↦ if q = pb then -ub_tilde else 0
    let ψ_c : ℕ → ℤ := fun q ↦ if q = pc then uc else 0
    let ψ : ℕ → ℤ := fun q ↦
      if q ∈ a.primeFactors then ψ_a q
      else if q ∈ b.primeFactors then ψ_b q
      else if q ∈ c.primeFactors then ψ_c q
      else 0
    have hda : pastenDeriv ψ a = (M : ℤ) * ua := by
      have hc1 : pastenDeriv ψ a = pastenDeriv ψ_a a :=
        pastenDeriv_congr fun q hq ↦ by simp only [ψ, hq, ↓reduceIte]
      rw [hc1]
      dsimp only [ψ_a]
      rw [single_prime_weight_pastenDeriv hPa ua, hfP, one_mul]
    have hdb : pastenDeriv ψ b = -(wb : ℤ) * ub_tilde := by
      have hc1 : pastenDeriv ψ b = pastenDeriv ψ_b b :=
        pastenDeriv_congr fun q hq ↦ by
          have hna : q ∉ a.primeFactors := disjoint_right.mp hdisj_ab hq
          simp only [ψ, hq, hna, ↓reduceIte]
      rw [hc1]
      dsimp only [ψ_b]
      rw [single_prime_weight_pastenDeriv hpb (-ub_tilde)]
      ring
    have hdc : pastenDeriv ψ c = (wc : ℤ) * uc := by
      have hc1 : pastenDeriv ψ c = pastenDeriv ψ_c c :=
        pastenDeriv_congr fun q hq ↦ by
          have hna : q ∉ a.primeFactors := disjoint_right.mp hdisj_ac hq
          have hnb : q ∉ b.primeFactors := disjoint_right.mp hdisj_bc hq
          simp only [ψ, hq, hna, hnb, ↓reduceIte]
      rw [hc1]
      dsimp only [ψ_c]
      rw [single_prime_weight_pastenDeriv hpc uc]
    have hadd : pastenDeriv ψ a + pastenDeriv ψ b = pastenDeriv ψ c := by
      rw [hda, hdb, hdc]; linarith
    refine ⟨ψ, hadd, ?_, ?_⟩
    · intro hW0
      unfold pastenWronskian at hW0
      obtain ⟨hda0, hdb0⟩ :=
        coprime_mul_eq_zero_of_abs_lt hb_pos ha_pos hab.symm
          (show (b : ℤ) * pastenDeriv ψ a = (a : ℤ) * pastenDeriv ψ b by linarith)
          (by rwa [hda])
      have hdc0 : pastenDeriv ψ c = 0 := by linarith
      rw [hdb] at hdb0
      rw [hdc] at hdc0
      have hwc_ne : (wc : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hwc_pos.ne'
      have hwb_ne : (wb : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hwb_pos.ne'
      have huc0 : uc = 0 := by
        rcases mul_eq_zero.mp hdc0 with h0 | h0
        · exact False.elim (hwc_ne h0)
        · exact h0
      have hub0 : ub_tilde = 0 := by
        have h1 : (wb : ℤ) * ub_tilde = 0 := by linarith
        rcases mul_eq_zero.mp h1 with h0 | h0
        · exact False.elim (hwb_ne h0)
        · exact h0
      rcases hne_u with h1 | h2
      · exact h1 huc0
      · exact h2 hub0
    · have hψ_le_B : pastenSupNormOn ψ (a * b * c).primeFactors ≤ (B : ℝ) := by
        unfold pastenSupNormOn
        split_ifs with hne
        · refine sup'_le hne _ fun q _ ↦ ?_
          have hq_abs : |ψ q| ≤ (B : ℤ) :=
            glued_three_prime_abs_le hua_le ((abs_neg ub_tilde).symm ▸ hub_le) huc_le
          have hr : ((|ψ q| : ℤ) : ℝ) ≤ ((B : ℤ) : ℝ) := by exact_mod_cast hq_abs
          simpa only [Int.cast_abs, Int.cast_natCast] using hr
        · exact Nat.cast_nonneg B
      have hw_sum : wc + wb ≤ bigOmega (a * b * c) * c := by
        have h1 : wc + wb ≤ (bigOmega c + bigOmega b) * c := by
          rw [add_mul]; exact Nat.add_le_add hwc_le hwb_le
        have h2 : (bigOmega c + bigOmega b) * c ≤ bigOmega (a * b * c) * c :=
          Nat.mul_le_mul_right c (by rw [hbo_abc]; omega)
        exact h1.trans h2
      exact hψ_le_B.trans (box_bound_le_bigOmega_sqrt hc4 hΩ_pos hw_sum hP_gt hM_sq)
  · -- Subcase 2: Large prime P divides b
    obtain ⟨hfP, hM_pos, hMP_eq, hM_sq⟩ :=
      large_prime_factorization_eq_one_and_div_sq_lt hb2 (by omega) hPb hP_gt
    obtain ⟨pc, hpc, hwc_pos, hwc_le⟩ :=
      exists_prime_weight_le_bigOmega_mul (c := c) hc2 (le_refl c)
    obtain ⟨pa, hpa, hwa_pos, hwa_le⟩ :=
      exists_prime_weight_le_bigOmega_mul (c := c) ha2 (by omega)
    let wc := c.factorization pc * (c / pc)
    let wa := a.factorization pa * (a / pa)
    let M := b / P
    let B := Nat.sqrt (wc + wa) + (wc + wa) / P + M + 2
    obtain ⟨uc, ua_tilde, ub, hne_u, huc_le, hua_le, hub_le, hbox_eq, hbox_lt⟩ :=
      exists_two_prime_box_collision hwc_pos hwa_pos hM_pos hP_pos
    rw [hMP_eq] at hbox_lt
    let ψ_a : ℕ → ℤ := fun q ↦ if q = pa then -ua_tilde else 0
    let ψ_b : ℕ → ℤ := fun q ↦ if q = P then ub else 0
    let ψ_c : ℕ → ℤ := fun q ↦ if q = pc then uc else 0
    let ψ : ℕ → ℤ := fun q ↦
      if q ∈ a.primeFactors then ψ_a q
      else if q ∈ b.primeFactors then ψ_b q
      else if q ∈ c.primeFactors then ψ_c q
      else 0
    have hda : pastenDeriv ψ a = -(wa : ℤ) * ua_tilde := by
      have hc1 : pastenDeriv ψ a = pastenDeriv ψ_a a :=
        pastenDeriv_congr fun q hq ↦ by simp only [ψ, hq, ↓reduceIte]
      rw [hc1]
      dsimp only [ψ_a]
      rw [single_prime_weight_pastenDeriv hpa (-ua_tilde)]
      ring
    have hdb : pastenDeriv ψ b = (M : ℤ) * ub := by
      have hc1 : pastenDeriv ψ b = pastenDeriv ψ_b b :=
        pastenDeriv_congr fun q hq ↦ by
          have hna : q ∉ a.primeFactors := disjoint_right.mp hdisj_ab hq
          simp only [ψ, hq, hna, ↓reduceIte]
      rw [hc1]
      dsimp only [ψ_b]
      rw [single_prime_weight_pastenDeriv hPb ub, hfP, one_mul]
    have hdc : pastenDeriv ψ c = (wc : ℤ) * uc := by
      have hc1 : pastenDeriv ψ c = pastenDeriv ψ_c c :=
        pastenDeriv_congr fun q hq ↦ by
          have hna : q ∉ a.primeFactors := disjoint_right.mp hdisj_ac hq
          have hnb : q ∉ b.primeFactors := disjoint_right.mp hdisj_bc hq
          simp only [ψ, hq, hna, hnb, ↓reduceIte]
      rw [hc1]
      dsimp only [ψ_c]
      rw [single_prime_weight_pastenDeriv hpc uc]
    have hadd : pastenDeriv ψ a + pastenDeriv ψ b = pastenDeriv ψ c := by
      rw [hda, hdb, hdc]; linarith
    refine ⟨ψ, hadd, ?_, ?_⟩
    · intro hW0
      unfold pastenWronskian at hW0
      have hcb_eq : (c : ℤ) * pastenDeriv ψ b = (b : ℤ) * pastenDeriv ψ c := by
        linear_combination hW0 - hs_z * pastenDeriv ψ b + (b : ℤ) * hadd
      obtain ⟨hdb0, hdc0⟩ :=
        coprime_mul_eq_zero_of_abs_lt hc_pos hb_pos hbc.symm hcb_eq (by rwa [hdb])
      have hda0 : pastenDeriv ψ a = 0 := by linarith
      rw [hda] at hda0
      rw [hdc] at hdc0
      have hwc_ne : (wc : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hwc_pos.ne'
      have hwa_ne : (wa : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hwa_pos.ne'
      have huc0 : uc = 0 := by
        rcases mul_eq_zero.mp hdc0 with h0 | h0
        · exact False.elim (hwc_ne h0)
        · exact h0
      have hua0 : ua_tilde = 0 := by
        have h1 : (wa : ℤ) * ua_tilde = 0 := by linarith
        rcases mul_eq_zero.mp h1 with h0 | h0
        · exact False.elim (hwa_ne h0)
        · exact h0
      rcases hne_u with h1 | h2
      · exact h1 huc0
      · exact h2 hua0
    · have hψ_le_B : pastenSupNormOn ψ (a * b * c).primeFactors ≤ (B : ℝ) := by
        unfold pastenSupNormOn
        split_ifs with hne
        · refine sup'_le hne _ fun q _ ↦ ?_
          have hq_abs : |ψ q| ≤ (B : ℤ) :=
            glued_three_prime_abs_le ((abs_neg ua_tilde).symm ▸ hua_le) hub_le huc_le
          have hr : ((|ψ q| : ℤ) : ℝ) ≤ ((B : ℤ) : ℝ) := by exact_mod_cast hq_abs
          simpa only [Int.cast_abs, Int.cast_natCast] using hr
        · exact Nat.cast_nonneg B
      have hw_sum : wc + wa ≤ bigOmega (a * b * c) * c := by
        have h1 : wc + wa ≤ (bigOmega c + bigOmega a) * c := by
          rw [add_mul]; exact Nat.add_le_add hwc_le hwa_le
        have h2 : (bigOmega c + bigOmega a) * c ≤ bigOmega (a * b * c) * c :=
          Nat.mul_le_mul_right c (by rw [hbo_abc]; omega)
        exact h1.trans h2
      exact hψ_le_B.trans (box_bound_le_bigOmega_sqrt hc4 hΩ_pos hw_sum hP_gt hM_sq)
  · -- Subcase 3: Large prime P divides c
    obtain ⟨hfP, hM_pos, hMP_eq, hM_sq⟩ :=
      large_prime_factorization_eq_one_and_div_sq_lt hc2 (le_refl c) hPc hP_gt
    obtain ⟨pa, hpa, hwa_pos, hwa_le⟩ :=
      exists_prime_weight_le_bigOmega_mul (c := c) ha2 (by omega)
    obtain ⟨pb, hpb, hwb_pos, hwb_le⟩ :=
      exists_prime_weight_le_bigOmega_mul (c := c) hb2 (by omega)
    let wa := a.factorization pa * (a / pa)
    let wb := b.factorization pb * (b / pb)
    let M := c / P
    let B := Nat.sqrt (wa + wb) + (wa + wb) / P + M + 2
    obtain ⟨ua, ub, uc, hne_u, hua_le, hub_le, huc_le, hbox_eq, hbox_lt⟩ :=
      exists_two_prime_box_collision hwa_pos hwb_pos hM_pos hP_pos
    rw [hMP_eq] at hbox_lt
    let ψ_a : ℕ → ℤ := fun q ↦ if q = pa then ua else 0
    let ψ_b : ℕ → ℤ := fun q ↦ if q = pb then ub else 0
    let ψ_c : ℕ → ℤ := fun q ↦ if q = P then uc else 0
    let ψ : ℕ → ℤ := fun q ↦
      if q ∈ a.primeFactors then ψ_a q
      else if q ∈ b.primeFactors then ψ_b q
      else if q ∈ c.primeFactors then ψ_c q
      else 0
    have hda : pastenDeriv ψ a = (wa : ℤ) * ua := by
      have hc1 : pastenDeriv ψ a = pastenDeriv ψ_a a :=
        pastenDeriv_congr fun q hq ↦ by simp only [ψ, hq, ↓reduceIte]
      rw [hc1]
      dsimp only [ψ_a]
      rw [single_prime_weight_pastenDeriv hpa ua]
    have hdb : pastenDeriv ψ b = (wb : ℤ) * ub := by
      have hc1 : pastenDeriv ψ b = pastenDeriv ψ_b b :=
        pastenDeriv_congr fun q hq ↦ by
          have hna : q ∉ a.primeFactors := disjoint_right.mp hdisj_ab hq
          simp only [ψ, hq, hna, ↓reduceIte]
      rw [hc1]
      dsimp only [ψ_b]
      rw [single_prime_weight_pastenDeriv hpb ub]
    have hdc : pastenDeriv ψ c = (M : ℤ) * uc := by
      have hc1 : pastenDeriv ψ c = pastenDeriv ψ_c c :=
        pastenDeriv_congr fun q hq ↦ by
          have hna : q ∉ a.primeFactors := disjoint_right.mp hdisj_ac hq
          have hnb : q ∉ b.primeFactors := disjoint_right.mp hdisj_bc hq
          simp only [ψ, hq, hna, hnb, ↓reduceIte]
      rw [hc1]
      dsimp only [ψ_c]
      rw [single_prime_weight_pastenDeriv hPc uc, hfP, one_mul]
    have hadd : pastenDeriv ψ a + pastenDeriv ψ b = pastenDeriv ψ c := by
      rw [hda, hdb, hdc]; linarith
    refine ⟨ψ, hadd, ?_, ?_⟩
    · intro hW0
      unfold pastenWronskian at hW0
      have hac_eq : (a : ℤ) * pastenDeriv ψ c = (c : ℤ) * pastenDeriv ψ a := by
        linear_combination hW0 - (a : ℤ) * hadd + hs_z * pastenDeriv ψ a
      obtain ⟨hdc0, hda0⟩ :=
        coprime_mul_eq_zero_of_abs_lt ha_pos hc_pos hac hac_eq (by rwa [hdc])
      have hdb0 : pastenDeriv ψ b = 0 := by linarith
      rw [hda] at hda0
      rw [hdb] at hdb0
      have hwa_ne : (wa : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hwa_pos.ne'
      have hwb_ne : (wb : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hwb_pos.ne'
      have hua0 : ua = 0 := by
        rcases mul_eq_zero.mp hda0 with h0 | h0
        · exact False.elim (hwa_ne h0)
        · exact h0
      have hub0 : ub = 0 := by
        rcases mul_eq_zero.mp hdb0 with h0 | h0
        · exact False.elim (hwb_ne h0)
        · exact h0
      rcases hne_u with h1 | h2
      · exact h1 hua0
      · exact h2 hub0
    · have hψ_le_B : pastenSupNormOn ψ (a * b * c).primeFactors ≤ (B : ℝ) := by
        unfold pastenSupNormOn
        split_ifs with hne
        · refine sup'_le hne _ fun q _ ↦ ?_
          have hq_abs : |ψ q| ≤ (B : ℤ) :=
            glued_three_prime_abs_le hua_le hub_le huc_le
          have hr : ((|ψ q| : ℤ) : ℝ) ≤ ((B : ℤ) : ℝ) := by exact_mod_cast hq_abs
          simpa only [Int.cast_abs, Int.cast_natCast] using hr
        · exact Nat.cast_nonneg B
      have hw_sum : wa + wb ≤ bigOmega (a * b * c) * c := by
        have h1 : wa + wb ≤ (bigOmega a + bigOmega b) * c := by
          rw [add_mul]; exact Nat.add_le_add hwa_le hwb_le
        have h2 : (bigOmega a + bigOmega b) * c ≤ bigOmega (a * b * c) * c :=
          Nat.mul_le_mul_right c (by rw [hbo_abc]; omega)
        exact h1.trans h2
      exact hψ_le_B.trans (box_bound_le_bigOmega_sqrt hc4 hΩ_pos hw_sum hP_gt hM_sq)

/-- **Unconditional Sharpness of Two-Branch Accessibility (`2 ≤ a ∧ 2 ≤ b` vs `a = 1`):**
On any single-branch Proth-prime triple `(1, 3 * 2^k, P)` with `1 ≤ k` and `P = 1 + 3 * 2^k` prime,
the radical satisfies `naturalRadical (1 * (3 * 2^k) * P) = 6 * P > P`, yet every nondegenerate
additive Pasten deformation `ψ` has `((P - 1 : ℕ) : ℝ) / 6 ≤ pastenSupNormOn ψ S`
(linear in `P`). -/
theorem proth_prime_supNorm_ge_div_six (ψ : ℕ → ℤ) {k P : ℕ}
    (hk : 1 ≤ k) (hP : P.Prime) (heq : 1 + 3 * 2 ^ k = P)
    (hadd : pastenDeriv ψ 1 + pastenDeriv ψ (3 * 2 ^ k) = pastenDeriv ψ P)
    (hW : pastenWronskian ψ 1 (3 * 2 ^ k) ≠ 0) :
    RationalAbc.naturalRadical (1 * (3 * 2 ^ k) * P) = 6 * P ∧
    ((P - 1 : ℕ) : ℝ) / 6 ≤
      pastenSupNormOn ψ (1 * (3 * 2 ^ k) * P).primeFactors := by
  have h2k_ge2 : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hP_ge7 : 7 ≤ P := by omega
  have hprime3 : Nat.Prime 3 := by norm_num
  have hS : (1 * (3 * 2 ^ k) * P).primeFactors = ({3, 2, P} : Finset ℕ) := by
    rw [one_mul,
      Nat.primeFactors_mul (mul_ne_zero (by norm_num) (pow_ne_zero k (by norm_num))) hP.ne_zero,
      Nat.primeFactors_mul (by norm_num) (pow_ne_zero k (by norm_num)),
      Nat.primeFactors_pow 2 (by omega : k ≠ 0),
      hprime3.primeFactors, Nat.prime_two.primeFactors, hP.primeFactors]
    ext x; simp
  have hrad : RationalAbc.naturalRadical (1 * (3 * 2 ^ k) * P) = 6 * P := by
    unfold RationalAbc.naturalRadical
    rw [hS]
    have h3_not : 3 ∉ ({2, P} : Finset ℕ) := by simp; omega
    have h2_not : 2 ∉ ({P} : Finset ℕ) := by simp; omega
    rw [prod_insert h3_not, prod_insert h2_not, prod_singleton]
    ring
  rw [pastenDeriv_one, zero_add, pastenDeriv_prime ψ hP] at hadd
  unfold pastenWronskian at hW
  rw [pastenDeriv_one, mul_zero, sub_zero, Nat.cast_one, one_mul, hadd] at hW
  have hk_split : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  have hd_b : pastenDeriv ψ (3 * 2 ^ k) =
      ((2 ^ (k - 1) : ℕ) : ℤ) * (3 * (k : ℤ) * ψ 2 + 2 * ψ 3) := by
    rw [pastenDeriv_mul ψ (by norm_num) (pow_ne_zero k (by norm_num)),
      pastenDeriv_prime_pow ψ Nat.prime_two k, pastenDeriv_prime ψ hprime3, hk_split]
    push_cast
    ring
  rw [hd_b] at hadd
  have hdvd_nat : 2 ^ (k - 1) ∣ (ψ P).natAbs := by
    have hdvd_z : ((2 ^ (k - 1) : ℕ) : ℤ) ∣ ψ P := ⟨3 * (k : ℤ) * ψ 2 + 2 * ψ 3, hadd.symm⟩
    exact Int.natCast_dvd.mp hdvd_z
  have hge_pow : 2 ^ (k - 1) ≤ (ψ P).natAbs :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hW)) hdvd_nat
  have hP_in_S : P ∈ (1 * (3 * 2 ^ k) * P).primeFactors := by rw [hS]; simp
  have hsup_ge : ((2 ^ (k - 1) : ℕ) : ℝ) ≤
      pastenSupNormOn ψ (1 * (3 * 2 ^ k) * P).primeFactors := by
    have hr : ((2 ^ (k - 1) : ℕ) : ℝ) ≤ (((ψ P).natAbs : ℕ) : ℝ) := by exact_mod_cast hge_pow
    rw [natAbs_cast_real] at hr
    exact hr.trans (abs_le_pastenSupNormOn ψ hP_in_S)
  have hdiv6 : ((P - 1 : ℕ) : ℝ) / 6 = ((2 ^ (k - 1) : ℕ) : ℝ) := by
    have hnat : P - 1 = 6 * 2 ^ (k - 1) := by omega
    rw [hnat]; push_cast; ring
  exact ⟨hrad, hdiv6 ▸ hsup_ge⟩

/-- Infimum supremum-norm cost lower bound `((P - 1 : ℕ) : ℝ) / 6 ≤ minSupDeformCost 1 (3 * 2^k) P`
on every single-branch Proth-prime triple `1 + 3 * 2^k = P` (`1 ≤ k`). -/
theorem proth_prime_minSupDeformCost_ge_div_six {k P : ℕ}
    (hk : 1 ≤ k) (hP : P.Prime) (heq : 1 + 3 * 2 ^ k = P) :
    ((P - 1 : ℕ) : ℝ) / 6 ≤ minSupDeformCost 1 (3 * 2 ^ k) P := by
  have h2k_ge2 : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hP_ge7 : 7 ≤ P := by omega
  have hprime3 : Nat.Prime 3 := by norm_num
  let S := (1 * (3 * 2 ^ k) * P).primeFactors
  let w : ℕ → ℤ := fun p ↦ if p = 3 then 1 else if p = P then ((2 ^ k : ℕ) : ℤ) else 0
  have hw_b : pastenDeriv w (3 * 2 ^ k) = ((2 ^ k : ℕ) : ℤ) := by
    rw [pastenDeriv_mul w (by norm_num) (pow_ne_zero k (by norm_num)),
      pastenDeriv_prime_pow w Nat.prime_two k, pastenDeriv_prime w hprime3]
    have h2P : 2 ≠ P := by omega
    dsimp [w]; simp [h2P]
  have hw_add : pastenDeriv w 1 + pastenDeriv w (3 * 2 ^ k) = pastenDeriv w P := by
    rw [pastenDeriv_one, zero_add, hw_b, pastenDeriv_prime w hP]
    have hP3 : P ≠ 3 := by omega
    dsimp [w]; simp [hP3]
  have hw_W : pastenWronskian w 1 (3 * 2 ^ k) ≠ 0 := by
    unfold pastenWronskian
    rw [pastenDeriv_one, hw_b]
    have hpos : (0 : ℤ) < ((2 ^ k : ℕ) : ℤ) := by exact_mod_cast (show 0 < 2 ^ k by omega)
    push_cast
    linarith
  have hne : {B : ℝ | ∃ ψ : ℕ → ℤ,
      pastenDeriv ψ 1 + pastenDeriv ψ (3 * 2 ^ k) = pastenDeriv ψ P ∧
      pastenWronskian ψ 1 (3 * 2 ^ k) ≠ 0 ∧ pastenSupNormOn ψ S = B}.Nonempty :=
    ⟨pastenSupNormOn w S, w, hw_add, hw_W, rfl⟩
  refine le_csInf hne ?_
  rintro B ⟨ψ, hadd, hW, rfl⟩
  exact (proth_prime_supNorm_ge_div_six ψ hk hP heq hadd hW).2

/-! ## Section 4: Smooth-Regime Lifting & `c^(1/2 + ε)` Bound under `RationalAbcConjecture` -/

lemma prod_primeFactors_pow_factorization {n : ℕ} (hn : n ≠ 0) :
    (∏ p ∈ n.primeFactors, p ^ (n.factorization p)) = n := by
  rw [← Nat.prod_factorization_eq_prod_primeFactors (fun p k ↦ p ^ k)]
  have hne : (n.factorization.prod fun p k ↦ p ^ k) ≠ 0 := by
    rw [Nat.prod_factorization_eq_prod_primeFactors]
    refine prod_ne_zero_iff.mpr fun p hp ↦ ?_
    exact pow_ne_zero _ (Nat.mem_primeFactors.mp hp).1.ne_zero
  refine Nat.eq_of_factorization_eq hne hn fun p ↦ ?_
  have hf := @Nat.factorization_prod_pow_eq_self n.factorization
    (fun q hq ↦ (Nat.mem_primeFactors.mp hq).1)
  exact congrFun (congrArg DFunLike.coe hf) p

lemma two_pow_finset_sum (s : Finset ℕ) (g : ℕ → ℕ) :
    2 ^ (∑ i ∈ s, g i) = ∏ i ∈ s, 2 ^ (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih => rw [sum_insert has, pow_add, prod_insert has, ih]

lemma two_pow_bigOmega_le {n : ℕ} (hn : 0 < n) : 2 ^ bigOmega n ≤ n := by
  unfold bigOmega
  rw [two_pow_finset_sum]
  calc (∏ p ∈ n.primeFactors, 2 ^ (n.factorization p))
      ≤ ∏ p ∈ n.primeFactors, p ^ (n.factorization p) := by
        refine prod_le_prod fun p hp ↦ ?_
        exact Nat.pow_le_pow_left (Nat.mem_primeFactors.mp hp).1.two_le _
    _ = n := prod_primeFactors_pow_factorization hn.ne'

lemma naturalRadical_pos (m : ℕ) : 0 < RationalAbc.naturalRadical m := by
  unfold RationalAbc.naturalRadical
  exact prod_pos fun p hp ↦ (Nat.mem_primeFactors.mp hp).1.pos

lemma naturalRadical_dvd_self (m : ℕ) : RationalAbc.naturalRadical m ∣ m := by
  by_cases hm : m = 0
  · subst hm; exact dvd_zero _
  · conv_rhs => rw [← prod_primeFactors_pow_factorization hm]
    unfold RationalAbc.naturalRadical
    refine prod_dvd_prod_of_dvd _ _ fun p hp ↦ ?_
    have hpos : 1 ≤ m.factorization p :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
    simpa using pow_dvd_pow p hpos

lemma finsupp_sum_apply (s : Finset ℕ) (g : ℕ → ℕ →₀ ℕ) (p : ℕ) :
    (∑ q ∈ s, g q) p = ∑ q ∈ s, g q p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih => rw [sum_insert has, Finsupp.add_apply, sum_insert has, ih]

lemma factorization_naturalRadical {m p : ℕ} :
    (RationalAbc.naturalRadical m).factorization p = if p ∈ m.primeFactors then 1 else 0 := by
  unfold RationalAbc.naturalRadical
  rw [Nat.factorization_prod (fun q hq ↦ (Nat.mem_primeFactors.mp hq).1.ne_zero),
    finsupp_sum_apply]
  by_cases hp : p ∈ m.primeFactors
  · simp only [hp, ↓reduceIte]
    have hp_prime : p.Prime := (Nat.mem_primeFactors.mp hp).1
    rw [sum_eq_single p]
    · exact hp_prime.factorization_self
    · intro q hq hqp
      have hq_prime : q.Prime := (Nat.mem_primeFactors.mp hq).1
      have hnd : ¬ p ∣ q := fun hd ↦ by
        rcases hq_prime.eq_one_or_self_of_dvd p hd with h1 | h2
        · exact hp_prime.ne_one h1
        · exact hqp h2.symm
      exact Nat.factorization_eq_zero_of_not_dvd hnd
    · intro hnot; exact False.elim (hnot hp)
  · simp only [hp, ↓reduceIte]
    refine sum_eq_zero fun q hq ↦ ?_
    by_cases hp_prime : p.Prime
    · have hne : q ≠ p := fun h ↦ hp (h ▸ hq)
      have hq_prime : q.Prime := (Nat.mem_primeFactors.mp hq).1
      have hnd : ¬ p ∣ q := fun hd ↦ by
        rcases hq_prime.eq_one_or_self_of_dvd p hd with h1 | h2
        · exact hp_prime.ne_one h1
        · exact hne h2.symm
      exact Nat.factorization_eq_zero_of_not_dvd hnd
    · exact Nat.factorization_eq_zero_of_not_prime q hp_prime

lemma factorization_div_naturalRadical {m : ℕ} (hm : m ≠ 0) (p : ℕ) :
    (m / RationalAbc.naturalRadical m).factorization p = m.factorization p - 1 := by
  have hdvd := naturalRadical_dvd_self m
  have hrad_ne : RationalAbc.naturalRadical m ≠ 0 := (naturalRadical_pos m).ne'
  have hdiv_ne : m / RationalAbc.naturalRadical m ≠ 0 := by
    intro h0
    have hmul := Nat.div_mul_cancel hdvd
    rw [h0, zero_mul] at hmul
    exact hm hmul.symm
  have hmul : (m / RationalAbc.naturalRadical m) * RationalAbc.naturalRadical m = m :=
    Nat.div_mul_cancel hdvd
  have hfac := congrFun (congrArg DFunLike.coe (Nat.factorization_mul hdiv_ne hrad_ne)) p
  rw [hmul] at hfac
  dsimp at hfac
  rw [factorization_naturalRadical] at hfac
  by_cases hp : p ∈ m.primeFactors
  · simp only [hp, ↓reduceIte] at hfac
    omega
  · simp only [hp, ↓reduceIte] at hfac
    have hf0 : m.factorization p = 0 := by
      by_contra hne
      exact hp (Finsupp.mem_support_iff.mpr hne)
    omega

/-- Greatest common divisor `g_x = gcd_{p ∈ x.primeFactors} (v_p(x) * (x / p))` generating
`{D_ψ(x) | supp ψ ⊆ x.primeFactors}`. -/
def derivGcd (x : ℕ) : ℕ :=
  x.primeFactors.gcd (fun p ↦ x.factorization p * (x / p))

lemma derivGcd_pos {x : ℕ} (hx : 2 ≤ x) : 0 < derivGcd x := by
  obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd (by omega : x ≠ 1)
  have hp_mem : p ∈ x.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd, by omega⟩
  have hdvd : derivGcd x ∣ x.factorization p * (x / p) := Finset.gcd_dvd hp_mem
  have hw_pos : 0 < x.factorization p * (x / p) := by
    have hf_pos : 0 < x.factorization p :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp_mem)
    have hdiv_pos : 0 < x / p := Nat.div_pos (Nat.le_of_dvd (by omega) hp_dvd) hp_prime.pos
    exact Nat.mul_pos hf_pos hdiv_pos
  exact Nat.pos_of_dvd_of_pos hdvd hw_pos

lemma derivGcd_dvd_div_rad_mul_prod_factorization {x : ℕ} (hx : 2 ≤ x) :
    derivGcd x ∣
      (x / RationalAbc.naturalRadical x) * (∏ p ∈ x.primeFactors, x.factorization p) := by
  have hx_ne : x ≠ 0 := by omega
  have hg_ne : derivGcd x ≠ 0 := (derivGcd_pos hx).ne'
  have hq_ne : x / RationalAbc.naturalRadical x ≠ 0 := by
    intro h0
    have hmul := Nat.div_mul_cancel (naturalRadical_dvd_self x)
    rw [h0, zero_mul] at hmul
    exact hx_ne hmul.symm
  have hprod_ne : (∏ p ∈ x.primeFactors, x.factorization p) ≠ 0 :=
    prod_ne_zero_iff.mpr fun p hp ↦ Finsupp.mem_support_iff.mp hp
  rw [← Nat.factorization_le_iff_dvd hg_ne (mul_ne_zero hq_ne hprod_ne)]
  intro q
  by_cases hq_prime : q.Prime
  · have hrhs : ((x / RationalAbc.naturalRadical x) *
        (∏ p ∈ x.primeFactors, x.factorization p)).factorization q =
        (x.factorization q - 1) + ∑ p ∈ x.primeFactors, (x.factorization p).factorization q := by
      have h1 := congrFun (congrArg DFunLike.coe (Nat.factorization_mul hq_ne hprod_ne)) q
      dsimp at h1
      rw [h1, factorization_div_naturalRadical hx_ne q]
      congr 1
      have hne_p : ∀ p ∈ x.primeFactors, x.factorization p ≠ 0 :=
        fun p hp ↦ Finsupp.mem_support_iff.mp hp
      have h2 := congrFun (congrArg DFunLike.coe (Nat.factorization_prod hne_p)) q
      rw [finsupp_sum_apply] at h2
      exact h2
    rw [hrhs]
    by_cases hq_mem : q ∈ x.primeFactors
    · have hdvd : derivGcd x ∣ x.factorization q * (x / q) := Finset.gcd_dvd hq_mem
      have hfq_ne : x.factorization q ≠ 0 := Finsupp.mem_support_iff.mp hq_mem
      have hxq_ne : x / q ≠ 0 :=
        (Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.mem_primeFactors.mp hq_mem).2.1)
          hq_prime.pos).ne'
      have hle := (Nat.factorization_le_iff_dvd hg_ne (mul_ne_zero hfq_ne hxq_ne)).mpr hdvd q
      have hmul_fac := congrFun (congrArg DFunLike.coe (Nat.factorization_mul hfq_ne hxq_ne)) q
      dsimp at hmul_fac
      have hdiv_fac : (x / q).factorization q = x.factorization q - 1 := by
        have hmul_q : (x / q) * q = x :=
          Nat.div_mul_cancel (Nat.mem_primeFactors.mp hq_mem).2.1
        have h3 := congrFun (congrArg DFunLike.coe
          (Nat.factorization_mul hxq_ne hq_prime.ne_zero)) q
        rw [hmul_q] at h3
        dsimp at h3
        rw [hq_prime.factorization_self] at h3
        omega
      have hsingle : (x.factorization q).factorization q ≤
          ∑ p ∈ x.primeFactors, (x.factorization p).factorization q :=
        single_le_sum (f := fun p ↦ (x.factorization p).factorization q)
          (fun _ _ ↦ Nat.zero_le _) hq_mem
      omega
    · obtain ⟨p₀, hp₀_prime, hp₀_dvd⟩ := Nat.exists_prime_and_dvd (by omega : x ≠ 1)
      have hp₀ : p₀ ∈ x.primeFactors := Nat.mem_primeFactors.mpr ⟨hp₀_prime, hp₀_dvd, hx_ne⟩
      have hdvd : derivGcd x ∣ x.factorization p₀ * (x / p₀) := Finset.gcd_dvd hp₀
      have hfp₀_ne : x.factorization p₀ ≠ 0 := Finsupp.mem_support_iff.mp hp₀
      have hxp₀_ne : x / p₀ ≠ 0 :=
        (Nat.div_pos (Nat.le_of_dvd (by omega) hp₀_dvd) hp₀_prime.pos).ne'
      have hle := (Nat.factorization_le_iff_dvd hg_ne (mul_ne_zero hfp₀_ne hxp₀_ne)).mpr hdvd q
      have hmul_fac := congrFun (congrArg DFunLike.coe (Nat.factorization_mul hfp₀_ne hxp₀_ne)) q
      dsimp at hmul_fac
      have hnot_dvd_div : ¬ q ∣ (x / p₀) := by
        intro hqd
        have hqx : q ∣ x := hqd.trans ⟨p₀, (Nat.div_mul_cancel hp₀_dvd).symm⟩
        exact hq_mem (Nat.mem_primeFactors.mpr ⟨hq_prime, hqx, hx_ne⟩)
      rw [Nat.factorization_eq_zero_of_not_dvd hnot_dvd_div] at hmul_fac
      have hsingle : (x.factorization p₀).factorization q ≤
          ∑ p ∈ x.primeFactors, (x.factorization p).factorization q :=
        single_le_sum (f := fun p ↦ (x.factorization p).factorization q)
          (fun _ _ ↦ Nat.zero_le _) hp₀
      omega
  · rw [Nat.factorization_eq_zero_of_not_prime (derivGcd x) hq_prime]
    exact Nat.zero_le _

lemma derivGcd_div_self_le_bigOmega {x : ℕ} (hx : 2 ≤ x) :
    (derivGcd x : ℝ) / (x : ℝ) ≤ (bigOmega x : ℝ) := by
  obtain ⟨p₀, hp₀_prime, hp₀_dvd⟩ := Nat.exists_prime_and_dvd (by omega : x ≠ 1)
  have hp₀ : p₀ ∈ x.primeFactors := Nat.mem_primeFactors.mpr ⟨hp₀_prime, hp₀_dvd, by omega⟩
  have hdvd : derivGcd x ∣ x.factorization p₀ * (x / p₀) := Finset.gcd_dvd hp₀
  have hfp₀_pos : 0 < x.factorization p₀ :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp₀)
  have hxp₀_pos : 0 < x / p₀ := Nat.div_pos (Nat.le_of_dvd (by omega) hp₀_dvd) hp₀_prime.pos
  have hbo : derivGcd x ≤ bigOmega x * x := by
    calc derivGcd x ≤ x.factorization p₀ * (x / p₀) :=
          Nat.le_of_dvd (Nat.mul_pos hfp₀_pos hxp₀_pos) hdvd
      _ ≤ x.factorization p₀ * x := Nat.mul_le_mul_left _ (Nat.div_le_self x p₀)
      _ ≤ bigOmega x * x := by
          refine Nat.mul_le_mul_right x ?_
          unfold bigOmega
          exact single_le_sum (f := fun p ↦ x.factorization p) (fun _ _ ↦ Nat.zero_le _) hp₀
  have hx_pos : (0 : ℝ) < (x : ℝ) := by positivity
  rw [div_le_iff₀ hx_pos]
  exact_mod_cast hbo

lemma finset_gcd_eq_linear_comb (S : Finset ℕ) (w : ℕ → ℕ) :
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
    have hrest : (∑ p ∈ s, (w p : ℤ) * (if p = q then (w q).gcdA g_s else (w q).gcdB g_s * β₀ p)) =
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

lemma exists_small_pastenDeriv_eq {x : ℕ} (hx : 2 ≤ x) (u : ℤ) :
    ∃ ψ : ℕ → ℤ,
      (∀ p ∉ x.primeFactors, ψ p = 0) ∧
      pastenDeriv ψ x = (derivGcd x : ℤ) * u ∧
      pastenLogNormOn ψ x.primeFactors ≤
        |((derivGcd x : ℝ) * (u : ℝ))| / (x : ℝ) + (bigOmega x : ℝ) := by
  let S := x.primeFactors
  let w : ℕ → ℕ := fun p ↦ x.factorization p * (x / p)
  obtain ⟨p₀, hp₀_prime, hp₀_dvd⟩ := Nat.exists_prime_and_dvd (by omega : x ≠ 1)
  have hp₀ : p₀ ∈ S := Nat.mem_primeFactors.mpr ⟨hp₀_prime, hp₀_dvd, by omega⟩
  have hS_ne : S.Nonempty := ⟨p₀, hp₀⟩
  let e₀ : ℕ := x.factorization p₀
  have he₀_pos : 0 < e₀ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp₀)
  obtain ⟨β₀, hβ₀⟩ := finset_gcd_eq_linear_comb S w
  let β : ℕ → ℤ := fun p ↦ u * β₀ p
  have hβ_sum : (∑ p ∈ S, (w p : ℤ) * β p) = (derivGcd x : ℤ) * u := by
    calc (∑ p ∈ S, (w p : ℤ) * β p)
        = (∑ p ∈ S, (w p : ℤ) * β₀ p) * u := by
          rw [sum_mul]; refine sum_congr rfl fun p _ ↦ by dsimp [β]; ring
      _ = (derivGcd x : ℤ) * u := by unfold derivGcd; rw [hβ₀]
  let r_p : ℕ → ℤ := fun p ↦ β p % ((e₀ * p : ℕ) : ℤ)
  let q_p : ℕ → ℤ := fun p ↦ β p / ((e₀ * p : ℕ) : ℤ)
  let ψ_star : ℤ := β p₀ + ∑ p ∈ S.erase p₀, ((x.factorization p * p₀ : ℕ) : ℤ) * q_p p
  let ψ : ℕ → ℤ := fun p ↦
    if p ∈ S then (if p = p₀ then ψ_star else r_p p) else 0
  have hcross : ∀ p ∈ S, (w p : ℤ) * ((e₀ * p : ℕ) : ℤ) =
      (w p₀ : ℤ) * ((x.factorization p * p₀ : ℕ) : ℤ) := by
    intro p hp
    have hp_dvd : p ∣ x := (Nat.mem_primeFactors.mp hp).2.1
    have hmul_p : (x / p) * p = x := Nat.div_mul_cancel hp_dvd
    have hmul_p₀ : (x / p₀) * p₀ = x := Nat.div_mul_cancel hp₀_dvd
    have hnat : w p * (e₀ * p) = w p₀ * (x.factorization p * p₀) := by
      calc w p * (e₀ * p) = x.factorization p * e₀ * ((x / p) * p) := by dsimp [w]; ring
        _ = x.factorization p * e₀ * x := by rw [hmul_p]
        _ = x.factorization p * e₀ * ((x / p₀) * p₀) := by rw [hmul_p₀]
        _ = w p₀ * (x.factorization p * p₀) := by dsimp [w, e₀]; ring
    exact_mod_cast hnat
  have hderiv_eq : pastenDeriv ψ x = (derivGcd x : ℤ) * u := by
    unfold pastenDeriv
    change (∑ p ∈ S, (x.factorization p : ℤ) * ((x / p : ℕ) : ℤ) * ψ p) = _
    have hcast_w : (∑ p ∈ S, (x.factorization p : ℤ) * ((x / p : ℕ) : ℤ) * ψ p) =
        ∑ p ∈ S, (w p : ℤ) * ψ p := by
      refine sum_congr rfl fun p _ ↦ ?_
      have hw : (w p : ℤ) = (x.factorization p : ℤ) * ((x / p : ℕ) : ℤ) := Nat.cast_mul _ _
      rw [hw]
    rw [hcast_w, ← insert_erase hp₀, sum_insert (notMem_erase p₀ S)]
    have hψ_p₀ : ψ p₀ = ψ_star := by dsimp only [ψ]; simp only [hp₀, ↓reduceIte]
    have hψ_er : (∑ p ∈ S.erase p₀, (w p : ℤ) * ψ p) = ∑ p ∈ S.erase p₀, (w p : ℤ) * r_p p := by
      refine sum_congr rfl fun p hp ↦ ?_
      obtain ⟨hne, hmem⟩ := mem_erase.mp hp
      dsimp only [ψ]; simp only [hmem, hne, ↓reduceIte]
    rw [hψ_p₀, hψ_er]
    dsimp only [ψ_star]
    rw [mul_add, mul_sum, add_assoc, ← sum_add_distrib]
    have hterm_eq : (∑ p ∈ S.erase p₀,
        ((w p₀ : ℤ) * (((x.factorization p * p₀ : ℕ) : ℤ) * q_p p) + (w p : ℤ) * r_p p)) =
        ∑ p ∈ S.erase p₀, (w p : ℤ) * β p := by
      refine sum_congr rfl fun p hp ↦ ?_
      have hmem : p ∈ S := mem_of_mem_erase hp
      have hc := hcross p hmem
      have hdiv_mod : ((e₀ * p : ℕ) : ℤ) * q_p p + r_p p = β p :=
        Int.mul_ediv_add_emod (β p) ((e₀ * p : ℕ) : ℤ)
      calc (w p₀ : ℤ) * (((x.factorization p * p₀ : ℕ) : ℤ) * q_p p) + (w p : ℤ) * r_p p
          = ((w p₀ : ℤ) * ((x.factorization p * p₀ : ℕ) : ℤ)) * q_p p + (w p : ℤ) * r_p p := by
              ring
        _ = ((w p : ℤ) * ((e₀ * p : ℕ) : ℤ)) * q_p p + (w p : ℤ) * r_p p := by rw [← hc]
        _ = (w p : ℤ) * (((e₀ * p : ℕ) : ℤ) * q_p p + r_p p) := by ring
        _ = (w p : ℤ) * β p := by rw [hdiv_mod]
    rw [hterm_eq, ← sum_insert (f := fun p ↦ (w p : ℤ) * β p) (notMem_erase p₀ S),
      insert_erase hp₀, hβ_sum]
  refine ⟨ψ, fun p hp ↦ by have hpS : p ∉ S := hp; dsimp only [ψ]; simp only [hpS, ↓reduceIte],
    hderiv_eq, ?_⟩
  unfold pastenLogNormOn
  change (if h : S.Nonempty then S.sup' h _ else 0) ≤ _
  simp only [hS_ne, ↓reduceDIte]
  refine sup'_le hS_ne _ fun p hp ↦ ?_
  have hp_prime : p.Prime := (Nat.mem_primeFactors.mp hp).1
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
  have hx_pos : (0 : ℝ) < (x : ℝ) := by positivity
  by_cases hpp₀ : p = p₀
  · subst hpp₀
    have hψ_p₀ : ψ p = ψ_star := by dsimp only [ψ]; simp only [hp, ↓reduceIte]
    rw [hψ_p₀]
    have hisol : (w p : ℤ) * ψ_star =
        (derivGcd x : ℤ) * u - ∑ q ∈ S.erase p, (w q : ℤ) * r_p q := by
      have h1 := hderiv_eq
      unfold pastenDeriv at h1
      change (∑ q ∈ S, (x.factorization q : ℤ) * ((x / q : ℕ) : ℤ) * ψ q) = _ at h1
      have h2 : (∑ q ∈ S, (x.factorization q : ℤ) * ((x / q : ℕ) : ℤ) * ψ q) =
          (w p : ℤ) * ψ_star + ∑ q ∈ S.erase p, (w q : ℤ) * r_p q := by
        conv_lhs => rw [← insert_erase hp, sum_insert (notMem_erase p S)]
        congr 1
        · dsimp only [ψ, w]; simp only [hp, ↓reduceIte]; rw [Nat.cast_mul]
        · refine sum_congr rfl fun q hq ↦ ?_
          obtain ⟨hne, hmem⟩ := mem_erase.mp hq
          dsimp only [ψ, w]; simp only [hmem, hne, ↓reduceIte]; rw [Nat.cast_mul]
      linarith
    have hwp_p : ((w p * p : ℕ) : ℝ) = (e₀ : ℝ) * (x : ℝ) := by
      have hnat : w p * p = e₀ * x := by
        dsimp [w, e₀]
        rw [mul_assoc, Nat.div_mul_cancel hp₀_dvd]
      exact_mod_cast hnat
    have he₀x_pos : (0 : ℝ) < (e₀ : ℝ) * (x : ℝ) := by positivity
    have habs_mul : (w p : ℝ) * |(ψ_star : ℝ)| ≤
        |((derivGcd x : ℝ) * (u : ℝ))| + ∑ q ∈ S.erase p, (w q : ℝ) * |(r_p q : ℝ)| := by
      have hcast_isol : (w p : ℝ) * (ψ_star : ℝ) =
          (derivGcd x : ℝ) * (u : ℝ) - ∑ q ∈ S.erase p, (w q : ℝ) * (r_p q : ℝ) := by
        exact_mod_cast hisol
      have hwp_nn : (0 : ℝ) ≤ (w p : ℝ) := Nat.cast_nonneg (w p)
      calc (w p : ℝ) * |(ψ_star : ℝ)| = |(w p : ℝ) * (ψ_star : ℝ)| := by
            rw [abs_mul, abs_of_nonneg hwp_nn]
        _ = |(derivGcd x : ℝ) * (u : ℝ) - ∑ q ∈ S.erase p, (w q : ℝ) * (r_p q : ℝ)| := by
            rw [hcast_isol]
        _ ≤ |((derivGcd x : ℝ) * (u : ℝ))| + |∑ q ∈ S.erase p, (w q : ℝ) * (r_p q : ℝ)| :=
            abs_sub _ _
        _ ≤ |((derivGcd x : ℝ) * (u : ℝ))| + ∑ q ∈ S.erase p, |(w q : ℝ) * (r_p q : ℝ)| := by
            have hsum_abs := abs_sum_le_sum_abs (fun q ↦ (w q : ℝ) * (r_p q : ℝ)) (S.erase p)
            linarith
        _ = |((derivGcd x : ℝ) * (u : ℝ))| + ∑ q ∈ S.erase p, (w q : ℝ) * |(r_p q : ℝ)| := by
            congr 1; refine sum_congr rfl fun q _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (w q))]
    have hsum_rem : (∑ q ∈ S.erase p, (w q : ℝ) * |(r_p q : ℝ)|) ≤
        ((e₀ : ℝ) * (x : ℝ)) * (bigOmega x : ℝ) := by
      have h1 : (∑ q ∈ S.erase p, (w q : ℝ) * |(r_p q : ℝ)|) ≤
          ∑ q ∈ S.erase p, ((e₀ : ℝ) * (x : ℝ)) * (x.factorization q : ℝ) := by
        refine sum_le_sum fun q hq ↦ ?_
        have hmem_q : q ∈ S := mem_of_mem_erase hq
        obtain ⟨hq_prime, hq_dvd, _⟩ := Nat.mem_primeFactors.mp hmem_q
        have hmod_pos : (0 : ℤ) < ((e₀ * q : ℕ) : ℤ) :=
          by exact_mod_cast Nat.mul_pos he₀_pos hq_prime.pos
        have hr_nn : 0 ≤ r_p q := Int.emod_nonneg (β q) hmod_pos.ne'
        have hr_lt : r_p q < ((e₀ * q : ℕ) : ℤ) := Int.emod_lt_of_pos (β q) hmod_pos
        have hr_real : |(r_p q : ℝ)| ≤ (e₀ : ℝ) * (q : ℝ) := by
          have hr_abs : |r_p q| ≤ ((e₀ * q : ℕ) : ℤ) := by
            rw [abs_of_nonneg hr_nn]; exact hr_lt.le
          have hcast : |(r_p q : ℝ)| ≤ ((e₀ * q : ℕ) : ℝ) := by exact_mod_cast hr_abs
          push_cast at hcast
          exact hcast
        have hwq_q : (w q : ℝ) * (q : ℝ) = (x.factorization q : ℝ) * (x : ℝ) := by
          have hnat : w q * q = x.factorization q * x := by
            dsimp [w]; rw [mul_assoc, Nat.div_mul_cancel hq_dvd]
          exact_mod_cast hnat
        calc (w q : ℝ) * |(r_p q : ℝ)|
            ≤ (w q : ℝ) * ((e₀ : ℝ) * (q : ℝ)) :=
              mul_le_mul_of_nonneg_left hr_real (Nat.cast_nonneg (w q))
          _ = (e₀ : ℝ) * ((w q : ℝ) * (q : ℝ)) := by ring
          _ = ((e₀ : ℝ) * (x : ℝ)) * (x.factorization q : ℝ) := by rw [hwq_q]; ring
      refine h1.trans ?_
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ he₀x_pos.le
      have hsub_bo : (∑ q ∈ S.erase p, (x.factorization q : ℝ)) ≤
          ∑ q ∈ S, (x.factorization q : ℝ) :=
        sum_le_sum_of_subset_of_nonneg (erase_subset p S)
          (fun q _ _ ↦ Nat.cast_nonneg (x.factorization q))
      have hbo : (∑ q ∈ S, (x.factorization q : ℝ)) = (bigOmega x : ℝ) := by
        unfold bigOmega; push_cast; rfl
      linarith
    have he₀_ge1 : (1 : ℝ) ≤ (e₀ : ℝ) := by exact_mod_cast he₀_pos
    have hgu_le : |((derivGcd x : ℝ) * (u : ℝ))| ≤
        (e₀ : ℝ) * |((derivGcd x : ℝ) * (u : ℝ))| := by
      have hnn := abs_nonneg ((derivGcd x : ℝ) * (u : ℝ))
      nlinarith
    have hwp_pos : (0 : ℝ) < (w p : ℝ) := by
      have hxp_pos : 0 < x / p := Nat.div_pos (Nat.le_of_dvd (by omega) hp₀_dvd) hp_prime.pos
      exact_mod_cast Nat.mul_pos he₀_pos hxp_pos
    rw [div_le_iff₀ hp_pos]
    apply le_of_mul_le_mul_left _ hwp_pos
    have hlhs : (w p : ℝ) * |(ψ_star : ℝ)| ≤
        ((e₀ : ℝ) * (x : ℝ)) *
          (|((derivGcd x : ℝ) * (u : ℝ))| / (x : ℝ) + (bigOmega x : ℝ)) := by
      have hdiv_cancel : ((e₀ : ℝ) * (x : ℝ)) * (|((derivGcd x : ℝ) * (u : ℝ))| / (x : ℝ)) =
          (e₀ : ℝ) * |((derivGcd x : ℝ) * (u : ℝ))| := by
        field_simp [hx_pos.ne']
      linarith
    have hrhs_eq : (w p : ℝ) *
        ((|((derivGcd x : ℝ) * (u : ℝ))| / (x : ℝ) + (bigOmega x : ℝ)) * (p : ℝ)) =
        ((e₀ : ℝ) * (x : ℝ)) *
          (|((derivGcd x : ℝ) * (u : ℝ))| / (x : ℝ) + (bigOmega x : ℝ)) := by
      have hcast_wp : (w p : ℝ) * (p : ℝ) = (e₀ : ℝ) * (x : ℝ) := by
        push_cast at hwp_p; exact hwp_p
      calc (w p : ℝ) *
            ((|((derivGcd x : ℝ) * (u : ℝ))| / (x : ℝ) + (bigOmega x : ℝ)) * (p : ℝ))
          = ((w p : ℝ) * (p : ℝ)) *
              (|((derivGcd x : ℝ) * (u : ℝ))| / (x : ℝ) + (bigOmega x : ℝ)) := by ring
        _ = ((e₀ : ℝ) * (x : ℝ)) *
              (|((derivGcd x : ℝ) * (u : ℝ))| / (x : ℝ) + (bigOmega x : ℝ)) := by rw [hcast_wp]
    linarith
  · have hψ_p : ψ p = r_p p := by dsimp only [ψ]; simp only [hp, hpp₀, ↓reduceIte]
    rw [hψ_p]
    have hmod_pos : (0 : ℤ) < ((e₀ * p : ℕ) : ℤ) :=
      by exact_mod_cast Nat.mul_pos he₀_pos hp_prime.pos
    have hr_nn : 0 ≤ r_p p := Int.emod_nonneg (β p) hmod_pos.ne'
    have hr_lt : r_p p < ((e₀ * p : ℕ) : ℤ) := Int.emod_lt_of_pos (β p) hmod_pos
    have hr_le_p : |(r_p p : ℝ)| / (p : ℝ) ≤ (e₀ : ℝ) := by
      rw [div_le_iff₀ hp_pos]
      have hr_abs : |r_p p| ≤ ((e₀ * p : ℕ) : ℤ) := by
        rw [abs_of_nonneg hr_nn]; exact hr_lt.le
      have hcast : |(r_p p : ℝ)| ≤ ((e₀ * p : ℕ) : ℝ) := by exact_mod_cast hr_abs
      push_cast at hcast
      exact hcast
    have he₀_le_bo : (e₀ : ℝ) ≤ (bigOmega x : ℝ) := by
      have hnat : e₀ ≤ bigOmega x := by
        unfold bigOmega
        exact single_le_sum (f := fun q ↦ x.factorization q) (fun _ _ ↦ Nat.zero_le _) hp₀
      exact_mod_cast hnat
    have hnn_div : 0 ≤ |((derivGcd x : ℝ) * (u : ℝ))| / (x : ℝ) :=
      div_nonneg (abs_nonneg _) hx_pos.le
    linarith

lemma wronskian_collinear_box_card_le {a b g_a g_b X Y : ℕ}
    (ha : 0 < a) (_hb : 0 < b) (hab : a.Coprime b)
    (hga : 0 < g_a) (hgb : 0 < g_b) (x₀ : Fin (X + 1)) (y₀ : Fin (Y + 1)) :
    ((univ : Finset (Fin (X + 1) × Fin (Y + 1))).filter (fun p ↦
      (a : ℤ) * (g_b : ℤ) * ((p.2 : ℤ) - (y₀ : ℤ)) =
        (b : ℤ) * (g_a : ℤ) * ((p.1 : ℤ) - (x₀ : ℤ)))).card ≤ (g_a * X) / a + 1 := by
  let Bad := (univ : Finset (Fin (X + 1) × Fin (Y + 1))).filter (fun p ↦
    (a : ℤ) * (g_b : ℤ) * ((p.2 : ℤ) - (y₀ : ℤ)) =
      (b : ℤ) * (g_a : ℤ) * ((p.1 : ℤ) - (x₀ : ℤ)))
  by_cases hBad : Bad.Nonempty
  · let XSet : Finset ℕ := Bad.image (fun p ↦ (p.1 : ℕ))
    have hXSet_ne : XSet.Nonempty := hBad.image _
    let xmin : ℕ := XSet.min' hXSet_ne
    obtain ⟨p_min, hp_min, hxmin_eq⟩ := mem_image.mp (min'_mem XSet hXSet_ne)
    let d : ℕ := Nat.gcd (a * g_b) (b * g_a)
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left _ (Nat.mul_pos ha hgb)
    let StepX : ℕ := (a * g_b) / d
    have hStepX_pos : 0 < StepX :=
      Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos ha hgb) (Nat.gcd_dvd_left _ _)) hd_pos
    have ha_dvd_step : a ∣ StepX * g_a := by
      have hd_mul : StepX * d = a * g_b := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
      obtain ⟨k, hk⟩ := Nat.gcd_dvd_right (a * g_b) (b * g_a)
      have hdiv_ab : a ∣ b * (StepX * g_a) := by
        refine ⟨g_b * k, ?_⟩
        calc b * (StepX * g_a) = StepX * (b * g_a) := by ring
          _ = StepX * (d * k) := by rw [hk]
          _ = (StepX * d) * k := by ring
          _ = (a * g_b) * k := by rw [hd_mul]
          _ = a * (g_b * k) := by ring
      exact hab.dvd_of_dvd_mul_left hdiv_ab
    have hstep_dvd_diff : ∀ p ∈ Bad, StepX ∣ ((p.1 : ℕ) - xmin) := by
      intro p hp
      have hle_min : xmin ≤ (p.1 : ℕ) := min'_le XSet _ (mem_image_of_mem _ hp)
      have heq1 := (mem_filter.mp hp).2
      have heq0 := (mem_filter.mp hp_min).2
      have hdiff_eq : (a : ℤ) * (g_b : ℤ) * ((p.2 : ℤ) - (p_min.2 : ℤ)) =
          (b : ℤ) * (g_a : ℤ) * ((p.1 : ℤ) - (p_min.1 : ℤ)) := by
        linarith
      let StepY : ℕ := (b * g_a) / d
      have hcop_steps : Nat.Coprime StepX StepY :=
        Nat.coprime_div_gcd_div_gcd hd_pos
      have hd_x : StepX * d = a * g_b := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
      have hd_y : StepY * d = b * g_a := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
      have hcancel_d : (StepX : ℤ) * ((p.2 : ℤ) - (p_min.2 : ℤ)) =
          (StepY : ℤ) * (((p.1 : ℕ) - xmin : ℕ) : ℤ) := by
        have hd_int_ne : (d : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
        apply mul_right_cancel₀ hd_int_ne
        have hxmin_def : xmin = (p_min.1 : ℕ) := hxmin_eq.symm
        have hle_min' : (p_min.1 : ℕ) ≤ (p.1 : ℕ) := hxmin_def ▸ hle_min
        have hsub_cast : (((p.1 : ℕ) - xmin : ℕ) : ℤ) = (p.1 : ℤ) - (p_min.1 : ℤ) := by
          rw [hxmin_def, Nat.cast_sub hle_min']
        rw [hsub_cast]
        have hx_cast : (StepX : ℤ) * (d : ℤ) = (a : ℤ) * (g_b : ℤ) := by exact_mod_cast hd_x
        have hy_cast : (StepY : ℤ) * (d : ℤ) = (b : ℤ) * (g_a : ℤ) := by exact_mod_cast hd_y
        calc (StepX : ℤ) * ((p.2 : ℤ) - (p_min.2 : ℤ)) * (d : ℤ)
            = ((StepX : ℤ) * (d : ℤ)) * ((p.2 : ℤ) - (p_min.2 : ℤ)) := by ring
          _ = (a : ℤ) * (g_b : ℤ) * ((p.2 : ℤ) - (p_min.2 : ℤ)) := by rw [hx_cast]
          _ = (b : ℤ) * (g_a : ℤ) * ((p.1 : ℤ) - (p_min.1 : ℤ)) := hdiff_eq
          _ = ((StepY : ℤ) * (d : ℤ)) * ((p.1 : ℤ) - (p_min.1 : ℤ)) := by rw [hy_cast]
          _ = (StepY : ℤ) * (((p.1 : ℤ) - (p_min.1 : ℤ))) * (d : ℤ) := by ring
      have hdvd_int : (StepX : ℤ) ∣ (StepY : ℤ) * (((p.1 : ℕ) - xmin : ℕ) : ℤ) :=
        ⟨(p.2 : ℤ) - (p_min.2 : ℤ), hcancel_d.symm⟩
      have hdvd_nat : StepX ∣ StepY * ((p.1 : ℕ) - xmin) := by
        rw [← Int.natCast_dvd_natCast, Nat.cast_mul]
        exact hdvd_int
      exact hcop_steps.dvd_of_dvd_mul_left hdvd_nat
    let idxFun : Fin (X + 1) × Fin (Y + 1) → ℕ := fun p ↦ ((p.1 : ℕ) - xmin) / StepX
    have hmaps : Set.MapsTo idxFun Bad (range ((g_a * X) / a + 1)) := by
      intro p hp
      simp only [mem_coe, mem_range, idxFun]
      have hdvd := hstep_dvd_diff p hp
      have hmul_k : (((p.1 : ℕ) - xmin) / StepX) * StepX = (p.1 : ℕ) - xmin :=
        Nat.div_mul_cancel hdvd
      have hp_le_X : (p.1 : ℕ) - xmin ≤ X := by
        have := p.1.isLt; omega
      have hka : (((p.1 : ℕ) - xmin) / StepX) * a ≤ g_a * X := by
        have hm_pos_or : a ≤ StepX * g_a :=
          Nat.le_of_dvd (Nat.mul_pos hStepX_pos hga) ha_dvd_step
        calc (((p.1 : ℕ) - xmin) / StepX) * a
            ≤ (((p.1 : ℕ) - xmin) / StepX) * (StepX * g_a) :=
              Nat.mul_le_mul_left _ hm_pos_or
          _ = ((((p.1 : ℕ) - xmin) / StepX) * StepX) * g_a := by ring
          _ = ((p.1 : ℕ) - xmin) * g_a := by rw [hmul_k]
          _ ≤ X * g_a := Nat.mul_le_mul_right g_a hp_le_X
          _ = g_a * X := mul_comm _ _
      have hle_div : ((p.1 : ℕ) - xmin) / StepX ≤ (g_a * X) / a :=
        (Nat.le_div_iff_mul_le ha).mpr hka
      omega
    have hinj : Set.InjOn idxFun Bad := by
      intro p₁ hp₁ p₂ hp₂ hidx
      have hmin₁ : xmin ≤ (p₁.1 : ℕ) := min'_le XSet _ (mem_image_of_mem _ hp₁)
      have hmin₂ : xmin ≤ (p₂.1 : ℕ) := min'_le XSet _ (mem_image_of_mem _ hp₂)
      have hd₁ := Nat.div_mul_cancel (hstep_dvd_diff p₁ hp₁)
      have hd₂ := Nat.div_mul_cancel (hstep_dvd_diff p₂ hp₂)
      have hsub_eq : (p₁.1 : ℕ) - xmin = (p₂.1 : ℕ) - xmin := by
        dsimp [idxFun] at hidx
        rw [← hd₁, ← hd₂, hidx]
      have hx_eq : p₁.1 = p₂.1 := Fin.ext (by omega)
      have heq₁ := (mem_filter.mp hp₁).2
      have heq₂ := (mem_filter.mp hp₂).2
      rw [hx_eq] at heq₁
      have hy_diff : (a : ℤ) * (g_b : ℤ) * ((p₁.2 : ℤ) - (p₂.2 : ℤ)) = 0 := by linarith
      have hagb_ne : (a : ℤ) * (g_b : ℤ) ≠ 0 := by positivity
      have hy_int : (p₁.2 : ℤ) = (p₂.2 : ℤ) := by
        rcases mul_eq_zero.mp hy_diff with h0 | h0
        · exact False.elim (hagb_ne h0)
        · linarith
      have hy_eq : p₁.2 = p₂.2 := Fin.ext (by exact_mod_cast hy_int)
      exact Prod.ext hx_eq hy_eq
    calc Bad.card ≤ (range ((g_a * X) / a + 1)).card := card_le_card_of_injOn idxFun hmaps hinj
      _ = (g_a * X) / a + 1 := card_range _
  · rw [not_nonempty_iff_eq_empty] at hBad
    change Bad.card ≤ _
    rw [hBad, card_empty]
    exact Nat.zero_le _

lemma exists_nondegenerate_box_pair {a b g_a g_b g_c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hga : 0 < g_a) (hgb : 0 < g_b) (hgc : 0 < g_c) :
    ∃ u_a u_b : ℤ,
      |u_a| ≤ ((a / g_a + 1 : ℕ) : ℤ) ∧
      |u_b| ≤ (((2 * g_a * g_c) / a + 1 : ℕ) : ℤ) ∧
      (g_c : ℤ) ∣ ((g_a : ℤ) * u_a + (g_b : ℤ) * u_b) ∧
      (a : ℤ) * ((g_b : ℤ) * u_b) - (b : ℤ) * ((g_a : ℤ) * u_a) ≠ 0 := by
  let X : ℕ := a / g_a + 1
  let Y : ℕ := (2 * g_a * g_c) / a + 1
  have hX_pos : 0 < X := Nat.succ_pos (a / g_a)
  have ha_le_gaX : a ≤ g_a * X := by
    have hlt : a < g_a * (a / g_a + 1) := by
      have h1 := Nat.div_add_mod a g_a
      have h2 := Nat.mod_lt a hga
      nlinarith
    exact hlt.le
  have h2_lt_aY : 2 * g_a * g_c < a * (Y + 1) := by
    have h1 := Nat.div_add_mod (2 * g_a * g_c) a
    have h2 := Nat.mod_lt (2 * g_a * g_c) ha
    dsimp [Y]
    nlinarith
  have hpigeon : g_c * ((g_a * X) / a + 1) < (X + 1) * (Y + 1) := by
    apply Nat.lt_of_mul_lt_mul_left (a := a)
    have hdiv_le : ((g_a * X) / a) * a ≤ g_a * X := Nat.div_mul_le_self _ _
    have hlhs : a * (g_c * ((g_a * X) / a + 1)) ≤ (2 * g_a * g_c) * X := by
      have h1 : a * (g_c * ((g_a * X) / a + 1)) = g_c * (((g_a * X) / a) * a) + a * g_c := by ring
      have h2 : g_c * (((g_a * X) / a) * a) ≤ g_c * (g_a * X) :=
        Nat.mul_le_mul_left g_c hdiv_le
      have h3 : a * g_c ≤ (g_a * X) * g_c := Nat.mul_le_mul_right g_c ha_le_gaX
      nlinarith
    have hrhs : (2 * g_a * g_c) * X < a * ((X + 1) * (Y + 1)) := by
      have hstrict : (2 * g_a * g_c) * X < (a * (Y + 1)) * X :=
        Nat.mul_lt_mul_of_pos_right h2_lt_aY hX_pos
      nlinarith
    exact lt_of_le_of_lt hlhs hrhs
  have : NeZero g_c := ⟨hgc.ne'⟩
  let U : Finset (Fin (X + 1) × Fin (Y + 1)) := univ
  let Φ : Fin (X + 1) × Fin (Y + 1) → ZMod g_c :=
    fun p ↦ ((g_a * (p.1 : ℕ) + g_b * (p.2 : ℕ) : ℕ) : ZMod g_c)
  have hsum_fibers :
      (∑ r ∈ (univ : Finset (ZMod g_c)), (U.filter (fun p ↦ Φ p = r)).card) =
        (X + 1) * (Y + 1) := by
    have hcard := Finset.card_eq_sum_card_image Φ U
    have hsub : (∑ r ∈ U.image Φ, (U.filter (fun p ↦ Φ p = r)).card) =
        ∑ r ∈ (univ : Finset (ZMod g_c)), (U.filter (fun p ↦ Φ p = r)).card := by
      refine sum_subset (subset_univ _) fun r _ hr_not ↦ ?_
      rw [card_eq_zero, filter_eq_empty_iff]
      intro p hp hpr
      exact hr_not (hpr ▸ mem_image_of_mem Φ hp)
    rw [← hsub, ← hcard]
    simp [U]
  have hsum_const :
      (∑ _r ∈ (univ : Finset (ZMod g_c)), ((g_a * X) / a + 1)) = g_c * ((g_a * X) / a + 1) := by
    simp [ZMod.card]
  have hsum_lt :
      (∑ _r ∈ (univ : Finset (ZMod g_c)), ((g_a * X) / a + 1)) <
        ∑ r ∈ (univ : Finset (ZMod g_c)), (U.filter (fun p ↦ Φ p = r)).card := by
    rw [hsum_const, hsum_fibers]
    exact hpigeon
  obtain ⟨r₀, _, hr₀⟩ := Finset.exists_lt_of_sum_lt hsum_lt
  let F := U.filter (fun p ↦ Φ p = r₀)
  have hF_card : (g_a * X) / a + 1 < F.card := hr₀
  have hF_ne : F.Nonempty := card_pos.mp (Nat.zero_lt_of_lt hF_card)
  obtain ⟨p₀, hp₀⟩ := hF_ne
  let Bad := U.filter (fun p ↦
    (a : ℤ) * (g_b : ℤ) * ((p.2 : ℤ) - (p₀.2 : ℤ)) =
      (b : ℤ) * (g_a : ℤ) * ((p.1 : ℤ) - (p₀.1 : ℤ)))
  have hBad_le : Bad.card ≤ (g_a * X) / a + 1 :=
    wronskian_collinear_box_card_le ha hb hab hga hgb p₀.1 p₀.2
  have hnot_sub : ¬ F ⊆ Bad := fun hsub ↦ by
    have hle := card_le_card hsub
    omega
  obtain ⟨p₁, hp₁_F, hp₁_not_Bad⟩ := not_subset.mp hnot_sub
  let u_a : ℤ := ((p₁.1 : ℕ) : ℤ) - ((p₀.1 : ℕ) : ℤ)
  let u_b : ℤ := ((p₁.2 : ℕ) : ℤ) - ((p₀.2 : ℕ) : ℤ)
  refine ⟨u_a, u_b, ?_, ?_, ?_, ?_⟩
  · change |((p₁.1 : ℕ) : ℤ) - ((p₀.1 : ℕ) : ℤ)| ≤ (X : ℤ)
    have h1 : (p₁.1 : ℕ) < X + 1 := p₁.1.isLt
    have h0 : (p₀.1 : ℕ) < X + 1 := p₀.1.isLt
    rw [abs_le]; constructor <;> omega
  · change |((p₁.2 : ℕ) : ℤ) - ((p₀.2 : ℕ) : ℤ)| ≤ (Y : ℤ)
    have h1 : (p₁.2 : ℕ) < Y + 1 := p₁.2.isLt
    have h0 : (p₀.2 : ℕ) < Y + 1 := p₀.2.isLt
    rw [abs_le]; constructor <;> omega
  · have hΦ₁ : Φ p₁ = r₀ := (mem_filter.mp hp₁_F).2
    have hΦ₀ : Φ p₀ = r₀ := (mem_filter.mp hp₀).2
    have heq_zmod : Φ p₁ = Φ p₀ := hΦ₁.trans hΦ₀.symm
    have hcast_eq : (((g_a : ℤ) * u_a + (g_b : ℤ) * u_b : ℤ) : ZMod g_c) = 0 := by
      dsimp [u_a, u_b, Φ] at heq_zmod ⊢
      push_cast at heq_zmod ⊢
      have hsub0 : ((g_a : ZMod g_c) * (p₁.1 : ZMod g_c) + (g_b : ZMod g_c) * (p₁.2 : ZMod g_c)) -
          ((g_a : ZMod g_c) * (p₀.1 : ZMod g_c) + (g_b : ZMod g_c) * (p₀.2 : ZMod g_c)) = 0 :=
        sub_eq_zero.mpr heq_zmod
      linear_combination hsub0
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ g_c).mp hcast_eq
  · intro hzero
    apply hp₁_not_Bad
    simp only [Bad, U, mem_filter, mem_univ, true_and]
    dsimp [u_a, u_b] at hzero
    linarith

lemma exists_two_branch_log_deformation {a b c : ℕ}
    (ha2 : 2 ≤ a) (hb2 : 2 ≤ b) (hab : a.Coprime b) (hs : a + b = c) :
    ∃ ψ : ℕ → ℤ,
      pastenDeriv ψ a + pastenDeriv ψ b = pastenDeriv ψ c ∧
      pastenWronskian ψ a b ≠ 0 ∧
      pastenLogNormOn ψ (a * b * c).primeFactors ≤
        2 * ((c : ℝ) / (RationalAbc.naturalRadical (a * b * c) : ℝ)) *
          (∏ p ∈ (a * b * c).primeFactors, ((a * b * c).factorization p : ℝ)) +
        1 + 3 * (bigOmega (a * b * c) : ℝ) := by
  have ha : 0 < a := by omega
  have hb : 0 < b := by omega
  have hc_pos : 0 < c := by omega
  have hc2 : 2 ≤ c := by omega
  have hac : a.Coprime c := by rw [← hs]; exact Nat.coprime_self_add_right.mpr hab
  have hbc : b.Coprime c := by rw [← hs, add_comm]; exact Nat.coprime_self_add_right.mpr hab.symm
  have hdisj_ab := disjoint_primeFactors_of_coprime hab
  have hdisj_ac := disjoint_primeFactors_of_coprime hac
  have hdisj_bc := disjoint_primeFactors_of_coprime hbc
  have hS_abc : (a * b * c).primeFactors =
      a.primeFactors ∪ b.primeFactors ∪ c.primeFactors := by
    rw [Nat.primeFactors_mul (mul_ne_zero ha.ne' hb.ne') hc_pos.ne',
      Nat.primeFactors_mul ha.ne' hb.ne']
  have hbo_abc : bigOmega (a * b * c) = bigOmega a + bigOmega b + bigOmega c := by
    rw [bigOmega_mul (mul_ne_zero ha.ne' hb.ne') hc_pos.ne', bigOmega_mul ha.ne' hb.ne']
  have hrad_abc : RationalAbc.naturalRadical (a * b * c) =
      RationalAbc.naturalRadical a * RationalAbc.naturalRadical b *
        RationalAbc.naturalRadical c := by
    unfold RationalAbc.naturalRadical
    rw [hS_abc, prod_union (disjoint_union_left.mpr ⟨hdisj_ac, hdisj_bc⟩),
      prod_union hdisj_ab]
  have hprod_fac_abc :
      (∏ p ∈ (a * b * c).primeFactors, (a * b * c).factorization p) =
        (∏ p ∈ a.primeFactors, a.factorization p) *
          (∏ p ∈ b.primeFactors, b.factorization p) *
          (∏ p ∈ c.primeFactors, c.factorization p) := by
    have hcong_a : (∏ p ∈ a.primeFactors, (a * b * c).factorization p) =
        ∏ p ∈ a.primeFactors, a.factorization p := by
      refine prod_congr rfl fun p hp ↦ ?_
      have hnb : ¬ p ∣ b := fun h ↦
        (Nat.mem_primeFactors.mp hp).1.not_dvd_one
          (hab.gcd_eq_one ▸ Nat.dvd_gcd (Nat.mem_primeFactors.mp hp).2.1 h)
      have hnc : ¬ p ∣ c := fun h ↦
        (Nat.mem_primeFactors.mp hp).1.not_dvd_one
          (hac.gcd_eq_one ▸ Nat.dvd_gcd (Nat.mem_primeFactors.mp hp).2.1 h)
      have h1 := congrFun (congrArg DFunLike.coe
        (Nat.factorization_mul (mul_ne_zero ha.ne' hb.ne') hc_pos.ne')) p
      have h2 := congrFun (congrArg DFunLike.coe (Nat.factorization_mul ha.ne' hb.ne')) p
      dsimp at h1 h2
      rw [Nat.factorization_eq_zero_of_not_dvd hnc] at h1
      rw [Nat.factorization_eq_zero_of_not_dvd hnb] at h2
      omega
    have hcong_b : (∏ p ∈ b.primeFactors, (a * b * c).factorization p) =
        ∏ p ∈ b.primeFactors, b.factorization p := by
      refine prod_congr rfl fun p hp ↦ ?_
      have hna : ¬ p ∣ a := fun h ↦
        (Nat.mem_primeFactors.mp hp).1.not_dvd_one
          (hab.gcd_eq_one ▸ Nat.dvd_gcd h (Nat.mem_primeFactors.mp hp).2.1)
      have hnc : ¬ p ∣ c := fun h ↦
        (Nat.mem_primeFactors.mp hp).1.not_dvd_one
          (hbc.gcd_eq_one ▸ Nat.dvd_gcd (Nat.mem_primeFactors.mp hp).2.1 h)
      have h1 := congrFun (congrArg DFunLike.coe
        (Nat.factorization_mul (mul_ne_zero ha.ne' hb.ne') hc_pos.ne')) p
      have h2 := congrFun (congrArg DFunLike.coe (Nat.factorization_mul ha.ne' hb.ne')) p
      dsimp at h1 h2
      rw [Nat.factorization_eq_zero_of_not_dvd hnc] at h1
      rw [Nat.factorization_eq_zero_of_not_dvd hna] at h2
      omega
    have hcong_c : (∏ p ∈ c.primeFactors, (a * b * c).factorization p) =
        ∏ p ∈ c.primeFactors, c.factorization p := by
      refine prod_congr rfl fun p hp ↦ ?_
      have hna : ¬ p ∣ a := fun h ↦
        (Nat.mem_primeFactors.mp hp).1.not_dvd_one
          (hac.gcd_eq_one ▸ Nat.dvd_gcd h (Nat.mem_primeFactors.mp hp).2.1)
      have hnb : ¬ p ∣ b := fun h ↦
        (Nat.mem_primeFactors.mp hp).1.not_dvd_one
          (hbc.gcd_eq_one ▸ Nat.dvd_gcd h (Nat.mem_primeFactors.mp hp).2.1)
      have h1 := congrFun (congrArg DFunLike.coe
        (Nat.factorization_mul (mul_ne_zero ha.ne' hb.ne') hc_pos.ne')) p
      have h2 := congrFun (congrArg DFunLike.coe (Nat.factorization_mul ha.ne' hb.ne')) p
      dsimp at h1 h2
      rw [Nat.factorization_eq_zero_of_not_dvd hna,
        Nat.factorization_eq_zero_of_not_dvd hnb] at h2
      omega
    rw [hS_abc, prod_union (disjoint_union_left.mpr ⟨hdisj_ac, hdisj_bc⟩),
      prod_union hdisj_ab, hcong_a, hcong_b, hcong_c]
  have hgx_bound : ∀ {x : ℕ}, 2 ≤ x →
      (derivGcd x : ℝ) ≤ ((x : ℝ) / (RationalAbc.naturalRadical x : ℝ)) *
        (∏ p ∈ x.primeFactors, (x.factorization p : ℝ)) := by
    intro x hx2
    have hdvd := derivGcd_dvd_div_rad_mul_prod_factorization hx2
    have hpos1 : 0 < x / RationalAbc.naturalRadical x := by
      have hne : x / RationalAbc.naturalRadical x ≠ 0 := by
        intro h0
        have hm := Nat.div_mul_cancel (naturalRadical_dvd_self x)
        rw [h0, zero_mul] at hm; omega
      exact Nat.pos_of_ne_zero hne
    have hpos2 : 0 < ∏ p ∈ x.primeFactors, x.factorization p :=
      prod_pos fun p hp ↦ Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
    have hle_nat := Nat.le_of_dvd (Nat.mul_pos hpos1 hpos2) hdvd
    have hcast : (derivGcd x : ℝ) ≤
        ((x / RationalAbc.naturalRadical x : ℕ) : ℝ) *
          (∏ p ∈ x.primeFactors, (x.factorization p : ℝ)) := by
      have h1 : (((x / RationalAbc.naturalRadical x) *
          (∏ p ∈ x.primeFactors, x.factorization p) : ℕ) : ℝ) =
          ((x / RationalAbc.naturalRadical x : ℕ) : ℝ) *
            (∏ p ∈ x.primeFactors, (x.factorization p : ℝ)) := by
        push_cast; rfl
      rw [← h1]
      exact_mod_cast hle_nat
    have hdiv_real : ((x / RationalAbc.naturalRadical x : ℕ) : ℝ) =
        (x : ℝ) / (RationalAbc.naturalRadical x : ℝ) := by
      have hrp : (0 : ℝ) < (RationalAbc.naturalRadical x : ℝ) :=
        by exact_mod_cast naturalRadical_pos x
      rw [eq_div_iff hrp.ne']
      exact_mod_cast Nat.div_mul_cancel (naturalRadical_dvd_self x)
    rwa [hdiv_real] at hcast
  obtain ⟨u_a, u_b, hua_le, hub_le, hdvd_c, hW_ne⟩ :=
    exists_nondegenerate_box_pair ha hb hab (derivGcd_pos ha2) (derivGcd_pos hb2) (derivGcd_pos hc2)
  obtain ⟨u_c, huc_eq⟩ := hdvd_c
  obtain ⟨ψ_a, _, hda, hnorm_a⟩ := exists_small_pastenDeriv_eq ha2 u_a
  obtain ⟨ψ_b, _, hdb, hnorm_b⟩ := exists_small_pastenDeriv_eq hb2 u_b
  obtain ⟨ψ_c, _, hdc, hnorm_c⟩ := exists_small_pastenDeriv_eq hc2 u_c
  let ψ : ℕ → ℤ := fun p ↦
    if p ∈ a.primeFactors then ψ_a p
    else if p ∈ b.primeFactors then ψ_b p
    else if p ∈ c.primeFactors then ψ_c p
    else 0
  have hca : pastenDeriv ψ a = pastenDeriv ψ_a a :=
    pastenDeriv_congr fun p hp ↦ by dsimp only [ψ]; simp only [hp, ↓reduceIte]
  have hcb : pastenDeriv ψ b = pastenDeriv ψ_b b :=
    pastenDeriv_congr fun p hp ↦ by
      have hna : p ∉ a.primeFactors := disjoint_right.mp hdisj_ab hp
      dsimp only [ψ]; simp only [hp, hna, ↓reduceIte]
  have hcc : pastenDeriv ψ c = pastenDeriv ψ_c c :=
    pastenDeriv_congr fun p hp ↦ by
      have hna : p ∉ a.primeFactors := disjoint_right.mp hdisj_ac hp
      have hnb : p ∉ b.primeFactors := disjoint_right.mp hdisj_bc hp
      dsimp only [ψ]; simp only [hp, hna, hnb, ↓reduceIte]
  refine ⟨ψ, ?_, ?_, ?_⟩
  · rw [hca, hcb, hcc, hda, hdb, hdc, ← huc_eq]
  · unfold pastenWronskian
    rw [hca, hcb, hda, hdb]
    exact hW_ne
  · have ha_r : (0 : ℝ) < (a : ℝ) := by positivity
    have hb_r : (0 : ℝ) < (b : ℝ) := by positivity
    have hc_r : (0 : ℝ) < (c : ℝ) := by positivity
    have hua_bound : |((derivGcd a : ℝ) * (u_a : ℝ))| / (a : ℝ) ≤ 1 + (bigOmega a : ℝ) := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (derivGcd a))]
      have hua_r : |(u_a : ℝ)| ≤ ((a / derivGcd a + 1 : ℕ) : ℝ) := by
        have hc1 : ((|u_a| : ℤ) : ℝ) ≤ (((a / derivGcd a + 1 : ℕ) : ℤ) : ℝ) :=
          by exact_mod_cast hua_le
        simpa only [Int.cast_abs, Int.cast_natCast] using hc1
      have hmul_a : (derivGcd a : ℝ) * |(u_a : ℝ)| ≤ (a : ℝ) + (derivGcd a : ℝ) := by
        have h1 : derivGcd a * (a / derivGcd a + 1) ≤ a + derivGcd a := by
          rw [mul_add, mul_one, mul_comm (derivGcd a)]
          exact Nat.add_le_add_right (Nat.div_mul_le_self a _) _
        have h1_r : (derivGcd a : ℝ) * ((a / derivGcd a + 1 : ℕ) : ℝ) ≤
            (a : ℝ) + (derivGcd a : ℝ) := by
          have hcast : (((derivGcd a * (a / derivGcd a + 1) : ℕ)) : ℝ) ≤
              (((a + derivGcd a : ℕ)) : ℝ) := by exact_mod_cast h1
          push_cast at hcast ⊢; exact hcast
        exact (mul_le_mul_of_nonneg_left hua_r (Nat.cast_nonneg _)).trans h1_r
      have hdiv1 : ((a : ℝ) + (derivGcd a : ℝ)) / (a : ℝ) =
          1 + (derivGcd a : ℝ) / (a : ℝ) := by field_simp [ha_r.ne']
      have hga_bo := derivGcd_div_self_le_bigOmega ha2
      calc (derivGcd a : ℝ) * |(u_a : ℝ)| / (a : ℝ)
          ≤ ((a : ℝ) + (derivGcd a : ℝ)) / (a : ℝ) :=
            div_le_div_of_nonneg_right hmul_a ha_r.le
        _ = 1 + (derivGcd a : ℝ) / (a : ℝ) := hdiv1
        _ ≤ 1 + (bigOmega a : ℝ) := by linarith
    have hmain_term : (2 * (derivGcd a : ℝ) * (derivGcd b : ℝ) * (derivGcd c : ℝ)) /
        ((a : ℝ) * (b : ℝ)) ≤
        2 * ((c : ℝ) / (RationalAbc.naturalRadical (a * b * c) : ℝ)) *
          (∏ q ∈ (a * b * c).primeFactors, ((a * b * c).factorization q : ℝ)) := by
      have hga_le := hgx_bound ha2
      have hgb_le := hgx_bound hb2
      have hgc_le := hgx_bound hc2
      have hm_ab := mul_le_mul hga_le hgb_le (Nat.cast_nonneg _) (by positivity)
      have hm_abc := mul_le_mul hm_ab hgc_le (Nat.cast_nonneg _) (by positivity)
      have h2_abc := mul_le_mul_of_nonneg_left hm_abc (by norm_num : (0 : ℝ) ≤ 2)
      have hdiv_ab := div_le_div_of_nonneg_right h2_abc (mul_pos ha_r hb_r).le
      have hra : (0 : ℝ) < (RationalAbc.naturalRadical a : ℝ) :=
        by exact_mod_cast naturalRadical_pos a
      have hrb : (0 : ℝ) < (RationalAbc.naturalRadical b : ℝ) :=
        by exact_mod_cast naturalRadical_pos b
      have hrc : (0 : ℝ) < (RationalAbc.naturalRadical c : ℝ) :=
        by exact_mod_cast naturalRadical_pos c
      have hrad_eq : (RationalAbc.naturalRadical (a * b * c) : ℝ) =
          (RationalAbc.naturalRadical a : ℝ) * (RationalAbc.naturalRadical b : ℝ) *
            (RationalAbc.naturalRadical c : ℝ) := by
        rw [hrad_abc]; push_cast; ring
      have hpf_eq : (∏ q ∈ (a * b * c).primeFactors, ((a * b * c).factorization q : ℝ)) =
          (∏ q ∈ a.primeFactors, (a.factorization q : ℝ)) *
            (∏ q ∈ b.primeFactors, (b.factorization q : ℝ)) *
            (∏ q ∈ c.primeFactors, (c.factorization q : ℝ)) := by
        exact_mod_cast hprod_fac_abc
      have hrew_l : 2 * ((derivGcd a : ℝ) * (derivGcd b : ℝ) * (derivGcd c : ℝ)) =
          2 * (derivGcd a : ℝ) * (derivGcd b : ℝ) * (derivGcd c : ℝ) := by ring
      have hrew_r : (2 * (((a : ℝ) / (RationalAbc.naturalRadical a : ℝ)) *
            (∏ q ∈ a.primeFactors, (a.factorization q : ℝ)) *
            (((b : ℝ) / (RationalAbc.naturalRadical b : ℝ)) *
              (∏ q ∈ b.primeFactors, (b.factorization q : ℝ))) *
            (((c : ℝ) / (RationalAbc.naturalRadical c : ℝ)) *
              (∏ q ∈ c.primeFactors, (c.factorization q : ℝ))))) / ((a : ℝ) * (b : ℝ)) =
          2 * ((c : ℝ) / (RationalAbc.naturalRadical (a * b * c) : ℝ)) *
            (∏ q ∈ (a * b * c).primeFactors, ((a * b * c).factorization q : ℝ)) := by
        rw [hrad_eq, hpf_eq]
        field_simp [ha_r.ne', hb_r.ne', hra.ne', hrb.ne', hrc.ne']
      rw [hrew_l, hrew_r] at hdiv_ab
      exact hdiv_ab
    have hub_bound : |((derivGcd b : ℝ) * (u_b : ℝ))| / (b : ℝ) ≤
        (2 * (derivGcd a : ℝ) * (derivGcd b : ℝ) * (derivGcd c : ℝ)) / ((a : ℝ) * (b : ℝ)) +
          (bigOmega b : ℝ) := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (derivGcd b))]
      have hub_r : |(u_b : ℝ)| ≤ (((2 * derivGcd a * derivGcd c) / a + 1 : ℕ) : ℝ) := by
        have hc1 : ((|u_b| : ℤ) : ℝ) ≤
            ((((2 * derivGcd a * derivGcd c) / a + 1 : ℕ) : ℤ) : ℝ) :=
          by exact_mod_cast hub_le
        simpa only [Int.cast_abs, Int.cast_natCast] using hc1
      have hdiv_r : (((2 * derivGcd a * derivGcd c) / a : ℕ) : ℝ) ≤
          (2 * (derivGcd a : ℝ) * (derivGcd c : ℝ)) / (a : ℝ) := by
        rw [le_div_iff₀ ha_r]
        have h1 := Nat.div_mul_le_self (2 * derivGcd a * derivGcd c) a
        have hc1 : ((((2 * derivGcd a * derivGcd c) / a) * a : ℕ) : ℝ) ≤
            ((2 * derivGcd a * derivGcd c : ℕ) : ℝ) := by exact_mod_cast h1
        push_cast at hc1 ⊢; exact hc1
      have hub_r2 : |(u_b : ℝ)| ≤
          (2 * (derivGcd a : ℝ) * (derivGcd c : ℝ)) / (a : ℝ) + 1 := by
        push_cast at hub_r; linarith
      have hmul_b := mul_le_mul_of_nonneg_left hub_r2 (Nat.cast_nonneg (derivGcd b))
      have hdiv_b := div_le_div_of_nonneg_right hmul_b hb_r.le
      have hrew : ((derivGcd b : ℝ) *
          ((2 * (derivGcd a : ℝ) * (derivGcd c : ℝ)) / (a : ℝ) + 1)) / (b : ℝ) =
          (2 * (derivGcd a : ℝ) * (derivGcd b : ℝ) * (derivGcd c : ℝ)) /
            ((a : ℝ) * (b : ℝ)) + (derivGcd b : ℝ) / (b : ℝ) := by
        field_simp [ha_r.ne', hb_r.ne']
      have hgb_bo := derivGcd_div_self_le_bigOmega hb2
      linarith
    unfold pastenLogNormOn
    split_ifs with hne
    · refine sup'_le hne _ fun p hp ↦ ?_
      rw [hS_abc, mem_union, mem_union] at hp
      have hmain_nn : 0 ≤ 2 * ((c : ℝ) / (RationalAbc.naturalRadical (a * b * c) : ℝ)) *
          (∏ q ∈ (a * b * c).primeFactors, ((a * b * c).factorization q : ℝ)) := by
        positivity
      rcases hp with (hpa | hpb) | hpc
      · have hψ_eq : ψ p = ψ_a p := by dsimp only [ψ]; simp only [hpa, ↓reduceIte]
        rw [hψ_eq]
        have h1 := (div_le_pastenLogNormOn ψ_a hpa).trans hnorm_a
        have hbo_le : 2 * (bigOmega a : ℝ) ≤ 3 * (bigOmega (a * b * c) : ℝ) := by
          have : 2 * bigOmega a ≤ 3 * bigOmega (a * b * c) := by rw [hbo_abc]; omega
          exact_mod_cast this
        linarith
      · have hna : p ∉ a.primeFactors := disjoint_right.mp hdisj_ab hpb
        have hψ_eq : ψ p = ψ_b p := by dsimp only [ψ]; simp only [hpb, hna, ↓reduceIte]
        rw [hψ_eq]
        have h1 := (div_le_pastenLogNormOn ψ_b hpb).trans hnorm_b
        have hbo_le : 2 * (bigOmega b : ℝ) ≤ 3 * (bigOmega (a * b * c) : ℝ) := by
          have : 2 * bigOmega b ≤ 3 * bigOmega (a * b * c) := by rw [hbo_abc]; omega
          exact_mod_cast this
        linarith
      · have hna : p ∉ a.primeFactors := disjoint_right.mp hdisj_ac hpc
        have hnb : p ∉ b.primeFactors := disjoint_right.mp hdisj_bc hpc
        have hψ_eq : ψ p = ψ_c p := by dsimp only [ψ]; simp only [hpc, hna, hnb, ↓reduceIte]
        rw [hψ_eq]
        have h1 := (div_le_pastenLogNormOn ψ_c hpc).trans hnorm_c
        have huc_r : (derivGcd c : ℝ) * (u_c : ℝ) =
            (derivGcd a : ℝ) * (u_a : ℝ) + (derivGcd b : ℝ) * (u_b : ℝ) := by
          exact_mod_cast huc_eq.symm
        have hac_lt : (a : ℝ) ≤ (c : ℝ) := by exact_mod_cast (show a ≤ c by omega)
        have hbc_lt : (b : ℝ) ≤ (c : ℝ) := by exact_mod_cast (show b ≤ c by omega)
        have huc_bound : |((derivGcd c : ℝ) * (u_c : ℝ))| / (c : ℝ) ≤
            |((derivGcd a : ℝ) * (u_a : ℝ))| / (a : ℝ) +
              |((derivGcd b : ℝ) * (u_b : ℝ))| / (b : ℝ) := by
          rw [huc_r]
          have htri : |((derivGcd a : ℝ) * (u_a : ℝ) + (derivGcd b : ℝ) * (u_b : ℝ))| /
              (c : ℝ) ≤
              |((derivGcd a : ℝ) * (u_a : ℝ))| / (c : ℝ) +
                |((derivGcd b : ℝ) * (u_b : ℝ))| / (c : ℝ) := by
            rw [← add_div]
            exact div_le_div_of_nonneg_right (abs_add_le _ _) hc_r.le
          have hda_c : |((derivGcd a : ℝ) * (u_a : ℝ))| / (c : ℝ) ≤
              |((derivGcd a : ℝ) * (u_a : ℝ))| / (a : ℝ) :=
            div_le_div_of_nonneg_left (abs_nonneg _) ha_r hac_lt
          have hdb_c : |((derivGcd b : ℝ) * (u_b : ℝ))| / (c : ℝ) ≤
              |((derivGcd b : ℝ) * (u_b : ℝ))| / (b : ℝ) :=
            div_le_div_of_nonneg_left (abs_nonneg _) hb_r hbc_lt
          linarith
        have hbo_le : (bigOmega a : ℝ) + (bigOmega b : ℝ) + (bigOmega c : ℝ) ≤
            3 * (bigOmega (a * b * c) : ℝ) := by
          have : bigOmega a + bigOmega b + bigOmega c ≤ 3 * bigOmega (a * b * c) := by
            rw [hbo_abc]; omega
          exact_mod_cast this
        linarith
    · positivity

lemma nat_le_two_pow (e : ℕ) : e ≤ 2 ^ e := by
  induction e with
  | zero => norm_num
  | succ e ih =>
    rw [pow_succ]
    have hpos : 1 ≤ 2 ^ e := Nat.one_le_two_pow
    omega

lemma bigOmega_le_rpow {x : ℕ} (hx : 0 < x) {ε : ℝ} (hε : 0 < ε) :
    (bigOmega x : ℝ) ≤ ((2 : ℝ) ^ ε - 1)⁻¹ * (x : ℝ) ^ ε := by
  have h2ε_gt : (1 : ℝ) < (2 : ℝ) ^ ε := Real.one_lt_rpow (by norm_num) hε
  have hδ_pos : 0 < (2 : ℝ) ^ ε - 1 := by linarith
  have hbern : 1 + (bigOmega x : ℝ) * ((2 : ℝ) ^ ε - 1) ≤ ((2 : ℝ) ^ ε) ^ (bigOmega x) := by
    have h := one_add_mul_le_pow (a := (2 : ℝ) ^ ε - 1) (by linarith) (bigOmega x)
    ring_nf at h ⊢
    exact h
  have hpow_le : ((2 : ℝ) ^ ε) ^ (bigOmega x) ≤ (x : ℝ) ^ ε := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ ε) (bigOmega x),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      mul_comm ε (bigOmega x : ℝ),
      Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_natCast]
    have h2_le : ((2 ^ bigOmega x : ℕ) : ℝ) ≤ (x : ℝ) :=
      by exact_mod_cast two_pow_bigOmega_le hx
    push_cast at h2_le
    exact Real.rpow_le_rpow (by positivity) h2_le hε.le
  have h1 : (bigOmega x : ℝ) * ((2 : ℝ) ^ ε - 1) ≤ (x : ℝ) ^ ε := by linarith
  rw [inv_mul_eq_div, le_div_iff₀ hδ_pos]
  exact h1

lemma real_prod_le_prod (s : Finset ℕ) (f g : ℕ → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [prod_insert has, prod_insert has]
    have hfa : 0 ≤ f a := hf a (mem_insert_self a s)
    have hga : 0 ≤ g a := hfa.trans (hfg a (mem_insert_self a s))
    have hprod_nn : 0 ≤ ∏ i ∈ s, f i :=
      prod_nonneg fun i hi ↦ hf i (mem_insert_of_mem hi)
    exact mul_le_mul (hfg a (mem_insert_self a s))
      (ih (fun i hi ↦ hf i (mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (mem_insert_of_mem hi))) hprod_nn hga

lemma real_prod_rpow (s : Finset ℕ) (g : ℕ → ℝ)
    (hg : ∀ i ∈ s, 0 ≤ g i) (ε : ℝ) :
    (∏ i ∈ s, g i) ^ ε = ∏ i ∈ s, (g i) ^ ε := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [prod_insert has, prod_insert has,
      Real.mul_rpow (hg a (mem_insert_self a s))
        (prod_nonneg fun i hi ↦ hg i (mem_insert_of_mem hi)),
      ih (fun i hi ↦ hg i (mem_insert_of_mem hi))]

lemma prod_factorization_le_rpow {x : ℕ} (hx : 0 < x) {ε : ℝ} (hε : 0 < ε) :
    (∏ p ∈ x.primeFactors, (x.factorization p : ℝ)) ≤
      (max 1 (((2 : ℝ) ^ ε - 1)⁻¹)) ^ (⌊(2 : ℝ) ^ (1 / ε)⌋₊ + 1) * (x : ℝ) ^ ε := by
  have h2ε_gt : (1 : ℝ) < (2 : ℝ) ^ ε := Real.one_lt_rpow (by norm_num) hε
  have hδ_pos : 0 < (2 : ℝ) ^ ε - 1 := by linarith
  let K₁ : ℝ := max 1 (((2 : ℝ) ^ ε - 1)⁻¹)
  have hK₁_ge1 : 1 ≤ K₁ := le_max_left 1 _
  let M : ℕ := ⌊(2 : ℝ) ^ (1 / ε)⌋₊
  have hfactor : ∀ p ∈ x.primeFactors,
      (x.factorization p : ℝ) ≤
        (if p ≤ M then K₁ else 1) * (((p ^ (x.factorization p) : ℕ) : ℝ) ^ ε) := by
    intro p hp
    have hp_prime : p.Prime := (Nat.mem_primeFactors.mp hp).1
    let e := x.factorization p
    have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
    have hpe_eq : (((p ^ e : ℕ) : ℝ) ^ ε) = ((p : ℝ) ^ ε) ^ e := by
      push_cast
      rw [← Real.rpow_natCast (p : ℝ) e, ← Real.rpow_mul (by positivity),
        mul_comm (e : ℝ) ε, Real.rpow_mul (by positivity), Real.rpow_natCast]
    rw [hpe_eq]
    by_cases hpM : p ≤ M
    · simp only [hpM, ↓reduceIte]
      have hbern : 1 + (e : ℝ) * ((2 : ℝ) ^ ε - 1) ≤ ((2 : ℝ) ^ ε) ^ e := by
        have h := one_add_mul_le_pow (a := (2 : ℝ) ^ ε - 1) (by linarith) e
        ring_nf at h ⊢; exact h
      have h2_le_p : ((2 : ℝ) ^ ε) ^ e ≤ ((p : ℝ) ^ ε) ^ e :=
        pow_le_pow_left₀ (by positivity) (Real.rpow_le_rpow (by norm_num) hp_ge2 hε.le) e
      have he_le : (e : ℝ) ≤ (((2 : ℝ) ^ ε - 1)⁻¹) * ((p : ℝ) ^ ε) ^ e := by
        have h1 : (e : ℝ) * ((2 : ℝ) ^ ε - 1) ≤ ((p : ℝ) ^ ε) ^ e := by linarith
        rw [← le_div_iff₀ hδ_pos, div_eq_mul_inv, mul_comm] at h1
        exact h1
      exact he_le.trans (mul_le_mul_of_nonneg_right (le_max_right 1 _) (by positivity))
    · simp only [hpM, ↓reduceIte, one_mul]
      have hp_gt : (2 : ℝ) ^ (1 / ε) < (p : ℝ) := Nat.lt_of_floor_lt (by omega)
      have h2_le_pε : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
        have h1 := Real.rpow_le_rpow (by positivity) hp_gt.le hε.le
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel hε.ne',
          Real.rpow_one] at h1
        exact h1
      calc (e : ℝ) ≤ ((2 ^ e : ℕ) : ℝ) := by exact_mod_cast nat_le_two_pow e
        _ = (2 : ℝ) ^ e := by push_cast; rfl
        _ ≤ ((p : ℝ) ^ ε) ^ e := pow_le_pow_left₀ (by norm_num) h2_le_pε e
  calc (∏ p ∈ x.primeFactors, (x.factorization p : ℝ))
      ≤ ∏ p ∈ x.primeFactors,
          ((if p ≤ M then K₁ else 1) * (((p ^ (x.factorization p) : ℕ) : ℝ) ^ ε)) :=
        real_prod_le_prod _ _ _ (fun p _ ↦ Nat.cast_nonneg (x.factorization p)) hfactor
    _ = (∏ p ∈ x.primeFactors, (if p ≤ M then K₁ else 1)) *
          (∏ p ∈ x.primeFactors, (((p ^ (x.factorization p) : ℕ) : ℝ) ^ ε)) :=
        prod_mul_distrib
    _ ≤ (K₁ ^ (M + 1)) * (x : ℝ) ^ ε := by
        refine mul_le_mul ?_ ?_ (prod_nonneg fun _ _ ↦ by positivity) (by positivity)
        · rw [← prod_filter (p := fun p ↦ p ≤ M)]
          have hsub_range : (x.primeFactors.filter (fun p ↦ p ≤ M)) ⊆ range (M + 1) := by
            intro p hp
            exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hp).2)
          rw [prod_const]
          exact pow_le_pow_right₀ hK₁_ge1
            ((card_le_card hsub_range).trans (by rw [card_range]))
        · have hprod_rpow : (∏ p ∈ x.primeFactors, (((p ^ (x.factorization p) : ℕ) : ℝ) ^ ε)) =
              ((∏ p ∈ x.primeFactors, ((p ^ (x.factorization p) : ℕ) : ℝ)) ^ ε) :=
            (real_prod_rpow _ _ (fun p _ ↦ Nat.cast_nonneg (p ^ (x.factorization p))) ε).symm
          rw [hprod_rpow]
          have hprod_x : (∏ p ∈ x.primeFactors, ((p ^ (x.factorization p) : ℕ) : ℝ)) = (x : ℝ) := by
            rw [← Nat.cast_prod, prod_primeFactors_pow_factorization hx.ne']
          rw [hprod_x]

/-- The open standard rational `abc` conjecture
(`∀ ε > 0, ∃ K > 0, RationalAbc.NaturalInequalityAt ε K`). -/
def RationalAbcConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ RationalAbc.NaturalInequalityAt ε K

/-- Two-branch supremum-norm prime-deformation bound at exponent `θ`: for every `ε > 0`, there
exists `C > 0` such that every coprime two-branch triple `a + b = c` (`2 ≤ a`, `2 ≤ b`) admits a
nondegenerate (`W_ψ(a, b) ≠ 0`) additive prime deformation of supremum norm `≤ C * c^(θ + ε)`. -/
def TwoBranchSupNormConjecture (θ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ a b c : ℕ, 2 ≤ a → 2 ≤ b → a.Coprime b → a + b = c →
      ∃ ψ : ℕ → ℤ,
        pastenDeriv ψ a + pastenDeriv ψ b = pastenDeriv ψ c ∧
        pastenWronskian ψ a b ≠ 0 ∧
        pastenSupNormOn ψ (a * b * c).primeFactors ≤ C * (c : ℝ) ^ (θ + ε)

/-- **Quantitative `1 / 2 + ε` Two-Branch Supremum-Norm Theorem under `RationalAbcConjecture`:**
Assuming the open `RationalAbcConjecture`, `TwoBranchSupNormConjecture (1 / 2)` holds: for every
`ε > 0`, there exists `C > 0` such that every coprime two-branch triple `a + b = c` (`2 ≤ a`,
`2 ≤ b`) admits a nondegenerate additive Pasten deformation with
`pastenSupNormOn ψ (a * b * c).primeFactors ≤ C * c^(1 / 2 + ε)`. -/
theorem rationalAbc_imp_twoBranchSupNorm_half
    (habc : RationalAbcConjecture) :
    TwoBranchSupNormConjecture (1 / 2) := by
  intro ε hε
  let δ : ℝ := ε / 2
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨K₀, _, hK₀⟩ := habc δ hδ_pos
  let K : ℝ := max K₀ 1
  have hK_pos : 0 < K := lt_of_lt_of_le one_pos (le_max_right K₀ 1)
  let α : ℝ := 1 + δ
  have hα_pos : 0 < α := by positivity
  have hexp_rev : 1 - 1 / α ≤ ε / 2 := by
    have hdiff : ε / 2 - (1 - 1 / α) = (δ ^ 2) / (1 + δ) := by
      dsimp [α, δ]; field_simp [hα_pos.ne']; ring
    have hnn : 0 ≤ (δ ^ 2) / (1 + δ) := by positivity
    linarith
  have hε6_pos : 0 < ε / 6 := by linarith
  have h2ε6_gt : (1 : ℝ) < (2 : ℝ) ^ (ε / 6) := Real.one_lt_rpow (by norm_num) hε6_pos
  have h2ε6_sub : 0 < (2 : ℝ) ^ (ε / 6) - 1 := by linarith
  let C_pf : ℝ :=
    (max 1 (((2 : ℝ) ^ (ε / 6) - 1)⁻¹)) ^ (⌊(2 : ℝ) ^ (1 / (ε / 6))⌋₊ + 1)
  let C_bo : ℝ := ((2 : ℝ) ^ (ε / 6) - 1)⁻¹
  have hC_pf_pos : 0 < C_pf := by positivity
  have hC_bo_pos : 0 < C_bo := by positivity
  let C : ℝ := 2 * (K ^ (1 / α)) * C_pf + 2 + 3 * C_bo
  refine ⟨C, by positivity, ?_⟩
  intro a b c ha2 hb2 hab hs
  have ha : 0 < a := by omega
  have hb : 0 < b := by omega
  have hc_pos : 0 < c := by omega
  have hc_r : (0 : ℝ) < (c : ℝ) := by positivity
  have hc_ge1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast (show 1 ≤ c by omega)
  have habc_pos : 0 < a * b * c := Nat.mul_pos (Nat.mul_pos ha hb) hc_pos
  have habc_le_c3 : ((a * b * c : ℕ) : ℝ) ^ (ε / 6) ≤ (c : ℝ) ^ (ε / 2) := by
    have hnat_c3 : a * b * c ≤ c ^ 3 := by
      have hac_le : a ≤ c := by omega
      have hbc_le : b ≤ c := by omega
      calc a * b * c ≤ c * c * c :=
            Nat.mul_le_mul_right c (Nat.mul_le_mul hac_le hbc_le)
        _ = c ^ 3 := by ring
    have hr_c3 : ((a * b * c : ℕ) : ℝ) ≤ (c : ℝ) ^ (3 : ℕ) := by exact_mod_cast hnat_c3
    have hpow6 := Real.rpow_le_rpow (Nat.cast_nonneg _) hr_c3 hε6_pos.le
    rw [← Real.rpow_natCast (c : ℝ) 3, ← Real.rpow_mul hc_r.le,
      show (3 : ℕ) * (ε / 6) = ε / 2 by push_cast; ring] at hpow6
    exact hpow6
  have hbo_le : (bigOmega (a * b * c) : ℝ) ≤ C_bo * (c : ℝ) ^ ε := by
    have h1 : (bigOmega (a * b * c) : ℝ) ≤ C_bo * (c : ℝ) ^ (ε / 2) :=
      (bigOmega_le_rpow habc_pos hε6_pos).trans
        (mul_le_mul_of_nonneg_left habc_le_c3 hC_bo_pos.le)
    exact h1.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hc_ge1 (by linarith)) hC_bo_pos.le)
  have h1_le : (1 : ℝ) ≤ (c : ℝ) ^ ε := Real.one_le_rpow hc_ge1 hε.le
  by_cases hlarge : ∃ P ∈ (a * b * c).primeFactors, c < P ^ 2
  · obtain ⟨ψ, hadd, hW, hsup⟩ := exists_supNorm_le_sqrt_of_large_prime ha2 hb2 hab hs hlarge
    refine ⟨ψ, hadd, hW, hsup.trans ?_⟩
    have hcoeff : 2 * (bigOmega (a * b * c) : ℝ) + 2 ≤ C * (c : ℝ) ^ ε := by
      have hK_nn : 0 ≤ 2 * (K ^ (1 / α)) * C_pf := by positivity
      dsimp [C]
      nlinarith
    calc (2 * (bigOmega (a * b * c) : ℝ) + 2) * (c : ℝ) ^ (1 / 2 : ℝ)
        ≤ (C * (c : ℝ) ^ ε) * (c : ℝ) ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hc_r.le _)
      _ = C * ((c : ℝ) ^ (1 / 2 : ℝ) * (c : ℝ) ^ ε) := by ring
      _ = C * (c : ℝ) ^ (1 / 2 + ε) := by rw [← Real.rpow_add hc_r]
  · push Not at hlarge
    obtain ⟨ψ, hadd, hW, hlog⟩ := exists_two_branch_log_deformation ha2 hb2 hab hs
    refine ⟨ψ, hadd, hW, ?_⟩
    have hpos_S : ∀ p ∈ (a * b * c).primeFactors, 0 < p :=
      fun p hp ↦ (Nat.mem_primeFactors.mp hp).1.pos
    have htrans := supNormOn_le_rpow_half_mul_logNormOn ψ hpos_S hlarge
    have hrad_pos : (0 : ℝ) < (RationalAbc.naturalRadical (a * b * c) : ℝ) :=
      by exact_mod_cast naturalRadical_pos (a * b * c)
    have hc_abc_le : (c : ℝ) ≤ K * (RationalAbc.naturalRadical (a * b * c) : ℝ) ^ α := by
      have h0 := hK₀ a b c ha hb hab hs
      exact h0.trans (mul_le_mul_of_nonneg_right (le_max_left K₀ 1) (by positivity))
    have hc_pow_le : (c : ℝ) ^ (1 / α) ≤
        (K ^ (1 / α)) * (RationalAbc.naturalRadical (a * b * c) : ℝ) := by
      have h1 := Real.rpow_le_rpow hc_r.le hc_abc_le (div_pos one_pos hα_pos).le
      rw [Real.mul_rpow hK_pos.le (by positivity),
        ← Real.rpow_mul hrad_pos.le, mul_one_div_cancel hα_pos.ne', Real.rpow_one] at h1
      exact h1
    have hcrad_le : (c : ℝ) / (RationalAbc.naturalRadical (a * b * c) : ℝ) ≤
        (K ^ (1 / α)) * (c : ℝ) ^ (ε / 2) := by
      have hc_inv_pos : 0 < (c : ℝ) ^ (1 / α) := Real.rpow_pos_of_pos hc_r _
      have h1 : (c : ℝ) / (RationalAbc.naturalRadical (a * b * c) : ℝ) ≤
          (K ^ (1 / α)) * ((c : ℝ) / (c : ℝ) ^ (1 / α)) := by
        rw [div_le_iff₀ hrad_pos]
        have hmul_c := mul_le_mul_of_nonneg_left hc_pow_le hc_r.le
        have hdiv_eq : ((K ^ (1 / α)) * ((c : ℝ) / (c : ℝ) ^ (1 / α))) *
            (RationalAbc.naturalRadical (a * b * c) : ℝ) =
            ((c : ℝ) * ((K ^ (1 / α)) * (RationalAbc.naturalRadical (a * b * c) : ℝ))) /
              (c : ℝ) ^ (1 / α) := by ring
        rw [hdiv_eq, le_div_iff₀ hc_inv_pos]
        linarith
      have hsub_eq : (c : ℝ) / (c : ℝ) ^ (1 / α) = (c : ℝ) ^ (1 - 1 / α) := by
        rw [Real.rpow_sub hc_r, Real.rpow_one]
      rw [hsub_eq] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hc_ge1 hexp_rev) (by positivity))
    have hpf_le : (∏ p ∈ (a * b * c).primeFactors, ((a * b * c).factorization p : ℝ)) ≤
        C_pf * (c : ℝ) ^ (ε / 2) :=
      (prod_factorization_le_rpow habc_pos hε6_pos).trans
        (mul_le_mul_of_nonneg_left habc_le_c3 hC_pf_pos.le)
    have hmain_le : 2 * ((c : ℝ) / (RationalAbc.naturalRadical (a * b * c) : ℝ)) *
        (∏ p ∈ (a * b * c).primeFactors, ((a * b * c).factorization p : ℝ)) ≤
        (2 * (K ^ (1 / α)) * C_pf) * (c : ℝ) ^ ε := by
      have hm := mul_le_mul (mul_le_mul_of_nonneg_left hcrad_le (by norm_num : (0 : ℝ) ≤ 2))
        hpf_le (prod_nonneg fun _ _ ↦ Nat.cast_nonneg _) (by positivity)
      have hrew : (2 * ((K ^ (1 / α)) * (c : ℝ) ^ (ε / 2))) * (C_pf * (c : ℝ) ^ (ε / 2)) =
          (2 * (K ^ (1 / α)) * C_pf) * ((c : ℝ) ^ (ε / 2) * (c : ℝ) ^ (ε / 2)) := by ring
      rw [hrew, ← Real.rpow_add hc_r, show ε / 2 + ε / 2 = ε by ring] at hm
      exact hm
    have hlog_C : pastenLogNormOn ψ (a * b * c).primeFactors ≤ C * (c : ℝ) ^ ε := by
      dsimp [C]
      nlinarith
    calc pastenSupNormOn ψ (a * b * c).primeFactors
        ≤ (c : ℝ) ^ (1 / 2 : ℝ) * pastenLogNormOn ψ (a * b * c).primeFactors := htrans
      _ ≤ (c : ℝ) ^ (1 / 2 : ℝ) * (C * (c : ℝ) ^ ε) :=
          mul_le_mul_of_nonneg_left hlog_C (Real.rpow_nonneg hc_r.le _)
      _ = C * ((c : ℝ) ^ (1 / 2 : ℝ) * (c : ℝ) ^ ε) := by ring
      _ = C * (c : ℝ) ^ (1 / 2 + ε) := by rw [← Real.rpow_add hc_r]

/-- Infimum supremum-norm cost corollary: assuming the open `RationalAbcConjecture`, for every
`ε > 0` there exists `C > 0` such that `minSupDeformCost a b c ≤ C * c^(1 / 2 + ε)` across all
coprime two-branch triples `a + b = c` (`2 ≤ a`, `2 ≤ b`). -/
theorem rationalAbc_imp_twoBranch_minSupCost_half
    (habc : RationalAbcConjecture) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ a b c : ℕ, 2 ≤ a → 2 ≤ b → a.Coprime b → a + b = c →
        minSupDeformCost a b c ≤ C * (c : ℝ) ^ (1 / 2 + ε) := by
  intro ε hε
  obtain ⟨C, hC_pos, hC⟩ := rationalAbc_imp_twoBranchSupNorm_half habc ε hε
  refine ⟨C, hC_pos, ?_⟩
  intro a b c ha2 hb2 hab hs
  obtain ⟨ψ, hadd, hW, hle⟩ := hC a b c ha2 hb2 hab hs
  have hbdd : BddBelow {B : ℝ | ∃ ψ' : ℕ → ℤ,
      pastenDeriv ψ' a + pastenDeriv ψ' b = pastenDeriv ψ' c ∧
      pastenWronskian ψ' a b ≠ 0 ∧
      pastenSupNormOn ψ' (a * b * c).primeFactors = B} := by
    refine ⟨0, ?_⟩
    rintro B ⟨ψ', _, _, rfl⟩
    exact pastenSupNormOn_nonneg ψ' _
  exact (csInf_le hbdd ⟨ψ, hadd, hW, rfl⟩).trans hle

/-- Definitional agreement between `pastenDeriv` and `PastenLogDerivativeAbc.pastenDeriv`. -/
theorem pastenDeriv_eq_logDeriv :
    pastenDeriv = PastenLogDerivativeAbc.pastenDeriv := rfl

/-- Definitional agreement between `pastenWronskian` and
`PastenLogDerivativeAbc.pastenWronskian`. -/
theorem pastenWronskian_eq_logDeriv :
    pastenWronskian = PastenLogDerivativeAbc.pastenWronskian := rfl

/-- Definitional agreement between `pastenLogNormOn` and `PastenLogDerivativeAbc.logNormOn`. -/
theorem pastenLogNormOn_eq_logNormOn :
    pastenLogNormOn = PastenLogDerivativeAbc.logNormOn := rfl

/-- Definitional agreement between `minLogDeformCost` and
`PastenLogDerivativeAbc.minLogDeformCost`. -/
theorem minLogDeformCost_eq_logDeriv :
    minLogDeformCost = PastenLogDerivativeAbc.minLogDeformCost := rfl

/-- Definitional agreement between `RationalAbcConjecture` and
`PastenLogDerivativeAbc.RationalAbcConjecture`. -/
theorem rationalAbcConjecture_eq_logDeriv :
    RationalAbcConjecture = PastenLogDerivativeAbc.RationalAbcConjecture := rfl

/-- Direct transfer from `PastenLogDerivativeAbc.PastenDeformConjecture 0` (`M_log ≪_ε c^ε`) to the
`O_ε(c^(1 / 2 + ε))` two-branch unweighted supremum-norm bound. -/
theorem pastenDeformZero_imp_twoBranchSupNorm_half
    (hdef : PastenLogDerivativeAbc.PastenDeformConjecture 0) :
    TwoBranchSupNormConjecture (1 / 2) :=
  rationalAbc_imp_twoBranchSupNorm_half
    (PastenLogDerivativeAbc.pasten_log_derivative_iff_rational_abc.2.mpr hdef)

end ArithmeticJets.PastenSupNormSeparation



