module

public import ArithmeticJets.FieldCounts
public import ArithmeticJets.LocalIndex.Trace
public import Mathlib.Algebra.Ring.Divisibility.Basic
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
public import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
public import Mathlib.RingTheory.Polynomial.Vieta
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.NormNum

/-!
# Finiteness of number fields with prescribed ramification

Divisibility of power traces controls the elementary symmetric coefficients
by Newton's identities, even when the prime divides a coefficient index.
Vieta's formula and integral descent turn this into a divisibility test
on the trace matrix. Its adjugate bounds each discriminant valuation.
Hermite's theorem then gives finiteness for any fixed degree and support.
-/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ClassGroupsAndFields.CountingFields

/-- Cancel a small integer in a divisibility statement, allowing for wild primes. -/
theorem cancel_small_factor {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {p d k : ℕ} (hp : p.Prime) {a : R} (hk : 0 < k) (hkd : k ≤ d)
    (h : (p : R) ^ (2 * d) ∣ (k : R) * a) : (p : R) ^ d ∣ a := by
  let m := p ^ (2 * d)
  have hg : k.gcd m ∣ p ^ d := by
    obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right k m)
    have hle : p ^ i ≤ d := hi ▸ (Nat.le_of_dvd hk (Nat.gcd_dvd_left k m)).trans hkd
    have hlt : i < p ^ i := Nat.lt_pow_self hp.one_lt
    rw [hi]
    exact pow_dvd_pow _ (hlt.le.trans hle)
  have hd : (m : R) ∣ (k.gcd m : R) * a := by
    have he := congrArg (Int.castRingHom R) (Nat.gcd_eq_gcd_ab k m)
    simp only [map_add, map_mul, eq_intCast, Int.cast_natCast] at he
    rw [he, add_mul, mul_right_comm (k : R), mul_assoc (m : R)]
    have hm : (m : R) ∣ (k : R) * a := by simpa [m] using h
    exact dvd_add (dvd_mul_of_dvd_left hm _) (dvd_mul_right _ _)
  have hd' : (m : R) ∣ (p : R) ^ d * a := by
    apply hd.trans
    exact mul_dvd_mul_right (by simpa using Nat.cast_dvd_cast (α := R) hg) a
  rw [show (m : R) = (p : R) ^ d * (p : R) ^ d by
    simp only [m, two_mul, pow_add, Nat.cast_mul, Nat.cast_pow]] at hd'
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero))).mp hd'

end ClassGroupsAndFields.CountingFields

namespace ArithmeticJets.Newton

open Finset Polynomial

variable {ι R : Type*} [Fintype ι] [CommRing R]

/-- Every term on the right of Newton's identity contains a positive power sum. -/
theorem dvd_mul_esymm (z : ι → R) {q : R} (h : ∀ k : ℕ, 0 < k → q ∣ ∑ i, z i ^ k)
    (k : ℕ) : q ∣ (k : R) * (univ.val.map z).esymm k := by
  have he := congrArg (MvPolynomial.aeval z : MvPolynomial ι R →ₐ[R] R)
    (MvPolynomial.mul_esymm_eq_sum ι R k)
  simp only [map_mul, map_natCast, map_sum, MvPolynomial.aeval_esymm_eq_multiset_esymm,
    MvPolynomial.psum, map_pow, MvPolynomial.aeval_X] at he
  rw [he]
  refine dvd_mul_of_dvd_right (Finset.dvd_sum fun a ha ↦ ?_) _
  obtain ⟨ha, hk⟩ := Finset.mem_filter.mp ha
  have heq := Finset.mem_antidiagonal.mp ha
  exact dvd_mul_of_dvd_right (h a.2 (by omega)) _

/-- At a root, the leading term is the negative of the sum of all the lower terms. -/
theorem dvd_pow_of_dvd_esymm (s : Multiset R) {q x : R} (hx : x ∈ s)
    (h : ∀ k : ℕ, 0 < k → k ≤ s.card → q ∣ s.esymm k) : q ∣ x ^ s.card := by
  have he := congrArg (Polynomial.eval x) (Multiset.prod_X_sub_X_eq_sum_esymm s)
  rw [eval_multiset_prod, Multiset.prod_eq_zero (by
    exact Multiset.mem_map.mpr ⟨X - C x, Multiset.mem_map.mpr ⟨x, hx, rfl⟩, by simp⟩),
    eval_finsetSum, Finset.sum_range_succ'] at he
  simp only [eval_mul, eval_pow, eval_C, eval_X, pow_zero, Multiset.esymm_zero,
    one_mul, Nat.sub_zero] at he
  refine (dvd_add_right ?_).mp (he ▸ dvd_zero q)
  refine Finset.dvd_sum fun j hj ↦ dvd_mul_of_dvd_right (dvd_mul_of_dvd_left ?_ _) _
  exact h (j + 1) (Nat.succ_pos _) (Finset.mem_range.mp hj)

/-- Convert a simultaneous power-sum bound into divisibility for each root. -/
theorem dvd_pow_of_power_sums (z : ι → R) {p d : ℕ} (hd : Fintype.card ι = d)
    (hcancel : ∀ {k : ℕ} {a : R}, 0 < k → k ≤ d →
      (p : R) ^ (2 * d) ∣ (k : R) * a → (p : R) ^ d ∣ a)
    (h : ∀ k : ℕ, 0 < k → (p : R) ^ (2 * d) ∣ ∑ i, z i ^ k) :
    ∀ i, (p : R) ^ d ∣ z i ^ d := by
  intro i
  have hc : (univ.val.map z).card = d := by simp [hd]
  have hi : z i ∈ univ.val.map z := Multiset.mem_map.mpr ⟨i, by simp, rfl⟩
  have he (k : ℕ) (hk : 0 < k) (hle : k ≤ (univ.val.map z).card) :
      (p : R) ^ d ∣ (univ.val.map z).esymm k :=
    hcancel hk (hle.trans_eq hc) (dvd_mul_esymm z h k)
  simpa only [hc] using dvd_pow_of_dvd_esymm _ hi he

end ArithmeticJets.Newton

namespace ArithmeticJets.TraceRank

open NumberField Module Matrix
local notation "Ω" => AlgebraicClosure ℚ

/-- Divisibility of a positive power in one embedding descends to the integer ring. -/
theorem dvd_of_embedding_pow {K : Type} [Field K] [NumberField K]
    {p d : ℕ} (hp : 0 < p) (hd : 0 < d) {x : 𝓞 K} (σ : K →ₐ[ℚ] Ω)
    (h : (p : 𝓞 Ω) ^ d ∣ RingOfIntegers.mapRingHom σ.toRingHom x ^ d) :
    (p : 𝓞 K) ∣ x := by
  obtain ⟨y, hy⟩ := h
  have he := congrArg (algebraMap (𝓞 Ω) Ω) hy
  rw [map_pow, map_mul, map_pow, map_natCast] at he
  have hint : IsIntegral ℤ ((x : K) / p) := by
    apply (isIntegral_algHom_iff (σ.restrictScalars ℤ) (σ.restrictScalars ℤ).injective).mp
    change IsIntegral ℤ (σ ((x : K) / p))
    apply IsIntegral.of_pow hd
    rw [map_div₀, map_natCast, div_pow]
    have hne := pow_ne_zero d (Nat.cast_ne_zero.mpr hp.ne' : (p : Ω) ≠ 0)
    have hdiv : σ (x : K) ^ d / (p : Ω) ^ d = (y : Ω) :=
      (div_eq_iff hne).mpr (he.trans (mul_comm _ _))
    rw [hdiv]
    exact y.isIntegral_coe
  let w : 𝓞 K := ⟨(x : K) / p, hint⟩
  refine ⟨w, ?_⟩
  apply RingOfIntegers.coe_injective
  rw [map_mul, map_natCast]
  change (x : K) = (p : K) * ((x : K) / p)
  exact (mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hp.ne')).symm

/-- The trace matrix detects divisibility of integral coordinates once the power sums
of the conjugates force the corresponding divisibility of each conjugate power. -/
theorem trace_matrix_dvd_of_power_sums (K : Type) [Field K] [NumberField K]
    {p : ℕ} (hp : p.Prime)
    (hNewton : ∀ z : (K →ₐ[ℚ] Ω) → 𝓞 Ω,
      (∀ k : ℕ, 0 < k → (p : 𝓞 Ω) ^ (2 * finrank ℚ K) ∣ ∑ i, z i ^ k) →
      ∀ i, (p : 𝓞 Ω) ^ finrank ℚ K ∣ z i ^ finrank ℚ K) :
    ∀ v : Free.ChooseBasisIndex ℤ (𝓞 K) → ℤ,
      (∀ i, (p : ℤ) ^ (2 * finrank ℚ K) ∣
        ((Algebra.traceMatrix ℤ (RingOfIntegers.basis K)) *ᵥ v) i) →
      ∀ i, (p : ℤ) ∣ v i := by
  intro v hv
  let b := RingOfIntegers.basis K
  let x := b.equivFun.symm v
  have hx : b.equivFun x = v := b.equivFun.apply_symm_apply v
  have ht (y : 𝓞 K) : (p : ℤ) ^ (2 * finrank ℚ K) ∣ Algebra.trace ℤ (𝓞 K) (x * y) := by
    change ∀ i, (p : ℤ) ^ (2 * finrank ℚ K) ∣ (Algebra.traceMatrix ℤ b *ᵥ v) i at hv
    rw [← hx, Algebra.traceMatrix_of_basis_mulVec] at hv
    rw [← b.sum_equivFun y, Finset.mul_sum, map_sum]
    apply Finset.dvd_sum
    intro i _
    rw [mul_smul_comm, map_smul, smul_eq_mul]
    exact dvd_mul_of_dvd_right (hv i) _
  let z (σ : K →ₐ[ℚ] Ω) := RingOfIntegers.mapRingHom σ.toRingHom x
  have hs (k : ℕ) (hk : 0 < k) : (p : 𝓞 Ω) ^ (2 * finrank ℚ K) ∣ ∑ i, z i ^ k := by
    have ht' := ht (x ^ (k - 1))
    rw [← pow_succ', Nat.sub_add_cancel hk] at ht'
    have h := map_dvd (Int.castRingHom (𝓞 Ω)) ht'
    simpa only [map_pow, map_natCast, Int.coe_castRingHom, integral_trace_eq, z] using h
  let σ : K →ₐ[ℚ] Ω := IsAlgClosed.lift
  obtain ⟨y, hy⟩ := dvd_of_embedding_pow hp.pos (finrank_pos : 0 < finrank ℚ K) σ
    (hNewton z hs σ)
  have he : x = (p : ℤ) • y := by simpa only [zsmul_eq_mul, Int.cast_natCast] using hy
  intro i
  rw [← hx, he, map_smul, Pi.smul_apply, smul_eq_mul]
  exact dvd_mul_right _ _

end ArithmeticJets.TraceRank

namespace ClassGroupsAndFields.CountingFields

/-- If divisibility of the image by the N-th power forces divisibility of the vector
by the prime, the determinant valuation is at most N times the size of the matrix. -/
theorem det_factorization_le_of_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) (hdet : A.det ≠ 0) {p N : ℕ} (hp : p.Prime)
    (h : ∀ v : ι → ℤ, (∀ i, (p : ℤ) ^ N ∣ (A.mulVec v) i) → ∀ i, (p : ℤ) ∣ v i) :
    A.det.natAbs.factorization p ≤ N * Fintype.card ι := by
  have hp0 : (p : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr hp.ne_zero
  have lift (k : ℕ) (v : ι → ℤ) (hv : ∀ i, (p : ℤ) ^ k ∣ (A.mulVec v) i) :
      ∀ i, (p : ℤ) ^ (k - N) ∣ v i := by
    induction k generalizing v with
    | zero => simp
    | succ k ih =>
      by_cases hNk : N ≤ k
      · have hv' := h v fun i ↦ (pow_dvd_pow _ (by omega : N ≤ k + 1)).trans (hv i)
        choose w hw using hv'
        have hvw : v = (p : ℤ) • w := funext hw
        have hw' : ∀ i, (p : ℤ) ^ k ∣ (A.mulVec w) i := by
          intro i
          have hd := hv i
          rwa [hvw, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, pow_succ',
            mul_dvd_mul_iff_left hp0] at hd
        intro i
        rw [hw i, show k + 1 - N = k - N + 1 by omega, pow_succ']
        exact mul_dvd_mul_left _ (ih w hw' i)
      · simp [Nat.sub_eq_zero_of_le (by omega : k + 1 ≤ N)]
  let r := A.det.natAbs.factorization p
  let n := Fintype.card ι
  have hr : (p : ℤ) ^ r ∣ A.det := by
    rw [← Nat.cast_pow, Int.natCast_dvd]
    exact Nat.ordProj_dvd _ _
  have hdiv (i j : ι) : (p : ℤ) ^ (r - N) ∣ A.adjugate i j := by
    refine lift r (A.adjugate.col j) ?_ i
    intro k
    rw [← Matrix.col_mul_eq_mulVec_col, Matrix.mul_adjugate, Matrix.col_apply,
      Matrix.smul_apply, smul_eq_mul]
    exact dvd_mul_of_dvd_left hr _
  choose B hB using hdiv
  have he : A.adjugate = (p : ℤ) ^ (r - N) • Matrix.of B :=
    Matrix.ext fun i j ↦ hB i j
  have hd : (p : ℤ) ^ ((r - N) * n + r) ∣ A.det ^ n := by
    have hprod : A.det ^ n = A.adjugate.det * A.det := by
      rw [← Matrix.det_mul, Matrix.adjugate_mul, Matrix.det_smul, Matrix.det_one, mul_one]
    rw [hprod, he, Matrix.det_smul, pow_add, pow_mul]
    exact mul_dvd_mul (dvd_mul_right _ _) hr
  rw [← Nat.cast_pow, Int.natCast_dvd, Int.natAbs_pow,
    hp.pow_dvd_iff_le_factorization (pow_ne_zero _ (Int.natAbs_ne_zero.mpr hdet)),
    Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hd
  change (r - N) * n + r ≤ n * r at hd
  rw [Nat.sub_mul, Nat.mul_comm n r] at hd
  change r ≤ N * n
  omega

end ClassGroupsAndFields.CountingFields

namespace ClassGroupsAndFields.CountingFields

open NumberField Module ArithmeticJets.Newton ArithmeticJets.TraceRank
local notation "Ω" => AlgebraicClosure ℚ

/-- Uniform local bound, including primes dividing the degree. -/
theorem valuation_discr_le (K : Type) [Field K] [NumberField K]
    {p : ℕ} (hp : p.Prime) :
    (discr K).natAbs.factorization p ≤ 2 * finrank ℚ K ^ 2 := by
  have ht := trace_matrix_dvd_of_power_sums K hp (fun z ↦
    dvd_pow_of_power_sums z (AlgHom.card ℚ K Ω)
      (fun hk hkd ↦ cancel_small_factor hp hk hkd))
  have hv := det_factorization_le_of_mulVec (Algebra.traceMatrix ℤ (RingOfIntegers.basis K))
    (discr_ne_zero K) hp ht
  rw [← finrank_eq_card_basis (RingOfIntegers.basis K), RingOfIntegers.rank,
    mul_assoc, ← sq] at hv
  exact hv

/-- Bounded ramification support gives an explicit discriminant divisor. -/
theorem discr_dvd_of_support (K : Type) [Field K] [NumberField K] {m : ℕ} (hm : 0 < m)
    (h : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K → p ∣ m) :
    (discr K).natAbs ∣ m ^ (2 * finrank ℚ K ^ 2) := by
  rw [← Nat.factorization_le_iff_dvd (Int.natAbs_ne_zero.mpr (discr_ne_zero K))
    (pow_ne_zero _ hm.ne'), Nat.factorization_pow]
  intro p
  rw [Finsupp.smul_apply, smul_eq_mul]
  by_cases hn : (discr K).natAbs.factorization p = 0
  · exact hn.le.trans (Nat.zero_le _)
  have hp : p.Prime := by
    by_contra ht
    exact hn (Nat.factorization_eq_zero_of_not_prime _ ht)
  have hd := h p hp (Int.natCast_dvd.mpr (Nat.dvd_of_factorization_pos hn))
  exact (valuation_discr_le K hp).trans
    (Nat.le_mul_of_pos_right _ (hp.factorization_pos_of_dvd hm.ne' hd))

/-- Finiteness holds in every degree, independently of any counting inequality. -/
theorem finite_of_ramification_support (d m : ℕ) (hm : 0 < m) :
    {K : Subfields | finrank ℚ K.1 = d ∧
      ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m}.Finite := by
  apply (NumberField.finite_of_discr_bdd Ω (m ^ (2 * d ^ 2))).subset
  rintro K ⟨rfl, hK⟩
  have he := Nat.le_of_dvd (pow_pos hm _) (discr_dvd_of_support K.1 hm hK)
  change |discr K.1| ≤ (↑(m ^ (2 * finrank ℚ K.1 ^ 2)) : ℤ)
  rw [← Int.natCast_natAbs]
  exact Int.ofNat_le.mpr he

end ClassGroupsAndFields.CountingFields

namespace ClassGroupsAndFields

open CountingFields NumberField Module Arithmetic.Variants.ExplicitInequalities

/-- It now suffices to bound the cardinality, without any separate finiteness hypothesis. -/
theorem unramified_iff_card (C : ℕ → ℕ → ℕ) :
    Torsion.UnramifiedOutsideWith C ↔ ∀ d g m : ℕ, 0 < m →
      (({K : Subfields | finrank ℚ K.1 = d ∧
        ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m}.ncard : ℕ) : ℝ) ≤
          C d g * (m : ℝ) ^ (1 / (g + 1 : ℝ)) :=
  ⟨fun h d g m hm ↦ (h d g m hm).2,
    fun h d g m hm ↦ ⟨finite_of_ramification_support d m hm, h d g m hm⟩⟩

/-- Only the quantitative inequality for squarefree moduli needs to be established. -/
theorem unramified_iff_squarefree_card (C : ℕ → ℕ → ℕ) :
    Torsion.UnramifiedOutsideWith C ↔ ∀ d g m : ℕ, Squarefree m →
      (({K : Subfields | finrank ℚ K.1 = d ∧
        ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m}.ncard : ℕ) : ℝ) ≤
          C d g * (m : ℝ) ^ (1 / (g + 1 : ℝ)) := by
  rw [unramified_iff_card]
  refine ⟨fun h d g m hm ↦ h d g m (Nat.pos_of_ne_zero hm.ne_zero), ?_⟩
  intro h d g m hm
  let r := ∏ p ∈ m.primeFactors, p
  have hr : r ∣ m := Nat.prod_primeFactors_dvd m
  have he (p : ℕ) (hp : p.Prime) : p ∣ m ↔ p ∣ r := by
    refine ⟨fun hpm ↦ ?_, fun hpr ↦ hpr.trans hr⟩
    exact Finset.dvd_prod_of_mem (fun i ↦ i) (Nat.mem_primeFactors.mpr ⟨hp, hpm, hm.ne'⟩)
  have heq : {K : Subfields | finrank ℚ K.1 = d ∧
      ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m} =
      {K : Subfields | finrank ℚ K.1 = d ∧
      ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ r} := by
    ext K
    exact and_congr_right fun _ ↦ forall_congr' fun p ↦ forall_congr' fun hp ↦
      forall_congr' fun _ ↦ he p hp
  rw [heq]
  exact (h d g r (Nat.squarefree_prod_primeFactors m)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
      (Nat.cast_le.mpr (Nat.le_of_dvd hm hr)) (by positivity)) (by positivity))

end ClassGroupsAndFields
