module

public import Mathlib.Data.Set.Card.Arithmetic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.RingTheory.RootsOfUnity.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-!
# Bounding the number of torsion classes realized in a fixed extension

If an ideal power has generator x with an ℓ-th root a in L, the ratios φ(a)/a are
roots of unity. Equal lists of ratios force the quotient of the roots to descend to
the base field, which identifies the ideal classes. The count works without a Galois
hypothesis on L and without assuming that it contains the roots of unity.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ArithmeticJets.Kummer

/-- An element with the same image under every base-field embedding descends to the base. -/
theorem descend_of_embeddings (K Ω : Type) {L : Type} [Field K] [Field L] [Field Ω]
    [Algebra K L] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] [IsAlgClosed Ω]
    (z : L) (h : ∀ φ : L →ₐ[K] Ω, φ z = algebraMap L Ω z) :
    ∃ k : K, algebraMap K L k = z := by
  have hr : (minpoly K z).rootSet Ω = {algebraMap L Ω z} := by
    rw [← (Algebra.IsAlgebraic.of_finite K L).range_eval_eq_rootSet_minpoly Ω z]
    ext y
    rw [Set.mem_singleton_iff]
    exact ⟨fun ⟨φ, he⟩ ↦ he.symm.trans (h φ), fun hy ↦ ⟨IsScalarTower.toAlgHom K L Ω, hy.symm⟩⟩
  apply minpoly.natDegree_eq_one_iff.mp
  rw [← Polynomial.card_rootSet_eq_natDegree (K := Ω) (Algebra.IsSeparable.isSeparable K z)
    (IsAlgClosed.splits _), ← Nat.card_eq_fintype_card, hr]
  simp

/-- Distinct classes cannot give the same list of embedding ratios.
No assumption that the extension is normal or contains the roots of unity is needed. -/
theorem card_le_of_radicals (K Ω : Type) {L ι : Type} [Field K] [Field L] [Field Ω]
    [Algebra K L] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] [IsAlgClosed Ω]
    {l : ℕ} (hl : 0 < l) (x : ι → K) (a : ι → L) (ha : ∀ i, a i ≠ 0)
    (hpow : ∀ i, a i ^ l = algebraMap K L (x i))
    (hsep : ∀ i j (k : K), x i = k ^ l * x j → i = j) :
    Nat.card ι ≤ l ^ Module.finrank K L := by
  have : NeZero l := ⟨hl.ne'⟩
  let e := algebraMap L Ω
  have he (i : ι) : e (a i) ≠ 0 := (map_ne_zero e).mpr (ha i)
  have hroot (i : ι) (φ : L →ₐ[K] Ω) : (φ (a i) / e (a i)) ^ l = 1 := by
    rw [div_pow, ← map_pow, ← map_pow, hpow, φ.commutes]
    have hne := pow_ne_zero l (he i)
    rw [← map_pow, hpow] at hne
    rw [show e (algebraMap K L (x i)) = algebraMap K Ω (x i) from
      (IsScalarTower.algebraMap_apply K L Ω _).symm] at hne ⊢
    exact div_self hne
  let ratios : ι → (L →ₐ[K] Ω) → rootsOfUnity l Ω :=
    fun i φ ↦ rootsOfUnity.mkOfPowEq _ (hroot i φ)
  have hinj : Function.Injective ratios := by
    intro i j hij
    have hfixed : ∀ φ : L →ₐ[K] Ω, φ (a i / a j) = e (a i / a j) := by
      intro φ
      have h : φ (a i) / e (a i) = φ (a j) / e (a j) :=
        congrArg (fun u : rootsOfUnity l Ω ↦ (u.val : Ω)) (congrFun hij φ)
      rw [map_div₀, map_div₀, div_eq_div_iff ((map_ne_zero φ).mpr (ha j)) (he j)]
      exact ((div_eq_div_iff (he i) (he j)).mp h).trans (mul_comm _ _)
    obtain ⟨k, hk⟩ := descend_of_embeddings K Ω (a i / a j) hfixed
    apply hsep i j k
    apply (algebraMap K L).injective
    rw [map_mul, map_pow, hk, ← hpow, ← hpow, div_pow, div_mul_cancel₀ _ (pow_ne_zero l (ha j))]
  refine (Nat.card_le_card_of_injective ratios hinj).trans ?_
  rw [Nat.card_fun]
  exact (Nat.pow_le_pow_left (card_rootsOfUnity Ω l) _).trans
    (Nat.pow_le_pow_right hl (card_algHom_le_finrank K L Ω))

open NumberField
open scoped nonZeroDivisors

/-- If generators of the same positive powers of two ideals differ by a field power
of that exponent, then the ideals represent the same class. -/
theorem mk0_eq_of_kummer {K : Type*} [Field K] [NumberField K] {l : ℕ} (hl : 0 < l)
    {I J : (Ideal (𝓞 K))⁰} {x y : 𝓞 K}
    (hI : (I : Ideal (𝓞 K)) ^ l = Ideal.span {x})
    (hJ : (J : Ideal (𝓞 K)) ^ l = Ideal.span {y})
    {k : K} (hxy : (x : K) = k ^ l * (y : K)) : ClassGroup.mk0 I = ClassGroup.mk0 J := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (𝓞 K) k
  have hb' : algebraMap (𝓞 K) K b ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  have h : b ^ l * x = a ^ l * y := by
    apply IsFractionRing.injective (𝓞 K) K
    rw [map_mul, map_mul, map_pow, map_pow, mul_comm _ (algebraMap (𝓞 K) K x)]
    rw [div_pow, div_mul_eq_mul_div] at hxy
    exact (eq_div_iff (pow_ne_zero l hb')).mp hxy
  have hpow : (Ideal.span {b} * (I : Ideal (𝓞 K))) ^ l =
      (Ideal.span {a} * (J : Ideal (𝓞 K))) ^ l := by
    rw [mul_pow, mul_pow, hI, hJ, Ideal.span_singleton_pow, Ideal.span_singleton_pow,
      Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_mul_span_singleton, h]
  have ha : a ≠ 0 := by
    rintro rfl
    have hne : (I : Ideal (𝓞 K)) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp I.property
    have hb0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
    have hx : x = 0 := (mul_eq_zero.mp (h.trans (by simp [hl.ne']))).resolve_left
      (pow_ne_zero l hb0)
    exact pow_ne_zero l hne (hI.trans (by simp [hx]))
  refine ClassGroup.mk0_eq_mk0_iff.mpr ⟨b, a, mem_nonZeroDivisors_iff_ne_zero.mp hb, ha, ?_⟩
  apply le_antisymm
  · exact Ideal.dvd_iff_le.mp
      ((UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd hl.ne').mp (dvd_of_eq hpow.symm))
  · exact Ideal.dvd_iff_le.mp
      ((UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd hl.ne').mp (dvd_of_eq hpow))

open IntermediateField Polynomial

/-- Adjoin a single radical in an algebraically closed overfield, with the degree
bounded by the exponent. -/
theorem exists_adjoin_radical {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    {l : ℕ} (hl : 0 < l) (x : K) :
    ∃ L : IntermediateField K Ω, FiniteDimensional K L ∧ Module.finrank K L ≤ l ∧
      ∃ a : L, a ^ l = algebraMap K L x ∧ adjoin K ({(a : Ω)} : Set Ω) = L := by
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K Ω x) hl
  have he : aeval y (X ^ l - C x) = 0 := by simp [hy]
  have hi : IsIntegral K y := ⟨_, monic_X_pow_sub_C x hl.ne', he⟩
  refine ⟨K⟮y⟯, adjoin.finiteDimensional hi, ?_, AdjoinSimple.gen K y, ?_, rfl⟩
  · rw [adjoin.finrank hi]
    simpa only [natDegree_X_pow_sub_C] using
      natDegree_le_of_dvd (minpoly.dvd K y he) (X_pow_sub_C_ne_zero hl x)
  · apply Subtype.ext
    exact hy

variable {K : Type} [Field K] [NumberField K]

/-- Classes for which a generator of an ideal power admits an ℓ-th root in L. -/
def realizedClasses (K L : Type) [Field K] [NumberField K] [Field L] [Algebra K L]
    (l : ℕ) : Set (ClassGroup (𝓞 K)) :=
  {c | ∃ (I : (Ideal (𝓞 K))⁰) (x : 𝓞 K) (a : L), ClassGroup.mk0 I = c ∧
    (I : Ideal (𝓞 K)) ^ l = Ideal.span {x} ∧ a ^ l = algebraMap K L (x : K)}

/-- Realizing a class by an ℓ-th root forces the class to be ℓ-torsion. -/
theorem pow_eq_one_of_realized {L : Type} [Field L] [Algebra K L] {l : ℕ}
    {c : ClassGroup (𝓞 K)} (hc : c ∈ realizedClasses K L l) : c ^ l = 1 := by
  obtain ⟨I, x, _, rfl, hI, _⟩ := hc
  rw [← map_pow]
  exact (ClassGroup.mk0_eq_one_iff (pow_mem I.property l)).mpr ⟨⟨x, hI⟩⟩

/-- The number of classes realized in a fixed extension is bounded by ℓ^[L:K]. -/
theorem card_realizedClasses_le (K L : Type) [Field K] [NumberField K] [Field L]
    [Algebra K L] [FiniteDimensional K L] {l : ℕ} (hl : 0 < l) :
    (realizedClasses K L l).ncard ≤ l ^ Module.finrank K L := by
  let S := realizedClasses K L l
  have hw (c : S) : ∃ (I : (Ideal (𝓞 K))⁰) (x : 𝓞 K) (a : L), ClassGroup.mk0 I = c.val ∧
      (I : Ideal (𝓞 K)) ^ l = Ideal.span {x} ∧ a ^ l = algebraMap K L (x : K) := c.property
  choose I x a hc hI ha using hw
  have hne (c : S) : a c ≠ 0 := by
    intro h
    have hz := ha c
    rw [h, zero_pow hl.ne', eq_comm, map_eq_zero] at hz
    have hx : x c = 0 := RingOfIntegers.coe_injective hz
    have hn := mem_nonZeroDivisors_iff_ne_zero.mp (I c).property
    exact pow_ne_zero l hn ((hI c).trans (by simp [hx]))
  let φ : L →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  let : Algebra L (AlgebraicClosure K) := φ.toRingHom.toAlgebra
  have : IsScalarTower K L (AlgebraicClosure K) := IsScalarTower.of_algHom φ
  rw [← Nat.card_coe_set_eq]
  refine card_le_of_radicals K (AlgebraicClosure K) hl (fun c : S ↦ (x c : K)) a hne ha ?_
  intro c d k he
  exact Subtype.ext ((hc c).symm.trans ((mk0_eq_of_kummer hl (hI c) (hI d) he).trans (hc d)))

/-- Every torsion class is realized over a simple extension of degree at most ℓ. -/
theorem exists_realizing_extension (Ω : Type) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    {l : ℕ} (hl : 0 < l) {c : ClassGroup (𝓞 K)} (hc : c ^ l = 1) :
    ∃ L : IntermediateField K Ω, FiniteDimensional K L ∧ Module.finrank K L ≤ l ∧
      c ∈ realizedClasses K L l := by
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective c
  rw [← map_pow] at hc
  have hp := (ClassGroup.mk0_eq_one_iff (pow_mem I.property l)).mp hc
  obtain ⟨x, hx⟩ := hp.principal
  obtain ⟨L, hfin, hdeg, a, ha, _⟩ := exists_adjoin_radical (Ω := Ω) hl (x : K)
  exact ⟨L, hfin, hdeg, I, x, a, rfl, hx, ha⟩

/-- Count torsion classes using any finite family of small extensions realizing them. -/
theorem torsion_le_of_cover {Ω : Type} [Field Ω] [Algebra K Ω] {l : ℕ} (hl : 0 < l)
    (F : Finset (IntermediateField K Ω))
    (hdeg : ∀ L ∈ F, FiniteDimensional K L ∧ Module.finrank K L ≤ l)
    (hcov : ∀ c : ClassGroup (𝓞 K), c ^ l = 1 → ∃ L ∈ F, c ∈ realizedClasses K L l) :
    Nat.card {c : ClassGroup (𝓞 K) // c ^ l = 1} ≤ F.card * l ^ l := by
  let S := {c : ClassGroup (𝓞 K) | c ^ l = 1}
  let T (L : IntermediateField K Ω) := realizedClasses K L l
  have hs : S ⊆ ⋃ L ∈ F, T L := by
    intro c h
    obtain ⟨L, hL, hc⟩ := hcov c h
    exact Set.mem_iUnion₂.mpr ⟨L, hL, hc⟩
  calc
    S.ncard ≤ ∑ L ∈ F, (T L).ncard :=
      (Set.ncard_le_ncard hs).trans (F.set_ncard_biUnion_le T)
    _ ≤ ∑ _L ∈ F, l ^ l := by
      apply Finset.sum_le_sum
      intro L hL
      obtain ⟨hfin, hd⟩ := hdeg L hL
      exact (card_realizedClasses_le K L hl).trans (Nat.pow_le_pow_right hl hd)
    _ = _ := by rw [Finset.sum_const, smul_eq_mul]

end ArithmeticJets.Kummer
