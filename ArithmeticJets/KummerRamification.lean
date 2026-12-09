module

public import ArithmeticJets.LocalIndex
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-!
# Ramification in radical extensions

Away from the discriminant, the reduced trace form separates embeddings.
At primes away from the exponent, local generators then separate the images
of an integral radical, even if the radical itself has zero residue.
-/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ClassGroupsAndFields.CountingFields

open NumberField Module ArithmeticJets.TraceRank
local notation "Ω" => AlgebraicClosure ℚ

/-- Distinct embeddings have distinct rows at any prime away from the discriminant. -/
theorem reducedRows_injective_of_not_dvd_discr (K : Type) [Field K] [NumberField K]
    {p : ℕ} (hp : p.Prime) (hd : ¬ (p : ℤ) ∣ discr K)
    (Q : Ideal (𝓞 Ω)) [Q.IsMaximal] [Q.LiesOver (Ideal.span {(p : ℤ)})] :
    Function.Injective (reducedRows K (Ideal.Quotient.mk Q)).row := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let A := Algebra.traceMatrix ℤ (RingOfIntegers.basis K)
  have hdet : (A.map (algebraMap ℤ (ZMod p))).det ≠ 0 := by
    change ((algebraMap ℤ (ZMod p)).mapMatrix A).det ≠ 0
    rw [← RingHom.map_det, eq_intCast, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hd
  have hr := trace_rank_le_mod_prime K p Q
  rw [Matrix.rank_of_det_ne_zero hdet, ← finrank_eq_card_basis (RingOfIntegers.basis K),
    RingOfIntegers.rank] at hr
  rw [← Set.injOn_univ]
  refine Set.injOn_of_ncard_image_eq ?_ Set.finite_univ
  refine le_antisymm (Set.ncard_image_le (Set.finite_univ)) ?_
  rw [Set.image_univ, Set.ncard_univ]
  exact (card_algHom_le_finrank ℚ K Ω).trans hr

/-- Congruence on all algebraic integers implies equality of the two embeddings. -/
theorem embeddings_eq_of_not_dvd_discr {K E : Type} [Field K] [NumberField K]
    [Field E] [NumberField E] {p : ℕ} (hp : p.Prime) (hd : ¬ (p : ℤ) ∣ discr K)
    (P : Ideal (𝓞 E)) [P.IsPrime] [P.LiesOver (Ideal.span {(p : ℤ)})]
    (φ ψ : K →ₐ[ℚ] E) (h : ∀ x : 𝓞 K, RingOfIntegers.mapRingHom φ.toRingHom x -
      RingOfIntegers.mapRingHom ψ.toRingHom x ∈ P) : φ = ψ := by
  have : (Ideal.span {(p : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible
  have := Ideal.IsMaximal.of_liesOver_isMaximal P (Ideal.span {(p : ℤ)})
  let ι : E →ₐ[ℚ] Ω := IsAlgClosed.lift
  let : Algebra E Ω := ι.toRingHom.toAlgebra
  have : IsScalarTower ℚ E Ω := IsScalarTower.of_algHom ι
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 Ω) P
  have : Q.LiesOver (Ideal.span {(p : ℤ)}) := Ideal.LiesOver.trans Q P _
  have he : ι.comp φ = ι.comp ψ := by
    apply reducedRows_injective_of_not_dvd_discr K hp hd Q
    funext i
    apply Ideal.Quotient.eq.mpr
    have hm := (Ideal.mem_of_liesOver Q P _).mp (h (RingOfIntegers.basis K i))
    rw [map_sub] at hm
    exact hm
  exact AlgHom.ext fun x ↦ ι.injective (DFunLike.congr_fun he x)

end ClassGroupsAndFields.CountingFields

namespace ArithmeticJets.Kummer

/-- Two congruent roots coincide when the residue of the root and the exponent are nonzero. -/
theorem eq_of_pow_eq_of_sub_mem {R : Type*} [CommRing R] [IsDomain R]
    (P : Ideal R) [P.IsPrime] {u v : R} {l : ℕ} (hl : (l : R) ∉ P) (hu : u ∉ P)
    (huv : u - v ∈ P) (he : u ^ l = v ^ l) : u = v := by
  have h := (geom_sum₂_mul u v l).trans (sub_eq_zero.mpr he)
  apply sub_eq_zero.mp
  refine (mul_eq_zero.mp h).resolve_left fun hs ↦ ?_
  have hq := congrArg (Ideal.Quotient.mk P) hs
  rw [RingHom.map_geom_sum₂, ← Ideal.Quotient.eq.mpr huv, geom_sum₂_self,
    ← map_natCast (Ideal.Quotient.mk P), map_zero] at hq
  exact mul_ne_zero (Ideal.Quotient.eq_zero_iff_mem.not.mpr hl)
    (pow_ne_zero _ (Ideal.Quotient.eq_zero_iff_mem.not.mpr hu)) hq

end ArithmeticJets.Kummer

namespace ArithmeticJets.Kummer

open NumberField
open scoped nonZeroDivisors

variable {K L : Type*} [Field K] [Field L] [NumberField L] [Algebra K L]

/-- Adjoining a root of a generator of an ideal power principalizes the ideal. -/
theorem map_eq_span_of_radical {l : ℕ} (hl : 0 < l) {I : Ideal (𝓞 K)}
    {x : 𝓞 K} (hI : I ^ l = Ideal.span {x})
    {a : 𝓞 L} (ha : a ^ l = algebraMap (𝓞 K) (𝓞 L) x) :
    I.map (algebraMap (𝓞 K) (𝓞 L)) = Ideal.span {a} := by
  have hpow : I.map (algebraMap (𝓞 K) (𝓞 L)) ^ l = Ideal.span {a} ^ l := by
    rw [← Ideal.map_pow, hI, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_pow, ha]
  apply le_antisymm
  · exact Ideal.dvd_iff_le.mp
      ((UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd hl.ne').mp (dvd_of_eq hpow.symm))
  · exact Ideal.dvd_iff_le.mp
      ((UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd hl.ne').mp (dvd_of_eq hpow))

/-- At each prime of the extension some base ideal element is a local generator. -/
theorem exists_local_generator {l : ℕ} (hl : 0 < l) {I : (Ideal (𝓞 K))⁰}
    {x : 𝓞 K} (hI : (I : Ideal (𝓞 K)) ^ l = Ideal.span {x})
    {a : 𝓞 L} (ha : a ^ l = algebraMap (𝓞 K) (𝓞 L) x)
    (P : Ideal (𝓞 L)) [hP : P.IsPrime] :
    ∃ c ∈ (I : Ideal (𝓞 K)), ∃ u : 𝓞 L, u ∉ P ∧
      algebraMap (𝓞 K) (𝓞 L) c = a * u := by
  have hmap := map_eq_span_of_radical hl hI ha
  have ha0 : a ≠ 0 := by
    intro hz
    have hn : (I : Ideal (𝓞 K)) ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp I.property
    exact Ideal.map_ne_bot_of_ne_bot hn (hmap.trans (by simp [hz]))
  by_contra h
  have hle : (I : Ideal (𝓞 K)).map (algebraMap (𝓞 K) (𝓞 L)) ≤ Ideal.span {a} * P := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro c hc
    have hm := Ideal.mem_map_of_mem (algebraMap (𝓞 K) (𝓞 L)) hc
    rw [hmap, Ideal.mem_span_singleton] at hm
    obtain ⟨u, hu⟩ := hm
    refine Ideal.mem_comap.mpr (Ideal.mem_span_singleton_mul.mpr ⟨u, ?_, hu.symm⟩)
    exact by_contra fun huP ↦ h ⟨c, hc, u, huP, hu⟩
  rw [hmap] at hle
  have hmem : a ∈ Ideal.span {a} * P := hle (Ideal.subset_span (by simp))
  obtain ⟨u, hu, he⟩ := Ideal.mem_span_singleton_mul.mp hmem
  have heq : u = 1 := mul_left_cancel₀ ha0 (he.trans (mul_one a).symm)
  exact hP.one_notMem (heq ▸ hu)

end ArithmeticJets.Kummer

namespace ArithmeticJets.Kummer

open NumberField IntermediateField ClassGroupsAndFields.CountingFields
open scoped nonZeroDivisors
local notation "Ω" => AlgebraicClosure ℚ

variable {K L : Type} [Field K] [Field L] [NumberField L] [Algebra K L]

/-- At primes away from the exponent, embeddings that agree on the base and
are congruent on integers agree on the radical, even if it reduces to zero. -/
theorem radical_eq_of_congr {l : ℕ} (hl : 0 < l) {I : (Ideal (𝓞 K))⁰}
    {x : 𝓞 K} (hI : (I : Ideal (𝓞 K)) ^ l = Ideal.span {x})
    {a : 𝓞 L} (ha : a ^ l = algebraMap (𝓞 K) (𝓞 L) x)
    (Q : Ideal (𝓞 Ω)) [Q.IsMaximal] (hlQ : (l : 𝓞 Ω) ∉ Q)
    (φ ψ : L →ₐ[ℚ] Ω)
    (he : ∀ c : K, φ (algebraMap K L c) = ψ (algebraMap K L c))
    (h : ∀ z : 𝓞 L, RingOfIntegers.mapRingHom φ.toRingHom z -
      RingOfIntegers.mapRingHom ψ.toRingHom z ∈ Q) : φ a = ψ a := by
  let f := RingOfIntegers.mapRingHom φ.toRingHom
  let g := RingOfIntegers.mapRingHom ψ.toRingHom
  have he' (c : 𝓞 K) : f (algebraMap (𝓞 K) (𝓞 L) c) =
      g (algebraMap (𝓞 K) (𝓞 L) c) := RingOfIntegers.ext (he c)
  obtain ⟨c, _, u, hu, hc⟩ := exists_local_generator hl hI ha (Q.comap f)
  have hc' := he' c
  rw [hc, map_mul, map_mul] at hc'
  have hu' : f u ∉ Q := hu
  have hf : f u ≠ 0 := fun h0 ↦ hu' (h0.symm ▸ Q.zero_mem)
  have hax : f a ^ l = g a ^ l := by rw [← map_pow, ← map_pow, ha, he']
  have ha0 : f a ≠ 0 := by
    intro hz
    have hz' : a = 0 := by
      apply RingOfIntegers.ext
      exact φ.injective ((congrArg (fun y : 𝓞 Ω ↦ (y : Ω)) hz).trans (map_zero φ).symm)
    have hm := map_eq_span_of_radical hl hI ha
    have hn : (I : Ideal (𝓞 K)) ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp I.property
    exact Ideal.map_ne_bot_of_ne_bot hn (hm.trans (by simp [hz']))
  have huu : f u = g u := by
    apply eq_of_pow_eq_of_sub_mem Q hlQ hu' (h u)
    apply mul_left_cancel₀ (pow_ne_zero l ha0)
    rw [← mul_pow, hc', mul_pow, hax]
  rw [← huu] at hc'
  exact congrArg (fun z : 𝓞 Ω ↦ (z : Ω)) (mul_right_cancel₀ hf hc')

variable [NumberField K] [IsScalarTower ℚ K L]

/-- Adjoining a root of a generator of an ideal power adds ramification only
at primes dividing the exponent. -/
theorem prime_dvd_discr_radical {l : ℕ} (hl : 0 < l) {I : (Ideal (𝓞 K))⁰}
    {x : 𝓞 K} (hI : (I : Ideal (𝓞 K)) ^ l = Ideal.span {x})
    {a : 𝓞 L} (ha : a ^ l = algebraMap (𝓞 K) (𝓞 L) x)
    (hgen : adjoin K ({(a : L)} : Set L) = ⊤)
    {p : ℕ} (hp : p.Prime) (hd : (p : ℤ) ∣ discr L) :
    p ∣ l * (discr K).natAbs := by
  by_contra hn
  have hK : ¬ (p : ℤ) ∣ discr K :=
    fun h ↦ hn (dvd_mul_of_dvd_right (Int.natCast_dvd.mp h) _)
  obtain ⟨Q, hQ, hQp, σ, hσ, hin⟩ := exists_inertia_on_embeddings L hp hd
  have hlQ : (l : 𝓞 Ω) ∉ Q := by
    intro hm
    have hmem : (l : ℤ) ∈ Ideal.span {(p : ℤ)} :=
      (Ideal.mem_of_liesOver Q _ _).mpr (by simpa using hm)
    exact hn (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mp
      (Ideal.mem_span_singleton.mp hmem)) _)
  apply hσ
  apply Equiv.ext
  intro ψ
  let φ := σ.toAlgHom.comp ψ
  change φ = ψ
  let ι := IsScalarTower.toAlgHom ℚ K L
  have he : φ.comp ι = ψ.comp ι := by
    apply reducedRows_injective_of_not_dvd_discr K hp hK Q
    funext i
    exact Ideal.Quotient.eq.mpr (hin ψ (algebraMap (𝓞 K) (𝓞 L) (RingOfIntegers.basis K i)))
  have hb (c : K) : φ (algebraMap K L c) = ψ (algebraMap K L c) :=
    DFunLike.congr_fun he c
  have ha' := radical_eq_of_congr hl hI ha Q hlQ φ ψ hb (hin ψ)
  ext z
  have hz : z ∈ adjoin K ({(a : L)} : Set L) := by rw [hgen]; exact mem_top
  exact adjoin_induction K (motive := fun y _ ↦ φ y = ψ y)
    (fun y hy ↦ (Set.mem_singleton_iff.mp hy).symm ▸ ha') hb
    (fun _ _ _ _ hx hy ↦ by rw [map_add, map_add, hx, hy])
    (fun _ _ hx ↦ by rw [map_inv₀, map_inv₀, hx])
    (fun _ _ _ _ hx hy ↦ by rw [map_mul, map_mul, hx, hy]) hz

end ArithmeticJets.Kummer
