module

public import ArithmeticJets.ArtinFactors
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.NumberTheory.RamificationInertia.Galois

/-!
# Primes as Frobenius cycles

For a Galois extension and an intermediate field, the primes above a given prime of
the base label the decomposition orbits on cosets. Passing to inertia orbits turns
these into cycles of a single arithmetic Frobenius lift, including at ramified primes.
-/

@[expose] public section

namespace ArithmeticJets.ArtinFactors

open MulAction NumberField
open scoped Pointwise

section Orbits

variable {G X : Type} [Group G] [MulAction G X] [Finite X]

/-- Passing to inertia orbits converts decomposition orbits to cycles of the lift. -/
theorem sameCycle_iff_decomposition {I D : Subgroup G} (hi : I ≤ D) {σ : G}
    (hs : σ ∈ D) (hgen : ∀ g ∈ D, ∃ n : ℕ, ∃ i ∈ I, i * σ ^ n = g)
    (τ : Equiv.Perm (orbitRel.Quotient I X))
    (hτ : ∀ x : X, τ (Quotient.mk _ x) = Quotient.mk _ (σ • x)) (x y : X) :
    τ.SameCycle (Quotient.mk _ x) (Quotient.mk _ y) ↔ ∃ d ∈ D, d • x = y := by
  have hp (n : ℕ) : (τ ^ n) (Quotient.mk _ x) = Quotient.mk _ ((σ ^ n) • x) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hτ, pow_succ', mul_smul]
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    rw [hp] at hn
    obtain ⟨i, hi'⟩ := Quotient.exact hn.symm
    exact ⟨i.val * σ ^ n, D.mul_mem (hi i.property) (D.pow_mem hs n), by
      rw [mul_smul]
      exact hi'⟩
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨n, i, hi', rfl⟩ := hgen d hd
    refine ⟨n, ?_⟩
    rw [zpow_natCast, hp, mul_smul]
    symm
    exact Quotient.sound ⟨(⟨i, hi'⟩ : I), rfl⟩

end Orbits

attribute [local instance] Ideal.Quotient.field in
/-- Each element of the decomposition group is an inertia element times a Frobenius power. -/
theorem stabilizer_eq_inertia_mul_pow {R S G : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Group G] [MulSemiringAction G S] [SMulCommClass G R S] {Q : Ideal S} [Q.IsPrime]
    [Finite (S ⧸ Q)] {σ : G} (hσ : IsArithFrobAt R σ Q) {g : G}
    (hg : g ∈ MulAction.stabilizer G Q) :
    ∃ n : ℕ, ∃ i ∈ Q.inertia G, i * σ ^ n = g := by
  let P := Q.under R
  have : Finite (R ⧸ P) := hσ.finite_quotient
  have : P.IsMaximal := Ideal.Quotient.maximal_of_isField _ (Finite.isField_of_domain (R ⧸ P))
  have : Q.IsMaximal := Ideal.Quotient.maximal_of_isField _ (Finite.isField_of_domain (S ⧸ Q))
  let := Fintype.ofFinite (R ⧸ P)
  let φ := Ideal.Quotient.stabilizerHom Q P G
  let s : MulAction.stabilizer G Q := ⟨σ, hσ.mem_stabilizer⟩
  let t : MulAction.stabilizer G Q := ⟨g, hg⟩
  have hs : φ s = FiniteField.frobeniusAlgEquivOfAlgebraic (R ⧸ P) (S ⧸ Q) := by
    ext x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, ← Nat.card_eq_fintype_card]
    exact hσ.mk_apply y
  obtain ⟨n, hn⟩ :=
    (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow (R ⧸ P) (S ⧸ Q)).2 (φ t)
  dsimp only at hn
  have hk : t * (s ^ n.val)⁻¹ ∈ φ.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, map_pow, hs, hn, mul_inv_cancel]
  rw [show φ.ker = _ from Ideal.Quotient.ker_stabilizerHom Q P G] at hk
  exact ⟨n, (t * (s ^ n.val)⁻¹).val, Ideal.coe_mem_inertia.mpr hk,
    inv_mul_cancel_right g (σ ^ n.val)⟩

open IsDedekindDomain

/-- An arithmetic Frobenius lift generates the decomposition group modulo inertia. -/
theorem IsFrobeniusAt.exists_inertia_mul_pow {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L] {v : HeightOneSpectrum (𝓞 K)}
    {Q : Ideal (𝓞 L)} [Q.IsPrime] {σ : L ≃ₐ[K] L} (hσ : IsFrobeniusAt v σ Q)
    (hq : Q.comap (algebraMap (𝓞 K) (𝓞 L)) = v.asIdeal)
    {g : L ≃ₐ[K] L} (hg : g ∈ MulAction.stabilizer (L ≃ₐ[K] L) Q) :
    ∃ n : ℕ, ∃ i ∈ Q.inertia (L ≃ₐ[K] L), i * σ ^ n = g := by
  have : Q.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := 𝓞 K) Q
    (by rw [Ideal.under, hq]; infer_instance)
  have hs : IsArithFrobAt (𝓞 K) σ Q := by
    intro x
    rw [Ideal.under, hq]
    exact hσ x
  exact stabilizer_eq_inertia_mul_pow hs hg

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

/-- Two conjugate primes contract equally precisely on the same double coset. -/
theorem under_inv_smul_eq_iff (M : IntermediateField K L) (Q : Ideal (𝓞 L)) [Q.IsPrime]
    (g h : L ≃ₐ[K] L) :
    (g⁻¹ • Q).under (𝓞 M) = (h⁻¹ • Q).under (𝓞 M) ↔
      ∃ d ∈ stabilizer (L ≃ₐ[K] L) Q, ∃ t ∈ M.fixingSubgroup, d * g = h * t := by
  constructor
  · intro he
    obtain ⟨t, ht⟩ := Algebra.IsInvariant.exists_smul_of_under_eq
      (𝓞 M) (𝓞 L) (L ≃ₐ[M] L) (g⁻¹ • Q) (h⁻¹ • Q) he
    let u := M.fixingSubgroupEquiv.symm t
    change h⁻¹ • Q = u.val • (g⁻¹ • Q) at ht
    refine ⟨h * u.val * g⁻¹, mem_stabilizer_iff.mpr ?_, u.val, u.property, inv_mul_cancel_right _ _⟩
    rw [mul_smul, mul_smul, ← ht, smul_inv_smul]
  · rintro ⟨d, hd, t, ht, he⟩
    have hact : t • (g⁻¹ • Q) = h⁻¹ • Q := by
      rw [eq_inv_smul_iff, ← mul_smul, ← he, mul_smul, smul_inv_smul]
      exact mem_stabilizer_iff.mp hd
    rw [← hact]
    exact (Ideal.under_smul (𝓞 M) (g⁻¹ • Q) (M.fixingSubgroupEquiv ⟨t, ht⟩)).symm

/-- Contract the translate by the inverse of a coset representative to the intermediate field. -/
noncomputable def primeOfCoset (M : IntermediateField K L) (Q : Ideal (𝓞 L)) [Q.IsPrime] :
    ((L ≃ₐ[K] L) ⧸ M.fixingSubgroup) → (Q.under (𝓞 K)).primesOver (𝓞 M) :=
  Quotient.lift (fun g : L ≃ₐ[K] L ↦
    ⟨(g⁻¹ • Q).under (𝓞 M), inferInstance, ⟨by
      rw [Ideal.under_under, Ideal.under_smul]⟩⟩) (by
    intro g h hgh
    have hh : (g : (L ≃ₐ[K] L) ⧸ M.fixingSubgroup) = h := Quotient.sound hgh
    exact Subtype.ext ((under_inv_smul_eq_iff M Q g h).mpr
      ⟨1, Subgroup.one_mem _, h⁻¹ * g, QuotientGroup.eq.mp hh.symm, by simp⟩))

/-- The prime attached to a representative is the contraction of the inverse translate. -/
theorem primeOfCoset_mk (M : IntermediateField K L) (Q : Ideal (𝓞 L)) [Q.IsPrime]
    (g : L ≃ₐ[K] L) :
    (primeOfCoset M Q (QuotientGroup.mk g)).val = (g⁻¹ • Q).under (𝓞 M) := rfl

/-- Lift a prime to the top field, then move the chosen prime to that lift. -/
theorem primeOfCoset_surjective (M : IntermediateField K L) (Q : Ideal (𝓞 L)) [Q.IsPrime] :
    Function.Surjective (primeOfCoset M Q) := by
  intro P
  obtain ⟨R⟩ : Nonempty (P.val.primesOver (𝓞 L)) := inferInstance
  have hRq : Q.under (𝓞 K) = R.val.under (𝓞 K) := by
    exact P.property.2.over.trans ((congrArg (Ideal.under (𝓞 K)) R.property.2.over).trans
      (Ideal.under_under _))
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq
    (𝓞 K) (𝓞 L) (L ≃ₐ[K] L) Q R.val hRq
  refine ⟨QuotientGroup.mk g⁻¹, Subtype.ext ?_⟩
  rw [primeOfCoset_mk, inv_inv, ← hg]
  exact R.property.2.over.symm

/-- The fibers are precisely the decomposition orbits. -/
theorem primeOfCoset_eq_iff (M : IntermediateField K L) (Q : Ideal (𝓞 L)) [Q.IsPrime]
    (x y : (L ≃ₐ[K] L) ⧸ M.fixingSubgroup) :
    primeOfCoset M Q x = primeOfCoset M Q y ↔
      ∃ d ∈ stabilizer (L ≃ₐ[K] L) Q, d • x = y := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective y
  rw [Subtype.ext_iff, primeOfCoset_mk, primeOfCoset_mk, under_inv_smul_eq_iff]
  constructor
  · rintro ⟨d, hd, t, ht, hdt⟩
    refine ⟨d, hd, ?_⟩
    change (↑(d * g) : (L ≃ₐ[K] L) ⧸ M.fixingSubgroup) = h
    rw [hdt, QuotientGroup.mk_mul_of_mem _ ht]
  · rintro ⟨d, hd, he⟩
    change (↑(d * g) : (L ≃ₐ[K] L) ⧸ M.fixingSubgroup) = h at he
    exact ⟨d, hd, h⁻¹ * (d * g), QuotientGroup.eq.mp he.symm, (mul_inv_cancel_left h _).symm⟩

/-- Cosets modulo the fixing subgroup, then modulo inertia at the chosen prime. -/
abbrev InertiaCosets (M : IntermediateField K L) (Q : Ideal (𝓞 L)) :=
  orbitRel.Quotient (Q.inertia (L ≃ₐ[K] L)) ((L ≃ₐ[K] L) ⧸ M.fixingSubgroup)

/-- Inertia acts inside the fibers of the prime label. -/
noncomputable def primeOfInertia (M : IntermediateField K L) (Q : Ideal (𝓞 L)) [Q.IsPrime] :
    InertiaCosets M Q → (Q.under (𝓞 K)).primesOver (𝓞 M) :=
  Quotient.lift (primeOfCoset M Q) (by
    rintro x y ⟨i, rfl⟩
    symm
    exact (primeOfCoset_eq_iff M Q _ _).mpr
      ⟨i.val, Ideal.inertia_le_stabilizer Q i.property, rfl⟩)

/-- Each prime of the intermediate field has a representative in the inertia quotient. -/
theorem primeOfInertia_surjective (M : IntermediateField K L) (Q : Ideal (𝓞 L)) [Q.IsPrime] :
    Function.Surjective (primeOfInertia M Q) := by
  intro P
  obtain ⟨x, rfl⟩ := primeOfCoset_surjective M Q P
  exact ⟨Quotient.mk _ x, rfl⟩

/-- Two inertia orbits have the same prime label exactly when Frobenius cycles between them. -/
theorem IsFrobeniusAt.prime_eq_iff (M : IntermediateField K L)
    {v : HeightOneSpectrum (𝓞 K)} {Q : Ideal (𝓞 L)} [Q.IsPrime]
    {σ : L ≃ₐ[K] L} (hσ : IsFrobeniusAt v σ Q)
    (hq : Q.comap (algebraMap (𝓞 K) (𝓞 L)) = v.asIdeal)
    (τ : Equiv.Perm (InertiaCosets M Q))
    (hτ : ∀ x : (L ≃ₐ[K] L) ⧸ M.fixingSubgroup, τ (Quotient.mk _ x) = Quotient.mk _ (σ • x))
    (x y : InertiaCosets M Q) :
    primeOfInertia M Q x = primeOfInertia M Q y ↔ τ.SameCycle x y := by
  have hs : IsArithFrobAt (𝓞 K) σ Q := by
    intro a
    rw [Ideal.under, hq]
    exact hσ a
  refine Quotient.inductionOn₂ x y ?_
  intro a b
  exact (primeOfCoset_eq_iff M Q a b).trans
    (sameCycle_iff_decomposition (Ideal.inertia_le_stabilizer Q) hs.mem_stabilizer
      (fun _ hg ↦ hσ.exists_inertia_mul_pow hq hg) τ hτ a b).symm

/-- The cycles of the lift on inertia orbits are indexed by the primes of the middle field. -/
noncomputable def IsFrobeniusAt.cycleEquiv (M : IntermediateField K L)
    {v : HeightOneSpectrum (𝓞 K)} {Q : Ideal (𝓞 L)} [Q.IsPrime]
    {σ : L ≃ₐ[K] L} (hσ : IsFrobeniusAt v σ Q)
    (hq : Q.comap (algebraMap (𝓞 K) (𝓞 L)) = v.asIdeal)
    (τ : Equiv.Perm (InertiaCosets M Q))
    (hτ : ∀ x : (L ≃ₐ[K] L) ⧸ M.fixingSubgroup, τ (Quotient.mk _ x) = Quotient.mk _ (σ • x)) :
    Quotient (Equiv.Perm.SameCycle.setoid τ) ≃ v.asIdeal.primesOver (𝓞 M) := by
  let e := hσ.prime_eq_iff M hq τ hτ
  have he : Q.under (𝓞 K) = v.asIdeal := hq
  rw [← he]
  refine Equiv.ofBijective (Quotient.lift (primeOfInertia M Q) (fun x y ↦ (e x y).mpr)) ⟨?_, ?_⟩
  · intro x y
    refine Quotient.inductionOn₂ x y ?_
    exact fun a b hab ↦ Quotient.sound ((e a b).mp hab)
  · intro P
    obtain ⟨x, rfl⟩ := primeOfInertia_surjective M Q P
    exact ⟨Quotient.mk _ x, rfl⟩

end ArithmeticJets.ArtinFactors
