module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.GroupTheory.FiniteAbelian.Duality
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90

/-!
# Cube classes split by an elementary abelian extension

Over a field containing the cube roots of unity, Hilbert 90 identifies the characters
of a finite abelian Galois group of exponent dividing three with the cube classes
that become trivial in the extension.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ClassGroupsAndFields.CubicKummer

/-- All cube roots of unity in the extension already belong to the base field. -/
theorem cube_root_in_base {K L : Type} [Field K] [Field L] [Algebra K L]
    [HasEnoughRootsOfUnity K 3] (z : Lˣ) (hz : z ^ 3 = 1) :
    ∃ w : Kˣ, Units.map (algebraMap K L) w = z := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K 3
  have hm : z ∈ rootsOfUnity 3 L := hz
  rw [← hζ.map_rootsOfUnity (algebraMap K L).injective] at hm
  obtain ⟨w, _, hw⟩ := hm
  exact ⟨w, hw⟩

/-- A unit whose cube is in the base field transforms by a base-valued character. -/
theorem exists_root_character {K L : Type} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] [HasEnoughRootsOfUnity K 3]
    (x : Lˣ) (a : Kˣ) (hx : x ^ 3 = Units.map (algebraMap K L) a) :
    ∃ χ : Gal(L/K) →* Kˣ, ∀ σ : Gal(L/K), σ • x = Units.map (algebraMap K L) (χ σ) * x := by
  let u : Kˣ →* Lˣ := Units.map (algebraMap K L)
  have hfix (σ : Gal(L/K)) (b : Kˣ) : σ • u b = u b := Units.ext (σ.commutes b)
  have hroot (σ : Gal(L/K)) : ∃ w : Kˣ, σ • x = u w * x := by
    have hz : (σ • x / x) ^ 3 = 1 := by
      rw [div_pow, ← smul_pow', hx, hfix, div_self']
    obtain ⟨w, hw⟩ := cube_root_in_base (K := K) _ hz
    exact ⟨w, (eq_div_iff_mul_eq'.mp hw).symm⟩
  choose χ hχ using hroot
  refine ⟨MonoidHom.mk' χ ?_, hχ⟩
  intro σ τ
  have hu : Function.Injective u := Units.map_injective (algebraMap K L).injective
  apply hu
  apply mul_right_cancel (b := x)
  rw [← hχ, mul_smul, hχ τ, smul_mul', hfix, hχ σ, map_mul, mul_left_comm, mul_assoc]

/-- Hilbert 90 produces an eigenvector for each character. Its cube is fixed by the
Galois group and hence belongs to the base field. -/
theorem exists_character_root {K L : Type} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (hp : ∀ σ : Gal(L/K), σ ^ 3 = 1)
    (χ : Gal(L/K) →* Kˣ) :
    ∃ (x : Lˣ) (a : Kˣ), x ^ 3 = Units.map (algebraMap K L) a ∧
      ∀ σ : Gal(L/K), σ • x = Units.map (algebraMap K L) (χ σ) * x := by
  let f : Gal(L/K) →* Lˣ := (Units.map (algebraMap K L)).comp χ
  have hc : groupCohomology.IsMulCocycle₁ f := by
    intro σ τ
    have ht : σ • f τ = f τ := Units.ext (σ.commutes (χ τ : K))
    rw [map_mul, ht, mul_comm]
  obtain ⟨x, hx⟩ :=
    groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units f hc
  have he (σ : Gal(L/K)) : σ • x = f σ * x := div_eq_iff_eq_mul.mp (hx σ)
  have hfix (σ : Gal(L/K)) : σ • (x ^ 3) = x ^ 3 := by
    rw [smul_pow', he, mul_pow, ← map_pow, hp, map_one, one_mul]
  have hm : ((x ^ 3 : Lˣ) : L) ∈ Set.range (algebraMap K L) :=
    (IsGalois.mem_range_algebraMap_iff_fixed _).mpr fun σ ↦ congrArg Units.val (hfix σ)
  obtain ⟨a, ha⟩ := hm
  have ha0 : a ≠ 0 := by
    intro h
    rw [h, map_zero] at ha
    exact (x ^ 3 : Lˣ).ne_zero ha.symm
  exact ⟨x, Units.mk0 a ha0, Units.ext ha.symm, he⟩

/-- Two cube roots transforming by the same character have radicands in the same cube class. -/
theorem class_eq_of_character {K L : Type} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (χ : Gal(L/K) →* Kˣ) (x y : Lˣ) (a b : Kˣ)
    (hx : x ^ 3 = Units.map (algebraMap K L) a)
    (hy : y ^ 3 = Units.map (algebraMap K L) b)
    (hχ : ∀ σ : Gal(L/K), σ • x = Units.map (algebraMap K L) (χ σ) * x)
    (hψ : ∀ σ : Gal(L/K), σ • y = Units.map (algebraMap K L) (χ σ) * y) :
    (QuotientGroup.mk a : Kˣ ⧸ (powMonoidHom 3 : Kˣ →* Kˣ).range) = QuotientGroup.mk b := by
  have hf (σ : Gal(L/K)) : σ • (x / y) = x / y := by
    rw [smul_div', hχ, hψ, mul_div_mul_left_eq_div]
  have hm : ((x / y : Lˣ) : L) ∈ Set.range (algebraMap K L) :=
    (IsGalois.mem_range_algebraMap_iff_fixed _).mpr fun σ ↦
      congrArg (fun z : Lˣ ↦ (z : L)) (hf σ)
  obtain ⟨z, hz⟩ := hm
  have hz0 : z ≠ 0 := by
    intro he
    rw [he, map_zero] at hz
    exact (x / y).ne_zero hz.symm
  let u := Units.mk0 z hz0
  have hu : Units.map (algebraMap K L) u = x / y := Units.ext hz
  apply QuotientGroup.eq_iff_div_mem.mpr
  refine ⟨u, ?_⟩
  change u ^ 3 = a / b
  apply Units.map_injective (f := (algebraMap K L : K →* L)) (algebraMap K L).injective
  rw [map_pow, hu, div_pow, hx, hy, map_div]

/-- Two cube roots whose radicands represent the same cube class have the same character. -/
theorem character_eq_of_class {K L : Type} [Field K] [Field L] [Algebra K L]
    [HasEnoughRootsOfUnity K 3]
    (χ ψ : Gal(L/K) →* Kˣ) (x y : Lˣ) (a b : Kˣ)
    (hx : x ^ 3 = Units.map (algebraMap K L) a)
    (hy : y ^ 3 = Units.map (algebraMap K L) b)
    (hχ : ∀ σ : Gal(L/K), σ • x = Units.map (algebraMap K L) (χ σ) * x)
    (hψ : ∀ σ : Gal(L/K), σ • y = Units.map (algebraMap K L) (ψ σ) * y)
    (he : (QuotientGroup.mk a : Kˣ ⧸ (powMonoidHom 3 : Kˣ →* Kˣ).range) =
      QuotientGroup.mk b) : χ = ψ := by
  let i : Kˣ →* Lˣ := Units.map (algebraMap K L)
  obtain ⟨t, ht⟩ := QuotientGroup.eq_iff_div_mem.mp he
  change t ^ 3 = a / b at ht
  have hz : ((x / y) / i t) ^ 3 = 1 := by
    rw [div_pow, div_pow, hx, hy, ← map_pow, ht, map_div]
    exact div_self' _
  obtain ⟨w, hw⟩ := cube_root_in_base (K := K) _ hz
  have hd : x / y = i (w * t) := by
    rw [map_mul]
    exact div_eq_iff_eq_mul.mp hw.symm
  apply MonoidHom.ext
  intro σ
  have hi (u : Kˣ) : σ • i u = i u := by
    apply Units.ext
    exact σ.commutes (u : K)
  have hs : σ • (x / y) = x / y := by rw [hd, hi]
  rw [smul_div', hχ, hψ, mul_div_mul_comm] at hs
  have heq : i (χ σ) = i (ψ σ) := div_eq_one.mp
    (mul_right_cancel (hs.trans (one_mul _).symm))
  exact Units.ext ((algebraMap K L).injective (congrArg Units.val heq))

/-- The classes represented by base-field units admitting a cube root upstairs. -/
def splitCubeClasses (K L : Type) [Field K] [Field L] [Algebra K L] :
    Set (Kˣ ⧸ (powMonoidHom 3 : Kˣ →* Kˣ).range) :=
  {q | ∃ (a : Kˣ) (x : Lˣ), q = QuotientGroup.mk a ∧
    x ^ 3 = Units.map (algebraMap K L) a}

/-- The split cube classes correspond bijectively to the characters. -/
theorem split_classes_equiv {K L : Type} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] [HasEnoughRootsOfUnity K 3]
    (hp : ∀ σ : Gal(L/K), σ ^ 3 = 1) :
    Nonempty ((Gal(L/K) →* Kˣ) ≃ ↥(splitCubeClasses K L)) := by
  classical
  choose x a hx hχ using exists_character_root hp
  let f : (Gal(L/K) →* Kˣ) → ↥(splitCubeClasses K L) :=
    fun χ ↦ ⟨QuotientGroup.mk (a χ), a χ, x χ, rfl, hx χ⟩
  refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩⟩
  · intro χ ψ h
    exact character_eq_of_class χ ψ _ _ _ _ (hx χ) (hx ψ) (hχ χ) (hχ ψ)
      (congrArg Subtype.val h)
  · rintro ⟨q, b, y, rfl, hy⟩
    obtain ⟨ψ, hψ⟩ := exists_root_character y b hy
    exact ⟨ψ, Subtype.ext (class_eq_of_character ψ _ _ _ _ (hx ψ) hy (hχ ψ) hψ)⟩

/-- An elementary abelian cubic extension splits exactly its degree many cube classes. -/
theorem split_classes_card {K L : Type} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] [HasEnoughRootsOfUnity K 3]
    (hc : ∀ σ τ : Gal(L/K), Commute σ τ) (hp : ∀ σ : Gal(L/K), σ ^ 3 = 1) :
    (splitCubeClasses K L).Finite ∧ (splitCubeClasses K L).ncard = Module.finrank K L := by
  let : CommGroup Gal(L/K) :=
    { (inferInstance : Group Gal(L/K)) with mul_comm := fun a b ↦ (hc a b).eq }
  have hd : Monoid.exponent Gal(L/K) ∣ 3 := Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr hp
  have := HasEnoughRootsOfUnity.of_dvd K hd
  obtain ⟨e⟩ := split_classes_equiv hp
  obtain ⟨f⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity Gal(L/K) K
  let u := e.symm.trans f.toEquiv
  exact ⟨Set.finite_coe_iff.mp (Finite.of_injective _ u.injective),
    (Nat.card_coe_set_eq _).symm.trans ((Nat.card_congr u).trans
      (IsGalois.card_aut_eq_finrank K L))⟩

end ClassGroupsAndFields.CubicKummer
