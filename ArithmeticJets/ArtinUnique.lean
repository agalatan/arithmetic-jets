module

public import ArithmeticJets.ArtinHolomorphic

/-!
# Independence of the prime and Frobenius in an Artin factor

Conjugation identifies the two inertia-fixed spaces. The difference between
the transported lift and the chosen lift acts trivially on the target space.
-/

@[expose] public section

noncomputable section

namespace ArithmeticJets.ArtinFactors

open NumberField IsDedekindDomain
open scoped Pointwise

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  {V : Type} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ (L ≃ₐ[K] L) V} {Q R : Ideal (𝓞 L)} {g : L ≃ₐ[K] L}

omit [NumberField K] [NumberField L] in
theorem transport_invariants (h : g • Q = R) {x : V} (hx : x ∈ inertiaInvariants ρ Q) :
    ρ g x ∈ inertiaInvariants ρ R := by
  subst R
  intro u
  have hmap := Ideal.inertia_smul g Q
  have hu : u.val ∈ (Q.inertia (L ≃ₐ[K] L)).map (MulAut.conj g) := by
    rw [← hmap]
    exact u.property
  obtain ⟨a, ha, he⟩ := hu
  change g * a * g⁻¹ = u.val at he
  have hax : ρ a x = x := hx ⟨a, ha⟩
  change ρ u.val (ρ g x) = ρ g x
  rw [← mul_apply_eq_comp, ← map_mul, ← he, inv_mul_cancel_right,
    map_mul, mul_apply_eq_comp, hax]

/-- The representation transports the fixed space even when the prime is ramified. -/
def inertiaEquiv (ρ : Representation ℂ (L ≃ₐ[K] L) V) (h : g • Q = R) :
    inertiaInvariants ρ Q ≃ₗ[ℂ] inertiaInvariants ρ R where
  toFun x := ⟨ρ g x, transport_invariants h x.property⟩
  invFun x := ⟨ρ g⁻¹ x, transport_invariants (inv_smul_eq_iff.mpr h.symm) x.property⟩
  left_inv x := by
    apply Subtype.ext
    change ρ g⁻¹ (ρ g x) = x.val
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]
    rfl
  right_inv x := by
    apply Subtype.ext
    change ρ g (ρ g⁻¹ x) = x.val
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]
    rfl
  map_add' x y := Subtype.ext (map_add (ρ g) x.val y.val)
  map_smul' c x := Subtype.ext (map_smul (ρ g) c x.val)

/-- Independence of every witness in the archived local determinant formula. -/
theorem IsEulerFactor.unique [IsGalois K L] {v : HeightOneSpectrum (𝓞 K)}
    {P T : ℂ → ℂ} (hP : IsEulerFactor ρ v P) (hT : IsEulerFactor ρ v T) : P = T := by
  obtain ⟨Q, hQ, hq, σ, hs, A, ha, hp⟩ := hP
  obtain ⟨R, hR, hr, τ, ht, B, hb, ht'⟩ := hT
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 K) (𝓞 L)
    (L ≃ₐ[K] L) Q R (hq.trans hr.symm)
  have hs' : IsArithFrobAt (𝓞 K) σ Q := by
    intro x
    rw [Ideal.under, hq]
    exact hs x
  have hτ : IsArithFrobAt (𝓞 K) τ R := by
    intro x
    rw [Ideal.under, hr]
    exact ht x
  have hσ := hs'.conj g
  rw [← hg] at hσ
  have hi := hσ.mul_inv_mem_inertia hτ
  let e := inertiaEquiv ρ hg.symm
  have he (x : inertiaInvariants ρ Q) : e (A x) = B (e x) := by
    have hu : ρ (g * σ * g⁻¹ * τ⁻¹) (B (e x)) = (B (e x)).val :=
      (B (e x)).property ⟨_, hi⟩
    rw [hb] at hu
    apply Subtype.ext
    rw [hb]
    change ρ g (A x) = ρ τ (ρ g x)
    rw [ha]
    change ρ (g * σ * g⁻¹ * τ⁻¹) (ρ τ (ρ g x)) = ρ τ (ρ g x) at hu
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel_right, ← mul_apply_eq_comp,
      ← map_mul, inv_mul_cancel_right, map_mul, mul_apply_eq_comp] at hu
    exact hu
  funext z
  rw [hp, ht', ← LinearMap.det_conj (1 - z • A) e]
  congr 1
  apply LinearMap.ext
  intro y
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.sub_apply,
    one_apply_eq_self, LinearMap.smul_apply, map_sub, map_smul, he, LinearEquiv.apply_symm_apply]

theorem existsUnique_eulerFactor [IsGalois K L] (ρ : Representation ℂ (L ≃ₐ[K] L) V)
    (v : HeightOneSpectrum (𝓞 K)) : ∃! P : ℂ → ℂ, IsEulerFactor ρ v P := by
  obtain ⟨P, hP⟩ := exists_eulerFactor ρ v
  exact ⟨P, hP, fun _ hT ↦ hT.unique hP⟩

/-- It suffices to continue any one chosen product. Existence of all local
factors and the assertions for every other family then follow. -/
theorem artin_condition_iff_one [IsGalois K L] [FiniteDimensional ℂ V]
    {P : HeightOneSpectrum (𝓞 K) → ℂ → ℂ} (hP : ∀ v, IsEulerFactor ρ v (P v)) :
    ((∀ v : HeightOneSpectrum (𝓞 K), ∃ T : ℂ → ℂ, IsEulerFactor ρ v T) ∧
      ∀ T : HeightOneSpectrum (𝓞 K) → ℂ → ℂ, (∀ v, IsEulerFactor ρ v (T v)) →
        ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ ∀ s : ℂ, 1 < s.re →
          HasProd (fun v ↦ (T v ((v.asIdeal.absNorm : ℂ) ^ (-s)))⁻¹) (f s)) ↔
      ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ Set.EqOn f (artinProduct P) {s | 1 < s.re} := by
  rw [artin_condition_iff ρ]
  refine ⟨fun h ↦ h P hP, fun h T hT ↦ ?_⟩
  have he : T = P := funext fun v ↦ (hT v).unique (hP v)
  rwa [he]

end ArithmeticJets.ArtinFactors
