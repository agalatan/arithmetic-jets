module

public import ArithmeticJets.ArtinProduct
public import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Holomorphy of the Artin product in its convergence half-plane

On every smaller half-plane the local determinants differ from one by a summable
majorant. Their finite products converge locally uniformly, and the nonvanishing
result for the reciprocal product permits inversion.
-/

@[expose] public section

namespace ArithmeticJets.ArtinFactors

open NumberField IsDedekindDomain

theorem differentiableOn_tprod_of_summable {ι : Type*} {U : Set ℂ} (hU : IsOpen U)
    (F : ι → ℂ → ℂ) (hF : ∀ i, DifferentiableOn ℂ (F i) U)
    {u : ι → ℝ} (hu : Summable u) (hb : ∀ i, ∀ z ∈ U, ‖F i z - 1‖ ≤ u i) :
    DifferentiableOn ℂ (fun z ↦ ∏' i, F i z) U := by
  have he (i : ι) (z : ℂ) : 1 + (F i z - 1) = F i z := by rw [add_comm, sub_add_cancel]
  have hp : HasProdLocallyUniformlyOn F (fun z ↦ ∏' i, F i z) U := by
    simpa only [he] using Summable.hasProdLocallyUniformlyOn_one_add
      (f := fun i z ↦ F i z - 1)
      hU hu (Filter.Eventually.of_forall hb)
      (fun i ↦ (hF i).continuousOn.sub continuousOn_const)
  apply TendstoLocallyUniformlyOn.differentiableOn hp _ hU
  exact Filter.Eventually.of_forall fun _ ↦ DifferentiableOn.fun_finsetProd fun i _ ↦ hF i

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {ρ : Representation ℂ (L ≃ₐ[K] L) V}

section Local

variable {v : HeightOneSpectrum (𝓞 K)} {P : ℂ → ℂ}

omit [NumberField K] [NumberField L] in
theorem IsEulerFactor.differentiable (h : IsEulerFactor ρ v P) : Differentiable ℂ P := by
  obtain ⟨_, _, _, _, _, A, _, hA⟩ := h
  have he : P = fun z ↦ (A.charpoly.roots.map fun μ ↦ 1 - z * μ).prod :=
    funext fun z ↦ (hA z).trans (det_one_sub_smul_eq_prod A z)
  rw [he]
  induction A.charpoly.roots using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero]
    exact differentiable_const _
  | @cons μ t ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact ((differentiable_const _).sub (differentiable_id.mul_const μ)).mul ih

omit [NumberField L] in
theorem IsEulerFactor.differentiable_cpow (h : IsEulerFactor ρ v P) :
    Differentiable ℂ (fun s : ℂ ↦ P ((v.asIdeal.absNorm : ℂ) ^ (-s))) := by
  have hq : (v.asIdeal.absNorm : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot)
  exact h.differentiable.comp (differentiable_id.neg.const_cpow (.inl hq))

end Local

variable {P : HeightOneSpectrum (𝓞 K) → ℂ → ℂ}

/-- A common summable majorant on each half-plane strictly inside Re(s) > 1. -/
theorem factor_bound_on_halfPlane (hP : ∀ v, IsEulerFactor ρ v (P v))
    {a : ℝ} (ha : 1 < a) (v : HeightOneSpectrum (𝓞 K)) {s : ℂ} (hs : a < s.re) :
    ‖P v ((v.asIdeal.absNorm : ℂ) ^ (-s)) - 1‖ ≤
      (2 ^ Module.finrank ℂ V - 1) * (v.asIdeal.absNorm : ℝ) ^ (-a) := by
  apply ((hP v).estimate (prime_cpow_lt_one K (ha.trans hs) v)).2.trans
  have hp : 0 < v.asIdeal.absNorm :=
    Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot)
  rw [Complex.norm_natCast_cpow_of_pos hp, Complex.neg_re]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp) (neg_le_neg hs.le)

/-- Every choice of local factors gives a holomorphic function on Re(s) > 1. -/
theorem differentiableOn_artinProduct (hP : ∀ v, IsEulerFactor ρ v (P v)) :
    DifferentiableOn ℂ (artinProduct P) {s | 1 < s.re} := by
  intro s hs
  obtain ⟨a, ha, has⟩ := exists_between (show 1 < s.re from hs)
  let U := {z : ℂ | a < z.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  let F (v : HeightOneSpectrum (𝓞 K)) (z : ℂ) := P v ((v.asIdeal.absNorm : ℂ) ^ (-z))
  have hu := (summable_prime_norm K (s := (a : ℂ)) ha).mul_left (2 ^ Module.finrank ℂ V - 1)
  have hd := differentiableOn_tprod_of_summable hU F
    (fun v ↦ (hP v).differentiable_cpow.differentiableOn) hu
    (fun v _ hz ↦ factor_bound_on_halfPlane hP ha v hz)
  have he (z : ℂ) (hz : z ∈ U) :
      (∏' v, F v z) ≠ 0 ∧ artinProduct P z = (∏' v, F v z)⁻¹ := by
    obtain ⟨w, hw, hprod⟩ := hasProd_artin hP (ha.trans (show a < z.re from hz))
    have h : (∏' v, F v z) = w⁻¹ := by simpa only [inv_inv] using (hprod.inv₀ hw).tprod_eq
    rw [h, inv_inv]
    exact ⟨inv_ne_zero hw, hprod.tprod_eq⟩
  have hi : DifferentiableOn ℂ (artinProduct P) U :=
    (hd.inv (fun z hz ↦ (he z hz).1)).congr (fun z hz ↦ (he z hz).2)
  exact (hi.differentiableAt (hU.mem_nhds has)).differentiableWithinAt

/-- For a fixed representation the two conclusions in the Artin statement reduce
to extending the holomorphic product from its original half-plane. -/
theorem artin_condition_iff [IsGalois K L] (ρ : Representation ℂ (L ≃ₐ[K] L) V) :
    ((∀ v : HeightOneSpectrum (𝓞 K), ∃ P : ℂ → ℂ, IsEulerFactor ρ v P) ∧
      ∀ P : HeightOneSpectrum (𝓞 K) → ℂ → ℂ, (∀ v, IsEulerFactor ρ v (P v)) →
        ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ ∀ s : ℂ, 1 < s.re →
          HasProd (fun v ↦ (P v ((v.asIdeal.absNorm : ℂ) ^ (-s)))⁻¹) (f s)) ↔
      ∀ P : HeightOneSpectrum (𝓞 K) → ℂ → ℂ, (∀ v, IsEulerFactor ρ v (P v)) →
        ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ Set.EqOn f (artinProduct P) {s | 1 < s.re} := by
  constructor
  · rintro ⟨_, h⟩ P hP
    obtain ⟨f, hf, he⟩ := h P hP
    exact ⟨f, hf, fun s hs ↦ ((artin_hasProd_iff hP hs _).mp (he s hs)).symm⟩
  · intro h
    refine ⟨exists_eulerFactor ρ, fun P hP ↦ ?_⟩
    obtain ⟨f, hf, he⟩ := h P hP
    exact ⟨f, hf, fun s hs ↦ (artin_hasProd_iff hP hs _).mpr (he hs).symm⟩

end ArithmeticJets.ArtinFactors
