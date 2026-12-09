module

public import ArithmeticJets.ArtinDegrees
public import ArithmeticJets.ArtinOrbits
public import ArithmeticJets.DedekindEuler
public import ArithmeticJets.ArtinProduct
import Mathlib.Algebra.CharZero.Infinite

/-!
# The Artin product of a subfield permutation representation

For the permutation representation attached to an intermediate field, the
Frobenius determinant has one term for each prime of that field above the base
prime. Specializing the variable gives the local factors of the Dedekind zeta
function, including at the ramified primes. Regrouping its convergent Euler product
identifies the Artin product with that zeta function for Re(s) > 1.
-/

@[expose] public section

namespace ArithmeticJets.ArtinFactors

open NumberField IsDedekindDomain

/-- A surjective labeling of cycles indexes the product by labels. -/
theorem cycleProduct_labels {X Y : Type} [Finite X] (τ : Equiv.Perm X)
    (b : X → Y) (hs : Function.Surjective b) (hb : ∀ i j, b i = b j ↔ τ.SameCycle i j)
    (z : ℂ) : cycleProduct τ z = ∏ᶠ y : Y, (1 - z ^ Nat.card {i // b i = y}) := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofSurjective b hs
  let A := (LinearEquiv.funCongrLeft ℂ ℂ τ.symm).toLinearMap
  have ha (f : X → ℂ) (i : X) : A f (τ i) = f i := congrArg f (τ.symm_apply_apply i)
  unfold cycleProduct
  rw [← det_cycle_product τ A ha, finprod_eq_prod_of_fintype]
  exact det_perm_action τ A ha b hs hb z

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L] (M : IntermediateField K L)
    {v : HeightOneSpectrum (𝓞 K)} {P : ℂ → ℂ}

/-- For each prime of the middle field the exponent is its residue degree over the base. -/
theorem IsEulerFactor.subfield
    (h : IsEulerFactor (permRep (L ≃ₐ[K] L) ((L ≃ₐ[K] L) ⧸ M.fixingSubgroup)) v P)
    (z : ℂ) : P z = ∏ᶠ p : v.asIdeal.primesOver (𝓞 M), (1 - z ^ p.val.inertiaDeg (𝓞 K)) := by
  obtain ⟨Q, hQ, hq, σ, hs, hn, rfl⟩ := h.permutation
  let τ := orbPerm (Ω := (L ≃ₐ[K] L) ⧸ M.fixingSubgroup) (Q.inertia _) σ hn
  have hb := hs.prime_eq_iff M hq τ (fun _ ↦ rfl)
  have he : Q.under (𝓞 K) = v.asIdeal := hq
  rw [cycleProduct_labels τ _ (primeOfInertia_surjective M Q) hb, ← he]
  exact finprod_congr fun p ↦ by rw [prime_fiber_card M Q p]

/-- At the norm parameter the factors are exactly those of the intermediate field. -/
theorem IsEulerFactor.subfield_norm
    (h : IsEulerFactor (permRep (L ≃ₐ[K] L) ((L ≃ₐ[K] L) ⧸ M.fixingSubgroup)) v P)
    (s : ℂ) : P ((v.asIdeal.absNorm : ℂ) ^ (-s)) =
      ∏ᶠ p : v.asIdeal.primesOver (𝓞 M), (1 - (p.val.absNorm : ℂ) ^ (-s)) := by
  rw [h.subfield M]
  refine finprod_congr fun p ↦ ?_
  rw [← Complex.cpow_nat_mul, Complex.natCast_cpow_natCast_mul, ← Nat.cast_pow,
    Ideal.absNorm_pow_inertiaDeg v.asIdeal p.val]

/-- The primes above a fixed base prime form the fiber of contraction. -/
noncomputable def primeFiber (K E : Type*) [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] (v : HeightOneSpectrum (𝓞 K)) :
    v.asIdeal.primesOver (𝓞 E) ≃ {w : HeightOneSpectrum (𝓞 E) // w.under (𝓞 K) = v} where
  toFun p := ⟨⟨p.val, p.property.1, Ideal.ne_bot_of_mem_primesOver v.ne_bot p.property⟩,
    HeightOneSpectrum.ext_iff.mpr p.property.2.over.symm⟩
  invFun w := ⟨w.val.asIdeal, w.val.isPrime,
    ⟨(congrArg HeightOneSpectrum.asIdeal w.property).symm⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Regroup the Dedekind Euler product by primes of any base field. -/
theorem dedekind_by_base (K E : Type*) [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun v : HeightOneSpectrum (𝓞 K) ↦
      ∏ p : v.asIdeal.primesOver (𝓞 E), (1 - (p.val.absNorm : ℂ) ^ (-s))⁻¹)
        (dedekindZeta E s) := by
  let e : (Σ v : HeightOneSpectrum (𝓞 K), v.asIdeal.primesOver (𝓞 E)) ≃
      HeightOneSpectrum (𝓞 E) :=
    (Equiv.sigmaCongrRight (primeFiber K E)).trans (Equiv.sigmaFiberEquiv _)
  refine (e.hasProd_iff.mpr (DedekindEuler.dedekind_hasProd E hs)).sigma fun v ↦ ?_
  exact hasProd_fintype _

/-- The permutation Artin product converges to the zeta function of the fixed field. -/
theorem subfield_hasProd {F : HeightOneSpectrum (𝓞 K) → ℂ → ℂ}
    (h : ∀ v, IsEulerFactor (permRep (L ≃ₐ[K] L) ((L ≃ₐ[K] L) ⧸ M.fixingSubgroup)) v (F v))
    {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun v ↦ (F v ((v.asIdeal.absNorm : ℂ) ^ (-s)))⁻¹) (dedekindZeta M s) := by
  convert dedekind_by_base K M hs using 1
  funext v
  rw [(h v).subfield_norm M, finprod_eq_prod_of_fintype, Finset.prod_inv_distrib]

/-- Artin formalism for the action on the cosets of the fixing subgroup. -/
theorem artinProduct_subfield {F : HeightOneSpectrum (𝓞 K) → ℂ → ℂ}
    (h : ∀ v, IsEulerFactor (permRep (L ≃ₐ[K] L) ((L ≃ₐ[K] L) ⧸ M.fixingSubgroup)) v (F v))
    {s : ℂ} (hs : 1 < s.re) : artinProduct F s = dedekindZeta M s :=
  (subfield_hasProd M h hs).tprod_eq

end ArithmeticJets.ArtinFactors
