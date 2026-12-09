module

public import ArithmeticJets.PrimeIdealWeights
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# Dedekind zeta in the half-plane of absolute convergence

Group the ideal series by absolute norm, then sieve out one prime ideal at a time.
Multiplication by a prime reindexes exactly the terms removed at that step. As the
finite sieve grows, only the unit ideal survives. Dominated convergence therefore
gives a limit of one before any division by the zeta function.
-/

@[expose] public section

namespace ArithmeticJets.DedekindEuler

open ArithmeticJets.ArtinFactors

open NumberField IsDedekindDomain Filter Topology

variable (K : Type*) [Field K] [NumberField K] {s : ℂ}

/-- Absolute convergence on all integral ideals, including the zero ideal. -/
theorem summable_ideal_cpow (hs : 1 < s.re) :
    Summable fun I : Ideal (𝓞 K) ↦ (I.absNorm : ℂ) ^ (-s) := by
  refine (summable_ideal_norm K hs).of_norm_bounded fun I ↦ ?_
  have hn : (-s).re ≠ 0 := by
    rw [Complex.neg_re]
    exact neg_ne_zero.mpr (zero_lt_one.trans hs).ne'
  rw [Complex.norm_natCast_cpow_of_re_ne_zero _ hn, Complex.neg_re]

/-- Regrouping by norm recovers the coefficients of Mathlib's Dedekind zeta function. -/
theorem dedekind_eq_ideal_tsum (hs : 1 < s.re) :
    dedekindZeta K s = ∑' I : Ideal (𝓞 K), (I.absNorm : ℂ) ^ (-s) := by
  have hs' : s ≠ 0 := fun h ↦ (zero_lt_one.trans hs).ne' (congrArg Complex.re h)
  rw [← ((summable_ideal_cpow K hs).hasSum.tsum_fiberwise Ideal.absNorm).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  have he (I : (Ideal.absNorm : Ideal (𝓞 K) → ℕ) ⁻¹' {n}) : I.val.absNorm = n := I.property
  simp only [he, tsum_const, nsmul_eq_mul, LSeries.term_of_ne_zero' hs',
    Complex.cpow_neg, div_eq_mul_inv]
  rfl

/-- Sieving a summable, completely multiplicative ideal weight recovers its unit term. -/
theorem ideal_sieve (f : Ideal (𝓞 K) → ℂ) (hf : Summable f) (h1 : f 1 = 1)
    (hm : ∀ I J, f (I * J) = f I * f J) :
    Tendsto (fun S : Finset (HeightOneSpectrum (𝓞 K)) ↦
      (∏ v ∈ S, (1 - f v.asIdeal)) * ∑' I, f I) atTop (𝓝 1) := by
  classical
  let good (S : Finset (HeightOneSpectrum (𝓞 K))) (I : Ideal (𝓞 K)) :=
    ∀ v ∈ S, ¬ v.asIdeal ∣ I
  let F (S : Finset (HeightOneSpectrum (𝓞 K))) (I : Ideal (𝓞 K)) :=
    if good S I then f I else 0
  have hbound (S I) : ‖F S I‖ ≤ ‖f I‖ := by
    unfold F
    split <;> simp
  have hsum (S) : Summable (F S) := hf.norm.of_norm_bounded (hbound S)
  have he (S) : (∏ v ∈ S, (1 - f v.asIdeal)) * (∑' I, f I) = ∑' I, F S I := by
    induction S using Finset.induction_on with
    | empty => simp [F, good]
    | @insert p S hp ih =>
      have hgood (I) : good S (p.asIdeal * I) ↔ good S I := by
        refine ⟨fun h v hv hd ↦ h v hv (dvd_mul_of_dvd_right hd _), ?_⟩
        intro h v hv hd
        rcases v.prime.dvd_or_dvd hd with h' | h'
        · have hvp : v ≠ p := by rintro rfl; exact hp hv
          exact v.prime.not_isUnit ((v.isCoprime_of_ne p hvp).isUnit_of_dvd h')
        exact h v hv h'
      have hsup : Function.support (fun I ↦ F S I - F (insert p S) I) ⊆
          Set.range (p.asIdeal * ·) := by
        intro I hI
        by_contra hn
        have hnd : ¬ p.asIdeal ∣ I := fun ⟨J, h⟩ ↦ hn ⟨J, h.symm⟩
        apply hI
        simp [F, good, hnd]
      have hsub : (∑' I, F S I) - ∑' I, F (insert p S) I = f p.asIdeal * ∑' I, F S I := by
        rw [← (hsum S).tsum_sub (hsum _), ← (mul_right_injective₀ p.prime.ne_zero).tsum_eq hsup,
          ← tsum_mul_left]
        refine tsum_congr fun I ↦ ?_
        have hbad : ¬ good (insert p S) (p.asIdeal * I) :=
          fun h ↦ h p (Finset.mem_insert_self _ _) (dvd_mul_right _ _)
        simp only [F, hbad, ite_false, sub_zero, hgood, hm, mul_ite, mul_zero]
      rw [Finset.prod_insert hp, mul_assoc, ih, sub_mul, one_mul, ← hsub, sub_sub_cancel]
  simp_rw [he]
  let g (I : Ideal (𝓞 K)) : ℂ := if I = 1 then 1 else 0
  have hlim (I) : Tendsto (fun S ↦ F S I) atTop (𝓝 (g I)) := by
    refine tendsto_const_nhds.congr' ?_
    by_cases hI : I = 1
    · subst I
      exact Eventually.of_forall fun S ↦ by
        have hgood : good S 1 := fun v _ ↦ v.irreducible.not_dvd_one
        simp only [F, g, ite_eq_left hgood, h1, ite_eq_left rfl]
    obtain ⟨v, hv⟩ := (HeightOneSpectrum.ideal_ne_top_iff_exists
      (RingOfIntegers.not_isField K) I).mp (by simpa only [Ideal.one_eq_top] using hI)
    filter_upwards [eventually_ge_atTop ({v} : Finset _)] with S hS
    have hbad : ¬ good S I :=
      fun h ↦ h v (hS (Finset.mem_singleton_self v)) (Ideal.dvd_iff_le.mpr hv)
    simp only [F, g, ite_eq_right hI, ite_eq_right hbad]
  have h := tendsto_tsum_of_dominated_convergence hf.norm hlim (Eventually.of_forall hbound)
  simpa [g] using h

/-- Nonvanishing follows before taking any reciprocal Euler factors. -/
theorem dedekind_ne_zero (hs : 1 < s.re) : dedekindZeta K s ≠ 0 := by
  rw [dedekind_eq_ideal_tsum K hs]
  intro hz
  have h := ideal_sieve K _ (summable_ideal_cpow K hs) (by simp) (fun I J ↦ by
    rw [map_mul, Nat.cast_mul, Complex.natCast_mul_natCast_cpow])
  simp only [hz, mul_zero] at h
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds h)

/-- Euler product over all nonzero prime ideals of the ring of integers. -/
theorem dedekind_hasProd (hs : 1 < s.re) :
    HasProd (fun v : HeightOneSpectrum (𝓞 K) ↦
      (1 - (v.asIdeal.absNorm : ℂ) ^ (-s))⁻¹) (dedekindZeta K s) := by
  have hz := dedekind_ne_zero K hs
  have h := ideal_sieve K _ (summable_ideal_cpow K hs) (by simp) (fun I J ↦ by
    rw [map_mul, Nat.cast_mul, Complex.natCast_mul_natCast_cpow])
  rw [← dedekind_eq_ideal_tsum K hs] at h
  have hprod : HasProd (fun v : HeightOneSpectrum (𝓞 K) ↦
      1 - (v.asIdeal.absNorm : ℂ) ^ (-s)) (dedekindZeta K s)⁻¹ := by
    simpa [HasProd, mul_assoc, hz] using h.mul_const (dedekindZeta K s)⁻¹
  simpa using hprod.inv₀ (inv_ne_zero hz)

end ArithmeticJets.DedekindEuler
