module

public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Absolute convergence of prime-ideal weights

The nonzero Dedekind zeta residue gives convergence at a real point between one
and the prescribed real part. Expand the coefficients into finite norm fibers
and restrict the resulting sum over ideals to height-one primes.
-/

@[expose] public section

namespace ArithmeticJets.ArtinFactors

open NumberField IsDedekindDomain Filter Topology

variable (K : Type*) [Field K] [NumberField K] {s : ℂ}

theorem dedekind_summable (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ Nat.card {I : Ideal (𝓞 K) // I.absNorm = n}) s := by
  have hne := (tendsto_sub_one_mul_dedekindZeta_nhdsGT K).eventually_ne
    (Complex.ofReal_ne_zero.mpr (dedekindZeta_residue_ne_zero K))
  have hlt : ∀ᶠ x in 𝓝[>] (1 : ℝ), x < s.re :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hs)
  obtain ⟨x, hx, hx'⟩ := (hlt.and hne).exists
  refine LSeriesSummable.of_re_le_re (s := (x : ℂ)) (by simpa using hx.le) ?_
  by_contra h
  exact hx' (mul_eq_zero_of_right _ (LSeries.eq_zero_of_not_LSeriesSummable _ _ h))

theorem summable_ideal_norm (hs : 1 < s.re) :
    Summable fun I : Ideal (𝓞 K) ↦ (I.absNorm : ℝ) ^ (-s.re) := by
  let fiber : ℕ → Set (Ideal (𝓞 K)) := fun n ↦ {I | I.absNorm = n}
  have hf : ∀ I, ∃! n, I ∈ fiber n := fun I ↦ ⟨I.absNorm, rfl, fun _ h ↦ h.symm⟩
  refine (summable_partition (fun I ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) hf).2 ⟨?_, ?_⟩
  · intro n
    have : Finite (fiber n) := (Ring.HasFiniteQuotients.finite_absNorm_eq n).to_subtype
    exact Summable.of_finite
  · have h := dedekind_summable K hs
    unfold LSeriesSummable at h
    refine h.norm.congr fun n ↦ ?_
    have he (I : fiber n) : I.val.absNorm = n := I.property
    simp only [he, tsum_const, nsmul_eq_mul, LSeries.norm_term_eq, Complex.norm_natCast,
      Real.rpow_neg (Nat.cast_nonneg _), div_eq_mul_inv]
    split_ifs with hn
    · simp [hn, Real.zero_rpow (show s.re ≠ 0 from (zero_lt_one.trans hs).ne')]
    · rfl

theorem summable_prime_norm (hs : 1 < s.re) :
    Summable fun v : HeightOneSpectrum (𝓞 K) ↦ (v.asIdeal.absNorm : ℝ) ^ (-s.re) :=
  (summable_ideal_norm K hs).comp_injective HeightOneSpectrum.asIdeal_injective

theorem prime_cpow_norm (hs : 1 < s.re) :
    Summable fun v : HeightOneSpectrum (𝓞 K) ↦ ‖(v.asIdeal.absNorm : ℂ) ^ (-s)‖ := by
  refine (summable_prime_norm K hs).congr fun v ↦ ?_
  have hp : 0 < v.asIdeal.absNorm :=
    Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot)
  rw [Complex.norm_natCast_cpow_of_pos hp, Complex.neg_re]

theorem prime_cpow_lt_one (hs : 1 < s.re) (v : HeightOneSpectrum (𝓞 K)) :
    ‖(v.asIdeal.absNorm : ℂ) ^ (-s)‖ < 1 := by
  have hp : 0 < v.asIdeal.absNorm :=
    Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot)
  have hq : 1 < v.asIdeal.absNorm :=
    lt_of_le_of_ne hp (Ne.symm (mt Ideal.absNorm_eq_one_iff.mp v.isPrime.ne_top))
  rw [Complex.norm_natCast_cpow_of_pos hp, Complex.neg_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg (Nat.one_lt_cast.mpr hq)
    (neg_neg_of_pos (zero_lt_one.trans hs))

end ArithmeticJets.ArtinFactors
