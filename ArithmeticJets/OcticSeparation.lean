-- ArithmeticJets/OcticSeparation.lean
module

public import ArithmeticJets.OcticFactors
public import ArithmeticJets.OcticTheta
public import ArithmeticJets.DedekindEuler
public import Mathlib.NumberTheory.LSeries.Injectivity

/-!
# Equal Dedekind zeta functions, strictly ordered Minkowski theta functions

Regroup all prime ideals over their rational primes and reindex the Euler
product. Uniqueness of Dirichlet series gives equality of the ideal counts
at every positive norm, hence equality of Mathlib's L-series functions.
-/

@[expose] public section
noncomputable section

namespace ArithmeticJets.RadicalTheta

open NumberField IsDedekindDomain Filter ArithmeticJets.ArtinFactors

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  {B : PowerBasis ℚ K} {D : PowerBasis ℚ L}

def forgetPrime (K : Type) [Field K] [NumberField K] :
    (Σ p : Nat.Primes, Above K p.val) → HeightOneSpectrum (𝓞 K) := fun ⟨p, P⟩ ↦
  have : Fact p.val.Prime := ⟨p.property⟩
  ⟨P.val, P.property.1, Ideal.ne_bot_of_mem_primesOver (span_prime_ne _) P.property⟩

lemma prime_bijective (K : Type) [Field K] [NumberField K] :
    Function.Bijective (forgetPrime K) := by
  constructor
  · rintro ⟨p, P⟩ ⟨q, Q⟩ he
    have e : P.val = Q.val := congrArg HeightOneSpectrum.asIdeal he
    have ep : Ideal.span {(p.val : ℤ)} = P.val.under ℤ := P.property.2.over
    have eq : Ideal.span {(q.val : ℤ)} = Q.val.under ℤ := Q.property.2.over
    have h : p = q := by
      apply Subtype.ext
      rw [e, ← eq] at ep
      simpa [Ideal.absNorm_span_natCast] using congrArg Ideal.absNorm ep
    subst q
    have hPQ : P = Q := Subtype.ext e
    subst Q
    rfl
  · intro v
    have : NeZero v.asIdeal := ⟨v.ne_bot⟩
    let p : Nat.Primes := ⟨(v.asIdeal.under ℤ).absNorm, Nat.absNorm_under_prime v.asIdeal⟩
    have h : v.asIdeal.LiesOver (Ideal.span {(p.val : ℤ)}) :=
      ⟨Int.ideal_span_absNorm_eq_self _⟩
    exact ⟨⟨p, ⟨v.asIdeal, v.isPrime, h⟩⟩, rfl⟩

lemma octic_zeta_half (H : Pure B 6) (G : Pure D 96) {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s = dedekindZeta L s := by
  have h (p : Nat.Primes) : ∃ e : Above K p.val ≃ Above L p.val,
      ∀ P, (e P).val.absNorm = P.val.absNorm := by
    have : Fact p.val.Prime := ⟨p.property⟩
    exact octic_above H G p.val
  choose e he using h
  let k := Equiv.ofBijective _ (prime_bijective K)
  let l := Equiv.ofBijective _ (prime_bijective L)
  have hk := k.hasProd_iff.mpr (DedekindEuler.dedekind_hasProd K hs)
  have hl := ((Equiv.sigmaCongrRight e).trans l).hasProd_iff.mpr
    (DedekindEuler.dedekind_hasProd L hs)
  apply hk.unique
  convert hl using 1
  funext ⟨p, P⟩
  change (1 - (P.val.absNorm : ℂ) ^ (-s))⁻¹ = (1 - ((e p P).val.absNorm : ℂ) ^ (-s))⁻¹
  rw [he]

theorem octic_zeta (H : Pure B 6) (G : Pure D 96) : dedekindZeta K = dedekindZeta L := by
  have hk := (dedekind_summable K (s := 2) (by norm_num)).abscissaOfAbsConv_le.trans_lt
    (EReal.coe_lt_top _)
  have hl := (dedekind_summable L (s := 2) (by norm_num)).abscissaOfAbsConv_le.trans_lt
    (EReal.coe_lt_top _)
  apply (LSeries_eq_iff_of_abscissaOfAbsConv_lt_top hk hl).mpr
  intro n hn
  refine LSeries.eq_of_LSeries_eventually_eq hk hl ?_ hn
  filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
  exact octic_zeta_half H G (s := x) (by simpa using hx)

lemma octic_noniso (H : Pure B 6) (G : Pure D 96) : IsEmpty (K ≃ₐ[ℚ] L) := by
  obtain ⟨⟨hp, x, hx⟩, hn⟩ := octic_shell H G
  refine ⟨fun e ↦ hn ⟨hp, RingOfIntegers.mapRingEquiv e.toRingEquiv x, ?_⟩⟩
  change lengthSq (e (x : K)) = _
  rw [← hx, lengthSq, lengthSq]
  exact Fintype.sum_equiv (e.symm.arrowCongr (AlgEquiv.refl : ℂ ≃ₐ[ℚ] ℂ)) _ _ (fun φ ↦ rfl)

/-- Both fields are constructed, including the power bases and the maximal orders.
The equality of Dedekind zeta functions and the theta inequality are unconditional. -/
theorem exists_octic_separation :
    ∃ (F E : Type) (_ : Field F) (_ : Field E) (_ : NumberField F) (_ : NumberField E)
      (P : PowerBasis ℚ F) (Q : PowerBasis ℚ E),
      Pure P 6 ∧ Pure Q 96 ∧ IsEmpty (F ≃ₐ[ℚ] E) ∧ Gassmann F E ∧
        dedekindZeta F = dedekindZeta E ∧
        (8 * Real.sqrt (Real.sqrt 6) ∈ positiveSpectrum F ∧
          8 * Real.sqrt (Real.sqrt 6) ∉ positiveSpectrum E) ∧
        ∀ t : ℝ, 0 < t → fieldTheta E t < fieldTheta F t := by
  obtain ⟨F, E, f, e, nf, ne, P, Q, H, G, hg, ht⟩ := exists_gassmann_strict
  exact ⟨F, E, f, e, nf, ne, P, Q, H, G, octic_noniso H G, hg,
    octic_zeta H G, octic_shell H G, ht⟩

end ArithmeticJets.RadicalTheta

end
