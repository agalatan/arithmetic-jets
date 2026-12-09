-- ArithmeticJets/OcticFactors.lean
module

public import ArithmeticJets.OcticOrders
public import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
public import Mathlib.NumberTheory.RamificationInertia.Inertia
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Mathlib.RingTheory.Polynomial.ScaleRoots

/-!
# Matching prime ideals over a rational prime

At an odd prime the substitution X ↦ u X uses a solution of u⁸ = 16.
At 2 we use the second generator of the right-hand field, so both
minimal polynomials reduce to X⁸. Kummer–Dedekind now applies everywhere.
-/

@[expose] public section
noncomputable section

namespace ArithmeticJets.RadicalTheta

open NumberField Polynomial Algebra
open NumberField.RingOfIntegers

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  {B : PowerBasis ℚ K} {D : PowerBasis ℚ L} {a b : ℤ} {p : ℕ} [hp : Fact p.Prime]

def Pure.integer (H : Pure B a) : 𝓞 K := ⟨B.gen, H.integral⟩

lemma Pure.minimal_integer (H : Pure B a) : minpoly ℤ H.integer = oct a :=
  (minpoly.algHom_eq (integralClosure ℤ K).val Subtype.val_injective H.integer).symm.trans H.minimal

lemma Pure.exponent_bound (H : Pure B a) {n : ℤ}
    (h : ∀ x : K, IsIntegral ℤ x → n • x ∈ ℤ[B.gen]) :
    (↑H.integer.exponent : ℤ) ∣ n := by
  rw [← Ideal.mem_span_singleton, exponent, Int.ideal_span_absNorm_eq_self,
    Ideal.mem_under, mem_conductor_iff]
  intro y
  have hy := h y y.property
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hy ⊢
  obtain ⟨f, hf⟩ := hy
  refine ⟨f, RingOfIntegers.ext ?_⟩
  let g : 𝓞 K →ₐ[ℤ] K := (integralClosure ℤ K).val
  change g (aeval H.integer f) = g (algebraMap ℤ (𝓞 K) n * y)
  rw [← aeval_algHom_apply, map_mul, AlgHom.commutes]
  simpa [Algebra.smul_def] using! hf

omit hp in
lemma Pure.good (H : Pure B a) {n : ℤ}
    (h : ∀ x : K, IsIntegral ℤ x → n • x ∈ ℤ[B.gen]) (hn : ¬ (p : ℤ) ∣ n) :
    ¬p ∣ H.integer.exponent :=
  fun hd ↦ hn (dvd_trans (Int.natCast_dvd_natCast.mpr hd) (H.exponent_bound h))

lemma scaling_mod (h : p ≠ 2) : ∃ u : ZMod p, u ≠ 0 ∧ u^8 = 16 := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    exact_mod_cast (show ((2:ℕ) : ZMod p) ≠ 0 from
      fun e ↦ h ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp
        ((ZMod.natCast_eq_zero_iff 2 p).mp e)))
  have h16 : (16 : ZMod p) ≠ 0 := by
    rw [show (16:ZMod p) = 2^4 by norm_num]; exact pow_ne_zero _ h2
  suffices ∃ u : ZMod p, u^8 = 16 by
    obtain ⟨u, hu⟩ := this
    exact ⟨u, fun e ↦ h16 (by rw [← hu, e, zero_pow (by norm_num)]), hu⟩
  by_cases hm : p % 4 ≠ 3
  · obtain ⟨i, hi⟩ := ZMod.exists_sq_eq_neg_one_iff.mpr hm
    have hh : (1+i)^2 = 2*i := by linear_combination -hi
    refine ⟨1+i, ?_⟩
    rw [show 8 = 2*4 by norm_num, pow_mul, hh, mul_pow]
    have hi4 : i^4 = 1 := by rw [show 4 = 2*2 by norm_num, pow_mul, sq i, ← hi]; norm_num
    rw [hi4]; norm_num
  by_cases h3 : p % 8 = 3
  · obtain ⟨i, hi⟩ := (ZMod.exists_sq_eq_neg_two_iff h).mpr (Or.inr h3)
    exact ⟨i, by rw [show 8 = 2*4 by norm_num, pow_mul, sq, ← hi]; norm_num⟩
  obtain ⟨i, hi⟩ := (ZMod.exists_sq_eq_two_iff h).mpr (Or.inr (by omega))
  exact ⟨i, by rw [show 8 = 2*4 by norm_num, pow_mul, sq, ← hi]; norm_num⟩

lemma scale_irred {F : Type} [Field F] {u : F} (hu : u ≠ 0) {f : F[X]}
    (hf : Irreducible f) : Irreducible (f.scaleRoots u) := by
  rw [irreducible_iff]
  constructor
  · simpa [isUnit_iff_degree_eq_zero, degree_scaleRoots] using hf.not_isUnit
  · intro r s e
    have h := congrArg (fun q : F[X] ↦ q.scaleRoots u⁻¹) e
    simp only [← scaleRoots_mul, mul_inv_cancel₀ hu, scaleRoots_one,
      mul_scaleRoots_of_noZeroDivisors] at h
    simpa [isUnit_iff_degree_eq_zero, degree_scaleRoots] using hf.isUnit_or_isUnit h

lemma scale_oct {u : ZMod p} (h : (a : ZMod p) * u^8 = (b : ZMod p)) :
    ((oct a).map (Int.castRingHom (ZMod p))).scaleRoots u =
      (oct b).map (Int.castRingHom (ZMod p)) := by
  simp only [oct, Polynomial.map_add, Polynomial.map_pow, map_X, map_C, Int.coe_castRingHom]
  ext i
  rw [coeff_scaleRoots, natDegree_X_pow_add_C, coeff_add, coeff_add, coeff_X_pow, coeff_C,
    coeff_C]
  by_cases h0 : i = 0
  · subst i; simpa using h
  by_cases h8 : i = 8
  · subst i; simp
  simp [h0, h8]

lemma factor_map (H : Pure B a) (G : Pure D b) {u : ZMod p} (hu : u ≠ 0)
    (h : (a : ZMod p) * u^8 = (b : ZMod p)) {f : (ZMod p)[X]}
    (hf : f ∈ H.integer.monicFactorsMod p) : f.scaleRoots u ∈ G.integer.monicFactorsMod p := by
  rw [mem_monicFactorsMod_iff, H.minimal_integer] at hf
  rw [mem_monicFactorsMod_iff, G.minimal_integer, ← scale_oct h]
  exact ⟨scale_irred hu hf.1, (monic_scaleRoots_iff u).mpr hf.2.1, hf.2.2.scaleRoots⟩

lemma factor_equiv (H : Pure B a) (G : Pure D b) {u : ZMod p} (hu : u ≠ 0)
    (h : (a : ZMod p) * u^8 = (b : ZMod p)) :
    ∃ e : H.integer.monicFactorsMod p ≃ G.integer.monicFactorsMod p,
      ∀ f, (e f).val.natDegree = f.val.natDegree := by
  have hi : (b : ZMod p) * (u⁻¹)^8 = a := by
    rw [← h, mul_assoc, ← mul_pow, mul_inv_cancel₀ hu, one_pow, mul_one]
  refine ⟨⟨fun f ↦ ⟨_, factor_map H G hu h f.property⟩,
    fun f ↦ ⟨_, factor_map G H (inv_ne_zero hu) hi f.property⟩, ?_, ?_⟩,
    fun f ↦ natDegree_scaleRoots _ _⟩
  · intro f
    apply Subtype.ext
    exact (scaleRoots_mul f.val u u⁻¹).symm.trans (by rw [mul_inv_cancel₀ hu, scaleRoots_one])
  · intro f
    apply Subtype.ext
    exact (scaleRoots_mul f.val u⁻¹ u).symm.trans (by rw [inv_mul_cancel₀ hu, scaleRoots_one])

abbrev Above (K : Type) [Field K] [NumberField K] (p : ℕ) :=
  ↥((Ideal.span {(p : ℤ)}).primesOver (𝓞 K))

lemma span_prime_ne (p : ℕ) [h : Fact p.Prime] : Ideal.span {(p : ℤ)} ≠ ⊥ :=
  mt Ideal.span_singleton_eq_bot.mp (by exact_mod_cast h.out.ne_zero)

lemma norm_factor {θ : 𝓞 K} (hθ : ¬p ∣ θ.exponent) (P : Above K p) :
    P.val.absNorm = p ^
      (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hθ P).val.natDegree := by
  have : Infinite (𝓞 K) := Infinite.of_injective _ (Nat.cast_injective (R := 𝓞 K))
  rw [← Ideal.pow_inertiaDeg p P.val,
    NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_apply hθ P]

lemma above_equiv (H : Pure B a) (G : Pure D b) (hH : ¬p ∣ H.integer.exponent)
    (hG : ¬p ∣ G.integer.exponent) {u : ZMod p} (hu : u ≠ 0)
    (h : (a : ZMod p) * u^8 = (b : ZMod p)) :
    ∃ e : Above K p ≃ Above L p, ∀ P, (e P).val.absNorm = P.val.absNorm := by
  obtain ⟨f, hf⟩ := factor_equiv H G hu h
  let e := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hH
  let d := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hG
  refine ⟨(e.trans f).trans d.symm, fun P ↦ ?_⟩
  rw [norm_factor hG, norm_factor hH]
  change p ^ (d (d.symm (f (e P)))).val.natDegree = p ^ (e P).val.natDegree
  rw [Equiv.apply_symm_apply, hf]

lemma octic_above (H : Pure B 6) (G : Pure D 96) (p : ℕ) [hp : Fact p.Prime] :
    ∃ e : Above K p ≃ Above L p, ∀ P, (e P).val.absNorm = P.val.absNorm := by
  have hH : ¬p ∣ H.integer.exponent := by
    refine H.good (n := 1) (fun x hx ↦ by rw [one_smul]; exact left_order H hx) ?_
    exact (Nat.prime_iff_prime_int.mp hp.out).not_dvd_one
  by_cases he : p = 2
  · subst p
    obtain ⟨C, HC, _⟩ := second_generator G
    have hc := HC.good (p := 2) (fun _ hx ↦ other_order HC hx) (by norm_num)
    refine above_equiv H HC hH hc (u := 1) one_ne_zero ?_
    have h2 : (2 : ZMod 2) = 0 := by exact_mod_cast ZMod.natCast_self 2
    push_cast
    linear_combination -240 * h2
  obtain ⟨u, hu, heq⟩ := scaling_mod he
  have hn : ¬(p : ℤ) ∣ 2^59 := by
    intro h
    have hd := (Nat.prime_iff_prime_int.mp hp.out).dvd_of_dvd_pow h
    exact he ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp (by exact_mod_cast hd))
  refine above_equiv H G hH (G.good (fun _ hx ↦ right_order G hx) hn) hu ?_
  rw [heq]
  norm_num

end ArithmeticJets.RadicalTheta

end
