-- ArithmeticJets/OcticOrders.lean
module

public import Mathlib.RingTheory.Norm.Basic
public import Mathlib.RingTheory.Adjoin.PowerBasis
public import Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Discriminant
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FinCases

/-!
# The maximal orders of the pure octics with radicands −6 and −96

The second field needs two power orders. The generator β works away from 2
and γ = β⁵/8 works at 2. We use two discriminant bounds and Eisenstein
saturation to prove that these orders together span the maximal order.
-/

@[expose] public section
noncomputable section

namespace ArithmeticJets.RadicalTheta

open Polynomial Algebra NumberField

def oct (a : ℤ) := (X^8 + C a : ℤ[X])

lemma oct_monic (a : ℤ) : (oct a).Monic := monic_X_pow_add_C _ (by norm_num)

lemma oct_eisen {p a : ℤ} (hp : Prime p) (h : p ∣ a) (hn : ¬p^2 ∣ a) :
    (oct a).IsEisensteinAt (Ideal.span {p}) := by
  apply (oct_monic a).isEisensteinAt_of_mem_of_notMem
    (mt Ideal.span_singleton_eq_top.mp hp.not_isUnit)
  · intro j hj
    rw [oct, natDegree_X_pow_add_C] at hj
    rw [oct, coeff_add, coeff_X_pow, ite_eq_right hj.ne, zero_add, coeff_C]
    split
    · exact Ideal.mem_span_singleton.mpr h
    · exact zero_mem _
  · simpa [Ideal.span_singleton_pow, Ideal.mem_span_singleton, oct, coeff_X_pow] using hn

lemma oct_irred {p a : ℤ} (hp : Prime p) (h : p ∣ a) (hn : ¬p^2 ∣ a) :
    Irreducible ((oct a).map (algebraMap ℤ ℚ)) :=
  ((oct_monic a).irreducible_iff_irreducible_map_fraction_map).mp
    ((oct_eisen hp h hn).irreducible ((Ideal.span_singleton_prime hp.ne_zero).mpr hp)
      (oct_monic a).isPrimitive (by rw [oct, natDegree_X_pow_add_C]; norm_num))

variable {K : Type} [Field K] [NumberField K]

structure Pure (B : PowerBasis ℚ K) (a : ℤ) : Prop where
  integral : IsIntegral ℤ B.gen
  minimal : minpoly ℤ B.gen = oct a

variable {B : PowerBasis ℚ K} {a : ℤ}

lemma Pure.rational (H : Pure B a) : minpoly ℚ B.gen = X^8 + C (a : ℚ) := by
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ H.integral, H.minimal]
  simp [oct]

lemma Pure.pow (H : Pure B a) : B.gen ^ 8 = -(a : K) := by
  have h := minpoly.aeval ℚ B.gen
  rw [H.rational] at h
  simpa [eq_neg_iff_add_eq_zero] using h

lemma Pure.rank (H : Pure B a) : Module.finrank ℚ K = 8 := by
  rw [B.finrank, ← B.natDegree_minpoly, H.rational, natDegree_X_pow_add_C]

lemma pure_of_pow (B : PowerBasis ℚ K) {a p : ℤ} (hp : Prime p)
    (hd : p ∣ a) (hn : ¬p^2 ∣ a) (h : B.gen^8 = -(a : K)) : Pure B a := by
  have hi : IsIntegral ℤ B.gen := IsIntegral.of_pow (by norm_num : 0 < 8)
    (h.symm ▸ (isIntegral_intCast a).neg : IsIntegral ℤ (B.gen^8))
  refine ⟨hi, ?_⟩
  apply Polynomial.map_injective (algebraMap ℤ ℚ) (IsFractionRing.injective ℤ ℚ)
  rw [← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hi]
  exact (minpoly.eq_of_irreducible_of_monic (oct_irred hp hd hn)
    (by simp [oct, h]) ((oct_monic a).map _)).symm

lemma exists_pure {p a : ℤ} (hp : Prime p) (hd : p ∣ a) (hn : ¬p^2 ∣ a) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (D : PowerBasis ℚ F), Pure D a := by
  let f := (oct a).map (algebraMap ℤ ℚ)
  let : Fact (Irreducible f) := ⟨oct_irred hp hd hn⟩
  let D := AdjoinRoot.powerBasis (show f ≠ 0 from (oct_irred hp hd hn).ne_zero)
  let := D.finite
  let := NumberField.of_module_finite ℚ (AdjoinRoot f)
  refine ⟨AdjoinRoot f, inferInstance, inferInstance, D, pure_of_pow D hp hd hn ?_⟩
  have e := AdjoinRoot.eval₂_root f
  have hf : f = X^8 + C (a : ℚ) := by simp [f, oct]
  have hr : eval₂ (AdjoinRoot.of f) (AdjoinRoot.root f) (X^8 + C (a : ℚ)) = 0 :=
    (congrArg (eval₂ (AdjoinRoot.of f) (AdjoinRoot.root f)) hf.symm).trans e
  rw [eval₂_add, eval₂_pow, eval₂_X, eval₂_C, map_intCast] at hr
  exact eq_neg_of_add_eq_zero_left hr

lemma Pure.clear (H : Pure B a) {x : K} (hx : IsIntegral ℤ x) :
    ((8:ℤ)^8 * a^7) • x ∈ ℤ[B.gen] := by
  have he := discr_mul_isIntegral_mem_adjoin ℚ (B := B) H.integral hx
  have hd : discr ℚ B.basis = ((↑((8:ℤ)^8 * a^7)) : ℚ) := by
    rw [discr_powerBasis_eq_norm, H.rational, derivative_add, derivative_X_pow,
      derivative_C, add_zero, map_mul, map_pow, aeval_X, map_mul, map_pow, aeval_C, map_natCast,
      Algebra.norm_natCast, Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly B,
      H.rational, ← B.finrank, H.rank]
    norm_num [coeff_X_pow]
  rwa [hd, Int.cast_smul_eq_zsmul] at he

lemma Pure.strip (H : Pure B a) {p : ℤ} (hp : Prime p) (h : p ∣ a) (hn : ¬p^2 ∣ a)
    {x : K} (hx : IsIntegral ℤ x) {n : ℕ} (hm : p^n • x ∈ ℤ[B.gen]) : x ∈ ℤ[B.gen] :=
  mem_adjoin_of_smul_prime_pow_smul_of_minpoly_isEisensteinAt (B := B) hp H.integral
    hx hm (H.minimal.symm ▸ oct_eisen hp h hn)

lemma prime2 : Prime (2 : ℤ) := by exact_mod_cast Nat.prime_iff_prime_int.mp Nat.prime_two

lemma prime3 : Prime (3 : ℤ) := by exact_mod_cast Nat.prime_iff_prime_int.mp Nat.prime_three

lemma left_order (H : Pure B 6) {x : K} (hx : IsIntegral ℤ x) : x ∈ ℤ[B.gen] := by
  apply H.strip prime3 (by norm_num) (by norm_num) hx (n := 7)
  apply H.strip prime2 (by norm_num) (by norm_num) (hx.smul _) (n := 31)
  rw [← mul_smul, show (2:ℤ)^31 * 3^7 = 8^8 * 6^7 by norm_num]
  exact H.clear hx

lemma right_order (H : Pure B 96) {x : K} (hx : IsIntegral ℤ x) :
    (2:ℤ)^59 • x ∈ ℤ[B.gen] := by
  apply H.strip prime3 (by norm_num) (by norm_num) (hx.smul _) (n := 7)
  rw [← mul_smul, show (3:ℤ)^7 * 2^59 = 8^8 * 96^7 by norm_num]
  exact H.clear hx

lemma other_order (H : Pure B 486) {x : K} (hx : IsIntegral ℤ x) :
    (3:ℤ)^35 • x ∈ ℤ[B.gen] := by
  apply H.strip prime2 (by norm_num) (by norm_num) (hx.smul _) (n := 31)
  rw [← mul_smul, show (2:ℤ)^31 * 3^35 = 8^8 * 486^7 by norm_num]
  exact H.clear hx

lemma second_generator (H : Pure B 96) :
    ∃ C : PowerBasis ℚ K, Pure C 486 ∧ C.gen = B.gen^5 / 8 := by
  let y := B.gen^5 / 8
  have he : B.gen^8 = -96 := by simpa using H.pow
  have hy : y^8 = -486 := by
    unfold y
    rw [div_pow, ← pow_mul, Nat.mul_comm, pow_mul, he]
    norm_num
  have h5 : y^5 = -27 * B.gen := by
    unfold y
    rw [div_pow, ← pow_mul, show 5*5 = 8*3+1 by norm_num, pow_succ, pow_mul, he]
    ring
  have hg : ℚ[y] = ⊤ := by
    apply top_unique
    rw [← B.adjoin_gen_eq_top]
    apply Algebra.adjoin_le
    rw [Set.singleton_subset_iff]
    have hm : (-1/27 : ℚ) • y^5 ∈ ℚ[y] :=
      Subalgebra.smul_mem _ (pow_mem (Algebra.subset_adjoin (Set.mem_singleton y)) _) _
    rw [h5, Algebra.smul_def] at hm
    rw [show (algebraMap ℚ K) (-1/27) * (-27 * B.gen) = B.gen by
      rw [map_div₀, map_neg, map_one, map_ofNat]; ring] at hm
    exact hm
  let C := PowerBasis.ofAdjoinEqTop (IsIntegral.of_finite ℚ y) hg
  refine ⟨C, pure_of_pow C prime2 (by norm_num) (by norm_num) ?_, rfl⟩
  change y^8 = _
  simpa using hy

lemma adjoin_le_span8 (H : Pure B a) (S : Submodule ℤ K)
    (h : ∀ i : Fin 8, B.gen^i.val ∈ S) : (ℤ[B.gen]).toSubmodule ≤ S := by
  rw [Algebra.adjoin_eq_span, ← Submonoid.powers_eq_closure, Submodule.span_le]
  rintro _ ⟨n, rfl⟩
  change B.gen^n ∈ S
  rw [← Nat.div_add_mod n 8, pow_add, pow_mul, H.pow]
  have hm := S.smul_mem ((-a)^(n/8)) (h ⟨n%8, Nat.mod_lt _ (by norm_num)⟩)
  simpa [zsmul_eq_mul] using hm

def denom (j : Fin 8) : ℕ := 2 ^ (5 * j.val / 8)

def axis (x : K) (j : Fin 8) := x^j.val / (denom j : K)

lemma axis_integral (H : Pure B 96) (j : Fin 8) : IsIntegral ℤ (axis B.gen j) := by
  have he : B.gen^8 = -96 := by simpa using H.pow
  apply IsIntegral.of_pow (by norm_num : 0 < 8)
  rw [axis, div_pow, ← pow_mul, Nat.mul_comm, pow_mul, he]
  have eg : ∃ n : ℤ, (-96:K)^j.val / (denom j : K)^8 = n := by
    refine ⟨(-3:ℤ)^j.val * 2^((5*j.val)%8), ?_⟩
    fin_cases j <;> norm_num [denom]
  obtain ⟨n, hn⟩ := eg
  rw [hn]
  exact isIntegral_intCast _

lemma axis_span (H : Pure B 96) {x : K} (hx : IsIntegral ℤ x) :
    x ∈ Submodule.span ℤ (Set.range (axis B.gen)) := by
  let S := Submodule.span ℤ (Set.range (axis B.gen))
  have he : B.gen^8 = -96 := by simpa using H.pow
  have base (i : Fin 8) : axis B.gen i ∈ S := Submodule.subset_span (Set.mem_range_self _)
  have hu : (2:ℤ)^59 • x ∈ S := by
    refine adjoin_le_span8 H S (fun i ↦ ?_) (right_order H hx)
    have h := S.smul_mem (denom i : ℤ) (base i)
    have hn : (denom i : K) ≠ 0 := by exact_mod_cast (by unfold denom; positivity : denom i ≠ 0)
    rw [zsmul_eq_mul, Int.cast_natCast, axis, mul_div_cancel₀ _ hn] at h
    exact h
  obtain ⟨C, HC, hC⟩ := second_generator H
  have hv : (3:ℤ)^35 • x ∈ S := by
    refine adjoin_le_span8 HC S (fun i ↦ ?_) (other_order HC hx)
    let j : Fin 8 := ⟨5*i.val%8, Nat.mod_lt _ (by norm_num)⟩
    have h := S.smul_mem ((-3:ℤ)^(5*i.val/8)) (base j)
    rw [hC, div_pow, ← pow_mul, ← Nat.div_add_mod (5*i.val) 8, pow_add, pow_mul, he]
    convert h using 1
    rw [zsmul_eq_mul, axis]
    unfold j
    fin_cases i <;> norm_num [denom] <;> ring
  have h := S.sub_mem (S.smul_mem (41458066866407468:ℤ) hu)
    (S.smul_mem (477677600553109869:ℤ) hv)
  rw [← mul_smul, ← mul_smul, ← sub_smul] at h
  norm_num at h
  exact h

lemma left_span (H : Pure B 6) {x : K} (hx : IsIntegral ℤ x) :
    x ∈ Submodule.span ℤ (Set.range (fun j : Fin 8 ↦ B.gen^j.val)) :=
  adjoin_le_span8 H _ (fun j ↦ Submodule.subset_span (Set.mem_range_self j)) (left_order H hx)

end ArithmeticJets.RadicalTheta

end
