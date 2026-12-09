-- ArithmeticJets/OcticEmbeddings.lean
module

public import ArithmeticJets.OcticOrders
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Gassmann equivalence and orthogonality by scaling embeddings

The matching depends on the individual automorphism. It need not intertwine
the two actions of the whole group simultaneously.
-/

@[expose] public section
noncomputable section

namespace ArithmeticJets.RadicalTheta

open NumberField Polynomial
open scoped ComplexConjugate

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  {B : PowerBasis ℚ K} {D : PowerBasis ℚ L} {a b : ℤ}

lemma Pure.emb_pow (H : Pure B a) (φ : K →ₐ[ℚ] ℂ) : φ B.gen ^ 8 = -(a : ℂ) := by
  rw [← map_pow, H.pow, map_neg, map_intCast]

lemma scale_embeddings (H : Pure B a) (G : Pure D b) {u : ℂ} (hu : u ≠ 0)
    (he : u^8 * a = (b : ℂ)) :
    ∃ e : (K →ₐ[ℚ] ℂ) ≃ (L →ₐ[ℚ] ℂ), ∀ φ, e φ D.gen = u * φ B.gen := by
  have h (φ : K →ₐ[ℚ] ℂ) : aeval (u * φ B.gen) (minpoly ℚ D.gen) = 0 := by
    rw [G.rational]
    simp [mul_pow, H.emb_pow, he]
  let f (φ : K →ₐ[ℚ] ℂ) := D.lift _ (h φ)
  have hf (φ : K →ₐ[ℚ] ℂ) : f φ D.gen = u * φ B.gen := D.lift_gen _ _
  have hinj : Function.Injective f := by
    intro φ ψ heq
    apply B.algHom_ext
    exact mul_left_cancel₀ hu (by rw [← hf, ← hf, heq])
  have hc : Fintype.card (K →ₐ[ℚ] ℂ) = Fintype.card (L →ₐ[ℚ] ℂ) := by
    rw [AlgHom.card, AlgHom.card, H.rank, G.rank]
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hc⟩), hf⟩

lemma fixed_scaling (σ : ℂ ≃ₐ[ℚ] ℂ) : ∃ u : ℂ, u^8 = 16 ∧ σ u = u := by
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq (2 : ℂ) (by norm_num : 0 < 2)
  have hi : σ Complex.I = Complex.I ∨ σ Complex.I = -Complex.I := by
    rw [← sq_eq_sq_iff_eq_or_eq_neg, ← map_pow, Complex.I_sq, map_neg, map_one]
  have hs : σ v = v ∨ σ v = -v := by
    rw [← sq_eq_sq_iff_eq_or_eq_neg, ← map_pow, hv, map_ofNat]
  have h8 : v^8 = 16 := by rw [show 8 = 2*4 by norm_num, pow_mul, hv]; norm_num
  rcases hs with h | h
  · exact ⟨v, h8, h⟩
  rcases hi with e | e
  · refine ⟨1 + Complex.I, ?_, by rw [map_add, map_one, e]⟩
    have hh : (1 + Complex.I)^2 = 2 * Complex.I := by
      linear_combination Complex.I_sq
    rw [show 8 = 2*4 by norm_num, pow_mul, hh, mul_pow, show 4 = 2*2 by norm_num,
      pow_mul Complex.I, Complex.I_sq]
    norm_num
  · refine ⟨v * Complex.I, ?_, by rw [map_mul, h, e, neg_mul_neg]⟩
    rw [mul_pow, h8, show 8 = 2*4 by norm_num, pow_mul, Complex.I_sq]
    norm_num

def Gassmann (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] : Prop :=
  ∀ σ : ℂ ≃ₐ[ℚ] ℂ, ∃ e : (K →ₐ[ℚ] ℂ) ≃ (L →ₐ[ℚ] ℂ),
    ∀ φ, e (σ.toAlgHom.comp φ) = σ.toAlgHom.comp (e φ)

theorem octic_gassmann (H : Pure B 6) (G : Pure D 96) : Gassmann K L := by
  intro σ
  obtain ⟨u, h, hu⟩ := fixed_scaling σ
  have hn : u ≠ 0 := fun e ↦ by rw [e] at h; norm_num at h
  obtain ⟨e, he⟩ := scale_embeddings H G hn (by rw [h]; norm_num)
  refine ⟨e, fun φ ↦ D.algHom_ext ?_⟩
  rw [he, AlgHom.comp_apply, AlgHom.comp_apply, he, map_mul]
  simp [hu]

def gram (x y : K) := ∑ φ : K →ₐ[ℚ] ℂ, φ x * conj (φ y)

def lengthSq (x : K) : ℝ := ∑ φ : K →ₐ[ℚ] ℂ, ‖φ x‖^2

lemma gram_self (x : K) : gram x x = (lengthSq x : ℂ) := by
  simp [gram, lengthSq, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma gram_off (H : Pure B a) (v : Fin 8 → K)
    (hv : ∀ (φ ψ : K →ₐ[ℚ] ℂ) (u : ℂ), ψ B.gen = u * φ B.gen →
      ∀ i, ψ (v i) = u^(i.val) * φ (v i)) {i j : Fin 8} (hne : i ≠ j) :
    gram (v i) (v j) = 0 := by
  obtain ⟨u, hu⟩ : ∃ u : ℂ, IsPrimitiveRoot u 8 :=
    ⟨_, Complex.isPrimitiveRoot_exp 8 (by norm_num)⟩
  obtain ⟨e, he⟩ := scale_embeddings H H (hu.ne_zero (by norm_num))
    (by rw [hu.pow_eq_one, one_mul])
  have hj : u^j.val * conj (u^j.val) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, hu.norm'_eq_one (by norm_num)]
    simp
  have eq : u^j.val * gram (v i) (v j) = u^i.val * gram (v i) (v j) := by
    unfold gram
    conv_lhs => rw [← Equiv.sum_comp e (fun φ ↦ φ (v i) * conj (φ (v j)))]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun φ _ ↦ ?_
    rw [hv φ _ u (he φ) i, hv φ _ u (he φ) j, map_mul]
    linear_combination u^i.val * φ (v i) * conj (φ (v j)) * hj
  exact (mul_eq_mul_right_iff.mp eq).resolve_left (fun h ↦
    hne (Fin.ext (hu.pow_inj i.isLt j.isLt h.symm)))

lemma gram_diag (H : Pure B a) {x : K} {s : ℝ}
    (h : ∀ φ : K →ₐ[ℚ] ℂ, ‖φ x‖^2 = s) : gram x x = 8 * (s : ℂ) := by
  rw [gram_self, lengthSq]
  simp [h, AlgHom.card, H.rank]

lemma length_combination (v : Fin 8 → K) (w : Fin 8 → ℝ)
    (hoff : ∀ i j, i ≠ j → gram (v i) (v j) = 0)
    (hdiag : ∀ i, gram (v i) (v i) = 8 * (w i : ℂ)) (z : Fin 8 → ℤ) :
    lengthSq (∑ i, z i • v i) = 8 * ∑ i, w i * (z i : ℝ)^2 := by
  apply Complex.ofReal_injective
  rw [← gram_self]
  push_cast
  calc
    _ = ∑ i, ∑ j, (z i : ℂ) * z j * gram (v i) (v j) := by
      conv_rhs => rw [Finset.sum_comm]
      simp only [gram, map_sum, zsmul_eq_mul, map_mul, map_intCast, Finset.mul_sum,
        Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun φ _ ↦ by ring
    _ = _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i, hdiag]
      · ring
      · intro j _ hj
        rw [hoff i j (Ne.symm hj), mul_zero]
      · simp

end ArithmeticJets.RadicalTheta

end
