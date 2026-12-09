-- ArithmeticJets/Interpolation/Monic.lean
module

public import ArithmeticJets.Interpolation.Quotient

/-!
# Detecting independent denominators by degree

A collection of monic polynomials of distinct degrees below the number of sites
retains all its denominators on restriction, provided the normalized values are jets.
-/

@[expose] public section

namespace ArithmeticJets.Interpolation

open Finset Polynomial

variable {m n : ℕ} {A : Finset ℤ}

theorem newton_monic (A : Finset ℤ) : (newton A).Monic :=
  monic_prod_X_sub_C id A

theorem newton_degree (A : Finset ℤ) : (newton A).natDegree = A.card := by
  rw [newton, natDegree_prod_of_monic _ _ (fun b _ ↦ monic_X_sub_C b)]
  simp only [natDegree_X_sub_C, sum_const, smul_eq_mul, mul_one]

/-- An interpolation relation with a common denominator holds coefficientwise
after reducing the interpolant modulo the monic vanishing polynomial. -/
theorem coefficient_dvd {Q P : ℤ[X]} {D : ℤ} (hQ : Q.natDegree < A.card)
    (h : ∀ x ∈ A, Q.eval x = D * P.eval x) (j : ℕ) : D ∣ Q.coeff j := by
  have hn : newton A ≠ 1 := fun he ↦ by
    have := newton_degree A
    rw [he, natDegree_one] at this
    omega
  have he : Q = C D * (P %ₘ newton A) := by
    apply eq_of_natDegree_lt_card_of_eval_eq' _ _ A
    · intro x hx
      rw [h x hx, eval_mul, eval_C, modByMonic_eq_sub_mul_div, eval_sub, eval_mul,
        newton_eval, column_zero hx, zero_mul, sub_zero]
    · refine max_lt hQ ((natDegree_C_mul_le _ _).trans_lt ?_)
      rw [← newton_degree A]
      exact natDegree_modByMonic_lt _ (newton_monic A) hn
  rw [he, coeff_C_mul]
  exact dvd_mul_right _ _

/-- In a polynomial relation, the last nonzero coordinate must already be integral. -/
theorem leading_dvd (hn : n ≤ A.card) (d : Fin n → ℕ) (hd : ∀ i, d i ≠ 0)
    (f : Fin n → jets m A) (P : Fin n → ℤ[X])
    (hP : ∀ i, (P i).Monic ∧ (P i).natDegree = i.val)
    (he : ∀ i, ∀ x ∈ A, (d i : ℤ) * (f i).val x = (P i).eval x)
    (z : Fin n → ℤ) (k : Fin n) (hk : ∀ i, z i ≠ 0 → i ≤ k)
    (hz : project m A (∑ i, z i • f i) = 0) : (d k : ℤ) ∣ z k := by
  let D := ∏ i, (d i : ℤ)
  have hD : D ≠ 0 := prod_ne_zero_iff.mpr fun i _ ↦ Int.natCast_ne_zero.mpr (hd i)
  choose w hw using fun i ↦ (show (d i : ℤ) ∣ D from dvd_prod_of_mem _ (mem_univ i))
  let Q := ∑ i, C (w i * z i) * P i
  have hQ : Q.natDegree < A.card := by
    have := k.isLt
    apply lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := n - 1) ?_) (by omega)
    intro i _
    apply (natDegree_C_mul_le _ _).trans
    rw [(hP i).2]
    omega
  obtain ⟨R, hR⟩ := project_zero.mp hz
  have hval (x : ℤ) (hx : x ∈ A) : Q.eval x = D * R.eval x := by
    rw [← hR x hx]
    let ev : jets m A →+ ℤ := AddMonoidHom.mk' (fun g ↦ g.val x) (fun _ _ ↦ rfl)
    change Q.eval x = D * ev (∑ i, z i • f i)
    unfold Q
    rw [map_sum, mul_sum, Polynomial.eval_finsetSum]
    apply sum_congr rfl
    intro i _
    change (C _ * P i).eval x = D * (z i * (f i).val x)
    rw [eval_mul, eval_C, ← he i x hx, hw i]
    ring
  have hdvd := coefficient_dvd hQ hval k.val
  unfold Q at hdvd
  rw [finsetSum_coeff, sum_eq_single_of_mem k (mem_univ _)] at hdvd
  · have hc := (hP k).1.coeff_natDegree
    rw [(hP k).2] at hc
    rw [coeff_C_mul, hc, mul_one, hw k, mul_comm (d k : ℤ)] at hdvd
    have hwk : w k ≠ 0 := fun h ↦ hD (by rw [hw k, h, mul_zero])
    exact (mul_dvd_mul_iff_left hwk).mp hdvd
  · intro i _ hi
    rw [coeff_C_mul]
    by_cases hz : z i = 0
    · rw [hz, mul_zero, zero_mul]
    rw [coeff_eq_zero_of_natDegree_lt (by
      rw [(hP i).2]
      exact (lt_of_le_of_ne (hk i hz) hi : i < k)), mul_zero]

/-- The classes of these normalized polynomials generate a copy of the full product. -/
theorem monic_embedding (hn : n ≤ A.card) (d : Fin n → ℕ) (hd : ∀ i, d i ≠ 0)
    (f : Fin n → jets m A) (P : Fin n → ℤ[X])
    (hP : ∀ i, (P i).Monic ∧ (P i).natDegree = i.val)
    (he : ∀ i, ∀ x ∈ A, (d i : ℤ) * (f i).val x = (P i).eval x) :
    ∃ F : ((i : Fin n) → ZMod (d i)) →+ Obstruction m A, Function.Injective F := by
  classical
  have hkill (i : Fin n) : d i • project m A (f i) = 0 := by
    rw [← map_nsmul, project_zero]
    exact ⟨P i, fun x hx ↦ he i x hx⟩
  let g (i : Fin n) : ZMod (d i) →+ Obstruction m A :=
    ZMod.lift _ ⟨zmultiplesHom _ (project m A (f i)), by
      rw [zmultiplesHom_apply, natCast_zsmul, hkill]⟩
  let F : ((i : Fin n) → ZMod (d i)) →+ Obstruction m A :=
    AddMonoidHom.mk' (fun u ↦ ∑ i, g i (u i)) (by
      intro u v
      simp only [Pi.add_apply, map_add, sum_add_distrib])
  refine ⟨F, (injective_iff_map_eq_zero _).mpr ?_⟩
  intro u hu
  have aux (i : Fin n) : ∃ t : ℤ, (t : ZMod (d i)) = u i ∧ (u i = 0 → t = 0) := by
    by_cases hi : u i = 0
    · exact ⟨0, by simp [hi]⟩
    obtain ⟨t, ht⟩ := ZMod.intCast_surjective (u i)
    exact ⟨t, ht, fun h ↦ (hi h).elim⟩
  choose z hz hz0 using aux
  have hzero : project m A (∑ i, z i • f i) = 0 := by
    rw [← hu, map_sum]
    apply sum_congr rfl
    intro i _
    rw [← hz i, map_zsmul]
    simp only [g, ZMod.lift_coe, zmultiplesHom_apply]
  by_contra hne
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  let s := univ.filter (fun j ↦ u j ≠ 0)
  obtain ⟨k, hk, hmax⟩ := exists_max_image s id ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  apply (mem_filter.mp hk).2
  rw [← hz k, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact leading_dvd hn d hd f P hP he z k (fun j hj ↦
    hmax j (mem_filter.mpr ⟨mem_univ _, fun h ↦ hj (hz0 j h)⟩)) hzero

end ArithmeticJets.Interpolation
