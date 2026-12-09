module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Algebra.Ring.Rat
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Tactic.Linarith

/-!
# Weighted degrees on the integer lattice

Restrict to curves with coordinates xᵢ t^(wᵢ). Integer directions detect the top
weighted part, even if some weights vanish or several monomials tie for the maximum.
-/

@[expose] public section

namespace ArithmeticJets.FueterPolya

open MvPolynomial

/-- A nonnegative power sum has nonnegative leading coefficient. Multiplication by
the test input lets us bound each lower term by the same power even when D is zero. -/
theorem leading_sum_nonneg {ι : Type*} (s : Finset ι) (c : ι → ℚ) (d : ι → ℕ) (D : ℕ)
    (hle : ∀ i ∈ s, d i ≤ D) (h : ∀ t : ℕ, 0 ≤ ∑ i ∈ s, c i * (t : ℚ) ^ d i) :
    0 ≤ ∑ i ∈ s, if d i = D then c i else 0 := by
  let lead (i : ι) := if d i = D then c i else 0
  let L := ∑ i ∈ s, lead i
  let B := ∑ i ∈ s, |c i|
  change 0 ≤ L
  by_contra! hL
  obtain ⟨t, ht⟩ := exists_nat_gt (max 1 (B / -L))
  obtain ⟨ht₁, htB⟩ := max_lt_iff.mp ht
  have ht₀ : (0 : ℚ) < t := zero_lt_one.trans ht₁
  have hneg : L * t + B < 0 := by
    rw [div_lt_iff₀ (neg_pos.mpr hL)] at htB
    linarith
  have hterm (i : ι) (hi : i ∈ s) :
      c i * (t : ℚ) ^ d i * t ≤ (lead i * t + |c i|) * (t : ℚ) ^ D := by
    by_cases hd : d i = D
    · simp only [lead, ite_eq_left hd, hd]
      rw [mul_right_comm (c i)]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg _))
        (pow_nonneg ht₀.le _)
    · simp only [lead, ite_eq_right hd, zero_mul, zero_add, mul_assoc, ← pow_succ]
      exact mul_le_mul (le_abs_self _) (pow_le_pow_right₀ ht₁.le ((hle i hi).lt_of_ne hd))
        (pow_nonneg ht₀.le _) (abs_nonneg _)
  have hu := Finset.sum_le_sum hterm
  rw [← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.sum_mul] at hu
  exact (not_lt_of_ge ((mul_nonneg (h t) ht₀.le).trans hu))
    (mul_neg_of_neg_of_pos hneg (pow_pos ht₀ D))

theorem weighted_ray_eval {σ : Type*} (w : σ → ℕ) (f : MvPolynomial σ ℚ) (x : σ → ℤ)
    (t : ℤ) :
    eval (fun i ↦ ((x i * t ^ w i : ℤ) : ℚ)) f =
      ∑ m ∈ f.support, (f.coeff m * m.prod (fun i j ↦ (x i : ℚ) ^ j)) *
        (t : ℚ) ^ (Finsupp.weight w m) := by
  rw [eval_eq]
  apply Finset.sum_congr rfl
  intro m _
  simp only [Int.cast_mul, Int.cast_pow, mul_pow, ← pow_mul, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, Finsupp.weight_apply, Finsupp.sum, Finsupp.prod,
    smul_eq_mul, Nat.mul_comm, mul_assoc]

theorem weighted_part_eval {σ : Type*} (w : σ → ℕ) (D : ℕ) (f : MvPolynomial σ ℚ)
    (x : σ → ℤ) :
    eval (fun i ↦ (x i : ℚ)) (weightedHomogeneousComponent w D f) =
      ∑ m ∈ f.support, if Finsupp.weight w m = D then
        f.coeff m * m.prod (fun i j ↦ (x i : ℚ) ^ j) else 0 := by
  rw [weightedHomogeneousComponent_apply, map_sum, Finset.sum_filter]
  simp only [eval_monomial]

/-- Some integral direction detects the highest weighted component, even for zero weights. -/
theorem weighted_top_nonzero {σ : Type*} (w : σ → ℕ) {f : MvPolynomial σ ℚ} (hf : f ≠ 0) :
    ∃ x : σ → ℤ, eval (fun i ↦ (x i : ℚ))
      (weightedHomogeneousComponent w (weightedTotalDegree w f) f) ≠ 0 := by
  obtain ⟨d, hd, he⟩ :=
    Finset.exists_mem_eq_sup f.support (support_nonempty.mpr hf) (Finsupp.weight w)
  have ht : weightedHomogeneousComponent w (weightedTotalDegree w f) f ≠ 0 := by
    apply support_nonempty.mp
    rw [support_weightedHomogeneousComponent]
    exact ⟨d, Finset.mem_filter.mpr ⟨hd, he.symm⟩⟩
  by_contra h
  apply ht
  apply funext_set (fun _ ↦ Set.range (Int.cast : ℤ → ℚ))
    (fun _ ↦ Set.infinite_range_of_injective Int.cast_injective)
  intro x hx
  choose z hz using fun i ↦ hx i (Set.mem_univ _)
  rw [map_zero, ← _root_.funext hz]
  exact not_ne_iff.mp fun hn ↦ h ⟨z, hn⟩

/-- Nonnegativity on the lattice passes to every highest weighted component. -/
theorem weighted_top_nonneg {σ : Type*} (w : σ → ℕ) {f : MvPolynomial σ ℚ}
    (h : ∀ x : σ → ℤ, 0 ≤ eval (fun i ↦ (x i : ℚ)) f) (x : σ → ℤ) :
    0 ≤ eval (fun i ↦ (x i : ℚ))
      (weightedHomogeneousComponent w (weightedTotalDegree w f) f) := by
  rw [weighted_part_eval]
  apply leading_sum_nonneg _ _ _ _ (fun _ hm ↦ le_weightedTotalDegree w hm)
  intro t
  have ht := h (fun i ↦ x i * (t : ℤ) ^ w i)
  rw [weighted_ray_eval, Int.cast_natCast] at ht
  exact ht

/-- A nonzero value of the top part cannot change sign under weighted reflection. -/
theorem lattice_weighted_even {σ : Type*} (w : σ → ℕ) {f : MvPolynomial σ ℚ}
    (h : ∀ x : σ → ℤ, 0 ≤ eval (fun i ↦ (x i : ℚ)) f) :
    Even (weightedTotalDegree w f) := by
  by_cases hf : f = 0
  · subst f
    rw [weightedTotalDegree_zero]
    exact ⟨0, rfl⟩
  obtain ⟨x, hx⟩ := weighted_top_nonzero w hf
  let D := weightedTotalDegree w f
  let g := weightedHomogeneousComponent w D f
  have hh : g.IsWeightedHomogeneous w D := weightedHomogeneousComponent_isWeightedHomogeneous D f
  have hp : 0 < eval (fun i ↦ (x i : ℚ)) g := (weighted_top_nonneg w h x).lt_of_ne hx.symm
  by_contra he
  have ho : Odd D := Nat.not_even_iff_odd.mp he
  have hr : 0 ≤ eval (fun i ↦ ((x i * (-1 : ℤ) ^ w i : ℤ) : ℚ)) g :=
    weighted_top_nonneg w h _
  rw [weighted_ray_eval] at hr
  have heq : (∑ m ∈ g.support, (g.coeff m * m.prod (fun i j ↦ (x i : ℚ) ^ j)) *
      ((-1 : ℤ) : ℚ) ^ (Finsupp.weight w m)) = -eval (fun i ↦ (x i : ℚ)) g := by
    rw [eval_eq, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro m hm
    rw [hh (mem_support_iff.mp hm), Int.cast_neg, Int.cast_one, ho.neg_pow, one_pow, mul_neg_one]
    rfl
  rw [heq] at hr
  exact (not_lt_of_ge hr) (neg_neg_of_pos hp)

/-- Changing only the constant term or negating the polynomial preserves its weighted degree. -/
theorem weighted_degree_of_support {σ : Type*} (w : σ → ℕ) {f g : MvPolynomial σ ℚ}
    (h : ∀ m : σ →₀ ℕ, m ≠ 0 → (f.coeff m = 0 ↔ g.coeff m = 0)) :
    weightedTotalDegree w f = weightedTotalDegree w g := by
  apply le_antisymm
  · apply Finset.sup_le
    intro m hm
    by_cases h0 : m = 0
    · simp [h0]
    exact le_weightedTotalDegree w (mem_support_iff.mpr
      (mt (h m h0).mpr (mem_support_iff.mp hm)))
  · apply Finset.sup_le
    intro m hm
    by_cases h0 : m = 0
    · simp [h0]
    exact le_weightedTotalDegree w (mem_support_iff.mpr
      (mt (h m h0).mp (mem_support_iff.mp hm)))

/-- An odd weighted degree forces values on both sides of any prescribed rational bound. -/
theorem odd_weighted_unbounded {σ : Type*} (w : σ → ℕ) {f : MvPolynomial σ ℚ}
    (ho : Odd (weightedTotalDegree w f)) (b : ℚ) :
    (∃ x : σ → ℤ, eval (fun i ↦ (x i : ℚ)) f < b) ∧
      ∃ y : σ → ℤ, b < eval (fun i ↦ (y i : ℚ)) f := by
  classical
  constructor
  · by_contra! h
    have hu : ∀ x : σ → ℤ, 0 ≤ eval (fun i ↦ (x i : ℚ)) (f - C b) := by
      intro x
      rw [map_sub, eval_C]
      exact sub_nonneg.mpr (h x)
    have hd : weightedTotalDegree w (f - C b) = weightedTotalDegree w f := by
      apply weighted_degree_of_support
      intro m hm
      simp [coeff_C, Ne.symm hm]
    exact (Nat.not_even_iff_odd.mpr ho) (hd ▸ lattice_weighted_even w hu)
  · by_contra! h
    have hu : ∀ x : σ → ℤ, 0 ≤ eval (fun i ↦ (x i : ℚ)) (C b - f) := by
      intro x
      rw [map_sub, eval_C]
      exact sub_nonneg.mpr (h x)
    have hd : weightedTotalDegree w (C b - f) = weightedTotalDegree w f := by
      apply weighted_degree_of_support
      intro m hm
      simp [coeff_C, Ne.symm hm]
    exact (Nat.not_even_iff_odd.mpr ho) (hd ▸ lattice_weighted_even w hu)

/-- A polynomial with precisely the natural numbers as its integer image must pass
the parity test at every weight, in particular at the total and the two partial degrees. -/
theorem natural_range_degrees (f : MvPolynomial (Fin 2) ℚ)
    (hr : Set.range (fun z : ℤ × ℤ ↦ eval ![(z.1 : ℚ), (z.2 : ℚ)] f) =
      Set.range (Nat.cast : ℕ → ℚ)) :
    (∀ w : Fin 2 → ℕ, Even (weightedTotalDegree w f)) ∧ Even f.totalDegree ∧
      ∀ i, Even (f.degreeOf i) := by
  have h (x : Fin 2 → ℤ) : 0 ≤ eval (fun i ↦ (x i : ℚ)) f := by
    have he : (fun i ↦ (x i : ℚ)) = ![(x 0 : ℚ), (x 1 : ℚ)] := by
      funext i
      exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun k ↦ Fin.elim0 k) j) i
    have hm : eval ![(x 0 : ℚ), (x 1 : ℚ)] f ∈ Set.range (Nat.cast : ℕ → ℚ) := by
      rw [← hr]
      exact ⟨(x 0, x 1), rfl⟩
    obtain ⟨n, hn⟩ := hm
    rw [he, ← hn]
    exact Nat.cast_nonneg n
  exact ⟨fun w ↦ lattice_weighted_even w h,
    by rw [← weightedTotalDegree_one]; exact lattice_weighted_even _ h,
    fun i ↦ by rw [← weightedTotalDegree_piSingle]; exact lattice_weighted_even _ h⟩

/-- If only one monomial attains the top weight, testing signs isolates each exponent. -/
theorem exposed_coeff_even {σ : Type*} (w : σ → ℕ) {f : MvPolynomial σ ℚ}
    (h : ∀ x : σ → ℤ, 0 ≤ eval (fun i ↦ (x i : ℚ))
      (weightedHomogeneousComponent w (weightedTotalDegree w f) f))
    {m : σ →₀ ℕ} (hm : m ∈ f.support) (ht : Finsupp.weight w m = weightedTotalDegree w f)
    (hu : ∀ d ∈ f.support, Finsupp.weight w d = weightedTotalDegree w f → d = m) :
    0 < f.coeff m ∧ ∀ i, Even (m i) := by
  classical
  have hmono (x : σ → ℤ) : 0 ≤ f.coeff m * m.prod (fun i j ↦ (x i : ℚ) ^ j) := by
    have hh := h x
    rw [weighted_part_eval, Finset.sum_eq_single_of_mem m hm, ite_eq_left ht] at hh
    · exact hh
    · intro d hd hne
      exact ite_eq_right (fun he ↦ hne (hu d hd he))
  have hc : 0 < f.coeff m := by
    apply lt_of_le_of_ne _ (mem_support_iff.mp hm).symm
    simpa [Finsupp.prod] using hmono (fun _ ↦ 1)
  refine ⟨hc, fun i ↦ ?_⟩
  rcases Nat.even_or_odd (m i) with hi | hi
  · exact hi
  have hh := hmono (fun j ↦ if j = i then -1 else 1)
  rw [Finsupp.prod_eq_single i] at hh
  · have hnonpos : f.coeff m ≤ 0 := by simpa [hi.neg_pow] using hh
    exact (hc.not_ge hnonpos).elim
  · intro j _ hji
    simp [hji]
  · intro _
    exact pow_zero _

end ArithmeticJets.FueterPolya
