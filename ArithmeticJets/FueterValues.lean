module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Int.Basic

/-!
# Missing values of rational polynomials with diagonal leading form

At large p-adic inputs, the leading terms have distinct valuations modulo the degree.
Reciprocal powers with exponent one more than a multiple of the degree avoid both classes.
-/

@[expose] public section

namespace ArithmeticJets.FueterPolya

/-- The valuation of the target cannot be the valuation of either leading term. -/
theorem inverse_class_gap {n : ℕ} (hn : 3 ≤ n) (k : ℕ) (u : ℤ) :
    -((n : ℤ) * k + 1) ≠ n * u ∧ -((n : ℤ) * k + 1) ≠ 1 + n * u := by
  constructor
  · intro h
    have hd : (n : ℤ) ∣ 1 := ⟨-u - k, by linarith⟩
    have := Int.eq_zero_of_dvd_of_nonneg_of_lt (by norm_num) (by omega) hd
    omega
  · intro h
    have hd : (n : ℤ) ∣ 2 := ⟨-u - k, by linarith⟩
    have := Int.eq_zero_of_dvd_of_nonneg_of_lt (by norm_num) (by omega) hd
    omega

/-- Below any valuation threshold there is a rational number in a missing class. -/
theorem missing_class_below {p n : ℕ} (hp : p.Prime) (hn : 3 ≤ n) (B : ℤ) :
    ∃ z : ℚ, z ≠ 0 ∧ padicValRat p z < B ∧
      ∀ u : ℤ, padicValRat p z ≠ n * u ∧ padicValRat p z ≠ 1 + n * u := by
  have : Fact p.Prime := ⟨hp⟩
  let k := B.natAbs
  refine ⟨((p : ℚ) ^ (n * k + 1))⁻¹, inv_ne_zero (pow_ne_zero _ (by exact_mod_cast hp.ne_zero)), ?_⟩
  rw [padicValRat.self_pow_inv]
  push_cast
  refine ⟨?_, inverse_class_gap hn k⟩
  have hk : -(k : ℤ) ≤ B := by unfold k; omega
  have hnk := Nat.mul_le_mul_right k (show 1 ≤ n by omega)
  rw [one_mul] at hnk
  have : (k : ℤ) ≤ n * (k : ℤ) := by exact_mod_cast hnk
  omega

open MvPolynomial

/-- A common lower bound for the valuations of the nonzero summands survives any
cancellations provided that the final sum is nonzero. -/
theorem padic_sum_lower_bound {ι : Type*} {p : ℕ} [Fact p.Prime] {s : Finset ι}
    {f : ι → ℚ} {B : ℤ} (h : ∀ i ∈ s, f i ≠ 0 → B ≤ padicValRat p (f i))
    (hne : ∑ i ∈ s, f i ≠ 0) : B ≤ padicValRat p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hne
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha] at hne ⊢
    have h₁ := h a (Finset.mem_insert_self _ _)
    have h₂ := ih (fun i hi ↦ h i (Finset.mem_insert_of_mem hi))
    by_cases h₀ : f a = 0
    · rw [h₀, zero_add] at hne ⊢
      exact h₂ hne
    by_cases hs : ∑ i ∈ s, f i = 0
    · rw [hs, add_zero]
      exact h₁ h₀
    exact (le_min (h₁ h₀) (h₂ hs)).trans (padicValRat.min_le_padicValRat_add hne)

/-- A polynomial of degree below n loses at most n − 1 times a common denominator
valuation, up to a constant depending only on the coefficients and the prime. -/
theorem eval_padic_lower_bound (p : ℕ) [Fact p.Prime] {n : ℕ} (F : MvPolynomial (Fin 2) ℚ)
    (hF : F.totalDegree < n) :
    ∃ C : ℤ, ∀ x y : ℚ, ∀ m : ℤ, m ≤ 0 →
      (x ≠ 0 → m ≤ padicValRat p x) → (y ≠ 0 → m ≤ padicValRat p y) →
      eval ![x, y] F ≠ 0 → C + ((n : ℤ) - 1) * m ≤ padicValRat p (eval ![x, y] F) := by
  let S := insert (0 : ℤ) (F.support.image fun d ↦ padicValRat p (F.coeff d))
  refine ⟨S.min' (Finset.insert_nonempty _ _), ?_⟩
  intro x y m hm hx hy
  have hx' : m ≤ padicValRat p x := by
    rcases eq_or_ne x 0 with rfl | h
    · simpa using hm
    exact hx h
  have hy' : m ≤ padicValRat p y := by
    rcases eq_or_ne y 0 with rfl | h
    · simpa using hm
    exact hy h
  simp only [eval_eq', Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  apply padic_sum_lower_bound
  intro d hd hne
  have hd' := le_totalDegree hd
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at hd'
  have hexp : (d 0 : ℤ) + d 1 ≤ (n : ℤ) - 1 := by omega
  obtain ⟨hc, hxy⟩ := mul_ne_zero_iff.mp hne
  obtain ⟨hx0, hy0⟩ := mul_ne_zero_iff.mp hxy
  rw [padicValRat.mul hc hxy, padicValRat.mul hx0 hy0, padicValRat.pow, padicValRat.pow]
  refine add_le_add (Finset.min'_le S _ ?_) ?_
  · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hd)
  refine (mul_le_mul_of_nonpos_right hexp hm).trans ?_
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hx' (Int.natCast_nonneg _))
    (mul_le_mul_of_nonneg_left hy' (Int.natCast_nonneg _))

theorem diagonal_valuation {p n : ℕ} (hp : p.Prime) (hn : 3 ≤ n) {x y : ℚ}
    (h : x ≠ 0 ∨ y ≠ 0) :
    x ^ n + (p : ℚ) * y ^ n ≠ 0 ∧
    ((x ≠ 0 ∧ padicValRat p (x ^ n + (p : ℚ) * y ^ n) = (n : ℤ) * padicValRat p x) ∨
      (y ≠ 0 ∧ padicValRat p (x ^ n + (p : ℚ) * y ^ n) = 1 + (n : ℤ) * padicValRat p y)) ∧
    (x ≠ 0 → padicValRat p (x ^ n + (p : ℚ) * y ^ n) ≤ (n : ℤ) * padicValRat p x) ∧
    (y ≠ 0 → padicValRat p (x ^ n + (p : ℚ) * y ^ n) ≤ 1 + (n : ℤ) * padicValRat p y) := by
  let : Fact p.Prime := ⟨hp⟩
  have hn0 : n ≠ 0 := by omega
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  by_cases hy : y = 0
  · have hx : x ≠ 0 := h.resolve_right (not_not.mpr hy)
    simp [hy, hn0, hx]
  have hyv : padicValRat p ((p : ℚ) * y ^ n) = 1 + (n : ℤ) * padicValRat p y := by
    rw [padicValRat.mul hp0 (pow_ne_zero n hy), padicValRat.self hp.one_lt, padicValRat.pow]
  by_cases hx : x = 0
  · simp [hx, hn0, hyv, hy, hp0]
  have hne : padicValRat p (x ^ n) ≠ padicValRat p ((p : ℚ) * y ^ n) := by
    rw [padicValRat.pow, hyv]
    intro heq
    have hd : (n : ℤ) ∣ 1 :=
      ⟨padicValRat p x - padicValRat p y, by rw [mul_sub, heq, add_sub_cancel_right]⟩
    have hd' : n ∣ 1 := by exact_mod_cast hd
    have := Nat.dvd_one.mp hd'
    omega
  have hs : x ^ n + (p : ℚ) * y ^ n ≠ 0 := by
    intro heq
    apply hne
    rw [eq_neg_of_add_eq_zero_left heq, padicValRat.neg]
  have hmin := padicValRat.add_eq_min hs (pow_ne_zero n hx)
    (mul_ne_zero hp0 (pow_ne_zero n hy)) hne
  rw [padicValRat.pow, hyv] at hmin
  refine ⟨hs, ?_, fun _ => hmin.trans_le (min_le_left _ _),
    fun _ => hmin.trans_le (min_le_right _ _)⟩
  rcases le_total ((n : ℤ) * padicValRat p x) (1 + (n : ℤ) * padicValRat p y) with hl | hr
  · exact Or.inl ⟨hx, hmin.trans (min_eq_left hl)⟩
  · exact Or.inr ⟨hy, hmin.trans (min_eq_right hr)⟩

theorem diagonal_eq_zero_iff {p n : ℕ} (hp : p.Prime) (hn : 3 ≤ n) {x y : ℚ} :
    x ^ n + (p : ℚ) * y ^ n = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro hs
    by_contra h
    exact (diagonal_valuation hp hn (not_and_or.mp h)).1 hs
  · rintro ⟨rfl, rfl⟩
    simp [zero_pow (show n ≠ 0 by omega)]

/-- A nonzero diagonal value in the bounded region has a uniform valuation bound. -/
theorem diagonal_lower {p n : ℕ} (hp : p.Prime) (hn : 3 ≤ n) {x y : ℚ} {m : ℤ}
    (hm : m ≤ 0) (hx : m ≤ padicValRat p x) (hy : m ≤ padicValRat p y) :
    (n : ℤ) * m ≤ padicValRat p (x ^ n + (p : ℚ) * y ^ n) := by
  by_cases h : x ≠ 0 ∨ y ≠ 0
  · rcases (diagonal_valuation hp hn h).2.1 with ⟨_, he⟩ | ⟨_, he⟩
    · rw [he]
      exact mul_le_mul_of_nonneg_left hx (by positivity)
    rw [he]
    exact (mul_le_mul_of_nonneg_left hy (Int.natCast_nonneg n)).trans (by omega)
  have he := (diagonal_eq_zero_iff hp hn (x := x) (y := y)).mpr (by tauto)
  rw [he, padicValRat.zero]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hm

/-- In the unbounded region a dominant coordinate gives a matching upper bound. -/
theorem diagonal_upper {p n : ℕ} (hp : p.Prime) (hn : 3 ≤ n) {x y : ℚ}
    (hm : min (padicValRat p x) (padicValRat p y) < 0) :
    x ^ n + (p : ℚ) * y ^ n ≠ 0 ∧ padicValRat p (x ^ n + (p : ℚ) * y ^ n) ≤
      1 + (n : ℤ) * min (padicValRat p x) (padicValRat p y) := by
  rcases le_total (padicValRat p x) (padicValRat p y) with h | h
  · rw [min_eq_left h] at hm ⊢
    have hx : x ≠ 0 := by intro he; simp [he] at hm
    obtain ⟨hs, _, hl, _⟩ := diagonal_valuation hp hn (Or.inl hx : x ≠ 0 ∨ y ≠ 0)
    exact ⟨hs, (hl hx).trans (by omega)⟩
  rw [min_eq_right h] at hm ⊢
  have hy : y ≠ 0 := by intro he; simp [he] at hm
  obtain ⟨hs, _, _, hr⟩ := diagonal_valuation hp hn (Or.inr hy : x ≠ 0 ∨ y ≠ 0)
  exact ⟨hs, hr hy⟩

/-- Sufficiently negative valuations in the image come from a leading term.
The threshold depends on the lower-degree coefficients. -/
theorem leading_valuation_classes {p n : ℕ} (hp : p.Prime) (hn : 3 ≤ n)
    (F : MvPolynomial (Fin 2) ℚ) (hF : F.totalDegree < n) :
    ∃ B : ℤ, ∀ x y : ℚ, ∀ z : ℚ, z = x ^ n + (p : ℚ) * y ^ n + eval ![x, y] F →
      padicValRat p z < B →
      ∃ u : ℤ, padicValRat p z = n * u ∨ padicValRat p z = 1 + n * u := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨C, hC⟩ := eval_padic_lower_bound p F hF
  let M := min 0 (C - 1)
  have hM : M ≤ 0 := min_le_left _ _
  have hMC : M ≤ C - 1 := min_le_right _ _
  have hB := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg n) hM
  refine ⟨(n : ℤ) * M, ?_⟩
  rintro x y _ rfl hz
  have hz0 : x ^ n + (p : ℚ) * y ^ n + eval ![x, y] F ≠ 0 := by
    intro he
    rw [he, padicValRat.zero] at hz
    omega
  let m := min (padicValRat p x) (padicValRat p y)
  have hx : m ≤ padicValRat p x := min_le_left _ _
  have hy : m ≤ padicValRat p y := min_le_right _ _
  have hm : m < M := by
    by_contra! h
    have hs := diagonal_lower hp hn hM (h.trans hx) (h.trans hy)
    have ht : (n : ℤ) * M ≤ padicValRat p (eval ![x, y] F) := by
      by_cases he : eval ![x, y] F = 0
      · rwa [he, padicValRat.zero]
      exact le_trans (by linarith) (hC x y M hM (fun _ ↦ h.trans hx) (fun _ ↦ h.trans hy) he)
    exact hz.not_ge ((le_min hs ht).trans (padicValRat.min_le_padicValRat_add hz0))
  have hm0 := hm.trans_le hM
  obtain ⟨hs, hu⟩ := diagonal_upper hp hn (x := x) (y := y) hm0
  have he : padicValRat p (x ^ n + (p : ℚ) * y ^ n + eval ![x, y] F) =
      padicValRat p (x ^ n + (p : ℚ) * y ^ n) := by
    by_cases ht : eval ![x, y] F = 0
    · rw [ht, add_zero]
    apply padicValRat.add_eq_of_lt hz0 hs ht
    refine hu.trans_lt (lt_of_lt_of_le ?_ (hC x y m hm0.le (fun _ ↦ hx) (fun _ ↦ hy) ht))
    change 1 + (n : ℤ) * m < _
    linarith
  rw [he]
  have hxy := not_and_or.mp (mt (diagonal_eq_zero_iff hp hn).mpr hs)
  rcases (diagonal_valuation hp hn hxy).2.1 with ⟨_, hl⟩ | ⟨_, hr⟩
  · exact ⟨_, Or.inl hl⟩
  · exact ⟨_, Or.inr hr⟩

/-- Arbitrary terms of smaller degree cannot make this diagonal form surjective. -/
theorem diagonal_not_surjective {p n : ℕ} (hp : p.Prime) (hn : 3 ≤ n)
    (F : MvPolynomial (Fin 2) ℚ) (hF : F.totalDegree < n) :
    ¬ Function.Surjective fun z : ℚ × ℚ ↦
      z.1 ^ n + (p : ℚ) * z.2 ^ n + eval ![z.1, z.2] F := by
  obtain ⟨B, hB⟩ := leading_valuation_classes hp hn F hF
  obtain ⟨z, _, hlt, hmiss⟩ := missing_class_below hp hn B
  intro hs
  obtain ⟨⟨x, y⟩, he⟩ := hs z
  obtain ⟨u, hu⟩ := hB x y z he.symm hlt
  exact hu.elim (hmiss u).1 (hmiss u).2

/-- Exclude this entire leading-form family from the rational pairing problem. -/
theorem diagonal_not_pairing {p n : ℕ} (hp : p.Prime) (hn : 3 ≤ n)
    (F : MvPolynomial (Fin 2) ℚ) (hF : F.totalDegree < n) :
    ¬ Function.Bijective fun z : ℚ × ℚ ↦
      eval ![z.1, z.2] (X 0 ^ n + C (p : ℚ) * X 1 ^ n + F) := by
  intro h
  apply diagonal_not_surjective hp hn F hF
  simpa only [map_add, map_mul, map_pow, eval_X, eval_C, Matrix.cons_val_zero,
    Matrix.cons_val_one] using h.2

end ArithmeticJets.FueterPolya
