module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.Tactic.FinCases

/-!
# A size obstruction to collisions of xⁿ + 3yⁿ

Clear a common denominator of two rational inputs. In each coordinate pair the
outermost integer power is separated from every other power by at least the last
unit step. Comparing these two gaps gives an exponential inequality and then a
linear lower bound on the size of any nontrivial collision.
-/

@[expose] public section

set_option autoImplicit false

namespace ArithmeticJets.FueterPolya

/-- The gap at the larger absolute endpoint bounds a nonzero power difference. -/
theorem power_gap {n : ℕ} (hn : Odd n) {x y : ℤ} (hne : x ≠ y) :
    let m := max |x| |y|
    m ^ n - (m - 1) ^ n ≤ |x ^ n - y ^ n| := by
  dsimp only
  wlog h : y < x generalizing x y
  · rw [max_comm, abs_sub_comm]
    exact this hne.symm (by omega)
  rw [abs_of_pos (sub_pos.mpr (hn.pow_lt_pow.mpr h))]
  have he : max |x| |y| = x ∨ max |x| |y| = -y := by
    simp only [abs_eq_max_neg]
    omega
  rcases he with he | he
  · rw [he]
    exact sub_le_sub_left (hn.pow_le_pow.mpr (by omega)) _
  · rw [he, hn.neg_pow]
    have hxy : -x ^ n ≤ (-y - 1) ^ n := by
      rw [← hn.neg_pow]
      exact hn.pow_le_pow.mpr (by omega)
    linarith

theorem power_span {n : ℕ} (hn : Odd n) {x y m : ℤ} (hx : |x| ≤ m) (hy : |y| ≤ m) :
    |x ^ n - y ^ n| ≤ 2 * m ^ n := by
  have hx' := hn.pow_le_pow.mpr hx
  have hy' := hn.pow_le_pow.mpr hy
  rw [← abs_pow] at hx' hy'
  exact (abs_sub _ _).trans (by linarith)

/-- The largest cleared coordinate, with the two first coordinates grouped together. -/
def size (a b c d : ℤ) : ℤ := max (max |a| |c|) (max |b| |d|)

/-- If the second coordinate dominates, the same argument gives the stronger factor 3. -/
theorem collision_gap {n : ℕ} (hn : Odd n) {a b c d : ℤ}
    (hne : (a, b) ≠ (c, d)) (he : a ^ n + 3 * b ^ n = c ^ n + 3 * d ^ n) :
    (size a b c d) ^ n ≤ 7 * (size a b c d - 1) ^ n := by
  have hac : a ≠ c := by
    intro h
    subst c
    exact hne (Prod.ext rfl (hn.pow_inj.mp (by dsimp; linarith)))
  have hdb : d ≠ b := by
    intro h
    subst d
    exact hac (hn.pow_inj.mp (by linarith))
  have hd : |a ^ n - c ^ n| = 3 * |d ^ n - b ^ n| := by
    rw [show a ^ n - c ^ n = 3 * (d ^ n - b ^ n) by linarith, abs_mul]
    norm_num
  unfold size
  rcases le_or_gt (max |a| |c|) (max |b| |d|) with h | h
  · rw [max_eq_right h]
    have hu := power_span hn ((le_max_left _ _).trans h) ((le_max_right _ _).trans h)
    have hl := power_gap hn hdb
    dsimp only at hl
    have hp := hn.pow_nonneg_iff.mpr ((abs_nonneg b).trans (le_max_left |b| |d|))
    rw [max_comm |d| |b|] at hl
    linarith
  · rw [max_eq_left h.le]
    have hu := power_span hn (x := d) (y := b) (m := max |a| |c| - 1)
      (by omega) (by omega)
    have hl := power_gap hn hac
    dsimp only at hl
    linarith

/-- The logarithmic estimate keeps the constant log 7 before rounding up to 2. -/
theorem exponent_le_log {n : ℕ} {m : ℝ} (hm : 1 ≤ m)
    (h : m ^ n ≤ 7 * (m - 1) ^ n) : (n : ℝ) ≤ m * Real.log 7 := by
  have hm0 : 0 < m := by linarith
  have hr : (m - 1) / m ≤ Real.exp (-(1 / m)) := by
    convert Real.add_one_le_exp (-(1 / m)) using 1
    field_simp
    ring
  have hh : 1 ≤ 7 * Real.exp (n * -(1 / m)) := by
    rw [Real.exp_nat_mul]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by exact div_nonneg (by linarith) hm0.le) hr n) (by norm_num))
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity), one_mul]
    exact h
  rw [← Real.exp_log (by norm_num : (0 : ℝ) < 7), ← Real.exp_add,
    Real.one_le_exp_iff] at hh
  have hdiv : (n : ℝ) / m ≤ Real.log 7 := by
    rw [mul_neg, ← mul_div_assoc, mul_one] at hh
    linarith
  rwa [div_le_iff₀ hm0, mul_comm] at hdiv

theorem collision_size {n : ℕ} (hn : Odd n) {a b c d : ℤ}
    (hne : (a, b) ≠ (c, d)) (he : a ^ n + 3 * b ^ n = c ^ n + 3 * d ^ n) :
    (n : ℤ) < 2 * size a b c d := by
  have hm : 1 ≤ size a b c d := by
    unfold size
    simp only [abs_eq_max_neg]
    simp only [ne_eq, Prod.mk.injEq] at hne
    omega
  have hm' : (1 : ℝ) ≤ size a b c d := by exact_mod_cast hm
  have hlog : Real.log 7 < 2 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num), show (2 : ℝ) = 1 + 1 by norm_num,
      Real.exp_add]
    nlinarith [Real.exp_one_gt_d9]
  have h := exponent_le_log (n := n) hm' (by exact_mod_cast collision_gap hn hne he)
  have ht := h.trans_lt (mul_lt_mul_of_pos_left hlog (by linarith : (0 : ℝ) < size a b c d))
  rw [mul_comm] at ht
  exact_mod_cast ht

/-- Coefficients in the order of the two input pairs. -/
def coefficients : Fin 4 → ℚ := ![1, 3, -1, -3]

/-- A rational power equal to three would have a prime numerator that is a proper power. -/
theorem pow_ne_three {n : ℕ} (hn : 2 ≤ n) (q : ℚ) : q ^ n ≠ 3 := by
  intro h
  have he : q.num.natAbs ^ n = 3 := by
    simpa [Rat.num_pow, Int.natAbs_pow] using congrArg (fun r : ℚ ↦ r.num.natAbs) h
  exact Nat.Prime.not_prime_pow hn (he.symm ▸ Nat.prime_three)

/-- Any mixed cancellation forces both coordinates to vanish. -/
theorem eq_zero_of_pow_eq_three_mul_pow {n : ℕ} (hn : 2 ≤ n) {x y : ℚ}
    (h : x ^ n = 3 * y ^ n) : x = 0 ∧ y = 0 := by
  by_cases hy : y = 0
  · have hn' : n ≠ 0 := by omega
    rw [hy, zero_pow hn', mul_zero] at h
    exact ⟨eq_zero_of_pow_eq_zero h, hy⟩
  apply False.elim
  apply pow_ne_three hn (x / y)
  rw [div_pow, div_eq_iff (pow_ne_zero n hy)]
  exact h

/-- On a zero sum of four terms, complementary pairs vanish together. -/
theorem offLines_iff_first {t : Fin 4 → ℚ} (hs : ∑ i, t i = 0) :
    (∀ i j, i ≠ j → t i + t j ≠ 0) ↔
      t 0 + t 1 ≠ 0 ∧ t 0 + t 2 ≠ 0 ∧ t 0 + t 3 ≠ 0 := by
  constructor
  · exact fun h ↦ ⟨h 0 1 (by norm_num), h 0 2 (by norm_num), h 0 3 (by norm_num)⟩
  rintro ⟨h₁, h₂, h₃⟩ i j hij he
  rw [Fin.sum_univ_four] at hs
  fin_cases i <;> fin_cases j <;> norm_num at hij <;> norm_num at he
  all_goals first | (apply h₁; linarith) | (apply h₂; linarith) | (apply h₃; linarith)

/-- A zero of the diagonal form is off the lines exactly when its first coordinates differ. -/
theorem offLines_iff_ne {n : ℕ} (ho : Odd n) (hn : 2 ≤ n) (x : Fin 4 → ℚ)
    (hs : ∑ i, coefficients i * x i ^ n = 0) :
    (∀ i j, i ≠ j → coefficients i * x i ^ n + coefficients j * x j ^ n ≠ 0) ↔
      x 0 ≠ x 2 := by
  rw [offLines_iff_first hs]
  norm_num [Fin.sum_univ_four, coefficients] at hs ⊢
  constructor
  · rintro ⟨_, h, _⟩ he
    apply h
    simp [he]
  intro hne
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h₀ := eq_zero_of_pow_eq_three_mul_pow hn (x := x 0) (y := -x 1)
      (by rw [ho.neg_pow]; linarith)
    have h₂ := eq_zero_of_pow_eq_three_mul_pow hn (x := x 2) (y := -x 3)
      (by rw [ho.neg_pow]; linarith)
    exact hne (h₀.1.trans h₂.1.symm)
  · intro h
    exact hne (ho.pow_injective (by linarith))
  · intro h
    have h₀ := eq_zero_of_pow_eq_three_mul_pow hn (x := x 0) (y := x 3) (by linarith)
    have h₂ := eq_zero_of_pow_eq_three_mul_pow hn (x := x 2) (y := x 1) (by linarith)
    exact hne (h₀.1.trans h₂.1.symm)

/-- Injectivity is precisely the absence of off-line rational points on the four-term form. -/
theorem injective_iff_no_offLines {n : ℕ} (ho : Odd n) (hn : 2 ≤ n) :
    Function.Injective (fun p : ℚ × ℚ ↦ p.1 ^ n + 3 * p.2 ^ n) ↔
      ¬ ∃ x : Fin 4 → ℚ, (∑ i, coefficients i * x i ^ n) = 0 ∧
        ∀ i j, i ≠ j → coefficients i * x i ^ n + coefficients j * x j ^ n ≠ 0 := by
  constructor
  · rintro hinj ⟨x, hs, hoff⟩
    apply (offLines_iff_ne ho hn x hs).mp hoff
    apply congrArg Prod.fst (hinj (a₁ := (x 0, x 1)) (a₂ := (x 2, x 3)) ?_)
    norm_num [Fin.sum_univ_four, coefficients] at hs ⊢
    linarith
  rintro h ⟨a, b⟩ ⟨c, d⟩ he
  change a ^ n + 3 * b ^ n = c ^ n + 3 * d ^ n at he
  have hac : a = c := by
    by_contra hne
    let x := ![a, b, c, d]
    have hs : ∑ i, coefficients i * x i ^ n = 0 := by
      norm_num [Fin.sum_univ_four, coefficients, x]
      linarith
    exact h ⟨x, hs, (offLines_iff_ne ho hn x hs).mpr hne⟩
  subst c
  exact Prod.ext rfl (ho.pow_injective (show b ^ n = d ^ n by linarith))


/-- Clear all denominators, then remove the common gcd without changing the point. -/
theorem primitive_coordinates {ι : Type*} [Fintype ι] [Nonempty ι] {x : ι → ℚ} (hx : x ≠ 0) :
    ∃ (y : ι → ℤ) (r : ℚ), r ≠ 0 ∧ Finset.univ.gcd y = 1 ∧
      (Int.cast ∘ y : ι → ℚ) = r • x := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) x
  have hb0 : ((b : ℤ) : ℚ) ≠ 0 := by
    exact_mod_cast (nonZeroDivisors.ne_zero b.property)
  have hc : ∀ i, ∃ a : ℤ, (a : ℚ) = (b : ℤ) * x i := by
    intro i
    obtain ⟨a, ha⟩ := hb i
    exact ⟨a, by simpa [Algebra.smul_def] using ha⟩
  choose z hz using hc
  obtain ⟨y, hy, hg⟩ := Finset.extract_gcd z Finset.univ_nonempty
  have he (i : ι) : ((Finset.univ.gcd z : ℤ) : ℚ) * y i = (b : ℤ) * x i := by
    rw [← Int.cast_mul, ← hy i (Finset.mem_univ _), hz]
  have hg0 : ((Finset.univ.gcd z : ℤ) : ℚ) ≠ 0 := by
    intro h
    apply hx
    ext i
    simpa [h, hb0] using (he i).symm
  refine ⟨y, (b : ℤ) / ((Finset.univ.gcd z : ℤ) : ℚ), div_ne_zero hb0 hg0, hg, ?_⟩
  ext i
  simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul]
  rw [div_mul_eq_mul_div, eq_div_iff hg0, mul_comm, he]

/-- Transfer a rational collision to the integer box of its projective height. -/
theorem offLines_integer_collision {n : ℕ} (ho : Odd n) (hn : 2 ≤ n) (x : Fin 4 → ℚ)
    (hs : ∑ i, coefficients i * x i ^ n = 0)
    (hoff : ∀ i j, i ≠ j → coefficients i * x i ^ n + coefficients j * x j ^ n ≠ 0) :
    ∃ a b c d : ℤ, (a, b) ≠ (c, d) ∧ a ^ n + 3 * b ^ n = c ^ n + 3 * d ^ n ∧
      (size a b c d : ℝ) ≤ Height.mulHeight x := by
  have hne := (offLines_iff_ne ho hn x hs).mp hoff
  obtain ⟨y, r, hr, hg, he⟩ := primitive_coordinates (x := x) (by
    intro h
    exact hne (by simp [h]))
  have hy (i) : (y i : ℚ) = r * x i := congrFun he i
  have hd : (y 0, y 1) ≠ (y 2, y 3) := by
    intro h
    have hh : (y 0 : ℚ) = y 2 := by exact_mod_cast (congrArg Prod.fst h : y 0 = y 2)
    rw [hy, hy] at hh
    exact hne (mul_left_cancel₀ hr hh)
  have hc : y 0 ^ n + 3 * y 1 ^ n = y 2 ^ n + 3 * y 3 ^ n := by
    norm_num [Fin.sum_univ_four, coefficients] at hs
    suffices (y 0 : ℚ) ^ n + 3 * (y 1 : ℚ) ^ n = (y 2 : ℚ) ^ n + 3 * (y 3 : ℚ) ^ n by
      exact_mod_cast this
    simp only [hy, mul_pow]
    linear_combination r ^ n * hs
  refine ⟨y 0, y 1, y 2, y 3, hd, hc, ?_⟩
  rw [← Height.mulHeight_smul_eq_mulHeight x hr, ← he,
    Rat.mulHeight_eq_max_abs_of_gcd_eq_one hg]
  have hu : size (y 0) (y 1) (y 2) (y 3) ≤ ⨆ i, |y i| := by
    unfold size
    have h (i : Fin 4) := Finite.le_ciSup (fun j ↦ |y j|) i
    exact max_le (max_le (h 0) (h 2)) (max_le (h 1) (h 3))
  exact_mod_cast hu

/-- Every off-line solution has large projective height, independent of the chosen scale. -/
theorem offLines_height {n : ℕ} (ho : Odd n) (hn : 2 ≤ n) (x : Fin 4 → ℚ)
    (hs : ∑ i, coefficients i * x i ^ n = 0)
    (hoff : ∀ i j, i ≠ j → coefficients i * x i ^ n + coefficients j * x j ^ n ≠ 0) :
    (n : ℝ) < 2 * Height.mulHeight x := by
  obtain ⟨a, b, c, d, hd, hc, hu⟩ := offLines_integer_collision ho hn x hs hoff
  have ht : (n : ℝ) < 2 * (size a b c d : ℝ) := by exact_mod_cast collision_size ho hd hc
  exact ht.trans_le (mul_le_mul_of_nonneg_left hu (by norm_num))

/-- It suffices to bound the height of off-line points by half the exponent. -/
theorem injective_iff_height_bound {n : ℕ} (ho : Odd n) (hn : 2 ≤ n) :
    Function.Injective (fun p : ℚ × ℚ ↦ p.1 ^ n + 3 * p.2 ^ n) ↔
      ∀ x : Fin 4 → ℚ, (∑ i, coefficients i * x i ^ n) = 0 →
        (∀ i j, i ≠ j → coefficients i * x i ^ n + coefficients j * x j ^ n ≠ 0) →
          2 * Height.mulHeight x ≤ (n : ℝ) := by
  rw [injective_iff_no_offLines ho hn]
  exact ⟨fun h x hs hoff ↦ (h ⟨x, hs, hoff⟩).elim, fun h ⟨x, hs, hoff⟩ ↦
    (offLines_height ho hn x hs hoff).not_ge (h x hs hoff)⟩

end ArithmeticJets.FueterPolya

namespace FueterPolyaExplicit

namespace Arithmetic.Deduction.RationalValues

def InjectiveFrom (z : ℕ) : Prop := ∀ n : ℕ, Odd n → (fun x : ℕ => 2 ^ x)^[6] z ≤ n →
  Function.Injective fun p : ℚ × ℚ => p.1 ^ n + 3 * p.2 ^ n

end Arithmetic.Deduction.RationalValues

def Statement : Prop :=
  Arithmetic.Deduction.RationalValues.InjectiveFrom 421

open ArithmeticJets.FueterPolya

/-- Keep the sixfold tower symbolic. The upper height bound remains open. -/
theorem statement_iff_height_bound :
    Statement ↔ ∀ n : ℕ, Odd n → (fun t : ℕ => 2 ^ t)^[6] 421 ≤ n →
      ∀ x : Fin 4 → ℚ, (∑ i, coefficients i * x i ^ n) = 0 →
        (∀ i j, i ≠ j → coefficients i * x i ^ n + coefficients j * x j ^ n ≠ 0) →
          2 * Height.mulHeight x ≤ (n : ℝ) := by
  have h (k : ℕ) : 2 ≤ (fun t : ℕ => 2 ^ t)^[k] 421 := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (Nat.lt_two_pow_self).le
  exact forall_congr' fun n ↦ forall_congr' fun ho ↦ forall_congr' fun hn ↦
    injective_iff_height_bound ho ((h 6).trans hn)

end FueterPolyaExplicit
