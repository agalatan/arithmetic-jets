module

public import ArithmeticJets.FueterDyadic
public import ArithmeticJets.FueterThree

/-!
# A uniform height bound with constant log 4

The coefficient three forces a larger first gap. The next two powers in
the box control the second gap unless its endpoints tie in absolute value.
In that case parity gives an exponential lower bound.
-/

@[expose] public section

set_option autoImplicit false

namespace ArithmeticJets.FueterPolya

/-- If the second pair reaches the maximum, its coefficient gives a factor of three. -/
theorem second_dominates_four {n : ℕ} (hn : Odd n) {a b c d : ℤ} (hdb : d ≠ b)
    (he : a ^ n - c ^ n = 3 * (d ^ n - b ^ n))
    (hm : max |a| |c| ≤ max |b| |d|) :
    let m := max |b| |d|
    m ^ n < 4 * (m - 1) ^ n := by
  dsimp only
  have hp := power_gap hn hdb
  dsimp only at hp
  rw [max_comm |d|] at hp
  have hu := power_span hn ((le_max_left _ _).trans hm) ((le_max_right _ _).trans hm)
  rw [he, abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 3)] at hu
  have hm0 : 0 < max |b| |d| := by
    simp only [abs_eq_max_neg]
    omega
  have hpos := hn.pow_pos_iff.mpr hm0
  linarith

/-- Distinct endpoints congruent modulo three leave at least two unit steps. -/
theorem two_step_gap {n : ℕ} (hn : Odd n) {x y : ℤ} (hne : x ≠ y) (hd : (3 : ℤ) ∣ x - y) :
    let m := max |x| |y|
    m ^ n - (m - 2) ^ n ≤ |x ^ n - y ^ n| := by
  dsimp only
  wlog h : y < x generalizing x y
  · rw [max_comm, abs_sub_comm]
    exact this hne.symm (by omega) (by omega)
  rw [abs_of_pos (sub_pos.mpr (hn.pow_lt_pow.mpr h))]
  have he : max |x| |y| = x ∨ max |x| |y| = -y := by
    simp only [abs_eq_max_neg]
    omega
  rcases he with he | he
  · rw [he]
    exact sub_le_sub_left (hn.pow_le_pow.mpr (by omega)) _
  · rw [he, hn.neg_pow]
    have hxy : -x ^ n ≤ (-y - 2) ^ n := by
      rw [← hn.neg_pow]
      exact hn.pow_le_pow.mpr (by omega)
    linarith

/-- If the endpoints do not both attain the bound, one loses a full unit step. -/
theorem untied_span {n : ℕ} (hn : Odd n) {b d m : ℤ} (hb : |b| ≤ m - 1) (hd : |d| ≤ m - 1)
    (hu : ¬ (|b| = m - 1 ∧ |d| = m - 1)) :
    |d ^ n - b ^ n| ≤ (m - 1) ^ n + (m - 2) ^ n := by
  refine (abs_sub _ _).trans ?_
  rw [abs_pow, abs_pow]
  rcases (show |b| ≤ m - 2 ∨ |d| ≤ m - 2 by omega) with hb' | hd'
  · exact add_le_add (hn.pow_le_pow.mpr hd) (hn.pow_le_pow.mpr hb')
  · rw [add_comm]
    exact add_le_add (hn.pow_le_pow.mpr hb) (hn.pow_le_pow.mpr hd')

/-- Strict log-concavity of consecutive powers absorbs the term two steps below m. -/
theorem three_step_four {n : ℕ} (hn : Odd n) {m : ℤ} (hm : 2 ≤ m)
    (h : m ^ n ≤ 3 * (m - 1) ^ n + 4 * (m - 2) ^ n) : m ^ n < 4 * (m - 1) ^ n := by
  have hc := hn.pow_lt_pow.mpr (show m * (m - 2) < (m - 1) * (m - 1) by nlinarith)
  rw [mul_pow, mul_pow] at hc
  by_contra! hge
  have hstep : (m - 1) ^ n ≤ 4 * (m - 2) ^ n := by linarith
  have h₁ := mul_le_mul_of_nonneg_left hstep (pow_nonneg (by omega : 0 ≤ m - 1) n)
  have h₂ := mul_le_mul_of_nonneg_right hge (pow_nonneg (by omega : 0 ≤ m - 2) n)
  linarith

/-- The strict factor-four bound yields a strict logarithmic height obstruction. -/
theorem gap_log_four {n : ℕ} {m : ℝ} (hm : 1 ≤ m)
    (h : m ^ n < 4 * (m - 1) ^ n) : (n : ℝ) < m * Real.log 4 := by
  have hm0 : 0 < m := by linarith
  have hr : (m - 1) / m ≤ Real.exp (-(1 / m)) := by
    convert Real.add_one_le_exp (-(1 / m)) using 1
    field_simp
    ring
  have hh : 1 < 4 * Real.exp (n * -(1 / m)) := by
    rw [Real.exp_nat_mul]
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (div_nonneg (sub_nonneg.mpr hm) hm0.le) hr n) (by norm_num))
    rwa [div_pow, ← mul_div_assoc, lt_div_iff₀ (by positivity), one_mul]
  rw [← Real.exp_log (by norm_num : (0 : ℝ) < 4), ← Real.exp_add,
    Real.one_lt_exp_iff, mul_neg, ← mul_div_assoc, mul_one] at hh
  have hdiv : (n : ℝ) / m < Real.log 4 := by linarith
  rwa [div_lt_iff₀ hm0, mul_comm] at hdiv

/-- Opposite endpoints immediately below the maximum force a large dyadic gap. -/
theorem tied_second_large {n : ℕ} (hn : Odd n) (hn3 : 3 ≤ n) {a b c d : ℤ}
    (hac : a ≠ c) (hdb : d ≠ b) (he : a ^ n - c ^ n = 3 * (d ^ n - b ^ n))
    (hb : |b| = max |a| |c| - 1) (hd : |d| = max |a| |c| - 1) :
    (n : ℤ) ≤ max |a| |c| := by
  have hdb' := (abs_eq_abs.mp (hd.trans hb.symm)).resolve_left hdb
  have he' : a ^ n - c ^ n = -6 * b ^ n := by
    rw [he, hdb', hn.neg_pow]
    ring
  have hpar (x : ℤ) : 2 ∣ x ^ n ↔ 2 ∣ x :=
    ⟨Int.prime_two.dvd_of_dvd_pow, fun h ↦ h.trans (dvd_pow_self _ hn.pos.ne')⟩
  have hgap : 2 ∣ a - c := by
    have := hpar a
    have := hpar c
    omega
  have ha : ¬ 2 ∣ a := by
    intro ha
    have hc : 2 ∣ c := by omega
    have hbo : Odd b := by
      rw [Int.odd_iff]
      simp only [abs_eq_max_neg] at hb
      omega
    have h4 : 4 ∣ a ^ n - c ^ n :=
      (pow_dvd_pow (2 : ℤ) (by omega : 2 ≤ n)).trans
        (dvd_sub (pow_dvd_pow_of_dvd ha n) (pow_dvd_pow_of_dvd hc n))
    have hodd : Odd (b ^ n) := hbo.pow
    rw [Int.odd_iff] at hodd
    omega
  have hbe : 2 ∣ b := by
    simp only [abs_eq_max_neg] at hb
    omega
  have hpow : (2 : ℤ) ^ n ∣ a ^ n - c ^ n := by
    rw [he']
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hbe n) _
  have hn' : ¬ (2 : ℤ) ∣ (n : ℤ) := mt Int.ofNat_dvd_natCast.mp hn.not_two_dvd_nat
  rw [pow_dvd_iff_le_emultiplicity,
    emultiplicity_pow_sub_pow_of_prime Int.prime_two hgap ha hn',
    ← pow_dvd_iff_le_emultiplicity] at hpow
  have hbound := Int.le_abs_of_dvd (sub_ne_zero.mpr hac) hpow
  have hsize : 2 * n ≤ 2 ^ n := by
    have haux := (n - 1).lt_two_pow_self
    calc
      2 * n ≤ 2 * 2 ^ (n - 1) := by omega
      _ = 2 ^ n := by rw [← pow_succ', Nat.sub_add_cancel hn.pos]
  have hsize' : 2 * (n : ℤ) ≤ 2 ^ n := by exact_mod_cast hsize
  simp only [abs_eq_max_neg] at hbound ⊢
  omega

/-- The extra step on the first pair and the unequal second endpoints
together force the factor-four bound. -/
theorem first_untied_four {n : ℕ} (hn : Odd n) {a b c d : ℤ} (hac : a ≠ c)
    (he : a ^ n - c ^ n = 3 * (d ^ n - b ^ n))
    (hm : max |b| |d| < max |a| |c|)
    (hu : ¬ (|b| = max |a| |c| - 1 ∧ |d| = max |a| |c| - 1)) :
    let m := max |a| |c|
    m ^ n < 4 * (m - 1) ^ n := by
  dsimp only
  have hd := (three_dvd_pow_gap hn).mp (show 3 ∣ a ^ n - c ^ n by rw [he]; simp)
  have hlo := two_step_gap hn hac hd
  dsimp only at hlo
  rw [he, abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 3)] at hlo
  have hhi := untied_span hn (by omega) (by omega) hu
  have h2 : 2 ≤ max |a| |c| := by
    simp only [abs_eq_max_neg]
    omega
  apply three_step_four hn h2
  linarith

/-- Every distinct signed integer collision has height strictly above n / log 4. -/
theorem collision_log_four {n : ℕ} (hn : Odd n) (hn3 : 3 ≤ n) {a b c d : ℤ}
    (hne : (a, b) ≠ (c, d)) (he : a ^ n + 3 * b ^ n = c ^ n + 3 * d ^ n) :
    (n : ℝ) < (size a b c d : ℝ) * Real.log 4 := by
  have hac : a ≠ c := by
    intro h
    subst c
    exact hne (Prod.ext rfl (hn.pow_inj.mp (by dsimp; linarith)))
  have hdb : d ≠ b := by
    intro h
    subst d
    exact hac (hn.pow_inj.mp (by linarith))
  have he' : a ^ n - c ^ n = 3 * (d ^ n - b ^ n) := by linarith
  have hm : 1 ≤ size a b c d := by
    simp only [size, abs_eq_max_neg]
    omega
  by_cases ht : |b| = max |a| |c| - 1 ∧ |d| = max |a| |c| - 1
  · have hl := (tied_second_large hn hn3 hac hdb he' ht.1 ht.2).trans
      (le_max_left _ (max |b| |d|))
    have hlog : 1 < Real.log 4 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      linarith [Real.exp_one_lt_d9]
    have hn0 : (0 : ℝ) < n := by positivity
    have hu : (n : ℝ) ≤ size a b c d := by exact_mod_cast hl
    exact hu.trans_lt (lt_mul_of_one_lt_right (hn0.trans_le hu) hlog)
  have h4 : size a b c d ^ n < 4 * (size a b c d - 1) ^ n := by
    unfold size
    rcases le_or_gt (max |a| |c|) (max |b| |d|) with h | h
    · rw [max_eq_right h]
      exact second_dominates_four hn hdb he' h
    rw [max_eq_left h.le]
    exact first_untied_four hn hac he' h ht
  exact gap_log_four (by exact_mod_cast hm) (by exact_mod_cast h4)

/-- The same strict bound holds for the joint projective height of a rational point. -/
theorem offLines_log_four {n : ℕ} (ho : Odd n) (hn : 3 ≤ n) (x : Fin 4 → ℚ)
    (hs : ∑ i, coefficients i * x i ^ n = 0)
    (hoff : ∀ i j, i ≠ j → coefficients i * x i ^ n + coefficients j * x j ^ n ≠ 0) :
    (n : ℝ) < Height.mulHeight x * Real.log 4 := by
  obtain ⟨a, b, c, d, hd, hc, hu⟩ := offLines_integer_collision ho (by omega) x hs hoff
  exact (collision_log_four ho hn hd hc).trans_le
    (mul_le_mul_of_nonneg_right hu (Real.log_nonneg (by norm_num)))

/-- The weaker upper bound on possible counterexamples still suffices for injectivity. -/
theorem injective_iff_log_four {n : ℕ} (ho : Odd n) (hn : 3 ≤ n) :
    Function.Injective (fun p : ℚ × ℚ ↦ p.1 ^ n + 3 * p.2 ^ n) ↔
      ∀ x : Fin 4 → ℚ, (∑ i, coefficients i * x i ^ n) = 0 →
        (∀ i j, i ≠ j → coefficients i * x i ^ n + coefficients j * x j ^ n ≠ 0) →
          Height.mulHeight x * Real.log 4 ≤ (n : ℝ) := by
  rw [injective_iff_no_offLines ho (by omega)]
  exact ⟨fun h x hs hoff ↦ (h ⟨x, hs, hoff⟩).elim, fun h ⟨x, hs, hoff⟩ ↦
    (offLines_log_four ho hn x hs hoff).not_ge (h x hs hoff)⟩

end ArithmeticJets.FueterPolya

namespace FueterPolyaExplicit

open ArithmeticJets.FueterPolya

/-- Keep the sixfold tower and its inclusive cutoff unchanged. -/
theorem statement_iff_log_four :
    Statement ↔ ∀ n : ℕ, Odd n → (fun t : ℕ => 2 ^ t)^[6] 421 ≤ n →
      ∀ x : Fin 4 → ℚ, (∑ i, coefficients i * x i ^ n) = 0 →
        (∀ i j, i ≠ j → coefficients i * x i ^ n + coefficients j * x j ^ n ≠ 0) →
          Height.mulHeight x * Real.log 4 ≤ (n : ℝ) := by
  have h (k : ℕ) : 3 ≤ (fun t : ℕ => 2 ^ t)^[k] 421 := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (Nat.lt_two_pow_self).le
  exact forall_congr' fun n ↦ forall_congr' fun ho ↦ forall_congr' fun hn ↦
    injective_iff_log_four ho ((h 6).trans hn)

end FueterPolyaExplicit
