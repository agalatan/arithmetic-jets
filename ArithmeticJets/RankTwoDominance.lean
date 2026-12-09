-- ArithmeticJets/RankTwoDominance.lean
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic
public import Mathlib.Basic.Real.Basic

/-! # Real separation and dominance from two pairs of samples -/

@[expose] public section
noncomputable section
namespace ArithmeticJets.RankTwo

/-- A nonreal pair with real sum and product would be conjugate. -/
theorem real_of_gap {a b : ℂ} {s p : ℤ} (hs : a + b = (s : ℂ)) (hp : a * b = (p : ℂ))
    (hlt : ‖b‖ < ‖a‖) : a.im = 0 ∧ b.im = 0 := by
  have hi : a.im + b.im = 0 := by simpa using congrArg Complex.im hs
  have hj : a.re * b.im + a.im * b.re = 0 := by
    simpa [Complex.mul_im] using congrArg Complex.im hp
  have hz : a.im * (b.re - a.re) = 0 := by linear_combination hj - a.re * hi
  rcases mul_eq_zero.mp hz with ha | he
  · exact ⟨ha, by linarith⟩
  · have hb : b = star a := by
      apply Complex.ext
      · exact sub_eq_zero.mp he
      · change b.im = -a.im
        linarith
    exact (hlt.ne (hb ▸ norm_star a)).elim

/-- The squared modulus difference is the positive integer `s² - 2p - 2|p|`. -/
theorem modulus_gap {a b : ℂ} {s p : ℤ} (hs : a + b = (s : ℂ)) (hp : a * b = (p : ℂ))
    (hlt : ‖b‖ < ‖a‖) : ‖b‖ + 1 ≤ ‖a‖ := by
  obtain ⟨ha, hb⟩ := real_of_gap hs hp hlt
  have ht : a.re + b.re = (s : ℝ) := by simpa using congrArg Complex.re hs
  have hr : a.re * b.re = (p : ℝ) := by
    simpa [Complex.mul_re, ha] using congrArg Complex.re hp
  have hm : ‖a‖ * ‖b‖ = |(p : ℝ)| := by rw [← norm_mul, hp, Complex.norm_intCast]
  let d : ℤ := s ^ 2 - 2 * p - 2 * |p|
  have hd : (‖a‖ - ‖b‖) ^ 2 = (d : ℝ) := by
    unfold d
    push_cast
    rw [sub_sq, ← ht, ← hm, ← hr, Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply, ha, hb]
    ring
  have hpos : (0 : ℝ) < d := hd ▸ sq_pos_of_pos (sub_pos.mpr hlt)
  have hone : (1 : ℤ) ≤ d := Int.add_one_le_of_lt (by exact_mod_cast hpos : 0 < d)
  have hsq : (1 : ℝ) ≤ (‖a‖ - ‖b‖) ^ 2 := by rw [hd]; exact_mod_cast hone
  linarith [(one_le_sq_iff₀ (sub_nonneg.mpr hlt.le)).mp hsq]

/-- Pairing terms in the geometric series gives a uniform bound even for ratios near one. -/
theorem ratio_growth {q : ℝ} (hq : 1 < q) {M m : ℕ} (hM : 0 < M) (hm : 2 * M + 2 ≤ m) :
    ((M : ℝ) * (q ^ 2 - 1)) ^ 2 < q ^ m := by
  have hq0 : 0 < q := by linarith
  have geom (n : ℕ) : (n : ℝ) * (q ^ 2 - 1) * q ^ n ≤ q * ((q ^ n) ^ 2 - 1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hn : 1 ≤ q ^ n := one_le_pow₀ hq.le
      have hn' : 1 ≤ q ^ n * q := one_le_mul_of_one_le_of_one_le hn hq.le
      rw [Nat.cast_succ, pow_succ]
      have h := mul_nonneg (mul_nonneg hq0.le (sub_nonneg.mpr hq.le))
        (mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr hn'))
      linear_combination q * ih + h
  have main : (M : ℝ) * (q ^ 2 - 1) < q ^ (M + 1) := by
    apply lt_of_mul_lt_mul_right _ (pow_nonneg hq0.le M)
    rw [pow_succ q M]
    linarith only [geom M, hq0]
  have hpos : 0 < (M : ℝ) * (q ^ 2 - 1) :=
    mul_pos (by exact_mod_cast hM) (by nlinarith)
  calc
    _ < (q ^ (M + 1)) ^ 2 := pow_lt_pow_left₀ main hpos.le (by norm_num)
    _ = q ^ (2 * M + 2) := by rw [← pow_mul, show (M + 1) * 2 = 2 * M + 2 by omega]
    _ ≤ q ^ m := pow_le_pow_right₀ hq.le hm

/-- A unit gap converts the better of the two coefficient bounds into a ratio bound. -/
theorem ratio_bound {a b w : ℝ} (hb : 0 < b) (hgap : b + 1 ≤ a) {M : ℕ}
    (h0 : w ≤ (M : ℝ) * (a + 1)) (h2 : w * b ^ 2 ≤ (M : ℝ) * (a + 1)) :
    w ≤ (M : ℝ) * ((a / b) ^ 2 - 1) := by
  have ha : 0 < a := by linarith
  have step : a + b ≤ a ^ 2 - b ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ a - b - 1 by linarith) (show 0 ≤ a + b by positivity)]
  rw [div_pow, div_sub_one (by positivity : b ^ 2 ≠ 0), ← mul_div_assoc,
    le_div_iff₀ (by positivity)]
  have hM : 0 ≤ (M : ℝ) := by positivity
  rcases le_total 1 b with h | h
  · exact h2.trans (mul_le_mul_of_nonneg_left (by linarith) hM)
  · have hb2 : b ^ 2 ≤ b := by nlinarith
    calc
      _ ≤ (M : ℝ) * (a + 1) * b ^ 2 := mul_le_mul_of_nonneg_right h0 (sq_nonneg _)
      _ = (M : ℝ) * ((a + 1) * b ^ 2) := mul_assoc _ _ _
      _ ≤ (M : ℝ) * (a ^ 2 - b ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ hM
        nlinarith [mul_le_mul_of_nonneg_left (hb2.trans h) ha.le]

/-- A real sum has the strict sign of the real part of its larger summand. -/
theorem sign_of_larger {n : ℤ} {z w : ℂ} (h : (n : ℂ) = z + w) (hlt : ‖w‖ < ‖z‖) :
    0 < (n : ℝ) * z.re := by
  have hw : w = n - z := by rw [h]; ring
  have hs := pow_lt_pow_left₀ hlt (norm_nonneg w) (by norm_num : (2 : ℕ) ≠ 0)
  rw [hw, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im, Complex.intCast_re, Complex.intCast_im] at hs
  nlinarith [sq_nonneg (n : ℝ)]

/-- The nonzero integer determinant prevents either amplitude from being too small. -/
theorem det_lower {a b A B : ℂ} {D : ℤ} (hne : D ≠ 0)
    (hd : (D : ℂ) = A * B * (a - b) ^ 2) :
    ‖B‖ ≤ ‖A‖ * ‖B * (a - b)‖ ^ 2 := by
  have hl : 1 ≤ ‖(D : ℂ)‖ := by
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hne
  calc
    ‖B‖ ≤ ‖B‖ * ‖(D : ℂ)‖ := le_mul_of_one_le_right (norm_nonneg _) hl
    _ = _ := by rw [hd]; simp only [norm_mul, norm_pow]; ring

/-- The sample pairs (0,1) and (2,3) bound the same coefficient at different scales. -/
theorem amplitude_bound {x : ℕ → ℤ} {a b A B : ℂ} {M : ℕ}
    (hx : ∀ n : ℕ, (x n : ℂ) = A * a ^ n + B * b ^ n)
    (hb : b ≠ 0) (hgap : ‖b‖ + 1 ≤ ‖a‖) (hM : ∀ j : ℕ, j ≤ 3 → (x j).natAbs ≤ M) :
    ‖B * (a - b)‖ ≤ (M : ℝ) * ((‖a‖ / ‖b‖) ^ 2 - 1) := by
  have small (j : ℕ) (hj : j ≤ 3) : ‖(x j : ℂ)‖ ≤ (M : ℝ) := by
    rw [Complex.norm_intCast]
    exact_mod_cast (show |x j| ≤ (M : ℤ) by simpa using Int.ofNat_le.mpr (hM j hj))
  have pair (j : ℕ) (hj : j ≤ 2) :
      ‖B * (a - b)‖ * ‖b‖ ^ j ≤ (M : ℝ) * (‖a‖ + 1) := by
    have he : B * (a - b) * b ^ j = a * (x j : ℂ) - (x (j + 1) : ℂ) := by
      rw [hx, hx, pow_succ, pow_succ]; ring
    rw [← norm_pow, ← norm_mul, he]
    apply (norm_sub_le _ _).trans
    rw [norm_mul]
    linarith [mul_le_mul_of_nonneg_left (small j (by omega)) (norm_nonneg a),
      small (j + 1) (by omega)]
  exact ratio_bound (norm_pos_iff.mpr hb) hgap (by simpa using pair 0 (by omega))
    (pair 2 le_rfl)

/-- A strict comparison valid from index 2M+2, without computing logarithms of the roots. -/
theorem leading_sign {x : ℕ → ℤ} {a b A B : ℂ} {s p : ℤ} {M m : ℕ}
    (hx : ∀ n : ℕ, (x n : ℂ) = A * a ^ n + B * b ^ n)
    (hb : b ≠ 0) (hA : A ≠ 0) (hs : a + b = (s : ℂ)) (hp : a * b = (p : ℂ))
    (hlt : ‖b‖ < ‖a‖) (hD : x 0 * x 2 - (x 1) ^ 2 ≠ 0)
    (hd : ((x 0 * x 2 - (x 1) ^ 2 : ℤ) : ℂ) = A * B * (a - b) ^ 2)
    (hM : 0 < M) (hsmall : ∀ j : ℕ, j ≤ 3 → (x j).natAbs ≤ M) (hm : 2 * M + 2 ≤ m) :
    0 < (x m : ℝ) * (A * a ^ m).re := by
  have hb' := norm_pos_iff.mpr hb
  have hw := amplitude_bound hx hb (modulus_gap hs hp hlt) hsmall
  have hq := ratio_growth ((one_lt_div hb').mpr hlt) hM hm
  have hlt' := (pow_le_pow_left₀ (norm_nonneg _) hw 2).trans_lt hq
  have hc := (det_lower hD hd).trans_lt (mul_lt_mul_of_pos_left hlt' (norm_pos_iff.mpr hA))
  rw [div_pow, ← mul_div_assoc, lt_div_iff₀ (pow_pos hb' m)] at hc
  apply sign_of_larger (hx m)
  simpa only [norm_mul, norm_pow] using hc

end ArithmeticJets.RankTwo
