-- ArithmeticJets/RankTwoSign.lean
module

public import ArithmeticJets.RankTwoCircle
public import ArithmeticJets.RankTwoDominance
public import ArithmeticJets.RankTwoIntegral

/-! # The sign bound for rank-two exponential polynomials -/

@[expose] public section
noncomputable section
namespace ArithmeticJets.RankTwo

/-- An integral solution of exact rank two has a monic integral characteristic polynomial. -/
theorem integral_pair {x : ℕ → ℤ} {a b : ℂ} (hD : x 0 * x 2 - (x 1) ^ 2 ≠ 0)
    (hrec : ∀ n : ℕ, (x (n+2) : ℂ) = (a+b) * (x (n+1) : ℂ) - a*b * (x n : ℂ)) :
    ∃ s p : ℤ, a + b = (s : ℂ) ∧ a * b = (p : ℂ) := by
  have ha := integral_of_geometric hD hrec (a := a) (by ring)
  have hb := integral_of_geometric hD hrec (a := b) (by ring)
  exact integer_coefficients (ha.add hb) (ha.mul hb) hD hrec

/-- The trace of the quotient at a zero would need more denominator than the
initial determinant can supply. -/
theorem circle_nonzero {x : ℕ → ℤ} {a b A B : ℂ} {s p : ℤ} {M m : ℕ}
    (hx : ∀ n : ℕ, (x n : ℂ) = A * a ^ n + B * b ^ n)
    (ha : a ≠ 0) (hb : b ≠ 0) (hs : a + b = (s : ℂ)) (hp : a * b = (p : ℂ))
    (he : ‖b‖ = ‖a‖) (hnt : (a / b) ^ 12 ≠ 1)
    (hD : x 0 * x 2 - (x 1) ^ 2 ≠ 0)
    (hd : ((x 0 * x 2 - (x 1) ^ 2 : ℤ) : ℂ) = A * B * (a - b) ^ 2)
    (hM : 0 < M) (hsmall : ∀ j : ℕ, j ≤ 3 → (x j).natAbs ≤ M) (hm : 2 * M + 2 ≤ m) :
    x m ≠ 0 := by
  have hz := div_ne_zero ha hb
  have hu : ‖a / b‖ = 1 := by rw [norm_div, he, div_self (norm_ne_zero_iff.mpr ha)]
  obtain ⟨c, d, h2, hc, ht⟩ := trace_fraction hz hu hnt (circle_trace ha hb hs hp)
  intro hzero
  have h0 : (x 0 : ℂ) = A + B := by simpa using hx 0
  have hm0 : A * a ^ m + B * b ^ m = 0 := by rw [← hx, hzero, Int.cast_zero]
  have hclear := circle_zero ha hb hs hp hd h0 hm0
  exact den_too_large hM hsmall hD h2 hm
    (trace_denominator hz (by omega) hc ht (by omega) hclear)

/-- Integer-valued affine times geometric sequences have no late zeros, even
without prior integrality assumptions on their complex parameters. -/
theorem affine_nonzero {x : ℕ → ℤ} {a A B : ℂ} (ha : a ≠ 0) (hB : B ≠ 0)
    (hx : ∀ n : ℕ, (x n : ℂ) = (A + B * n) * a ^ n)
    {M m : ℕ} (h1 : (x 1).natAbs ≤ M) (hm : 2 * M + 2 ≤ m) : x m ≠ 0 := by
  have hD : x 0 * x 2 - (x 1) ^ 2 ≠ 0 := by
    have he : ((x 0 * x 2 - (x 1) ^ 2 : ℤ) : ℂ) = -(B ^ 2 * a ^ 2) := by
      push_cast
      rw [hx, hx, hx]
      norm_num
      ring
    intro hz
    rw [hz, Int.cast_zero] at he
    exact (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ hB) (pow_ne_zero _ ha))) he.symm
  have hr (n : ℕ) : (x (n+2) : ℂ) = (a+a) * (x (n+1) : ℂ) - a*a * (x n : ℂ) := by
    rw [hx, hx, hx, pow_add, pow_succ]
    push_cast
    ring
  obtain ⟨s, _, hs, _⟩ := integral_pair hD hr
  obtain ⟨c, rfl⟩ := repeated_integer (integral_of_geometric hD hr (a := a) (by ring)) hs
  exact repeated_nonzero (by exact_mod_cast ha : c ≠ 0) hB hx h1 hm

/-- Either distinct frequency may lead. On the equal-modulus locus they both contribute. -/
theorem distinct_sign {x : ℕ → ℤ} {a b A B : ℂ} {M m : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hne : a ≠ b) (hA : A ≠ 0) (hB : B ≠ 0)
    (hx : ∀ n : ℕ, (x n : ℂ) = A * a ^ n + B * b ^ n)
    (hnt : (a / b) ^ 12 ≠ 1)
    (hM : 0 < M) (hsmall : ∀ j : ℕ, j ≤ 3 → (x j).natAbs ≤ M) (hm : 2 * M + 2 ≤ m) :
    0 < (x m : ℝ) * (if ‖b‖ < ‖a‖ then (A * a ^ m).re else
      if ‖a‖ < ‖b‖ then (B * b ^ m).re else (A * a ^ m + B * b ^ m).re) := by
  have hd : ((x 0 * x 2 - (x 1) ^ 2 : ℤ) : ℂ) = A * B * (a - b) ^ 2 := by
    push_cast
    rw [hx, hx, hx]
    ring
  have hD : x 0 * x 2 - (x 1) ^ 2 ≠ 0 := by
    intro hz
    rw [hz, Int.cast_zero] at hd
    exact (mul_ne_zero (mul_ne_zero hA hB) (pow_ne_zero _ (sub_ne_zero.mpr hne))) hd.symm
  have hr (n : ℕ) : (x (n+2) : ℂ) = (a+b) * (x (n+1) : ℂ) - a*b * (x n : ℂ) := by
    rw [hx, hx, hx, pow_add, pow_add, pow_succ, pow_succ]
    ring
  obtain ⟨s, p, hs, hp⟩ := integral_pair hD hr
  split
  next hlt => exact leading_sign hx hb hA hs hp hlt hD hd hM hsmall hm
  next hba =>
    split
    next hlt =>
      refine leading_sign (A := B) (B := A) (a := b) (b := a) ?_ ha hB
        ((add_comm _ _).trans hs) ((mul_comm _ _).trans hp) hlt hD ?_ hM hsmall hm
      · intro n; rw [hx, add_comm]
      · rw [hd]; ring
    next hab =>
      have hn := circle_nonzero hx ha hb hs hp (le_antisymm (le_of_not_gt hab)
        (le_of_not_gt hba)) hnt hD hd hM hsmall hm
      rw [← hx, Complex.intCast_re]
      exact mul_self_pos.mpr (by exact_mod_cast hn)

end ArithmeticJets.RankTwo
