module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Ring.Rat
public import Mathlib.Data.Nat.Factorization.Induction
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Integer values of binary quadratics

Every increasing arithmetic progression contains an integer outside the
values of x² + D y² for positive integral D. A prime dividing 4L²D − 1
gives the obstruction for a progression of step L.
-/

@[expose] public section

namespace ArithmeticJets.FueterPolya

/-- A prime divisor congruent to three modulo four automatically avoids the scale L. -/
theorem anisotropic_prime (D L : ℕ) (hD : 0 < D) (hL : 0 < L) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ ¬ p ∣ L ∧ (p : ℤ) ∣ (2 * (L : ℤ)) ^ 2 * D - 1 := by
  have factor (m : ℕ) (h : m % 4 = 3) : ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ p ∣ m := by
    induction m using Nat.recOnMul with
    | zero => omega
    | one => omega
    | prime p hp => exact ⟨p, hp, h, dvd_refl _⟩
    | mul a b ha hb =>
      by_cases ha' : a % 4 = 3
      · obtain ⟨p, hp, hp₃, hd⟩ := ha ha'
        exact ⟨p, hp, hp₃, dvd_mul_of_dvd_left hd _⟩
      have hb' : b % 4 = 3 := by
        rw [Nat.mul_mod] at h
        have hcases : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 := by omega
        rcases hcases with h₀ | h₁ | h₂
        · rw [h₀, zero_mul] at h
          omega
        · rw [h₁, one_mul] at h
          omega
        · rw [h₂] at h
          omega
      obtain ⟨p, hp, hp₃, hd⟩ := hb hb'
      exact ⟨p, hp, hp₃, dvd_mul_of_dvd_right hd _⟩
  have hpos : 0 < L ^ 2 * D := Nat.mul_pos (Nat.pow_pos hL) hD
  obtain ⟨p, hp, hp₃, hd⟩ := factor (4 * (L ^ 2 * D) - 1) (by omega)
  refine ⟨p, hp, hp₃, ?_, ?_⟩
  · intro h
    have hmul : p ∣ 4 * (L ^ 2 * D) :=
      dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow h (by omega : 2 ≠ 0)) _) _
    have hone := Nat.dvd_sub hmul hd
    rw [show 4 * (L ^ 2 * D) - (4 * (L ^ 2 * D) - 1) = 1 by omega] at hone
    exact hp.not_dvd_one hone
  · have he : (2 * (L : ℤ)) ^ 2 * D - 1 = ((4 * (L ^ 2 * D) - 1 : ℕ) : ℤ) := by
      rw [Int.ofNat_sub (by omega : 1 ≤ 4 * (L ^ 2 * D))]
      push_cast
      ring
    rw [he]
    exact Int.natCast_dvd_natCast.mpr hd

/-- Modulo a prime where D is a square and −1 is not, divisibility lifts one step. -/
theorem anisotropic_square_dvd {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3) {t D x y : ℤ}
    (ht : (p : ℤ) ∣ t ^ 2 * D - 1) (hd : (p : ℤ) ∣ x ^ 2 + D * y ^ 2) :
    (p : ℤ) ^ 2 ∣ x ^ 2 + D * y ^ 2 := by
  let : Fact p.Prime := ⟨hp⟩
  simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_add, Int.cast_mul,
    Int.cast_pow, Int.cast_one, sub_eq_zero] at ht hd
  have hsq : ((t : ZMod p) * x) ^ 2 = -(y : ZMod p) ^ 2 := by
    rw [mul_pow, eq_neg_of_add_eq_zero_left hd, mul_neg, ← mul_assoc, ht, one_mul]
  have hy : (y : ZMod p) = 0 := by
    by_contra h
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq' h hsq hp4
  have hx : (x : ZMod p) = 0 := by simpa [hy] using hd
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hx hy
  exact dvd_add (pow_dvd_pow_of_dvd hx 2) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hy 2) D)

/-- No positive-step progression is contained in the values of a positive binary norm. -/
theorem missing_norm_progression (D L b : ℤ) (hD : 0 < D) (hL : 0 < L) :
    ¬ ∀ n : ℕ, ∃ x y : ℤ, L * n + b = x ^ 2 + D * y ^ 2 := by
  intro h
  obtain ⟨p, hp, hp4, hpl, ht⟩ :=
    anisotropic_prime D.toNat L.toNat (by omega) (by omega)
  rw [Int.toNat_of_nonneg hD.le, Int.toNat_of_nonneg hL.le] at ht
  let : Fact p.Prime := ⟨hp⟩
  have hu : (L : ZMod p) ≠ 0 := by
    have hu' := mt (ZMod.natCast_eq_zero_iff L.toNat p).mp hpl
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hL.le] at hu'
    exact hu'
  let r : ZMod p := -(b : ZMod p) / L
  have hr : (p : ℤ) ∣ L * r.val + b := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, Int.cast_mul,
      Int.cast_natCast, ZMod.natCast_zmod_val, mul_comm, div_mul_cancel₀ _ hu, neg_add_cancel]
  have lift (n : ℕ) (hn : (p : ℤ) ∣ L * n + b) : (p : ℤ) ^ 2 ∣ L * n + b := by
    obtain ⟨x, y, he⟩ := h n
    rw [he] at hn ⊢
    exact anisotropic_square_dvd hp hp4 ht hn
  have he : L * ((r.val + p : ℕ) : ℤ) + b = L * r.val + b + (p : ℤ) * L := by
    push_cast
    ring
  have hw := lift (r.val + p) (by rw [he]; exact dvd_add hr (dvd_mul_right _ _))
  rw [he, dvd_add_right (lift r.val hr), sq] at hw
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  exact hu ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ((mul_dvd_mul_iff_left hp0).mp hw))

/-- A quadratic nonnegative at every integer has nonnegative leading coefficient.
If that coefficient vanishes, the polynomial is constant. -/
theorem nonneg_quad_coeff {a b c : ℤ} (h : ∀ t : ℤ, 0 ≤ a * t ^ 2 + b * t + c) :
    0 ≤ a ∧ (a = 0 → b = 0) := by
  have hc : 0 ≤ c := by simpa using h 0
  have hp := h (c + 1)
  have hm := h (-(c + 1))
  constructor
  · by_contra! hneg
    have ha : a ≤ -1 := by omega
    nlinarith [mul_le_mul_of_nonneg_right ha (sq_nonneg (c + 1))]
  intro ha
  rw [ha, zero_mul, zero_add] at hp hm
  rcases lt_trichotomy b 0 with hb | hb | hb
  · have hb' : b ≤ -1 := by omega
    nlinarith
  · exact hb
  · have hb' : 1 ≤ b := by omega
    nlinarith

theorem integer_quad_collision (A B C D E F : ℤ) :
    ∃ x y : ℤ, (x, y) ≠ (-x, -y) ∧
      A * x ^ 2 + B * x * y + C * y ^ 2 + D * x + E * y + F =
        A * (-x) ^ 2 + B * (-x) * (-y) + C * (-y) ^ 2 + D * (-x) + E * (-y) + F := by
  by_cases h : D = 0 ∧ E = 0
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨1, 0, by simp, by ring⟩
  refine ⟨E, -D, ?_, by ring⟩
  rw [Ne, Prod.mk.injEq]
  omega

open MvPolynomial

/-- Clear the denominators on the support before grouping the six possible monomials. -/
theorem integer_quadratic_form (f : MvPolynomial (Fin 2) ℚ) (hf : f.totalDegree ≤ 2) :
    ∃ (L : ℕ) (A B C D E F : ℤ), 0 < L ∧ ∀ x y : ℤ,
      (L : ℚ) * eval ![(x : ℚ), (y : ℚ)] f =
        ((A*x^2 + B*x*y + C*y^2 + D*x + E*y + F : ℤ) : ℚ) := by
  let L := ∏ d ∈ f.support, (f.coeff d).den
  have hL : 0 < L := by
    exact Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun d _ ↦ Rat.den_ne_zero _)
  have hcoeff (d) (hd : d ∈ f.support) : ∃ m : ℤ, (L : ℚ) * f.coeff d = m := by
    obtain ⟨k, hk⟩ : (f.coeff d).den ∣ L :=
      Finset.dvd_prod_of_mem (fun e ↦ (f.coeff e).den) hd
    refine ⟨(k : ℤ) * (f.coeff d).num, ?_⟩
    rw [hk, Nat.cast_mul, mul_comm, ← mul_assoc, Rat.mul_den_eq_num]
    push_cast
    ring
  have aux (s : Finset (Fin 2 →₀ ℕ)) (hs : s ⊆ f.support) :
      ∃ A B C D E F : ℤ, ∀ x y : ℤ,
        (L : ℚ) * (∑ d ∈ s, f.coeff d * ((x : ℚ) ^ d 0 * (y : ℚ) ^ d 1)) =
          ((A*x^2 + B*x*y + C*y^2 + D*x + E*y + F : ℤ) : ℚ) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, 0, 0, 0, 0, 0, by simp⟩
    | @insert d s hd ih =>
      obtain ⟨hd', hs'⟩ := Finset.insert_subset_iff.mp hs
      obtain ⟨A, B, C, D, E, F, h⟩ := ih hs'
      obtain ⟨m, hm⟩ := hcoeff d hd'
      have hdeg := (le_totalDegree hd').trans hf
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at hdeg
      have cases : (d 0 = 2 ∧ d 1 = 0) ∨ (d 0 = 1 ∧ d 1 = 1) ∨
          (d 0 = 0 ∧ d 1 = 2) ∨ (d 0 = 1 ∧ d 1 = 0) ∨
          (d 0 = 0 ∧ d 1 = 1) ∨ (d 0 = 0 ∧ d 1 = 0) := by omega
      obtain ⟨a, b, c, e, g, k, hk⟩ :
          ∃ a b c e g k : ℤ, ∀ x y : ℤ,
            m * (x ^ d 0 * y ^ d 1) = a*x^2 + b*x*y + c*y^2 + e*x + g*y + k := by
        rcases cases with h' | h' | h' | h' | h' | h'
        · exact ⟨m, 0, 0, 0, 0, 0, by simp [h'.1, h'.2]⟩
        · exact ⟨0, m, 0, 0, 0, 0, by simp [h'.1, h'.2, mul_assoc]⟩
        · exact ⟨0, 0, m, 0, 0, 0, by simp [h'.1, h'.2]⟩
        · exact ⟨0, 0, 0, m, 0, 0, by simp [h'.1, h'.2]⟩
        · exact ⟨0, 0, 0, 0, m, 0, by simp [h'.1, h'.2]⟩
        · exact ⟨0, 0, 0, 0, 0, m, by simp [h'.1, h'.2]⟩
      refine ⟨A + a, B + b, C + c, D + e, E + g, F + k, fun x y ↦ ?_⟩
      rw [Finset.sum_insert hd, mul_add, ← mul_assoc, hm, h]
      norm_cast
      rw [hk]
      ring
  obtain ⟨A, B, C, D, E, F, h⟩ := aux f.support (Finset.Subset.refl _)
  refine ⟨L, A, B, C, D, E, F, hL, fun x y ↦ ?_⟩
  simpa [eval_eq', Fin.prod_univ_two] using h x y

end ArithmeticJets.FueterPolya
