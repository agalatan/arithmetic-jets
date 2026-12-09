module

public import ArithmeticJets.FueterLines
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.LinearCombination

/-!
# Binary cubics cannot inject the rational plane into the rational line

At each rational point, compare rays having the same linear coefficient.
Injectivity forces the quadratic part there to be singular. The resulting
identities produce a rational direction where the leading cubic vanishes.
-/

@[expose] public section

set_option autoImplicit false

namespace ArithmeticJets.FueterPolya

open MvPolynomial in

/-- Group the support by the ten possible exponent pairs of total degree at most three. -/
theorem cubic_expansion (p : MvPolynomial (Fin 2) ℚ) (hp : p.totalDegree ≤ 3) :
    ∃ a b c d e f g h i j : ℚ, ∀ x y : ℚ, MvPolynomial.eval ![x, y] p =
      a*x^3 + b*x^2*y + c*x*y^2 + d*y^3 + e*x^2 + f*x*y + g*y^2 + h*x + i*y + j := by
  let part (a b : ℕ) (m : Fin 2 →₀ ℕ) := if m 0 = a ∧ m 1 = b then p.coeff m else 0
  let C (a b : ℕ) := ∑ m ∈ p.support, part a b m
  refine ⟨C 3 0, C 2 1, C 1 2, C 0 3, C 2 0, C 1 1, C 0 2, C 1 0, C 0 1, C 0 0, ?_⟩
  intro x y
  simp only [eval_eq', Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, C,
    Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hdeg := (le_totalDegree hm).trans hp
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at hdeg
  unfold part
  generalize m 0 = u, m 1 = v at hdeg ⊢
  have hu : u ≤ 3 := by omega
  have hv : v ≤ 3 := by omega
  interval_cases u <;> interval_cases v <;> first | omega | norm_num [mul_assoc]

open Polynomial in

/-- A rational zero of the top cubic would leave a quadratic restriction on a proper line. -/
theorem cubic_top_ne {F : ℚ × ℚ → ℚ} (hi : Function.Injective F)
    {a b c d e f g h i j : ℚ}
    (he : ∀ x y : ℚ, F (x, y) = a*x^3 + b*x^2*y + c*x*y^2 + d*y^3 +
      e*x^2 + f*x*y + g*y^2 + h*x + i*y + j)
    {u v : ℚ} (hu : u ≠ 0 ∨ v ≠ 0) : a*u^3 + b*u^2*v + c*u*v^2 + d*v^3 ≠ 0 := by
  intro hz
  let p : ℚ[X] := C (e*u^2 + f*u*v + g*v^2) * X^2 + C (h*u + i*v) * X + C j
  have hp (t : ℚ) : p.eval t = F (0 + u*t, 0 + v*t) := by
    rw [he]
    simp only [p, eval_add, eval_mul, eval_C, eval_pow, eval_X, zero_add]
    linear_combination -t ^ 3 * hz
  obtain ⟨hl, hs⟩ := line_injective_not_surjective 0 0 hu
  have hlo := proper_curve_degree hi hl hs hp
  have hhi : p.natDegree ≤ 2 := by
    refine natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le ?_ ?_) (by simp)
    · exact (natDegree_C_mul_le _ _).trans (by simp)
    · exact (natDegree_C_mul_le _ _).trans (by simp)
  omega

/-- Two second differences of the Hessian determinant force a zero of the top form. -/
theorem cubic_det_direction {a b c d e f g : ℚ}
    (hs : ∀ x y : ℚ, 4 * (3*a*x+b*y+e) * (c*x+3*d*y+g) - (2*b*x+2*c*y+f)^2 = 0) :
    ∃ u v : ℚ, (u ≠ 0 ∨ v ≠ 0) ∧ a*u^3+b*u^2*v+c*u*v^2+d*v^3 = 0 := by
  by_cases ha : a = 0
  · exact ⟨1, 0, Or.inl one_ne_zero, by simp [ha]⟩
  have hac : 3 * a * c = b ^ 2 := by
    linear_combination (hs 1 0 + hs (-1) 0 - 2 * hs 0 0) / 8
  have had : 9 * a * d = b * c := by
    linear_combination (hs 1 1 - hs 1 0 - hs 0 1 + hs 0 0) / 4
  refine ⟨-b, 3 * a, Or.inr (mul_ne_zero (by norm_num) ha), ?_⟩
  linear_combination -2 * a * b * hac + 3 * a ^ 2 * had

/-- If the linear coefficients agree, unequal quadratic and cubic coefficients
would give a second rational intersection of the rays' value polynomials. -/
theorem ray_coeff_dichotomy {F : ℚ × ℚ → ℚ} (hi : Function.Injective F)
    {u v x y A B : ℚ} (hu : u ≠ 0 ∨ v ≠ 0)
    (he : ∀ t : ℚ, F ((x+u)*t, (y+v)*t) - F (x*t, y*t) = A*t^2 + B*t^3) :
    A = 0 ∨ B = 0 := by
  by_cases ha : A = 0
  · exact Or.inl ha
  right
  by_contra hb
  let t := -A / B
  have ht : t ≠ 0 := div_ne_zero (neg_ne_zero.mpr ha) hb
  have h : F ((x+u)*t, (y+v)*t) = F (x*t, y*t) := by
    apply sub_eq_zero.mp
    rw [he, show A*t^2 + B*t^3 = (A + t*B)*t^2 by ring]
    simp [t, hb]
  have hxy := Prod.mk.inj (hi h)
  rcases hu with hu | hv
  · exact hu (add_left_cancel (show x + u = x + 0 by
      rw [add_zero]; exact mul_right_cancel₀ ht hxy.1))
  · exact hv (add_left_cancel (show y + v = y + 0 by
      rw [add_zero]; exact mul_right_cancel₀ ht hxy.2))

/-- A nonzero tangent direction must lie in the kernel of the full quadratic part.
Evaluate the cubic difference at three translated directions to rule out cancellation. -/
theorem cubic_tangent_kernel {F : ℚ × ℚ → ℚ} (hi : Function.Injective F)
    {a b c d e f g h i j : ℚ}
    (he : ∀ x y : ℚ, F (x, y) = a*x^3 + b*x^2*y + c*x*y^2 + d*y^3 +
      e*x^2 + f*x*y + g*y^2 + h*x + i*y + j)
    {u v : ℚ} (hu : u ≠ 0 ∨ v ≠ 0) (ht : h*u + i*v = 0) :
    2*e*u + f*v = 0 ∧ f*u + 2*g*v = 0 := by
  let P (x y : ℚ) := a*x^3 + b*x^2*y + c*x*y^2 + d*y^3
  let Q : ℚ := e*u^2 + f*u*v + g*v^2
  let L (x y : ℚ) := (2*e*u + f*v)*x + (f*u + 2*g*v)*y
  have hp : P u v ≠ 0 := cubic_top_ne hi he hu
  have hr (x y : ℚ) : Q + L x y = 0 ∨ P (x+u) (y+v) - P x y = 0 := by
    apply ray_coeff_dichotomy (x := x) (y := y) hi hu
    intro t
    rw [he, he]
    dsimp only [P, Q, L]
    linear_combination t * ht
  have hq : Q = 0 := by
    simpa [L, P, show a*u^3 + b*u^2*v + c*u*v^2 + d*v^3 ≠ 0 from hp] using hr 0 0
  have hz (x y : ℚ) : L x y = 0 := by
    by_contra hl
    have hc (t : ℚ) (ht' : t ≠ 0) : P (t*x+u) (t*y+v) - P (t*x) (t*y) = 0 := by
      apply (hr (t*x) (t*y)).resolve_left
      rw [hq, zero_add, show L (t*x) (t*y) = t * L x y by unfold L; ring]
      exact mul_ne_zero ht' hl
    apply hp
    have h₁ := hc 1 one_ne_zero
    have h₂ := hc (-1) (by norm_num)
    have h₃ := hc 2 (by norm_num)
    dsimp only [P] at h₁ h₂ h₃ ⊢
    linear_combination h₁ + h₂ / 3 - h₃ / 3
  exact ⟨by simpa [L] using hz 1 0, by simpa [L] using hz 0 1⟩

/-- A rational linear form has a nonzero kernel vector, even at a critical point. -/
theorem cubic_hessian_zero {F : ℚ × ℚ → ℚ} (hi : Function.Injective F)
    {a b c d e f g h i j : ℚ}
    (he : ∀ x y : ℚ, F (x, y) = a*x^3 + b*x^2*y + c*x*y^2 + d*y^3 +
      e*x^2 + f*x*y + g*y^2 + h*x + i*y + j) : 4*e*g - f^2 = 0 := by
  have hk : ∃ u v : ℚ, (u ≠ 0 ∨ v ≠ 0) ∧ h*u + i*v = 0 := by
    by_cases h0 : h = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by simp [h0]⟩
    exact ⟨-i, h, Or.inr h0, by ring⟩
  obtain ⟨u, v, hu, ht⟩ := hk
  obtain ⟨hx, hy⟩ := cubic_tangent_kernel hi he hu ht
  rcases hu with hu | hv
  · apply mul_right_cancel₀ hu
    linear_combination 2*g*hx - f*hy
  apply mul_right_cancel₀ hv
  linear_combination 2*e*hy - f*hx

/-- Translation tests the Hessian at every rational point. Its determinant cannot
vanish identically when the leading cubic is nonzero in every rational direction. -/
theorem cubic_not_injective {F : ℚ × ℚ → ℚ} {a b c d e f g h i j : ℚ}
    (he : ∀ x y : ℚ, F (x, y) = a*x^3 + b*x^2*y + c*x*y^2 + d*y^3 +
      e*x^2 + f*x*y + g*y^2 + h*x + i*y + j) : ¬ Function.Injective F := by
  intro hi
  have hs (x y : ℚ) : 4 * (3*a*x+b*y+e) * (c*x+3*d*y+g) - (2*b*x+2*c*y+f)^2 = 0 := by
    let G (z : ℚ × ℚ) := F (x + z.1, y + z.2)
    have hG : Function.Injective G := by
      intro p q hpq
      obtain ⟨hx, hy⟩ := Prod.mk.inj (hi hpq)
      exact Prod.ext (add_left_cancel hx) (add_left_cancel hy)
    apply cubic_hessian_zero hG (a := a) (b := b) (c := c) (d := d)
      (h := 3*a*x^2 + 2*b*x*y + c*y^2 + 2*e*x + f*y + h)
      (i := b*x^2 + 2*c*x*y + 3*d*y^2 + f*x + 2*g*y + i) (j := F (x,y))
    intro r s
    dsimp only [G]
    rw [he, he]
    ring
  obtain ⟨u, v, huv, hz⟩ := cubic_det_direction hs
  exact cubic_top_ne hi he huv hz

/-- An injection of the rational plane into the line must have total degree at least four. -/
theorem rational_injection_degree (p : MvPolynomial (Fin 2) ℚ)
    (hi : Function.Injective fun z : ℚ × ℚ ↦ MvPolynomial.eval ![z.1, z.2] p) :
    4 ≤ p.totalDegree := by
  by_contra! h
  obtain ⟨a, b, c, d, e, f, g, h, i, j, he⟩ := cubic_expansion p (by omega)
  exact cubic_not_injective (F := fun z : ℚ × ℚ ↦ MvPolynomial.eval ![z.1, z.2] p) he hi

/-- Exact reduction of the rational no-pairing clause to total degree at least four. -/
theorem no_pairing_iff_degree_four :
    (∀ p : MvPolynomial (Fin 2) ℚ,
      ¬ Function.Bijective fun z : ℚ × ℚ ↦ MvPolynomial.eval ![z.1, z.2] p) ↔
    (∀ p : MvPolynomial (Fin 2) ℚ, 4 ≤ p.totalDegree →
      ¬ Function.Bijective fun z : ℚ × ℚ ↦ MvPolynomial.eval ![z.1, z.2] p) :=
  ⟨fun h p _ ↦ h p, fun h p hp ↦ h p (rational_injection_degree p hp.1) hp⟩

end ArithmeticJets.FueterPolya
