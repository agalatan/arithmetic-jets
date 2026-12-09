module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Int.Interval
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Order.Compact

/-!
# Directions at infinity for polynomials covering all natural numbers

A lattice square contains only quadratically many points. Rescaling a small value
outside it forces a real zero of the highest homogeneous component in degree ≥ 3.
-/

@[expose] public section

set_option autoImplicit false

namespace ArithmeticJets.FueterPolya

open MvPolynomial

/-- A map attaining every natural value must take one of its first (2B + 1)² + 1
values outside the square of radius B. -/
theorem outside_lattice_box (g : ℤ × ℤ → ℚ) (h : ∀ n : ℕ, ∃ z, g z = (n : ℚ)) (B : ℕ) :
    ∃ (z : ℤ × ℤ) (n : ℕ), g z = (n : ℚ) ∧ n ≤ (2 * B + 1) ^ 2 ∧
      (B : ℤ) < max |z.1| |z.2| := by
  let f (n : ℕ) := Classical.choose (h n)
  have hf (n : ℕ) : g (f n) = (n : ℚ) := Classical.choose_spec (h n)
  have hi : Function.Injective f := by
    intro m n he
    exact Nat.cast_injective (R := ℚ) ((hf m).symm.trans ((congrArg g he).trans (hf n)))
  let I := Finset.Icc (-(B : ℤ)) (B : ℤ)
  have hI : I.card = 2 * B + 1 := by rw [Int.card_Icc]; omega
  by_contra hnone
  have hm : Set.MapsTo f (Finset.range ((2 * B + 1) ^ 2 + 1)) (I ×ˢ I : Finset _) := by
    intro n hn
    have hn' := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
    have hmax : max |(f n).1| |(f n).2| ≤ (B : ℤ) :=
      le_of_not_gt fun hgt ↦ hnone ⟨f n, n, hf n, hn', hgt⟩
    obtain ⟨hx, hy⟩ := max_le_iff.mp hmax
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp hx),
      Finset.mem_Icc.mpr (abs_le.mp hy)⟩
  have hcard := Finset.card_le_card_of_injOn f hm hi.injOn
  rw [Finset.card_range, Finset.card_product, hI, sq] at hcard
  omega

/-- Arbitrarily small values near the unit boundary force a zero on the boundary. -/
theorem compact_boundary_zero (G : (ℝ × ℝ) × ℝ → ℝ) (hc : Continuous G)
    (h : ∀ ε : ℝ, 0 < ε → ∃ (z : ℝ × ℝ) (t : ℝ),
      ‖z‖ = 1 ∧ |t| < ε ∧ |G (z, t)| < ε) :
    ∃ z : ℝ × ℝ, ‖z‖ = 1 ∧ G (z, 0) = 0 := by
  by_contra hn
  have hk := (isCompact_sphere (0 : ℝ × ℝ) 1).prod
    (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
  have hp : ∀ p ∈ Metric.sphere (0 : ℝ × ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1,
      0 < max |p.2| |G p| := by
    rintro ⟨z, t⟩ ⟨hz, _⟩
    by_cases ht : t = 0
    · subst t
      exact lt_max_of_lt_right (abs_pos.mpr fun he ↦
        hn ⟨z, mem_sphere_zero_iff_norm.mp hz, he⟩)
    · exact lt_max_of_lt_left (abs_pos.mpr ht)
  obtain ⟨δ, hδ, hmin⟩ := hk.exists_forall_le' (continuous_snd.abs.max hc.abs).continuousOn hp
  obtain ⟨z, t, hz, ht, hg⟩ := h (min δ 1) (lt_min hδ zero_lt_one)
  have ht' : |t| ≤ 1 := (ht.trans_le (min_le_right _ _)).le
  exact (max_lt (ht.trans_le (min_le_left _ _)) (hg.trans_le (min_le_left _ _))).not_ge
    (hmin (z, t) ⟨mem_sphere_zero_iff_norm.mpr hz, abs_le.mp ht'⟩)

/-- Homogenize in a third real variable, using the total degree of the input. -/
noncomputable def scaledForm (f : MvPolynomial (Fin 2) ℚ) (z : ℝ × ℝ) (t : ℝ) : ℝ :=
  ∑ m ∈ f.support, (f.coeff m : ℝ) * z.1 ^ m 0 * z.2 ^ m 1 *
    t ^ (f.totalDegree - (m 0 + m 1))

theorem scaledForm_eval (f : MvPolynomial (Fin 2) ℚ) (z : ℤ × ℤ) (R : ℝ) (hR : 0 < R) :
    scaledForm f ((z.1 : ℝ) / R, (z.2 : ℝ) / R) R⁻¹ =
      (eval ![(z.1 : ℚ), (z.2 : ℚ)] f : ℝ) / R ^ f.totalDegree := by
  rw [scaledForm, eval_eq']
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  conv_rhs => rw [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro m hm
  have hdeg := le_totalDegree hm
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at hdeg
  rw [inv_pow_sub₀ hR.ne' hdeg, pow_add, div_pow, div_pow]
  field_simp

theorem scaledForm_continuous (f : MvPolynomial (Fin 2) ℚ) :
    Continuous (fun p : (ℝ × ℝ) × ℝ ↦ scaledForm f p.1 p.2) := by
  unfold scaledForm
  refine continuous_finsetSum _ fun m _ ↦ ?_
  exact ((continuous_const.mul (continuous_fst.fst.pow _)).mul
    (continuous_fst.snd.pow _)).mul (continuous_snd.pow _)

theorem scaledForm_zero (f : MvPolynomial (Fin 2) ℚ) (z : ℝ × ℝ) :
    scaledForm f z 0 = MvPolynomial.aeval ![z.1, z.2] (homogeneousComponent f.totalDegree f) := by
  rw [scaledForm, homogeneousComponent_apply, map_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro m hm
  have hdeg : m.degree ≤ f.totalDegree := le_totalDegree hm
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hdeg ⊢
  rcases hdeg.eq_or_lt with he | hl
  · rw [ite_eq_left he, he, Nat.sub_self, pow_zero, mul_one, aeval_monomial,
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_assoc]
    rfl
  · rw [ite_eq_right hl.ne, zero_pow (Nat.sub_pos_of_lt hl).ne', mul_zero]

/-- The box count grows quadratically. At degree at least three, its contribution
after rescaling is strictly smaller than any prescribed positive tolerance. -/
theorem scaled_small {B n d : ℕ} (hd : 3 ≤ d) (hn : n ≤ (2 * B + 1) ^ 2) {z : ℤ × ℤ}
    (hz : (B : ℤ) < max |z.1| |z.2|) {ε : ℝ} (he : 0 < ε) (hb : 4 / ε < (B : ℝ)) :
    let R : ℝ := ↑(max |z.1| |z.2|)
    0 < R ∧ ‖((z.1 : ℝ) / R, (z.2 : ℝ) / R)‖ = 1 ∧ |R⁻¹| < ε ∧ |(n : ℝ) / R ^ d| < ε := by
  let R : ℝ := ↑(max |z.1| |z.2|)
  have hB : (B : ℝ) + 1 ≤ R := by
    unfold R
    exact_mod_cast (show (B : ℤ) + 1 ≤ max |z.1| |z.2| by omega)
  have hR : 1 ≤ R := by linarith [Nat.cast_nonneg (α := ℝ) B]
  have hRp : 0 < R := by linarith
  have heR : 4 < ε * R := by
    rw [div_lt_iff₀ he] at hb
    nlinarith
  refine ⟨hRp, ?_, ?_, ?_⟩
  · have hm : max |(z.1 : ℝ)| |(z.2 : ℝ)| = R := by simp [R]
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_div,
      abs_of_pos hRp, max_div_div_right hRp.le, hm, div_self hRp.ne']
  · rw [abs_of_pos (inv_pos.mpr hRp), ← one_div, div_lt_iff₀ hRp]
    linarith
  · rw [abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) / R ^ d), div_lt_iff₀ (pow_pos hRp _)]
    calc
      (n : ℝ) ≤ (2 * (B : ℝ) + 1) ^ 2 := by exact_mod_cast hn
      _ ≤ (2 * R) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = 4 * R ^ 2 := by ring
      _ < ε * R * R ^ 2 := mul_lt_mul_of_pos_right heR (by positivity)
      _ = ε * R ^ 3 := by ring
      _ ≤ ε * R ^ d := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR hd) he.le

/-- Covering the natural numbers in degree at least three forces a real direction
where the highest homogeneous component vanishes. No injectivity is needed. -/
theorem leading_zero_of_covers_nat (f : MvPolynomial (Fin 2) ℚ) (hd : 3 ≤ f.totalDegree)
    (h : ∀ n : ℕ, ∃ z : ℤ × ℤ, eval ![(z.1 : ℚ), (z.2 : ℚ)] f = (n : ℚ)) :
    ∃ z : ℝ × ℝ, ‖z‖ = 1 ∧ aeval ![z.1, z.2] (homogeneousComponent f.totalDegree f) = 0 := by
  suffices hh : ∃ z : ℝ × ℝ, ‖z‖ = 1 ∧ scaledForm f z 0 = 0 by
    simpa only [scaledForm_zero] using hh
  apply compact_boundary_zero _ (scaledForm_continuous f)
  intro ε he
  obtain ⟨B, hb⟩ := exists_nat_gt (4 / ε)
  obtain ⟨z, n, hn, hN, hz⟩ := outside_lattice_box
    (fun z ↦ eval ![(z.1 : ℚ), (z.2 : ℚ)] f) h B
  obtain ⟨hr, hunit, ht, hsmall⟩ := scaled_small hd hN hz he hb
  let R : ℝ := ↑(max |z.1| |z.2|)
  refine ⟨((z.1 : ℝ) / R, (z.2 : ℝ) / R), R⁻¹, hunit, ht, ?_⟩
  change |scaledForm f _ R⁻¹| < ε
  change eval ![(z.1 : ℚ), (z.2 : ℚ)] f = (n : ℚ) at hn
  rw [scaledForm_eval f z R hr, hn, Rat.cast_natCast]
  exact hsmall

/-- The nonvanishing hypothesis on the unit square boundary excludes both
integer-lattice range claims, even without requiring integer-valued coefficients. -/
theorem leading_nonzero_excludes_ranges (f : MvPolynomial (Fin 2) ℚ) (hd : 3 ≤ f.totalDegree)
    (hf : ∀ z : ℝ × ℝ, ‖z‖ = 1 → aeval ![z.1, z.2] (homogeneousComponent f.totalDegree f) ≠ 0) :
    let g := fun z : ℤ × ℤ ↦ eval ![(z.1 : ℚ), (z.2 : ℚ)] f
    Set.range g ≠ Set.range (Nat.cast : ℕ → ℚ) ∧
      ¬ Set.BijOn g Set.univ (Set.range (Int.cast : ℤ → ℚ)) := by
  intro g
  have hm : ¬ ∀ n : ℕ, ∃ z, g z = (n : ℚ) := by
    intro h
    obtain ⟨z, hz, he⟩ := leading_zero_of_covers_nat f hd h
    exact hf z hz he
  constructor
  · intro hr
    apply hm
    intro n
    change (n : ℚ) ∈ Set.range g
    rw [hr]
    exact ⟨n, rfl⟩
  · intro h
    apply hm
    intro n
    obtain ⟨z, _, hz⟩ := h.surjOn (show (n : ℚ) ∈ Set.range (Int.cast : ℤ → ℚ) from
      ⟨(n : ℤ), Int.cast_natCast n⟩)
    exact ⟨z, hz⟩

end ArithmeticJets.FueterPolya
