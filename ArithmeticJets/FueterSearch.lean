module

public import ArithmeticJets.FueterCollisions
public import Mathlib.Computability.Ackermann
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.Data.Fintype.Pi

/-!
# A conditional finite test for rational injectivity

The four-term height bound is a hypothesis throughout. Its specialization gives a
uniform bound on n times the logarithmic height of an exceptional point. The height
lower bound then bounds both the exponent and the primitive integer coordinates.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
namespace FourTermEquation

namespace Arithmetic.LevelSeven.NumberFieldForm
open NumberField Height Module
open IsDedekindDomain

/-- The four-term statement's count, named to distinguish the manuscript's external
Bombieri–Lang counting function. -/
def primeLogCount {F : Type} [Field F] [NumberField F]
    (P : HeightOneSpectrum (𝓞 F) → Prop) : ℝ :=
  ∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : P v), Real.log (Ideal.absNorm v.asIdeal)

end Arithmetic.LevelSeven.NumberFieldForm

namespace Arithmetic.PlaneOctic
open NumberField IsDedekindDomain Height Module Arithmetic.LevelSeven.NumberFieldForm

def HeightLe {F : Type} [Field F] [NumberField F] (n N : ℕ) (c x : Fin 4 → F) : Prop :=
  N * logHeight x ≤ logHeight c⁻¹ + (ack 13 28 * (primeLogCount fun v : HeightOneSpectrum (𝓞 F) =>
    ∃ i, v.valuation F (c i) ≠ 1) + ack 13 (finrank ℚ F + n) * (1 + Real.log |(discr F : ℝ)|))

def OffLines : Prop := ∀ (F : Type) [Field F] [NumberField F] (N : ℕ), 7 ≤ N → N ≠ 8 →
  ∀ c x : Fin 4 → F, (∀ i, c i ≠ 0) → ∑ i, c i * x i ^ N = 0 →
    (∀ i j, i ≠ j → c i * x i ^ N + c j * x j ^ N ≠ 0) → HeightLe 29 N c x

end Arithmetic.PlaneOctic

def Bound : Prop :=
  Arithmetic.PlaneOctic.OffLines

def Statement : Prop :=
  Bound

end FourTermEquation

namespace ArithmeticJets.FueterPolya

open NumberField Height Module IsDedekindDomain
open FourTermEquation.Arithmetic.LevelSeven.NumberFieldForm

/-- The right-hand side of the supplied height bound, specialized only in the field,
the four coefficients and the parameter 29. -/
def budget : ℝ :=
  logHeight coefficients⁻¹ + (ack 13 28 * (primeLogCount fun v : HeightOneSpectrum (𝓞 ℚ) =>
    ∃ i, v.valuation ℚ (coefficients i) ≠ 1) +
      ack 13 (finrank ℚ ℚ + 29) * (1 + Real.log |(discr ℚ : ℝ)|))

def exceptional (n : ℕ) (x : Fin 4 → ℚ) : Prop :=
  (∑ i, coefficients i * x i ^ n) = 0 ∧
    ∀ i j, i ≠ j → coefficients i * x i ^ n + coefficients j * x j ^ n ≠ 0

theorem height_budget (h : FourTermEquation.Statement) {n : ℕ} (hn : 7 ≤ n) (ho : Odd n)
    {x : Fin 4 → ℚ} (hx : exceptional n x) : n * logHeight x ≤ budget := by
  have hn8 : n ≠ 8 := by
    obtain ⟨k, hk⟩ := ho
    omega
  have hc : ∀ i, coefficients i ≠ 0 := by
    intro i
    fin_cases i <;> norm_num [coefficients]
  exact h ℚ n hn hn8 coefficients x hc hx.1 hx.2

/-- A sharper cutoff than the box bound, useful even before rounding to integers. -/
theorem exponent_budget (h : FourTermEquation.Statement) {n : ℕ} (hn : 7 ≤ n) (ho : Odd n)
    {x : Fin 4 → ℚ} (hx : exceptional n x) : n * Real.log (n / 2 : ℝ) < budget := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlo := offLines_height ho (by omega) x hx.1 hx.2
  have hl := Real.log_lt_log (by positivity : 0 < (n : ℝ) / 2)
    (show (n : ℝ) / 2 < mulHeight x by linarith)
  exact (mul_lt_mul_of_pos_left hl hn0).trans_le (height_budget h hn ho hx)

/-- Once n reaches the ceiling of the fixed budget, no exceptional point can exist. -/
theorem exponent_lt_ceiling (h : FourTermEquation.Statement) {n : ℕ} (hn : 7 ≤ n) (ho : Odd n)
    {x : Fin 4 → ℚ} (hx : exceptional n x) : n < ⌈budget⌉₊ := by
  have hn' : (7 : ℝ) ≤ n := by exact_mod_cast hn
  have hl : 1 < Real.log (n / 2 : ℝ) := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    linarith [Real.exp_one_lt_three]
  rw [Nat.lt_ceil]
  exact (lt_mul_of_one_lt_right (by linarith : (0 : ℝ) < n) hl).trans
    (exponent_budget h hn ho hx)

theorem eventual_injectivity (h : FourTermEquation.Statement) {n : ℕ} (ho : Odd n)
    (hn : max 7 ⌈budget⌉₊ ≤ n) :
    Function.Injective fun p : ℚ × ℚ ↦ p.1 ^ n + 3 * p.2 ^ n := by
  obtain ⟨hn7, hc⟩ := max_le_iff.mp hn
  rw [injective_iff_no_offLines ho (by omega)]
  exact fun ⟨x, hx⟩ ↦ (exponent_lt_ceiling h hn7 ho (x := x) hx).not_ge hc

/-- Uniform radius of the primitive integer box at exponent threshold B. -/
def radius (B : ℕ) : ℕ := ⌈Real.exp (budget / B)⌉₊

theorem height_le_radius (h : FourTermEquation.Statement) {B n : ℕ} (hb : 7 ≤ B)
    (hn : B ≤ n) (ho : Odd n) {x : Fin 4 → ℚ} (hx : exceptional n x) :
    mulHeight x ≤ radius B := by
  have hb0 : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have he : logHeight x ≤ budget / B := by
    rw [le_div_iff₀ hb0, mul_comm]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn)
      (logHeight_nonneg x)).trans (height_budget h (hb.trans hn) ho hx)
  rw [logHeight_eq_log_mulHeight, Real.log_le_iff_le_exp (mulHeight_pos x)] at he
  exact he.trans (Nat.le_ceil _)

/-- Both loops are finite. The test only compares integer powers. -/
def boxTest (B R T : ℕ) : Prop :=
  ∀ n ∈ Finset.Ico B (min (2 * R) T), Odd n →
    ∀ y ∈ Fintype.piFinset (fun _ : Fin 4 ↦ Finset.Icc (-(R : ℤ)) R),
      y 0 ^ n + 3 * y 1 ^ n = y 2 ^ n + 3 * y 3 ^ n → y 0 = y 2

theorem injective_iff_box (h : FourTermEquation.Statement) {B : ℕ} (hb : 7 ≤ B) :
    (∀ n : ℕ, Odd n → B ≤ n →
      Function.Injective fun p : ℚ × ℚ ↦ p.1 ^ n + 3 * p.2 ^ n) ↔
        boxTest B (radius B) ⌈budget⌉₊ := by
  constructor
  · intro hinj n hn ho y _ he
    have hi := hinj n ho (Finset.mem_Ico.mp hn).1
    have hh := hi (a₁ := (y 0, y 1)) (a₂ := (y 2, y 3)) (by dsimp; exact_mod_cast he)
    have h02 : (y 0 : ℚ) = y 2 := congrArg Prod.fst hh
    exact_mod_cast h02
  intro ht n ho hn
  have hn2 : 2 ≤ n := by omega
  rw [injective_iff_no_offLines ho hn2]
  rintro ⟨x, hs, hoff⟩
  have hne := (offLines_iff_ne ho hn2 x hs).mp hoff
  have hu := height_le_radius h hb hn ho (x := x) ⟨hs, hoff⟩
  have hl := offLines_height ho hn2 x hs hoff
  have hnR : n < 2 * radius B := by
    exact_mod_cast (show (n : ℝ) < 2 * radius B by linarith)
  obtain ⟨y, r, hr, hg, he⟩ := primitive_coordinates (x := x) (by
    intro hz
    exact hne (by simp [hz]))
  rw [← mulHeight_smul_eq_mulHeight x hr, ← he,
    Rat.mulHeight_eq_max_abs_of_gcd_eq_one hg] at hu
  have hy (i) : (y i : ℚ) = r * x i := congrFun he i
  have hyR : (⨆ i, |y i|) ≤ (radius B : ℤ) := by exact_mod_cast hu
  have hm : y ∈ Fintype.piFinset (fun _ : Fin 4 ↦ Finset.Icc (-(radius B : ℤ)) (radius B)) := by
    apply Fintype.mem_piFinset.mpr
    intro i
    exact Finset.mem_Icc.mpr (abs_le.mp ((Finite.le_ciSup (fun j ↦ |y j|) i).trans hyR))
  have hc : y 0 ^ n + 3 * y 1 ^ n = y 2 ^ n + 3 * y 3 ^ n := by
    norm_num [Fin.sum_univ_four, coefficients] at hs
    suffices (y 0 : ℚ) ^ n + 3 * (y 1 : ℚ) ^ n = (y 2 : ℚ) ^ n + 3 * (y 3 : ℚ) ^ n by
      exact_mod_cast this
    simp only [hy, mul_pow]
    linear_combination r ^ n * hs
  have hnT := exponent_lt_ceiling h (hb.trans hn) ho (x := x) ⟨hs, hoff⟩
  have h02 := ht n (Finset.mem_Ico.mpr ⟨hn, lt_min hnR hnT⟩) ho y hm hc
  apply hne
  apply mul_left_cancel₀ hr
  rw [← hy, ← hy, h02]

theorem explicit_iff_box (h : FourTermEquation.Statement) :
    FueterPolyaExplicit.Statement ↔
      boxTest ((fun t : ℕ => 2 ^ t)^[6] 421) (radius ((fun t : ℕ => 2 ^ t)^[6] 421))
        ⌈budget⌉₊ := by
  have hB (k : ℕ) : 7 ≤ (fun t : ℕ => 2 ^ t)^[k] 421 := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans Nat.lt_two_pow_self.le
  exact injective_iff_box h (hB 6)

end ArithmeticJets.FueterPolya
end
