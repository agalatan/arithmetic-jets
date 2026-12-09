-- ArithmeticJets/HeightControl.lean
module

public import Mathlib.RingTheory.Polynomial.Radical
public import Mathlib.Tactic.LinearCombination
public import Mathlib.RingTheory.Polynomial.Wronskian
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith

/-!
# The height argument in Mason–Stothers

Height is additive on nonzero products. Its triangle cost is zero over
polynomials and log 2 over the integers. Only three local operator conditions
are used, with nonvanishing required separately. No global derivation law is needed.
-/

@[expose] public section
noncomputable section

namespace ArithmeticJets

/-- The arithmetic Wronskian of two sites. -/
def wronskian {R : Type*} [CommRing R] (D : R → R) (a c : R) : R :=
  c * D a - a * D c

namespace HeightControl

open EuclideanDomain UniqueFactorizationMonoid

/-- Logarithmic size on nonzero elements, with an explicit triangle cost.
The value assigned to zero is immaterial. -/
structure Height (R : Type*) [CommRing R] where
  h : R → ℝ
  cost : ℝ
  nonneg : ∀ {x}, x ≠ 0 → 0 ≤ h x
  mul : ∀ {x y}, x ≠ 0 → y ≠ 0 → h (x*y) = h x + h y
  sub : ∀ {x y M}, x-y ≠ 0 → (x ≠ 0 → h x ≤ M) → (y ≠ 0 → h y ≤ M) →
    h (x-y) ≤ M + cost

variable {R : Type*} [EuclideanDomain R] [NormalizationMonoid R] [UniqueFactorizationMonoid R]

def peak (H : Height R) (a b c : R) := max (H.h a) (max (H.h b) (H.h c))

/-- The three conditions are checked only at the given triple. A negative budget saves
height, while a positive budget allows a controlled loss. -/
structure Test (H : Height R) (D : R → R) (a b c : R) (budget : ℝ) : Prop where
  identity : wronskian D a c = wronskian D a b ∧ wronskian D a c = wronskian D c b
  poles : ∀ x ∈ ({a,b,c} : Set R), divRadical x ∣ D x
  size : ∀ x ∈ ({a,b,c} : Set R), D x ≠ 0 → H.h (D x) ≤ H.h x + budget

variable {H : Height R} {D : R → R} {a b c : R} {budget : ℝ}

lemma Test.divides (T : Test H D a b c budget) (hab : IsCoprime a b) (hs : a+b=c) :
    divRadical (a*b*c) ∣ wronskian D a c := by
  have hac : IsCoprime a c := by
    rw [← hs, add_comm]
    simpa using hab.add_mul_left_right 1
  have hbc : IsCoprime b c := by
    rw [← hs]
    simpa using hab.symm.add_mul_left_right 1
  rw [divRadical_mul (hac.mul_left hbc), divRadical_mul hab]
  refine (hac.divRadical.mul_left hbc.divRadical).mul_dvd (hab.divRadical.mul_dvd ?_ ?_) ?_
  · exact dvd_sub (dvd_mul_of_dvd_right (T.poles a (by simp)) _)
      (dvd_mul_of_dvd_left (divRadical_dvd_self a) _)
  · rw [T.identity.1]
    exact dvd_sub (dvd_mul_of_dvd_left (divRadical_dvd_self b) _)
      (dvd_mul_of_dvd_right (T.poles b (by simp)) _)
  · exact dvd_sub (dvd_mul_of_dvd_left (divRadical_dvd_self c) _)
      (dvd_mul_of_dvd_right (T.poles c (by simp)) _)

lemma Test.pair_bound (T : Test H D a b c budget) (hw : wronskian D a c ≠ 0)
    {x y : R} (hx : x ∈ ({a,b,c} : Set R)) (hy : y ∈ ({a,b,c} : Set R))
    (he : wronskian D a c = wronskian D x y) :
    H.h (wronskian D a c) ≤ H.h x + H.h y + budget + H.cost := by
  rw [he] at hw ⊢
  apply H.sub hw
  · intro hn
    obtain ⟨hl, hr⟩ := mul_ne_zero_iff.mp hn
    rw [H.mul hl hr]
    linarith [T.size x hx hr]
  · intro hn
    obtain ⟨hl, hr⟩ := mul_ne_zero_iff.mp hn
    rw [H.mul hl hr]
    linarith [T.size y hy hr]

/-- The sharp additive inequality. Nonvanishing is the separability input. -/
theorem Test.abc (T : Test H D a b c budget) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : IsCoprime a b) (hs : a+b=c) (hw : wronskian D a c ≠ 0) :
    peak H a b c ≤ H.h (radical (a*b*c)) + budget + H.cost := by
  have hd : H.h (divRadical (a*b*c)) ≤ H.h (wronskian D a c) := by
    obtain ⟨z, hz⟩ := T.divides hab hs
    rw [hz] at hw ⊢
    obtain ⟨hl, hr⟩ := mul_ne_zero_iff.mp hw
    rw [H.mul hl hr]
    exact le_add_of_nonneg_right (H.nonneg hr)
  have he : H.h (divRadical (a*b*c)) + H.h (radical (a*b*c)) = H.h a + H.h b + H.h c := by
    rw [← H.mul (divRadical_ne_zero (mul_ne_zero (mul_ne_zero ha hb) hc)) radical_ne_zero,
      divRadical_mul_radical, H.mul (mul_ne_zero ha hb) hc, H.mul ha hb]
  have h1 := T.pair_bound hw (x := a) (y := c) (by simp) (by simp) rfl
  have h2 := T.pair_bound hw (by simp) (by simp) T.identity.1
  have h3 := T.pair_bound hw (by simp) (by simp) T.identity.2
  rw [peak, max_le_iff, max_le_iff]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- A relative loss η below one gives exponent 1/(1-η) and an explicit constant. -/
theorem abc_exponent {η C : ℝ} (hη : η < 1)
    (T : Test H D a b c (η * peak H a b c + C)) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : IsCoprime a b) (hs : a+b=c) (hw : wronskian D a c ≠ 0) :
    Real.exp (peak H a b c) ≤ Real.exp ((C + H.cost) / (1-η)) *
      Real.exp (H.h (radical (a*b*c))) ^ (1 / (1-η)) := by
  rw [← Real.exp_mul, ← Real.exp_add, Real.exp_le_exp, ← _root_.mul_div_assoc,
    mul_one, ← add_div,
    le_div_iff₀ (by linarith : 0 < 1-η)]
  linarith [T.abc ha hb hc hab hs hw]

open Polynomial

variable {k : Type*} [Field k] [DecidableEq k]

def degreeHeight (k : Type*) [Field k] : Height k[X] where
  h f := f.natDegree
  cost := 0
  nonneg := fun _ ↦ by positivity
  mul := fun hx hy ↦ by rw [natDegree_mul hx hy, Nat.cast_add]
  sub := by
    intro x y M hn hx hy
    rw [add_zero]
    by_cases h : x = 0
    · subst x
      simpa using hy (by simpa using hn)
    by_cases e : y = 0
    · subst y
      simpa using hx h
    exact (Nat.cast_le.mpr (natDegree_sub_le x y)).trans
      (by rw [Nat.cast_max]; exact max_le (hx h) (hy e))

lemma derivative_test {x y z : k[X]} (hs : x+y=z) :
    Test (degreeHeight k) derivative x y z (-1) := by
  refine ⟨?_, fun f _ ↦ divRadical_dvd_derivative _, ?_⟩
  · subst z
    simp only [ArithmeticJets.wronskian, derivative_add]
    constructor <;> ring
  · intro f _ hf
    have hl := natDegree_derivative_lt (mt derivative_of_natDegree_zero hf)
    change (f.derivative.natDegree : ℝ) ≤ (f.natDegree : ℝ) + -1
    have hh : (f.derivative.natDegree : ℝ) + 1 ≤ f.natDegree := by exact_mod_cast hl
    linarith

/-- The polynomial control works in every characteristic off the inseparable case. -/
theorem polynomial_control {x y z : k[X]} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hs : x+y=z) (hc : IsCoprime x y) (hn : derivative x ≠ 0 ∨ derivative y ≠ 0) :
    max x.natDegree (max y.natDegree z.natDegree) + 1 ≤ (radical (x*y*z)).natDegree := by
  have hw : ArithmeticJets.wronskian derivative x z ≠ 0 := by
    rw [(derivative_test hs).identity.1]
    have h : ArithmeticJets.wronskian derivative x y = Polynomial.wronskian y x := by
      unfold ArithmeticJets.wronskian Polynomial.wronskian
      ring
    rw [h, Ne, hc.symm.wronskian_eq_zero_iff]
    exact fun e ↦ hn.elim (· e.2) (· e.1)
  have h := (derivative_test hs).abc hx hy hz hc hs hw
  simp only [peak, degreeHeight, add_zero] at h
  have ht := (show max (x.natDegree : ℝ) (max (y.natDegree : ℝ) (z.natDegree : ℝ)) + 1 ≤
      ((radical (x*y*z)).natDegree : ℝ) by linarith)
  exact_mod_cast ht

/-- The archimedean triangle cost is log 2, paid only once per determinant. -/
def integerHeight : Height ℤ where
  h x := Real.log |(x : ℝ)|
  cost := Real.log 2
  nonneg := by
    intro x hx
    apply Real.log_nonneg
    exact_mod_cast (show (1:ℤ) ≤ |x| by have := abs_pos.mpr hx; omega)
  mul := by
    intro x y hx hy
    rw [Int.cast_mul, abs_mul, Real.log_mul (by positivity) (by positivity)]
  sub := by
    intro x y M hn hx hy
    have ub (z : ℤ) (hz : z ≠ 0 → Real.log |(z : ℝ)| ≤ M) : |(z : ℝ)| ≤ Real.exp M := by
      by_cases he : z = 0
      · simp [he, (Real.exp_pos _).le]
      exact (Real.log_le_iff_le_exp (by positivity)).mp (hz he)
    rw [Real.log_le_iff_le_exp (by positivity), Real.exp_add, Real.exp_log (by norm_num),
      Int.cast_sub]
    linarith [abs_sub (x : ℝ) (y : ℝ), ub x hx, ub y hy]

/-- A triple-dependent integer operator of relative loss η yields a numerical
upper bound on the largest input. The triangle inequality contributes a factor two. -/
theorem integer_bound {a b c : ℤ} {D : ℤ → ℤ} {η C : ℝ} (hη : η < 1)
    (T : Test integerHeight D a b c (η * peak integerHeight a b c + C))
    (ha : 0 < a) (hb : 0 < b) (hab : IsCoprime a b) (hs : a+b=c)
    (hw : wronskian D a c ≠ 0) :
    (c : ℝ) ≤ Real.exp ((C + Real.log 2) / (1-η)) *
      ((radical (a*b*c) : ℤ) : ℝ) ^ (1 / (1-η)) := by
  have hc : 0 < c := by omega
  have h := abc_exponent hη T ha.ne' hb.ne' hc.ne' hab hs hw
  have hp : integerHeight.h c ≤ peak integerHeight a b c :=
    le_max_of_le_right (le_max_right _ _)
  have he := (Real.exp_le_exp.mpr hp).trans h
  have cr : 0 < (c : ℝ) := by exact_mod_cast hc
  have rr : 0 < ((radical (a*b*c) : ℤ) : ℝ) := by exact_mod_cast Int.radical_pos _
  simpa only [integerHeight, abs_of_pos cr, abs_of_pos rr, Real.exp_log cr,
    Real.exp_log rr] using he

/-- Already the identity at every triple (1,n,n+1) forces linearity on positive
integers. This obstruction uses neither a Leibniz rule nor a height estimate. -/
theorem one_branch_linear (D : ℤ → ℤ)
    (hid : ∀ n : ℕ, 0 < n → wronskian D 1 (n+1) = wronskian D 1 n) :
    ∀ n : ℕ, 0 < n → D n = n * D 1 := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 0
    · simp [h]
    have he := hid n (by omega)
    simp only [ArithmeticJets.wronskian, one_mul] at he
    rw [Nat.cast_succ]
    linear_combination ih (by omega) - he

theorem no_fixed_scalar (D : ℤ → ℤ)
    (hid : ∀ n : ℕ, 0 < n → wronskian D 1 (n+1) = wronskian D 1 n)
    {x y : ℕ} (hx : 0 < x) (hy : 0 < y) : wronskian D (x : ℤ) (y : ℤ) = 0 := by
  rw [ArithmeticJets.wronskian, one_branch_linear D hid x hx, one_branch_linear D hid y hy]
  ring

end HeightControl

end ArithmeticJets

end
