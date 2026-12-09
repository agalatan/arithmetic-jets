-- ArithmeticJets/PhaseBlock.lean
module

public import ArithmeticJets.PhaseKernel
public import ArithmeticJets.PhaseBoxes
public import ArithmeticJets.PhaseGrowth

/-!
# Testing arbitrary collections of dominant phases on a finite block

The coefficients and frequencies need not be algebraic. Unit frequencies generate
the set used in the test. Strictly smaller frequencies enter only through the error.
-/

@[expose] public section
noncomputable section
namespace ArithmeticJets.PhaseBox

open Finset
open scoped Classical

variable {k : ℕ}

def phase (b : Fin k → ℂ) (i : Fin k) := if ‖b i‖ = 1 then b i else 1

def signal (b c : Fin k → ℂ) (n : ℕ) := ∑ i, c i * b i ^ n

def topPower (z : ℂ) (t : ℕ) := if ‖z‖ = 1 then z ^ t else 0

def leading (b c : Fin k → ℂ) (t : ℕ) := ∑ i, c i * topPower (b i) t

def mass (c : Fin k → ℂ) : ℝ := ∑ i, ‖c i‖

/-- Only distinct products require separation. In particular exact collisions are allowed. -/
def Separated (b : Fin k → ℂ) (A : Finset ℂ) (E : ℝ) : Prop :=
  ∀ i, ∀ x ∈ A, ∀ y ∈ A, b i * x ≠ y → 1 ≤ E * ‖b i * x - y‖

theorem phase_unit (b : Fin k → ℂ) (i : Fin k) : ‖phase b i‖ = 1 := by
  unfold phase
  split <;> simp_all

theorem hit_error (A : Finset ℂ) (ha : ∀ x ∈ A, ‖x‖ = 1)
    (b : Fin k → ℂ) (i : Fin k) (t N : ℕ) {ε : ℝ} (he : 0 ≤ ε)
    (hl : (A.card : ℝ) - hits A (phase b i) ≤ ε * A.card) :
    ‖(N : ℂ) * hits A (b i) * b i ^ t - (N : ℂ) * A.card * topPower (b i) t‖ ≤
      N * (ε * A.card) := by
  by_cases h : ‖b i‖ = 1
  · rw [phase, ite_eq_left h] at hl
    have hc : hits A (b i) ≤ A.card := card_filter_le _ _
    rw [topPower, ite_eq_left h, norm_sub_rev, ← sub_mul, ← mul_sub, norm_mul, norm_mul,
      norm_pow, h, one_pow, mul_one, Complex.norm_natCast, ← Complex.ofReal_natCast,
      ← Complex.ofReal_natCast (hits A (b i)), ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hc))]
    exact mul_le_mul_of_nonneg_left hl (by positivity)
  have hn : hits A (b i) = 0 := by
    refine card_eq_zero.mpr (filter_eq_empty_iff.mpr fun x hx hy ↦ h ?_)
    have hm := ha _ hy
    rwa [norm_mul, ha _ hx, mul_one] at hm
  rw [hn, topPower, ite_eq_right h]
  simp only [Nat.cast_zero, mul_zero, zero_mul, sub_zero, norm_zero]
  positivity

theorem sample_error (A : Finset ℂ) (ha : ∀ x ∈ A, ‖x‖ = 1)
    (b c : Fin k → ℂ) (hb : ∀ i, ‖b i‖ ≤ 1) (t N m : ℕ)
    {ε E : ℝ} (he : 0 ≤ ε) (hE : 0 ≤ E) (hg : Separated b A E)
    (hl : ∀ i, (A.card : ℝ) - hits A (phase b i) ≤ ε * A.card) :
    ‖(∑ n ∈ range N, (weight A t (m + n) : ℂ) * signal b c (m + n)) -
      (N : ℂ) * A.card * leading b c t‖ ≤
      mass c * (A.card * (A.card * (2 * E)) + N * (ε * A.card)) := by
  unfold signal leading mass
  simp_rw [mul_sum]
  rw [sum_comm, ← sum_sub_distrib, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ ?_)
  simp_rw [mul_left_comm _ (c i), ← mul_sum, ← mul_sub, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  exact (norm_sub_le_norm_sub_add_norm_sub _ ((N : ℂ) * hits A (b i) * b i ^ t) _).trans
    (add_le_add (kernel_mean A ha t N m _ (hb i) hE (hg i))
      (hit_error A ha b i t N he (hl i)))

/-- An observed block bounds the leading sum at *any* time, even outside the block. -/
theorem one_block (A : Finset ℂ) (hne : A.Nonempty) (ha : ∀ x ∈ A, ‖x‖ = 1)
    (b c : Fin k → ℂ) (hb : ∀ i, ‖b i‖ ≤ 1) (t N m : ℕ)
    {ε E : ℝ} (he : 0 ≤ ε) (hE : 0 ≤ E) (hg : Separated b A E)
    (hl : ∀ i, (A.card : ℝ) - hits A (phase b i) ≤ ε * A.card)
    (hs : ∀ n < N, 0 ≤ (signal b c (m + n)).re) :
    -(N : ℝ) * (leading b c t).re ≤ mass c * (2 * E * A.card + N * ε) := by
  have h := (Complex.re_le_norm _).trans (sample_error A ha b c hb t N m he hE hg hl)
  rw [Complex.sub_re, Complex.re_sum, Complex.mul_re, Complex.mul_re, Complex.mul_im,
    Complex.natCast_re, Complex.natCast_re, Complex.natCast_im, Complex.natCast_im] at h
  have hn : 0 ≤ ∑ n ∈ range N, ((weight A t (m + n) : ℂ) * signal b c (m + n)).re := by
    refine sum_nonneg fun n hmem ↦ ?_
    rw [Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.ofReal_re]
    exact mul_nonneg (sq_nonneg _) (hs n (mem_range.mp hmem))
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < A.card by exact_mod_cast hne.card_pos)
  linarith only [hn, h]

/-- The box may be chosen without knowing which time t witnesses a violation. -/
theorem leading_bound (b c : Fin k → ℂ) (hb : ∀ i, ‖b i‖ ≤ 1) (t N m L : ℕ)
    (hL : 0 < L) {E : ℝ} (hE : 0 ≤ E)
    (hg : Separated b (box (phase b) (boxSize k L)) E)
    (hs : ∀ n < N, 0 ≤ (signal b c (m + n)).re) :
    -(N : ℝ) * (leading b c t).re ≤
      mass c * (2 * E * (boxSize k L : ℝ) ^ k + N * (1 / (L : ℝ))) := by
  obtain ⟨j, hj, hl⟩ := box_exists (phase b) (phase_unit b) (by positivity) (box_growth k L hL)
  have hsub := box_mono (phase b) hj.le
  have hg' : Separated b (box (phase b) j) E :=
    fun i x hx y hy ↦ hg i x (hsub hx) y (hsub hy)
  refine (one_block _ (box_nonempty _ _) (fun _ hx ↦ box_unit (phase_unit b) hx) b c hb
    t N m (by positivity) hE hg' hl hs).trans ?_
  have hmass : 0 ≤ mass c := sum_nonneg fun _ _ ↦ norm_nonneg _
  have hc : (box (phase b) j).card ≤ boxSize k L ^ k :=
    (box_card _ _).trans (Nat.pow_le_pow_left hj _)
  exact mul_le_mul_of_nonneg_left (add_le_add_left
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (by positivity)) _) hmass

end ArithmeticJets.PhaseBox
