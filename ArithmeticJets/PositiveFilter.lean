-- ArithmeticJets/PositiveFilter.lean
module

public import ArithmeticJets.SkolemWave

/-!
# Finite windows for complex recurrences

A trinomial with nonnegative real coefficients removes a frequency whose chosen
power has nonpositive real part. Peeling off one linear factor at a time also
handles repeated roots. Only the real part of the observed sequence is tested.
-/

@[expose] public section
noncomputable section
namespace ArithmeticJets.SignGap

open Polynomial ArithmeticJets.Skolem

def kill (z : ℂ) (n : ℕ) : ℂ[X] :=
  X ^ (2 * n) + C ((-2 * (z ^ n).re : ℝ) : ℂ) * X ^ n + C ((‖z ^ n‖ ^ 2 : ℝ) : ℂ)

/-- The chosen linear factor divides the real trinomial, including at a real root. -/
theorem kill_dvd (z : ℂ) (n : ℕ) : X - C z ∣ kill z n := by
  apply dvd_iff_isRoot.mpr
  rw [IsRoot, kill, eval_add, eval_add, eval_mul, eval_C, eval_C, eval_pow, eval_pow,
    eval_X, mul_comm 2 n, pow_mul, Complex.sq_norm, Complex.normSq_apply]
  apply Complex.ext <;> simp [pow_two] <;> ring

theorem shift_apply (n : ℕ) (u : SeqC) (m : ℕ) : (shift ^ n) u m = u (m + n) := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp]
    change (shift ^ n) u (m + 1) = _
    rw [ih, show m + 1 + n = m + (n + 1) by omega]

/-- At every sample the filter is a positive combination with a strict first weight. -/
theorem kill_apply (z : ℂ) (n : ℕ) (u : SeqC) (m : ℕ) :
    (aeval shift (kill z n) u m).re =
      (u (m + 2 * n)).re + (-2 * (z ^ n).re) * (u (m + n)).re +
        ‖z ^ n‖ ^ 2 * (u m).re := by
  simp only [kill, map_add, map_mul, map_pow, aeval_X, aeval_C, LinearMap.add_apply,
    Pi.add_apply, mul_apply_eq_comp, Module.algebraMap_end_apply, Pi.smul_apply,
    smul_eq_mul, shift_apply, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]

/-- A nonnegative window forces its first real sample to vanish. Frequencies in the
multiset are counted with multiplicity, with no restriction on their relative moduli. -/
theorem filter_window (s : Multiset ℂ) (N : ℕ)
    (hp : ∀ z ∈ s, z ≠ 0 ∧ ∃ n : ℕ, n ≤ N ∧ (z ^ n).re ≤ 0)
    (u : SeqC) (hu : aeval shift (s.map (X - C ·)).prod u = 0)
    (m : ℕ) (hw : ∀ j ≤ s.card * (2 * N), 0 ≤ (u (m + j)).re) :
    (u m).re = 0 := by
  induction s using Multiset.induction_on generalizing u with
  | empty =>
    simp at hu
    simp [hu]
  | cons z s ih =>
    obtain ⟨hz, n, hn, hnz⟩ := hp z (Multiset.mem_cons_self _ _)
    let v := aeval shift (kill z n) u
    have hv : aeval shift (s.map (X - C ·)).prod v = 0 := by
      obtain ⟨q, hq⟩ := kill_dvd z n
      simp only [Multiset.map_cons, Multiset.prod_cons] at hu
      unfold v
      rw [← mul_apply_eq_comp, ← map_mul, hq, show
        (s.map (X - C ·)).prod * ((X - C z) * q) =
          q * ((X - C z) * (s.map (X - C ·)).prod) by ring,
        map_mul, mul_apply_eq_comp, hu, map_zero]
    rw [Multiset.card_cons, Nat.succ_mul] at hw
    have hpos : 0 ≤ -2 * (z ^ n).re := by linarith
    have hv0 := ih (fun w h ↦ hp w (Multiset.mem_cons_of_mem h)) v hv (by
      intro j hj
      unfold v
      rw [kill_apply, Nat.add_assoc, Nat.add_assoc]
      exact add_nonneg (add_nonneg (hw _ (by omega)) (mul_nonneg hpos (hw _ (by omega))))
        (mul_nonneg (sq_nonneg _) (hw _ (by omega))))
    unfold v at hv0
    rw [kill_apply] at hv0
    have t := add_nonneg (hw (2 * n) (by omega)) (mul_nonneg hpos (hw n (by omega)))
    have e : 0 ≤ (u m).re := by simpa using hw 0 (by omega)
    have hc := sq_pos_of_pos (norm_pos_iff.mpr (pow_ne_zero n hz))
    exact (e.eq_or_lt.resolve_right fun h ↦
      (add_pos_of_nonneg_of_pos t (mul_pos hc h)).ne' hv0).symm

end ArithmeticJets.SignGap
