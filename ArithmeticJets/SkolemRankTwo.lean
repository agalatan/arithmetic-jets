-- ArithmeticJets/SkolemRankTwo.lean
module

public import ArithmeticJets.RankTwoUniform
public import ArithmeticJets.RankTwoSign
public import ArithmeticJets.RankTwoSample
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree

/-! # Effective sign and finite zero tests for Skolem classes of rank at most two -/

@[expose] public section
noncomputable section
namespace ArithmeticJets.RankTwo

open SkolemPositivity.Arithmetic.Roth.Subspace SkolemPositivity.Arithmetic.Roth.Positivity
open Polynomial

/-- A nonzero polynomial of degree at most one times a nonzero exponential. -/
theorem one_wave {x : ℕ → ℤ} {b : ℂ} {Q : ℂ[X]} (hb : b ≠ 0) (hq : Q ≠ 0)
    (hx : ∀ n : ℕ, (x n : ℂ) = Q.eval (n : ℂ) * b ^ n) (hd : Q.natDegree ≤ 1)
    {M m : ℕ} (h1 : (x 1).natAbs ≤ M) (hm : 2 * M + 2 ≤ m) : x m ≠ 0 := by
  by_cases h : Q.coeff 1 = 0
  · have hc : Q = C (Q.coeff 0) := by
      simpa only [h, map_zero, zero_mul, zero_add] using eq_X_add_C_of_natDegree_le_one hd
    have hn : Q.coeff 0 ≠ 0 := fun hz ↦ hq (by rw [hc, hz, map_zero])
    intro hz
    have he := hx m
    rw [hz, Int.cast_zero, hc, eval_C] at he
    exact (mul_ne_zero hn (pow_ne_zero _ hb)) he.symm
  · refine affine_nonzero (A := Q.coeff 0) hb h ?_ h1 hm
    intro n
    rw [hx]
    conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hd, eval_add, eval_mul, eval_C, eval_C, eval_X]
    rw [add_comm]

/-- A torsion pair scales the entire sequence by a fixed nonzero constant every 12 steps. -/
theorem periodic_pair {a b A B : ℂ} {x : ℕ → ℤ} (hb : b ≠ 0)
    (he : ∀ n : ℕ, (x n : ℂ) = A * a ^ n + B * b ^ n) (ht : (a / b) ^ 12 = 1) :
    ∀ n, x (n + 12) = 0 ↔ x n = 0 := by
  rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ hb)] at ht
  intro n
  have h : (x (n + 12) : ℂ) = (x n : ℂ) * b ^ 12 := by
    rw [he, he, pow_add, pow_add, ht]
    ring
  have heq : (x (n + 12) : ℂ) = 0 ↔ (x n : ℂ) = 0 := by
    rw [h, mul_eq_zero, or_iff_left (pow_ne_zero _ hb)]
  exact_mod_cast heq

/-- On an arbitrary progression either zeros repeat from the start with period dividing
12, or the strict sign inequality holds from the four-sample cutoff. The torsion branch
is impossible for a nonempty class on the archived Skolem period. -/
theorem sign_or_period {k : ℕ} (a : Fin k → ℤ) (u : ℕ → ℤ) (hu : IsLinearRecurrence a u)
    {L r s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]}
    (hf : IsClassForm u L r β Q) (hs : 0 < s)
    (hd : ∑ i, ((Q i).natDegree + 1) ≤ 2) {M : ℕ} (hM : 0 < M)
    (hx : ∀ j : ℕ, j ≤ 3 → (u (L * j + r)).natAbs ≤ M) :
    (L ≠ skolemPeriod k ∧ ∀ n, u (L * (n + 12) + r) = 0 ↔ u (L * n + r) = 0) ∨
      ∀ m, 2 * M + 2 ≤ m → 0 < (u (L * m + r) : ℝ) * dominantPart β Q m m := by
  let x := fun j ↦ u (L * j + r)
  have hsize : s ≤ 2 := by
    refine le_trans ?_ hd
    simpa using (Finset.sum_le_sum (s := Finset.univ)
      (fun i _ ↦ Nat.le_add_left 1 (Q i).natDegree))
  rcases (show s = 1 ∨ s = 2 by omega) with h | h <;> subst s
  · right
    intro m hm
    rw [Fin.sum_univ_one] at hd
    have he (n : ℕ) : (x n : ℂ) = (Q 0).eval (n : ℂ) * β 0 ^ n := by
      simpa only [x, expPolySum, Fin.sum_univ_one] using hf.2.2.2 n
    have hn := one_wave (hf.2.1 0) (hf.2.2.1 0) he (by omega) (hx 1 (by omega)) hm
    rw [dominantPart_one, ← he, Complex.intCast_re]
    change 0 < (x m : ℝ) * (x m : ℝ)
    exact mul_self_pos.mpr (by exact_mod_cast hn)
  · rw [Fin.sum_univ_two] at hd
    have hc (i : Fin 2) : Q i = C ((Q i).coeff 0) := by
      apply eq_C_of_natDegree_eq_zero
      fin_cases i <;> simp <;> omega
    have hn (i : Fin 2) : (Q i).coeff 0 ≠ 0 :=
      fun hz ↦ hf.2.2.1 i (by rw [hc i, hz, map_zero])
    have hv (i : Fin 2) (n : ℕ) : (Q i).eval (n : ℂ) = (Q i).coeff 0 := by
      conv_lhs => rw [hc i, eval_C]
    have he (n : ℕ) : (u (L * n + r) : ℂ) =
        (Q 0).coeff 0 * β 0 ^ n + (Q 1).coeff 0 * β 1 ^ n := by
      simpa only [expPolySum, Fin.sum_univ_two, hv] using hf.2.2.2 n
    have hne := hf.1.ne (show (0 : Fin 2) ≠ 1 by simp)
    by_cases ht : (β 0 / β 1) ^ 12 = 1
    · refine Or.inl ⟨?_, periodic_pair (x := x) (hf.2.1 1) he ht⟩
      rintro rfl
      exact sampled_nontorsion a u hu (hf.2.1 0) (hf.2.1 1) hne (hn 0) (hn 1) he 12
        (by norm_num) ht
    · right
      intro m hm
      rw [dominantPart_two, hv, hv]
      exact distinct_sign (x := x) (hf.2.1 0) (hf.2.1 1) hne (hn 0) (hn 1) he ht hM hx hm

/-- A finite zero test on any progression of low sampled rank. No period expansion,
root isolation or decision about torsion is needed to run the test. -/
theorem finite_zero_test {k : ℕ} (a : Fin k → ℤ) (u : ℕ → ℤ) (hu : IsLinearRecurrence a u)
    (ha : (recurrenceCharPoly a).coeff 0 ≠ 0) (L r : ℕ)
    (hc : ∀ d : ℕ, 2 < d → d ≤ k → classDet u L r d = 0)
    {M : ℕ} (hM : 0 < M) (hx : ∀ j : ℕ, j ≤ 3 → (u (L * j + r)).natAbs ≤ M) :
    (∃ n : ℕ, u (L * n + r) = 0) ↔
      ∃ n < max 12 (2 * M + 2), u (L * n + r) = 0 := by
  refine ⟨?_, fun ⟨n, _, hn⟩ ↦ ⟨n, hn⟩⟩
  intro hex
  let n := Nat.find hex
  have hn : u (L * n + r) = 0 := Nat.find_spec hex
  refine ⟨n, ?_, hn⟩
  by_contra! h
  obtain ⟨s, β, Q, hf⟩ := classFormExists_of_linear a u hu ha L r
  by_cases hs : 0 < s
  · have hd := count_le_of_dets a u hu ha hf hc
    rcases sign_or_period a u hu hf hs hd hM hx with ⟨_, hp⟩ | hp
    · have hlt : n - 12 < Nat.find hex := by change n - 12 < n; omega
      apply Nat.find_min hex hlt
      exact (hp (n - 12)).mp (by rwa [Nat.sub_add_cancel (by omega : 12 ≤ n)])
    · have hf' := hp n (by omega)
      simp [hn] at hf'
  · have hz : s = 0 := by omega
    subst s
    have at_zero : u (L * 0 + r) = 0 := by simpa [expPolySum] using hf.2.2.2 0
    exact Nat.find_min hex (show 0 < n by omega) at_zero


/-- At sampled rank two, four bounded values suffice to prove the strict sign inequality. -/
theorem sign_of_count {k : ℕ} (a : Fin k → ℤ) (u : ℕ → ℤ) (hu : IsLinearRecurrence a u)
    {r s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]}
    (hf : IsClassForm u (skolemPeriod k) r β Q) (hs : 0 < s)
    (hd : ∑ i, ((Q i).natDegree + 1) ≤ 2) {M m : ℕ} (hM : 0 < M)
    (hx : ∀ j : ℕ, j ≤ 3 → (u (skolemPeriod k * j + r)).natAbs ≤ M) (hm : 2 * M + 2 ≤ m) :
    0 < (u (skolemPeriod k * m + r) : ℝ) * dominantPart β Q m m := by
  have hp := sign_or_period a u hu hf hs hd hM hx
  exact (hp.resolve_left fun h ↦ h.1 rfl) m hm

/-- The uniform version using a finite rank test and the original height parameters. -/
theorem sign_of_rank_two {k H : ℕ} (a : Fin k → ℤ) (u : ℕ → ℤ)
    (hu : IsRecurrence k H a u) {r : ℕ} (hr : r < skolemPeriod k)
    {s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]}
    (hf : IsClassForm u (skolemPeriod k) r β Q) (hs : 0 < s)
    (hc : ∀ d : ℕ, 2 < d → d ≤ k → classDet u (skolemPeriod k) r d = 0)
    {m : ℕ} (hm : threshold k H ≤ m) :
    0 < (u (skolemPeriod k * m + r) : ℝ) * dominantPart β Q m m :=
  sign_of_count a u hu.1 hf hs (count_le_of_dets a u hu.1 hu.2.1 hf hc)
    (height_pos k H) (samples_le_height hu hr) hm

/-- The original strict sign conclusion for every recurrence of order at most two. -/
theorem signThreshold_order_two :
    ∃ N : ℕ → ℕ → ℕ, Computable₂ N ∧
      ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), k ≤ 2 → IsRecurrence k H a u →
        ∀ r < skolemPeriod k, ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]),
          IsClassForm u (skolemPeriod k) r β Q → 0 < s → ∀ m, N k H ≤ m →
            0 < (u (skolemPeriod k * m + r) : ℝ) * dominantPart β Q m m := by
  refine ⟨threshold, threshold_computable, ?_⟩
  intro k H a u hk hu r hr s β Q hf hs m hm
  exact sign_of_rank_two a u hu hr hf hs (fun d hd hdk ↦ by omega) hm

end ArithmeticJets.RankTwo
