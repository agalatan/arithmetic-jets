-- ArithmeticJets/ShiftContraction.lean
module

public import ArithmeticJets.FiniteRigidityBootstrap

/-!
# From a polynomial recurrence to a constant recurrence

Horner evaluation turns one relation into a chain of first order identities.
Commuting a shift power through one multiplication by the index costs only a
linear factor in the power. All estimates before the growth test are integral.
-/

@[expose] public section

namespace ArithmeticJets.SharpRigidity

open Finset Polynomial HankelRigidity FiniteRigidityBootstrap

noncomputable section

def weight (P : ℤ[X]) : ℕ := ∑ i ∈ P.support, (P.coeff i).natAbs

lemma shift_bound (P : ℤ[X]) (g : ℕ → ℤ) (n : ℕ) {b H : ℤ}
    (hb : 0 ≤ b) (hg : ∀ i ≤ P.natDegree, b * |g (n + i)| ≤ H) :
    b * |shiftEval P g n| ≤ (weight P : ℤ) * H := by
  unfold shiftEval Polynomial.sum weight
  apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hb).trans
  rw [Nat.cast_sum, mul_sum, sum_mul]
  refine sum_le_sum fun i hi ↦ ?_
  rw [abs_mul, mul_left_comm, Int.natCast_natAbs]
  exact mul_le_mul_of_nonneg_left (hg i (le_natDegree_of_mem_supp i hi)) (abs_nonneg _)

lemma shift_index (P : ℤ[X]) (g : ℕ → ℤ) (n : ℕ) :
    shiftEval P (fun x ↦ (x : ℤ) * g x) n =
      n * shiftEval P g n + shiftEval (X * derivative P) g n := by
  induction P using Polynomial.induction_on' with
  | add P R ih ir =>
    rw [derivative_add, mul_add, shiftEval_add, shiftEval_add, shiftEval_add]
    dsimp only
    rw [ih, ir]
    ring
  | monomial i a =>
    rw [derivative_monomial, shiftEval_monomial, shiftEval_monomial]
    cases i with
    | zero => simp [shiftEval, mul_left_comm]
    | succ i =>
      rw [← monomial_one_one_eq_X, monomial_mul_monomial, shiftEval_monomial]
      simp only [Nat.succ_sub_one, add_comm 1 i, Nat.cast_add, Nat.cast_succ]
      ring

theorem commute_power (Q : ℤ[X]) (g : ℕ → ℤ) (m n : ℕ) :
    shiftEval (Q ^ m) (fun x ↦ (x : ℤ) * g x) n =
      n * shiftEval (Q ^ m) g n +
        m * shiftEval (X * derivative Q) (shiftEval (Q ^ (m - 1)) g) n := by
  rw [shift_index, derivative_pow]
  have e : X * (C (m : ℤ) * Q ^ (m - 1) * derivative Q) =
      monomial 0 (m : ℤ) * (X * derivative Q * Q ^ (m - 1)) := by
    rw [show monomial 0 (m : ℤ) = C (m : ℤ) from rfl]; ring
  rw [e, shiftEval_mul, shiftEval_monomial, add_zero, shiftEval_mul]

/-- Initial segment of the Horner evaluation, in descending order of powers. -/
def horner (P : ℕ → ℤ[X]) (f : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0 => fun _ ↦ 0
  | i + 1 => fun n ↦ n * horner P f i n + shiftEval (P i) f n

lemma horner_step (P : ℕ → ℤ[X]) (f : ℕ → ℤ) (i : ℕ) (Q : ℤ[X]) (m n : ℕ) :
    n * shiftEval (Q ^ m) (horner P f i) n =
      shiftEval (Q ^ m) (horner P f (i+1)) n -
      shiftEval (P i) (shiftEval (Q ^ m) f) n -
      m * shiftEval (X * derivative Q) (shiftEval (Q ^ (m-1)) (horner P f i)) n := by
  have hadd (R : ℤ[X]) (g h : ℕ → ℤ) :
      shiftEval R (fun x ↦ g x + h x) n = shiftEval R g n + shiftEval R h n := by
    simp [shiftEval, Polynomial.sum, mul_add, sum_add_distrib]
  rw [horner, hadd, commute_power, ← shiftEval_mul (Q ^ m) (P i), mul_comm (Q ^ m),
    shiftEval_mul (P i)]
  ring

/-- The order of the shift and its coefficient sum can share a single bound. -/
def fits (R : ℕ) (P : ℤ[X]) : Prop := P.natDegree ≤ R ∧ weight P ≤ R

def gain (Q : ℤ[X]) (R U : ℕ) (H : ℤ) (m k : ℕ) (g : ℕ → ℤ) : Prop :=
  ∀ n : ℕ, (4 * R + 4) * m ≤ n → n + R * m ≤ U →
    2 ^ m * |shiftEval (Q ^ k) g n| ≤ H

lemma small_shift {Q P : ℤ[X]} {R U m k : ℕ} {H : ℤ} {g : ℕ → ℤ}
    (hH : 0 ≤ H) (hP : fits R P) (hs : gain Q R U H m k g) {n : ℕ}
    (hl : (4 * R + 4) * (m + 1) ≤ n) (hu : n + R * (m + 1) ≤ U) :
    2 ^ m * |shiftEval P (shiftEval (Q ^ k) g) n| ≤ (R : ℤ) * H := by
  refine (shift_bound P _ n (by positivity) ?_).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hP.2) hH)
  intro i hi
  have := hi.trans hP.1
  rw [Nat.mul_succ] at hl hu
  exact hs _ (by omega) (by omega)

lemma contract_arith {m n R : ℕ} {x y z w H : ℤ} (hH : 0 ≤ H)
    (hl : (4 * R + 4) * (m + 1) ≤ n)
    (eq : (n : ℤ) * x = y - z - w)
    (hy : 2 ^ (m+1) * |y| ≤ H) (hz : 2 ^ m * |z| ≤ R * H)
    (hw : 2 ^ m * |w| ≤ m * (R * H)) : 2 ^ (m + 1) * |x| ≤ H := by
  have hn : (4 * (R : ℤ) + 4) * (m + 1) ≤ n := by exact_mod_cast hl
  have hp : (0 : ℤ) < n := by exact_mod_cast (lt_of_lt_of_le (by positivity) hl)
  apply le_of_mul_le_mul_left _ hp
  calc
    _ = 2 ^ (m+1) * |y - z - w| := by
      rw [← eq, abs_mul, abs_of_nonneg hp.le, mul_left_comm]
    _ ≤ 2 ^ (m+1) * (|y| + |z| + |w|) := by
      gcongr
      exact (abs_sub _ _).trans (add_le_add_left (abs_sub _ _) _)
    _ ≤ (4 * (R : ℤ) + 4) * (m + 1) * H := by
      rw [pow_succ] at hy ⊢
      linarith only [hy, hz, hw, hH, mul_nonneg (Int.natCast_nonneg R) hH,
        mul_nonneg (Int.natCast_nonneg m) hH,
        mul_nonneg (Int.natCast_nonneg m) (mul_nonneg (Int.natCast_nonneg R) hH)]
    _ ≤ _ := mul_le_mul_of_nonneg_right hn hH

/-- Each power of the leading shift polynomial earns a factor two inside the window. -/
theorem horner_contraction {P : ℕ → ℤ[X]} {f : ℕ → ℤ} {Q : ℤ[X]} {R D U : ℕ}
    (hP : ∀ i < D, fits R (P i)) (hQ : fits R (X * derivative Q))
    (hstart : ∃ t ≤ D, horner P f t = shiftEval Q f)
    (hend : ∀ x, horner P f D x = 0)
    {H : ℤ} (hH : 0 ≤ H) (hf : ∀ n ≤ U, |f n| ≤ H) (m : ℕ) :
    gain Q R U H m m f ∧ (∀ i ≤ D, gain Q R U H m (m-1) (horner P f i) ∨ m = 0) := by
  induction m with
  | zero =>
    exact ⟨fun n _ h ↦ by simpa [shiftEval_one] using hf n (by simpa using h),
      fun _ _ ↦ Or.inr rfl⟩
  | succ m ih =>
    have all : ∀ i ≤ D, gain Q R U H (m+1) m (horner P f i) := by
      intro i hi
      induction hi using Nat.decreasingInduction with
      | self =>
        intro n _ _
        rw [shiftEval_eq_zero_of_support _ _ _ (fun j _ ↦ hend _), abs_zero, mul_zero]
        exact hH
      | of_succ j hj next =>
        intro n hl hu
        refine contract_arith hH hl (horner_step P f j Q m n) (next n hl hu)
          (small_shift hH (hP j hj) ih.1 hl hu) ?_
        rcases ih.2 j hj.le with prior | hzero
        · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_left_comm]
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          exact small_shift hH hQ prior hl hu
        · subst m; simp
    obtain ⟨t, ht, he⟩ := hstart
    refine ⟨?_, fun j hj ↦ Or.inl (all j hj)⟩
    intro n hl hu
    have hh := all t ht n hl hu
    rw [he] at hh
    rw [pow_succ Q, shiftEval_mul]
    exact hh

/-- Widen all the windows together. The next power supplies the recurrence
at the right edge, so no inverse operator or estimate on its roots is needed. -/
theorem widen_windows {Q : ℤ[X]} (hq : Q ≠ 0) {f : ℕ → ℤ} {A M : ℕ}
    (ha : 0 < A) (hm : A + Q.natDegree ≤ A * M)
    (win : ∀ m ≥ M, ∀ n, A * m ≤ n → n ≤ 2 * (A * m) → shiftEval (Q ^ m) f n = 0) :
    ∀ n ≥ A * M, shiftEval (Q ^ M) f n = 0 := by
  have wide (k : ℕ) : ∀ m ≥ M, ∀ n, A * m ≤ n → n ≤ 2 * (A * m) + k →
      shiftEval (Q ^ m) f n = 0 := by
    induction k with
    | zero => simpa using win
    | succ k ih =>
      intro m hM n hn hnk
      by_cases h : n ≤ 2 * (A * m) + k
      · exact ih m hM n hn h
      have hh := hm.trans (Nat.mul_le_mul_left A hM)
      have e : A * (m + 1) = A * m + A := Nat.mul_succ _ _
      have next := ih (m+1) (by omega) (n - Q.natDegree) (by omega) (by omega)
      rw [pow_succ', shiftEval_mul] at next
      unfold shiftEval Polynomial.sum at next
      rw [sum_eq_single Q.natDegree] at next
      · dsimp only at next
        rw [Nat.sub_add_cancel (by omega : Q.natDegree ≤ n), coeff_natDegree] at next
        exact (mul_eq_zero.mp next).resolve_left (leadingCoeff_ne_zero.mpr hq)
      · intro i hi hne
        have := le_natDegree_of_mem_supp i hi
        change Q.coeff i * shiftEval (Q ^ m) f (n - Q.natDegree + i) = 0
        rw [ih m hM _ (by omega) (by omega), mul_zero]
      · exact fun hbad ↦ (hbad (natDegree_mem_support_of_ne_zero hq)).elim
  exact fun n hn ↦ wide n M le_rfl n hn (by omega)

lemma fixed_recurrence {P : ℕ → ℤ[X]} {f : ℕ → ℤ} {D : ℕ}
    (hne : ∃ t < D, P t ≠ 0) (hend : ∀ x, horner P f D x = 0)
    (hg : ∀ L : ℕ, ∃ M : ℕ, ∀ m ≥ M, ∀ n ≤ L * m, |f n| < 2 ^ m) :
    ∃ B : ℤ[X], B ≠ 0 ∧ ∀ n, shiftEval B f n = 0 := by
  classical
  let t := Nat.find hne
  let Q := P t
  obtain ⟨ht, hq⟩ : t < D ∧ Q ≠ 0 := Nat.find_spec hne
  have vanish (i : ℕ) (hi : i ≤ t) : horner P f i = fun _ ↦ 0 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have e : P i = 0 := by
        by_contra ne
        exact Nat.find_min hne (show i < t from hi) ⟨by omega, ne⟩
      rw [horner, ih (by omega), e]
      simp [shiftEval]
  have hs : ∃ j ≤ D, horner P f j = shiftEval Q f := by
    refine ⟨t+1, ht, ?_⟩
    rw [horner, vanish t le_rfl]
    simp [Q]
  let size := fun B : ℤ[X] ↦ B.natDegree + weight B
  let R := size (X * derivative Q) + ∑ i ∈ range D, size (P i)
  have hp (i : ℕ) (hi : i < D) : fits R (P i) := by
    have := single_le_sum (f := fun j ↦ size (P j)) (fun _ _ ↦ Nat.zero_le _)
      (mem_range.mpr hi)
    unfold fits R
    dsimp [size] at *
    omega
  have hd : fits R (X * derivative Q) := by unfold fits R size; omega
  let A := 4 * R + 4
  have ha : 0 < A := by unfold A; omega
  obtain ⟨M₀, hM⟩ := hg (2 * A + R)
  let M := M₀ + A + Q.natDegree
  have hm : A + Q.natDegree ≤ A * M :=
    le_trans (by unfold M; omega : A + Q.natDegree ≤ M) (Nat.le_mul_of_pos_left M ha)
  have win : ∀ m ≥ M, ∀ n, A * m ≤ n → n ≤ 2 * (A * m) → shiftEval (Q ^ m) f n = 0 := by
    intro m h n hl hu
    have hh := hM m (by unfold M at h; omega)
    have hpos : (0 : ℤ) < 2 ^ m := by positivity
    have hb := (horner_contraction hp hd hs hend (H := 2 ^ m - 1) (by omega)
      (fun j hj ↦ Int.le_sub_one_of_lt (hh j hj)) m).1 n hl
      (by rw [add_mul (2 * A) R, mul_assoc 2 A]; omega)
    by_contra ne
    have hn : 1 ≤ |shiftEval (Q ^ m) f n| := by have := abs_pos.mpr ne; omega
    have := mul_le_mul_of_nonneg_left hn hpos.le
    omega
  have tail := widen_windows hq ha hm win
  refine ⟨X ^ (A * M) * Q ^ M, mul_ne_zero (pow_ne_zero _ X_ne_zero)
    (pow_ne_zero _ hq), fun n ↦ ?_⟩
  rw [shiftEval_mul, ← monomial_one_right_eq_X_pow, shiftEval_monomial, one_mul]
  exact tail _ (by omega)

theorem polynomial_of_recurrence {f : ℕ → ℤ} {k : ℕ}
    (hper : ∀ p : ℕ, p.Prime → ∀ n : ℕ, (p : ℤ) ∣ (f (n + p ^ k) - f n))
    {Q : ℤ[X]} (hq : Q ≠ 0) (hrec : ∀ n, shiftEval Q f n = 0) :
    ∃ P : ℚ[X], ∀ n : ℕ, (f n : ℚ) = P.eval (n : ℚ) := by
  obtain ⟨r, B, he, _, hb, _⟩ := strip_X_sub_one_pow Q hq
  rw [he] at hrec
  have kill (n : ℕ) : fwdDiff^[r] f n = 0 := by
    obtain ⟨p, hp, hp'⟩ := Nat.exists_infinite_primes
      ((B.eval 1).natAbs + (fwdDiff^[r] f n).natAbs + 1)
    let : Fact p.Prime := ⟨hp'⟩
    have hgood : ¬ (p : ℤ) ∣ B.eval 1 := fun hd ↦
      hb (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega))
    have hd := period_collapse (N := n + r + B.natDegree + p ^ k)
      (fun y _ ↦ hrec y) (fun y _ ↦ hper p hp' y) hgood n (by omega)
    exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
  refine ⟨newtonRatPoly f r, fun n ↦ ?_⟩
  rw [(finite_poly_iff f r n).mp (fun x _ ↦ kill x) n le_rfl, newtonRatPoly_eval]

end

end ArithmeticJets.SharpRigidity
