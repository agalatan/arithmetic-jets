-- ArithmeticJets/RealSignDominance.lean
module

public import ArithmeticJets.SkolemProblem
public import Mathlib.Tactic
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Data.Nat.Log

@[expose] public section
namespace ArithmeticJets.RealSign

/-! # Finite sign tests from stabilization on the two parity classes -/

open Filter ArithmeticJets.ExplicitBounds

/-- Each parity may independently have sign +, -, or 0 after the cutoff. -/
def Stable (u : ℕ → ℤ) (M : ℕ) : Prop :=
  ∀ n j, 2 * M ≤ n → 2 * M ≤ j → n % 2 = j % 2 →
    (0 ≤ u n ↔ 0 ≤ u j) ∧ (u n = 0 ↔ u j = 0)

/-- Both directions are required. The inclusive finite test must see both parities. -/
theorem sign_tests {u : ℕ → ℤ} {M N : ℕ} (h : Stable u M) (hN : 2 * M + 1 ≤ N) :
    ((∀ᶠ n in atTop, 0 ≤ u n) ↔ ∀ n, N ≤ n → 0 ≤ u n) ∧
    ((∀ n ≤ N, 0 ≤ u n) ↔ ∀ n, 0 ≤ u n) := by
  simp only [eventually_atTop]
  constructor
  · constructor
    · rintro ⟨j, hj⟩ n hn
      exact (h n (n + 2 * j) (by omega) (by omega) (by omega)).1.mpr
        (hj _ (by omega))
    · exact fun hn ↦ ⟨N, hn⟩
  · constructor
    · intro hall n
      by_cases hn : n ≤ N
      · exact hall n hn
      exact (h n (2 * M + n % 2) (by omega) (by omega) (by omega)).1.mpr
        (hall _ (by omega))
    · exact fun hall n _ ↦ hall n

/-- The archived zero-periodicity test allows any even period and uses a strict cutoff. -/
theorem zero_test {u : ℕ → ℤ} {M L N : ℕ} (h : Stable u M)
    (hL : 2 ∣ L) (hN : 2 * M ≤ N) : ZerosPeriodicFrom u L N := by
  intro i j hi hj he
  have he' : i % 2 = j % 2 := by
    rw [← Nat.mod_mod_of_dvd i hL, ← Nat.mod_mod_of_dvd j hL, he]
  exact (h i j (by omega) (by omega) he').2

/-!
## An explicit growth threshold for separated real roots

Bernoulli's inequality yields a factor of two for every block of `L` steps.
The binary length of `B` bounds the number of blocks needed for each factor of `B`.
-/

/-- A ratio of at least `1 + 1 / L` beats the coefficient bound after a number
of blocks linear in the order and the binary length of the height parameter. -/
theorem block_growth {k B L m : ℕ} (hB : 2 ≤ B) (hL : 0 < L)
    (hm : L * (k + (Nat.log 2 B + 1) * (18 * k)) ≤ m) :
    (k : ℝ) * (B : ℝ) ^ (18 * k) < (1 + 1 / (L : ℝ)) ^ m := by
  have hBpos : 0 < B := by omega
  have hLpos : 0 < (L : ℝ) := by positivity
  have bern : (2 : ℝ) ≤ (1 + 1 / (L : ℝ)) ^ L := by
    calc
      _ = 1 + L * (1 / (L : ℝ)) := by rw [mul_one_div, div_self hLpos.ne']; norm_num
      _ ≤ _ := one_add_mul_le_pow (by linarith [one_div_pos.mpr hLpos]) L
  let d := Nat.log 2 B + 1
  have hd : B ≤ 2 ^ d := (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) B).le
  have lo : k * B ^ (18 * k) < (2 : ℕ) ^ (k + d * (18 * k)) := by
    calc
      _ < 2 ^ k * B ^ (18 * k) :=
        Nat.mul_lt_mul_of_pos_right k.lt_two_pow_self (by positivity)
      _ ≤ 2 ^ k * (2 ^ d) ^ (18 * k) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd _)
      _ = _ := by rw [← pow_mul, pow_add]
  have one : 1 ≤ 1 + 1 / (L : ℝ) := le_add_of_nonneg_right (by positivity)
  calc
    _ < (2 : ℝ) ^ (k + d * (18 * k)) := by exact_mod_cast lo
    _ ≤ ((1 + 1 / (L : ℝ)) ^ L) ^ (k + d * (18 * k)) :=
      pow_le_pow_left₀ (by norm_num) bern _
    _ ≤ _ := by rw [← pow_mul]; exact pow_le_pow_right₀ one hm

/-- The coarser power cutoff follows by bounding the binary length of `B` by `B`. -/
theorem ratio_growth {k B m : ℕ} (hk : 0 < k) (hB : 2 ≤ B)
    (hm : 20 * k * B ^ (2 * k - 1) ≤ m) :
    (k : ℝ) * (B : ℝ) ^ (18 * k) < (1 + 1 / (B : ℝ) ^ (2 * (k - 1))) ^ m := by
  have hBpos : 0 < B := by omega
  have hd : Nat.log 2 B + 1 ≤ B := Nat.log_lt_self 2 hBpos.ne'
  have hblocks : k + (Nat.log 2 B + 1) * (18 * k) ≤ 20 * k * B := by
    nlinarith [Nat.mul_le_mul_left k hB, Nat.mul_le_mul_right (18 * k) hd]
  rw [← Nat.cast_pow B (2 * (k - 1))]
  refine block_growth hB (by positivity) ?_
  refine (Nat.mul_le_mul_left _ hblocks).trans (le_trans (le_of_eq ?_) hm)
  rw [show 2 * k - 1 = 2 * (k - 1) + 1 by omega, pow_succ]
  ring

/-! ## A strict sign certificate for finite exponential sums -/

/-- Only ratios to the largest root matter. No pairwise separation of lower roots is needed. -/
def Separated (x : ℕ → ℤ) (k B L : ℕ) : Prop :=
  (∀ n, x n = 0) ∨ ∃ (d : ℕ) (a b : Fin d → ℝ) (i : Fin d),
    d ≤ k ∧ a i ≠ 0 ∧ 0 < b i ∧
    (∀ n, (x n : ℝ) = ∑ j, a j * b j ^ n) ∧
    ∀ j, j ≠ i → |a j| ≤ (B : ℝ) ^ (18 * k) * |a i| ∧
      (1 + 1 / (L : ℝ)) * |b j| ≤ b i

/-- Bound the sum of all the smaller terms together, retaining strictness for rank one. -/
theorem sum_dominated {k d m : ℕ} {a b : Fin d → ℝ} {i : Fin d} {C q : ℝ}
    (hd : d ≤ k) (ha : a i ≠ 0) (hb : 0 < b i) (hC : 0 ≤ C) (hq : 0 < q)
    (hs : ∀ j, j ≠ i → |a j| ≤ C * |a i| ∧ q * |b j| ≤ b i)
    (hg : k * C < q ^ m) :
    |∑ j ∈ Finset.univ.erase i, a j * b j ^ m| < |a i| * b i ^ m := by
  let s := Finset.univ.erase i
  have ht : ∀ j ∈ s, q ^ m * |a j * b j ^ m| ≤ C * (|a i| * b i ^ m) := by
    intro j hj
    obtain ⟨hu, hv⟩ := hs j (Finset.mem_erase.mp hj).1
    rw [abs_mul, abs_pow, mul_left_comm, ← mul_pow, ← mul_assoc C]
    exact mul_le_mul hu (pow_le_pow_left₀ (by positivity) hv m) (by positivity) (by positivity)
  have hc : s.card ≤ k := (Finset.card_le_univ s).trans (by simpa using hd)
  apply lt_of_mul_lt_mul_left _ (pow_nonneg hq.le m)
  calc
    _ ≤ q ^ m * ∑ j ∈ s, |a j * b j ^ m| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ = ∑ j ∈ s, q ^ m * |a j * b j ^ m| := Finset.mul_sum _ _ _
    _ ≤ ∑ _j ∈ s, C * (|a i| * b i ^ m) := Finset.sum_le_sum ht
    _ = (s.card : ℝ) * (C * (|a i| * b i ^ m)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ k * (C * (|a i| * b i ^ m)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
    _ < q ^ m * (|a i| * b i ^ m) := by
      rw [← mul_assoc]
      exact mul_lt_mul_of_pos_right hg (by positivity)

theorem sum_sign {d m : ℕ} {a b : Fin d → ℝ} {i : Fin d}
    (h : |∑ j ∈ Finset.univ.erase i, a j * b j ^ m| < |a i| * b i ^ m) :
    0 < (∑ j, a j * b j ^ m) * a i := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  rcases le_or_gt 0 (a i) with ha | ha
  · rw [abs_of_nonneg ha] at h
    have hp : 0 < a i := lt_of_le_of_ne ha fun he ↦ by
      rw [← he, zero_mul] at h
      exact (abs_nonneg _).not_gt h
    exact mul_pos (by linarith [(abs_lt.mp h).1]) hp
  · rw [abs_of_neg ha] at h
    exact mul_pos_of_neg_of_neg (by linarith [(abs_lt.mp h).2]) ha

/-- A parity is either zero throughout or has the strict sign of a fixed amplitude. -/
theorem separated_sign {x : ℕ → ℤ} {k B L M : ℕ} (h : Separated x k B L)
    (hg : ∀ m ≥ M, (k : ℝ) * (B : ℝ) ^ (18 * k) <
      (1 + 1 / (L : ℝ)) ^ m) :
    (∀ n, x n = 0) ∨ ∃ c : ℝ, ∀ n ≥ M, 0 < (x n : ℝ) * c := by
  rcases h with hz | ⟨d, a, b, i, hd, ha, hb, he, hs⟩
  · exact Or.inl hz
  right
  refine ⟨a i, fun n hn ↦ ?_⟩
  rw [he]
  exact sum_sign (sum_dominated hd ha hb (by positivity) (by positivity) hs (hg n hn))

end ArithmeticJets.RealSign
