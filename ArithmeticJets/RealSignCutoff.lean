-- ArithmeticJets/RealSignCutoff.lean
module

public import ArithmeticJets.RealSignDominance

@[expose] public section
namespace ArithmeticJets.RealSign

open ArithmeticJets.ExplicitBounds

/-!
# Comparing the real-root sign cutoff with the explicit Skolem threshold

The polynomial in the tower's starting value that bounds the binary exponent
already fits under the first exponential. The last five iterations are slack.
-/

/-- Both parity classes of the real-root bound fit inside the proposed threshold. -/
theorem signs_bound (k H : ℕ) (hk : 0 < k) :
    2 * (20 * k * (1 + k * H) ^ (2 * k - 1)) + 1 ≤ signsExplicit k H := by
  let z := k.factorial + H + 490
  have hkz : k + 1 ≤ z := by
    have := Nat.self_le_factorial k
    unfold z
    omega
  have hHz : H + 1 ≤ z := by unfold z; omega
  have hz : z ≤ 2 ^ z := Nat.lt_two_pow_self.le
  have hb : 1 + k * H ≤ (2 ^ z) ^ 2 := by
    rw [sq]
    exact le_trans (by nlinarith : 1 + k * H ≤ (k + 1) * (H + 1))
      (Nat.mul_le_mul (hkz.trans hz) (hHz.trans hz))
  have hp : (1 + k * H) ^ (2 * k - 1) ≤ 2 ^ (z * (4 * z)) := by
    refine le_trans (Nat.pow_le_pow_left hb _) ?_
    rw [← pow_mul, ← pow_mul]
    exact Nat.pow_le_pow_right (by positivity) (Nat.mul_le_mul_left z (by omega))
  have hexp (n : ℕ) (hn : 16 ≤ n) : 6 + (n + n * (4 * n)) ≤ 2 ^ n := by
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n h ih =>
      rw [pow_succ]
      nlinarith
  let f : ℕ → ℕ := fun x ↦ 2 ^ x
  have grow (r n : ℕ) : n ≤ f^[r] n := by
    induction r with
    | zero => exact le_rfl
    | succ r ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans Nat.lt_two_pow_self.le
  calc
    _ ≤ 2 ^ 6 * (k * (1 + k * H) ^ (2 * k - 1)) := by
      have h : 0 < k * (1 + k * H) ^ (2 * k - 1) := by positivity
      rw [mul_assoc 20]
      omega
    _ ≤ 2 ^ 6 * (2 ^ z * 2 ^ (z * (4 * z))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (le_trans (by omega : k ≤ z) hz) hp)
    _ = 2 ^ (6 + (z + z * (4 * z))) := by rw [← pow_add, ← pow_add]
    _ ≤ 2 ^ (2 ^ z) := Nat.pow_le_pow_right (by positivity) (hexp z (by unfold z; omega))
    _ ≤ f^[5] (f^[2] z) := grow 5 (f^[2] z)
    _ = signsExplicit k H := by rw [← Function.iterate_add_apply]; rfl

/-!
## Comparing parity and the real-root cutoff with the explicit Skolem bounds

The factor R in the zero bound already dominates the cutoff. The tower in the
remaining summand is irrelevant to the comparison.
-/

theorem torsion_lower (k : ℕ) : 4 ≤ torsionBound k.factorial := by
  have hf := Nat.factorial_pos k
  calc
    4 = 2 ^ 2 := rfl
    _ ≤ (2 * k.factorial) ^ 2 := Nat.pow_le_pow_left (by omega) _
    _ ≤ torsionBound k.factorial := Nat.pow_le_pow_right (by omega) (by omega)

theorem period_two (k : ℕ) : 2 ∣ skolemPeriod k :=
  Nat.dvd_factorial (by norm_num) ((show 2 ≤ 4 by norm_num).trans (torsion_lower k))

theorem zeros_bound (k H : ℕ) (hk : 0 < k) :
    2 * (20 * k * (1 + k * H) ^ (2 * k - 1)) + 1 ≤ skolemExplicit k H := by
  let F := k.factorial
  let P := skolemPeriod k
  let R := k ^ 2 * (H + 1) ^ P * (2 * P) ^ k * (F * (k ^ k * (H + 1) ^ k) ^ k)
  have hp : 24 ≤ P := Nat.factorial_le (torsion_lower k)
  have h₁ : k ≤ k ^ 2 * (H + 1) ^ P := by
    exact (show k ≤ k ^ 2 by nlinarith).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have h₂ : 40 ≤ (2 * P) ^ k := by
    calc
      40 ≤ (2 * P) ^ 1 := by rw [pow_one]; omega
      _ ≤ _ := Nat.pow_le_pow_right (by omega) hk
  have h₃ : (1 + k * H) ^ (2 * k - 1) ≤ F * (k ^ k * (H + 1) ^ k) ^ k := by
    have hb : 1 + k * H ≤ k * (H + 1) := by rw [mul_add, mul_one]; omega
    have he : 2 * k - 1 ≤ k * k := by
      have hs : ∀ x : ℕ, 2 * x ≤ x * x + 1 := by rintro (_|n) <;> nlinarith
      exact Nat.sub_le_iff_le_add.mpr (hs k)
    rw [← mul_pow, ← pow_mul]
    exact ((Nat.pow_le_pow_left hb _).trans (Nat.pow_le_pow_right (by positivity) he)).trans
      (Nat.le_mul_of_pos_left _ (Nat.factorial_pos k))
  have hr : k * 40 * (1 + k * H) ^ (2 * k - 1) ≤ R :=
    Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) h₃
  have tail (u : ℕ) : R + 1 ≤ (k + 1) * (P * (u + R + 1 + 1)) + k + P := by
    calc
      R + 1 ≤ u + R + 1 + 1 := by omega
      _ ≤ P * (u + R + 1 + 1) := Nat.le_mul_of_pos_left _ (by omega)
      _ ≤ (k + 1) * (P * (u + R + 1 + 1)) := Nat.le_mul_of_pos_left _ (by omega)
      _ ≤ _ := (Nat.le_add_right _ k).trans (Nat.le_add_right _ P)
  calc
    _ = k * 40 * (1 + k * H) ^ (2 * k - 1) + 1 := by ring
    _ ≤ R + 1 := Nat.add_le_add_right hr 1
    _ ≤ skolemExplicit k H := by unfold skolemExplicit; apply tail

/-! ## Explicit positivity and zero-set tests on separated parity expansions -/

open Filter

theorem same_sign {x y : ℤ} {c : ℝ} (hx : 0 < (x : ℝ) * c) (hy : 0 < (y : ℝ) * c) :
    (0 ≤ x ↔ 0 ≤ y) ∧ (x = 0 ↔ y = 0) := by
  rcases mul_pos_iff.mp hx with ⟨h, hc⟩ | ⟨h, hc⟩ <;>
    rcases mul_pos_iff.mp hy with ⟨g, gd⟩ | ⟨g, gd⟩
  · norm_cast at h g
    omega
  · exact (hc.not_ge gd.le).elim
  · exact (gd.not_ge hc.le).elim
  · norm_cast at h g
    omega

/-- Either parity may vanish identically, including after coalescence of opposite roots. -/
theorem stable_of_growth {k B L M : ℕ} (u : ℕ → ℤ)
    (he : ∀ r < 2, Separated (fun m ↦ u (2 * m + r)) k B L)
    (hg : ∀ m ≥ M, (k : ℝ) * (B : ℝ) ^ (18 * k) < (1 + 1 / (L : ℝ)) ^ m) :
    Stable u M := by
  intro n j hn hj hij
  have en : 2 * (n / 2) + n % 2 = n := by omega
  have ej : 2 * (j / 2) + n % 2 = j := by omega
  rcases separated_sign (he (n % 2) (by omega)) hg with
    hz | ⟨c, hc⟩
  · have h := hz (n / 2)
    have g := hz (j / 2)
    rw [en] at h
    rw [ej] at g
    simp [h, g]
  · have h := hc (n / 2) (by omega)
    have g := hc (j / 2) (by omega)
    rw [en] at h
    rw [ej] at g
    exact same_sign h g

/-- Both sign conclusions and the strict zero-periodicity conclusion at the archived bounds. -/
theorem explicit_tests {k H : ℕ} (hk : 0 < k) (hH : 0 < H) (u : ℕ → ℤ)
    (he : ∀ r < 2, Separated (fun m ↦ u (2 * m + r)) k (1 + k * H)
      ((1 + k * H) ^ (2 * (k - 1)))) :
    ((∀ᶠ n in atTop, 0 ≤ u n) ↔ ∀ n, signsExplicit k H ≤ n → 0 ≤ u n) ∧
    ((∀ n ≤ signsExplicit k H, 0 ≤ u n) ↔ ∀ n, 0 ≤ u n) ∧
    ZerosPeriodicFrom u (skolemPeriod k) (skolemExplicit k H) := by
  have hB : 2 ≤ 1 + k * H := by
    have := Nat.mul_pos hk hH
    omega
  have st : Stable u (20 * k * (1 + k * H) ^ (2 * k - 1)) := by
    refine stable_of_growth u he fun m hm ↦ ?_
    push_cast
    simpa using ratio_growth hk hB hm
  obtain ⟨h₁, h₂⟩ := sign_tests st (signs_bound k H hk)
  exact ⟨h₁, h₂, zero_test st (period_two k) ((Nat.le_succ _).trans (zeros_bound k H hk))⟩

end ArithmeticJets.RealSign
