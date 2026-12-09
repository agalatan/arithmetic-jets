-- ArithmeticJets/SquareJetModulus.lean
module

public import ArithmeticJets.SimultaneousMinima

/-! # The exact Newton modulus of the square-shift jets

Issue #2 starts from integer sequences on a grid `{0, ..., Y}` that satisfy
`f (x + p ^ (2 * i)) ≡ f x (mod p ^ i)` for every prime `p` and every level `i`.
This file proves the facts about them that the joint product uses.

* A jet vanishing on `0, ..., k - 1` has `lcm (1, ..., ⌊√k⌋) ∣ f k`.
* `lcm (1, ..., ⌊√k⌋) * choose x k` is such a jet at every level, so the modulus is exact.
* A nonzero jet with that zero prefix takes a value of size at least the modulus, on every
  grid and with no degree hypothesis. On the grid `{0, ..., k}` this is attained.
* For any nested family of such jets, the product of their sup norms is at least
  `∏ j < t, lcm (1, ..., j) ^ (2 * j + 1)`.

The last bound has no loss against the covolume. It says nothing about the size of the
weighted LCM sum itself, which is the analytic target of the issue.
-/

@[expose] public section
namespace ArithmeticJets.SquareJet

open Finset

/-- Square-shift jets on the grid `{0, ..., Y}`: shifting by `p ^ (2 * i)` preserves the
value modulo `p ^ i`, for every prime `p` and every level `i`. -/
def IsSquareJet (Y : ℕ) (f : ℕ → ℤ) : Prop :=
  ∀ p i x : ℕ, p.Prime → x + p ^ (2 * i) ≤ Y → (p : ℤ) ^ i ∣ f (x + p ^ (2 * i)) - f x

/-- Integer multiples of a jet are jets. -/
theorem IsSquareJet.const_mul {Y : ℕ} {f : ℕ → ℤ} (hf : IsSquareJet Y f) (c : ℤ) :
    IsSquareJet Y fun x ↦ c * f x := by
  intro p i x hp hx
  rw [← mul_sub]
  exact (hf p i x hp hx).mul_left c

/-- A jet restricts to every shorter grid. -/
theorem IsSquareJet.mono {Y Z : ℕ} {f : ℕ → ℤ} (hf : IsSquareJet Y f) (hZ : Z ≤ Y) :
    IsSquareJet Z f :=
  fun p i x hp hx ↦ hf p i x hp (hx.trans hZ)

/-- One congruence with the zero prefix: `p ^ i` divides the first value after the prefix
as soon as `p ^ (2 * i)` fits below it. -/
theorem prime_pow_dvd_of_prefix {Y k : ℕ} {f : ℕ → ℤ} (hf : IsSquareJet Y f) (hk : k ≤ Y)
    (h0 : ∀ x < k, f x = 0) {p i : ℕ} (hp : p.Prime) (hpi : p ^ (2 * i) ≤ k) :
    (p : ℤ) ^ i ∣ f k := by
  have hpos : 0 < p ^ (2 * i) := pow_pos hp.pos _
  have h := hf p i (k - p ^ (2 * i)) hp (by rw [Nat.sub_add_cancel hpi]; exact hk)
  rwa [Nat.sub_add_cancel hpi, h0 _ (Nat.sub_lt (hpos.trans_le hpi) hpos), sub_zero] at h

/-- Every positive integer up to `⌊√k⌋` divides the first value after a zero prefix of
length `k`. -/
theorem dvd_of_prefix {Y k : ℕ} {f : ℕ → ℤ} (hf : IsSquareJet Y f) (hk : k ≤ Y)
    (h0 : ∀ x < k, f x = 0) {n : ℕ} (hn : n ≠ 0) (hnk : n ≤ Nat.sqrt k) :
    (n : ℤ) ∣ f k := by
  rw [Int.natCast_dvd]
  by_cases hm : (f k).natAbs = 0
  · rw [hm]
    exact dvd_zero n
  rw [← Nat.factorization_prime_le_iff_dvd hn hm]
  intro q hq
  rw [← hq.pow_dvd_iff_le_factorization hm, ← Int.natCast_dvd, Nat.cast_pow]
  refine prime_pow_dvd_of_prefix hf hk h0 hq ?_
  have hle : q ^ n.factorization q ≤ Nat.sqrt k :=
    (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.ordProj_dvd n q)).trans hnk
  calc
    q ^ (2 * n.factorization q) = q ^ n.factorization q * q ^ n.factorization q := by
      rw [two_mul, pow_add]
    _ ≤ Nat.sqrt k * Nat.sqrt k := Nat.mul_le_mul hle hle
    _ ≤ k := Nat.sqrt_le k

/-- **Necessity.** A jet vanishing on `0, ..., k - 1` has `lcm (1, ..., ⌊√k⌋) ∣ f k`. -/
theorem lcmUpto_sqrt_dvd {Y k : ℕ} {f : ℕ → ℤ} (hf : IsSquareJet Y f) (hk : k ≤ Y)
    (h0 : ∀ x < k, f x = 0) : (Nat.lcmUpto (Nat.sqrt k) : ℤ) ∣ f k := by
  rw [Int.natCast_dvd]
  refine Finset.lcm_dvd fun n hn ↦ ?_
  obtain ⟨hn1, hnk⟩ := mem_Icc.mp hn
  exact Int.natCast_dvd.mp (dvd_of_prefix hf hk h0 (Nat.one_le_iff_ne_zero.mp hn1) hnk)

/-- The prime-power content of `lcm (1, ..., s) * choose (p ^ (2 * i)) j` for a lower index
below `(s + 1) ^ 2`. The factor `j` can cancel at most `p ^ (2 * log_p s + 1)`. -/
theorem prime_pow_dvd_lcmUpto_mul_choose {p i j s : ℕ} (hp : p.Prime) (hj : 0 < j)
    (hjs : j < (s + 1) ^ 2) : p ^ i ∣ Nat.lcmUpto s * (p ^ (2 * i)).choose j := by
  have hq : 0 < p ^ (2 * i) := pow_pos hp.pos _
  have hg : 0 < Nat.gcd (p ^ (2 * i)) j := Nat.gcd_pos_of_pos_right _ hj
  obtain ⟨b, hb, hgb⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_left (p ^ (2 * i)) j)
  -- The absorption identity `q * choose (q - 1) (j - 1) = choose q j * j`.
  have habs : p ^ (2 * i) ∣ (p ^ (2 * i)).choose j * j := by
    obtain ⟨q, hq'⟩ := Nat.exists_eq_add_one_of_ne_zero hq.ne'
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hj.ne'
    rw [hq']
    exact ⟨q.choose r, (Nat.add_one_mul_choose_eq q r).symm⟩
  have hdiv : p ^ (2 * i) / Nat.gcd (p ^ (2 * i)) j ∣ (p ^ (2 * i)).choose j := by
    refine (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_right ?_
    refine Nat.dvd_of_mul_dvd_mul_left hg ?_
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _), mul_left_comm,
      Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
    exact habs
  rw [hgb, Nat.pow_div hb hp.pos] at hdiv
  have hlog : p ^ Nat.log p s ∣ Nat.lcmUpto s := by
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · simp
    · exact Finset.dvd_lcm (f := id) (mem_Icc.mpr ⟨pow_pos hp.pos _, Nat.pow_log_le_self p hs.ne'⟩)
  have hb' : b < 2 * Nat.log p s + 2 := by
    rw [← Nat.pow_lt_pow_iff_right hp.one_lt]
    calc
      p ^ b ≤ j := hgb ▸ Nat.le_of_dvd hj (Nat.gcd_dvd_right _ _)
      _ < (s + 1) ^ 2 := hjs
      _ ≤ (p ^ (Nat.log p s + 1)) ^ 2 :=
        Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self hp.one_lt s) 2
      _ = p ^ (2 * Nat.log p s + 2) := by rw [← pow_mul]; congr 1; ring
  calc
    p ^ i ∣ p ^ (Nat.log p s + (2 * i - b)) := pow_dvd_pow p (by omega)
    _ = p ^ Nat.log p s * p ^ (2 * i - b) := pow_add _ _ _
    _ ∣ Nat.lcmUpto s * (p ^ (2 * i)).choose j := Nat.mul_dvd_mul hlog hdiv

/-- **Sufficiency.** The scaled binomial `lcm (1, ..., ⌊√k⌋) * choose x k` satisfies the
congruences at every prime and every level, on every grid. -/
theorem newton_isSquareJet (k Y : ℕ) :
    IsSquareJet Y fun x ↦ (Nat.lcmUpto (Nat.sqrt k) : ℤ) * (x.choose k : ℤ) := by
  intro p i x hp _
  have hsum : (x + p ^ (2 * i)).choose k =
      ∑ a ∈ range k, x.choose a * (p ^ (2 * i)).choose (k - a) + x.choose k := by
    rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ]
    simp
  have hN : p ^ i ∣ Nat.lcmUpto (Nat.sqrt k) *
      ∑ a ∈ range k, x.choose a * (p ^ (2 * i)).choose (k - a) := by
    rw [mul_sum]
    refine dvd_sum fun a ha ↦ ?_
    rw [mul_left_comm]
    refine Dvd.dvd.mul_left (prime_pow_dvd_lcmUpto_mul_choose hp ?_ ?_) _
    · have := mem_range.mp ha
      omega
    · calc
        k - a ≤ k := Nat.sub_le k a
        _ < (Nat.sqrt k + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt k
  have hcast : (Nat.lcmUpto (Nat.sqrt k) : ℤ) * ((x + p ^ (2 * i)).choose k : ℤ) -
      (Nat.lcmUpto (Nat.sqrt k) : ℤ) * (x.choose k : ℤ) =
      ((Nat.lcmUpto (Nat.sqrt k) *
        ∑ a ∈ range k, x.choose a * (p ^ (2 * i)).choose (k - a) : ℕ) : ℤ) := by
    rw [hsum]
    push_cast
    ring
  rw [hcast, ← Nat.cast_pow]
  exact Int.natCast_dvd_natCast.mpr hN

/-- **The Newton modulus is exactly `lcm (1, ..., ⌊√k⌋)`.** The values at `k` of the jets
on `{0, ..., Y}` that vanish on `0, ..., k - 1` are precisely its integer multiples. -/
theorem newton_modulus_exact {k Y : ℕ} (hk : k ≤ Y) (c : ℤ) :
    (∃ f : ℕ → ℤ, IsSquareJet Y f ∧ (∀ x < k, f x = 0) ∧ f k = c) ↔
      (Nat.lcmUpto (Nat.sqrt k) : ℤ) ∣ c := by
  constructor
  · rintro ⟨f, hf, h0, rfl⟩
    exact lcmUpto_sqrt_dvd hf hk h0
  · rintro ⟨d, rfl⟩
    refine ⟨fun x ↦ d * ((Nat.lcmUpto (Nat.sqrt k) : ℤ) * (x.choose k : ℤ)),
      (newton_isSquareJet k Y).const_mul d, fun x hx ↦ ?_, ?_⟩
    · simp [Nat.choose_eq_zero_of_lt hx]
    · simp [mul_comm]

/-- **Sup-norm lower bound on every grid.** A nonzero jet with a zero prefix of length `k`
takes a value of absolute value at least `lcm (1, ..., ⌊√k⌋)`. No bound on the degree of
`f` is assumed. -/
theorem exists_lcmUpto_le_natAbs {Y k : ℕ} {f : ℕ → ℤ} (hf : IsSquareJet Y f)
    (h0 : ∀ x < k, f x = 0) (hne : ∃ x ≤ Y, f x ≠ 0) :
    ∃ x ≤ Y, Nat.lcmUpto (Nat.sqrt k) ≤ (f x).natAbs := by
  classical
  obtain ⟨hmY, hm⟩ := Nat.find_spec hne
  have hpre : ∀ x < Nat.find hne, f x = 0 := by
    intro x hx
    by_contra hfx
    exact Nat.find_min hne hx ⟨hx.le.trans hmY, hfx⟩
  have hkm : k ≤ Nat.find hne := by
    by_contra hlt
    exact hm (h0 _ (not_le.mp hlt))
  refine ⟨Nat.find hne, hmY, ?_⟩
  calc
    Nat.lcmUpto (Nat.sqrt k) ≤ Nat.lcmUpto (Nat.sqrt (Nat.find hne)) :=
      Nat.le_of_dvd (Nat.lcmUpto_pos _) (Nat.lcmUpto_dvd_lcmUpto (Nat.sqrt_le_sqrt hkm))
    _ ≤ (f (Nat.find hne)).natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hm) (Int.natCast_dvd.mp (lcmUpto_sqrt_dvd hf hmY hpre))

/-- **The bound is attained on the minimal grid.** On `{0, ..., k}` the scaled binomial is a
nonzero jet with zero prefix whose values are all at most `lcm (1, ..., ⌊√k⌋)`. -/
theorem minimal_grid_attained (k : ℕ) :
    ∃ f : ℕ → ℤ, IsSquareJet k f ∧ (∀ x < k, f x = 0) ∧ (∃ x ≤ k, f x ≠ 0) ∧
      ∀ x ≤ k, (f x).natAbs ≤ Nat.lcmUpto (Nat.sqrt k) := by
  refine ⟨fun x ↦ (Nat.lcmUpto (Nat.sqrt k) : ℤ) * (x.choose k : ℤ), newton_isSquareJet k k,
    fun x hx ↦ by simp [Nat.choose_eq_zero_of_lt hx], ⟨k, le_rfl, ?_⟩, fun x hx ↦ ?_⟩
  · simp [Nat.lcmUpto_ne_zero]
  · rcases hx.lt_or_eq with hlt | rfl
    · simp [Nat.choose_eq_zero_of_lt hlt]
    · simp

/-- **Joint product bound without loss.** Take one nonzero jet for each prefix length
`1 ≤ k < t ^ 2` on a common grid, with sup norm at most `A k`. The product of the `A k` is
at least `∏ j < t, lcm (1, ..., j) ^ (2 * j + 1)`. -/
theorem joint_product_lower {t Y : ℕ} (F : ℕ → ℕ → ℤ) (A : ℕ → ℕ)
    (hF : ∀ k ∈ Ico 1 (t ^ 2), IsSquareJet Y (F k) ∧ (∀ x < k, F k x = 0) ∧
      (∃ x ≤ Y, F k x ≠ 0) ∧ ∀ x ≤ Y, (F k x).natAbs ≤ A k) :
    ∏ j ∈ Ico 1 t, Nat.lcmUpto j ^ (2 * j + 1) ≤ ∏ k ∈ Ico 1 (t ^ 2), A k := by
  rw [← SimultaneousMinima.joint_newton_covolume_prod]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ Nat.zero_le _) fun k hk ↦ ?_
  obtain ⟨hf, h0, hne, hA⟩ := hF k hk
  obtain ⟨x, hx, hle⟩ := exists_lcmUpto_le_natAbs hf h0 hne
  exact hle.trans (hA x hx)

/-- The logarithmic form: the weighted LCM sum is at most the sum of the logarithms of the
sup norms of any such family. -/
theorem weighted_lcm_le_sum_log {t Y : ℕ} (F : ℕ → ℕ → ℤ) (A : ℕ → ℕ)
    (hF : ∀ k ∈ Ico 1 (t ^ 2), IsSquareJet Y (F k) ∧ (∀ x < k, F k x = 0) ∧
      (∃ x ≤ Y, F k x ≠ 0) ∧ ∀ x ≤ Y, (F k x).natAbs ≤ A k) :
    ∑ j ∈ Ico 1 t, (2 * (j : ℝ) + 1) * Real.log (Nat.lcmUpto j) ≤
      ∑ k ∈ Ico 1 (t ^ 2), Real.log (A k) := by
  rw [← SimultaneousMinima.joint_newton_covolume_eq_weighted_lcm]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  obtain ⟨hf, h0, hne, hA⟩ := hF k hk
  obtain ⟨x, hx, hle⟩ := exists_lcmUpto_le_natAbs hf h0 hne
  exact Real.log_le_log (by exact_mod_cast Nat.lcmUpto_pos _)
    (by exact_mod_cast hle.trans (hA x hx))

end ArithmeticJets.SquareJet
