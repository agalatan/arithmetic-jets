module

public import ArithmeticJets.FueterDyadic

/-!
# The zero fiber at the exponent prime

On the line a + 3b = 0 modulo q the next digit of the value is controlled
by the base-three Fermat quotient. At q = 11 this digit vanishes identically.
-/

@[expose] public section

namespace ArithmeticJets.FueterPolya

/-- The gap and its geometric cofactor each contribute one copy of q. -/
theorem pow_shift_sq {q : ℕ} {x y : ℤ} (h : (q : ℤ) ∣ x - y) :
    (q : ℤ) ^ 2 ∣ x ^ q - y ^ q := by
  rw [sq, ← geom_sum₂_mul]
  exact mul_dvd_mul (dvd_geom_sum₂_self h) h

/-- Fermat reduction, including nonunits and negative bases. -/
theorem prime_pow_reduction {q : ℕ} (hq : q.Prime) (x : ℤ) : (q : ℤ) ∣ x ^ q - x :=
  Int.prime_dvd_pow_self_sub hq x

/-- Away from the exceptional primes the coefficient loses at most one factor of q. -/
theorem wieferich_cancel {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q)
    (hnw : ¬ (q : ℤ) ^ 2 ∣ (3 : ℤ) ^ (q - 1) - 1) {x : ℤ}
    (hd : (q : ℤ) ^ 2 ∣ 3 * ((3 : ℤ) ^ (q - 1) - 1) * x) : (q : ℤ) ∣ x := by
  have hp := Nat.prime_iff_prime_int.mp hq
  have h3 : ¬ (q : ℤ) ∣ 3 := by
    intro h
    have := Int.le_abs_of_dvd (by norm_num : (3 : ℤ) ≠ 0) h
    norm_num at this
    omega
  by_contra hx
  exact hnw (hp.pow_dvd_of_dvd_mul_left 2 h3 (hp.pow_dvd_of_dvd_mul_right 2 hx hd))

/-- Fermat reduction identifies the zero fiber modulo q with a single line. -/
theorem value_dvd_iff_line {q : ℕ} (hq : q.Prime) (a b : ℤ) :
    (q : ℤ) ∣ a ^ q + 3 * b ^ q ↔ (q : ℤ) ∣ a + 3 * b := by
  have hd : (q : ℤ) ∣ a ^ q + 3 * b ^ q - (a + 3 * b) := by
    rw [show a ^ q + 3 * b ^ q - (a + 3 * b) = (a ^ q - a) + 3 * (b ^ q - b) by ring]
    exact dvd_add (prime_pow_reduction hq a) (dvd_mul_of_dvd_right (prime_pow_reduction hq b) _)
  exact ⟨fun h => by simpa using dvd_sub h hd, fun h => by simpa using dvd_add hd h⟩

/-- On the line, the next digit is independent of the chosen lifts of a and b. -/
theorem value_next_digit {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) {a b : ℤ}
    (hl : (q : ℤ) ∣ a + 3 * b) :
    (q : ℤ) ^ 2 ∣ a ^ q + 3 * b ^ q + 3 * ((3 : ℤ) ^ (q - 1) - 1) * b ^ q := by
  have ho := hq.odd_of_ne_two (by omega)
  have hs := pow_shift_sq (x := a) (y := -(3 * b)) (q := q) (by simpa using hl)
  rw [ho.neg_pow, mul_pow, show (3 : ℤ) ^ q = 3 * 3 ^ (q - 1) by
    rw [← pow_succ', Nat.sub_add_cancel hq.pos]] at hs
  convert hs using 1
  ring

/-- Exactly the base-three Wieferich primes allow a nonzero residue pair to lift. -/
theorem value_square_iff {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) (a b : ℤ) :
    (q : ℤ) ^ 2 ∣ a ^ q + 3 * b ^ q ↔
      (q : ℤ) ∣ a + 3 * b ∧ ((q : ℤ) ∣ b ∨ (q : ℤ) ^ 2 ∣ (3 : ℤ) ^ (q - 1) - 1) := by
  constructor
  · intro hd
    have hl := (value_dvd_iff_line hq a b).mp ((dvd_pow_self _ (by norm_num : 2 ≠ 0)).trans hd)
    refine ⟨hl, or_iff_not_imp_right.mpr fun hnw => ?_⟩
    have hb := wieferich_cancel hq hq5 hnw (x := b ^ q)
      (by simpa using dvd_sub (value_next_digit hq hq5 hl) hd)
    exact (Nat.prime_iff_prime_int.mp hq).dvd_of_dvd_pow hb
  · rintro ⟨hl, h⟩
    have hc : (q : ℤ) ^ 2 ∣ 3 * ((3 : ℤ) ^ (q - 1) - 1) * b ^ q := by
      rcases h with hb | hw
      · exact dvd_mul_of_dvd_right
          ((pow_dvd_pow _ hq.two_le).trans (pow_dvd_pow_of_dvd hb q)) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hw _) _
    simpa using dvd_sub (value_next_digit hq hq5 hl) hc

/-- For nonexceptional q the second digit recovers both residues on the zero fiber.
Only agreement of values modulo q² is needed. -/
theorem value_residues_iff {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q)
    (hnw : ¬ (q : ℤ) ^ 2 ∣ (3 : ℤ) ^ (q - 1) - 1) {a b c d : ℤ}
    (hv : (q : ℤ) ∣ a ^ q + 3 * b ^ q) :
    (q : ℤ) ^ 2 ∣ (a ^ q + 3 * b ^ q) - (c ^ q + 3 * d ^ q) ↔
      (q : ℤ) ∣ a - c ∧ (q : ℤ) ∣ b - d := by
  constructor
  · intro he
    have hl := (value_dvd_iff_line hq a b).mp hv
    have hr := (value_dvd_iff_line hq c d).mp (by
      simpa using dvd_sub hv ((dvd_pow_self _ (by norm_num : 2 ≠ 0)).trans he))
    have hpow : (q : ℤ) ∣ b ^ q - d ^ q := by
      apply wieferich_cancel hq hq5 hnw
      convert dvd_sub (dvd_sub (value_next_digit hq hq5 hl) (value_next_digit hq hq5 hr)) he
        using 1
      ring
    have hb : (q : ℤ) ∣ b - d := by
      convert dvd_sub hpow (dvd_sub (prime_pow_reduction hq b) (prime_pow_reduction hq d))
        using 1
      ring
    refine ⟨?_, hb⟩
    convert dvd_sub (dvd_sub hl hr) (dvd_mul_of_dvd_right hb 3) using 1
    ring
  · rintro ⟨ha, hb⟩
    convert dvd_add (pow_shift_sq ha) (dvd_mul_of_dvd_right (pow_shift_sq hb) 3) using 1
    ring

/-- Each extraction of a common prime factor removes q powers from the value.
The last two powers detect the final common factor by the initial hypothesis. -/
theorem value_power_descent {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q)
    (h : ∀ a b : ℤ, (q : ℤ) ^ 2 ∣ a ^ q + 3 * b ^ q → (q : ℤ) ∣ a ∧ (q : ℤ) ∣ b)
    (k : ℕ) (a b : ℤ) :
    (q : ℤ) ^ (q * k + 2) ∣ a ^ q + 3 * b ^ q ↔
      (q : ℤ) ^ (k + 1) ∣ a ∧ (q : ℤ) ^ (k + 1) ∣ b := by
  constructor
  · induction k generalizing a b with
    | zero => simpa using h a b
    | succ k ih =>
      intro hd
      obtain ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩ :=
        h a b ((pow_dvd_pow _ (by omega : 2 ≤ q * (k + 1) + 2)).trans hd)
      have hq₀ : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne_zero
      rw [show q * (k + 1) + 2 = q + (q * k + 2) by rw [Nat.mul_succ]; omega,
        pow_add, mul_pow, mul_pow, mul_left_comm (3 : ℤ), ← mul_add,
        mul_dvd_mul_iff_left (pow_ne_zero _ hq₀)] at hd
      obtain ⟨hx, hy⟩ := ih x y hd
      rw [pow_succ']
      exact ⟨mul_dvd_mul_left _ hx, mul_dvd_mul_left _ hy⟩
  rintro ⟨ha, hb⟩
  have hle : q * k + 2 ≤ (k + 1) * q := by
    rw [Nat.add_mul, one_mul, Nat.mul_comm k q]
    omega
  refine (pow_dvd_pow _ hle).trans ?_
  rw [pow_mul]
  exact dvd_add (pow_dvd_pow_of_dvd ha q) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hb q) _)

/-- Thresholds on the value detect every common power of a nonexceptional exponent. -/
theorem value_power_iff {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q)
    (hnw : ¬ (q : ℤ) ^ 2 ∣ (3 : ℤ) ^ (q - 1) - 1) (k : ℕ) (a b : ℤ) :
    (q : ℤ) ^ (q * k + 2) ∣ a ^ q + 3 * b ^ q ↔
      (q : ℤ) ^ (k + 1) ∣ a ∧ (q : ℤ) ^ (k + 1) ∣ b := by
  apply value_power_descent hq hq5 _ k a b
  intro x y hd
  obtain ⟨hl, ho⟩ := (value_square_iff hq hq5 x y).mp hd
  have hy := ho.resolve_right hnw
  exact ⟨by simpa using dvd_sub hl (dvd_mul_of_dvd_right hy 3), hy⟩

/-- Two representations of the same integer have the same q-part of their content. -/
theorem collision_common_powers {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q)
    (hnw : ¬ (q : ℤ) ^ 2 ∣ (3 : ℤ) ^ (q - 1) - 1) {a b c d : ℤ}
    (he : a ^ q + 3 * b ^ q = c ^ q + 3 * d ^ q) (k : ℕ) :
    ((q : ℤ) ^ k ∣ a ∧ (q : ℤ) ^ k ∣ b) ↔ ((q : ℤ) ^ k ∣ c ∧ (q : ℤ) ^ k ∣ d) := by
  cases k with
  | zero => simp
  | succ k => rw [← value_power_iff hq hq5 hnw, ← value_power_iff hq hq5 hnw, he]

/-- No finite valuation of a nonzero value is congruent to 2 through q − 1 modulo q. -/
theorem value_power_jump {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q)
    (hnw : ¬ (q : ℤ) ^ 2 ∣ (3 : ℤ) ^ (q - 1) - 1) {k : ℕ} {a b : ℤ}
    (hd : (q : ℤ) ^ (q * k + 2) ∣ a ^ q + 3 * b ^ q) :
    (q : ℤ) ^ (q * (k + 1)) ∣ a ^ q + 3 * b ^ q := by
  obtain ⟨ha, hb⟩ := (value_power_iff hq hq5 hnw k a b).mp hd
  rw [Nat.mul_comm q, pow_mul]
  exact dvd_add (pow_dvd_pow_of_dvd ha q) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hb q) _)

/-- The exception at eleven is genuine even for a coprime input pair. -/
theorem eleven_zero_lift :
    (11 : ℤ) ^ 2 ∣ 3 ^ 10 - 1 ∧
    (11 : ℤ) ^ 2 ∣ (-3) ^ 11 + 3 * 1 ^ 11 ∧ ¬ (11 : ℤ) ∣ 1 := by
  norm_num

end ArithmeticJets.FueterPolya
