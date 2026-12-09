module

public import ArithmeticJets.FueterCollisions
public import Mathlib.NumberTheory.Multiplicity
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Nat.Factorization.Basic

/-!
# Proportional small gaps for prime exponents

Every prime below 2q + 1 gives injective q-th powers on its residue field.
For primitive collisions with small normalized gaps this determines all their
prime multiplicities, even at q. The gaps need not bound the coordinates.
-/

@[expose] public section

namespace ArithmeticJets.FueterPolya

/-- The order of a small prime field's unit group is coprime to the exponent. -/
theorem small_prime_coprime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq5 : 5 ≤ q)
    (hpl : p < 2 * q + 1) : q.Coprime (p - 1) := by
  apply hq.coprime_iff_not_dvd.mpr
  rintro ⟨k, hk⟩
  have hk2 : k < 2 := by
    by_contra! h
    have := Nat.mul_le_mul_left q h
    omega
  have hp2 := hp.two_le
  have hk1 : k = 1 := by
    by_contra h
    have : k = 0 := by omega
    rw [this, mul_zero] at hk
    omega
  rw [hk1, mul_one] at hk
  have ha := hp.eq_two_or_odd
  have hb := hq.eq_two_or_odd
  omega

/-- Powering by q is injective whenever the unit group has order coprime to q. -/
theorem coprime_prime_gap {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hc : q.Coprime (p - 1)) (x y : ℤ) :
    (p : ℤ) ∣ x ^ q - y ^ q ↔ (p : ℤ) ∣ x - y := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.intCast_eq_intCast_iff_dvd_sub, ← ZMod.intCast_eq_intCast_iff_dvd_sub,
    Int.cast_pow, Int.cast_pow]
  refine ⟨fun h ↦ ?_, fun h ↦ congrArg (· ^ q) h⟩
  by_cases hx : (x : ZMod p) = 0
  · rw [hx, zero_pow hq.ne_zero] at h
    exact (eq_zero_of_pow_eq_zero h).trans hx.symm
  have hd : ((y : ZMod p) / x) ^ q = 1 := by
    rw [div_pow, h, div_self (pow_ne_zero _ hx)]
  have he := orderOf_dvd_of_pow_eq_one hd
  have hn : (y : ZMod p) / x ≠ 0 := by
    intro hz
    rw [hz, zero_pow hq.ne_zero] at hd
    exact zero_ne_one hd
  exact (div_eq_one_iff_eq hx).mp (orderOf_eq_one_iff.mp
    (Nat.eq_one_of_dvd_coprimes hc he (ZMod.orderOf_dvd_card_sub_one hn)))

/-- Below 2q + 1, every prime field has injective q-th powers. -/
theorem small_prime_gap {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq5 : 5 ≤ q)
    (hpl : p < 2 * q + 1) (x y : ℤ) :
    (p : ℤ) ∣ x ^ q - y ^ q ↔ (p : ℤ) ∣ x - y := by
  exact coprime_prime_gap hp hq (small_prime_coprime hp hq hq5 hpl) x y

/-- Primes below a strict common upper bound determine two positive integers. -/
theorem gap_eq_of_small_factors {x y B : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hxB : x < B) (hyB : y < B)
    (h : ∀ p : ℕ, p.Prime → p < B → x.factorization p = y.factorization p) : x = y := by
  refine Nat.eq_of_factorization_eq hx.ne' hy.ne' fun p ↦ ?_
  by_cases hp : p.Prime
  · rcases lt_or_ge p B with hlt | hge
    · exact h p hp hlt
    rw [Nat.factorization_eq_zero_of_lt (hxB.trans_le hge),
      Nat.factorization_eq_zero_of_lt (hyB.trans_le hge)]
  rw [Nat.factorization_eq_zero_of_not_prime x hp, Nat.factorization_eq_zero_of_not_prime y hp]

/-- From exponent five on, even the smallest prime power exceeds six times the exponent. -/
theorem small_power_bound {p q : ℕ} (hp : p.Prime) (hq : 5 ≤ q) :
    3 * (2 * q) < p ^ q := by
  refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_left hp.two_le q)
  induction q, hq using Nat.le_induction with
  | base => norm_num
  | succ q hq ih =>
    rw [pow_succ]
    omega

/-- Away from the exponent, the coprime-order condition gives exact lifting at unit pairs. -/
theorem coprime_gap_lift {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hc : q.Coprime (p - 1)) (hpq : p ≠ q) {x y : ℤ}
    (hu : ¬ ((p : ℤ) ∣ x ∧ (p : ℤ) ∣ y)) :
    emultiplicity (p : ℤ) (x ^ q - y ^ q) = emultiplicity (p : ℤ) (x - y) := by
  by_cases hd : (p : ℤ) ∣ x - y
  · have hx : ¬ (p : ℤ) ∣ x := fun h ↦ hu ⟨h, (dvd_sub_right h).mp hd⟩
    exact emultiplicity_pow_sub_pow_of_prime (Nat.prime_iff_prime_int.mp hp) hd hx
      (fun h ↦ hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp (Int.natCast_dvd_natCast.mp h)))
  rw [emultiplicity_eq_zero.mpr hd,
    emultiplicity_eq_zero.mpr (mt (coprime_prime_gap hp hq hc x y).mp hd)]

/-- Away from the exponent, small prime factors lift without a loss at unit pairs. -/
theorem small_gap_lift {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq5 : 5 ≤ q)
    (hpl : p < 2 * q + 1) (hpq : p ≠ q) {x y : ℤ}
    (hu : ¬ ((p : ℤ) ∣ x ∧ (p : ℤ) ∣ y)) :
    emultiplicity (p : ℤ) (x ^ q - y ^ q) = emultiplicity (p : ℤ) (x - y) := by
  exact coprime_gap_lift hp hq (small_prime_coprime hp hq hq5 hpl) hpq hu

/-- A common prime in the other pair would make this weighted gap too large. -/
theorem small_gap_unit {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq5 : 5 ≤ q)
    (hpl : p < 2 * q + 1) (hpq : p ≠ q) {x y u v s t : ℤ}
    (he : s * (x ^ q - y ^ q) = t * (u ^ q - v ^ q))
    (hne : s * (x - y) ≠ 0) (hs : |s * (x - y)| ≤ 3 * (2 * (q : ℤ)))
    (hu : ¬ ((p : ℤ) ∣ x ∧ (p : ℤ) ∣ y)) :
    ¬ ((p : ℤ) ∣ u ∧ (p : ℤ) ∣ v) := by
  rintro ⟨ha, hb⟩
  have hd : (p : ℤ) ^ q ∣ s * (x ^ q - y ^ q) := by
    rw [he]
    exact dvd_mul_of_dvd_right (dvd_sub (pow_dvd_pow_of_dvd ha q) (pow_dvd_pow_of_dvd hb q)) t
  have hpi := Nat.prime_iff_prime_int.mp hp
  rw [pow_dvd_iff_le_emultiplicity, emultiplicity_mul hpi, small_gap_lift hp hq hq5 hpl hpq hu,
    ← emultiplicity_mul hpi, ← pow_dvd_iff_le_emultiplicity] at hd
  have hl := (Int.le_abs_of_dvd hne hd).trans hs
  exact (small_power_bound hp hq5).not_ge (by exact_mod_cast hl)

/-- A positive integer below the square of a prime has at most one copy of it. -/
theorem gap_at_exponent {q : ℕ} (hq5 : 5 ≤ q) {x : ℤ} (hx : x ≠ 0)
    (hs : x.natAbs < 2 * q + 1) (hd : (q : ℤ) ∣ x) :
    emultiplicity (q : ℤ) x = 1 := by
  rw [← Nat.cast_one, emultiplicity_eq_coe]
  refine ⟨by simpa, fun h ↦ ?_⟩
  have hh : q ^ 2 ∣ x.natAbs := Int.natCast_dvd.mp (by simpa using h)
  have := Nat.le_of_dvd (Int.natAbs_pos.mpr hx) hh
  nlinarith

/-- At every small prime the two normalized linear gaps have the same valuation. -/
theorem normalized_gap_valuation {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq5 : 5 ≤ q)
    (hpl : p < 2 * q + 1) {a b c d x : ℤ}
    (he : a ^ q - c ^ q = 3 * (d ^ q - b ^ q)) (hx : a - c = 3 * x)
    (hprim : ¬ ((p : ℤ) ∣ a ∧ (p : ℤ) ∣ b ∧ (p : ℤ) ∣ c ∧ (p : ℤ) ∣ d))
    (hx0 : x ≠ 0) (hy0 : d - b ≠ 0)
    (hxs : x.natAbs < 2 * q + 1) (hys : (d - b).natAbs < 2 * q + 1) :
    emultiplicity (p : ℤ) x = emultiplicity (p : ℤ) (d - b) := by
  have hpi := Nat.prime_iff_prime_int.mp hp
  by_cases hpq : p = q
  · subst p
    have h3 : ¬ (q : ℤ) ∣ 3 := fun h ↦ by
      have := Int.le_abs_of_dvd (by norm_num : (3 : ℤ) ≠ 0) h
      norm_num at this
      omega
    have hiff := small_prime_gap hq hq hq5 hpl a c
    rw [he, hx, hpi.dvd_mul, hpi.dvd_mul, or_iff_right h3, or_iff_right h3,
      small_prime_gap hq hq hq5 hpl d b] at hiff
    by_cases hd : (q : ℤ) ∣ x
    · rw [gap_at_exponent hq5 hx0 hxs hd, gap_at_exponent hq5 hy0 hys (hiff.mpr hd)]
    rw [emultiplicity_eq_zero.mpr hd, emultiplicity_eq_zero.mpr (mt hiff.mp hd)]
  have he' : 1 * (a ^ q - c ^ q) = 3 * (d ^ q - b ^ q) := by simpa
  have hs : |1 * (a - c)| ≤ 3 * (2 * (q : ℤ)) := by
    rw [one_mul, hx, abs_eq_max_neg]
    omega
  have ht : |3 * (d - b)| ≤ 3 * (2 * (q : ℤ)) := by
    rw [abs_eq_max_neg]
    omega
  have hl : ¬ ((p : ℤ) ∣ a ∧ (p : ℤ) ∣ c) := by
    intro hac
    have hu : ¬ ((p : ℤ) ∣ d ∧ (p : ℤ) ∣ b) :=
      fun h ↦ hprim ⟨hac.1, h.2, hac.2, h.1⟩
    exact small_gap_unit hp hq hq5 hpl hpq he'.symm (by omega) ht hu hac
  have hr := small_gap_unit hp hq hq5 hpl hpq he' (by omega) hs hl
  have hv := small_gap_lift hp hq hq5 hpl hpq hl
  rw [he, hx, emultiplicity_mul hpi, emultiplicity_mul hpi,
    small_gap_lift hp hq hq5 hpl hpq hr] at hv
  have hf : FiniteMultiplicity p (3 : ℕ) :=
    Nat.finiteMultiplicity_iff.mpr ⟨hp.ne_one, by norm_num⟩
  have hf' : emultiplicity (p : ℤ) 3 ≠ ⊤ := by
    rw [← Int.emultiplicity_natAbs]
    exact finiteMultiplicity_iff_emultiplicity_ne_top.mp hf
  exact le_antisymm ((ENat.add_le_add_iff_left hf').mp hv.ge)
    ((ENat.add_le_add_iff_left hf').mp hv.le)

/-- Normalizing the first gap by three leaves only primes below the cutoff. -/
theorem primitive_small_gaps {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) {a b c d : ℤ}
    (he : a ^ q - c ^ q = 3 * (d ^ q - b ^ q))
    (hprim : ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ∣ a ∧ (p : ℤ) ∣ b ∧ (p : ℤ) ∣ c ∧ (p : ℤ) ∣ d))
    (ha : (a - c).natAbs < 3 * (2 * q + 1)) (hd : (d - b).natAbs < 2 * q + 1) :
    a - c = 3 * (d - b) := by
  have ho : Odd q := hq.odd_of_ne_two (by omega)
  by_cases hac : a = c
  · have hh : d ^ q = b ^ q := by rw [hac] at he; linarith
    rw [hac, ho.pow_inj.mp hh]
    ring
  have hdb : d ≠ b := by
    intro h
    exact hac (ho.pow_inj.mp (by rw [h] at he; linarith))
  have h3 := (small_prime_gap Nat.prime_three hq hq5 (by omega) a c).mp
    (by rw [he]; norm_num)
  obtain ⟨x, hx⟩ := h3
  norm_num at hx
  have hx0 : x ≠ 0 := by omega
  have hxs : x.natAbs < 2 * q + 1 := by omega
  have hh : x.natAbs = (d - b).natAbs := by
    apply gap_eq_of_small_factors (Int.natAbs_pos.mpr hx0)
      (Int.natAbs_pos.mpr (sub_ne_zero.mpr hdb)) hxs hd
    intro p hp hpl
    rw [← Nat.multiplicity_eq_factorization hp, ← Nat.multiplicity_eq_factorization hp,
      Int.multiplicity_natAbs, Int.multiplicity_natAbs]
    exact multiplicity_eq_of_emultiplicity_eq
      (normalized_gap_valuation hp hq hq5 hpl he hx (hprim p hp) hx0
        (sub_ne_zero.mpr hdb) hxs hd)
  rcases Int.natAbs_eq_natAbs_iff.mp hh with h | h
  · exact hx.trans (congrArg (3 * ·) h)
  rcases lt_or_gt_of_ne hac with hlt | hgt
  · have hlt' := ho.pow_lt_pow.mpr hlt
    have := ho.pow_lt_pow.mpr (by omega : b < d)
    omega
  · have hgt' := ho.pow_lt_pow.mpr hgt
    have := ho.pow_lt_pow.mpr (by omega : d < b)
    omega

/-- At prime exponents even nonprimitive collisions have proportional small gaps. -/
theorem proportional_small_gaps {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) {a b c d : ℤ}
    (he : a ^ q + 3 * b ^ q = c ^ q + 3 * d ^ q)
    (ha : (a - c).natAbs < 3 * (2 * q + 1)) (hd : (d - b).natAbs < 2 * q + 1) :
    a - c = 3 * (d - b) := by
  have ho : Odd q := hq.odd_of_ne_two (by omega)
  have he' : a ^ q - c ^ q = 3 * (d ^ q - b ^ q) := by linarith
  clear he
  induction h : (d - b).natAbs using Nat.strong_induction_on generalizing a b c d with
  | ind m ih =>
    by_cases hdb : d = b
    · have h' : a ^ q = c ^ q := by rw [hdb] at he'; linarith
      rw [ho.pow_inj.mp h', hdb]
      ring
    by_cases hp : ∀ p : ℕ, p.Prime →
        ¬ ((p : ℤ) ∣ a ∧ (p : ℤ) ∣ b ∧ (p : ℤ) ∣ c ∧ (p : ℤ) ∣ d)
    · exact primitive_small_gaps hq hq5 he' hp ha hd
    push Not at hp
    obtain ⟨p, hp, ⟨a, rfl⟩, ⟨b, rfl⟩, ⟨c, rfl⟩, ⟨d, rfl⟩⟩ := hp
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hred : a ^ q - c ^ q = 3 * (d ^ q - b ^ q) := by
      apply mul_left_cancel₀ (pow_ne_zero q hp0)
      simp only [mul_pow] at he'
      linear_combination he'
    rw [← mul_sub, Int.natAbs_mul, Int.natAbs_natCast] at ha hd h
    have hp2 := hp.two_le
    have hlt : (d - b).natAbs < m := by
      rw [← h]
      exact lt_mul_of_one_lt_left (Int.natAbs_pos.mpr (sub_ne_zero.mpr
        (fun hh ↦ hdb (by rw [hh])))) hp.one_lt
    have hs := ih (d - b).natAbs hlt (a := a) (b := b) (c := c) (d := d)
      (lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hp.pos) ha) (by omega) hred rfl
    rw [← mul_sub, ← mul_sub, hs]
    ring

/-- Off the linear relation, a collision must have a coordinate larger than q. -/
theorem nonproportional_size {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) {a b c d : ℤ}
    (he : a ^ q + 3 * b ^ q = c ^ q + 3 * d ^ q) (hl : a + 3 * b ≠ c + 3 * d) :
    (q : ℤ) < size a b c d := by
  by_contra! h
  simp only [size, abs_eq_max_neg] at h
  have := proportional_small_gaps hq hq5 he (by omega) (by omega)
  omega

end ArithmeticJets.FueterPolya
