module

public import ArithmeticJets.FueterDyadic

/-!
# Prime factors of the common value of a collision

A prime of the common value outside the determinant gives both a nontrivial
root of unity and a power residue condition on three. For separately primitive
input pairs, lifting at the remaining primes controls their full multiplicities.
-/

@[expose] public section

set_option autoImplicit false

namespace ArithmeticJets.FueterPolya

/-- The two expressions for the common value give a factorization of the cross difference. -/
theorem value_cross_eq {n : ℕ} {a b c d : ℤ}
    (he : a ^ n + 3 * b ^ n = c ^ n + 3 * d ^ n) :
    (a * d) ^ n - (b * c) ^ n = (a ^ n + 3 * b ^ n) * (d ^ n - b ^ n) := by
  rw [mul_pow, mul_pow]
  linear_combination b ^ n * he

/-- The common value divides the power difference of the two cross products. -/
theorem value_cross_dvd {n : ℕ} {a b c d : ℤ}
    (he : a ^ n + 3 * b ^ n = c ^ n + 3 * d ^ n) :
    a ^ n + 3 * b ^ n ∣ (a * d) ^ n - (b * c) ^ n := by
  exact ⟨d ^ n - b ^ n, value_cross_eq he⟩

/-- Distinct residues with the same positive power are both units. -/
theorem escape_units {p n : ℕ} (hp : p.Prime) (hn : 0 < n) {x y : ℤ}
    (he : (p : ℤ) ∣ x ^ n - y ^ n) (hne : ¬ (p : ℤ) ∣ x - y) :
    ¬ (p : ℤ) ∣ x ∧ ¬ (p : ℤ) ∣ y := by
  have hp' := Nat.prime_iff_prime_int.mp hp
  constructor
  · intro hx
    have hy := (dvd_sub_right (dvd_pow hx hn.ne')).mp he
    exact hne (dvd_sub hx (hp'.dvd_of_dvd_pow hy))
  · intro hy
    have hx := (dvd_sub_left (dvd_pow hy hn.ne')).mp he
    exact hne (dvd_sub (hp'.dvd_of_dvd_pow hx) hy)

/-- A prime above 13 divides none of the first three even power differences. -/
theorem escape_small_indices {p t : ℕ} (hp : p.Prime) (hp13 : 13 < p)
    (ht : t = 2 ∨ t = 4 ∨ t = 6) (hd : (p : ℤ) ∣ (3 : ℤ) ^ t - 1) : False := by
  have h2 : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have h5 : ¬ p ∣ 5 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have h7 : ¬ p ∣ 7 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have h13 : ¬ p ∣ 13 := Nat.not_dvd_of_pos_of_lt (by omega) hp13
  rcases ht with rfl | rfl | rfl
  · have hh : p ∣ 2 ^ 3 := by norm_num at hd ⊢; exact_mod_cast hd
    exact h2 (hp.dvd_of_dvd_pow hh)
  · have hh : p ∣ 2 ^ 4 * 5 := by norm_num at hd ⊢; exact_mod_cast hd
    exact (hp.dvd_mul.mp hh).elim (fun h ↦ h2 (hp.dvd_of_dvd_pow h)) h5
  · have hh : p ∣ 2 ^ 3 * (7 * 13) := by norm_num at hd ⊢; exact_mod_cast hd
    exact (hp.dvd_mul.mp hh).elim (fun h ↦ h2 (hp.dvd_of_dvd_pow h)) (hp.not_dvd_mul h7 h13)

/-- Away from three, a prime dividing the value divides neither primitive coordinate. -/
theorem value_pair_units {p q : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hq : 0 < q)
    {a b : ℤ} (hab : a.natAbs.Coprime b.natAbs) (hf : (p : ℤ) ∣ a ^ q + 3 * b ^ q) :
    ¬ (p : ℤ) ∣ a ∧ ¬ (p : ℤ) ∣ b := by
  have hpi := Nat.prime_iff_prime_int.mp hp
  have h3 : ¬ (p : ℤ) ∣ 3 := fun h ↦
    hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (by exact_mod_cast h))
  have hb : ¬ (p : ℤ) ∣ b := by
    intro hd
    have ha := hpi.dvd_of_dvd_pow
      ((dvd_add_left (dvd_mul_of_dvd_right (dvd_pow hd hq.ne') 3)).mp hf)
    exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt (Int.natCast_dvd.mp ha)
      (Int.natCast_dvd.mp hd) hab
  refine ⟨fun ha ↦ hb ?_, hb⟩
  have hd := (dvd_add_right (dvd_pow ha hq.ne')).mp hf
  exact hpi.dvd_of_dvd_pow ((hpi.dvd_or_dvd hd).resolve_left h3)

/-- If three divides the value, its multiplicity is exactly one for every exponent at least two. -/
theorem value_three_once {q : ℕ} (hq : 2 ≤ q) {a b : ℤ}
    (hab : a.natAbs.Coprime b.natAbs) (hf : (3 : ℤ) ∣ a ^ q + 3 * b ^ q) :
    emultiplicity (3 : ℤ) (a ^ q + 3 * b ^ q) = 1 := by
  have ha := Int.prime_three.dvd_of_dvd_pow ((dvd_add_left (dvd_mul_right 3 (b ^ q))).mp hf)
  have ha2 : (3 : ℤ) ^ 2 ∣ a ^ q := (pow_dvd_pow_of_dvd ha 2).trans (pow_dvd_pow a hq)
  rw [← Nat.cast_one, emultiplicity_eq_coe]
  refine ⟨by simpa only [pow_one] using hf, fun h ↦ ?_⟩
  have hd : (3 : ℤ) ^ 2 ∣ 3 * b ^ q := (dvd_add_right ha2).mp h
  rw [sq, mul_dvd_mul_iff_left (by norm_num : (3 : ℤ) ≠ 0)] at hd
  have hb := Int.prime_three.dvd_of_dvd_pow hd
  exact Nat.not_coprime_of_dvd_of_dvd Nat.prime_three.one_lt
    (Int.natCast_dvd.mp ha) (Int.natCast_dvd.mp hb) hab

theorem value_determinant_lift {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ho : Odd q)
    {F x y : ℤ} (hf : F ∣ x ^ q - y ^ q) (hd : (p : ℤ) ∣ x - y)
    (hx : ¬ (p : ℤ) ∣ x) :
    emultiplicity (p : ℤ) F ≤ emultiplicity (p : ℤ) ((q : ℤ) * (x - y)) := by
  refine (emultiplicity_le_emultiplicity_of_dvd_right hf).trans ?_
  have hpZ := Nat.prime_iff_prime_int.mp hp
  by_cases hpq : p = q
  · subst p
    rw [Int.emultiplicity_pow_sub_pow hq ho hd hx, emultiplicity_mul hpZ,
      Int.natCast_emultiplicity, add_comm]
  have hnd : ¬ (p : ℤ) ∣ (q : ℤ) := by
    rw [Int.natCast_dvd_natCast, Nat.prime_dvd_prime_iff_eq hp hq]
    exact hpq
  rw [emultiplicity_pow_sub_pow_of_prime hpZ hd hx hnd]
  exact emultiplicity_le_emultiplicity_of_dvd_right (dvd_mul_left _ _)

theorem value_dvd_of_local {F D : ℤ} (hf : F ≠ 0)
    (h : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ F →
      emultiplicity (p : ℤ) F ≤ emultiplicity (p : ℤ) D) : F ∣ D := by
  by_cases hd : D = 0
  · rw [hd]
    exact dvd_zero _
  have hd' := Int.natAbs_ne_zero.mpr hd
  rw [← Int.natAbs_dvd_natAbs,
    ← Nat.factorization_prime_le_iff_dvd (Int.natAbs_ne_zero.mpr hf) hd']
  intro p hp
  by_cases hpF : p ∣ F.natAbs
  · rw [← hp.pow_dvd_iff_le_factorization hd', ← Int.natCast_dvd, Nat.cast_pow]
    apply (emultiplicity_le_emultiplicity_iff.mp (h p hp (Int.natCast_dvd.mpr hpF)))
    rw [← Nat.cast_pow, Int.natCast_dvd]
    exact Nat.ordProj_dvd _ _
  rw [Nat.factorization_eq_zero_of_not_dvd hpF]
  exact Nat.zero_le _

/-- At a prime dividing the power difference but not the input difference,
the residue ratio has order exactly q. -/
theorem order_of_escape_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {x y : ℤ}
    (he : (p : ℤ) ∣ x ^ q - y ^ q) (hne : ¬ (p : ℤ) ∣ x - y) : q ∣ p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.intCast_eq_intCast_iff_dvd_sub, Int.cast_pow, Int.cast_pow] at he
  rw [← ZMod.intCast_eq_intCast_iff_dvd_sub] at hne
  have hx : (x : ZMod p) ≠ 0 := by
    intro hx
    rw [hx, zero_pow hq.ne_zero] at he
    exact hne ((eq_zero_of_pow_eq_zero he).trans hx.symm)
  have heq : ((y : ZMod p) / x) ^ q = 1 := by
    rw [div_pow, he, div_self (pow_ne_zero _ hx)]
  have hn : (y : ZMod p) / x ≠ 0 := by
    intro hz
    rw [hz, zero_pow hq.ne_zero] at heq
    exact zero_ne_one heq
  have hord := (Nat.dvd_prime hq).mp (orderOf_dvd_of_pow_eq_one heq)
  rcases hord with h₁ | hq'
  · exact (hne ((div_eq_one_iff_eq hx).mp (orderOf_eq_one_iff.mp h₁))).elim
  · exact hq' ▸ ZMod.orderOf_dvd_card_sub_one hn

/-- A nonzero ratio with q-th power three forces three into the subgroup of order
dividing (p − 1) / q. -/
theorem escape_three_pow {p q : ℕ} (hp : p.Prime) (ho : Odd q) (hd : q ∣ p - 1)
    {a b : ℤ} (hf : (p : ℤ) ∣ a ^ q + 3 * b ^ q) (ha : ¬ (p : ℤ) ∣ a)
    (hb : ¬ (p : ℤ) ∣ b) : (p : ℤ) ∣ (3 : ℤ) ^ ((p - 1) / q) - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hf ha hb ⊢
  push_cast at hf ⊢
  have he : (-(a : ZMod p) / b) ^ q = 3 := by
    rw [div_pow, ho.neg_pow, div_eq_iff (pow_ne_zero _ hb)]
    linear_combination -hf
  rw [← he, ← pow_mul, Nat.mul_div_cancel' hd,
    ZMod.pow_card_sub_one_eq_one (div_ne_zero (neg_ne_zero.mpr ha) hb), sub_self]

/-- The order constraint excludes indices two, four and six. At index eight
the local test is sharp, since 41 divides 3^8 − 1. -/
theorem value_prime_bound {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq5 : 5 ≤ q)
    (hd : q ∣ p - 1) (ht : (p : ℤ) ∣ (3 : ℤ) ^ ((p - 1) / q) - 1) :
    8 * q + 1 ≤ p := by
  let t := (p - 1) / q
  have he : q * t = p - 1 := Nat.mul_div_cancel' hd
  have hp2 := hp.two_le
  have hqle := Nat.le_of_dvd (by omega : 0 < p - 1) hd
  have ht0 : 0 < t := Nat.div_pos hqle hq.pos
  have ht2 : Even t := by
    have hh : Even (q * t) := by
      rw [he]
      obtain ⟨i, hi⟩ := hp.odd_of_ne_two (by omega)
      exact ⟨i, by omega⟩
    have hn : ¬ Even q := Nat.not_even_iff_odd.mpr (hq.odd_of_ne_two (by omega))
    exact (Nat.even_mul.mp hh).resolve_left hn
  have h8 : 8 ≤ t := by
    by_contra! h
    obtain ⟨i, hi⟩ := ht2
    have hc : t = 2 ∨ t = 4 ∨ t = 6 := by omega
    by_cases h2 : t = 2
    · change (p : ℤ) ∣ 3 ^ t - 1 at ht
      rw [h2] at he ht
      norm_num at ht
      have hh : p ∣ 8 := by exact_mod_cast ht
      have := Nat.le_of_dvd (by norm_num : 0 < 8) hh
      omega
    have hp13 : 13 < p := by
      have := Nat.mul_le_mul_left q (show 4 ≤ t by omega)
      omega
    exact escape_small_indices hp hp13 hc ht
  have := Nat.mul_le_mul_left q h8
  omega

/-- No primitivity or height condition is needed for primes outside the determinant. -/
theorem value_prime_outside {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq5 : 5 ≤ q)
    {a b c d : ℤ} (he : a ^ q + 3 * b ^ q = c ^ q + 3 * d ^ q)
    (hf : (p : ℤ) ∣ a ^ q + 3 * b ^ q) (hne : ¬ (p : ℤ) ∣ a * d - b * c) :
    q ∣ p - 1 ∧ (p : ℤ) ∣ (3 : ℤ) ^ ((p - 1) / q) - 1 ∧ 8 * q + 1 ≤ p := by
  have hh := hf.trans (value_cross_dvd he)
  have hd := order_of_escape_prime hp hq hh hne
  obtain ⟨had, hbc⟩ := escape_units hp hq.pos hh hne
  have ha : ¬ (p : ℤ) ∣ a := fun h ↦ had (dvd_mul_of_dvd_left h _)
  have hb : ¬ (p : ℤ) ∣ b := fun h ↦ hbc (dvd_mul_of_dvd_left h _)
  have ht := escape_three_pow hp (hq.odd_of_ne_two (by omega)) hd hf ha hb
  exact ⟨hd, ht, value_prime_bound hp hq hq5 hd ht⟩

/-- If every prime of the common value divides the determinant, lifting accounts
for every multiplicity, at the cost of just one factor of the exponent. -/
theorem value_dvd_exponent_det {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q)
    {a b c d : ℤ} (he : a ^ q + 3 * b ^ q = c ^ q + 3 * d ^ q)
    (hab : a.natAbs.Coprime b.natAbs) (hcd : c.natAbs.Coprime d.natAbs)
    (hs : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ a ^ q + 3 * b ^ q → (p : ℤ) ∣ a * d - b * c) :
    a ^ q + 3 * b ^ q ∣ (q : ℤ) * (a * d - b * c) := by
  have h0 : a ^ q + 3 * b ^ q ≠ 0 := by
    intro hz
    have hh := value_three_once (q := q) (by omega) hab (by rw [hz]; exact dvd_zero _)
    rw [hz, emultiplicity_zero_right] at hh
    simp at hh
  apply value_dvd_of_local h0
  intro p hp hf
  have hd := hs p hp hf
  by_cases hp3 : p = 3
  · subst p
    norm_num only [Nat.cast_ofNat] at hf hd ⊢
    rw [value_three_once (by omega) hab hf]
    have hh : (3 : ℤ) ^ 1 ∣ (q : ℤ) * (a * d - b * c) := by
      rw [pow_one]
      exact dvd_mul_of_dvd_right hd _
    simpa using pow_dvd_iff_le_emultiplicity.mp hh
  have ha := (value_pair_units hp hp3 hq.pos hab hf).1
  have hd' := (value_pair_units hp hp3 hq.pos hcd (he ▸ hf)).2
  exact value_determinant_lift hp hq (hq.odd_of_ne_two (by omega)) (value_cross_dvd he) hd
    ((Nat.prime_iff_prime_int.mp hp).not_dvd_mul ha hd')

/-- A nonzero common value determines at most one pair on a given rational ray. -/
theorem value_det_ne {n : ℕ} (ho : Odd n) {a b c d : ℤ}
    (he : a ^ n + 3 * b ^ n = c ^ n + 3 * d ^ n) (hne : (a, b) ≠ (c, d))
    (hf : a ^ n + 3 * b ^ n ≠ 0) : a * d - b * c ≠ 0 := by
  intro hd
  have hh := value_cross_eq he
  rw [sub_eq_zero.mp hd, sub_self] at hh
  have hdb := ho.pow_inj.mp (sub_eq_zero.mp ((mul_eq_zero.mp hh.symm).resolve_left hf))
  rw [hdb] at he
  exact hne (Prod.ext (ho.pow_inj.mp (add_right_cancel he)) hdb.symm)

/-- A large common value on separately primitive pairs has a prime outside the
determinant. The lower bound on that prime is independent of the height. -/
theorem large_value_prime {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q)
    {a b c d : ℤ} (he : a ^ q + 3 * b ^ q = c ^ q + 3 * d ^ q)
    (hne : (a, b) ≠ (c, d)) (hab : a.natAbs.Coprime b.natAbs) (hcd : c.natAbs.Coprime d.natAbs)
    (hl : (q : ℤ) * |a * d - b * c| < |a ^ q + 3 * b ^ q|) :
    ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ a ^ q + 3 * b ^ q ∧ ¬ (p : ℤ) ∣ a * d - b * c ∧
      q ∣ p - 1 ∧ (p : ℤ) ∣ (3 : ℤ) ^ ((p - 1) / q) - 1 ∧ 8 * q + 1 ≤ p := by
  by_contra hn
  have hd := value_dvd_exponent_det hq hq5 he hab hcd (fun p hp hf ↦ by
    by_contra h
    exact hn ⟨p, hp, hf, h, value_prime_outside hp hq hq5 he hf h⟩)
  have hf := abs_pos.mp (lt_of_le_of_lt (by positivity) hl)
  have hdet := value_det_ne (hq.odd_of_ne_two (by omega)) he hne hf
  have hle := Int.le_of_dvd (show 0 < |(q : ℤ) * (a * d - b * c)| from
    abs_pos.mpr (mul_ne_zero (by positivity) hdet)) ((abs_dvd_abs _ _).mpr hd)
  rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg q)] at hle
  exact hl.not_ge hle

end ArithmeticJets.FueterPolya
