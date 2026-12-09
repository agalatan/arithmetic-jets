module

public import ArithmeticJets.FueterCollisions
public import Mathlib.NumberTheory.Multiplicity
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Factorization.Induction
public import Mathlib.Data.Nat.ModEq

/-!
# Prime factors of reduced collision gaps

When each weighted gap is smaller than two to the power q, primes whose unit
groups have order coprime to q cancel out of the ratio of the two gaps.
-/

@[expose] public section

namespace ArithmeticJets.FueterPolya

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

/-- At the exponent itself the valuation increases by exactly one on a divisible gap. -/
theorem prime_exp_gap_emultiplicity {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) {x y : ℤ}
    (hgap : (q : ℤ) ∣ x - y) (hx : ¬ (q : ℤ) ∣ x) :
    emultiplicity (q : ℤ) (x ^ q - y ^ q) = emultiplicity (q : ℤ) (x - y) + 1 := by
  have ho : Odd q := hq.odd_of_ne_two (by omega)
  have hf : FiniteMultiplicity q q := Nat.finiteMultiplicity_iff.mpr ⟨hq.ne_one, hq.pos⟩
  rw [Int.emultiplicity_pow_sub_pow hq ho hgap hx, hf.emultiplicity_self]

/-- A q-th power divisor of a weighted difference descends with at most one loss. -/
theorem prime_exp_gap_lift {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) {s x y : ℤ}
    (hunit : ¬ ((q : ℤ) ∣ x ∧ (q : ℤ) ∣ y))
    (hd : (q : ℤ) ^ q ∣ s * (x ^ q - y ^ q)) :
    (q : ℤ) ^ (q - 1) ∣ s * (x - y) := by
  have hm : emultiplicity (q : ℤ) (x ^ q - y ^ q) ≤ emultiplicity (q : ℤ) (x - y) + 1 := by
    by_cases hgap : (q : ℤ) ∣ x - y
    · have hx : ¬ (q : ℤ) ∣ x := fun h => hunit ⟨h, (dvd_iff_dvd_of_dvd_sub hgap).mp h⟩
      exact (prime_exp_gap_emultiplicity hq hq5 hgap hx).le
    · let : Fact q.Prime := ⟨hq⟩
      have hpow : ¬ (q : ℤ) ∣ x ^ q - y ^ q := by
        simpa only [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow,
          ZMod.pow_card] using hgap
      rw [emultiplicity_eq_zero.mpr hpow]
      exact zero_le
  have hqZ := Nat.prime_iff_prime_int.mp hq
  rw [pow_dvd_iff_le_emultiplicity, emultiplicity_mul hqZ] at hd ⊢
  apply (ENat.add_le_add_iff_right ENat.one_ne_top).mp
  rw [← Nat.cast_succ, show (q - 1).succ = q by omega, add_assoc]
  exact hd.trans (add_le_add le_rfl hm)


/-- Below the exponential cutoff, a prime with coprime unit order cannot divide
both members of the other pair, including when that prime equals q. -/
theorem exponential_gap_unit {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq5 : 5 ≤ q)
    (hc : q.Coprime (p - 1)) {x y u v s t : ℤ}
    (he : s * (x ^ q - y ^ q) = t * (u ^ q - v ^ q))
    (hne : s * (x - y) ≠ 0) (hs : |s * (x - y)| < (2 : ℤ) ^ q)
    (hu : ¬ ((p : ℤ) ∣ x ∧ (p : ℤ) ∣ y)) :
    ¬ ((p : ℤ) ∣ u ∧ (p : ℤ) ∣ v) := by
  rintro ⟨ha, hb⟩
  have hd : (p : ℤ) ^ q ∣ s * (x ^ q - y ^ q) := by
    rw [he]
    exact dvd_mul_of_dvd_right (dvd_sub (pow_dvd_pow_of_dvd ha q) (pow_dvd_pow_of_dvd hb q)) t
  by_cases hpq : p = q
  · subst p
    have hl := (Int.le_abs_of_dvd hne (prime_exp_gap_lift hq hq5 hu hd)).trans_lt hs
    have hb' : (2 : ℕ) ^ q ≤ q ^ (q - 1) := by
      calc
        _ ≤ 2 ^ (2 * (q - 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 4 ^ (q - 1) := by rw [pow_mul]; norm_num
        _ ≤ _ := Nat.pow_le_pow_left (by omega) _
    exact hb'.not_gt (by exact_mod_cast hl)
  have hpi := Nat.prime_iff_prime_int.mp hp
  rw [pow_dvd_iff_le_emultiplicity, emultiplicity_mul hpi, coprime_gap_lift hp hq hc hpq hu,
    ← emultiplicity_mul hpi, ← pow_dvd_iff_le_emultiplicity] at hd
  have hl := (Int.le_abs_of_dvd hne hd).trans_lt hs
  exact (Nat.pow_le_pow_left hp.two_le q).not_gt (by exact_mod_cast hl)

/-- Below the exponential cutoff the normalized gaps have matching valuations
at every prime whose residue-field unit group has order coprime to q. -/
theorem exponential_gap_valuation {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq5 : 5 ≤ q)
    (hc : q.Coprime (p - 1)) {a b c d x : ℤ}
    (he : a ^ q - c ^ q = 3 * (d ^ q - b ^ q)) (hx : a - c = 3 * x)
    (hprim : ¬ ((p : ℤ) ∣ a ∧ (p : ℤ) ∣ b ∧ (p : ℤ) ∣ c ∧ (p : ℤ) ∣ d))
    (hx0 : x ≠ 0) (hy0 : d - b ≠ 0)
    (hxs : |3 * x| < (2 : ℤ) ^ q) (hys : |3 * (d - b)| < (2 : ℤ) ^ q) :
    emultiplicity (p : ℤ) x = emultiplicity (p : ℤ) (d - b) := by
  have he' : 1 * (a ^ q - c ^ q) = 3 * (d ^ q - b ^ q) := by simpa
  have hs : |1 * (a - c)| < (2 : ℤ) ^ q := by rwa [one_mul, hx]
  have hl : ¬ ((p : ℤ) ∣ a ∧ (p : ℤ) ∣ c) := by
    intro hac
    have hu : ¬ ((p : ℤ) ∣ d ∧ (p : ℤ) ∣ b) :=
      fun h ↦ hprim ⟨hac.1, h.2, hac.2, h.1⟩
    exact exponential_gap_unit hp hq hq5 hc he'.symm (by omega) hys hu hac
  have hr := exponential_gap_unit hp hq hq5 hc he' (by omega) hs hl
  have hpi := Nat.prime_iff_prime_int.mp hp
  have hf : emultiplicity (p : ℤ) 3 ≠ ⊤ := by
    apply finiteMultiplicity_iff_emultiplicity_ne_top.mp
    simp [Int.finiteMultiplicity_iff, hp.ne_one]
  have hcancel {u v : ENat} (h : emultiplicity (p : ℤ) 3 + u =
      emultiplicity (p : ℤ) 3 + v) : u = v :=
    le_antisymm ((ENat.add_le_add_iff_left hf).mp h.le) ((ENat.add_le_add_iff_left hf).mp h.ge)
  by_cases hpq : p = q
  · subst p
    have h3 : ¬ (q : ℤ) ∣ 3 := fun h ↦ by
      have := Int.le_abs_of_dvd (by norm_num : (3 : ℤ) ≠ 0) h
      norm_num at this
      omega
    have hiff := coprime_prime_gap hq hq hc a c
    rw [he, hx, hpi.dvd_mul, hpi.dvd_mul, or_iff_right h3, or_iff_right h3,
      coprime_prime_gap hq hq hc d b] at hiff
    by_cases hd : (q : ℤ) ∣ x
    · have ha : (q : ℤ) ∣ a - c := hx.symm ▸ dvd_mul_of_dvd_right hd 3
      have hb := hiff.mpr hd
      have hv := prime_exp_gap_emultiplicity hq hq5 ha
        (fun h ↦ hl ⟨h, (dvd_sub_right h).mp ha⟩)
      rw [he, hx, emultiplicity_mul hpi, emultiplicity_mul hpi,
        prime_exp_gap_emultiplicity hq hq5 hb (fun h ↦ hr ⟨h, (dvd_sub_right h).mp hb⟩),
        ← add_assoc] at hv
      apply hcancel
      exact le_antisymm ((ENat.add_le_add_iff_right ENat.one_ne_top).mp hv.ge)
        ((ENat.add_le_add_iff_right ENat.one_ne_top).mp hv.le)
    rw [emultiplicity_eq_zero.mpr hd, emultiplicity_eq_zero.mpr (mt hiff.mp hd)]
  have hv := coprime_gap_lift hp hq hc hpq hl
  rw [he, hx, emultiplicity_mul hpi, emultiplicity_mul hpi,
    coprime_gap_lift hp hq hc hpq hr] at hv
  exact hcancel hv.symm

/-- If every prime factor admits a nontrivial q-th root of unity in its residue field,
the entire number is one modulo twice the odd prime q. -/
theorem modEq_one_of_prime_factors {q x : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) (hx : x ≠ 0)
    (h : ∀ p : ℕ, p.Prime → p ∣ x → q ∣ p - 1) : x ≡ 1 [MOD 2 * q] := by
  induction x using Nat.recOnMul with
  | zero => exact (hx rfl).elim
  | one => rfl
  | prime p hp =>
    have hd := h p hp (dvd_refl _)
    have hqle := Nat.le_of_dvd (by have := hp.two_le; omega : 0 < p - 1) hd
    have hc := (hq.odd_of_ne_two (by omega)).coprime_two_left
    have hpodd := hp.eq_two_or_odd
    exact ((Nat.modEq_iff_dvd' hp.one_lt.le).mpr
      (hc.mul_dvd_of_dvd_of_dvd (by omega) hd)).symm
  | mul a b ha hb =>
    obtain ⟨ha₀, hb₀⟩ := mul_ne_zero_iff.mp hx
    have ha' := ha ha₀ fun p hp hd ↦ h p hp (dvd_mul_of_dvd_left hd _)
    have hb' := hb hb₀ fun p hp hd ↦ h p hp (dvd_mul_of_dvd_right hd _)
    simpa only [one_mul] using ha'.mul hb'

/-- Cancelling the gcd removes every prime with matching multiplicity.
Every remaining prime has unit group order divisible by q. -/
theorem reduced_gap_prime {q x y : ℕ}
    (hx : x ≠ 0) (hy : y ≠ 0)
    (h : ∀ p : ℕ, p.Prime → ¬ q ∣ p - 1 → x.factorization p = y.factorization p) :
    ∀ p : ℕ, p.Prime → p ∣ x / x.gcd y → q ∣ p - 1 := by
  have hd := Nat.gcd_dvd_left x y
  have hn := (Nat.div_pos (Nat.le_of_dvd hx.bot_lt hd) (Nat.gcd_pos_of_pos_left y hx.bot_lt)).ne'
  intro p hp hpx
  by_contra hq'
  have hpos := hp.factorization_pos_of_dvd hn hpx
  rw [Nat.factorization_div hd, Nat.factorization_gcd hx hy] at hpos
  simp [h p hp hq'] at hpos


/-- Only primes congruent to one modulo twice q can survive in either reduced gap. -/
theorem reduced_collision_gaps {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) {a b c d x : ℤ}
    (he : a ^ q - c ^ q = 3 * (d ^ q - b ^ q)) (hx : a - c = 3 * x)
    (hprim : ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ∣ a ∧ (p : ℤ) ∣ b ∧ (p : ℤ) ∣ c ∧ (p : ℤ) ∣ d))
    (hx0 : x ≠ 0) (hy0 : d - b ≠ 0)
    (hxs : |3 * x| < (2 : ℤ) ^ q) (hys : |3 * (d - b)| < (2 : ℤ) ^ q) :
    let g := Nat.gcd x.natAbs (d - b).natAbs
    let u := x.natAbs / g
    let v := (d - b).natAbs / g
    (∀ p : ℕ, p.Prime → p ∣ u ∨ p ∣ v → p ≡ 1 [MOD 2 * q]) ∧
      u ≡ 1 [MOD 2 * q] ∧ v ≡ 1 [MOD 2 * q] := by
  have hf : ∀ p : ℕ, p.Prime → ¬ q ∣ p - 1 →
      x.natAbs.factorization p = (d - b).natAbs.factorization p := by
    intro p hp h
    rw [← Nat.multiplicity_eq_factorization hp, ← Nat.multiplicity_eq_factorization hp,
      Int.multiplicity_natAbs, Int.multiplicity_natAbs]
    exact multiplicity_eq_of_emultiplicity_eq (exponential_gap_valuation hp hq hq5
      (hq.coprime_iff_not_dvd.mpr h) he hx (hprim p hp) hx0 hy0 hxs hys)
  have h₁ := Int.natAbs_pos.mpr hx0
  have h₂ := Int.natAbs_pos.mpr hy0
  have hu := reduced_gap_prime h₁.ne' h₂.ne' hf
  have hv := reduced_gap_prime (q := q) h₂.ne' h₁.ne' (fun p hp h ↦ (hf p hp h).symm)
  rw [Nat.gcd_comm (d - b).natAbs] at hv
  have hg := Nat.gcd_pos_of_pos_left (d - b).natAbs h₁
  refine ⟨?_, modEq_one_of_prime_factors hq hq5
    (Nat.div_pos (Nat.le_of_dvd h₁ (Nat.gcd_dvd_left _ _)) hg).ne' hu,
    modEq_one_of_prime_factors hq hq5
      (Nat.div_pos (Nat.le_of_dvd h₂ (Nat.gcd_dvd_right _ _)) hg).ne' hv⟩
  intro p hp h
  have hd := h.elim (hu p hp) (hv p hp)
  exact modEq_one_of_prime_factors hq hq5 hp.ne_zero fun r hr hrp ↦
    (Nat.prime_dvd_prime_iff_eq hr hp).mp hrp ▸ hd

end ArithmeticJets.FueterPolya
