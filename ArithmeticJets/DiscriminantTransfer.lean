module

public import ArithmeticJets.RamificationFinite

/-!
# From fixed discriminants to prescribed ramification

A stronger multiplicity estimate at a finer precision suffices. Large primes pay for
the choices of their exponents. The gap between the two tower inputs covers the small
primes and the precision change. The multiplicity estimate itself remains open.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ClassGroupsAndFields.CountingFields

open Finset

/-- Each prime dividing the modulus contributes at most `B + 1` possible exponents,
including zero. The resulting integers divide the `B`-th power of the modulus. -/
theorem exists_discriminant_patterns (B : ℕ) {m : ℕ} (hm : 0 < m) :
    ∃ I : Finset ℕ, I.card ≤ (B + 1) ^ m.primeFactors.card ∧
      (∀ D ∈ I, 0 < D ∧ D ≤ m ^ B) ∧
      ∀ D : ℕ, 0 < D → (∀ p : ℕ, p.Prime → p ∣ D → p ∣ m ∧ D.factorization p ≤ B) →
        D ∈ I := by
  let value (e : m.primeFactors → Fin (B + 1)) :=
    ∏ p : m.primeFactors, (p : ℕ) ^ (e p : ℕ)
  refine ⟨univ.image value, card_image_le.trans ?_, ?_, ?_⟩
  · simp
  · intro D hD
    obtain ⟨e, _, rfl⟩ := mem_image.mp hD
    refine ⟨prod_pos fun p _ ↦ pow_pos (Nat.pos_of_mem_primeFactors p.property) _,
      Nat.le_of_dvd (pow_pos hm B) ?_⟩
    have hr : (∏ p : m.primeFactors, (p : ℕ)) ∣ m := by
      rw [prod_coe_sort m.primeFactors (fun p ↦ p)]
      exact Nat.prod_primeFactors_dvd m
    apply dvd_trans _ (pow_dvd_pow_of_dvd hr B)
    rw [← prod_pow]
    exact prod_dvd_prod_of_dvd _ _ fun p _ ↦ pow_dvd_pow _ (Nat.le_of_lt_succ (e p).isLt)
  · intro D hD h
    have hs : D.factorization.support ⊆ m.primeFactors := by
      intro p hp
      obtain ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.mp hp
      exact hprime.mem_primeFactors (h p hprime hdvd).1 hm.ne'
    have hb (p : m.primeFactors) : D.factorization p ≤ B := by
      by_cases hp : p.val ∣ D
      · exact (h p (Nat.prime_of_mem_primeFactors p.property) hp).2
      · simp [Nat.factorization_eq_zero_of_not_dvd hp]
    refine mem_image.mpr ⟨fun p ↦ ⟨D.factorization p, Nat.lt_succ_of_le (hb p)⟩,
      mem_univ _, ?_⟩
    change (∏ p : m.primeFactors, (p : ℕ) ^ D.factorization p) = D
    rw [prod_coe_sort m.primeFactors (fun p ↦ p ^ D.factorization p),
      ← Finsupp.prod_of_support_subset D.factorization hs
      (fun p e ↦ p ^ e) (fun _ _ ↦ pow_zero _)]
    exact Nat.prod_factorization_pow_eq_self hD.ne'

/-- Absorb the choices at large primes into half of the desired exponent. -/
theorem prime_support_bound (B g : ℕ) {m : ℕ} (hm : 0 < m) :
    (↑((B + 1) ^ m.primeFactors.card : ℕ) : ℝ) ≤
      (↑((B + 1) ^ ((B + 1) ^ (2 * (g + 1))) : ℕ) : ℝ) *
        (m : ℝ) ^ (1 / (2 * ((g : ℝ) + 1))) := by
  let e := 2 * (g + 1)
  let N := (B + 1) ^ e
  let S := m.primeFactors.filter (fun p ↦ p < N)
  let T := m.primeFactors.filter (fun p ↦ ¬ p < N)
  have hcard : S.card + T.card = m.primeFactors.card :=
    Finset.card_filter_add_card_filter_not (fun p ↦ p < N)
  have hs : S.card ≤ N := by
    rw [← Finset.card_range N]
    exact Finset.card_le_card fun _ h ↦ Finset.mem_range.mpr (Finset.mem_filter.mp h).2
  have ht : ((B + 1) ^ T.card) ^ e ≤ m := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    calc
      _ = ∏ _p ∈ T, N := (Finset.prod_const N).symm
      _ ≤ ∏ p ∈ T, p := Finset.prod_le_prod fun _ h ↦ le_of_not_gt (Finset.mem_filter.mp h).2
      _ ≤ m := Nat.le_of_dvd hm <|
        (Finset.prod_dvd_prod_of_subset T m.primeFactors (fun p ↦ p)
          (Finset.filter_subset _ _)).trans (Nat.prod_primeFactors_dvd m)
  have hlarge : (↑((B + 1) ^ T.card : ℕ) : ℝ) ≤ (m : ℝ) ^ (1 / (2 * ((g : ℝ) + 1))) := by
    have he : (e : ℝ) = 2 * ((g : ℝ) + 1) := by simp [e]
    have he' : (0 : ℝ) < e := by rw [he]; positivity
    rw [one_div, ← he, Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) he',
      Real.rpow_natCast]
    exact_mod_cast ht
  rw [← hcard, pow_add, Nat.cast_mul]
  exact mul_le_mul (Nat.cast_le.mpr (Nat.pow_le_pow_right (by omega) hs)) hlarge
    (by positivity) (by positivity)

end ClassGroupsAndFields.CountingFields

namespace ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants

open ClassGroupsAndFields.AbcStatement

/-- A strict increase in input absorbs a square after at least two exponential layers. -/
theorem tower_square_step (k : ℕ) {x y : ℕ} (h : x < y) :
    tower (k + 2) x * tower (k + 2) x ≤ tower (k + 2) y := by
  have hs : tower k x < tower k y := by
    induction k with
    | zero => exact h
    | succ k ih => exact Nat.pow_lt_pow_right (by omega) ih
  change 2 ^ tower (k + 1) x * 2 ^ tower (k + 1) x ≤ 2 ^ tower (k + 1) y
  rw [← pow_add, ← two_mul]
  apply Nat.pow_le_pow_right (by omega)
  rw [tower, tower, mul_comm, ← pow_succ]
  exact Nat.pow_le_pow_right (by omega) hs

/-- The five-exponential count remains within the prescribed constant after the transfer. -/
theorem transfer_cost (d g : ℕ) :
    let B := 2 * d ^ 2
    let h := 2 * (B + 1) * (g + 1) - 1
    (B + 1) ^ ((B + 1) ^ (2 * (g + 1))) * tower 5 (2 ^ ((d + 4) ^ 4) * (h + 1) ^ 6) ≤
      fiveExponentialsConstant d g := by
  let a := (d + 4) ^ 4
  let b := 2 * d ^ 2 + 1
  let t := g + 1
  let u := 2 ^ a * (2 * b * t) ^ 6
  let v := 2 ^ (7 * a) * t ^ 6
  have ht : 0 < t := Nat.succ_pos _
  have hb : 0 < b := Nat.succ_pos _
  have ha : 0 < a := by unfold a; positivity
  have hc : 2 * b ≤ a := by
    calc
      _ ≤ 4 * (d + 4) ^ 2 := by unfold b; ring_nf; omega
      _ ≤ (d + 4) ^ 2 * (d + 4) ^ 2 := Nat.mul_le_mul_right _ (by ring_nf; omega)
      _ = a := by rw [← pow_add]
  have huv : u < v := by
    have hc' : 2 * b < 2 ^ a := hc.trans_lt Nat.lt_two_pow_self
    calc
      u = 2 ^ a * (2 * b) ^ 6 * t ^ 6 := by unfold u; rw [mul_pow, mul_assoc]
      _ < 2 ^ a * (2 ^ a) ^ 6 * t ^ 6 := Nat.mul_lt_mul_of_pos_right
        (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hc' (by omega)) (by positivity))
        (by positivity)
      _ = v := by rw [← pow_mul, ← pow_add, show a + a * 6 = 7 * a by omega]
  have hbase : b * (2 * t + 1) ≤ u := by
    calc
      _ ≤ b * (2 * (2 * t)) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * (2 * b * t) := by ring
      _ ≤ u := by
        apply Nat.mul_le_mul
        · simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ a)
        · simpa only [pow_one] using Nat.pow_le_pow_right (by positivity : 0 < 2 * b * t)
            (by omega : 1 ≤ 6)
  have hstep (i : ℕ) : tower i u ≤ tower (i + 1) u := Nat.lt_two_pow_self.le
  have hcost : b ^ (b ^ (2 * t)) ≤ tower 5 u := by
    calc
      _ ≤ (2 ^ b) ^ (b ^ (2 * t)) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = 2 ^ (b ^ (2 * t + 1)) := by rw [← pow_mul, pow_succ' b]
      _ ≤ 2 ^ ((2 ^ b) ^ (2 * t + 1)) := Nat.pow_le_pow_right (by omega)
        (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
      _ ≤ tower 2 u := by
        rw [← pow_mul]
        exact Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) hbase)
      _ ≤ tower 5 u := (hstep 2).trans ((hstep 3).trans (hstep 4))
  change b ^ (b ^ (2 * t)) * tower 5 (2 ^ a * (2 * b * t - 1 + 1) ^ 6) ≤ tower 5 v
  have hpos : 0 < 2 * b * t := by positivity
  rw [Nat.sub_add_cancel hpos]
  exact (Nat.mul_le_mul_right _ hcost).trans (tower_square_step 3 huv)

end ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants

namespace ClassGroupsAndFields.CountingFields

/-- At the finer precision, a single discriminant costs at most half the exponent. -/
theorem discr_rpow_le {D m B g h : ℕ} (hm : 0 < m) (hD : D ≤ m ^ B)
    (hh : h + 1 = 2 * (B + 1) * (g + 1)) :
    (D : ℝ) ^ (1 / (h + 1 : ℝ)) ≤ (m : ℝ) ^ (1 / (2 * (g + 1 : ℝ))) := by
  calc
    _ ≤ ((m : ℝ) ^ B) ^ (1 / (h + 1 : ℝ)) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hD) (by positivity)
    _ ≤ _ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm : (1 : ℝ) ≤ m)
      have hh' : (h : ℝ) + 1 = 2 * ((B : ℝ) + 1) * ((g : ℝ) + 1) := by exact_mod_cast hh
      rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity), hh']
      nlinarith

end ClassGroupsAndFields.CountingFields

namespace ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants

open NumberField Module CountingFields AbcStatement
open Arithmetic.Variants.ExplicitInequalities.Torsion

/-- A sufficient constant for fixed-discriminant multiplicity, with a smaller tower input. -/
def multiplicityConstant (d h : ℕ) : ℕ := tower 5 (2 ^ ((d + 4) ^ 4) * (h + 1) ^ 6)

/-- The sharper multiplicity estimate suffices for the original ramification bound. -/
theorem unramified_of_multiplicity
    (hmult : DiscriminantMultiplicityWith multiplicityConstant) :
    UnramifiedOutsideWith fiveExponentialsConstant := by
  intro d g m hm
  let B := 2 * d ^ 2
  let h := 2 * (B + 1) * (g + 1) - 1
  let A := (B + 1) ^ ((B + 1) ^ (2 * (g + 1)))
  let C := multiplicityConstant d h
  let r := 1 / (2 * (g + 1 : ℝ))
  have hh : h + 1 = 2 * (B + 1) * (g + 1) := by
    exact Nat.sub_add_cancel (show 0 < 2 * (B + 1) * (g + 1) by positivity)
  obtain ⟨I, hcard, hbounds, hcover⟩ := exists_discriminant_patterns B hm
  let fiber (D : ℕ) : Set Subfields := {K | finrank ℚ K.1 = d ∧ (discr K.1).natAbs = D}
  let S : Set Subfields := {K | finrank ℚ K.1 = d ∧
    ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m}
  have sub : S ⊆ ⋃ D ∈ I, fiber D := by
    rintro K ⟨hd, hK⟩
    refine Set.mem_iUnion₂.mpr ⟨(discr K.1).natAbs, ?_, hd, rfl⟩
    apply hcover _ (Int.natAbs_pos.mpr (discr_ne_zero K.1))
    intro p hp hpd
    refine ⟨hK p hp (Int.natCast_dvd.mpr hpd), ?_⟩
    simpa only [hd] using valuation_discr_le K.1 hp
  have hf : (⋃ D ∈ I, fiber D).Finite :=
    I.finite_toSet.biUnion fun D hD ↦ (hmult d h D (hbounds D hD).1).1
  refine ⟨hf.subset sub, ?_⟩
  calc
    (S.ncard : ℝ) ≤ ((∑ D ∈ I, (fiber D).ncard : ℕ) : ℝ) :=
      Nat.cast_le.mpr ((Set.ncard_le_ncard sub hf).trans (I.set_ncard_biUnion_le fiber))
    _ ≤ ∑ _D ∈ I, (C : ℝ) * (m : ℝ) ^ r := by
      rw [Nat.cast_sum]
      apply Finset.sum_le_sum
      intro D hD
      obtain ⟨hpos, hle⟩ := hbounds D hD
      exact (hmult d h D hpos).2.trans
        (mul_le_mul_of_nonneg_left (discr_rpow_le hm hle hh) (by positivity))
    _ ≤ ((A : ℝ) * (m : ℝ) ^ r) * ((C : ℝ) * (m : ℝ) ^ r) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        ((Nat.cast_le.mpr hcard).trans (prime_support_bound B g hm)) (by positivity)
    _ = (↑(A * C) : ℝ) * (m : ℝ) ^ (1 / (g + 1 : ℝ)) := by
      have hr : 1 / (g + 1 : ℝ) = r + r := by
        unfold r
        rw [← add_div, div_eq_div_iff (by positivity) (by positivity)]
        ring
      rw [hr, Real.rpow_add (Nat.cast_pos.mpr hm), Nat.cast_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (transfer_cost d g)) (by positivity)

end ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants
