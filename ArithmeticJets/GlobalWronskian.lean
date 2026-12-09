module

public import ArithmeticJets

/-!
# Global attainment of the integer Wronskian

The negative square realizes the full product `abc`. At each prime of this product, a Buium
jet (reflected if necessary) removes one factor of the prime. Bézout combinations then
remove one copy of every distinct prime simultaneously, using jets defined on all of `ℤ`.
-/

@[expose] public section

namespace ArithmeticJets

open EuclideanDomain UniqueFactorizationMonoid

/-- Linear combinations of Wronskians can be realized by a single global jet. -/
lemma wronskian_linear_combination {R : Type*} [CommRing R] {core D E : R → R}
    (hD : IsJet core D) (hE : IsJet core E) (a c u v : R) :
    ∃ F : R → R, IsJet core F ∧ wronskian F a c = u * wronskian D a c + v * wronskian E a c := by
  refine ⟨fun x ↦ u * D x + v * E x, ⟨by simp [hD.1, hE.1], ?_⟩, ?_⟩
  · intro x y
    rw [add_sub_add_comm, ← mul_sub, ← mul_sub]
    exact dvd_add (dvd_mul_of_dvd_right (hD.2 x y) _) (dvd_mul_of_dvd_right (hE.2 x y) _)
  · unfold wronskian
    ring

/-- Reflection about the midpoint of the endpoints swaps the two gaps. -/
lemma wronskian_reflection {R : Type*} [CommRing R] {core D : R → R} (hD : IsJet core D)
    {a b c : R} (hs : a + b = c) :
    ∃ E : R → R, IsJet core E ∧ wronskian E a c = wronskian D b c := by
  refine ⟨fun x ↦ D (c - x) - D c, ⟨by simp, ?_⟩, ?_⟩
  · intro x y
    have h := hD.2 (c - y) (c - x)
    rw [show c - y - (c - x) = x - y by ring] at h
    rw [sub_sub_sub_cancel_right]
    exact dvd_sub_comm.mp h
  · simp only [wronskian, sub_self, hD.1, show c - a = b by rw [← hs]; ring]
    rw [← hs]
    ring

/-- The negative square realizes the untruncated product. -/
lemma integer_wronskian_product {a b c : ℤ} (hs : a + b = c) :
    ∃ D : ℤ → ℤ, IsJet divRadical D ∧ wronskian D a c = a * b * c := by
  refine ⟨fun x ↦ -(x ^ 2), ⟨by norm_num, ?_⟩, ?_⟩
  · intro x y
    rw [neg_sub_neg]
    exact (divRadical_dvd_self _).trans (dvd_sub_comm.mpr (sub_dvd_pow_sub_pow x y 2))
  · unfold wronskian
    rw [← hs]
    ring

/-- If the prime divides an endpoint gap, a Buium jet removes one copy of it. -/
lemma integer_wronskian_endpoint {a b c : ℤ} (hs : a + b = c) (hab : IsCoprime a b)
    {p : ℕ} (hp : p.Prime) (hd : (p : ℤ) ∣ a ∨ (p : ℤ) ∣ c) :
    ∃ D : ℤ → ℤ, IsJet divRadical D ∧ p * wronskian D a c = a * b * c := by
  have : Fact p.Prime := ⟨hp⟩
  have hpi := Nat.prime_iff_prime_int.mp hp
  have hac : IsCoprime a c := by
    rw [← hs, add_comm]
    simpa using hab.add_mul_left_right 1
  have he : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hp.one_lt
  have hcop : IsCoprime (p : ℤ) (c ^ (p - 1) - a ^ (p - 1)) := by
    apply hpi.coprime_iff_not_dvd.mpr
    intro h
    apply hpi.not_isUnit
    rcases hd with ha | hc
    · exact hac.isUnit_of_dvd' ha (hpi.dvd_of_dvd_pow ((dvd_sub_left (dvd_pow ha he)).mp h))
    · exact hac.isUnit_of_dvd' (hpi.dvd_of_dvd_pow ((dvd_sub_right (dvd_pow hc he)).mp h)) hc
  have hpow (x : ℤ) : x ^ p = x ^ (p - 1) * x := by
    rw [← pow_succ, Nat.sub_add_cancel hp.pos]
  have hw : (p : ℤ) * wronskian (buiumDeriv p) a c =
      a * c * (c ^ (p - 1) - a ^ (p - 1)) := by
    rw [wronskian, mul_sub, mul_left_comm (p : ℤ) c, mul_left_comm (p : ℤ) a,
      mul_buiumDeriv, mul_buiumDeriv, hpow a, hpow c]
    ring
  obtain ⟨u, v, huv⟩ := hcop
  obtain ⟨E, hE, hprod⟩ := integer_wronskian_product hs
  obtain ⟨D, hD, hlin⟩ :=
    wronskian_linear_combination hE (buiumDeriv_isJet p) a c u (v * b)
  refine ⟨D, hD, ?_⟩
  rw [hlin, hprod, mul_add, mul_left_comm (p : ℤ) (v * b), hw]
  linear_combination a * b * c * huv

/-- A single prime factor may be removed from any branch of a primitive triple. -/
lemma integer_wronskian_prime {a b c : ℤ} (hs : a + b = c) (hab : IsCoprime a b)
    {p : ℕ} (hp : p.Prime) (hd : (p : ℤ) ∣ a * b * c) :
    ∃ D : ℤ → ℤ, IsJet divRadical D ∧ p * wronskian D a c = a * b * c := by
  have hpi := Nat.prime_iff_prime_int.mp hp
  rcases hpi.dvd_or_dvd hd with hab' | hc
  · rcases hpi.dvd_or_dvd hab' with ha | hb
    · exact integer_wronskian_endpoint hs hab hp (.inl ha)
    · obtain ⟨D, hD, hw⟩ :=
        integer_wronskian_endpoint ((add_comm b a).trans hs) hab.symm hp (.inl hb)
      obtain ⟨E, hE, he⟩ := wronskian_reflection hD hs
      exact ⟨E, hE, by rw [he, hw, mul_comm b a]⟩
  · exact integer_wronskian_endpoint hs hab hp (.inr hc)

/-- Bézout combination removes one copy of each prime in a chosen subset. -/
lemma integer_wronskian_subset {a b c : ℤ} (hs : a + b = c) (hab : IsCoprime a b)
    (s : Finset ℕ) (hsub : s ⊆ (a * b * c).natAbs.primeFactors) :
    ∃ D : ℤ → ℤ, IsJet divRadical D ∧ (∏ p ∈ s, (p : ℤ)) * wronskian D a c = a * b * c := by
  induction s using Finset.induction_on with
  | empty => simpa using integer_wronskian_product hs
  | @insert p s hps ih =>
    rw [Finset.insert_subset_iff] at hsub
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hsub.1
    obtain ⟨D, hD, hw⟩ := ih hsub.2
    obtain ⟨E, hE, he⟩ := integer_wronskian_prime hs hab hp (Int.natCast_dvd.mpr hd)
    have hcop : IsCoprime (p : ℤ) (∏ q ∈ s, (q : ℤ)) := by
      apply IsCoprime.prod_right
      intro q hq
      have hq' := (Nat.mem_primeFactors.mp (hsub.2 hq)).1
      exact ((Nat.coprime_primes hp hq').mpr (by rintro rfl; exact hps hq)).isCoprime
    obtain ⟨u, v, huv⟩ := hcop
    obtain ⟨F, hF, hf⟩ := wronskian_linear_combination hD hE a c u v
    refine ⟨F, hF, ?_⟩
    rw [Finset.prod_insert hps, hf]
    calc
      _ = u * p * ((∏ q ∈ s, (q : ℤ)) * wronskian D a c) +
          v * (∏ q ∈ s, (q : ℤ)) * (p * wronskian E a c) := by ring
      _ = _ := by rw [hw, he, ← add_mul, huv, one_mul]

/-- Every primitive integer triple admits a global jet attaining the exact signed core. -/
theorem integer_global_attainment {a b c : ℤ} (hs : a + b = c) (hab : IsCoprime a b) :
    ∃ D : ℤ → ℤ, IsJet divRadical D ∧ wronskian D a c = divRadical (a * b * c) := by
  obtain ⟨D, hD, hw⟩ := integer_wronskian_subset hs hab _ (Finset.Subset.refl _)
  refine ⟨D, hD, eq_divRadical ?_⟩
  rw [Int.radical_eq_prod_primeFactors, Nat.cast_prod]
  exact hw

end ArithmeticJets
