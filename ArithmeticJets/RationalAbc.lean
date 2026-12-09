module

public import ArithmeticJets.GlobalWronskian
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A three-site criterion for rational abc

For each primitive triple, minimize the affine approximation error at 0, a and c over
all global jets with nonzero Wronskian. Global attainment computes the minimum exactly.
The remaining estimate is uniform over the triples, with the original exponent and constant.
-/

@[expose] public section

namespace ArithmeticJets.RationalAbc

open EuclideanDomain UniqueFactorizationMonoid

/-- A non-collinear global jet fits an affine function at the three sites within error R. -/
def Fits (a c : ℕ) (R : ℝ) : Prop :=
  ∃ D : ℤ → ℤ, IsJet divRadical D ∧ wronskian D a c ≠ 0 ∧
    ∃ α β : ℝ, |β| ≤ R ∧ |(D a : ℝ) - (α * a + β)| ≤ R ∧ |(D c : ℝ) - (α * c + β)| ≤ R

/-- The least possible error is attained, even with congruences imposed on all of ℤ. -/
theorem fits_iff {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hs : a + b = c) (R : ℝ) :
    Fits a c R ↔ ((divRadical ((a : ℤ) * b * c) : ℤ) : ℝ) / (2 * c) ≤ R := by
  have hc : 0 < c := by omega
  have hs' : (a : ℤ) + b = c := by exact_mod_cast hs
  have hc' : (0 : ℝ) < c := by positivity
  have hac : (a : ℝ) ≤ c := by exact_mod_cast (show a ≤ c by omega)
  have he (D : ℤ → ℤ) : ((wronskian D a c : ℤ) : ℝ) =
      c * (D a : ℝ) - a * (D c : ℝ) := by
    simp [wronskian]
  constructor
  · rintro ⟨D, hD, hw, α, β, h₀, h₁, h₂⟩
    have hd := integer_wronskian hD hs' hab.isCoprime
    have hle : divRadical ((a : ℤ) * b * c) ≤ |wronskian D a c| := by
      apply Int.le_of_dvd (abs_pos.mpr hw)
      rcases le_total 0 (wronskian D a c) with h | h
      · rwa [abs_of_nonneg h]
      · rwa [abs_of_nonpos h, dvd_neg]
    refine le_trans ?_ ((affine_minimax (by positivity) hac hc').1 α β R h₀ h₁ h₂)
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [← he, ← Int.cast_abs]
    exact_mod_cast hle
  · intro hR
    obtain ⟨D, hD, hw⟩ := integer_global_attainment hs' hab.isCoprime
    have hpos : 0 < wronskian D a c := by
      rw [hw]
      apply pos_of_mul_pos_right _ (Int.radical_pos ((a : ℤ) * b * c)).le
      rw [radical_mul_divRadical]
      positivity
    obtain ⟨α, β, h₀, h₁, h₂⟩ :=
      (affine_minimax (u := D a) (v := D c) (by positivity) hac hc').2
    have herr : |(c : ℝ) * D a - (a : ℝ) * D c| / (2 * c) ≤ R := by
      rw [← he, abs_of_pos (by exact_mod_cast hpos), hw]
      exact hR
    exact ⟨D, hD, hpos.ne', α, β, h₀.le.trans herr, h₁.le.trans herr, h₂.le.trans herr⟩

/-- Product of the distinct prime factors, including the empty product at one. -/
def naturalRadical (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p

/-- The natural-number abc inequality with arbitrary real exponent increment and constant. -/
def NaturalInequalityAt (ε K : ℝ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    (c : ℝ) ≤ K * (naturalRadical (a * b * c) : ℝ) ^ (1 + ε)

/-- The three-site fit criterion preserves both parameters of the abc inequality. -/
theorem naturalInequalityAt_iff (ε K : ℝ) :
    NaturalInequalityAt ε K ↔
      ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
        Fits a c (K * a * b * (naturalRadical (a * b * c) : ℝ) ^ ε / (2 * c)) := by
  unfold NaturalInequalityAt
  refine forall_congr' fun a ↦ forall_congr' fun b ↦ forall_congr' fun c ↦ ?_
  refine forall_congr' fun ha ↦ forall_congr' fun hb ↦ forall_congr' fun hab ↦ ?_
  refine forall_congr' fun hs ↦ ?_
  have hc : 0 < c := by omega
  have hr : 0 < (naturalRadical (a * b * c) : ℝ) := by
    rw [naturalRadical, ← Nat.radical_eq_prod_primeFactors]
    exact_mod_cast Nat.radical_pos _
  have hid : ((divRadical ((a : ℤ) * b * c) : ℤ) : ℝ) * naturalRadical (a * b * c) =
      (a : ℝ) * b * c := by
    rw [naturalRadical, ← Nat.radical_eq_prod_primeFactors]
    have h := divRadical_mul_radical (a := ((a * b * c : ℕ) : ℤ))
    rw [Int.radical_natCast] at h
    exact_mod_cast h
  rw [fits_iff ha hb hab hs, div_le_div_iff_of_pos_right (by positivity),
    Real.rpow_add hr, Real.rpow_one]
  rw [← mul_le_mul_iff_right₀ (show 0 < (a : ℝ) * b by positivity),
    ← mul_le_mul_iff_left₀ hr (b := ((divRadical ((a : ℤ) * b * c) : ℤ) : ℝ)), hid]
  ring_nf

end ArithmeticJets.RationalAbc
