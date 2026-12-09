-- ArithmeticJets/SpectrumNorm.lean
module

public import Mathlib.Tactic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Bounds for a nonzero polynomial value in an integral spectrum

The lower estimate uses only the product of nonzero values. Replacing zero factors
by one charges no extra height, since the assumed majorant is everywhere at least one.
-/

@[expose] public section
namespace ArithmeticJets.RealSign

/-- Separate one nonzero value and bound the whole complementary product at once. -/
theorem spectrum_norm {k B d e : ℕ} (hB : 2 ≤ B) (b : Fin k → ℝ)
    (hh : (∏ i, max 1 |b i|) ≤ (B : ℝ)) (P : Polynomial ℤ)
    (hp : 1 ≤ ∏ i : Fin k, (if P.eval₂ (Int.castRingHom ℝ) (b i) = 0 then 1
      else |P.eval₂ (Int.castRingHom ℝ) (b i)|))
    (hu : ∀ x : ℝ, |P.eval₂ (Int.castRingHom ℝ) x| ≤ (B : ℝ) ^ d * (max 1 |x|) ^ e)
    (i : Fin k) (hi : P.eval₂ (Int.castRingHom ℝ) (b i) ≠ 0) :
    1 ≤ |P.eval₂ (Int.castRingHom ℝ) (b i)| * (B : ℝ) ^ (d * k + e) ∧
    |P.eval₂ (Int.castRingHom ℝ) (b i)| ≤ (B : ℝ) ^ (d + e) := by
  let R (j : Fin k) := max 1 |b j|
  let f (j : Fin k) := P.eval₂ (Int.castRingHom ℝ) (b j)
  let g (j : Fin k) := if f j = 0 then 1 else |f j|
  have h₁ : 1 ≤ (B : ℝ) := by exact_mod_cast (show 1 ≤ B by omega)
  have hr (j : Fin k) : 1 ≤ R j := le_max_left _ _
  have hr₀ (j : Fin k) : 0 ≤ R j := zero_le_one.trans (hr _)
  have hmul (j : Fin k) : 1 ≤ (B : ℝ) ^ d * R j ^ e :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ h₁) (one_le_pow₀ (hr j))
  constructor
  · have hrest : ∏ j ∈ Finset.univ.erase i, g j ≤ (B : ℝ) ^ (d * k + e) := by
      calc
        _ ≤ ∏ j ∈ Finset.univ.erase i, (B : ℝ) ^ d * R j ^ e := by
          refine Finset.prod_le_prod₀ ?_ ?_
          · intro j _
            unfold g
            split <;> positivity
          · intro j _
            unfold g
            split
            · exact hmul j
            · exact hu (b j)
        _ ≤ ∏ j, (B : ℝ) ^ d * R j ^ e :=
          Finset.prod_mono_set_of_one_le₀ hmul (Finset.subset_univ _)
        _ = (B : ℝ) ^ (d * k) * (∏ j, R j) ^ e := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin, Finset.prod_pow, pow_mul]
        _ ≤ _ := by
          rw [pow_add]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Finset.prod_nonneg (fun j _ ↦ hr₀ j)) hh _) (by positivity)
    have hgi : g i = |f i| := ite_eq_right hi
    change 1 ≤ ∏ j, g j at hp
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), hgi] at hp
    exact hp.trans (mul_le_mul_of_nonneg_left hrest (abs_nonneg _))
  · have hri : R i ≤ B := by
      have hs := Finset.prod_mono_set_of_one_le₀ hr (Finset.subset_univ {i})
      simpa only [Finset.prod_singleton] using hs.trans hh
    rw [pow_add]
    exact (hu (b i)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hr₀ i) hri _) (by positivity))

end ArithmeticJets.RealSign
