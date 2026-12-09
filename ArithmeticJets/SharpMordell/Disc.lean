module

public import ArithmeticJets.SharpMordell.Defs
public import Mathlib.RingTheory.Polynomial.Tower
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Tactic.Ring

/-!
# The disc inequality from the pointwise height bounds

Only the polynomial branch needs a degree comparison. The other branch follows
directly from the pair bound on the finite set of bad primes.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpMordellConjecture

open Arithmetic Arithmetic.SmoothCurve Arithmetic.MilnorWood Module NumberField Polynomial
open scoped LaurentSeries

/-- Enlarging the height parameter preserves the same witnesses. -/
theorem divisor_height_mono {F : Type} [Field F] {A : Subalgebra F F⸨X⸩}
    {I : Ideal A} {g : ℕ} {a b : ℝ} (h : DivisorHeightLe g I a) (hab : a ≤ b) :
    DivisorHeightLe g I b := by
  obtain ⟨E, fE, nf, alg, χ, μ, ν, inj, vanish, inf, fin, supp, le⟩ := h
  exact ⟨E, fE, nf, alg, χ, μ, ν, inj, vanish, inf, fin, supp,
    le.trans (mul_le_mul_of_nonneg_left hab (Nat.cast_nonneg _))⟩

/-- Choosing precisely the bad primes recovers the conductor with its original normalization. -/
theorem bound_bad {F : Type} [Field F] [NumberField F] (P : Pair F)
    (hf : P.bad.Finite) (a b : ℝ) (hb : 0 ≤ b) :
    bound hf.toFinset a a b ≤ finrank ℚ F * (a * P.conductor + b) := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F))
  have hpos : (0 : ℝ) < finrank ℚ F := zero_lt_one.trans_le hd
  unfold bound Pair.conductor
  rw [finsum_mem_eq_finite_toFinset_sum _ hf, mul_add (finrank ℚ F : ℝ),
    mul_left_comm (finrank ℚ F : ℝ) a, mul_div_cancel₀ _ hpos.ne', mul_add]
  exact add_le_add le_rfl (le_mul_of_one_le_left hb hd)

/-- A split presentation has exactly as many roots, with multiplicity, as its degree. -/
theorem root_count {F E : Type} [Field F] [Field E] [Algebra F E] {n : ℕ}
    {f : F[X]} {α : Fin n → E}
    (hs : f.map (algebraMap F E) = ∏ i, (Polynomial.X - Polynomial.C (α i))) : n = f.natDegree := by
  rw [← natDegree_map_eq_of_injective (algebraMap F E).injective f, hs,
    natDegree_prod_of_monic _ _ (fun i _ ↦ monic_X_sub_C (α i))]
  simp

/-- The diagonal disc estimate follows as soon as the marked polynomial fits the degree budget. -/
theorem disc_of_degree (bad : FiniteBad) (ht : HeightAckermannBounds)
    (deg : ∀ (F : Type) [Field F] [NumberField F] (P : Pair F) u f,
      P.IsPolynomial u f → f.natDegree ≤ P.degree) :
    DiscMordell fun s ↦ ack 19 (s + 5) := by
  intro s F _ _ P hr hs
  have hf := bad F P
  have good : P.IsGoodOutside hf.toFinset := by
    intro l hl
    exact of_not_not fun h ↦ hl (hf.mem_toFinset.mpr h)
  have bd := bound_bad P hf (1 + 1 / (s + 1)) (ack 19 (s + 5)) (Nat.cast_nonneg _)
  constructor
  · intro E _ _ _ u f n α hp hα
    have hn : n ≤ s := (root_count hα).le.trans ((deg F P u f hp).trans (by omega))
    have line := (ht s).1 n hn F E P u f α hf.toFinset hr hp hα good
    have hle : (ack 16 (s + 5) : ℝ) ≤ ack 19 (s + 5) :=
      Nat.cast_le.mpr (ack_mono_left _ (by omega))
    have hfe : 0 < (finrank F E : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
    have h := (div_le_iff₀ hfe).mp (line.trans ((add_le_add le_rfl hle).trans bd))
    rw [← Module.finrank_mul_finrank ℚ F E, Nat.cast_mul]
    exact h.trans_eq (by ring)
  · intro j I hg hj hi
    exact divisor_height_mono
      ((((ht s).2 P.C.genus hg).2 P.degree hs).1 F P j I hf.toFinset hr rfl rfl hj hi good)
      bd

/-- A nonconstant monic polynomial cannot take a regular value at a pole
when the local ring is integrally closed. -/
theorem regular_of_monic {F R K : Type} [Field F] [CommRing R] [Nontrivial R] [Field K]
    [Algebra F R] [Algebra R K] [Algebra F K] [IsScalarTower F R K]
    [IsFractionRing R K] [IsIntegrallyClosed R] {f : F[X]} {u : K}
    (hm : f.Monic) (hd : f.natDegree ≠ 0) (ha : ∃ a : R, algebraMap R K a = aeval u f) :
    ∃ b : R, algebraMap R K b = u := by
  obtain ⟨a, ha⟩ := ha
  have hn : (f.map (algebraMap F R)).natDegree ≠ 0 := by
    rw [hm.natDegree_map]
    exact hd
  apply IsIntegrallyClosed.algebraMap_eq_of_integral
  apply IsIntegral.of_aeval_monic (hm.map (algebraMap F R)) hn
  rw [aeval_map_algebraMap, ← ha]
  exact isIntegral_algebraMap

end SharpMordellConjecture
