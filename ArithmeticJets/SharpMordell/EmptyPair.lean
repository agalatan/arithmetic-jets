module

public import ArithmeticJets.SharpMordell.Canonical
public import ArithmeticJets.SharpMordell.EmptyPoles
public import ArithmeticJets.SharpMordell.ForgetDivisor
public import ArithmeticJets.SharpMordell.SectionReduction

/-!
# Good reduction and forms with empty support

Properness extends the distinguished point, so an empty divisor needs no
extra bad primes. The empty list of characters places no pole conditions.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpMordellConjecture

open Arithmetic Arithmetic.SmoothCurve Arithmetic.MilnorWood NumberField IsDedekindDomain

/-- View the distinguished point as a pair with empty additional support. -/
noncomputable def emptyPair {F : Type} [Field F] {C : SmoothCurve F} (x : C.Point) : Pair F :=
  ⟨C, x, ∅, by simp, by simp⟩

/-- Forgetting the finite étale subscheme preserves the model of the curve. -/
theorem curve_good_of_pair {F : Type} [Field F] [NumberField F] {P : Pair F}
    {S : Finset (HeightOneSpectrum (𝓞 F))} (h : P.IsGoodOutside S) : P.C.IsGoodOutside S := by
  intro l hl
  obtain ⟨X, _, t, i, _, hs, hp, hi, _⟩ := h l hl
  exact ⟨X, t, i, hs, hp, hi⟩

/-- With empty support the very same exceptional set works in both directions. -/
theorem empty_good_iff {F : Type} [Field F] [NumberField F] {C : SmoothCurve F} (x : C.Point)
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    (emptyPair x).IsGoodOutside S ↔ C.IsGoodOutside S := by
  refine ⟨fun h ↦ curve_good_of_pair (P := emptyPair x) h, ?_⟩
  intro h l hl
  change C.HasEtaleReduction (insert x.centre ((∅ : Finset C.X) : Set C.X)) _
  rw [Finset.coe_empty]
  simpa using section_reduction x _ (h l hl)

/-- The zero-pole case is exactly the original pluriform bound over each given extension. -/
theorem pole_zero_iff {g r : ℕ} {ε B : ℝ} :
    PoleHeightAt g 0 r ε B ↔ HeightWith g r (1 + ε) (1 + ε) B := by
  constructor
  · intro h F E _ _ _ _ _ C x j S hr hg hj hs m hm
    obtain ⟨χ, _, hh⟩ := h F E (emptyPair x) j (fun i ↦ i.elim0) (fun i ↦ i.elim0) S
      hr hg hj (fun i ↦ i.elim0) (by rw [Set.range_eq_empty]; exact Finset.coe_empty)
      (fun i ↦ i.elim0)
      ((empty_good_iff x S).mpr hs)
    exact (polar_forms_empty_iff χ _).mp (hh m hm)
  · intro h F E _ _ _ _ _ P j y χ S hr hg hj _ _ _ hs
    refine ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, fun m hm ↦ ?_⟩
    apply (polar_forms_empty_iff _ _).mpr
    exact h F E P.C P.x j S hr hg hj (curve_good_of_pair hs) m hm

/-- With no additional marks the ideal must contain one. -/
theorem ideal_of_degree_zero {F : Type} [Field F] {P : Pair F}
    {j : P.C.field →ₐ[F] LaurentSeries F} {I : Ideal (regularOff j)}
    (hd : P.degree = 0) (hi : P.IsIdeal j I) : I = ⊤ := by
  have he := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero ((card_le_degree P).trans_eq hd))
  rw [Ideal.eq_top_iff_one]
  apply (hi 1 1 (map_one j)).mpr
  simp [he]

/-- At degree zero the pair estimate is exactly the disc estimate. -/
theorem pair_zero_iff {g r : ℕ} {ε B : ℝ} :
    PairHeightAt g 0 r ε B ↔ DiscHeightAt g r ε B := by
  constructor
  · intro h F _ _ C x j S hr hg hj hs
    have hd : (emptyPair x).degree = 0 := by simp [Pair.degree, emptyPair]
    have hi : (emptyPair x).IsIdeal j ⊤ := by
      intro f a _
      exact ⟨fun _ y hy ↦ (Finset.notMem_empty y hy).elim, fun _ ↦ Submodule.mem_top⟩
    exact height_of_divisor (h F (emptyPair x) j ⊤ S hr hg hd hj hi ((empty_good_iff x S).mpr hs))
  · intro h F _ _ P j I S hr hg hd hj hi hs
    rw [ideal_of_degree_zero hd hi, divisor_height_top_iff]
    exact h F P.C P.x j S hr hg hj (curve_good_of_pair hs)

end SharpMordellConjecture
