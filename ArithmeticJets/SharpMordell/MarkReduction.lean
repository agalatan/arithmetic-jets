module

public import ArithmeticJets.SharpMordell.Defs
public import ArithmeticJets.SharpMordell.MarkSplit
public import Mathlib.RingTheory.Unramified.Pi

/-!
# Divisor reduction from integral marks

Restrict the marks to an integral model. Each separating difference has absolute
value one, so its inverse also belongs to the valuation ring. The split quotient
then gives finiteness and formal unramifiedness of the marked divisor.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpMordellConjecture

open Arithmetic.MilnorWood NumberField
open scoped LaurentSeries

/-- A quotient cut out by pairwise separated marks is finite and formally unramified. -/
theorem split_quotient_properties {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
    {n : ℕ} (x : Fin n → B →ₐ[R] R)
    (sep : ∀ i j, i ≠ j → ∃ b, IsUnit (x i b - x j b)) :
    Module.Finite R (B ⧸ (⨅ i, RingHom.ker (x i))) ∧
      Algebra.FormallyUnramified R (B ⧸ (⨅ i, RingHom.ker (x i))) := by
  obtain ⟨e⟩ := split_quotient x sep
  exact ⟨Module.Finite.equiv e.symm.toLinearEquiv, Algebra.FormallyUnramified.of_equiv e.symm⟩

/-- Restrict integral evaluations to a model over the valuation ring. Unit differences
identify its quotient by the contracted vanishing ideal with a split algebra. -/
theorem finite_unramified_of_integral_marks {F A : Type} [Field F] [CommRing A] [Algebra F A]
    {n : ℕ} (χ : Fin n → A →ₐ[F] F) {w : AbsoluteValue F ℝ}
    (O : Subring F) (B : Subalgebra O A) (hO : ∀ a, a ∈ O ↔ w a ≤ 1)
    (hχ : ∀ i, (∀ f ∈ B, w (χ i f) ≤ 1) ∧ ∀ j ≠ i, ∃ f ∈ B, w (χ i f - χ j f) = 1) :
    Module.Finite O (B ⧸ (⨅ i, RingHom.ker (χ i)).comap B.val) ∧
      Algebra.FormallyUnramified O (B ⧸ (⨅ i, RingHom.ker (χ i)).comap B.val) := by
  let x (i : Fin n) : B →ₐ[O] O :=
    { toFun := fun b ↦ ⟨χ i b, (hO _).mpr ((hχ i).1 b b.2)⟩
      map_one' := Subtype.ext (map_one (χ i))
      map_mul' := fun a b ↦ Subtype.ext (map_mul (χ i) a.1 b.1)
      map_zero' := Subtype.ext (map_zero (χ i))
      map_add' := fun a b ↦ Subtype.ext (map_add (χ i) a.1 b.1)
      commutes' := fun a ↦ Subtype.ext ((χ i).commutes a.1) }
  have sep (i j : Fin n) (hij : i ≠ j) : ∃ b, IsUnit (x i b - x j b) := by
    obtain ⟨f, hf, he⟩ := (hχ i).2 j hij.symm
    have hn : χ i f - χ j f ≠ 0 := by
      intro hz
      rw [hz, map_zero] at he
      exact zero_ne_one he
    have hi : (χ i f - χ j f)⁻¹ ∈ O := by
      rw [hO, map_inv₀, he, inv_one]
    exact ⟨⟨f, hf⟩, isUnit_iff_exists_inv.mpr
      ⟨⟨_, hi⟩, Subtype.ext (mul_inv_cancel₀ hn)⟩⟩
  have heq : (⨅ i, RingHom.ker (χ i)).comap B.val = ⨅ i, RingHom.ker (x i) := by
    ext b
    simp only [Ideal.mem_comap, Ideal.mem_iInf, RingHom.mem_ker]
    exact forall_congr' fun i ↦ ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
  rw [heq]
  exact split_quotient_properties (R := O) (B := B) x sep

/-- Separated integral marks define a finite formally unramified divisor on the same model. -/
theorem divisor_reduction_of_marked
    {F : Type} [Field F] [NumberField F] {A : Subalgebra F F⸨X⸩} {n g : ℕ}
    (χ : Fin n → A →ₐ[F] F) {w : AbsoluteValue F ℝ} (hm : MarkedReduction g χ w) :
    DivisorReduction g (⨅ i, RingHom.ker (χ i)) w := by
  obtain ⟨ι, μ, O, B, hdisc, hO, hB, hspan, hsmooth, hχ⟩ := hm
  refine ⟨ι, μ, O, B, hdisc, hO, hB, hspan, hsmooth, ?_⟩
  exact finite_unramified_of_integral_marks χ O B hO hχ

end SharpMordellConjecture
