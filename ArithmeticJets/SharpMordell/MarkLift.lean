module

public import ArithmeticJets.SharpMordell.Defs
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Restricting divisor heights to rational marks

The divisor witnesses already give as many distinct characters as the dimension of
the quotient. Independence of characters shows that their list is exhaustive. Thus
each rational mark vanishing on the ideal occurs after extending scalars, and the
same Laurent expansions and place-by-place estimates work for all the marks.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpMordellConjecture

open Arithmetic.MilnorWood Module NumberField
open scoped LaurentSeries

/-- A full list of distinct characters of a finite quotient contains every character
annihilating the ideal, even if the ground field is not algebraically closed. -/
theorem character_exhaustion {F E A : Type} [Field F] [Field E] [CommRing A]
    [Algebra F A] [Algebra F E] (I : Ideal A) [Module.Finite F (A ⧸ I)]
    (ψ : Fin (finrank F (A ⧸ I)) → A →ₐ[F] E) (hi : Function.Injective ψ)
    (hv : ∀ i, ∀ a ∈ I, ψ i a = 0) (φ : A →ₐ[F] E) (hφ : ∀ a ∈ I, φ a = 0) :
    ∃ j, ψ j = φ := by
  let L := fun i ↦ Ideal.Quotient.liftₐ I (ψ i) (hv i)
  have hL : Function.Injective L := by
    intro i j h
    apply hi
    have e := congrArg (fun f : (A ⧸ I) →ₐ[F] E ↦ f.comp (Ideal.Quotient.mkₐ F I)) h
    simpa only [L, Ideal.Quotient.liftₐ_comp] using e
  have hs : Function.Surjective L :=
    (hL.bijective_of_nat_card_le ((card_algHom_le_finrank F (A ⧸ I) E).trans_eq
      (by simp))).2
  obtain ⟨j, hj⟩ := hs (Ideal.Quotient.liftₐ I φ hφ)
  refine ⟨j, ?_⟩
  have e := congrArg (fun f : (A ⧸ I) →ₐ[F] E ↦ f.comp (Ideal.Quotient.mkₐ F I)) hj
  simpa only [L, Ideal.Quotient.liftₐ_comp] using e

/-- A divisor height bound gives the corresponding marked height bound. Repeated
marks are allowed. For an empty list no finite-dimensionality argument is needed. -/
theorem marked_of_divisor {F : Type} [Field F] [NumberField F]
    {A : Subalgebra F F⸨X⸩} {n g : ℕ} (χ : Fin n → A →ₐ[F] F) {I : Ideal A} {h : ℝ}
    (hv : ∀ i, ∀ f ∈ I, χ i f = 0) (hn : finrank F (A ⧸ I) = n)
    (hd : DivisorHeightLe g I h) : MarkedHeightLe g χ h := by
  obtain ⟨E, _, _, _, ψ, μ, ν, hi, hz, hinf, hfin, hs, hb⟩ := hd
  have lift (i : Fin n) : ∃ j, ∀ a : A, ψ j a = algebraMap F E (χ i a) := by
    have : Module.Finite F (A ⧸ I) :=
      FiniteDimensional.of_finrank_pos (hn.symm ▸ Nat.zero_lt_of_lt i.isLt)
    let φ := (Algebra.ofId F E).comp (χ i)
    have hφ (a : A) (ha : a ∈ I) : φ a = 0 := by
      change algebraMap F E (χ i a) = 0
      rw [hv i a ha, map_zero]
    obtain ⟨j, hj⟩ := character_exhaustion I ψ hi hz φ hφ
    exact ⟨j, fun a ↦ DFunLike.congr_fun hj a⟩
  have transfer {v : AbsoluteValue E ℝ} {ι : A →ₐ[F] E⸨X⸩} {t : E}
      (hdisk : IsDivisorDisc g ψ v ι t) : IsMarkedDisc g χ v ι t := by
    refine ⟨hdisk.1, hdisk.2.1, ?_⟩
    intro k hk
    obtain ⟨c, f, he, ho, hl, hc, heval⟩ := hdisk.2.2 k hk
    refine ⟨c, f, he, ho, hl, hc, ?_⟩
    intro i
    obtain ⟨j, hj⟩ := lift i
    simpa only [hj] using heval j
  refine ⟨E, inferInstance, inferInstance, inferInstance, μ, ν, ?_, ?_, hs, hb⟩
  · intro v
    exact (hinf v).imp fun _ hι ↦ transfer hι
  · intro v
    exact (hfin v).imp fun _ hι ↦ transfer hι

end SharpMordellConjecture
