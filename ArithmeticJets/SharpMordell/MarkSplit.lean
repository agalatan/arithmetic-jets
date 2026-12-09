module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Choose

/-!
# Interpolation at separated marks

The same argument works over a field and over the integral ring of a good place.
Pairwise separation by a unit gives delta functions on the marks.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpMordellConjecture

variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B] {n : ℕ}

/-- A family whose differences realize units interpolates every tuple of values. -/
theorem evaluation_surjective (x : Fin n → B →ₐ[R] R)
    (sep : ∀ i j, i ≠ j → ∃ b, IsUnit (x i b - x j b)) :
    Function.Surjective (AlgHom.pi x) := by
  have pair : ∀ i j, ∃ b, x i b = 1 ∧ (i ≠ j → x j b = 0) := by
    intro i j
    by_cases h : i = j
    · exact ⟨1, map_one _, fun hn ↦ (hn h).elim⟩
    obtain ⟨a, ha⟩ := sep i j h
    obtain ⟨c, hc⟩ := isUnit_iff_exists_inv.mp ha
    refine ⟨(a - algebraMap R B (x j a)) * algebraMap R B c, ?_, ?_⟩
    · simpa only [map_mul, map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply] using hc
    · intro _
      simp
  choose b hb hz using pair
  intro f
  refine ⟨∑ i, algebraMap R B (f i) * ∏ j, b i j, ?_⟩
  funext k
  rw [AlgHom.pi_apply, map_sum, Finset.sum_eq_single k]
  · simp [map_prod, hb]
  · intro i _ hi
    rw [map_mul, map_prod, Finset.prod_eq_zero (Finset.mem_univ k) (hz i k hi), mul_zero]
  · simp

/-- The quotient by the vanishing ideal of the marks is the split algebra of values. -/
theorem split_quotient (x : Fin n → B →ₐ[R] R)
    (sep : ∀ i j, i ≠ j → ∃ b, IsUnit (x i b - x j b)) :
    Nonempty ((B ⧸ (⨅ i, RingHom.ker (x i))) ≃ₐ[R] (Fin n → R)) := by
  have he : (⨅ i, RingHom.ker (x i)) = RingHom.ker (AlgHom.pi x) := by
    ext b
    simp [RingHom.mem_ker, funext_iff]
  rw [he]
  exact ⟨Ideal.quotientKerAlgEquivOfSurjective (evaluation_surjective x sep)⟩

end SharpMordellConjecture
