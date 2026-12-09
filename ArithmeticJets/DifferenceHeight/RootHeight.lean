module

public import ArithmeticJets.DifferenceHeight.BaseChange
public import ArithmeticJets.DifferenceHeight.RootField
public import ArithmeticJets.DifferenceHeight.RootRange

/-!
# The normalized difference height of a polynomial's roots

Compare two full factorizations by embedding both fields over the base
into one number field. No ordering, distinctness or normality is required.
-/

@[expose] public section

set_option autoImplicit false

namespace ArithmeticJets.DifferenceHeight

open Polynomial Module

variable {F K L M ι κ : Type} [Field F] [NumberField F] [Field K] [NumberField K]
  [Field L] [NumberField L] [Field M] [NumberField M] [Algebra F K] [Algebra F L]
  [Algebra F M] [Fintype ι] [Fintype κ]

/-- The extension formula along an arbitrary embedding over the base field. -/
theorem normalized_height_embedding (u : K →ₐ[F] M) (x : ι → K) :
    height (fun i ↦ u (x i)) / finrank F M = height x / finrank F K := by
  let : Algebra K M := u.toRingHom.toAlgebra
  have : IsScalarTower F K M := IsScalarTower.of_algebraMap_eq fun a ↦ (u.commutes a).symm
  exact normalized_height_map (L := M) F x

/-- Two full factorizations over arbitrary number fields give the same normalized height. -/
theorem normalized_height_eq_of_factorizations (f : F[X]) (x : ι → K) (y : κ → L)
    (hx : f.map (algebraMap F K) = ∏ i, (X - C (x i)))
    (hy : f.map (algebraMap F L) = ∏ j, (X - C (y j))) :
    height x / finrank F K = height y / finrank F L := by
  obtain ⟨M, _, _, _, ⟨u⟩, ⟨v⟩⟩ := common_number_field F K L
  have he := (map_factorization u f x hx).symm.trans (map_factorization v f y hy)
  rw [← normalized_height_embedding u x, ← normalized_height_embedding v y,
    height_eq_of_prod_eq (fun i ↦ u (x i)) (fun j ↦ v (y j)) he]

end ArithmeticJets.DifferenceHeight
