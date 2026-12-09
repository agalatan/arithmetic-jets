module

public import ArithmeticJets.DifferenceHeight.GaloisDegree
public import ArithmeticJets.DifferenceHeight.RootHeight
public import ArithmeticJets.DifferenceHeight.RootList

/-!
# A factorial degree bound for testing root heights

The field containing a given tuple of roots can be arbitrarily large. Replace
it by the splitting field, preserving the length and the normalized height.
For a separable polynomial its Galois group acts faithfully on the roots.
-/

@[expose] public section

set_option autoImplicit false

namespace ArithmeticJets.DifferenceHeight

open Polynomial Module

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {n : ℕ} {f : F[X]}

/-- A full factorization descends in height to a field of degree dividing the factorial. -/
theorem exists_factorization_of_degree_dvd (hs : f.Separable) (x : Fin n → E)
    (hx : f.map (algebraMap F E) = ∏ i, (X - C (x i))) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : Algebra F K) (y : Fin n → K),
      finrank F K ∣ n.factorial ∧
      f.map (algebraMap F K) = ∏ i, (X - C (y i)) ∧
      height x / finrank F E = height y / finrank F K := by
  have hm : f.Monic := by
    apply monic_of_injective (algebraMap F E).injective
    rw [hx]
    exact monic_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (x i)
  have hn : f.natDegree = n := by
    rw [← hm.natDegree_map (algebraMap F E), hx,
      natDegree_prod_of_monic _ _ (fun i _ ↦ monic_X_sub_C (x i))]
    simp
  let K := f.SplittingField
  let : NumberField K := NumberField.of_module_finite F K
  obtain ⟨y, hy⟩ := exists_root_list (hm.map (algebraMap F K)) (SplittingField.splits f)
    ((hm.natDegree_map (algebraMap F K)).trans hn)
  refine ⟨K, inferInstance, inferInstance, inferInstance, y, ?_, hy,
    normalized_height_eq_of_factorizations f x y hx hy⟩
  rw [← hn]
  exact splitting_degree_dvd_factorial hs

/-- A bound for the restricted extension degrees is equivalent to the unrestricted estimate. -/
theorem root_height_bound_iff_degree_dvd (hs : f.Separable) (n : ℕ) (B : ℝ) :
    (∀ (E : Type) [Field E] [NumberField E] [Algebra F E] (x : Fin n → E),
      f.map (algebraMap F E) = ∏ i, (X - C (x i)) → height x / finrank F E ≤ B) ↔
    (∀ (E : Type) [Field E] [NumberField E] [Algebra F E] (x : Fin n → E),
      finrank F E ∣ n.factorial →
      f.map (algebraMap F E) = ∏ i, (X - C (x i)) → height x / finrank F E ≤ B) := by
  constructor
  · intro h E _ _ _ x _ hx
    exact h E x hx
  · intro h E _ _ _ x hx
    obtain ⟨K, _, _, _, y, hd, hy, he⟩ := exists_factorization_of_degree_dvd hs x hx
    exact he.trans_le (h K y hd hy)

end ArithmeticJets.DifferenceHeight
