module

public import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Algebra.BigOperators.Fin

/-!
# Listing the roots of a split monic polynomial

Enumerating the root multiset preserves multiplicities and gives exactly
one linear factor per degree, including the empty product in degree zero.
-/

@[expose] public section

set_option autoImplicit false

namespace ArithmeticJets.DifferenceHeight

open Polynomial

/-- A split monic polynomial admits a factorization indexed by its degree. -/
theorem exists_root_list {K : Type} [Field K] {f : K[X]} {n : ℕ}
    (hm : f.Monic) (hs : f.Splits) (hn : f.natDegree = n) :
    ∃ x : Fin n → K, f = ∏ i, (X - C (x i)) := by
  rw [← hn, hs.natDegree_eq_card_roots, ← Multiset.length_toList]
  refine ⟨f.roots.toList.get, (hs.eq_prod_roots_of_monic hm).trans ?_⟩
  exact (Multiset.prod_map_toList f.roots (fun a ↦ X - C a)).symm.trans
    (Fin.prod_univ_fun_getElem f.roots.toList (fun a ↦ X - C a)).symm

end ArithmeticJets.DifferenceHeight
