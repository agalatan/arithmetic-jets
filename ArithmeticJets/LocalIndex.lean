module

public import ArithmeticJets.LocalIndex.Det
public import ArithmeticJets.LocalIndex.Inertia
public import ArithmeticJets.LocalIndex.Perm
public import ArithmeticJets.LocalIndex.Trace

/-!
# An index bound for each discriminant prime

Inertia preserves the reductions of the embedding rows. The number of distinct rows
bounds the rank of the reduced trace form. Each lost dimension contributes a factor
of the prime to the discriminant, including in the wildly ramified case.
-/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ClassGroupsAndFields.CountingFields

open scoped Classical
open NumberField Module ArithmeticJets.TraceRank
local notation "Ω" => AlgebraicClosure ℚ

/-- At every discriminant prime some automorphism acts on the embeddings with positive
index at most the valuation of the absolute discriminant. -/
theorem exists_index_le_discr (K : Type) [Field K] [NumberField K]
    {p : ℕ} (hp : p.Prime) (hd : (p : ℤ) ∣ discr K) :
    ∃ σ : Gal(Ω/ℚ),
      let τ : Equiv.Perm (K →ₐ[ℚ] Ω) := AlgEquiv.arrowCongr AlgEquiv.refl σ
      0 < (τ.cycleType.map (· - 1)).sum ∧
        (τ.cycleType.map (· - 1)).sum ≤ (discr K).natAbs.factorization p := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨Q, hQ, hQp, σ, hσ, hin⟩ := exists_inertia_on_embeddings K hp hd
  let τ : Equiv.Perm (K →ₐ[ℚ] Ω) := AlgEquiv.arrowCongr AlgEquiv.refl σ
  let f := (reducedRows K (Ideal.Quotient.mk Q)).row
  have hf : ∀ φ, f (τ φ) = f φ := by
    intro φ
    funext i
    exact Ideal.Quotient.eq.mpr (hin φ (RingOfIntegers.basis K i))
  refine ⟨σ, perm_index_pos hσ, ?_⟩
  have hrows := card_image_add_perm_index_le τ f hf
  have heq : (Set.range f).ncard = (Finset.univ.image f).card := by
    rw [← Set.ncard_coe_finset, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  have hr := trace_rank_le_mod_prime K p Q
  rw [show (Set.range (reducedRows K (Ideal.Quotient.mk Q)).row).ncard =
    (Finset.univ.image f).card from heq] at hr
  have hn : Fintype.card (K →ₐ[ℚ] Ω) ≤ Fintype.card (Free.ChooseBasisIndex ℤ (𝓞 K)) := by
    rw [← finrank_eq_card_basis (RingOfIntegers.basis K), RingOfIntegers.rank,
      ← Nat.card_eq_fintype_card]
    exact card_algHom_le_finrank ℚ K Ω
  have hv := (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr (discr_ne_zero K))).mp
    (pow_corank_dvd_det (p := p) (Algebra.traceMatrix ℤ (RingOfIntegers.basis K)))
  apply le_trans _ hv
  apply Nat.le_sub_of_add_le
  rw [Nat.add_comm]
  exact (Nat.add_le_add_right hr _).trans (hrows.trans hn)

end ClassGroupsAndFields.CountingFields
