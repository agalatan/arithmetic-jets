-- ArithmeticJets/OrderTwoLists.lean
module

public import ArithmeticJets.SkolemPositivity
public import ArithmeticJets.OrderTwoAlgorithm

/-! # The two positivity decisions on the original list encoding -/

@[expose] public section
namespace ArithmeticJets.OrderTwo

open SkolemPositivity.Arithmetic.Roth.Subspace SkolemPositivity.Arithmetic.Roth.Positivity

/-- Order one embeds by squaring the coefficient. At order zero the sequence is zero. -/
theorem positivityOrderTwo_of_test
    (ht : ∀ (a b : ℤ), a ≠ 0 → ∀ x : ℕ → ℤ,
      (∀ n, x (n + 2) = a * x n + b * x (n + 1)) →
      ((test false a b (x 0) (x 1) = true ↔ ∀ n, 0 ≤ x n) ∧
        (test true a b (x 0) (x 1) = true ↔ ∀ᶠ n in Filter.atTop, 0 ≤ x n))) :
    ∃ f g : List ℤ × List ℤ → Bool, Computable f ∧ Computable g ∧
      ∀ a init : List ℤ, IsRecList a init → a.length ≤ 2 →
        (f (a, init) = true ↔ ∀ m, 0 ≤ listRecurrence a init m) ∧
          (g (a, init) = true ↔ ∀ᶠ m in Filter.atTop, 0 ≤ listRecurrence a init m) := by
  refine ⟨algorithm false, algorithm true, (algorithm_primrec false).to_comp,
    (algorithm_primrec true).to_comp, ?_⟩
  intro a init ha hlen
  have hi := ha.1
  rcases a with _ | ⟨c, _ | ⟨b, a⟩⟩
  · have hz (n : ℕ) : listRecurrence [] init n = 0 := by
      simpa using list_linear [] init hi n
    simp [algorithm, hz]
  · rcases init with _ | ⟨u, _ | ⟨v, w⟩⟩ <;> simp at hi
    have hc : c ≠ 0 := first_coeff ha.2 ⟨0, by simp⟩ rfl
    let x := listRecurrence [c] [u]
    have h1 (n : ℕ) : x (n + 1) = c * x n := by
      simpa [Fin.sum_univ_one, x] using list_linear [c] [u] rfl n
    have h2 (n : ℕ) : x (n + 2) = c * c * x n + 0 * x (n + 1) := by
      rw [h1 (n + 1), h1 n, mul_assoc, zero_mul, add_zero]
    have h := ht (c * c) 0 (mul_ne_zero hc hc) x h2
    rw [h1 0] at h
    exact h
  · have he : a = [] := by simpa using hlen
    subst a
    rcases init with _ | ⟨u, _ | ⟨v, w⟩⟩ <;> simp at hi
    have hw : w = [] := by simpa using hi
    subst w
    have hc : c ≠ 0 := first_coeff ha.2 ⟨0, by simp⟩ rfl
    apply ht c b hc (listRecurrence [c, b] [u, v])
    intro n
    simpa [Fin.sum_univ_two] using list_linear [c, b] [u, v] rfl n

end ArithmeticJets.OrderTwo
