-- ArithmeticJets/KernelSquarefree.lean
module

public import ArithmeticJets
public import Mathlib.Data.Nat.Squarefree

/-! # An elementary lower bound on the number of squarefree integers -/

@[expose] public section
namespace ArithmeticJets.Kernel

open Finset

/-- Pair the factors on either side of each odd integer to telescope the estimate. -/
theorem odd_square_budget (N : ℕ) :
    4 * (∑ k ∈ Icc 1 N, N / (2 * k + 1) ^ 2) ≤ N := by
  by_cases hN : N = 0
  · simp [hN]
  let f (k : ℕ) : ℝ := -(N : ℝ) / (4 * k)
  have h : (∑ k ∈ Icc 1 N, ((N / (2 * k + 1) ^ 2 : ℕ) : ℝ)) ≤ (N : ℝ) / 4 := by
    calc
      _ ≤ ∑ k ∈ Icc 1 N, (f (k + 1) - f k) := by
        refine sum_le_sum fun k hk ↦ Nat.cast_div_le.trans ?_
        have hk0 : 0 < (k : ℝ) := by exact_mod_cast (mem_Icc.mp hk).1
        unfold f
        push_cast
        field_simp
        linarith [Nat.cast_nonneg (α := ℝ) N]
      _ ≤ _ := by
        rw [sum_Icc_sub (by omega : 1 ≤ N)]
        have hn : f (N + 1) ≤ 0 := by
          unfold f
          exact div_nonpos_of_nonpos_of_nonneg (by simp) (by positivity)
        rw [show f 1 = -(N : ℝ) / 4 by simp [f]]
        linarith
  have hp := (le_div_iff₀' (by norm_num : (0 : ℝ) < 4)).mp h
  exact_mod_cast hp

/-- At least half the positive integers through any cutoff are squarefree. -/
theorem squarefree_count (N : ℕ) :
    N ≤ 2 * ((Icc 1 N).filter Squarefree).card := by
  let M (d : ℕ) := (range N.succ).filter (fun n ↦ n ≠ 0 ∧ d ∣ n)
  have hsub : (Icc 1 N).filter (fun n ↦ ¬ Squarefree n) ⊆
      M 4 ∪ (Icc 1 N).biUnion (fun k ↦ M ((2 * k + 1) ^ 2)) := by
    intro n hn
    obtain ⟨hn, hsq⟩ := mem_filter.mp hn
    obtain ⟨hn1, hnN⟩ := mem_Icc.mp hn
    rw [Nat.squarefree_iff_prime_squarefree] at hsq
    push Not at hsq
    obtain ⟨p, hp, hpn⟩ := hsq
    have hm : ∀ d : ℕ, d ∣ n → n ∈ M d :=
      fun d hd ↦ mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, hd⟩
    rw [mem_union]
    rcases hp.eq_two_or_odd' with rfl | ⟨k, rfl⟩
    · exact Or.inl (hm 4 hpn)
    · have hle := Nat.le_of_dvd hn1 ((dvd_mul_right _ _).trans hpn)
      have := hp.two_le
      exact Or.inr (mem_biUnion.mpr
        ⟨k, mem_Icc.mpr (by omega), hm _ (by rw [sq]; exact hpn)⟩)
  have hbad := (card_le_card hsub).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  simp only [M, Nat.card_multiples'] at hbad
  have htotal := card_filter_add_card_filter_not (s := Icc 1 N) Squarefree
  rw [Nat.card_Icc] at htotal
  have := odd_square_budget N
  omega

end ArithmeticJets.Kernel
