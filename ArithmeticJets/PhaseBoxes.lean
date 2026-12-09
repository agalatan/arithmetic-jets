-- ArithmeticJets/PhaseBoxes.lean
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic

/-!
# Finite sets of phase products with small translation loss

The box records distinct values, so all multiplicative coincidences are retained.
At a step of small relative growth each generator sends only a small fraction
of the current box outside it.
-/

@[expose] public section
noncomputable section
namespace ArithmeticJets.PhaseBox

open scoped Classical
open Finset

variable {k : ℕ}

def box (q : Fin k → ℂ) (j : ℕ) : Finset ℂ :=
  univ.image (fun a : Fin k → Fin (j + 1) ↦ ∏ i, q i ^ (a i : ℕ))

theorem mem_box {q : Fin k → ℂ} {j : ℕ} {x : ℂ} :
    x ∈ box q j ↔ ∃ a : Fin k → ℕ, (∀ i, a i ≤ j) ∧ (∏ i, q i ^ a i) = x := by
  constructor
  · intro hx
    obtain ⟨a, _, he⟩ := mem_image.mp hx
    exact ⟨fun i ↦ a i, fun i ↦ Nat.le_of_lt_succ (a i).isLt, he⟩
  · rintro ⟨a, ha, he⟩
    exact mem_image.mpr ⟨fun i ↦ ⟨a i, Nat.lt_succ_of_le (ha i)⟩, mem_univ _, he⟩

theorem box_mono (q : Fin k → ℂ) : Monotone (box q) := by
  intro i j hij x hx
  obtain ⟨a, ha, he⟩ := mem_box.mp hx
  exact mem_box.mpr ⟨a, fun l ↦ (ha l).trans hij, he⟩

theorem box_unit {q : Fin k → ℂ} (hq : ∀ i, ‖q i‖ = 1) {j : ℕ} {x : ℂ}
    (hx : x ∈ box q j) : ‖x‖ = 1 := by
  obtain ⟨a, _, rfl⟩ := mem_box.mp hx
  simp [norm_prod, norm_pow, hq]

theorem box_nonempty (q : Fin k → ℂ) (j : ℕ) : (box q j).Nonempty :=
  ⟨1, mem_box.mpr ⟨fun _ ↦ 0, fun _ ↦ Nat.zero_le _, by simp⟩⟩

theorem box_card (q : Fin k → ℂ) (j : ℕ) : (box q j).card ≤ (j + 1) ^ k := by
  apply card_image_le.trans
  simp

theorem mul_mem_box {q : Fin k → ℂ} {j : ℕ} {x : ℂ} (hx : x ∈ box q j) (i : Fin k) :
    q i * x ∈ box q (j + 1) := by
  obtain ⟨a, ha, rfl⟩ := mem_box.mp hx
  refine mem_box.mpr ⟨fun l ↦ (if l = i then 1 else 0) + a l, fun l ↦ ?_, ?_⟩
  · have := ha l
    dsimp only
    split <;> omega
  · simp_rw [pow_add, prod_mul_distrib]
    simp

/-- Every product lost by translation injects into the newly added layer. -/
theorem box_loss (q : Fin k → ℂ) (hq : ∀ i, ‖q i‖ = 1) (j : ℕ) (i : Fin k) :
    ((box q j).card : ℝ) - (((box q j).filter fun x ↦ q i * x ∈ box q j).card : ℝ) ≤
      ((box q (j + 1)).card : ℝ) - (box q j).card := by
  let A := box q j
  let T := A.filter fun x ↦ q i * x ∈ A
  have hn : q i ≠ 0 := norm_ne_zero_iff.mp (by rw [hq]; norm_num)
  have hc : (A \ T).card ≤ (box q (j + 1) \ A).card := by
    refine card_le_card_of_injOn (q i * ·) ?_ (mul_right_injective₀ hn).injOn
    intro x hx
    obtain ⟨hu, ht⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨mul_mem_box hu i, fun h ↦ ht (mem_filter.mpr ⟨hu, h⟩)⟩
  have ht : T ⊆ A := filter_subset _ _
  have hs : A ⊆ box q (j + 1) := box_mono q (Nat.le_succ j)
  rw [card_sdiff_of_subset ht, card_sdiff_of_subset hs] at hc
  have hr : ((A.card - T.card : ℕ) : ℝ) ≤ (((box q (j + 1)).card - A.card : ℕ) : ℝ) :=
    by exact_mod_cast hc
  rwa [Nat.cast_sub (card_le_card ht), Nat.cast_sub (card_le_card hs)] at hr

/-- Polynomial growth forces a common box with small loss for every generator. -/
theorem box_exists {J : ℕ} (q : Fin k → ℂ) (hq : ∀ i, ‖q i‖ = 1) {ε : ℝ} (he : 0 < ε)
    (hg : ((J : ℝ) + 1) ^ k < (1 + ε) ^ J) :
    ∃ j < J, ∀ i, ((box q j).card : ℝ) -
      (((box q j).filter fun x ↦ q i * x ∈ box q j).card : ℝ) ≤ ε * (box q j).card := by
  by_contra! h
  have bound (j : ℕ) (hj : j ≤ J) : (1 + ε) ^ j ≤ ((box q j).card : ℝ) := by
    induction j with
    | zero =>
      rw [pow_zero]
      exact_mod_cast (box_nonempty q 0).card_pos
    | succ j ih =>
      obtain ⟨i, hi⟩ := h j hj
      rw [pow_succ']
      refine (mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity)).trans ?_
      linarith [hi.trans_le (box_loss q hq j i)]
  exact hg.not_ge ((bound J le_rfl).trans (by exact_mod_cast box_card q J))

end ArithmeticJets.PhaseBox
