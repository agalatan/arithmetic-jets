-- ArithmeticJets/Flags.lean
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-! Local flag costs and disjoint paths for the three-mark arrangements. -/
@[expose] public section
namespace ArithmeticJets.Flags
open Finset

def weight (n : ℕ) (u : ℕ → ℕ) : ℕ :=
  ∑ i ∈ range (n+1), min i (u i)

theorem weight_multiples (n e : ℕ) (he : 0 < e) :
    weight n (fun i => e*i) = (n+1)*n/2 := by
  unfold weight
  have h (i : ℕ) : min i (e*i) = i := min_eq_left (by
    simpa using Nat.mul_le_mul_right i he)
  simp_rw [h]
  simpa using sum_range_id (n+1)

theorem weight_scaled (n : ℕ) (u : ℕ → ℕ) (hu : ∀ i, u i ≤ i)
    (e : ℕ) (he : 1 < e) :
    weight n (fun i => e*u i) = weight n u ↔
    ∀ i ≤ n, u i = 0 ∨ u i = i := by
  have le (i : ℕ) : min i (u i) ≤ min i (e*u i) := by
    exact min_le_min le_rfl (by nlinarith [Nat.zero_le (u i)])
  constructor
  · intro h i hi
    by_contra ht
    have hu' := hu i
    have hp : 0 < u i := by omega
    have hm : u i < e*u i := by nlinarith
    have hlt : weight n u < weight n (fun i ↦ e*u i) := by
      unfold weight
      apply sum_lt_sum (fun j _ => le j)
      exact ⟨i, mem_range.mpr (by omega), by omega⟩
    exact (ne_of_lt hlt) h.symm
  · intro h
    apply sum_congr rfl
    intro i hi
    rcases h i (by simpa using hi) with hz | heq
    · simp [hz]
    · have hge : i ≤ e*i := by nlinarith
      simp [heq, min_eq_left hge]

/-- At time x the path of a column is the highest of three constraints.
Index i is zero-based among the surviving columns. -/
def path (b i y lo x active : ℤ) : ℤ :=
  max lo (max (i-b+active) (x+y))

theorem path_step {b i y lo x a a' : ℤ}
    (h₁ : a ≤ a') (h₂ : a' ≤ a+1) :
    path b i y lo (x+1) a' - path b i y lo x a = 0 ∨
    path b i y lo (x+1) a' - path b i y lo x a = 1 := by
  unfold path
  omega

theorem path_ordered {b i j y z lo hi x a : ℤ}
    (hij : i < j) (hyz : y < z)
    (hlo : lo < hi ∨ lo ≤ i-b+a) :
    path b i y lo x a < path b j z hi x a := by
  unfold path
  omega

theorem path_B_start {b i y s : ℤ} (hy : y ≤ s) :
    path b i y 0 (-s) (b-i) = 0 := by
  unfold path
  omega

theorem path_C_start {b j y h n a : ℤ} (hy : y ≤ n) (ha : a+j ≤ h) :
    path b (b+j) y h (h-n) a = h := by
  unfold path
  omega

theorem path_end {b i y lo : ℤ} (hi : i ≤ y) (hl : lo ≤ y) :
    path b i y lo 0 b = y := by
  unfold path
  omega

theorem cubic_identity (a b : ℤ) :
    a^3 + 3*a*b*(a+b) - (a+b)^3 = -b^3 := by ring

theorem degree_seven_factor (x : ℤ) :
    (1-x)^7 + x^7 - 1 = -7*x*(1-x)*(x^2-x+1)^2 := by ring

/-- At a prime other than 3 dividing the triple, the extra unit occurs at depth two. -/
theorem cubic_counts (e : ℕ) (h : 0 < e) :
    min 2 (3*e) + min 1 e = 3 ∧
    min 2 (3*e) + min 2 e = 3 + if 2 ≤ e then 1 else 0 := by
  split <;> omega

/-- At 3 the middle coordinate already has a factor of 3 before any contact.
The first argument of each minimum is its truncation level. -/
theorem cubic_counts_three (e : ℕ) :
    min 2 (3*e) + min 1 (e+1) = (if e = 0 then 1 else 3) ∧
    min 2 (3*e) + min 2 (e+1) = (if e = 0 then 1 else 4) := by
  split <;> omega

theorem excess_zero_iff (i u e : ℕ) (hu : u ≤ i) (he : 1 < e) :
    (e-1)*i = e*u-i ↔ u = i := by
  rw [Nat.sub_mul, Nat.one_mul]
  constructor
  · intro h
    by_contra hn
    have hi : 0 < i := by omega
    have ha : i < e*i := by nlinarith
    have hb : e*u < e*i := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    omega
  · rintro rfl
    rfl
end ArithmeticJets.Flags
