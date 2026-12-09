-- ArithmeticJets/Interpolation/Grid.lean
module

public import ArithmeticJets.Interpolation.Primary
public import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Consecutive sites and the Mahler modulus

On a grid the increasing order is greedy simultaneously at all primes. The Newton
factorial contributes v_p(j!) and the order-m jet lattice removes (log_p j - m)₊.
-/

@[expose] public section

namespace ArithmeticJets.Interpolation

open Finset AddCommGroup

variable {p m j n : ℕ}

def grid (n : ℕ) : Finset ℤ := (range n).image Nat.cast

theorem grid_succ (j : ℕ) : grid (j + 1) = insert (j : ℤ) (grid j) := by
  rw [grid, range_add_one, image_insert, grid]

theorem grid_mem (n j : ℕ) : (j : ℤ) ∈ grid n ↔ j < n := by
  simp [grid]

/-- Every gap to a previous grid point divides the LCM times the binomial value.
Expand at that point. Each nonconstant term has its own small denominator. -/
theorem gap_dvd_choose {b : ℕ} (hb : b < j) (hn : j ≤ n) :
    n - b ∣ Nat.lcmUpto j * n.choose j := by
  have he : n.choose j = ((n - b) + b).choose j := by rw [Nat.sub_add_cancel (by omega)]
  rw [he, Nat.add_choose_eq, mul_sum]
  apply Finset.dvd_sum
  rintro ⟨k, l⟩ hkl
  change n - b ∣ Nat.lcmUpto j * ((n - b).choose k * b.choose l)
  have hk : k + l = j := mem_antidiagonal.mp hkl
  cases k with
  | zero =>
    rw [zero_add] at hk
    simp [hk, Nat.choose_eq_zero_of_lt hb]
  | succ k =>
    have hd : k + 1 ∣ Nat.lcmUpto j := by
      have hmem : k + 1 ∈ Icc 1 j := mem_Icc.mpr ⟨by omega, by omega⟩
      exact Finset.dvd_lcm hmem
    have hc : n - b ∣ (k + 1) * (n - b).choose (k + 1) := by
      obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (show n - b ≠ 0 by omega)
      rw [hr, mul_comm, ← Nat.add_one_mul_choose_eq]
      exact dvd_mul_right _ _
    rw [← mul_assoc]
    exact dvd_mul_of_dvd_left (hc.trans (mul_dvd_mul_right hd _)) _

theorem grid_column (hn : j ≤ n) : column (grid j) n = (j.factorial * n.choose j : ℕ) := by
  rw [column, grid, prod_image (Nat.cast_injective (R := ℤ)).injOn,
    ← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  exact prod_congr rfl fun i hi ↦ (Nat.cast_sub ((mem_range.mp hi).le.trans hn)).symm

theorem grid_weight [hp : Fact p.Prime] (hn : j ≤ n) :
    weight p (grid j) n = j.factorial.factorization p + (n.choose j).factorization p := by
  have hne : (n : ℤ) ∉ grid j := fun h ↦ hn.not_gt ((grid_mem _ _).mp h)
  rw [← column_val hne, grid_column hn, padicValInt, Int.natAbs_natCast,
    ← Nat.factorization_def _ hp.out, Nat.factorization_mul (Nat.factorial_ne_zero _)
      (Nat.choose_ne_zero hn), Finsupp.add_apply]

theorem grid_forced_le (hp : p.Prime) (m : ℕ) (hn : j ≤ n) :
    forced p m (grid j) n ≤ (Nat.log p j - m) + (n.choose j).factorization p := by
  apply Finset.sup_le
  intro b hb
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hb
  have hi' := mem_range.mp hi
  have hd := (Nat.factorization_le_iff_dvd (show n - i ≠ 0 by omega)
    (mul_ne_zero (Nat.lcmUpto_ne_zero j) (Nat.choose_ne_zero hn))).mpr (gap_dvd_choose hi' hn) p
  rw [Nat.factorization_mul (Nat.lcmUpto_ne_zero _) (Nat.choose_ne_zero hn),
    Finsupp.add_apply, Nat.factorization_lcmUpto _ hp] at hd
  rw [← Nat.cast_sub (hi'.le.trans hn), padicValInt, Int.natAbs_natCast,
    ← Nat.factorization_def _ hp]
  omega

theorem grid_forced (hp : p.Prime) (m j : ℕ) :
    forced p m (grid j) j = Nat.log p j - m := by
  apply le_antisymm
  · simpa using grid_forced_le hp m (le_refl j)
  by_cases hj : j = 0
  · simp [hj]
  let r := Nat.log p j
  have hl : p ^ r ≤ j := Nat.pow_log_le_self _ hj
  have hpos : 0 < p ^ r := pow_pos hp.pos _
  have hb : ((j - p ^ r : ℕ) : ℤ) ∈ grid j := (grid_mem _ _).mpr (by omega)
  apply le_trans _ (Finset.le_sup (f := fun b ↦ padicValInt p ((j : ℤ) - b) - m) hb)
  have he : (j : ℤ) - (↑(j - p ^ r) : ℤ) = ↑(p ^ r : ℕ) := by omega
  rw [he, padicValInt, Int.natAbs_natCast, ← Nat.factorization_def _ hp,
    hp.factorization_pow, Finsupp.single_eq_same]

/-- Valuations of the Smith factors j! divided by the order-m Mahler moduli. -/
def gridCost (p m j : ℕ) : ℕ := j.factorial.factorization p - (Nat.log p j - m)

theorem grid_cost [hp : Fact p.Prime] (m j : ℕ) :
    cost p m (grid j) j = gridCost p m j := by
  rw [cost, grid_weight le_rfl, grid_forced hp.out]
  simp [gridCost]

theorem grid_pivot [hp : Fact p.Prime] (m : ℕ) (hj : j < n) :
    Pivot p m (grid n) (grid j) j := by
  refine ⟨(grid_mem _ _).mpr hj, by simp [grid_mem], ?_⟩
  intro x hx hn
  obtain ⟨i, _, rfl⟩ := mem_image.mp hx
  have hi : j ≤ i := le_of_not_gt (fun h ↦ hn ((grid_mem _ _).mpr h))
  have := grid_forced_le hp.out m hi
  rw [grid_cost m j, gridCost, cost, grid_weight hi]
  omega

theorem grid_run [Fact p.Prime] (m j n : ℕ) :
    Greedy p m (grid (j + n)) (grid j) ((List.range' j n).map (gridCost p m)) := by
  induction n generalizing j with
  | zero => simp only [add_zero, List.range'_zero, List.map_nil]; exact .done (by rfl)
  | succ n ih =>
    rw [List.range'_succ, List.map_cons, ← grid_cost]
    apply Greedy.next (grid_pivot m (by omega))
    rw [← grid_succ, show j + n.succ = j + 1 + n by omega]
    exact ih (j + 1)

/-- The grid specialization has a simultaneous ordering and a closed formula. -/
theorem grid_smith [Fact p.Prime] (m n : ℕ) :
    Nonempty (primaryComponent (Obstruction m (grid n)) p ≃+
      Blocks p ((List.range n).map (gridCost p m))) := by
  apply primary_smith
  simpa [List.range'_eq_map_range, grid] using grid_run (p := p) m 0 n

end ArithmeticJets.Interpolation
