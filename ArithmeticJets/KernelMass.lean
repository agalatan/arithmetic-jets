-- ArithmeticJets/KernelMass.lean
module

public import ArithmeticJets

/-! # A positive discrete functional on quadratic ramps -/

@[expose] public section
noncomputable section
namespace ArithmeticJets.Kernel

open Finset Filter Topology

def ramp (k n : ℕ) : ℝ := if k ≤ n then (n : ℝ) ^ 2 - (k : ℝ) ^ 2 else 0

def rampSum (d n : ℕ) : ℝ :=
  ∑ j ∈ Icc 1 (n / d), ((n : ℝ) ^ 2 - ((d : ℝ) * j) ^ 2)

def gap (s : Finset ℕ) (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  ramp 1 n - ∑ d ∈ s, a d * rampSum d n

def left (n : ℕ) : ℝ :=
  (3 * (n : ℝ) + 1) / (3 * (n : ℝ) ^ 3 * (n + 1) * (2 * n + 1))

def right (n : ℕ) : ℝ :=
  (3 * (n : ℝ) + 2) / (3 * (n : ℝ) * (n + 1) ^ 3 * (2 * n + 1))

def mass (N : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ n ∈ Ico 1 N, (left n * f n + right n * f (n + 1))

def knotWeight (n : ℕ) : ℝ :=
  4 / (((n : ℝ) ^ 2 - 1) * (4 * (n : ℝ) ^ 2 - 1))

/-- At each interior knot, the two adjacent cells contribute complementary pieces. -/
theorem knotWeight_eq {n : ℕ} (hn : 2 ≤ n) : knotWeight n = left n + right (n - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [knotWeight, left, right, show 2 + k - 1 = k + 1 by omega]
  push_cast
  have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
  have h₁ : 0 < (2 + (k : ℝ)) ^ 2 - 1 := by nlinarith
  have h₂ : 0 < 4 * (2 + (k : ℝ)) ^ 2 - 1 := by nlinarith
  field_simp
  ring

/-- Every finite set of interior knots contributes a lower bound when all values
are nonnegative. The selected knots may be adjacent. -/
theorem sum_knots_le_mass {f : ℕ → ℝ} {P : Finset ℕ} {N : ℕ}
    (hf : ∀ n : ℕ, 1 ≤ n → 0 ≤ f n) (hP : ∀ n ∈ P, 2 ≤ n ∧ n < N) :
    (∑ n ∈ P, knotWeight n * f n) ≤ mass N f := by
  have hleft : P ⊆ Ico 1 N := by
    intro n hn
    obtain ⟨hl, hu⟩ := hP n hn
    exact mem_Ico.mpr ⟨by omega, hu⟩
  have hright : P.image (fun n ↦ n - 1) ⊆ Ico 1 N := by
    intro n hn
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hn
    have := hP m hm
    rw [mem_Ico]
    omega
  have hinj : Set.InjOn (fun n : ℕ ↦ n - 1) ↑P := by
    intro i hi j hj hij
    have := hP i hi
    have := hP j hj
    dsimp at hij
    omega
  calc
    _ = (∑ n ∈ P, left n * f n) +
        ∑ n ∈ P.image (fun n ↦ n - 1), right n * f (n + 1) := by
      rw [sum_image hinj, ← sum_add_distrib]
      refine sum_congr rfl fun n hn ↦ ?_
      have hl := (hP n hn).1
      rw [knotWeight_eq hl, add_mul, Nat.sub_add_cancel (by omega : 1 ≤ n)]
    _ ≤ _ := by
      rw [mass, sum_add_distrib]
      refine add_le_add (sum_le_sum_of_subset_of_nonneg hleft ?_)
        (sum_le_sum_of_subset_of_nonneg hright ?_)
      · intro n hn _
        exact mul_nonneg (by unfold left; positivity) (hf n (mem_Ico.mp hn).1)
      · intro n _ _
        exact mul_nonneg (by unfold right; positivity) (hf (n + 1) (by omega))

/-- The gap functional distributes over the signed combination of dilates. -/
theorem mass_gap (N : ℕ) (s : Finset ℕ) (a : ℕ → ℝ) :
    mass N (gap s a) = mass N (ramp 1) - ∑ d ∈ s, a d * mass N (rampSum d) := by
  simp only [mass, gap, mul_sum]
  rw [sum_comm (s := s), ← sum_sub_distrib]
  refine sum_congr rfl fun n _ ↦ ?_
  simp only [mul_sub, mul_sum, mul_add, sum_add_distrib, mul_left_comm (a _)]
  ring

/-- Adding the missing weight of the terminal knot gives the complete finite sum. -/
theorem mass_add_endpoint {f : ℕ → ℝ} (h1 : f 1 = 0) {N : ℕ} (hN : 1 ≤ N) :
    mass N f + left N * f N = ∑ n ∈ Ico 2 (N + 1), knotWeight n * f n := by
  induction N, hN using Nat.le_induction with
  | base => simp [mass, h1]
  | succ N hN ih =>
    unfold mass at ih ⊢
    rw [sum_Ico_succ_top hN, sum_Ico_succ_top (show 2 ≤ N + 1 by omega), ← ih,
      knotWeight_eq (show 2 ≤ N + 1 by omega), Nat.add_sub_cancel]
    ring

/-- A limit along the multiples of any positive integer accounts for every knot.
The two inequalities use only positivity and the exact boundary correction. -/
theorem hasSum_knots {f : ℕ → ℝ} {L : ℕ} {x : ℝ}
    (hf : ∀ n : ℕ, 1 ≤ n → 0 ≤ f n) (h1 : f 1 = 0) (hL : 0 < L)
    (hx : Tendsto (fun m : ℕ ↦ mass (L * m) f) atTop (𝓝 x)) :
    HasSum (fun n : ℕ ↦ if 2 ≤ n then knotWeight n * f n else 0) x := by
  refine hasSum_of_isLUB_of_nonneg x ?_ ⟨?_, ?_⟩
  · intro n
    split
    · rename_i hn
      rw [knotWeight_eq hn]
      exact mul_nonneg (by unfold left right; positivity) (hf n (by omega))
    · exact le_rfl
  · rintro _ ⟨P, rfl⟩
    refine ge_of_tendsto hx ?_
    filter_upwards [eventually_gt_atTop (P.sup id)] with m hm
    rw [← sum_filter]
    refine sum_knots_le_mass hf fun n hn ↦ ?_
    obtain ⟨hn, hn'⟩ := mem_filter.mp hn
    exact ⟨hn', (lt_of_le_of_lt (le_sup (f := id) hn) hm).trans_le
      (Nat.le_mul_of_pos_left m hL)⟩
  · intro y hy
    refine le_of_tendsto hx ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hN := hm.trans (Nat.le_mul_of_pos_left m hL)
    refine le_trans (le_add_of_nonneg_right
      (mul_nonneg (by unfold left; positivity : 0 ≤ left (L * m)) (hf _ hN))) ?_
    rw [mass_add_endpoint h1 hN]
    apply hy
    refine ⟨Ico 2 (L * m + 1), sum_congr rfl fun n hn ↦ ?_⟩
    exact ite_eq_left (mem_Ico.mp hn).1

end ArithmeticJets.Kernel
end
