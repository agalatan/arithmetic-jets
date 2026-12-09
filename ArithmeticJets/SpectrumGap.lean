-- ArithmeticJets/SpectrumGap.lean
module

public import Mathlib.Tactic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Basic.Real.Basic

/-!
# Separating roots by normalized gap products

Normalize each off-diagonal gap by the product of the two heights. The ordered
product contains both orientations of any fixed gap, giving a square on both
sides of the estimate. Zero gaps contribute one before normalization.
-/

@[expose] public section

namespace ArithmeticJets.RealSign

/-- Keeping just two opposite entries in a product of factors in the unit interval. -/
theorem opposite_entries {k : ℕ} (q : Fin k → Fin k → ℝ)
    (hq : ∀ i j, 0 ≤ q i j) (h1 : ∀ i j, q i j ≤ 1) (i j : Fin k) (hne : i ≠ j) :
    (∏ x, ∏ y, q x y) ≤ q i j * q j i := by
  let row (x : Fin k) := ∏ y, q x y
  have hp (x : Fin k) : 0 ≤ row x := Finset.prod_nonneg fun y _ ↦ hq x y
  have hr (x y : Fin k) : row x ≤ q x y := by
    unfold row
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ y)]
    exact mul_le_of_le_one_left (hq x y)
      (Finset.prod_le_one₀ (fun z _ ↦ hq x z) (fun z _ ↦ h1 x z))
  change (∏ x, row x) ≤ _
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j⟩),
    ← mul_assoc]
  refine (mul_le_of_le_one_right (mul_nonneg (hp i) (hp j)) ?_).trans
    (mul_le_mul (hr i j) (hr j i) (hp j) (hq i j))
  exact Finset.prod_le_one₀ (fun x _ ↦ hp x) (fun x _ ↦ (hr x x).trans (h1 x x))

/-- Each height occurs k-1 times as a left endpoint and k-1 times as a right endpoint. -/
theorem ordered_height_product {k : ℕ} (R : Fin k → ℝ) :
    (∏ x, ∏ y, if x = y then 1 else R x * R y) = ((∏ x, R x) ^ (k - 1)) ^ 2 := by
  let f (x y : Fin k) := if x = y then 1 else R x
  have hx (x : Fin k) : ∏ y, f x y = R x ^ (k - 1) := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ x)]
    have he : f x x = 1 := ite_eq_left rfl
    rw [he, mul_one]
    calc
      _ = ∏ _y ∈ Finset.univ.erase x, R x := by
        exact Finset.prod_congr rfl fun y hy ↦ ite_eq_right (Finset.mem_erase.mp hy).1.symm
      _ = _ := by simp [Finset.card_erase_of_mem]
  have hxy (x y : Fin k) : (if x = y then 1 else R x * R y) = f x y * f y x := by
    by_cases h : x = y
    · simp [f, h]
    · simp [f, h, Ne.symm h]
  simp_rw [hxy, Finset.prod_mul_distrib]
  rw [Finset.prod_comm (f := fun x y ↦ f y x), ← sq]
  simp_rw [hx, Finset.prod_pow]

/-- A symmetric product lower bound controls each gap relative to its endpoint heights.
Diagonal factors are normalized by one. -/
theorem relative_gap {k : ℕ} (R : Fin k → ℝ) (g : Fin k → Fin k → ℝ)
    (hR : ∀ i, 1 ≤ R i) (hg : 1 ≤ ∏ x, ∏ y, g x y)
    (hnn : ∀ x y, 0 ≤ g x y) (hsymm : ∀ x y, g x y = g y x)
    (hub : ∀ x y, g x y ≤ if x = y then 1 else R x * R y)
    (i j : Fin k) (hn : i ≠ j) :
    R i * R j ≤ (∏ x, R x) ^ (k - 1) * g i j := by
  let u (x y : Fin k) := if x = y then 1 else R x * R y
  let q (x y : Fin k) := g x y / u x y
  let L := (∏ x, R x) ^ (k - 1)
  have hu (x y : Fin k) : 1 ≤ u x y := by
    unfold u
    split
    · exact le_rfl
    · exact one_le_mul_of_one_le_of_one_le (hR x) (hR y)
  have hp (x y : Fin k) : 0 < u x y := lt_of_lt_of_le zero_lt_one (hu x y)
  have hq (x y : Fin k) : 0 ≤ q x y := div_nonneg (hnn x y) (hp x y).le
  have h1 (x y : Fin k) : q x y ≤ 1 := (div_le_one (hp x y)).mpr (hub x y)
  have hs : q j i = q i j := by
    simp only [q, u, ite_eq_right hn, ite_eq_right hn.symm, hsymm j i, mul_comm (R j) (R i)]
  have hprod : (∏ x, ∏ y, u x y) = L ^ 2 := ordered_height_product R
  have hL : 0 < L := pow_pos (Finset.prod_pos fun i _ ↦ zero_lt_one.trans_le (hR i)) _
  have hmain : 1 ≤ (q i j * L) ^ 2 := by
    have hc := opposite_entries q hq h1 i j hn
    rw [hs, ← sq] at hc
    have hdiv : (∏ x, ∏ y, g x y) / (∏ x, ∏ y, u x y) ≤ q i j ^ 2 := by
      simpa only [q, Finset.prod_div_distrib] using hc
    have hd : 0 < ∏ x, ∏ y, u x y := Finset.prod_pos fun x _ ↦
      Finset.prod_pos fun y _ ↦ hp x y
    rw [mul_pow]
    exact hg.trans (((div_le_iff₀ hd).mp hdiv).trans
      (mul_le_mul_of_nonneg_left hprod.le (sq_nonneg _)))
  have ht : 1 ≤ q i j * L := by
    nlinarith [mul_nonneg (hq i j) hL.le]
  unfold q at ht
  rw [div_mul_eq_mul_div, le_div_iff₀ (hp i j)] at ht
  rw [one_mul, mul_comm, show u i j = R i * R j from ite_eq_right hn] at ht
  exact ht

/-- A nonzero squared gap has an effective lower bound relative to the smaller square. -/
theorem spectrum_gap {k B : ℕ} (hB : 2 ≤ B) (b : Fin k → ℝ)
    (hh : (∏ i, max 1 |b i|) ≤ (B : ℝ))
    (hg : 1 ≤ ∏ i : Fin k, ∏ j : Fin k,
      (if b i ^ 2 = b j ^ 2 then 1 else |b i ^ 2 - b j ^ 2|))
    (i j : Fin k) (hij : b i ^ 2 < b j ^ 2) :
    (1 + 1 / (B : ℝ) ^ (2 * (k - 1))) * b i ^ 2 ≤ b j ^ 2 := by
  let R (x : Fin k) := (max 1 |b x|) ^ 2
  let g (x y : Fin k) := if b x ^ 2 = b y ^ 2 then 1 else |b x ^ 2 - b y ^ 2|
  have hR (x : Fin k) : 1 ≤ R x := one_le_pow₀ (le_max_left _ _)
  have he (x : Fin k) : b x ^ 2 ≤ R x := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) _
  have hn : i ≠ j := fun e ↦ hij.ne (by rw [e])
  have hub (x y : Fin k) : g x y ≤ if x = y then 1 else R x * R y := by
    by_cases h : x = y
    · simp [g, h]
    rw [ite_eq_right h]
    unfold g
    split
    · exact one_le_mul_of_one_le_of_one_le (hR x) (hR y)
    rw [abs_le]
    have hxy := (he x).trans (le_mul_of_one_le_right (sq_nonneg _) (hR y))
    have hyx := (he y).trans (le_mul_of_one_le_left (sq_nonneg _) (hR x))
    constructor <;> linarith [sq_nonneg (b x), sq_nonneg (b y)]
  have hsymm (x y : Fin k) : g x y = g y x := by
    simp only [g, eq_comm (a := b x ^ 2) (b := b y ^ 2), abs_sub_comm (b x ^ 2) (b y ^ 2)]
  have hnn (x y : Fin k) : 0 ≤ g x y := by unfold g; split <;> positivity
  have ht := relative_gap R g hR hg hnn hsymm hub i j hn
  have hprod : (∏ x, R x) ^ (k - 1) ≤ (B : ℝ) ^ (2 * (k - 1)) := by
    unfold R
    rw [Finset.prod_pow, pow_mul]
    gcongr
  have hi := ((he i).trans (le_mul_of_one_le_right (sq_nonneg _) (hR j))).trans
    (ht.trans (mul_le_mul_of_nonneg_right hprod (hnn i j)))
  unfold g at hi
  rw [ite_eq_right hij.ne, abs_of_neg (sub_neg.mpr hij), neg_sub, mul_comm] at hi
  rw [add_mul, one_mul, one_div, inv_mul_eq_div]
  exact add_le_of_le_sub_left ((div_le_iff₀ (by positivity)).mpr hi)

end ArithmeticJets.RealSign
