module

public import ArithmeticJets.FueterGaps
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith

/-!
# Centers of proportional odd-power collisions

The difference across an interval of fixed length is strictly convex in its center.
Splitting a triple interval into thirds gives two strict bounds on the second center.
-/

@[expose] public section

namespace ArithmeticJets.FueterPolya

/-- Difference of powers across an interval of radius t and center x. -/
noncomputable def centeredGap (n : ℕ) (t x : ℝ) : ℝ := (x + t) ^ n - (x - t) ^ n

theorem centeredGap_even {n : ℕ} (ho : Odd n) (t x : ℝ) :
    centeredGap n t (-x) = centeredGap n t x := by
  unfold centeredGap
  rw [show -x + t = -(x - t) by ring, show -x - t = -(x + t) by ring, ho.neg_pow, ho.neg_pow]
  ring

theorem centeredGap_deriv (n : ℕ) (t : ℝ) :
    deriv (centeredGap n t) = fun x ↦ (n : ℝ) * centeredGap (n - 1) t x := by
  funext x
  have ha := ((hasDerivAt_id' x).add_const t).pow n
  have hb := ((hasDerivAt_id' x).sub_const t).pow n
  have h := (ha.sub hb).deriv
  simp only [mul_one] at h
  rw [show centeredGap n t =
    ((fun x : ℝ ↦ x + t) ^ n - (fun x : ℝ ↦ x - t) ^ n) by rfl, h]
  unfold centeredGap
  ring

theorem centeredGap_strict {n : ℕ} (ho : Odd n) (hn : 3 ≤ n) {t : ℝ} (ht : 0 < t) :
    StrictConvexOn ℝ Set.univ (centeredGap n t) := by
  apply StrictMono.strictConvexOn_univ_of_deriv (by unfold centeredGap; fun_prop)
  rw [centeredGap_deriv]
  have ho' : Odd (n - 1 - 1) := by
    rw [Nat.sub_sub, Nat.odd_sub (by omega)]
    exact iff_of_true ho ⟨1, rfl⟩
  have hm : StrictMono (centeredGap (n - 1) t) := by
    apply strictMono_of_deriv_pos
    rw [centeredGap_deriv]
    intro x
    exact mul_pos (by exact_mod_cast (show 0 < n - 1 by omega))
      (sub_pos.mpr (ho'.pow_lt_pow.mpr (by linarith)))
  exact fun _ _ h ↦ mul_lt_mul_of_pos_left (hm h) (by positivity)

/-- An even strictly convex function increases strictly with distance from the origin. -/
theorem even_strict_center {f : ℝ → ℝ} (hf : StrictConvexOn ℝ Set.univ f)
    (he : ∀ x, f (-x) = f x) {x y : ℝ} (h : |x| < |y|) : f x < f y := by
  have hx := abs_lt.mp h
  have hseg : x ∈ openSegment ℝ (-|y|) |y| := Ioo_subset_openSegment hx
  have hy : f |y| = f y := by
    rcases le_total 0 y with h₀ | h₀
    · rw [abs_of_nonneg h₀]
    · rw [abs_of_nonpos h₀, he]
  simpa only [he, hy, max_self] using
    hf.lt_on_openSegment (Set.mem_univ _) (Set.mem_univ _) (hx.1.trans hx.2).ne hseg

theorem even_center_mono {f : ℝ → ℝ} (hf : StrictConvexOn ℝ Set.univ f)
    (he : ∀ x, f (-x) = f x) {x y : ℝ} (h : |x| ≤ |y|) : f x ≤ f y := by
  rcases h.eq_or_lt with h | h
  · rcases abs_eq_abs.mp h with h | h
    · rw [h]
    · rw [h, he]
  exact (even_strict_center hf he h).le

/-- A three-term average of an even strictly convex function lies strictly between
the central value and the value at the furthest endpoint. -/
theorem center_average {f : ℝ → ℝ} (hf : StrictConvexOn ℝ Set.univ f)
    (he : ∀ x, f (-x) = f x) {x y s : ℝ} (hs : 0 < s)
    (h : f (x - s) + f x + f (x + s) = 3 * f y) :
    |x| < |y| ∧ |y| < |x| + s := by
  have hm := hf.2 (Set.mem_univ (x - s)) (Set.mem_univ (x + s))
    (by linarith) (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num)
    (by norm_num)
  simp only [smul_eq_mul] at hm
  rw [show 1 / 2 * (x - s) + 1 / 2 * (x + s) = x by ring] at hm
  have hxy : f x < f y := by linarith
  constructor
  · exact lt_of_not_ge fun hge ↦ hxy.not_ge (even_center_mono hf he hge)
  · by_contra! hge
    have hl := even_center_mono hf he (y := y) ((abs_sub x s).trans (by rwa [abs_of_pos hs]))
    have hr := even_center_mono hf he (y := y) ((abs_add_le x s).trans (by rwa [abs_of_pos hs]))
    linarith

/-- The gap of the absolute doubled centers lies strictly between zero and twice
the length of the short interval. -/
theorem proportional_centers {n : ℕ} (ho : Odd n) (hn : 3 ≤ n) {a b c d : ℝ}
    (he : a ^ n - c ^ n = 3 * (d ^ n - b ^ n)) (hl : a - c = 3 * (d - b)) (hd : d ≠ b) :
    |a + c| < |d + b| ∧ |d + b| < |a + c| + 2 * |d - b| := by
  wlog h : b < d generalizing a b c d
  · rw [add_comm a c, add_comm d b, abs_sub_comm]
    exact this (a := c) (c := a) (b := d) (d := b) (by linarith) (by linarith)
      hd.symm (lt_of_le_of_ne (le_of_not_gt h) hd)
  have ht := sub_pos.mpr h
  rw [abs_of_pos ht]
  apply center_average (centeredGap_strict ho hn ht) (centeredGap_even ho _) (by linarith)
  unfold centeredGap
  rw [show a + c - 2 * (d - b) + (d - b) = a + c - (d - b) by ring,
    show a + c - 2 * (d - b) - (d - b) = 2 * c by linarith,
    show a + c + 2 * (d - b) + (d - b) = 2 * a by linarith,
    show a + c + 2 * (d - b) - (d - b) = a + c + (d - b) by ring,
    show d + b + (d - b) = 2 * d by ring, show d + b - (d - b) = 2 * b by ring]
  simp only [mul_pow]
  linear_combination (2 : ℝ) ^ n * he

/-- Parity forbids adjacent integer coordinates on the proportional locus. -/
theorem proportional_separation {n : ℕ} (ho : Odd n) (hn : 3 ≤ n) {a b c d : ℤ}
    (he : a ^ n - c ^ n = 3 * (d ^ n - b ^ n)) (hl : a - c = 3 * (d - b)) (hd : d ≠ b) :
    2 ≤ |d - b| := by
  have hh : |a + c| < |d + b| ∧ |d + b| < |a + c| + 2 * |d - b| := by
    exact_mod_cast proportional_centers ho hn (a := (a : ℝ)) (b := b) (c := c) (d := d)
      (by exact_mod_cast he) (by exact_mod_cast hl) (by exact_mod_cast hd)
  simp only [abs_eq_max_neg] at hh ⊢
  omega

/-- For an increasing interval, put the larger absolute endpoint first. -/
theorem oriented_power_sum {n : ℕ} (ho : Odd n) {x y : ℤ} (h : y < x) :
    let m := max |x| |y|
    x ^ n - y ^ n = m ^ n + (x - y - m) ^ n := by
  dsimp only
  have hm : max |x| |y| = x ∨ max |x| |y| = -y := by
    simp only [abs_eq_max_neg]
    omega
  rcases hm with hm | hm
  · rw [hm, show x - y - x = -y by ring, ho.neg_pow]
    ring
  · rw [hm, show x - y - -y = x by ring, ho.neg_pow]
    ring

/-- The longer interval reaches farther, but its dominant power is strictly
smaller than three times the dominant power of the shorter interval. -/
theorem proportional_dominance {n : ℕ} (ho : Odd n) (hn : 3 ≤ n) {a b c d : ℤ}
    (he : a ^ n - c ^ n = 3 * (d ^ n - b ^ n)) (hl : a - c = 3 * (d - b)) (hd : d ≠ b) :
    max |b| |d| < max |a| |c| ∧ (max |a| |c|) ^ n < 3 * (max |b| |d|) ^ n := by
  wlog h : b < d generalizing a b c d
  · rw [max_comm |b|, max_comm |a|]
    exact this (a := c) (c := a) (b := d) (d := b) (by linarith) (by linarith)
      hd.symm (lt_of_le_of_ne (le_of_not_gt h) hd)
  have hh : |a + c| < |d + b| ∧ |d + b| < |a + c| + 2 * |d - b| := by
    exact_mod_cast proportional_centers ho hn (a := (a : ℝ)) (b := b) (c := c) (d := d)
      (by exact_mod_cast he) (by exact_mod_cast hl) (by exact_mod_cast hd)
  have ha := oriented_power_sum ho (show c < a by omega)
  have hb := oriented_power_sum ho h
  dsimp only at ha hb
  rw [max_comm |d|] at hb
  let u := a - c - max |a| |c|
  let v := d - b - max |b| |d|
  have hc : max |b| |d| < max |a| |c| ∧ v < u ∧ 3 * v < u := by
    simp only [u, v, abs_eq_max_neg] at hh ⊢
    omega
  have hp : 3 * v ^ n < u ^ n := by
    rcases le_or_gt v 0 with hv | hv
    · have hneg : v ^ n ≤ 0 := by simpa [zero_pow ho.pos.ne'] using ho.pow_le_pow.mpr hv
      linarith [ho.pow_lt_pow.mpr hc.2.1]
    have hmul := ho.pow_lt_pow.mpr hc.2.2
    rw [mul_pow] at hmul
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (le_self_pow₀ (by norm_num : (1 : ℤ) ≤ 3) ho.pos.ne') (pow_nonneg hv.le n)) hmul
  unfold u v at hp
  exact ⟨hc.1, by linarith⟩

/-- A strict power gap with coefficient three gives a strict logarithmic bound. -/
theorem gap_log_three {n : ℕ} {m : ℝ} (hm : 1 ≤ m)
    (h : m ^ n < 3 * (m - 1) ^ n) : (n : ℝ) < m * Real.log 3 := by
  have hm0 : 0 < m := by linarith
  have hr : (m - 1) / m ≤ Real.exp (-(1 / m)) := by
    convert Real.add_one_le_exp (-(1 / m)) using 1
    field_simp
    ring
  have hh : 1 < 3 * Real.exp (n * -(1 / m)) := by
    rw [Real.exp_nat_mul]
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (div_nonneg (sub_nonneg.mpr hm) hm0.le) hr n) (by norm_num))
    rwa [div_pow, ← mul_div_assoc, lt_div_iff₀ (by positivity), one_mul]
  rw [← Real.exp_log (by norm_num : (0 : ℝ) < 3), ← Real.exp_add,
    Real.one_lt_exp_iff, mul_neg, ← mul_div_assoc, mul_one] at hh
  have hdiv : (n : ℝ) / m < Real.log 3 := by linarith
  rwa [div_lt_iff₀ hm0, mul_comm] at hdiv

/-- Strict logarithmic height obstruction on the proportional locus. -/
theorem proportional_height {n : ℕ} (ho : Odd n) (hn : 3 ≤ n) {a b c d : ℤ}
    (he : a ^ n - c ^ n = 3 * (d ^ n - b ^ n)) (hl : a - c = 3 * (d - b)) (hd : d ≠ b) :
    (n : ℝ) < size a b c d * Real.log 3 := by
  obtain ⟨hlt, hp⟩ := proportional_dominance ho hn he hl hd
  rw [size, max_eq_left hlt.le]
  have hb := (abs_nonneg b).trans (le_max_left |b| |d|)
  apply gap_log_three (by exact_mod_cast (show 1 ≤ max |a| |c| by omega))
  have hs := ho.pow_le_pow.mpr (show max |b| |d| ≤ max |a| |c| - 1 by omega)
  exact_mod_cast hp.trans_le (mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℤ) ≤ 3))

/-- Combining the proportional and nonproportional cases improves the bound
for every prime exponent at least five. -/
theorem prime_collision_height {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) {a b c d : ℤ}
    (hne : (a, b) ≠ (c, d)) (he : a ^ q + 3 * b ^ q = c ^ q + 3 * d ^ q) :
    (q : ℝ) < size a b c d * Real.log 3 := by
  by_cases hl : a + 3 * b = c + 3 * d
  · have hd : d ≠ b := fun h ↦ hne (Prod.ext (by dsimp; omega) h.symm)
    exact proportional_height (hq.odd_of_ne_two (by omega)) (by omega)
      (by linarith) (by linarith) hd
  have hh : (q : ℝ) < size a b c d := by exact_mod_cast nonproportional_size hq hq5 he hl
  have hlog : 1 < Real.log 3 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr Real.exp_one_lt_three
  exact hh.trans (lt_mul_of_one_lt_right (lt_of_le_of_lt (by positivity) hh) hlog)

/-- With height at most the prime exponent the two endpoint maxima are consecutive. -/
theorem consecutive_maxima {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) {a b c d : ℤ}
    (hne : (a, b) ≠ (c, d)) (he : a ^ q + 3 * b ^ q = c ^ q + 3 * d ^ q)
    (hs : size a b c d ≤ (q : ℤ)) : max |a| |c| = max |b| |d| + 1 := by
  have hl : a + 3 * b = c + 3 * d := by
    by_contra h
    exact hs.not_gt (nonproportional_size hq hq5 he h)
  have hd : d ≠ b := fun h ↦ hne (Prod.ext (by dsimp; omega) h.symm)
  obtain ⟨hlt, hp⟩ := proportional_dominance (hq.odd_of_ne_two (by omega)) (by omega)
    (a := a) (c := c) (by linarith) (by linarith) hd
  rw [size, max_eq_left hlt.le] at hs
  by_contra h
  let m : ℝ := max |a| |c|
  let r : ℝ := max |b| |d|
  have hm : r + 2 ≤ m := by
    unfold r m
    exact_mod_cast (show max |b| |d| + 2 ≤ max |a| |c| by omega)
  have hr : 0 < r := by
    have hh : 0 < max |b| |d| := by simp only [abs_eq_max_neg]; omega
    unfold r
    exact_mod_cast hh
  have hq' : m ≤ (q : ℝ) := by unfold m; exact_mod_cast hs
  have hp' : m ^ q < 3 * r ^ q := by unfold m r; exact_mod_cast hp
  have hratio : 3 ≤ (m / r) ^ q := by
    have hlo : (3 : ℝ) ≤ 1 + q * (2 / r) := by
      rw [← mul_div_assoc]
      field_simp
      linarith
    refine hlo.trans ((one_add_mul_le_pow (by linarith [show 0 < 2 / r by positivity]) q).trans ?_)
    apply pow_le_pow_left₀ (by positivity)
    field_simp
    linarith
  rw [div_pow, le_div_iff₀ (by positivity)] at hratio
  exact hp'.not_ge hratio

end ArithmeticJets.FueterPolya
