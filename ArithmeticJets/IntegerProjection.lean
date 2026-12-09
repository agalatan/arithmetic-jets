-- ArithmeticJets/IntegerProjection.lean
module

public import ArithmeticJets.RealSignDominance

@[expose] public section
namespace ArithmeticJets.RealSign

/-!
# Integral projections of exponential sums

Applying the shifts E - b j for all j ≠ i isolates a single coefficient. The resulting
integer has absolute value at least one when nonzero. Its upper bound uses just the
first d samples of the sequence.
-/

/-- Two-sided bounds for an active coefficient at a distinct natural base. -/
theorem integer_projection {d B M : ℕ} (a : Fin d → ℝ) (b : Fin d → ℕ)
    (hb : Function.Injective b) (hB : ∀ i, b i < B) (x : ℕ → ℤ)
    (hx : ∀ n, (x n : ℝ) = ∑ i, a i * (b i : ℝ) ^ n)
    (hm : ∀ n < d, (x n).natAbs ≤ M) (i : Fin d) (hi : a i ≠ 0) :
    1 ≤ |a i| * (B : ℝ) ^ d ∧ |a i| ≤ (M : ℝ) * (B : ℝ) ^ d := by
  have proj (s : Finset (Fin d)) (n : ℕ) (hn : n + s.card < d) :
      ∃ z : ℤ, (z : ℝ) = ∑ j, (a j * (b j : ℝ) ^ n) *
        ∏ l ∈ s, ((b j : ℝ) - b l) ∧ |(z : ℝ)| ≤ (M : ℝ) * (B : ℝ) ^ s.card := by
    induction s using Finset.induction_on generalizing n with
    | empty =>
      refine ⟨x n, by simpa using hx n, ?_⟩
      have h : ((x n).natAbs : ℝ) ≤ M := by exact_mod_cast hm n (by simpa using hn)
      simpa using h
    | @insert j s hj ih =>
      rw [Finset.card_insert_of_notMem hj] at hn ⊢
      obtain ⟨u, hu, hu'⟩ := ih (n + 1) (by omega)
      obtain ⟨v, hv, hv'⟩ := ih n (by omega)
      refine ⟨u - (b j : ℤ) * v, ?_, ?_⟩
      · push_cast
        rw [hu, hv, Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.prod_insert hj, pow_succ]
        ring
      · push_cast
        have hstep : 1 + (b j : ℝ) ≤ B := by exact_mod_cast (show 1 + b j ≤ B by
          have := hB j
          omega)
        calc
          _ ≤ |(u : ℝ)| + |(b j : ℝ) * v| := abs_sub _ _
          _ ≤ (M : ℝ) * B ^ s.card + (b j : ℝ) * (M * (B : ℝ) ^ s.card) := by
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (b j))]
            exact add_le_add hu' (mul_le_mul_of_nonneg_left hv' (by positivity))
          _ = (1 + (b j : ℝ)) * (M * (B : ℝ) ^ s.card) := by ring
          _ ≤ (B : ℝ) * (M * (B : ℝ) ^ s.card) :=
            mul_le_mul_of_nonneg_right hstep (by positivity)
          _ = _ := by rw [pow_succ]; ring
  let s := Finset.univ.erase i
  have hs : s.card < d := by
    have := i.isLt
    simp [s, Finset.card_erase_of_mem]
    omega
  obtain ⟨z, hz, hz'⟩ := proj s 0 (by omega)
  rw [Finset.sum_eq_single i] at hz
  · rw [pow_zero, mul_one] at hz
    have hpow : (B : ℝ) ^ s.card ≤ (B : ℝ) ^ d := by
      have h : 1 ≤ B := by have := hB i; omega
      exact pow_le_pow_right₀ (by exact_mod_cast h) hs.le
    have hf (j : Fin d) (hj : j ∈ s) :
        1 ≤ |(b i : ℝ) - b j| ∧ |(b i : ℝ) - b j| ≤ (B : ℝ) := by
      have hne : b j ≠ b i := hb.ne (Finset.mem_erase.mp hj).1
      constructor
      · rcases lt_or_gt_of_ne hne with h | h
        · have e : (b j : ℝ) + 1 ≤ b i := by exact_mod_cast h
          exact le_trans (by linarith : 1 ≤ (b i : ℝ) - b j) (le_abs_self _)
        · have e : (b i : ℝ) + 1 ≤ b j := by exact_mod_cast h
          exact le_trans (by linarith : 1 ≤ -((b i : ℝ) - b j)) (neg_le_abs _)
      · have ei : (b i : ℝ) < B := by exact_mod_cast hB i
        have ej : (b j : ℝ) < B := by exact_mod_cast hB j
        rw [abs_le]
        constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (b i), Nat.cast_nonneg (α := ℝ) (b j)]
    have hlo : 1 ≤ ∏ j ∈ s, |(b i : ℝ) - b j| :=
      Finset.one_le_prod₀ fun j hj => (hf j hj).1
    have hhi : (∏ j ∈ s, |(b i : ℝ) - b j|) ≤ (B : ℝ) ^ d := by
      refine le_trans ?_ hpow
      simpa using Finset.prod_le_prod₀ (s := s) (f := fun j => |(b i : ℝ) - b j|)
        (g := fun _ => (B : ℝ)) (fun _ _ => abs_nonneg _) (fun j hj => (hf j hj).2)
    have he := congrArg abs hz
    rw [abs_mul, Finset.abs_prod] at he
    have hpos : 0 < |(z : ℝ)| := he.symm ▸ mul_pos (abs_pos.mpr hi) (by linarith)
    have hnat : 1 ≤ z.natAbs := by
      have hn : (z : ℝ) ≠ 0 := abs_pos.mp hpos
      exact Int.natAbs_pos.mpr (by exact_mod_cast hn)
    have hone : (1 : ℝ) ≤ |(z : ℝ)| := by
      simpa using (show (1 : ℝ) ≤ z.natAbs by exact_mod_cast hnat)
    constructor
    · rw [he] at hone
      exact hone.trans (mul_le_mul_of_nonneg_left hhi (abs_nonneg _))
    · calc
        _ ≤ |a i| * (∏ j ∈ s, |(b i : ℝ) - b j|) := le_mul_of_one_le_right (abs_nonneg _) hlo
        _ = |(z : ℝ)| := he.symm
        _ ≤ _ := hz'.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
  · intro j _ hji
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩)
      (by simp : (b j : ℝ) - b j = 0), mul_zero]
  · simp

/-!
## Separation for distinct positive integer bases

The projection bound controls the ratio of two active coefficients by B^(2k + 4d).
For squared integer roots use the gap between the unsquared magnitudes.
-/

/-- Distinct positive integral bases give the coefficient and root gaps for the sign test. -/
theorem integer_separated {d k B L : ℕ} (hd : d ≤ k) (hB : 2 ≤ B)
    (a : Fin d → ℝ) (b : Fin d → ℕ) (hb : Function.Injective b) (hpos : ∀ j, 0 < b j)
    (hbound : ∀ j, b j < B) (hpair : ∀ i j, b i < b j → b i ≤ L)
    (hne : ∀ j, a j ≠ 0) (x : ℕ → ℤ)
    (hx : ∀ n, (x n : ℝ) = ∑ j, a j * ((b j : ℝ) ^ 2) ^ n)
    (hm : ∀ n < d, (x n).natAbs ≤ B ^ (2 * k)) :
    Separated x k B L := by
  by_cases he : d = 0
  · subst d
    left
    intro n
    simpa using hx n
  right
  have hnonempty : (Finset.univ : Finset (Fin d)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hmax⟩ := Finset.exists_max_image Finset.univ b hnonempty
  have hi : 0 < (b i : ℝ) := by exact_mod_cast hpos i
  refine ⟨d, a, fun j => (b j : ℝ) ^ 2, i, hd, hne i, by positivity, hx, ?_⟩
  intro j hj
  have hbase : 1 ≤ (B : ℝ) := by exact_mod_cast (show 1 ≤ B by omega)
  constructor
  · have hs : Function.Injective (fun t ↦ b t ^ 2) :=
      fun _ _ he ↦ hb (Nat.pow_left_injective (by norm_num : 2 ≠ 0) he)
    have hsq (t : Fin d) : b t ^ 2 < B ^ 2 := Nat.pow_lt_pow_left (hbound t) (by norm_num)
    have he (n : ℕ) : (x n : ℝ) = ∑ t, a t * ((↑(b t ^ 2) : ℝ) ^ n) := by
      simpa using hx n
    have pr := integer_projection a (fun t ↦ b t ^ 2) hs hsq x he hm
    have hlo := (pr i (hne i)).1
    have hhi := (pr j (hne j)).2
    push_cast at hlo hhi
    calc
      _ ≤ (B : ℝ) ^ (2 * k) * ((B : ℝ) ^ 2) ^ d := hhi
      _ ≤ ((B : ℝ) ^ (2 * k) * ((B : ℝ) ^ 2) ^ d) *
          (|a i| * ((B : ℝ) ^ 2) ^ d) := le_mul_of_one_le_right (by positivity) hlo
      _ = (B : ℝ) ^ (2 * k + 2 * d + 2 * d) * |a i| := by
        rw [pow_add, pow_add, pow_mul (B : ℝ) 2 d]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hbase (by omega)) (abs_nonneg _)
  · have hlt : b j < b i := lt_of_le_of_ne (hmax j (Finset.mem_univ _)) (hb.ne hj)
    have hle : (b j : ℝ) ≤ L := by exact_mod_cast hpair j i hlt
    have hl : 0 < (L : ℝ) := lt_of_lt_of_le (by exact_mod_cast hpos j) hle
    have hstep : (b j : ℝ) + 1 ≤ b i := by exact_mod_cast hlt
    rw [abs_of_nonneg (sq_nonneg _), add_mul, one_mul, one_div, inv_mul_eq_div]
    have hq : (b j : ℝ) ^ 2 / L ≤ b j := by
      rw [div_le_iff₀ hl, sq]
      exact mul_le_mul_of_nonneg_left hle (by positivity)
    nlinarith

/-!
## Collecting equal bases before the sign test

After restriction to a parity, opposite integer roots have the same square. Sum the
amplitudes over each fiber and discard every fiber whose contributions cancel.
-/

/-- The integral sign test allows repeated bases and vanishing coefficients. -/
theorem collect_separated {k B L : ℕ} (hB : 2 ≤ B) (a : Fin k → ℝ) (b : Fin k → ℕ)
    (hpos : ∀ j, 0 < b j) (hbound : ∀ j, b j < B)
    (hpair : ∀ i j, b i < b j → b i ≤ L) (x : ℕ → ℤ)
    (hx : ∀ n, (x n : ℝ) = ∑ j, a j * ((b j : ℝ) ^ 2) ^ n)
    (hm : ∀ n < k, (x n).natAbs ≤ B ^ (2 * k)) :
    Separated x k B L := by
  let t := Finset.univ.image b
  let A (r : ℕ) := ∑ j with b j = r, a j
  let s := t.filter (fun r => A r ≠ 0)
  let e := s.equivFin.symm
  let c : Fin s.card → ℕ := fun i => (e i).val
  have hd : s.card ≤ k := by
    calc
      _ ≤ t.card := Finset.card_filter_le _ _
      _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
      _ = k := by simp
  have hc : Function.Injective c := fun _ _ h => e.injective (Subtype.ext h)
  have he (i : Fin s.card) : c i ∈ t ∧ A (c i) ≠ 0 := Finset.mem_filter.mp (e i).property
  have hroot (i : Fin s.card) : 0 < c i ∧ c i < B := by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (he i).1
    rw [← hj]
    exact ⟨hpos j, hbound j⟩
  have hp (i j : Fin s.card) (hij : c i < c j) : c i ≤ L := by
    obtain ⟨r, _, hr⟩ := Finset.mem_image.mp (he i).1
    obtain ⟨v, _, hv⟩ := Finset.mem_image.mp (he j).1
    rw [← hr, ← hv] at hij
    rw [← hr]
    exact hpair r v hij
  refine integer_separated hd hB (fun i => A (c i)) c hc (fun i => (hroot i).1)
    (fun i => (hroot i).2) hp (fun i => (he i).2) x ?_ (fun n hn => hm n (hn.trans_le hd))
  intro n
  calc
    _ = ∑ j, a j * ((b j : ℝ) ^ 2) ^ n := hx n
    _ = ∑ r ∈ t, ∑ j with b j = r, a j * ((b j : ℝ) ^ 2) ^ n :=
      (Finset.sum_fiberwise_of_maps_to (g := b) (t := t)
        (fun _ hj => Finset.mem_image_of_mem b hj) _).symm
    _ = ∑ r ∈ t, A r * ((r : ℝ) ^ 2) ^ n := by
      refine Finset.sum_congr rfl fun r _ => ?_
      unfold A
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [(Finset.mem_filter.mp hj).2]
    _ = ∑ r ∈ s, A r * ((r : ℝ) ^ 2) ^ n := by
      symm
      exact Finset.sum_filter_of_ne fun r _ h hz => h (by rw [hz, zero_mul])
    _ = ∑ r : s, A r.val * ((r.val : ℝ) ^ 2) ^ n :=
      (Finset.sum_coe_sort s (fun r => A r * ((r : ℝ) ^ 2) ^ n)).symm
    _ = _ := (e.sum_comp (fun r => A r.val * ((r.val : ℝ) ^ 2) ^ n)).symm

end ArithmeticJets.RealSign
