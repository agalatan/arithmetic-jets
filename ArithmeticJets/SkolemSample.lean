-- ArithmeticJets/SkolemSample.lean
module

public import ArithmeticJets.SkolemWave

/-! Sampling a recurrence on an arbitrary progression gives a quotient of the original
solution space. The shift on the quotient stays invertible, even if bases coalesce. -/

@[expose] public section
noncomputable section
namespace ArithmeticJets.Skolem

open Module Finset

/-- Complex solutions of the original order-`k` recurrence. -/
def solutions {k : ℕ} (a : Fin k → ℤ) : Submodule ℂ SeqC where
  carrier := {x | ∀ m : ℕ, x (m + k) = ∑ i : Fin k, (a i : ℂ) * x (m + i)}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy m
    simp only [Pi.add_apply, hx m, hy m, mul_add, sum_add_distrib]
  smul_mem' := by
    intro c x hx m
    simp only [Pi.smul_apply, smul_eq_mul, hx m, mul_sum, mul_left_comm c]

/-- Initial data determine every subsequent term, also in order zero. -/
theorem solutions_finite {k : ℕ} (a : Fin k → ℤ) :
    FiniteDimensional ℂ (solutions a) ∧ finrank ℂ (solutions a) ≤ k := by
  let init : solutions a →ₗ[ℂ] (Fin k → ℂ) :=
    { toFun := fun x i ↦ x.val i
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hi : Function.Injective init := by
    intro x y he
    apply Subtype.ext
    funext n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hn : n < k
      · exact congrFun he ⟨n, hn⟩
      have hnk : n - k + k = n := by omega
      calc
        x.val n = ∑ i : Fin k, (a i : ℂ) * x.val (n - k + i) := by
          simpa only [hnk] using x.property (n - k)
        _ = ∑ i : Fin k, (a i : ℂ) * y.val (n - k + i) := by
          apply sum_congr rfl
          intro i _
          rw [ih (n - k + i) (by omega)]
        _ = y.val n := by simpa only [hnk] using (y.property (n - k)).symm
  exact ⟨FiniteDimensional.of_injective init hi, by
    simpa using LinearMap.finrank_le_finrank_of_injective hi⟩

/-- Translation preserves the recurrence. -/
theorem shift_solution {k : ℕ} (a : Fin k → ℤ) :
    ∀ x ∈ solutions a, shift x ∈ solutions a := by
  intro x hx m
  change x (m + k + 1) = ∑ i : Fin k, (a i : ℂ) * x (m + i + 1)
  simpa only [Nat.add_right_comm m 1] using hx (m + 1)

/-- The nonzero constant coefficient recovers the first term from the tail. -/
theorem shift_solution_injective {k : ℕ} (a : Fin k → ℤ)
    (ha : ∀ i : Fin k, i.val = 0 → a i ≠ 0) :
    Function.Injective (shift.restrict (shift_solution a)) := by
  intro x y he
  have ht (n : ℕ) (hn : 0 < n) : x.val n = y.val n := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact congrFun (congrArg Subtype.val he) m
  apply Subtype.ext
  funext n
  cases n with
  | succ m => exact ht _ (by omega)
  | zero =>
    by_cases hk : k = 0
    · subst k
      simpa using (x.property 0).trans (by simpa using (y.property 0).symm)
    let j : Fin k := ⟨0, by omega⟩
    have hsum : ∑ i : Fin k, (a i : ℂ) * (x.val i - y.val i) = 0 := by
      simp only [mul_sub, sum_sub_distrib]
      have h0 := (x.property 0).symm.trans ((ht (0 + k) (by omega)).trans (y.property 0))
      simpa only [Nat.zero_add, sub_eq_zero] using h0
    rw [sum_eq_single j] at hsum
    · exact sub_eq_zero.mp ((mul_eq_zero.mp hsum).resolve_left (by exact_mod_cast ha j rfl))
    · intro i _ hij
      have hpos : 0 < i.val := Nat.pos_of_ne_zero (fun e ↦ hij (Fin.ext e))
      rw [ht i hpos, sub_self, mul_zero]
    · simp

/-- Progression sampling preserves the dimension bound and invertibility of the shift. -/
theorem sample_space {k : ℕ} (a : Fin k → ℤ) (u : ℕ → ℤ)
    (h : ∀ m : ℕ, u (m + k) = ∑ i : Fin k, a i * u (m + i))
    (ha : ∀ i : Fin k, i.val = 0 → a i ≠ 0) (L r : ℕ) :
    ∃ V : Submodule ℂ SeqC, (fun m ↦ (u (L*m+r) : ℂ)) ∈ V ∧ FiniteDimensional ℂ V ∧
      finrank ℂ V ≤ k ∧ (∀ x ∈ V, shift x ∈ V) ∧ (∀ x ∈ V, shift x = 0 → x = 0) := by
  obtain ⟨hfin, hdim⟩ := solutions_finite a
  let T := shift.restrict (shift_solution a)
  have hsurj : Function.Surjective T :=
    LinearMap.surjective_of_injective (shift_solution_injective a ha)
  let sample : solutions a →ₗ[ℂ] SeqC :=
    { toFun := fun x m ↦ x.val (L * m + r)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hiter (n : ℕ) (x : solutions a) (m : ℕ) : (T^[n] x).val m = x.val (m + n) := by
    induction n generalizing m with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      change (T^[n] x).val (m + 1) = _
      rw [ih, show m + 1 + n = m + (n + 1) by omega]
  have commute (x : solutions a) : sample (T^[L] x) = shift (sample x) := by
    funext m
    change (T^[L] x).val (L * m + r) = x.val (L * (m + 1) + r)
    rw [hiter, Nat.mul_add, Nat.mul_one, Nat.add_right_comm]
  have hstable : ∀ x ∈ sample.range, shift x ∈ sample.range := by
    rintro _ ⟨x, rfl⟩
    exact ⟨_, commute x⟩
  have honto : Function.Surjective (shift.restrict hstable) := by
    rintro ⟨_, x, rfl⟩
    obtain ⟨y, rfl⟩ := hsurj.iterate L x
    exact ⟨⟨sample y, y, rfl⟩, Subtype.ext (commute y).symm⟩
  refine ⟨sample.range, ?_, inferInstance, (LinearMap.finrank_range_le sample).trans hdim,
    hstable, ?_⟩
  · have hu : (fun m ↦ (u m : ℂ)) ∈ solutions a := by
      intro m
      simpa using congrArg (Int.cast : ℤ → ℂ) (h m)
    exact ⟨⟨_, hu⟩, rfl⟩
  · intro x hx hx0
    have hi := LinearMap.injective_iff_surjective.mpr honto
    have he : (⟨x, hx⟩ : sample.range) = 0 := hi (by rw [map_zero]; exact Subtype.ext hx0)
    exact congrArg Subtype.val he

end ArithmeticJets.Skolem
