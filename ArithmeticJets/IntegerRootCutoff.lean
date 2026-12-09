-- ArithmeticJets/IntegerRootCutoff.lean
module

public import ArithmeticJets.RealSignCutoff
public import ArithmeticJets.RealSignParity

/-! # A square-root height bound for simple recurrences with integral roots -/

@[expose] public section
namespace ArithmeticJets.RealSign

open Filter ArithmeticJets.ExplicitBounds

/-- Count parity steps. The binary length comes from doubling in Bernoulli blocks. -/
def integerCutoff (k H : ℕ) : ℕ :=
  Nat.sqrt H * (k + (Nat.log 2 (1 + k * H) + 1) * (18 * k))

/-- The smaller magnitude in any competing pair is at most the square root of the height.
This is the only magnitude bound needed for the relative gap. -/
theorem integer_stable {k H : ℕ} {a : Fin k → ℤ} {u : ℕ → ℤ}
    (h : IsSimpleRecurrence k H a u) (b : Fin k → ℤ) (hb : Function.Injective b)
    (hr : ∀ i, (recurrenceCharPoly a).IsRoot (b i : ℚ)) :
    Stable u (integerCutoff k H) := by
  by_cases hk : k = 0
  · subst k
    have hz (n : ℕ) : u n = 0 := by simpa using h.1 n
    intro n j _ _ _
    simp [hz]
  by_cases hH : H = 0
  · subst H
    have hz (n : ℕ) : u n = 0 := by
      have := recurrence_height h n
      simp at this
      exact this
    intro n j _ _ _
    simp [hz]
  have hk' := Nat.pos_of_ne_zero hk
  have hh := Nat.pos_of_ne_zero hH
  have hB : 2 ≤ 1 + k * H := by
    have := Nat.mul_pos hk' hh
    omega
  have hL : 0 < Nat.sqrt H := Nat.sqrt_pos.mpr hh
  have hl (i j : Fin k) (hij : (b i).natAbs < (b j).natAbs) : (b i).natAbs ≤ Nat.sqrt H := by
    have hne : b i ≠ b j := fun e ↦ hij.ne (congrArg Int.natAbs e)
    exact Nat.le_sqrt.mpr ((Nat.mul_le_mul_left _ hij.le).trans
      (pair_root_bound h (hr i) (hr j) hne))
  exact stable_of_growth u (integer_parities h hk' hh b hb hr hl)
    (fun _ hm ↦ block_growth hB hL hm)

/-- Three finite decisions. The last two samples cover both parities of the stable tail. -/
theorem finite_tests {u : ℕ → ℤ} {M : ℕ} (st : Stable u M) :
    ((∀ᶠ n in atTop, 0 ≤ u n) ↔ 0 ≤ u (2 * M) ∧ 0 ≤ u (2 * M + 1)) ∧
    ((∀ n, 0 ≤ u n) ↔ ∀ n ≤ 2 * M + 1, 0 ≤ u n) ∧
    ((∃ n, u n = 0) ↔ ∃ n ≤ 2 * M + 1, u n = 0) := by
  refine ⟨?_, (sign_tests st le_rfl).2.symm, ?_⟩
  · rw [eventually_atTop]
    constructor
    · rintro ⟨j, hj⟩
      have late (n : ℕ) (hn : 2 * M ≤ n) : 0 ≤ u n :=
        (st n (n + 2 * j) hn (by omega) (by omega)).1.mpr (hj _ (by omega))
      exact ⟨late _ le_rfl, late _ (by omega)⟩
    · rintro ⟨he, ho⟩
      refine ⟨2 * M, fun n hn ↦ ?_⟩
      by_cases hp : n % 2 = 0
      · exact (st n (2 * M) hn le_rfl (by omega)).1.mpr he
      · exact (st n (2 * M + 1) hn (by omega) (by omega)).1.mpr ho
  · constructor
    · rintro ⟨n, hn⟩
      by_cases h : n ≤ 2 * M + 1
      · exact ⟨n, h, hn⟩
      exact ⟨2 * M + n % 2, by omega,
        (st n _ (by omega) (by omega) (by omega)).2.mp hn⟩
    · rintro ⟨n, _, hn⟩
      exact ⟨n, hn⟩

/-- Match the two archived positivity statements and the exact zero period and cutoff. -/
theorem integer_explicit {k H : ℕ} {a : Fin k → ℤ} {u : ℕ → ℤ}
    (h : IsSimpleRecurrence k H a u) (hk : 0 < k) (hH : 0 < H)
    (b : Fin k → ℤ) (hb : Function.Injective b)
    (hr : ∀ i, (recurrenceCharPoly a).IsRoot (b i : ℚ)) :
    ((∀ᶠ n in atTop, 0 ≤ u n) ↔ ∀ n, signsExplicit k H ≤ n → 0 ≤ u n) ∧
    ((∀ n ≤ signsExplicit k H, 0 ≤ u n) ↔ ∀ n, 0 ≤ u n) ∧
    ZerosPeriodicFrom u (skolemPeriod k) (skolemExplicit k H) := by
  apply explicit_tests hk hH u
  apply integer_parities h hk hH b hb hr
  intro i j hij
  have hd : 2 ≤ k := by
    have hne : i.val ≠ j.val := fun he ↦ hij.ne (by rw [Fin.ext he])
    omega
  have he : b i ≠ b j := fun e ↦ hij.ne (congrArg Int.natAbs e)
  have hp := pair_root_bound h (hr i) (hr j) he
  have hl : (b i).natAbs ≤ H := (Nat.le_mul_of_pos_right _ (by omega)).trans hp
  exact hl.trans (((Nat.le_mul_of_pos_left H hk).trans (by omega : k * H ≤ 1 + k * H)).trans
    (Nat.le_self_pow (by omega) _))

end ArithmeticJets.RealSign
