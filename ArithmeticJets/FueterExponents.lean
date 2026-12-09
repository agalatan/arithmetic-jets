module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

/-!
# Minimal exponents for rational injectivity

Both rational power-sum targets use an odd exponent above a threshold. A bad exponent
forces failure at every divisor. Only the minimal exponents for divisibility matter.
The composite ones lie in a bounded interval, independently of any height estimate.
-/

@[expose] public section

namespace ArithmeticJets.FueterPolya

/-- Injectivity at one exponent in the rational Fueter–Pólya problem. -/
def separates (n : ℕ) : Prop :=
  Function.Injective fun p : ℚ × ℚ ↦ p.1 ^ n + 3 * p.2 ^ n

/-- Precomposing both coordinates with an odd power preserves injectivity. -/
theorem separates_of_dvd {m n : ℕ} (h : separates m) (hn : Odd n) (hd : m ∣ n) :
    separates n := by
  obtain ⟨k, rfl⟩ := hd
  have hk := (Nat.odd_mul.mp hn).2
  rintro ⟨x, y⟩ ⟨z, w⟩ he
  change x ^ (m * k) + 3 * y ^ (m * k) = z ^ (m * k) + 3 * w ^ (m * k) at he
  rw [mul_comm m k] at he
  simp only [pow_mul] at he
  have hp := h (a₁ := (x ^ k, y ^ k)) (a₂ := (z ^ k, w ^ k)) he
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj hp
  exact Prod.ext (hk.pow_injective h₁) (hk.pow_injective h₂)

/-- A least failure above B is prime or has two factors below B.
In the composite case every proper divisor is below B. -/
theorem minimal_exponents {B : ℕ} (hb : 2 ≤ B) :
    (∀ n, Odd n → B ≤ n → separates n) ↔
      ∀ n, Odd n → B ≤ n →
        (Nat.Prime n ∨ (n < B ^ 2 ∧ ∀ d, d ∣ n → d < n → d < B)) → separates n := by
  refine ⟨fun h n ho hn _ ↦ h n ho hn, ?_⟩
  intro h n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro ho hn
    by_cases hm : ∀ d, d ∣ n → d < n → d < B
    · apply h n ho hn
      by_cases hp : Nat.Prime n
      · exact Or.inl hp
      obtain ⟨a, b, ha, hb', he⟩ := (Nat.not_prime_iff_exists_mul_eq (hb.trans hn)).mp hp
      have haB := hm a ⟨b, he.symm⟩ ha
      have hbB := hm b ⟨a, by rw [mul_comm, he]⟩ hb'
      exact Or.inr ⟨by rw [← he, sq]; exact Nat.mul_lt_mul_of_lt_of_lt haB hbB, hm⟩
    push Not at hm
    obtain ⟨d, hd, hlt, hB⟩ := hm
    have hod : Odd d := by
      obtain ⟨k, rfl⟩ := hd
      exact (Nat.odd_mul.mp ho).1
    exact separates_of_dvd (ih d hlt hod hB) ho hd

/-- Strict-threshold formulation for the rational clause of FueterPolyaConjecture. -/
theorem strict_threshold {N : ℕ} (hN : 1 ≤ N) :
    (∀ n : ℕ, Odd n → N < n →
      Function.Injective fun z : ℚ × ℚ ↦ z.1 ^ n + 3 * z.2 ^ n) ↔
      ∀ n : ℕ, Odd n → N < n →
        (Nat.Prime n ∨ (n < (N + 1) ^ 2 ∧ ∀ d, d ∣ n → d < n → d ≤ N)) → separates n := by
  simpa only [separates, Nat.lt_succ_iff, Nat.succ_le_iff] using
    minimal_exponents (B := N + 1) (by omega)

/-- Inclusive sixfold tower formulation for FueterPolyaExplicit. -/
theorem tower_threshold :
    let B := (fun t : ℕ ↦ 2 ^ t)^[6] 421
    (∀ n : ℕ, Odd n → B ≤ n →
      Function.Injective fun p : ℚ × ℚ ↦ p.1 ^ n + 3 * p.2 ^ n) ↔
      ∀ n : ℕ, Odd n → B ≤ n →
        (Nat.Prime n ∨ (n < B ^ 2 ∧ ∀ d, d ∣ n → d < n → d < B)) → separates n := by
  have hb (k : ℕ) : 2 ≤ (fun t : ℕ ↦ 2 ^ t)^[k] 421 := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans Nat.lt_two_pow_self.le
  exact minimal_exponents (hb 6)

end ArithmeticJets.FueterPolya
