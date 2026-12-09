-- ArithmeticJets/RankTwoPeriod.lean
module

public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import Mathlib.Data.Nat.Factorization.Induction
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Mathlib.Tactic

/-! # Elimination of torsion quotients by the Skolem period -/

@[expose] public section
noncomputable section
namespace ArithmeticJets.RankTwo

/-- Only the factor at two can make an integer exceed the square of its totient. -/
theorem le_twice_totient_sq (n : ℕ) : n ≤ 2 * n.totient ^ 2 := by
  suffices n ≤ 2 * n.totient ^ 2 ∧ (¬2 ∣ n → n ≤ n.totient ^ 2) from this.1
  induction n using induction_on_primes with
  | zero => simp
  | one => simp
  | prime_mul p n hp ih =>
    by_cases h : p = 2
    · subst p
      refine ⟨?_, fun hn ↦ (hn (dvd_mul_right 2 n)).elim⟩
      by_cases he : 2 ∣ n
      · rw [Nat.totient_mul_of_dvd he, mul_pow]
        omega
      · rw [Nat.totient_mul_of_prime_of_not_dvd Nat.prime_two he, show 2 - 1 = 1 by rfl, one_mul]
        exact Nat.mul_le_mul_left 2 (ih.2 he)
    have h3 : 3 ≤ p := by have := hp.two_le; omega
    have hsq : p ≤ p.totient ^ 2 := by
      rw [Nat.totient_prime hp]
      obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le h3
      rw [ha, show 3 + a - 1 = 2 + a by omega]
      nlinarith
    have hprod : p * n.totient ^ 2 ≤ (p * n).totient ^ 2 :=
      calc
        _ ≤ p.totient ^ 2 * n.totient ^ 2 := Nat.mul_le_mul_right _ hsq
        _ = _ := (mul_pow _ _ 2).symm
        _ ≤ _ := Nat.pow_le_pow_left (Nat.totient_super_multiplicative p n) _
    constructor
    · calc
        _ ≤ p * (2 * n.totient ^ 2) := Nat.mul_le_mul_left p ih.1
        _ = 2 * (p * n.totient ^ 2) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hprod
    · intro hn
      exact (Nat.mul_le_mul_left _ (ih.2 fun hd ↦ hn (dvd_mul_of_dvd_right hd _))).trans hprod

/-- Root ratios lie in the same splitting field, of degree at most the factorial
of the polynomial degree. Repeated roots are harmless in characteristic zero. -/
theorem root_ratio_degree {p : Polynomial ℚ} {a b : ℂ}
    (ha : a ∈ p.rootSet ℂ) (hb : b ∈ p.rootSet ℂ) {n : ℕ}
    (hr : IsPrimitiveRoot (a / b) n) (hn : 0 < n) :
    n.totient ≤ p.natDegree.factorial := by
  classical
  have : Fact ((p.map (algebraMap ℚ ℂ)).Splits) := ⟨IsAlgClosed.splits _⟩
  have : IsGalois ℚ p.SplittingField := {}
  obtain ⟨x, hx⟩ := (Polynomial.Gal.mapRoots_bijective p ℂ).2 ⟨a, ha⟩
  obtain ⟨y, hy⟩ := (Polynomial.Gal.mapRoots_bijective p ℂ).2 ⟨b, hb⟩
  let ι := IsScalarTower.toAlgHom ℚ p.SplittingField ℂ
  have hx' : ι x.val = a := congrArg Subtype.val hx
  have hy' : ι y.val = b := congrArg Subtype.val hy
  have hs : IsPrimitiveRoot (x.val / y.val) n := by
    apply IsPrimitiveRoot.of_map_of_injective (f := ι) _ ι.injective
    rwa [map_div₀, hx', hy']
  calc
    _ ≤ Module.finrank ℚ p.SplittingField := by
      simpa only [Nat.lcm_self] using hs.lcm_totient_le_finrank hs
        (Polynomial.cyclotomic.irreducible_rat (Nat.lcm_pos hn hn))
    _ = Nat.card p.Gal := (IsGalois.card_aut_eq_finrank ℚ p.SplittingField).symm
    _ ≤ Nat.card (Equiv.Perm (p.rootSet ℂ)) :=
      Nat.card_le_card_of_injective _ (Polynomial.Gal.galActionHom_injective p ℂ)
    _ ≤ _ := by
      rw [Nat.card_perm]
      exact Nat.factorial_le (p.ncard_rootSet_le ℂ)

/-- If two sampled bases differ, their quotient has infinite order. -/
theorem ratio_not_torsion {a b : ℂ} {k : ℕ} (_ha : a ≠ 0) (hb : b ≠ 0)
    (hdeg : ∀ n : ℕ, IsPrimitiveRoot (a / b) n → 0 < n → n.totient ≤ k.factorial)
    (hne : a ^ ((2 * k.factorial) ^ (k.factorial + 1)).factorial ≠
      b ^ ((2 * k.factorial) ^ (k.factorial + 1)).factorial) :
    ∀ n : ℕ, 0 < n → (a ^ ((2 * k.factorial) ^ (k.factorial + 1)).factorial /
      b ^ ((2 * k.factorial) ^ (k.factorial + 1)).factorial) ^ n ≠ 1 := by
  let d := k.factorial
  let L := ((2 * d) ^ (d + 1)).factorial
  intro n hn he
  change (a ^ L / b ^ L) ^ n = 1 at he
  rw [← div_pow, ← pow_mul] at he
  have ho : 0 < orderOf (a / b) :=
    orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr
      ⟨L * n, Nat.mul_pos (Nat.factorial_pos _) hn, he⟩)
  have ht := hdeg _ (IsPrimitiveRoot.orderOf _) ho
  have hd : 0 < d := Nat.factorial_pos k
  have hle : orderOf (a / b) ≤ (2 * d) ^ (d + 1) := by
    calc
      _ ≤ 2 * (orderOf (a / b)).totient ^ 2 := le_twice_totient_sq _
      _ ≤ 2 * d ^ 2 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left ht _)
      _ ≤ (2 * d) ^ 2 := by rw [mul_pow]; omega
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have hdvd : orderOf (a / b) ∣ L := Nat.dvd_factorial ho hle
  have heq : (a / b) ^ L = 1 := orderOf_dvd_iff_pow_eq_one.mp hdvd
  rw [div_pow] at heq
  exact hne ((div_eq_one_iff_eq (pow_ne_zero _ hb)).mp heq)

end ArithmeticJets.RankTwo
