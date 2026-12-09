module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Rational polynomial restrictions

Any injective polynomial pairing would have to remain of degree at least three
on every proper injectively parametrized curve with a polynomial restriction.
-/

@[expose] public section

namespace ArithmeticJets.FueterPolya

open Polynomial

/-- A nonzero quadratic term identifies two points symmetric about the vertex.
Injectivity thus leaves a nonconstant affine polynomial, which takes every value. -/
theorem low_degree_surjective {p : ℚ[X]} (hp : p.natDegree ≤ 2)
    (hi : Function.Injective fun t : ℚ ↦ p.eval t) : Function.Surjective fun t : ℚ ↦ p.eval t := by
  have he (t : ℚ) : p.eval t = p.coeff 0 + p.coeff 1 * t + p.coeff 2 * t ^ 2 := by
    rw [eval_eq_sum_range' (Nat.lt_succ_iff.mpr hp)]
    simp [Finset.sum_range_succ]
  have h₂ : p.coeff 2 = 0 := by
    by_contra hn
    let v := -p.coeff 1 / (2 * p.coeff 2)
    have h : p.eval (v + 1) = p.eval (v + -1) := by
      rw [he, he]
      unfold v
      field_simp
      ring
    exact (by norm_num : (1 : ℚ) ≠ -1) (add_left_cancel (hi h))
  have h₁ : p.coeff 1 ≠ 0 := by
    intro hz
    exact zero_ne_one (hi (show p.eval 0 = p.eval 1 by simp [he, h₂, hz]))
  intro y
  refine ⟨(y - p.coeff 0) / p.coeff 1, ?_⟩
  simp [he, h₂, mul_div_cancel₀ _ h₁]

/-- A polynomial restriction to an injectively parametrized proper curve has degree at least
three, since a surjective restriction would account for every value of the ambient map. -/
theorem proper_curve_degree {f : ℚ × ℚ → ℚ} (hf : Function.Injective f)
    {γ : ℚ → ℚ × ℚ} (hγ : Function.Injective γ) (hproper : ¬ Function.Surjective γ)
    {p : ℚ[X]} (he : ∀ t, p.eval t = f (γ t)) : 3 ≤ p.natDegree := by
  by_contra! h
  have hi : Function.Injective fun t : ℚ ↦ p.eval t := by
    intro s t hst
    exact hγ (hf ((he s).symm.trans (hst.trans (he t))))
  have hs := low_degree_surjective (Nat.le_of_lt_succ h) hi
  apply hproper
  intro z
  obtain ⟨t, ht⟩ := hs (f z)
  exact ⟨t, hf ((he t).symm.trans ht)⟩

/-- A nonzero direction parametrizes a line injectively and misses a transverse translate
of the base point. -/
theorem line_injective_not_surjective (a b : ℚ) {u v : ℚ} (h : u ≠ 0 ∨ v ≠ 0) :
    Function.Injective (fun t : ℚ ↦ (a + u * t, b + v * t)) ∧
      ¬ Function.Surjective (fun t : ℚ ↦ (a + u * t, b + v * t)) := by
  constructor
  · intro s t he
    rcases h with hu | hv
    · exact mul_left_cancel₀ hu (add_left_cancel (congrArg Prod.fst he))
    · exact mul_left_cancel₀ hv (add_left_cancel (congrArg Prod.snd he))
  intro hs
  rcases h with hu | hv
  · obtain ⟨t, ht⟩ := hs (a, b + 1)
    have ht₀ : t = 0 := by simpa [hu] using congrArg Prod.fst ht
    simp [ht₀] at ht
  · obtain ⟨t, ht⟩ := hs (a + 1, b)
    have ht₀ : t = 0 := by simpa [hv] using congrArg Prod.snd ht
    simp [ht₀] at ht

theorem line_eval (f : MvPolynomial (Fin 2) ℚ) (a b u v t : ℚ) :
    (MvPolynomial.aeval ![C a + C u * X, C b + C v * X] f : ℚ[X]).eval t =
      MvPolynomial.eval ![a + u * t, b + v * t] f := by
  rw [← Polynomial.coe_aeval_eq_eval, MvPolynomial.comp_aeval_apply]
  have h : (fun i : Fin 2 => Polynomial.aeval t (![C a + C u * X, C b + C v * X] i)) =
      ![a + u * t, b + v * t] := by
    funext i
    fin_cases i <;> simp
  rw [h]
  rfl

theorem line_degree_le (f : MvPolynomial (Fin 2) ℚ) (a b u v : ℚ) :
    (MvPolynomial.aeval ![C a + C u * X, C b + C v * X] f : ℚ[X]).natDegree ≤
      f.totalDegree := by
  let g : Fin 2 → ℚ[X] := ![C a + C u * X, C b + C v * X]
  have hg (i : Fin 2) : (g i).natDegree ≤ 1 := by
    have h (r s : ℚ) : (C r + C s * X).natDegree ≤ 1 :=
      natDegree_add_le_of_degree_le (by simp) ((natDegree_C_mul_le s X).trans_eq natDegree_X)
    fin_cases i
    · exact h a u
    · exact h b v
  change (MvPolynomial.aeval g f).natDegree ≤ f.totalDegree
  conv_lhs => rw [f.as_sum, map_sum]
  apply natDegree_sum_le_of_forall_le
  intro d hd
  rw [MvPolynomial.aeval_monomial, Polynomial.algebraMap_apply]
  refine (natDegree_C_mul_le _ _).trans ?_
  unfold Finsupp.prod
  refine (natDegree_prod_le _ _).trans (le_trans ?_ (MvPolynomial.le_totalDegree hd))
  apply Finset.sum_le_sum
  intro i _
  simpa only [mul_one] using natDegree_pow_le_of_le (d i) (hg i)

/-- Every nonconstant rational line carries a restriction of degree at least three. -/
theorem line_degree_ge (f : MvPolynomial (Fin 2) ℚ)
    (hf : Function.Injective fun z : ℚ × ℚ ↦ MvPolynomial.eval ![z.1, z.2] f)
    (a b u v : ℚ) (h : u ≠ 0 ∨ v ≠ 0) :
    3 ≤ (MvPolynomial.aeval ![C a + C u * X, C b + C v * X] f : ℚ[X]).natDegree := by
  obtain ⟨hi, hns⟩ := line_injective_not_surjective a b h
  exact proper_curve_degree hf hi hns (line_eval f a b u v)

/-- In particular, a rational polynomial pairing must have total degree at least three. -/
theorem pairing_degree_ge (f : MvPolynomial (Fin 2) ℚ)
    (hf : Function.Bijective fun z : ℚ × ℚ ↦ MvPolynomial.eval ![z.1, z.2] f) :
    3 ≤ f.totalDegree :=
  (line_degree_ge f hf.1 0 0 1 0 (.inl one_ne_zero)).trans (line_degree_le f 0 0 1 0)

/-- The no-pairing problem reduces to polynomials of degree at least three on every line. -/
theorem no_pairing_iff_line_test :
    (∀ f : MvPolynomial (Fin 2) ℚ,
      ¬ Function.Bijective fun z : ℚ × ℚ ↦ MvPolynomial.eval ![z.1, z.2] f) ↔
    (∀ f : MvPolynomial (Fin 2) ℚ, (∀ a b u v : ℚ, u ≠ 0 ∨ v ≠ 0 →
      3 ≤ (MvPolynomial.aeval ![C a + C u * X, C b + C v * X] f : ℚ[X]).natDegree) →
      ¬ Function.Bijective fun z : ℚ × ℚ ↦ MvPolynomial.eval ![z.1, z.2] f) := by
  exact ⟨fun h f _ ↦ h f, fun h f hf ↦ h f (line_degree_ge f hf.1) hf⟩

end ArithmeticJets.FueterPolya
