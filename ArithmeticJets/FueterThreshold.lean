module

public import ArithmeticJets.FueterConstants
public import ArithmeticJets.FueterCollisions
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Fin.VecNotation

/-!
# Comparing the two rational injectivity thresholds

A single summand at dimension two dominates the entire sixfold tower. No
numerical evaluation of the subspace constant or of the tower is needed.
-/

@[expose] public section

namespace FueterPolyaConjecture

open Arithmetic Arithmetic.BoundConstants Arithmetic.BoundConstants.ConstantFamily
open Arithmetic.ConstantTuple Arithmetic.Roth.Subspace Arithmetic.Deduction.RationalValues

/-- A coarse lower bound suffices before the first exponentiation in kappa16. -/
theorem kappa10_seed (q t : ℕ) : 421 ≤ kappa10 1 q t := by
  have h8 : 4 ≤ kappa8 1 q := Nat.le_add_left _ _
  have h9 : 64 ≤ kappa9 1 q t := by
    exact (Nat.mul_le_mul_left 16 h8).trans
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos t))
  have h : 5 ≤ (kappa9 1 q t + 3 + kappa6 1 q + 1) / 2 := by omega
  have he := Nat.pow_le_pow_right (by norm_num : 0 < 4) h
  exact le_trans (by norm_num : 421 ≤ 4 ^ 5 - 1) (Nat.sub_le_sub_right he 1)

theorem kappa2_lower {x m : ℕ} (h : x ≤ 4 ^ m) (D : ℕ) : 2 ^ x ≤ kappa2 m D :=
  (Nat.pow_le_pow_right (by norm_num : 0 < 2) h).trans
    ((Nat.pow_le_pow_left (Nat.le_add_left 2 (2 * D)) _).trans (Nat.le_add_right _ _))

/-- The kappa16 summand already supplies a full exponential layer. -/
theorem kappa22_seed (q d t u : ℕ) : 2 ^ 421 ≤ kappa22 1 q d t u := by
  have hm := kappa10_seed q t
  have he : 421 ≤ 4 ^ kappa10 1 q t :=
    hm.trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by norm_num) _))
  have hs : 2 ^ 421 ≤ kappa16 1 q d t := kappa2_lower he (kappa14 1 q d t)
  unfold kappa22
  refine le_trans ?_ (Nat.le_self_pow (by norm_num : 8 ≠ 0) _)
  iterate 6 refine le_trans ?_ (Nat.le_add_right _ _)
  exact hs.trans (Nat.le_add_left _ _)

/-- Increasing the input of an iterated exponential only increases the threshold. -/
theorem tower_mono (r : ℕ) : Monotone (fun k : ℕ ↦ (fun t : ℕ ↦ 2 ^ t)^[r] k) := by
  induction r with
  | zero => exact monotone_id
  | succ r ih =>
    intro x y h
    simp only [Function.iterate_succ_apply']
    exact Nat.pow_le_pow_right (by norm_num) (ih h)

theorem blockSize_lower (k : ℕ) : k ≤ blockSize k := by
  unfold blockSize
  refine le_trans ?_ (Nat.le_mul_of_pos_right _ (by unfold primitiveElementConstant; positivity))
  exact (Nat.le_succ k).trans ((Nat.le_self_pow (by norm_num : 2 ≠ 0) _).trans
    (Nat.le_mul_of_pos_left _ (by norm_num)))

/-- Three exponentials in the size argument and two in the auxiliary constant survive
all the intervening factors for a positive input. -/
theorem constantZero_tower {k : ℕ} (hk : 0 < k) :
    (fun t : ℕ ↦ 2 ^ t)^[5] k ≤ constantZero k := by
  have lift₂ {a b : ℕ} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) h
  have hD (t : ℕ) : 0 < comparisonConstantDiagonal t := by
    unfold comparisonConstantDiagonal comparisonConstant
    exact lt_of_lt_of_le (by norm_num : 0 < 100) (Nat.le_add_left _ _)
  have hM (t : ℕ) : 2 ^ 2 ^ t ≤ constantM comparisonConstantDiagonal auxiliaryConstant t := by
    unfold constantM auxiliaryConstant
    apply lift₂
    apply lift₂
    exact (Nat.le_mul_of_pos_left t (by norm_num : 0 < 2)).trans
      ((Nat.le_mul_of_pos_right _ (hD _)).trans
        ((Nat.le_mul_of_pos_left _ (by norm_num : 0 < 100000)).trans (Nat.le_add_right _ _)))
  have hC (F : ℕ → ℕ) (t : ℕ) : F (constantSizeC t) ≤ constantC F t := by
    have hc : 0 < constantSizeC t := by unfold constantSizeC; positivity
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ hc)
  have hH (F : ℕ → ℕ) : F (1000 * k ^ 8) ≤ constantH F k := by
    have hp : 0 < 10 ^ 4 * k ^ 8 := by positivity
    unfold constantH
    refine (Nat.le_succ _).trans ((Nat.le_mul_of_pos_left _ hp).trans ?_)
    exact le_self_pow (Nat.mul_pos hp (Nat.succ_pos _)) (by norm_num)
  have hsize : k ≤ 1000 * k ^ 8 + 4 :=
    (le_self_pow hk (by norm_num : (8 : ℕ) ≠ 0)).trans
      ((Nat.le_mul_of_pos_left _ (by norm_num : 0 < 1000)).trans (Nat.le_add_right _ _))
  exact (lift₂ (lift₂ (lift₂ (lift₂ (lift₂ hsize))))).trans
    ((hM (constantSizeC (1000 * k ^ 8))).trans ((hC _ _).trans (hH _)))

/-- The zero-index term of the exterior-power sum retains every uniform rank-one bound. -/
theorem kappa37_lower {L : ℕ} {H : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (h : ∀ q d t u : ℕ, L ≤ H 1 q d t u) (A B : ℕ → ℕ → ℕ → ℕ)
    {n : ℕ} (hn : 0 < n) (R d s u : ℕ) : L ≤ kappa37 H A B n R d s u := by
  unfold kappa37
  refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by positivity))
  refine le_trans ?_ (Nat.le_add_left _ _)
  let f (k : ℕ) := H (n.choose k) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u
  refine le_trans ?_ (Finset.single_le_sum (f := f) (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_range.mpr hn))
  simpa only [f, Nat.choose_zero_right] using h (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u

/-- Pass the bound through the dimension-two summand without evaluating the constants. -/
theorem sumOfTwoBounds_lower {L : ℕ} {H : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (h : ∀ q d t u : ℕ, L ≤ H 1 q d t u) (A B C : ℕ → ℕ → ℕ → ℕ) (D : ℕ → ℕ) :
    L ≤ sumOfTwoBounds (kappa40 (kappa39 H A B C D)) := by
  unfold sumOfTwoBounds kappa40 kappa39 kappa38
  refine le_trans ?_ (Nat.le_add_right _ _)
  refine le_trans ?_ (Nat.le_add_right _ _)
  refine le_trans ?_ (Nat.le_add_right _ _)
  refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by positivity))
  refine le_trans ?_ (Nat.le_add_right _ _)
  exact kappa37_lower h A B (by norm_num) _ _ _ _

theorem termsConst_lower {L : ℕ} (h : ∀ q d t u : ℕ, L ≤ kappa41 1 q d t u) :
    L ≤ termsConst :=
  sumOfTwoBounds_lower h kappa34 (kappa33 kappa32) (kappa35 kappa34) kappa36

/-- The parameter passed to the derivative bound still dominates the initial layer. -/
theorem kappa41_tower (q d t u : ℕ) :
    (fun z : ℕ ↦ 2 ^ z)^[6] 421 ≤ kappa41 1 q d t u := by
  have h : 2 ^ 421 ≤ blockSize (5 * kappa22 1 q d t u ^ 2) :=
    (kappa22_seed q d t u).trans ((Nat.le_self_pow (by norm_num : 2 ≠ 0) _).trans
      ((Nat.le_mul_of_pos_left _ (by norm_num : 0 < 5)).trans (blockSize_lower _)))
  have hh := constantZero_tower ((Nat.pow_pos (by norm_num : 0 < 2)).trans_le h)
  rw [show 6 = Nat.succ 5 from rfl, Function.iterate_succ_apply]
  refine le_trans (tower_mono 5 h) (le_trans hh ?_)
  unfold kappa41 kappa30 kappa29 kappa31
  refine le_trans ?_ (Nat.le_add_right _ _)
  refine le_trans ?_ (Nat.le_add_right _ _)
  refine le_trans ?_ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  refine le_trans ?_ (Nat.le_succ _)
  exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

/-- The given subspace parameter dominates the explicit sixfold threshold. -/
theorem tower_le_termsConst : (fun t : ℕ ↦ 2 ^ t)^[6] 421 ≤ termsConst :=
  termsConst_lower kappa41_tower

/-- The exact universal injectivity conjunct of the rational case, including
its strict cutoff and quantified equality. This leaves non-bijectivity separate. -/
theorem rational_injectivity_of_explicit (h : FueterPolyaExplicit.Statement) :
    ∀ A : ℕ, A = termsConst → RatInjective (24 + 2 * A) := by
  intro A hA n ho hn
  have hle : A ≤ 24 + 2 * A :=
    (Nat.le_mul_of_pos_left _ (by norm_num : 0 < 2)).trans (Nat.le_add_left _ _)
  exact h n ho (tower_le_termsConst.trans (hA.ge.trans (hle.trans hn.le)))

namespace Arithmetic.Deduction.RationalValues

def NoRatPairing : Prop := ∀ f : MvPolynomial (Fin 2) ℚ,
  ¬ Function.Bijective fun z : ℚ × ℚ => MvPolynomial.eval ![z.1, z.2] f

end Arithmetic.Deduction.RationalValues

def RationalStatement (c : ℕ) : Prop :=
  Arithmetic.Deduction.RationalValues.NoRatPairing ∧
  ∀ A : ℕ, A = c → Arithmetic.Deduction.RationalValues.RatInjective (24 + 2 * A)

def RationalCase : Prop :=
  RationalStatement Arithmetic.Deduction.RationalValues.termsConst

/-- Under the explicit statement, precisely the no-bijection assertion remains. -/
theorem rationalCase_iff_of_explicit (h : FueterPolyaExplicit.Statement) :
    RationalCase ↔ NoRatPairing :=
  ⟨fun hcase ↦ hcase.1, fun hno ↦ ⟨hno, rational_injectivity_of_explicit h⟩⟩

end FueterPolyaConjecture
