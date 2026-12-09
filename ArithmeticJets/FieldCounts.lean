module

public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Data.Set.Card.Arithmetic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Tactic.Positivity

/-!
# Reductions for the explicit field counts

The definitions retain the constants and quantifiers of `ClassGroupsAndFields.lean`.
The first equivalence leaves three global estimates. Under a local discriminant hypothesis,
the second equivalence leaves just the unramified and torsion estimates.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ClassGroupsAndFields

namespace AbcStatement

def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

end AbcStatement

noncomputable section

namespace CountingFields

open NumberField Module

abbrev Subfields : Type := {K : IntermediateField ℚ (AlgebraicClosure ℚ) // FiniteDimensional ℚ K}

instance (K : Subfields) : NumberField K.1 := @NumberField.mk _ _ inferInstance K.2

def AtMost (S : Set Subfields) (x : ℝ) : Prop := S.Finite ∧ (S.ncard : ℝ) ≤ x

open Classical in
def index (K : Subfields) (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) : ℕ :=
  (Multiset.map (· - 1) (Equiv.Perm.cycleType (α := K.1 →ₐ[ℚ] AlgebraicClosure ℚ)
    (AlgEquiv.arrowCongr AlgEquiv.refl σ))).sum

end CountingFields

end

namespace CountingFields

open NumberField Module

def UnramifiedOutsideWith (C : ℕ → ℕ) : Prop := ∀ g d : ℕ, d ≤ g → ∀ m : ℕ, 0 < m →
  AtMost {K | finrank ℚ K.1 = d ∧ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m}
    (C g * (m : ℝ) ^ (1 / (g + 1) : ℝ))

def DiscriminantMultiplicityWith (C : ℕ → ℕ) : Prop := ∀ g d : ℕ, d ≤ g → ∀ D : ℕ, 0 < D →
  AtMost {K | finrank ℚ K.1 = d ∧ (discr K.1).natAbs = D} (C g * (D : ℝ) ^ (1 / (g + 1) : ℝ))

def NearlyLinearWith (C : ℕ → ℕ) : Prop := ∀ g d : ℕ, d ≤ g → ∀ X : ℝ, 1 ≤ X →
  AtMost {K | finrank ℚ K.1 = d ∧ |(discr K.1 : ℝ)| ≤ X} (C g * X ^ (1 + 1 / (g + 1) : ℝ))

def MalleUpperWith (C : ℕ → ℕ) : Prop := ∀ g d a : ℕ, d ≤ g → 0 < a → ∀ X : ℝ, 1 ≤ X →
  AtMost {K | finrank ℚ K.1 = d ∧ |(discr K.1 : ℝ)| ≤ X ∧ ∀ σ, index K σ = 0 ∨ a ≤ index K σ}
    (C g * X ^ (1 / (a : ℝ) + 1 / (g + 1)))

def ClassGroupTorsionWith (C : ℕ → ℕ) : Prop := ∀ g l : ℕ, 0 < l → l ≤ g →
  ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ g →
    (Nat.card {c : ClassGroup (𝓞 K) // c ^ l = 1} : ℝ) ≤ C g * |(discr K : ℝ)| ^ (1 / (g + 1) : ℝ)

end CountingFields

namespace ExplicitBounds.CountingFieldsBounds

open CountingFields

def AllCountsWith (C : ℕ → ℕ) : Prop :=
    UnramifiedOutsideWith C ∧ DiscriminantMultiplicityWith C ∧ NearlyLinearWith C ∧
  MalleUpperWith C ∧ ClassGroupTorsionWith C

end ExplicitBounds.CountingFieldsBounds

namespace ExplicitBounds.CountingFieldsBounds.TowerConstants

def towerConst (g : ℕ) : ℕ := AbcStatement.tower 6 ((g + 2) ^ 27)

def countsSixExponentials : Prop := CountingFieldsBounds.AllCountsWith towerConst

end ExplicitBounds.CountingFieldsBounds.TowerConstants

noncomputable section
namespace Arithmetic.Variants.ExplicitInequalities.Torsion
open NumberField Module CountingFields

def UnramifiedOutsideWith (C : ℕ → ℕ → ℕ) : Prop := ∀ d g m : ℕ, 0 < m →
  AtMost {K | finrank ℚ K.1 = d ∧ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m}
    (C d g * (m : ℝ) ^ (1 / (g + 1 : ℝ)))

def DiscriminantMultiplicityWith (C : ℕ → ℕ → ℕ) : Prop := ∀ d g D : ℕ, 0 < D →
  AtMost {K | finrank ℚ K.1 = d ∧ (discr K.1).natAbs = D} (C d g * (D : ℝ) ^ (1 / (g + 1 : ℝ)))

def NearlyLinearWith (C : ℕ → ℕ → ℕ) : Prop := ∀ (d g : ℕ) (X : ℝ), 1 ≤ X →
  AtMost {K | finrank ℚ K.1 = d ∧ |(discr K.1 : ℝ)| ≤ X} (C d g * X ^ (1 + 1 / (g + 1 : ℝ)))

def MalleUpperWith (C : ℕ → ℕ → ℕ) : Prop := ∀ d a g : ℕ, 0 < a → ∀ X : ℝ, 1 ≤ X →
  AtMost {K | finrank ℚ K.1 = d ∧ |(discr K.1 : ℝ)| ≤ X ∧ ∀ σ, index K σ = 0 ∨ a ≤ index K σ}
    (C d g * X ^ (1 / (a : ℝ) + 1 / (g + 1 : ℝ)))

def ClassGroupTorsionWith (C : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ d l g : ℕ, 0 < l →
  ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = d →
    (Nat.card {c : ClassGroup (𝓞 K) // c ^ l = 1} : ℝ) ≤
      C d l g * |(discr K : ℝ)| ^ (1 / (g + 1 : ℝ))

end Arithmetic.Variants.ExplicitInequalities.Torsion

end

namespace ExplicitBounds.CountingFieldsBounds.TowerConstants
open AbcStatement Arithmetic.Variants.ExplicitInequalities.Torsion

def fiveExponentialsConstant (d g : ℕ) : ℕ := tower 5 (2 ^ (7 * (d + 4) ^ 4) * (g + 1) ^ 6)

def CountsFiveExponentials : Prop := UnramifiedOutsideWith fiveExponentialsConstant ∧
  DiscriminantMultiplicityWith fiveExponentialsConstant ∧
  NearlyLinearWith fiveExponentialsConstant ∧
  MalleUpperWith fiveExponentialsConstant ∧
  ClassGroupTorsionWith fun d l g => fiveExponentialsConstant ((d + 1) * l) g

end ExplicitBounds.CountingFieldsBounds.TowerConstants

def Statement : Prop :=
  ExplicitBounds.CountingFieldsBounds.TowerConstants.CountsFiveExponentials ∧
  ExplicitBounds.CountingFieldsBounds.TowerConstants.countsSixExponentials

open NumberField Module CountingFields

namespace Arithmetic.Variants.ExplicitInequalities.Torsion

/-- A fixed absolute discriminant restricts every ramified prime to its divisors. -/
theorem multiplicity_of_unramified {C : ℕ → ℕ → ℕ} (h : UnramifiedOutsideWith C) :
    DiscriminantMultiplicityWith C := by
  intro d g D hD
  obtain ⟨hfin, hcard⟩ := h d g D hD
  have sub : {K : Subfields | finrank ℚ K.1 = d ∧ (discr K.1).natAbs = D} ⊆
      {K | finrank ℚ K.1 = d ∧ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ D} := by
    rintro K ⟨hd, he⟩
    refine ⟨hd, fun p _ hp ↦ ?_⟩
    rw [← he]
    exact Int.natCast_dvd.mp hp
  exact ⟨hfin.subset sub, (Nat.cast_le.mpr (Set.ncard_le_ncard sub hfin)).trans hcard⟩

end Arithmetic.Variants.ExplicitInequalities.Torsion

namespace AbcStatement

theorem tower_mono (h : ℕ) : Monotone (tower h) := by
  intro x y hxy
  induction h with
  | zero => exact hxy
  | succ h ih => exact Nat.pow_le_pow_right (by omega : 0 < 2) ih

theorem tower_succ_input (h x : ℕ) : tower (h + 1) x = tower h (2 ^ x) := by
  induction h with
  | zero => rfl
  | succ h ih => exact congrArg (fun y : ℕ ↦ 2 ^ y) ih

end AbcStatement

namespace ExplicitBounds.CountingFieldsBounds.TowerConstants

open AbcStatement

/-- The extra exponential absorbs even the larger degree used in the torsion estimate. -/
theorem five_le_six {d g : ℕ} (hd : d ≤ (g + 1) * g) :
    fiveExponentialsConstant d g ≤ towerConst g := by
  have hdeg : d + 4 ≤ (g + 2) ^ 2 := by nlinarith
  have h₁ : (d + 4) ^ 4 ≤ (g + 2) ^ 8 := by
    simpa only [← pow_mul] using Nat.pow_le_pow_left hdeg 4
  have h₂ : g + 1 ≤ (g + 2) ^ 8 :=
    calc
      _ ≤ (g + 2) ^ 1 := by simp
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have he : 7 * (d + 4) ^ 4 + (g + 1) * 6 ≤ (g + 2) ^ 27 :=
    calc
      _ ≤ (g + 2) ^ 8 * 13 := by omega
      _ ≤ (g + 2) ^ 8 * (g + 2) ^ 4 :=
        Nat.mul_le_mul_left _ (le_trans (by norm_num : 13 ≤ 2 ^ 4)
          (Nat.pow_le_pow_left (by omega) 4))
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
  unfold fiveExponentialsConstant towerConst
  rw [tower_succ_input 5]
  apply tower_mono
  calc
    _ ≤ 2 ^ (7 * (d + 4) ^ 4) * (2 ^ (g + 1)) ^ 6 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 6)
    _ ≤ _ := by
      rw [← pow_mul, ← pow_add]
      exact Nat.pow_le_pow_right (by omega) he

/-- Transfer a count without changing the set, its finiteness proof or the real exponent. -/
theorem transfer_count {S : Set Subfields} {d g : ℕ} {x r : ℝ} (hd : d ≤ g) (hx : 0 ≤ x)
    (h : AtMost S (fiveExponentialsConstant d g * x ^ r)) :
    AtMost S (towerConst g * x ^ r) := by
  have hle : d ≤ (g + 1) * g := hd.trans (by nlinarith)
  exact ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (five_le_six hle)) (Real.rpow_nonneg hx _))⟩

/-- All five uniform bounds follow from the corresponding degree-dependent estimates. -/
theorem six_of_five (h : CountsFiveExponentials) : countsSixExponentials := by
  obtain ⟨hu, hd, hn, hm, ht⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g d hgd m hpos
    exact transfer_count hgd (by positivity) (hu d g m hpos)
  · intro g d hgd D hpos
    exact transfer_count hgd (by positivity) (hd d g D hpos)
  · intro g d hgd X hX
    exact transfer_count hgd (by linarith) (hn d g X hX)
  · intro g d a hgd ha X hX
    exact transfer_count hgd (by linarith) (hm d a g ha X hX)
  · intro g l hl hlg K _ _ hK
    have hdeg := Nat.mul_le_mul (Nat.succ_le_succ hK) hlg
    exact (ht (finrank ℚ K) l g hl K rfl).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (five_le_six hdeg)) (Real.rpow_nonneg (abs_nonneg _) _))

end ExplicitBounds.CountingFieldsBounds.TowerConstants

namespace Arithmetic.Variants.ExplicitInequalities.Torsion

open CountingFields Module NumberField

/-- Cover a family by sets indexed by the positive integers up to `X ^ r`. -/
theorem count_cover {S : Set Subfields} {C g : ℕ} {X r : ℝ} (hX : 1 ≤ X) (hr : r ≤ 1)
    (fiber : ℕ → Set Subfields)
    (cover : ∀ K ∈ S, ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ X ^ r ∧ K ∈ fiber m)
    (h : ∀ m : ℕ, 0 < m → AtMost (fiber m) (C * (m : ℝ) ^ (1 / (g + 1 : ℝ)))) :
    AtMost S (C * X ^ (r + 1 / (g + 1 : ℝ))) := by
  have hx : 0 < X := zero_lt_one.trans_le hX
  let I := Finset.Ioc 0 ⌊X ^ r⌋₊
  have sub : S ⊆ ⋃ m ∈ I, fiber m := by
    intro K hK
    obtain ⟨m, hm, hle, hmem⟩ := cover K hK
    exact Set.mem_iUnion₂.mpr ⟨m, Finset.mem_Ioc.mpr ⟨hm, Nat.le_floor hle⟩, hmem⟩
  have hf : (⋃ m ∈ I, fiber m).Finite :=
    I.finite_toSet.biUnion fun m hm ↦ (h m (Finset.mem_Ioc.mp hm).1).1
  refine ⟨hf.subset sub, ?_⟩
  calc
    (S.ncard : ℝ) ≤ ((∑ m ∈ I, (fiber m).ncard : ℕ) : ℝ) :=
      Nat.cast_le.mpr ((Set.ncard_le_ncard sub hf).trans (I.set_ncard_biUnion_le fiber))
    _ ≤ ∑ _m ∈ I, (C : ℝ) * X ^ (1 / (g + 1 : ℝ)) := by
      rw [Nat.cast_sum]
      apply Finset.sum_le_sum
      intro m hm
      obtain ⟨hpos, hle⟩ := Finset.mem_Ioc.mp hm
      have hmX : (m : ℝ) ≤ X := (Nat.cast_le.mpr hle).trans
        ((Nat.floor_le (by positivity : 0 ≤ X ^ r)).trans (Real.rpow_le_self_of_one_le hX hr))
      exact (h m hpos).2.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) hmX (by positivity)) (by positivity))
    _ ≤ X ^ r * ((C : ℝ) * X ^ (1 / (g + 1 : ℝ))) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      simpa [I] using Nat.floor_le (by positivity : 0 ≤ X ^ r)
    _ = _ := by rw [Real.rpow_add hx]; ring

/-- Summing the nonzero absolute discriminant fibers costs at most a factor of `X`. -/
theorem nearlyLinear_of_discriminantMultiplicity {C : ℕ → ℕ → ℕ}
    (h : DiscriminantMultiplicityWith C) : NearlyLinearWith C := by
  intro d g X hX
  refine count_cover hX le_rfl
    (fun D ↦ {K | finrank ℚ K.1 = d ∧ (discr K.1).natAbs = D}) ?_ (h d g)
  rintro K ⟨hd, hK⟩
  refine ⟨_, Int.natAbs_pos.mpr (discr_ne_zero K.1), ?_, hd, rfl⟩
  simpa only [Real.rpow_one, Nat.cast_natAbs, Int.cast_abs] using hK

/-- A local ramification input. Each ramified prime must witness a positive permutation
index no larger than its exponent in the discriminant. -/
def LocalIndexBound : Prop := ∀ K : Subfields, ∀ p ∈ (discr K.1).natAbs.primeFactors,
  ∃ σ, 0 < index K σ ∧ index K σ ≤ (discr K.1).natAbs.factorization p

/-- Lower bounds on all positive indices give a power saving for the ramified support. -/
theorem support_pow_le (h : LocalIndexBound) (K : Subfields) {a : ℕ}
    (hi : ∀ σ, index K σ = 0 ∨ a ≤ index K σ) :
    (∏ p ∈ (discr K.1).natAbs.primeFactors, p) ^ a ≤ (discr K.1).natAbs := by
  rw [← Finset.prod_pow]
  refine le_trans ?_ (Nat.prod_primeFactors_pow_factorization
    (Int.natAbs_ne_zero.mpr (discr_ne_zero K.1))).symm.le
  apply Finset.prod_le_prod
  intro p hp
  obtain ⟨σ, hpos, hle⟩ := h K p hp
  exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos
    (((hi σ).resolve_left hpos.ne').trans hle)

/-- Count by ramification support, preserving the unramified estimate's constant. -/
theorem malle_of_local_index {C : ℕ → ℕ → ℕ} (h : LocalIndexBound)
    (hu : UnramifiedOutsideWith C) : MalleUpperWith C := by
  intro d a g ha X hX
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  refine count_cover hX (one_div_le_one_div_of_le zero_lt_one ha' |>.trans_eq (one_div_one))
    (fun m ↦ {K | finrank ℚ K.1 = d ∧ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m})
    ?_ (hu d g)
  rintro K ⟨hd, hdisc, hi⟩
  let D := (discr K.1).natAbs
  let m := ∏ p ∈ D.primeFactors, p
  have hm : 0 < m := Finset.prod_pos fun _ hp ↦ (Nat.prime_of_mem_primeFactors hp).pos
  refine ⟨m, hm, ?_, hd, ?_⟩
  · rw [one_div, Real.le_rpow_inv_iff_of_pos (by positivity) (by linarith) (by positivity),
      Real.rpow_natCast]
    have hpow : m ^ a ≤ D := support_pow_le h K hi
    have hD : (D : ℝ) ≤ X := by simpa only [D, Nat.cast_natAbs, Int.cast_abs] using hdisc
    exact le_trans (by exact_mod_cast hpow : (m : ℝ) ^ a ≤ D) hD
  · intro p hp hpd
    exact Finset.dvd_prod_of_mem (fun q : ℕ ↦ q)
      (Nat.mem_primeFactors.mpr ⟨hp, Int.natCast_dvd.mp hpd,
        Int.natAbs_ne_zero.mpr (discr_ne_zero K.1)⟩)

end Arithmetic.Variants.ExplicitInequalities.Torsion

open ExplicitBounds.CountingFieldsBounds.TowerConstants
open Arithmetic.Variants.ExplicitInequalities

/-- Of the ten bounds in the statement, it suffices to prove these three. -/
theorem statement_iff :
    Statement ↔
      Torsion.UnramifiedOutsideWith fiveExponentialsConstant ∧
      Torsion.MalleUpperWith fiveExponentialsConstant ∧
      Torsion.ClassGroupTorsionWith (fun d l g ↦ fiveExponentialsConstant ((d + 1) * l) g) := by
  constructor
  · rintro ⟨⟨hu, _, _, hm, ht⟩, _⟩
    exact ⟨hu, hm, ht⟩
  · rintro ⟨hu, hm, ht⟩
    have hd := Torsion.multiplicity_of_unramified hu
    have hn := Torsion.nearlyLinear_of_discriminantMultiplicity hd
    have h : CountsFiveExponentials := ⟨hu, hd, hn, hm, ht⟩
    exact ⟨h, six_of_five h⟩

/-- With the local index estimate, two global estimates suffice for the full statement. -/
theorem statement_iff_of_local_index (h : Torsion.LocalIndexBound) :
    Statement ↔
      Torsion.UnramifiedOutsideWith fiveExponentialsConstant ∧
      Torsion.ClassGroupTorsionWith (fun d l g ↦ fiveExponentialsConstant ((d + 1) * l) g) := by
  rw [statement_iff]
  exact ⟨fun ⟨hu, _, ht⟩ ↦ ⟨hu, ht⟩, fun ⟨hu, ht⟩ ↦ ⟨hu, Torsion.malle_of_local_index h hu, ht⟩⟩

end ClassGroupsAndFields
